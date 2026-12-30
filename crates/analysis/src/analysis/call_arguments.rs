use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;

use crate::analysis::word_calls::Declared;
use crate::lift::system_calls::system_call;
use crate::observer::PointerArguments;
use vlk_ir::ir::visit::collect_used;
use vlk_ir::ir::{BinOp, Block, Call, Expr, FunctionIr, Operation, Stmt, StmtKind, cfg};
use vlk_types::types::abi::LayoutKind;
use vlk_types::types::{CType, CallKind, Convention, DeclaredSignature, Registers};

use vlk_prototypes::prototypes::optional::{self, End};

use super::import_arguments::{AtPointerCall, at_pointer_calls, integers_passed};

mod closure;
mod library;
mod stacked;

pub(crate) use stacked::{padding, pass_on_stack, place_stacked};

/// The registers the target of a call uses. The one it is loaded from holds a table and
/// is used, while the one the table is loaded from holds the object the call is given.
pub(super) fn collect_used_by_target(through: &Expr, out: &mut FxHashSet<RegisterIndex>) {
    match through {
        Expr::Load { addr, .. } => collect_used(addr, out),
        _ => collect_used(through, out),
    }
}

/// The registers that hold arguments as the function starts: its
/// parameters, and under the Windows x64 convention those its declared
/// parameters of a register's size take.
fn incoming_arguments(
    ir: &FunctionIr,
    types: Option<&vlk_loader::loader::dwarf::FunctionTypes>,
) -> FxHashSet<RegisterIndex> {
    let mut incoming: FxHashSet<RegisterIndex> = ir
        .declaration
        .params
        .iter()
        .map(|param| param.index)
        .collect();
    if ir.declaration.convention == Convention::Win64
        && let Some(types) =
            types.filter(|types| !crate::conventions::declared::has_aggregate(types))
    {
        for (register, layout) in ir
            .declaration
            .convention
            .arguments()
            .iter()
            .zip(&types.param_layouts)
        {
            if layout.as_ref().is_ok_and(|layout| {
                matches!(layout.size, 1 | 2 | 4 | 8)
                    && matches!(
                        layout.kind,
                        LayoutKind::Integer | LayoutKind::Boolean | LayoutKind::Pointer
                    )
            }) {
                incoming.insert(*register);
            }
        }
    }
    incoming
}

type Constants = FxHashMap<RegisterIndex, u64>;

fn constants_left(blocks: &[Block]) -> Vec<Constants> {
    blocks
        .iter()
        .map(|block| {
            let mut constants = Constants::default();
            for stmt in &block.stmts {
                vlk_ir::ir::visit::for_each_write(stmt, |register| {
                    constants.remove(&register);
                });
                if let StmtKind::Assign {
                    dest,
                    value: Expr::Const(value, _),
                    ..
                } = &stmt.kind
                {
                    constants.insert(dest.index, *value);
                }
            }
            constants
        })
        .collect()
}

fn carried_constant(
    entering: &vlk_ir::ir::cfg::Lists<usize>,
    left: &[Constants],
    block: usize,
    register: RegisterIndex,
) -> Option<u64> {
    let (first, rest) = entering[block].split_first()?;
    if block == 0 {
        return None;
    }
    let value = left[*first].get(&register).copied()?;
    rest.iter()
        .all(|other| left[*other].get(&register) == Some(&value))
        .then_some(value)
}

/// What the code as it was lifted tells of the arguments calls take.
#[derive(Default)]
pub(super) struct Consumed {
    /// The writes, by address and register, that a later statement of their
    /// block reads before any call. Simplification can drop such a read, as
    /// a store to a slot nothing reloads, while the value written is no
    /// argument.
    writes: FxHashSet<(u64, RegisterIndex)>,
    /// What each call that does not tell passes on the stack.
    stacked: stacked::PassedAt,
    /// What the argument registers hold at each call through a pointer, by its address.
    at_pointer_calls: FxHashMap<u64, AtPointerCall>,
    /// Whether anything read what the block of a call wrote for it to an argument
    /// register, by the address of the call and the register.
    set: FxHashMap<(u64, RegisterIndex), bool>,
    /// The address each call that does not tell its arguments passes for a result in
    /// memory, by the address of the call.
    result_addresses: FxHashMap<u64, Expr>,
    /// The calls through pointers that may pass such an address, and whether they surely do.
    addresses_at_pointers: FxHashMap<u64, bool>,
    /// How many integer registers a call passes, by its address, and whether it may pass
    /// more, where the code of the program tells.
    integers: FxHashMap<u64, (usize, bool)>,
    /// Whether the code, where it calls a variadic library function that does not tell its
    /// arguments, is unoptimized.
    unoptimized: bool,
    /// The registers of the parameters the function is declared with, read or not.
    declared: Registers,
}

impl Consumed {
    /// Whether what `stmt` writes to `register` is there for a later statement of its block.
    fn reads_write(&self, stmt: &Stmt, register: RegisterIndex) -> bool {
        stmt.at
            .is_some_and(|at| self.writes.contains(&(at, register)))
    }
}

pub(super) fn consumed_writes(
    ir: &mut FunctionIr,
    program: Option<&crate::analysis::Program>,
) -> Consumed {
    closure::pass(ir, |stmt| {
        program.is_some_and(|program| crate::lift::called(program.image(), stmt).is_some())
    });
    let unoptimized =
        program.is_some_and(|program| library::unoptimized_with_open_calls(ir, program.image()));
    let stacked = stacked::decide(ir, program);
    let mut consumed = FxHashSet::default();
    let mut set = FxHashMap::default();
    for block in &ir.code.blocks {
        let mut last: FxHashMap<RegisterIndex, u64> = FxHashMap::default();
        let mut read_since: FxHashMap<RegisterIndex, bool> = FxHashMap::default();
        for stmt in &block.stmts {
            let mut reads = FxHashSet::default();
            match stmt {
                Stmt {
                    kind: StmtKind::Call(call),
                    ..
                } => {
                    if let Some(through) = &call.through {
                        collect_used_by_target(through, &mut reads);
                    }
                }
                stmt => {
                    for operand in stmt.operands() {
                        collect_used(operand, &mut reads);
                    }
                }
            }
            for read in reads {
                if let Some(at) = last.remove(&read) {
                    consumed.insert((at, read));
                }
                read_since.entry(read).and_modify(|read| *read = true);
            }
            if let StmtKind::Call(call) = &stmt.kind {
                last.clear();
                let written = std::mem::take(&mut read_since);
                if let (Some(at), Some(_)) = (stmt.at, &call.through) {
                    let arguments = call.convention.arguments();
                    let written = written.into_iter();
                    let written = written.filter(|(register, _)| arguments.contains(register));
                    set.extend(written.map(|(register, read)| ((at, register), read)));
                }
                continue;
            }
            for register in vlk_ir::ir::visit::statement_writes(stmt) {
                read_since.insert(register, false);
                match stmt.at {
                    Some(at) => last.insert(register, at),
                    None => last.remove(&register),
                };
            }
        }
    }
    let open = |call: &Call| call.through.is_some() && !call.result_address_known;
    let mut stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
    let open = stmts.any(|stmt| stmt.call().is_some_and(open));
    let mut addresses_at_pointers = program
        .filter(|_| open)
        .map_or_else(FxHashMap::default, |program| {
            super::import_arguments::result_addresses(program.image(), ir)
        });
    list_addresses(ir, &mut addresses_at_pointers);
    Consumed {
        writes: consumed,
        stacked,
        set,
        at_pointer_calls: program.map_or_else(FxHashMap::default, |program| {
            at_pointer_calls(program.image(), ir)
        }),
        result_addresses: program
            .map_or_else(FxHashMap::default, |program| result_addresses(program, ir)),
        addresses_at_pointers,
        integers: program.map_or_else(FxHashMap::default, |program| integers_passed(program, ir)),
        unoptimized,
        declared: program
            .and_then(|program| super::summary::declared_registers(program, ir.addr))
            .unwrap_or_default(),
    }
}

/// Marks the calls known to pass no address of a result in memory, or to list it: a function
/// tells it by its summary or by what all calls of it show, a call through a pointer by the
/// code before it.
pub(super) fn tell_result_addresses(ir: &mut FunctionIr, program: &crate::analysis::Program) {
    let image = program.image();
    let own = ir.declaration.convention;
    let at_pointers = super::import_arguments::result_addresses(image, ir);
    for stmt in ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        let target = crate::lift::called(image, stmt);
        let none_shown = stmt.at.is_some_and(|at| !at_pointers.contains_key(&at));
        let Some(call) = stmt.call_mut() else {
            continue;
        };
        let Some(register) = call.convention.indirect_result() else {
            continue;
        };
        let lists = |arg: &Expr| matches!(arg, Expr::Reg { index, .. } if *index == register);
        call.result_address_known = match target {
            Some(target) => {
                call.args.iter().flatten().any(lists)
                    || !super::summary::summary(program, target).indirect_result
                        && !super::import_arguments::result_place_open(program, target)
            }
            None => none_shown && call.through.is_some() && call.convention == own,
        };
    }
}

/// Adds the address to those calls through pointers in `ir` that list their arguments already,
/// and leaves the others in `addresses`.
fn list_addresses(ir: &mut FunctionIr, addresses: &mut FxHashMap<u64, bool>) {
    let mut listed = FxHashSet::default();
    for stmt in ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        if let Some(at) = stmt.at
            && let Some(sure) = addresses.get(&at)
            && let Some(call) = stmt.call_mut()
            && call.args.is_some()
        {
            listed.insert(at);
            if pass_address(call.convention, &mut call.args, &mut call.undecided, *sure) {
                call.result_address_known = true;
                ir.calls.result_addresses.insert(at);
            }
        }
    }
    addresses.retain(|at, _| !listed.contains(at));
}

/// Adds the address of a result in memory to the arguments of a call that is `sure` to pass
/// one, and marks one that only may.
fn pass_address(
    convention: Convention,
    args: &mut Option<Vec<Expr>>,
    undecided: &mut bool,
    sure: bool,
) -> bool {
    let Some(register) = convention.indirect_result() else {
        return false;
    };
    *undecided |= !sure || args.is_none();
    if sure {
        args.get_or_insert_default().push(Expr::reg(register, 64));
    }
    sure
}

fn result_addresses(program: &crate::analysis::Program, ir: &FunctionIr) -> FxHashMap<u64, Expr> {
    let address = |stmt: &Stmt| {
        let Some(Call {
            args: None,
            convention,
            ..
        }) = stmt.call()
        else {
            return None;
        };
        let target = crate::lift::called(program.image(), stmt)?;
        let summary = super::summary::summary(program, target);
        Some((
            stmt.at?,
            crate::lift::result_address(*convention, &summary)?,
        ))
    };
    let stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
    stmts.filter_map(address).collect()
}

/// Where the arguments end that the library function reads that `call` reaches, given the
/// constants its registers `hold`.
fn last_argument(
    image: &vlk_loader::loader::Image,
    call: &Call,
    hold: impl Fn(RegisterIndex) -> Option<u64>,
) -> Option<End> {
    let through = call.through.as_ref();
    let name = vlk_prototypes::prototypes::called_name(image, call.target, through)?;
    let registers = call.convention.arguments();
    let constant = |position: usize| hold(*registers.get(position)?);
    let mut end = optional::end(name, image.isa, constant)?;
    if name == "syscall"
        && image.format == vlk_base::target::Format::Elf
        && let Some(read) = crate::lift::system_calls::read_by_library_function(image.isa, constant)
    {
        end.read = read;
        end.certain = true;
    }
    Some(end)
}

/// The fixed arguments of a variadic function without a format string,
/// whose calls pass those and whatever more the caller sets; none for any
/// other.
pub(super) fn variadic_fixed_arguments(
    prototype: Option<&vlk_prototypes::prototypes::Prototype>,
) -> usize {
    prototype
        .filter(|prototype| prototype.variadic && prototype.format.is_none())
        .map_or(0, vlk_prototypes::prototypes::Prototype::fixed)
}

/// The registers each block finds written since the previous call and not used again, on every
/// way that leads there: a call can follow, as in an epilogue shared by tail calls.
fn written_on_every_way(
    ir: &FunctionIr,
    flow: &cfg::Cfg,
    incoming: &FxHashSet<RegisterIndex>,
    consumed: &Consumed,
) -> Vec<Option<FxHashSet<RegisterIndex>>> {
    let mut analysis = cfg::analysis(
        |written: &mut FxHashSet<RegisterIndex>, _, stmt| {
            if stmt.call().is_some() {
                written.clear();
            } else {
                forget_used(written, stmt);
                add_written(written, stmt, consumed);
            }
        },
        |known: &mut FxHashSet<RegisterIndex>, other: &FxHashSet<RegisterIndex>| {
            let before = known.len();
            known.retain(|register| other.contains(register));
            known.len() != before
        },
    );
    let convention = ir.declaration.convention;
    let first = match convention {
        Convention::Win64 => incoming.clone(),
        _ => FxHashSet::default(),
    };
    // Go computes in the registers for arguments: what a loop leaves in them is for no call.
    let loops = (0..flow.len())
        .filter(|block| {
            convention.go_registers() && flow.predecessors[*block].iter().any(|from| from >= block)
        })
        .map(|block| (block, FxHashSet::default()));
    let starts = std::iter::once((0, first)).chain(loops);
    cfg::forward(&mut analysis, &ir.code.blocks, flow, starts)
}

fn forget_used(written: &mut FxHashSet<RegisterIndex>, stmt: &Stmt) {
    let mut reads = FxHashSet::default();
    for operand in stmt.operands() {
        collect_used(operand, &mut reads);
    }
    written.retain(|register| !reads.contains(register));
}

fn add_written(written: &mut FxHashSet<RegisterIndex>, stmt: &Stmt, consumed: &Consumed) {
    let undefined = matches!(
        &stmt.kind,
        StmtKind::Assign {
            value: Expr::Apply {
                op: Operation::Undefined,
                ..
            },
            ..
        }
    );
    for register in vlk_ir::ir::visit::statement_writes(stmt) {
        if consumed.reads_write(stmt, register) {
            continue;
        }
        if undefined {
            written.remove(&register);
        } else {
            written.insert(register);
        }
    }
}

/// Up to the last argument register written since the previous call and not used
/// again before it; a load through a register, as a virtual call's, is no such use.
/// A variadic library function without a format string takes at least its
/// fixed arguments, unless a tail call forwards all of its caller's.
pub(super) fn set_up_arguments(
    ir: &mut FunctionIr,
    image: Option<&vlk_loader::loader::Image>,
    declared: Option<&Declared>,
    consumed: &Consumed,
) {
    let incoming = incoming_arguments(ir, declared.map(|declared| &*declared.types));
    let isa = ir.isa;
    let word = u32::from(vlk_arch::arch::pointer_bits(isa));
    let own = ir.declaration.convention;
    // Only the operation of a system call is looked up in the blocks
    // before its own.
    let left = constants_left(&ir.code.blocks);
    let flow = cfg::Cfg::normal(&ir.code.blocks);
    let entering = &flow.predecessors;
    let now = image.map_or_else(FxHashMap::default, |image| at_pointer_calls(image, ir));
    let parameters: FxHashSet<RegisterIndex> = ir
        .declaration
        .params
        .iter()
        .map(|param| param.index)
        .chain(consumed.declared.iter())
        .collect();
    let written_before = written_on_every_way(ir, &flow, &incoming, consumed);
    let at_library_calls = image.map_or_else(FxHashMap::default, |image| {
        library::held_at_calls(ir, image, &flow, consumed)
    });
    for (position, (block, written)) in (ir.code.blocks.iter_mut().zip(written_before)).enumerate()
    {
        let start = block.start;
        let mut written = written.unwrap_or_default();
        let mut constants = Constants::default();
        let mut entered = Entered::default();
        // Whether the block wrote a register since the previous call only
        // for a later statement to read.
        let mut used = false;
        // The registers written since the previous call that a load took its address from.
        let mut addressed: FxHashSet<RegisterIndex> = FxHashSet::default();
        for stmt in &mut block.stmts {
            let (stacked, certain, more) = match (&stmt.kind, stmt.at) {
                (StmtKind::Call(call), Some(at)) => {
                    let passed = consumed.stacked.get(start, at);
                    passed.map_or((Vec::new(), true, false), |passed| {
                        (passed.loads(isa, call), passed.certain, passed.more)
                    })
                }
                _ => (Vec::new(), true, false),
            };
            if !matches!(&mut stmt.kind, StmtKind::Call(_)) {
                entered.follow(stmt, word);
            }
            let assigned = match &mut stmt.kind {
                StmtKind::Assign {
                    dest,
                    value: Expr::Const(value, _),
                    ..
                } => Some((dest.index, *value)),
                _ => None,
            };
            if !matches!(&mut stmt.kind, StmtKind::Call(_)) {
                vlk_ir::ir::visit::for_each_write(stmt, |register| {
                    constants.remove(&register);
                });
                constants.extend(assigned);
            }
            let prototype = image.and_then(|image| vlk_prototypes::prototypes::called(image, stmt));
            let fixed = variadic_fixed_arguments(prototype);
            let end = image
                .filter(|_| prototype.is_some_and(|prototype| prototype.variadic))
                .and_then(|image| {
                    last_argument(image, stmt.call()?, |register| {
                        let here = constants.get(&register).copied();
                        here.or_else(|| {
                            (!entered.touched.contains(&register))
                                .then(|| carried_constant(entering, &left, position, register))?
                        })
                    })
                });
            let result_address = stmt.at.and_then(|at| consumed.result_addresses.get(&at));
            let at = stmt.at;
            let Some(Call {
                kind,
                convention,
                args,
                closure,
                through,
                floats_named,
                undecided,
                result_address_known,
                ..
            }) = stmt.call_mut()
            else {
                forget_used(&mut written, stmt);
                addressed.extend(written.iter().copied().filter(|register| {
                    vlk_ir::ir::visit::statement_reads_register(stmt, *register)
                }));
                for register in vlk_ir::ir::visit::statement_writes(stmt) {
                    addressed.remove(&register);
                    used |= consumed.reads_write(stmt, register);
                }
                add_written(&mut written, stmt, consumed);
                continue;
            };
            if let Some(through) = through {
                let mut read = FxHashSet::default();
                collect_used_by_target(through, &mut read);
                written.retain(|register| !read.contains(register));
            }
            let registers = convention.arguments();
            // Where every further argument goes on the stack, the registers hold the named
            // ones, and what is stored for the call follows them.
            if args.is_none()
                && *kind != CallKind::Tail
                && !registers.is_empty()
                && convention.further_on_stack()
                && let Some(prototype) = prototype.filter(|prototype| prototype.variadic)
            {
                let named = registers.iter().take(prototype.fixed());
                let named = named.map(|register| {
                    Expr::reg(*register, vlk_arch::arch::register_bits(isa, *register))
                });
                *args = Some(named.chain(stacked.iter().cloned()).collect());
                *floats_named = true;
                *undecided |= !certain || more;
            }
            // A system call of a known number reads the arguments it
            // takes, whether or not the block set them.
            if *kind == CallKind::Syscall
                && args.is_none()
                && let Some(number) = registers.first().and_then(|first| constants.get(first))
                && let Some(read) = system_call(
                    isa,
                    *convention,
                    *number,
                    registers.get(2).and_then(|second| {
                        constants.get(second).copied().or_else(|| {
                            (!entered.touched.contains(second))
                                .then(|| carried_constant(entering, &left, position, *second))
                                .flatten()
                        })
                    }),
                )
            {
                *args = Some(read);
            }
            constants.clear();
            let through = through
                .as_ref()
                .filter(|_| position == 0)
                .and_then(|through| entered.terms(through, word));
            // The parameter that holds where the call goes, in Go through its closure.
            let holder = match &through {
                Some(Expr::Load { addr, .. }) if convention.go_registers() => match **addr {
                    Expr::Reg { index, .. } => Some(index),
                    _ => None,
                },
                Some(Expr::Reg { index, .. }) => Some(*index),
                _ => None,
            };
            let last = |among: &[RegisterIndex], shows: &dyn Fn(&RegisterIndex) -> bool| {
                let last = among
                    .iter()
                    .rposition(|register| shows(register) && written.contains(register));
                last.map(|last| last + 1)
            };
            let told = at.and_then(|at| consumed.integers.get(&at).copied());
            let set = last(registers, &|_| true);
            // Every path to a call sets its arguments: none lies after a register that a
            // call left changed, unless the code sets it for nothing but the call.
            let known = at
                .and_then(|at| consumed.at_pointer_calls.get(&at))
                .map_or(registers.len(), |call| call.known.min(registers.len()));
            let only_set = last(registers, &|register| !addressed.contains(register));
            let cut = set > Some(known) && only_set <= Some(known);
            let (set, open) = match told {
                Some((0, true)) => (None, true),
                Some((count, open)) => (Some(count), open),
                None if cut => (last(&registers[..known], &|_| true), true),
                None => (set, false),
            };
            let ended =
                |set: Option<usize>| end.is_some_and(|end| set.max(Some(fixed)) >= Some(end.read));
            // The registers of the named arguments hold those of a library function.
            let held = at
                .filter(|_| (*kind != CallKind::Tail || set.is_some()) && !ended(set))
                .and_then(|at| at_library_calls.get(&(position, at)));
            let (set, open) = match (held, prototype) {
                (Some(held), Some(prototype)) => {
                    let named = prototype.fixed().min(registers.len());
                    let (count, more) = held.integers(registers, set.unwrap_or(0).max(named));
                    (Some(count), open || more)
                }
                _ => (set, open),
            };
            let (set, open) = match end {
                Some(end) if ended(set) => {
                    let further = registers.iter().skip(end.read);
                    let further = further.take_while(|register| written.contains(register));
                    let count = end.most.min(end.read + further.count());
                    (set.map(|_| count), open && !end.certain)
                }
                _ => (set, open),
            };
            // A tail call that sets no argument passes on every argument of
            // its caller, the variadic ones too.
            let fixed = Some(fixed)
                .filter(|fixed| *fixed != 0 && (*kind != CallKind::Tail || set.is_some()));
            // A word too many is never read where the caller removes the
            // arguments, and one too few gives a wrong value. Where the
            // callee removes them, it would move the stack too far.
            let stacked = (certain || !convention.callee_removes_arguments()).then_some(stacked);
            // An argument of 64 bits is there though registers are left.
            let beside_registers = certain
                && *convention == Convention::Fastcall
                && stacked.as_ref().is_some_and(|stacked| !stacked.is_empty());
            let in_memory = stacked
                .as_deref()
                .filter(|_| {
                    args.is_none()
                        && !registers.is_empty()
                        && set.max(fixed) != Some(registers.len())
                })
                .map_or(Vec::new(), |stacked| stacked::in_memory(stacked).to_vec());
            // What is stored where the convention has further arguments follows the named ones,
            // of which there is at least one.
            let further = stacked.clone().filter(|stacked| {
                args.is_none()
                    && certain
                    && !stacked.is_empty()
                    && in_memory.is_empty()
                    && convention.further_on_stack()
                    && set.max(fixed) < Some(registers.len())
            });
            if args.is_none()
                && let Some(count) = set
                    .max(fixed)
                    .or(beside_registers.then_some(0))
                    .filter(|count| *count <= registers.len())
                && let (Some(stacked), sure) = if count == registers.len() || beside_registers {
                    (stacked, certain && !(more && !registers.is_empty()))
                } else {
                    (Some(Vec::new()), true)
                }
            {
                *undecided |= !sure || open;
                let floats = held.filter(|_| end.is_none());
                let floats = floats.map(|held| held.floats(*convention));
                *floats_named |= floats.flatten().is_some();
                *undecided |= floats == Some(None);
                let in_floats = floats.flatten().unwrap_or(0);
                let in_floats = convention.float_arguments().iter().take(in_floats);
                *args = Some(
                    registers[..count]
                        .iter()
                        .map(|register| {
                            Expr::reg(*register, vlk_arch::arch::register_bits(isa, *register))
                        })
                        .chain(in_floats.map(|register| Expr::reg(*register, 64)))
                        .chain(stacked)
                        .collect(),
                );
            }
            // Nothing shows an argument, and the callee may take what is still in place:
            // the known parameters of the function are passed on.
            if args.is_none()
                && let Some(count) = at.and_then(|at| now.get(&at)?.untouched)
            {
                // How many are in place was counted in the registers of this function.
                let in_place = if *convention == own { count } else { 0 };
                let last = registers[..in_place]
                    .iter()
                    .rposition(|register| parameters.contains(register));
                // The last parameter is read as where the call goes, not passed to it,
                // unless the code put it back in its register for nothing else.
                let entered = at.and_then(|at| consumed.at_pointer_calls.get(&at)?.untouched);
                let set = last
                    .zip(at)
                    .and_then(|(last, at)| consumed.set.get(&(at, registers[last])));
                let called = last.filter(|last| {
                    holder == Some(registers[*last])
                        && (entered.is_some_and(|entered| *last < entered) || set == Some(&true))
                });
                let last = match called {
                    Some(called) => registers[..called]
                        .iter()
                        .rposition(|register| parameters.contains(register)),
                    None => last,
                };
                *undecided |= called.is_none() && set != Some(&false);
                *args = last
                    .map(|last| {
                        registers[..=last]
                            .iter()
                            .map(|register| {
                                let width = vlk_arch::arch::register_bits(isa, *register);
                                Expr::reg(*register, width)
                            })
                            .collect()
                    })
                    .or_else(|| called.map(|_| Vec::new()));
            }
            if args.is_none() && told.is_some() {
                *undecided |= open;
                *args = Some(Vec::new());
            }
            // Where every argument goes on the stack, the registers say
            // nothing of them.
            if args.is_none()
                && used
                && !registers.is_empty()
                && !registers.iter().any(|register| written.contains(register))
            {
                *args = Some(Vec::new());
            }
            if let Some(closure) = closure.take() {
                *undecided |= args.is_none();
                let args = args.get_or_insert_default();
                let floats = convention.float_arguments();
                let in_registers = args.iter().take_while(|arg| {
                    matches!(arg, Expr::Reg { index, .. }
                        if registers.contains(index) || floats.contains(index))
                });
                args.insert(in_registers.count(), closure);
            }
            if let Some(further) = further
                && let Some(first) = registers.first()
            {
                let args = args.get_or_insert_default();
                if args.is_empty() {
                    args.push(Expr::reg(
                        *first,
                        vlk_arch::arch::register_bits(isa, *first),
                    ));
                }
                args.extend(further);
                *undecided = true;
            }
            if !in_memory.is_empty() {
                *undecided |= !certain;
                args.get_or_insert_default().extend(in_memory);
            }
            if let Some(address) = result_address {
                args.get_or_insert_default().push(address.clone());
                *result_address_known = true;
            }
            let address = at.filter(|at| !ir.calls.pointer_calls.contains_key(at));
            if let Some(at) = address
                && let Some(sure) = consumed.addresses_at_pointers.get(&at)
                && pass_address(*convention, args, undecided, *sure)
            {
                *result_address_known = true;
                ir.calls.result_addresses.insert(at);
            }
            used = false;
            written.clear();
            addressed.clear();
            entered.follow(stmt, word);
        }
    }
}

/// A call through a pointer to a declared function.
pub(super) struct DeclaredCall {
    position: usize,
    at: u64,
    function: CType,
    /// What it passes, where that is known, with the declaration of a function that takes or
    /// returns a structure.
    passed: Option<(Option<DeclaredSignature>, PointerArguments)>,
}

impl DeclaredCall {
    pub(super) fn arguments(self) -> Option<(u64, PointerArguments)> {
        Some((self.at, self.passed?.1))
    }
}

/// Those calls of the entry block, but for the ones whose declaration is known already. Where
/// the function was `rewritten` other variables may hold what was in the registers.
pub(super) fn declared_calls(
    ir: &FunctionIr,
    image: &vlk_loader::loader::Image,
    declared: Option<&Declared>,
    rewritten: bool,
) -> Vec<DeclaredCall> {
    let mut calls = Vec::new();
    let (Some(declared), Some(block)) = (declared, ir.code.blocks.first()) else {
        return calls;
    };
    let word = u32::from(vlk_arch::arch::pointer_bits(ir.isa));
    let mut entered = Entered::default();
    for (position, stmt) in block.stmts.iter().enumerate() {
        if let Some(at) = stmt
            .at
            .filter(|at| !ir.calls.pointer_calls.contains_key(at))
            && let Some(call) = stmt.call()
            && let Call {
                target: None,
                through: Some(through),
                ..
            } = call
            && let Some(through) = entered.terms(through, word)
            && let Some(function) =
                declared_function(&through, declared, ir.declaration.convention, ir.isa)
        {
            calls.push(DeclaredCall {
                position,
                at,
                passed: declared_arguments(image, declared, &function, call, rewritten),
                function,
            });
        }
        entered.follow(stmt, word);
    }
    calls
}

/// The convention `call` follows where the function it reaches has the type `function`: on
/// x86-64 a type may name another than the platform's, whatever that of the caller is.
fn convention_named(
    image: &vlk_loader::loader::Image,
    function: &CType,
    call: &Call,
) -> Convention {
    match function {
        _ if image.isa != vlk_base::target::Isa::X86_64 => call.convention,
        CType::Function {
            convention: named @ (Convention::SysV | Convention::Win64),
            ..
        } => *named,
        _ => Convention::of(image.isa, image.format, false),
    }
}

/// What [`DeclaredCall::passed`] has for `call` of a function of the type `function`.
fn declared_arguments(
    image: &vlk_loader::loader::Image,
    declared: &Declared,
    function: &CType,
    call: &Call,
    rewritten: bool,
) -> Option<(Option<DeclaredSignature>, PointerArguments)> {
    use crate::conventions::declared::{
        callee_declaration, has_aggregate, has_wide_scalar, integers_passed, pointed,
    };
    let convention = convention_named(image, function, call);
    // The registers another convention passes arguments in may be gone.
    if rewritten && convention != call.convention {
        return None;
    }
    let types = pointed(image, &declared.types, function, convention)?;
    let plain = callee_declaration(&types);
    let scalars =
        !convention.splits_wide_arguments() && !has_aggregate(&types) && !has_wide_scalar(&types);
    let composite = super::abi::pointed_composite(&types, &declared.unit);
    if !rewritten && let Some(signature) = composite.as_ref().or(scalars.then_some(&plain)) {
        let abi = signature.abi.as_ref().ok()?;
        let none = |_: &[Expr]| Vec::new();
        let values = super::composites::passed(image, call.kind, convention, abi, none)?;
        let arguments = PointerArguments {
            values,
            convention,
            renamed: false,
        };
        return Some((composite, arguments));
    }
    let registers = integers_passed(&types, plain.abi.as_ref().ok()?)?;
    let whole = |register| Expr::reg(register, vlk_arch::arch::register_bits(image.isa, register));
    let arguments = PointerArguments {
        values: registers.into_iter().map(whole).collect(),
        convention,
        renamed: rewritten,
    };
    Some((None, arguments))
}

/// Gives each of them the arguments the declaration has, whatever the code shows it to pass.
/// Where the function was `rewritten` a list is only cut short: what sets a register no list
/// has may be gone.
pub(super) fn pass_declared(
    ir: &mut FunctionIr,
    image: &vlk_loader::loader::Image,
    declared: Option<&Declared>,
    rewritten: bool,
) {
    for found in declared_calls(ir, image, declared, rewritten) {
        let Some(call) = ir.code.blocks[0].stmts[found.position].call_mut() else {
            continue;
        };
        let Some((signature, arguments)) = found.passed else {
            // What is no integer may be in a register no list shows.
            if let CType::Function { params, .. } = &found.function {
                let shown = |ty: &CType| ty.integer().is_some() || ty.is_pointer();
                call.undecided |= convention_named(image, &found.function, call) != call.convention
                    || !params.iter().all(shown);
            }
            continue;
        };
        let PointerArguments {
            values,
            convention,
            renamed,
        } = arguments;
        let count = values.len();
        call.convention = convention;
        match &mut call.args {
            Some(args) if renamed && !call.floats_named && args.len() >= count => {
                args.truncate(count);
            }
            Some(_) if renamed => {}
            args => *args = Some(values),
        }
        if call.args.as_ref().is_some_and(|args| args.len() == count) {
            call.floats_named = true;
            call.undecided = false;
            call.result_address_known = call.convention.indirect_result().is_some();
        }
        if let (Some(signature), Some(declared)) = (signature, declared) {
            super::callees::define(ir, &declared.unit);
            ir.calls.pointer_signatures.insert(found.at, signature);
        }
        ir.calls.result_addresses.remove(&found.at);
        ir.calls.pointer_calls.insert(found.at, found.function);
    }
}

/// What the statements of a block so far left in the registers, in terms of the registers as
/// it was entered.
#[derive(Default)]
struct Entered {
    values: FxHashMap<RegisterIndex, Expr>,
    touched: FxHashSet<RegisterIndex>,
}

impl Entered {
    fn terms(&self, expr: &Expr, word: u32) -> Option<Expr> {
        in_entry_terms(expr, word, &self.values, &self.touched)
    }

    fn follow(&mut self, stmt: &Stmt, word: u32) {
        let value = match &stmt.kind {
            StmtKind::Assign { dest, value, .. } => {
                self.terms(value, word).map(|value| (dest.index, value))
            }
            _ => None,
        };
        for register in vlk_ir::ir::visit::statement_writes(stmt) {
            self.values.remove(&register);
            self.touched.insert(register);
        }
        self.values.extend(value);
    }
}

/// `expr` in terms of the registers as the function was entered, where it
/// reads only those, constants, and registers `values` gives in such terms,
/// through additions and loads.
fn in_entry_terms(
    expr: &Expr,
    word: u32,
    values: &FxHashMap<RegisterIndex, Expr>,
    touched: &FxHashSet<RegisterIndex>,
) -> Option<Expr> {
    let expr = vlk_ir::ir::visit::unmasked(expr, word);
    match expr {
        Expr::Const(..) => Some(expr.clone()),
        Expr::Reg { index, .. } => values
            .get(index)
            .cloned()
            .or_else(|| (!touched.contains(index)).then(|| expr.clone())),
        Expr::Load {
            addr,
            width,
            signed,
        } => Some(Expr::Load {
            addr: Box::new(in_entry_terms(addr, word, values, touched)?),
            width: *width,
            signed: *signed,
        }),
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
            ..
        } => Some(Expr::bin(
            BinOp::Add,
            in_entry_terms(lhs, word, values, touched)?,
            in_entry_terms(rhs, word, values, touched)?,
        )),
        _ => None,
    }
}

/// The function type the debug information declares for the pointer
/// `through`, written in the registers as the function was entered: a
/// parameter of the function, whose convention is `own`, a global, or a
/// member of a global structure or of one a parameter points to.
fn declared_function(
    through: &Expr,
    declared: &Declared,
    own: Convention,
    isa: vlk_base::target::Isa,
) -> Option<CType> {
    let parameter =
        |register| crate::conventions::declared::parameter_in(&declared.types, own, register);
    let word = vlk_arch::arch::pointer_bytes(isa);
    let pointer = match through {
        Expr::Reg { index, .. } => parameter(*index)?.clone(),
        Expr::Load { addr, width, .. } if *width == word => {
            let (base, offset) = match addr.as_ref() {
                Expr::Const(address, _) => {
                    let (global, ty, _) =
                        declared.unit.globals.iter().find(|(global, _, size)| {
                            address
                                .checked_sub(*global)
                                .is_some_and(|within| within < *size)
                        })?;
                    let pointer = if address == global {
                        ty.clone()
                    } else {
                        let structure = ty.structure()?;
                        let offset = i64::try_from(address - global).ok()?;
                        declared
                            .unit
                            .members
                            .iter()
                            .find(|member| {
                                member.structure == structure && member.offset == offset
                            })?
                            .ty
                            .clone()
                    };
                    return function(&pointer);
                }
                Expr::Reg { index, .. } => (*index, 0),
                Expr::Bin {
                    op: BinOp::Add,
                    lhs,
                    rhs,
                    ..
                } => match (lhs.as_ref(), rhs.as_ref()) {
                    (Expr::Reg { index, .. }, Expr::Const(offset, _)) => (*index, *offset as i64),
                    _ => return None,
                },
                _ => return None,
            };
            let structure = parameter(base)?;
            let structure = structure.pointee_struct()?;
            declared
                .unit
                .members
                .iter()
                .find(|member| member.structure == structure && member.offset == offset)?
                .ty
                .clone()
        }
        _ => return None,
    };
    function(&pointer)
}

fn function(pointer: &CType) -> Option<CType> {
    match pointer {
        CType::Pointer(function) => Some(function.as_ref().clone())
            .filter(|function| matches!(function, CType::Function { .. })),
        _ => None,
    }
}
