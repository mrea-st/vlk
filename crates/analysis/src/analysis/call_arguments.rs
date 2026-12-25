use rustc_hash::{FxHashMap, FxHashSet};

use crate::lift::pairs32::Declared;
use vlk_ir::ir::{BinOp, Block, Call, Expr, FunctionIr, Operation, Stmt, StmtKind};
use vlk_types::types::abi::LayoutKind;
use vlk_types::types::{CType, CallKind, Convention, Registers};

use super::abi;
use super::import_arguments::{AtPointerCall, at_pointer_calls, count_of};

mod closure;
mod stacked;

pub(crate) use stacked::{own_words, pass_on_stack, place_stacked};

/// Whether how many arguments the call of `number` takes depends on the second.
fn asks_operation(isa: vlk_base::target::Isa, convention: Convention, number: u64) -> bool {
    vlk_prototypes::prototypes::syscalls::called(isa, convention, number)
        .is_some_and(|call| call.name == "futex")
}

/// How many arguments, in registers or on the stack, the call of `number` takes.
/// `operation` is the second when it is a known constant: some calls take fewer
/// arguments for some operations.
fn system_call_arity(
    isa: vlk_base::target::Isa,
    convention: Convention,
    number: u64,
    operation: Option<u64>,
) -> Option<usize> {
    let call = vlk_prototypes::prototypes::syscalls::called(isa, convention, number);
    Some(match call {
        // futex(address, operation, value): waking takes no more, and
        // waiting takes a timeout. The operation's low bits say which.
        Some(call) if call.name == "futex" && operation.map(|op| op & 0x7f) == Some(1) => 3,
        Some(call) if call.name == "futex" && operation.map(|op| op & 0x7f) == Some(0) => 4,
        Some(call) => call.arguments,
        // A MIPS system call that is not known is given every register,
        // so that a function that only makes the call keeps its parameters.
        None if matches!(
            convention,
            Convention::SyscallMips | Convention::SyscallMips64
        ) =>
        {
            convention.arguments().len() - 1
        }
        None => return None,
    })
}

/// The registers with the arguments of the call of `number`.
pub(crate) fn system_call_arguments(
    isa: vlk_base::target::Isa,
    convention: Convention,
    number: u64,
    operation: Option<u64>,
) -> Option<&'static [u16]> {
    let registers = convention.arguments();
    let arity = system_call_arity(isa, convention, number, operation)?;
    registers.get(1..(arity + 1).min(registers.len()))
}

/// As [`system_call`], where the constants `known` before it tell the number and how
/// many arguments the call takes.
pub(crate) fn system_call_with(
    isa: vlk_base::target::Isa,
    convention: Convention,
    known: impl Fn(u16) -> Option<u64>,
) -> Option<Vec<Expr>> {
    let registers = convention.arguments();
    let number = known(*registers.first()?)?;
    let operation = registers.get(2).and_then(|second| known(*second));
    if operation.is_none() && asks_operation(isa, convention, number) {
        return None;
    }
    system_call(isa, convention, number, operation)
}

/// The number of a system call and its arguments, as it reads them.
pub(crate) fn system_call(
    isa: vlk_base::target::Isa,
    convention: Convention,
    number: u64,
    operation: Option<u64>,
) -> Option<Vec<Expr>> {
    let registers = convention.arguments();
    let arity = system_call_arity(isa, convention, number, operation)?;
    let named = &registers[..(arity + 1).min(registers.len())];
    let words = (registers.len()..=arity).filter_map(|place| {
        let at = i64::try_from(place - registers.len()).ok()? * convention.stack_slot_bytes();
        crate::lift::stack_argument(CallKind::Syscall, convention, isa, at)
    });
    Some(
        named
            .iter()
            .map(|register| Expr::reg(*register, vlk_arch::arch::register_bits(isa, *register)))
            .chain(words)
            .collect(),
    )
}

/// The registers `expr` uses other than as the address of a load.
pub(crate) fn collect_used(expr: &Expr, out: &mut FxHashSet<u16>) {
    match expr {
        Expr::Load { addr, .. } => match addr.as_ref() {
            Expr::Reg { .. } => {}
            Expr::Bin {
                op: BinOp::Add,
                lhs,
                rhs,
                ..
            } if matches!(lhs.as_ref(), Expr::Reg { .. })
                && matches!(rhs.as_ref(), Expr::Const(..)) => {}
            other => collect_used(other, out),
        },
        Expr::Reg { index, .. } => {
            out.insert(*index);
        }
        other => {
            for child in vlk_ir::ir::visit::children(other) {
                collect_used(child, out);
            }
        }
    }
}

/// The registers the target of a call uses. The one it is loaded from holds a table and
/// is used, while the one the table is loaded from holds the object the call is given.
pub(super) fn collect_used_by_target(through: &Expr, out: &mut FxHashSet<u16>) {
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
) -> FxHashSet<u16> {
    let mut incoming: FxHashSet<u16> = ir.params.iter().map(|param| param.index).collect();
    if ir.convention == Convention::Win64
        && let Some(types) = types.filter(|types| !abi::has_aggregate(types))
    {
        for (register, layout) in ir.convention.arguments().iter().zip(&types.param_layouts) {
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

type Constants = FxHashMap<u16, u64>;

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
    entering: &[Vec<usize>],
    left: &[Constants],
    block: usize,
    register: u16,
) -> Option<u64> {
    let Some((first, rest)) = entering[block].split_first() else {
        return None;
    };
    if block == 0 {
        return None;
    }
    let Some(value) = left[*first].get(&register).copied() else {
        return None;
    };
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
    writes: FxHashSet<(u64, u16)>,
    /// What each call that does not tell passes on the stack, by its address.
    stacked: FxHashMap<u64, stacked::Passed>,
    /// What the argument registers hold at each call through a pointer, by its address.
    at_pointer_calls: FxHashMap<u64, AtPointerCall>,
    /// Whether anything read what the block of a call wrote for it to an argument
    /// register, by the address of the call and the register.
    set: FxHashMap<(u64, u16), bool>,
    /// The address each call that does not tell its arguments passes for a result in
    /// memory, by the address of the call.
    result_addresses: FxHashMap<u64, Expr>,
    /// How many integer registers a call of an import passes, by the address of the call,
    /// where the other calls of it tell.
    counts: FxHashMap<u64, usize>,
    /// The registers of the parameters the function is declared with, read or not.
    declared: Registers,
}

pub(super) fn consumed_writes(
    ir: &mut FunctionIr,
    program: Option<&crate::analysis::Program>,
) -> Consumed {
    closure::pass(ir, |stmt| {
        program.is_some_and(|program| crate::lift::called(program.image(), stmt).is_some())
    });
    let stacked = stacked::decide(ir, program);
    let mut consumed = FxHashSet::default();
    let mut set = FxHashMap::default();
    for block in &ir.blocks {
        let mut last: FxHashMap<u16, u64> = FxHashMap::default();
        let mut read_since: FxHashMap<u16, bool> = FxHashMap::default();
        for stmt in &block.stmts {
            let mut reads = FxHashSet::default();
            match stmt {
                Stmt {
                    kind: StmtKind::Call(Call { through, .. }),
                    ..
                } => {
                    if let Some(through) = through {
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
    Consumed {
        writes: consumed,
        stacked,
        set,
        at_pointer_calls: program.map_or_else(FxHashMap::default, |program| {
            at_pointer_calls(program.image(), ir)
        }),
        result_addresses: program
            .map_or_else(FxHashMap::default, |program| result_addresses(program, ir)),
        counts: program.map_or_else(FxHashMap::default, |program| {
            let stmts = ir.blocks.iter().flat_map(|block| &block.stmts);
            stmts
                .filter(|stmt| matches!(&stmt.kind, StmtKind::Call(Call { args: None, .. })))
                .filter_map(|stmt| Some((stmt.at?, count_of(program, stmt)?)))
                .collect()
        }),
        declared: program
            .and_then(|program| super::summary::declared_registers(program, ir.addr))
            .unwrap_or_default(),
    }
}

fn result_addresses(program: &crate::analysis::Program, ir: &FunctionIr) -> FxHashMap<u64, Expr> {
    let address = |stmt: &Stmt| {
        let StmtKind::Call(Call {
            args: None,
            convention,
            ..
        }) = &stmt.kind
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
    let stmts = ir.blocks.iter().flat_map(|block| &block.stmts);
    stmts.filter_map(address).collect()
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
    let own = ir.convention;
    // Only the operation of a system call is looked up in the blocks
    // before its own.
    let left = constants_left(&ir.blocks);
    let entering = vlk_ir::ir::cfg::Cfg::normal(&ir.blocks).predecessors;
    let now = image.map_or_else(FxHashMap::default, |image| at_pointer_calls(image, ir));
    let parameters: FxHashSet<u16> = ir
        .params
        .iter()
        .map(|param| param.index)
        .chain(consumed.declared.iter())
        .collect();
    // What each block leaves written, for the blocks it jumps to: a call
    // can follow, as in an epilogue shared by tail calls.
    let mut exits: Vec<FxHashSet<u16>> = vec![FxHashSet::default(); ir.blocks.len()];
    let mut pointer_calls = Vec::new();
    for (position, block) in ir.blocks.iter_mut().enumerate() {
        let mut written = if position == 0 && ir.convention == Convention::Win64 {
            incoming.clone()
        } else if position > 0
            && let Some((first, rest)) = entering[position].split_first()
            && entering[position]
                .iter()
                .all(|previous| *previous < position)
        {
            exits[*first]
                .iter()
                .filter(|register| rest.iter().all(|other| exits[*other].contains(register)))
                .copied()
                .collect()
        } else {
            FxHashSet::default()
        };
        let mut constants = Constants::default();
        let mut touched: FxHashSet<u16> = FxHashSet::default();
        // What the entry block left in registers, in terms of the registers
        // as the function was entered, for a call through one.
        let mut entry_values: FxHashMap<u16, Expr> = FxHashMap::default();
        // Whether the block wrote a register since the previous call only
        // for a later statement to read.
        let mut used = false;
        // The registers written since the previous call that a load took its address from.
        let mut addressed: FxHashSet<u16> = FxHashSet::default();
        for stmt in &mut block.stmts {
            let (stacked, certain) = match (&stmt.kind, stmt.at) {
                (StmtKind::Call(call), Some(at)) => {
                    let passed = consumed.stacked.get(&at);
                    passed.map_or((Vec::new(), true), |passed| {
                        (passed.loads(isa, call), passed.certain)
                    })
                }
                _ => (Vec::new(), true),
            };
            // What a call writes, it writes after it reads its arguments.
            let writes = vlk_ir::ir::visit::statement_writes(stmt);
            if !matches!(&mut stmt.kind, StmtKind::Call(_)) {
                let value = match &mut stmt.kind {
                    StmtKind::Assign { value, .. } if position == 0 => {
                        in_entry_terms(value, word, &entry_values, &touched)
                    }
                    _ => None,
                };
                touched.extend(writes.iter().copied());
                for register in &writes {
                    entry_values.remove(register);
                }
                if let (
                    Stmt {
                        kind: StmtKind::Assign { dest, .. },
                        ..
                    },
                    Some(value),
                ) = (&*stmt, value)
                {
                    entry_values.insert(dest.index, value);
                }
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
            let fixed = variadic_fixed_arguments(
                image.and_then(|image| vlk_prototypes::prototypes::called(image, stmt)),
            );
            let result_address = stmt.at.and_then(|at| consumed.result_addresses.get(&at));
            let Stmt {
                at,
                kind:
                    StmtKind::Call(Call {
                        kind,
                        convention,
                        args,
                        closure,
                        through,
                        undecided,
                        ..
                    }),
            } = stmt
            else {
                let mut reads = FxHashSet::default();
                for operand in stmt.operands() {
                    collect_used(operand, &mut reads);
                }
                for read in reads {
                    written.remove(&read);
                }
                addressed.extend(written.iter().copied().filter(|register| {
                    vlk_ir::ir::visit::statement_reads_register(stmt, *register)
                }));
                let at = stmt.at;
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
                    addressed.remove(&register);
                    if at.is_some_and(|at| consumed.writes.contains(&(at, register))) {
                        used = true;
                    } else if undefined {
                        written.remove(&register);
                    } else {
                        written.insert(register);
                    }
                }
                continue;
            };
            if let Some(through) = through {
                let mut read = FxHashSet::default();
                collect_used_by_target(through, &mut read);
                written.retain(|register| !read.contains(register));
            }
            let registers = convention.arguments();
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
                            (!touched.contains(second))
                                .then(|| carried_constant(&entering, &left, position, *second))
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
                .and_then(|through| in_entry_terms(through, word, &entry_values, &touched));
            // The parameter that holds where the call goes, in Go through its closure.
            let holder = match &through {
                Some(Expr::Load { addr, .. }) if convention.go_registers() => match **addr {
                    Expr::Reg { index, .. } => Some(index),
                    _ => None,
                },
                Some(Expr::Reg { index, .. }) => Some(*index),
                _ => None,
            };
            let declared = through.zip(declared).and_then(|(through, declared)| {
                declared_function(&through, declared, *convention, isa)
            });
            if let (Some(function), Some(at)) = (&declared, &at) {
                pointer_calls.push((*at, function.clone()));
            }
            let declared = declared.and_then(|function| match function {
                CType::Function { params, .. } => Some(params.len()),
                _ => None,
            });
            let last = |among: &[u16], shows: &dyn Fn(&u16) -> bool| {
                let last = among
                    .iter()
                    .rposition(|register| shows(register) && written.contains(register));
                last.map(|last| last + 1)
            };
            let count = at.and_then(|at| consumed.counts.get(&at));
            let set =
                last(registers, &|_| true).map(|set| count.map_or(set, |count| set.min(*count)));
            // Every path to a call sets its arguments: none lies after a register that a
            // call left changed, unless the code sets it for nothing but the call.
            let known = at
                .and_then(|at| consumed.at_pointer_calls.get(&at))
                .map_or(registers.len(), |call| call.known.min(registers.len()));
            let only_set = last(registers, &|register| !addressed.contains(register));
            let cut = set > Some(known) && only_set <= Some(known);
            let set = if cut {
                last(&registers[..known], &|_| true)
            } else {
                set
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
                        && declared.is_none()
                        && !registers.is_empty()
                        && set.max(fixed) != Some(registers.len())
                })
                .map_or(Vec::new(), |stacked| stacked::in_memory(stacked).to_vec());
            if args.is_none()
                && let Some(count) = declared
                    .or(set.max(fixed))
                    .or(beside_registers.then_some(0))
                    .filter(|count| *count <= registers.len())
                && let (Some(stacked), sure) =
                    if declared.is_none() && (count == registers.len() || beside_registers) {
                        (stacked, certain)
                    } else {
                        (Some(Vec::new()), true)
                    }
            {
                *undecided |= !sure || cut;
                *args = Some(
                    registers[..count]
                        .iter()
                        .map(|register| {
                            Expr::reg(*register, vlk_arch::arch::register_bits(isa, *register))
                        })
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
                    .zip(*at)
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
            if !in_memory.is_empty() {
                *undecided |= !certain;
                args.get_or_insert_default().extend(in_memory);
            }
            if let Some(address) = result_address {
                args.get_or_insert_default().push(address.clone());
            }
            used = false;
            written.clear();
            addressed.clear();
            for register in &writes {
                entry_values.remove(register);
            }
            touched.extend(writes);
        }
        exits[position] = written;
    }
    ir.pointer_calls.extend(pointer_calls);
}

/// `expr` in terms of the registers as the function was entered, where it
/// reads only those, constants, and registers `values` gives in such terms,
/// through additions and loads.
fn in_entry_terms(
    expr: &Expr,
    word: u32,
    values: &FxHashMap<u16, Expr>,
    touched: &FxHashSet<u16>,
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
/// `through`, written in the registers as the function was entered, where
/// the call passes each parameter in an integer register: a parameter, a
/// global, or a member of a global structure or of one a parameter points
/// to.
fn declared_function(
    through: &Expr,
    declared: &Declared,
    convention: Convention,
    isa: vlk_base::target::Isa,
) -> Option<CType> {
    let registers = convention.arguments();
    let in_registers = |ty: &CType| ty.integer().is_some() || ty.is_pointer();
    let parameter = |register: u16| {
        let position = registers
            .iter()
            .position(|argument| *argument == register)?;
        let leading = declared.types.params.get(..=position)?;
        leading
            .iter()
            .all(|(_, ty)| ty.as_ref().is_some_and(in_registers))
            .then(|| leading[position].1.clone())
            .flatten()
    };
    let word = vlk_arch::arch::pointer_bytes(isa);
    let pointer = match through {
        Expr::Reg { index, .. } => parameter(*index)?,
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
                    return function(&pointer, registers.len(), in_registers);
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
    function(&pointer, registers.len(), in_registers)
}

fn function(
    pointer: &CType,
    registers: usize,
    in_registers: impl Fn(&CType) -> bool,
) -> Option<CType> {
    let CType::Pointer(function) = pointer else {
        return None;
    };
    let CType::Function {
        params,
        variadic: false,
        ..
    } = function.as_ref()
    else {
        return None;
    };
    (params.len() <= registers && params.iter().all(in_registers))
        .then(|| function.as_ref().clone())
}
