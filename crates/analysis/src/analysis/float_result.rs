use std::collections::BTreeSet;
use vlk_arch::arch::RegisterIndex;

use rustc_hash::{FxHashMap, FxHashSet};

use vlk_base::target::Isa;
use vlk_ir::ir::cfg::{Cfg, Place, analysis, forward_on_known_ways, replace, visit};
use vlk_ir::ir::visit::statement_writes_register;
use vlk_ir::ir::{Block, Call, Expr, Operation, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_program::program::{FloatHeld, FloatOfCall, FloatsShown, Program, ReadAfterCalls};
use vlk_prototypes::prototypes;
use vlk_types::types::{CType, Precision};

use super::results::left_alone_by_callers;

/// The register the code of a function shows to return a float in. ARM code tells too
/// little of a value's precision, and i386 code returns one on the x87 stack.
pub(super) fn float_return_slot(image: &Image) -> Option<RegisterIndex> {
    vlk_types::types::Convention::of(image.isa, image.format, false)
        .float_result()
        .filter(|_| !matches!(image.isa, Isa::Arm32 | Isa::I386))
}

/// The integer return register may hold what the function used last to reach memory, so
/// where its body does not decide, its callers do, as they do for an argument it returns as it
/// got it. A float the ABI has no register for is returned as integer bits.
pub(super) fn float_result_of(
    blocks: &[Block],
    program: &Program,
    addr: u64,
    callee_float: &dyn Fn(u64) -> u8,
) -> Option<Precision> {
    let image = program.image();
    let blocks = &without_clearing(image, addr, blocks);
    let slot = float_return_slot(image);
    let returned = super::results::kept::returned_arguments(program, addr);
    let argument = returned.iter().find(|(kept, _)| Some(*kept) == slot);
    if let Some((_, precision)) = argument
        && !super::results::first_integer_read(program, addr)
    {
        return Some(precision.unwrap_or(Precision::Double));
    }
    let read = || {
        let after_calls =
            |register| read_after_calls(program, addr, register, &mut FxHashSet::default());
        float_return_slot(image).is_some_and(after_calls) && !after_calls(vlk_arch::arch::RETURN)
    };
    let ignored = || {
        float_return_slot(image)
            .is_some_and(|slot| left_alone_by_callers(program, addr, slot, vlk_arch::arch::RETURN))
    };
    let integer_ignored = |slot| left_alone_by_callers(program, addr, vlk_arch::arch::RETURN, slot);
    let serving = |results, last| {
        let ignored = |slot| last || integer_ignored(slot);
        serving(blocks, image, addr, callee_float, results, ignored)
    };
    in_registers(
        image,
        float_result_read(blocks, image, callee_float, read, ignored, serving),
    )
}

/// The float the function at `addr` returns in a register, as far as its code alone tells.
pub(crate) fn float_result_shown(
    blocks: &[Block],
    image: &Image,
    addr: u64,
    callee_float: &dyn Fn(u64) -> u8,
) -> Option<Precision> {
    let blocks = &without_clearing(image, addr, blocks);
    let serving = |results, last| serving(blocks, image, addr, callee_float, results, |_| last);
    in_registers(
        image,
        float_result_read(blocks, image, callee_float, || false, || false, serving),
    )
}

fn without_clearing<'a>(
    image: &Image,
    addr: u64,
    blocks: &'a [Block],
) -> std::borrow::Cow<'a, [Block]> {
    let convention = vlk_types::types::Convention::of(image.isa, image.format, false);
    super::results::cleared::without_clearing(image, addr, convention, blocks)
}

fn in_registers(image: &Image, float: Option<Precision>) -> Option<Precision> {
    float.filter(|precision| {
        image
            .float_abi
            .in_registers(u64::from(precision.bits() / 8))
    })
}

/// Which return register of the function at `addr` holds a value that serves nothing else.
/// `integer_ignored` tells whether the integer one is no result where the function makes the
/// other, given that: its callers leave it alone, or the float is computed last.
fn serving(
    blocks: &[Block],
    image: &Image,
    addr: u64,
    callee_float: &dyn Fn(u64) -> u8,
    results: CallResults,
    integer_ignored: impl Fn(RegisterIndex) -> bool,
) -> Option<Returned> {
    let slot = float_return_slot(image)?;
    let integers = crate::lift::language_convention(image, addr).integer_results();
    let mut registers = vec![vlk_arch::arch::RETURN, slot];
    registers.extend(integers.iter().skip(1));
    let made = made_to_return(
        image,
        super::summary::whole(image, addr, blocks),
        addr,
        &registers,
        &|stmt| {
            returned_precision(image, stmt, callee_float).map(|_| match results {
                CallResults::Returned => vec![slot],
                CallResults::Dropped => Vec::new(),
            })
        },
    )?;
    // What a call or an instruction made for another value leaves in the integer
    // register may be nobody's result; a float the function itself puts in the register
    // for nothing else is one.
    match made[..2] {
        [Made::Own, Made::Nothing] => Some(Returned::Integer),
        [_, Made::Nothing] => None,
        [Made::Nothing, _] => Some(Returned::Float),
        [Made::Beside | Made::Call, Made::Own] => integer_ignored(slot).then_some(Returned::Float),
        _ => None,
    }
}

/// Whether a caller of the function at `addr` reads what the function leaves in
/// `register`, right after a call or where it ends in one after its own calls.
fn read_after_calls(
    program: &Program,
    addr: u64,
    register: RegisterIndex,
    seen: &mut FxHashSet<u64>,
) -> bool {
    seen.insert(addr)
        && crate::lift::transfers::callers(program, addr)
            .iter()
            .any(|&caller| {
                let Some(shown) = super::body_shown::of_code(program, caller) else {
                    return false;
                };
                let after = &shown.after_calls;
                after.read.binary_search(&(addr, register)).is_ok()
                    || after.handed_on.binary_search(&(addr, register)).is_ok()
                        && read_after_calls(program, caller, register, seen)
            })
}

/// What `blocks` do after their calls with the registers a result may be in.
pub(super) fn after_calls(image: &Image, blocks: &[Block]) -> ReadAfterCalls {
    use vlk_ir::ir::visit::{reads_register, statement_writes_register};
    use vlk_types::types::CallKind;
    let mut read = BTreeSet::new();
    let mut handed_on = BTreeSet::new();
    let slot = float_return_slot(image);
    for register in slot.into_iter().chain([vlk_arch::arch::RETURN]) {
        for block in blocks {
            let mut called = None;
            for stmt in &block.stmts {
                if let StmtKind::Call(call) = &stmt.kind {
                    let target = call.target.filter(|_| call.through.is_none());
                    called = target.filter(|_| call.kind == CallKind::Invoke);
                    if call.kind == CallKind::Tail {
                        handed_on.extend(target.map(|target| (target, register)));
                    }
                    continue;
                }
                let Some(callee) = called else {
                    continue;
                };
                // Every return names the integer register, whatever the function
                // returns: it hands on what the call left.
                if matches!(&stmt.kind, StmtKind::Ret { .. }) {
                    handed_on.insert((callee, register));
                    continue;
                }
                // A write of one half of the register reads the other only to keep it.
                let written = statement_writes_register(stmt, register);
                if stmt.operands().into_iter().any(|operand| {
                    super::import_arguments::used_as(operand, register).is_some()
                        || !written && reads_register(operand, register)
                }) {
                    read.insert((callee, register));
                }
                if written {
                    called = None;
                }
            }
        }
    }
    ReadAfterCalls {
        read: read.into_iter().collect(),
        handed_on: handed_on.into_iter().collect(),
    }
}

/// What the floats that the calls of a function return tell of its own result.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum CallResults {
    /// One left in the register is the result, as one computed there is.
    Returned,
    /// Nothing, as no caller reads the register.
    Dropped,
}

/// Which register holds what a function returns.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Returned {
    Integer,
    Float,
}

/// Who makes a value that serves nothing but the return of a function.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Made {
    /// There is no such value.
    Nothing,
    /// An instruction leaves it that makes a value the function uses as well, as a division
    /// leaves the quotient beside the remainder and a product its low word beside the high.
    Beside,
    /// A call leaves it.
    Call,
    /// The function's own code does.
    Own,
}

impl Made {
    /// Whether the code shows the value to be returned.
    pub fn shown(self) -> bool {
        self > Made::Beside
    }
}

/// Who makes the values `ir` leaves in each of `registers` that serve nothing but its return: a
/// counter, an address, a part of one or the bits another result is made of may be left in one,
/// and a pop that only frees the stack fills the integer one. What a call of the function at
/// `addr` itself leaves tells nothing; `float_call` lists the results in float registers of one
/// that returns such, which leaves no integer.
pub(super) fn made_to_return(
    image: &Image,
    mut ir: vlk_ir::ir::FunctionIr,
    addr: u64,
    registers: &[RegisterIndex],
    float_call: &dyn Fn(&Stmt) -> Option<Vec<RegisterIndex>>,
) -> Option<Vec<Made>> {
    let results = registers.iter().map(|&register| Expr::reg(register, 64));
    super::lifted::set_returns(
        &mut ir.code.blocks,
        &Expr::apply(Operation::Results, results.collect()),
    );
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let at_stack = |addr: &Expr| matches!(addr, Expr::Reg { index, .. } if *index == sp);
    let pushed = pushes_result(&ir.code.blocks, sp);
    let ssa = crate::ssa::build(&ir)?;
    let mut sources: FxHashMap<RegisterIndex, Vec<RegisterIndex>> = FxHashMap::default();
    for phi in ssa.phis.iter().flatten() {
        sources.insert(phi.value, phi.args.clone());
    }
    let joined: FxHashSet<RegisterIndex> = sources.keys().copied().collect();
    // The values the function makes, but the ones that free the stack.
    let mut made: FxHashMap<RegisterIndex, Made> = FxHashMap::default();
    // The values each instruction leaves in registers, and whether it only loads them.
    let mut together: FxHashMap<(usize, u64), Vec<(RegisterIndex, bool)>> = FxHashMap::default();
    let mut held: FxHashMap<RegisterIndex, &Expr> = FxHashMap::default();
    // The single in a temporary that a double holds the value of, as the instruction left both.
    let mut kept: FxHashMap<RegisterIndex, RegisterIndex> = FxHashMap::default();
    let mut returned: Vec<Vec<RegisterIndex>> = vec![Vec::new(); registers.len()];
    let mut pending = Vec::new();
    for (block, body) in ssa.ir.code.blocks.iter().enumerate() {
        for (position, stmt) in body.stmts.iter().enumerate() {
            match stmt {
                Stmt {
                    kind:
                        StmtKind::Ret {
                            value: Expr::Apply { args, .. },
                            ..
                        },
                    ..
                } => {
                    for (values, arg) in returned.iter_mut().zip(args) {
                        vlk_ir::ir::visit::for_each_expr_read(arg, &mut |value| values.push(value));
                    }
                }
                Stmt {
                    kind: StmtKind::Assign { dest, value, .. },
                    at,
                } => {
                    let whole = match value {
                        Expr::Reg { index, .. } => held.get(index).copied().unwrap_or(value),
                        value => value,
                    };
                    if let Expr::Apply {
                        op:
                            Operation::FloatConvert {
                                from: Precision::Single,
                                to: Precision::Double,
                            },
                        args,
                    } = value
                        && let [Expr::Reg { index, .. }] = &args[..]
                        && ssa.register_of(*index) >= vlk_ir::ir::TEMP_BASE
                    {
                        kept.insert(dest.index, *index);
                    }
                    if ssa.register_of(dest.index) >= vlk_ir::ir::TEMP_BASE {
                        held.insert(dest.index, whole);
                    } else if let Some(at) = at {
                        let loads = match whole {
                            Expr::SignExtend { value, .. } => value.as_ref(),
                            value => value,
                        };
                        let values = together.entry((block, *at)).or_default();
                        values.push((dest.index, matches!(loads, Expr::Load { .. })));
                    }
                    let mut read = Vec::new();
                    vlk_ir::ir::visit::for_each_expr_read(value, &mut |value| read.push(value));
                    // The words of a result of two registers are parts the lift takes.
                    let part = at.is_none()
                        && matches!(read[..], [whole] if made.get(&whole) == Some(&Made::Call));
                    sources.insert(dest.index, read);
                    let frees = pushed
                        && matches!(&ir.code.blocks[block].stmts[position].kind, StmtKind::Assign {
                            dest,
                            value: Expr::Load { addr, width: 8, .. },
                            ..
                        } if dest.index == vlk_arch::arch::RETURN && at_stack(addr));
                    let nothing = matches!(
                        value,
                        Expr::Apply {
                            op: Operation::Undefined,
                            ..
                        }
                    );
                    // The lift computes the address, and leaves no read of what it is made of.
                    let base = matches!(value, Expr::Const(base, _)
                    if super::results::addresses_memory(
                        image,
                        &ir.code.blocks,
                        ssa.register_of(dest.index),
                        (block, position),
                        *base,
                    ));
                    if !frees && !nothing && !base {
                        made.insert(dest.index, if part { Made::Call } else { Made::Own });
                    }
                }
                stmt => {
                    let mut read = Vec::new();
                    vlk_ir::ir::visit::for_each_read(stmt, |value| read.push(value));
                    let implicit = ssa.implicit_reads.get(&(block, position));
                    read.extend(implicit.into_iter().flatten().map(|(_, value)| *value));
                    let lifted = &ir.code.blocks[block].stmts[position];
                    if only_computes(image, lifted) {
                        let results = float_call(lifted).unwrap_or_else(|| {
                            let convention =
                                vlk_types::types::Convention::of(image.isa, image.format, false);
                            convention.integer_results().to_vec()
                        });
                        let defined = ssa.defined((block, position));
                        sources.extend(
                            defined
                                .filter(|value| results.contains(&ssa.register_of(*value)))
                                .map(|value| (value, read.clone())),
                        );
                    } else {
                        pending.extend(read);
                    }
                    let itself = matches!(stmt.call(), Some(Call { target: Some(target), .. })
                        if *target == addr);
                    let written = ssa.implicit_writes.get(&(block, position));
                    if itself {
                        continue;
                    }
                    if let Some(results) = float_call(&ir.code.blocks[block].stmts[position]) {
                        let defined = ssa.defined((block, position));
                        made.extend(
                            defined
                                .filter(|value| results.contains(&ssa.register_of(*value)))
                                .map(|value| (value, Made::Call)),
                        );
                    } else {
                        made.extend(
                            written
                                .into_iter()
                                .flatten()
                                .filter(|(register, _)| *register == vlk_arch::arch::RETURN)
                                .map(|(_, value)| (*value, Made::Call)),
                        );
                        let by = if matches!(&stmt.kind, StmtKind::Call(_)) {
                            Made::Call
                        } else {
                            Made::Own
                        };
                        vlk_ir::ir::visit::for_each_write(stmt, |value| {
                            made.insert(value, by);
                        });
                    }
                }
            }
        }
    }
    let made_of = |mut pending: Vec<RegisterIndex>| {
        let mut found = FxHashSet::default();
        while let Some(value) = pending.pop() {
            if found.insert(value) {
                pending.extend(sources.get(&value).into_iter().flatten());
            }
        }
        found
    };
    for block in &ssa.ir.code.blocks {
        pending.extend(case_addresses(block));
    }
    let used = made_of(pending);
    let sources_of: Vec<FxHashSet<RegisterIndex>> = returned.iter().cloned().map(made_of).collect();
    for values in together.values().filter(|values| values.len() > 1) {
        for &(value, loaded) in values {
            let register = ssa.register_of(value);
            // Loading a value is work of its own: what comes beside it is the address moved
            // on, or the other value of a pair. A vector is loaded for either of its halves.
            let half = vlk_arch::arch::high_half(ir.isa, register);
            if loaded && half.is_none() {
                continue;
            }
            let serves = |other: RegisterIndex| {
                let own = [register, ssa.register_of(other)];
                let mut results = registers.iter().zip(&sources_of);
                used.contains(&other)
                    || results
                        .any(|(result, sources)| !own.contains(result) && sources.contains(&other))
            };
            let beside = |other: RegisterIndex| {
                let other = ssa.register_of(other);
                other != register && (!loaded || half == Some(other))
            };
            let mut others = values.iter().map(|(other, _)| *other);
            if others.any(|other| beside(other) && serves(other))
                && let Some(by) = made.get_mut(&value)
            {
                *by = Made::Beside;
            }
        }
    }
    let maker = |(register, mut pending): (usize, Vec<RegisterIndex>)| {
        let serves_another = |value: RegisterIndex| {
            let mut others = sources_of.iter().enumerate();
            others.any(|(other, sources)| other != register && sources.contains(&value))
        };
        let mut seen = FxHashSet::default();
        let mut most = Made::Nothing;
        while let Some(value) = pending.pop() {
            if !seen.insert(value) {
                continue;
            }
            if joined.contains(&value) {
                pending.extend(&sources[&value]);
            } else if let Some(by) = made.get(&value)
                && ![Some(value), kept.get(&value).copied()]
                    .into_iter()
                    .flatten()
                    .any(|value| used.contains(&value) || serves_another(value))
            {
                most = most.max(*by);
            }
        }
        most
    };
    Some(returned.into_iter().enumerate().map(maker).collect())
}

/// Whether `stmt` calls a function of the compiler's runtime that does no more than compute
/// a number from numbers.
fn only_computes(image: &Image, stmt: &Stmt) -> bool {
    let number = |ty: &CType| ty.precision().is_some() || ty.integer().is_some();
    crate::lift::called(image, stmt)
        .and_then(|target| crate::conventions::runtime::callee_name(image, target))
        .and_then(|(name, _)| prototypes::runtime(name))
        .is_some_and(|prototype| {
            !prototype.params.is_empty()
                && prototype.params.iter().chain([&prototype.ret]).all(number)
        })
}

/// Whether the function at `addr` leaves a value made for nothing but its return in the float
/// register, and in the integer register only what it uses, as the bits of that float or the
/// address of a constant.
pub(crate) fn leaves_float_alone(image: &Image, addr: u64, blocks: &[Block]) -> bool {
    float_return_slot(image).is_some_and(|slot| {
        let registers = [vlk_arch::arch::RETURN, slot];
        let whole = super::summary::whole(image, addr, blocks);
        image.float_abi.in_registers(4)
            && made_to_return(image, whole, addr, &registers, &|_| None)
                .is_some_and(|made| made == [Made::Nothing, Made::Own])
    })
}

/// Whether the function at `addr` itself makes a value for nothing but its return in the
/// integer register.
pub(super) fn makes_integer(image: &Image, addr: u64, blocks: &[Block]) -> bool {
    float_return_slot(image).is_some_and(|slot| {
        let registers = [vlk_arch::arch::RETURN, slot];
        let whole = super::summary::whole(image, addr, blocks);
        made_to_return(image, whole, addr, &registers, &|_| None)
            .is_some_and(|made| made[0] == Made::Own)
    })
}

/// The entries of its table that a block ending in a switch still loads, and the addresses
/// made of them.
fn case_addresses(block: &Block) -> FxHashSet<RegisterIndex> {
    let mut entries = FxHashSet::default();
    let Some(Stmt {
        kind: StmtKind::Switch { index, .. },
        ..
    }) = block.stmts.last()
    else {
        return entries;
    };
    let reads = |value: &Expr| {
        let mut read = Vec::new();
        vlk_ir::ir::visit::for_each_expr_read(value, &mut |value| read.push(value));
        read
    };
    let assigned = block.stmts.iter().filter_map(|stmt| match &stmt.kind {
        StmtKind::Assign { dest, value, .. } => Some((dest.index, value, reads(value))),
        _ => None,
    });
    // What an entry is found by: the index and where the table is.
    let mut place = FxHashSet::from_iter(reads(index));
    for (dest, _, read) in assigned.clone().rev() {
        if place.contains(&dest) {
            place.extend(read);
        }
    }
    for (dest, value, read) in assigned {
        let from =
            |known: &FxHashSet<RegisterIndex>| read.iter().any(|value| known.contains(value));
        let loads = || !vlk_ir::ir::visit::loads(value).is_empty();
        if from(&entries) || from(&place) && loads() {
            entries.insert(dest);
        } else if matches!(value, Expr::Const(..)) || from(&place) {
            place.insert(dest);
        }
    }
    entries
}

/// Whether the function pushes the integer return register on entry, which
/// only makes room on the stack.
fn pushes_result(blocks: &[Block], sp: RegisterIndex) -> bool {
    blocks[0]
        .stmts
        .iter()
        .take_while(|stmt| !matches!(&stmt.kind, StmtKind::Call(_)))
        .any(|stmt| {
            matches!(&stmt.kind, StmtKind::Store {
                addr: Expr::Reg { index: base, .. },
                value: Expr::Reg { index, .. },
                width: 8,
                ..
            } if *index == vlk_arch::arch::RETURN && *base == sp)
        })
}

#[derive(Clone, Default, PartialEq)]
struct Written {
    float: bool,
    int: bool,
    /// Whether the float register was written after the integer one, where either was.
    float_last: Option<bool>,
    /// Some path leaves the float register as the caller passed it.
    entered: bool,
    held: FloatHeld,
    /// Some path leaves a whole vector that one instruction loaded.
    vector: bool,
    /// The calls that may have left what the float register holds. `float` and `held` tell of
    /// the other paths.
    calls: Calls,
    /// Those of them after which nothing wrote the integer register. `float_last` tells of
    /// the other paths.
    calls_last: Calls,
}

/// Some of the calls that write the float register, a bit for each: no words where there are
/// none.
#[derive(Clone, Default, PartialEq)]
struct Calls(Vec<u64>);

impl Calls {
    fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    fn clear(&mut self) {
        self.0.clear();
    }

    fn set_only(&mut self, number: usize) {
        self.0.clear();
        self.0.resize(number / 64 + 1, 0);
        self.0[number / 64] = 1 << (number % 64);
    }

    fn contains(&self, number: usize) -> bool {
        let word = self.0.get(number / 64);
        word.is_some_and(|word| word >> (number % 64) & 1 != 0)
    }

    /// Adds `others`, and tells whether that changed anything.
    fn unite(&mut self, others: &Self) -> bool {
        if self.0.len() < others.0.len() {
            self.0.resize(others.0.len(), 0);
        }
        let mut changed = false;
        for (word, other) in self.0.iter_mut().zip(&others.0) {
            changed |= other & !*word != 0;
            *word |= other;
        }
        changed
    }
}

impl Written {
    fn join(&mut self, other: &Self) -> bool {
        let float_last = match (self.float_last, other.float_last) {
            (Some(one), Some(other)) => Some(one && other),
            (one, other) => one.or(other),
        };
        let float = self.float && other.float;
        let int = self.int && other.int;
        let entered = self.entered || other.entered;
        let held = self.held.join(other.held);
        let vector = self.vector || other.vector;
        let mut changed = replace(&mut self.float, float);
        changed |= replace(&mut self.int, int);
        changed |= replace(&mut self.float_last, float_last);
        changed |= replace(&mut self.entered, entered);
        changed |= replace(&mut self.held, held);
        changed |= replace(&mut self.vector, vector);
        changed |= self.calls.unite(&other.calls);
        changed |= self.calls_last.unite(&other.calls_last);
        changed
    }

    /// What is written where `returned` tells the float each of `calls` leaves in the register.
    fn after_calls(
        mut self,
        calls: &[Place],
        returned: impl Fn(Place) -> Option<Precision>,
    ) -> Self {
        let left_by = std::mem::take(&mut self.calls);
        for (number, call) in calls.iter().enumerate() {
            if !left_by.contains(number) {
                continue;
            }
            let left = returned(*call);
            self.float &= left.is_some();
            self.held = self
                .held
                .join(left.map_or(FloatHeld::Unknown, FloatHeld::Float));
            if self.calls_last.contains(number) {
                self.float_last = self.float_last.map(|last| last && left.is_some());
            }
        }
        self
    }
}

fn returned_precision(
    image: &Image,
    stmt: &Stmt,
    callee_float: &dyn Fn(u64) -> u8,
) -> Option<Precision> {
    if let Some(message) = stmt.call()?.message {
        return super::messages::result_type(image, message)?.precision();
    }
    match prototypes::called(image, stmt) {
        Some(prototype) => prototype.ret.precision(),
        None => match callee_float(crate::lift::called(image, stmt)?) {
            4 => Some(Precision::Single),
            8 => Some(Precision::Double),
            _ => None,
        },
    }
}

/// What the returns of a function find in the float register.
struct AtReturns {
    returns: Vec<Written>,
    /// The calls that write the register, ascending.
    calls: Vec<Place>,
    /// Whether the code shows the register to hold a value where it is left as the caller
    /// passed it: only a parameter is one.
    told: bool,
}

fn written_at_returns(blocks: &[Block], image: &Image, slot: RegisterIndex) -> AtReturns {
    // A push of the integer return register on entry, which only aligns
    // the stack: the pop that undoes it gives the register what it had.
    let sp = vlk_arch::arch::stack_pointer(image.isa);
    let at_stack = |addr: &Expr| matches!(addr, Expr::Reg { index, .. } if *index == sp);
    let pushed = pushes_result(blocks, sp);
    let mut calls = Vec::new();
    for (block, stmts) in blocks.iter().map(|block| &block.stmts).enumerate() {
        for (position, stmt) in stmts.iter().enumerate() {
            if stmt.call().is_some() && statement_writes_register(stmt, slot) {
                calls.push(Place { block, position });
            }
        }
    }
    let mut analysis = analysis(
        |state: &mut Written, at, stmt| match &stmt.kind {
            StmtKind::Assign {
                dest,
                value: Expr::Load { addr, width: 8, .. },
                ..
            } if pushed && dest.index == vlk_arch::arch::RETURN && at_stack(addr) => {}
            // One that is cleared holds nothing.
            StmtKind::Assign { dest, .. } if vlk_ir::ir::cfg::holds_nothing(stmt) => {
                if dest.index == vlk_arch::arch::RETURN {
                    state.int = false;
                } else if dest.index == slot {
                    state.float = false;
                    state.entered = false;
                    state.held = FloatHeld::Unknown;
                    state.vector = false;
                    state.calls.clear();
                    state.calls_last.clear();
                }
            }
            StmtKind::Assign { dest, .. } if dest.index == vlk_arch::arch::RETURN => {
                state.int = true;
                state.float_last = Some(false);
                state.calls_last.clear();
            }
            StmtKind::Assign { dest, value, .. } if dest.index == slot => {
                let upper = state.held == FloatHeld::Upper && state.calls.is_empty();
                state.float = true;
                state.float_last = Some(true);
                state.entered = false;
                state.calls.clear();
                state.calls_last.clear();
                state.vector = loads_vector(image.isa, &blocks[at.block].stmts, at.position, slot);
                state.held = match (half_kept(value, slot), value) {
                    (Some((LOWER, _)), _) => FloatHeld::Upper,
                    // A word beside it is the other half, but no result of arithmetic is.
                    (Some((_, written)), _)
                        if upper && !matches!(written, Some(Expr::Apply { .. })) =>
                    {
                        FloatHeld::Upper
                    }
                    (_, Expr::Const(0, _)) => FloatHeld::Either,
                    _ => {
                        written_precision(value, slot).map_or(FloatHeld::Unknown, FloatHeld::Float)
                    }
                };
            }
            StmtKind::Call(_) => {
                if statement_writes_register(stmt, vlk_arch::arch::RETURN) {
                    state.int = true;
                    state.float_last = Some(false);
                    state.calls_last.clear();
                }
                if let Ok(number) = calls.binary_search(&at) {
                    state.float = true;
                    state.float_last = Some(true);
                    state.entered = false;
                    state.held = FloatHeld::Either;
                    state.vector = false;
                    state.calls.set_only(number);
                    state.calls_last.set_only(number);
                }
            }
            _ => {}
        },
        Written::join,
    );
    let passed = Written {
        float: true,
        entered: true,
        held: FloatHeld::Either,
        ..Written::default()
    };
    let cfg = Cfg::normal(blocks);
    let entries = forward_on_known_ways(&mut analysis, blocks, &cfg, [(0, passed)]);
    let mut returns = Vec::new();
    let mut parameter = false;
    visit(&mut analysis, blocks, &entries, |state, _, stmt| {
        if matches!(&stmt.kind, StmtKind::Ret { .. }) {
            returns.push(state.clone());
        } else if state.entered {
            // A write of one half of the register reads the other only to keep it.
            let merges = matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index == slot);
            parameter |= stmt.operands().into_iter().any(|operand| {
                super::import_arguments::used_as(operand, slot).is_some()
                    || !merges && vlk_ir::ir::visit::reads_register(operand, slot)
            });
        }
    });
    drop(analysis);
    let told = parameter || returns.iter().all(|state| !state.entered);
    AtReturns {
        returns,
        calls,
        told,
    }
}

/// Whether the instruction of the statement at `position`, which writes the register `slot`,
/// loads both halves of the vector whose lower one that is.
fn loads_vector(isa: Isa, stmts: &[Stmt], position: usize, slot: RegisterIndex) -> bool {
    let at = stmts[position].at;
    let loads = |register: RegisterIndex| {
        stmts.iter().any(|stmt| {
            stmt.at == at
                && matches!(&stmt.kind, StmtKind::Assign { dest, value: Expr::Load { width: 8, .. } }
                    if dest.index == register)
        })
    };
    let lower = vlk_arch::arch::vector_half(isa, slot) == Some(false);
    at.is_some() && lower && loads(slot) && loads(slot + 1)
}

fn always_left(returns: &[Written]) -> bool {
    !returns.is_empty() && returns.iter().all(|state| state.float)
}

/// The precision of the value left, where the code tells one.
fn precision_left(held: impl Iterator<Item = FloatHeld> + Clone) -> Option<Precision> {
    let holds = |precision| held.clone().any(|held| held == FloatHeld::Float(precision));
    if holds(Precision::Double) {
        Some(Precision::Double)
    } else {
        holds(Precision::Single).then_some(Precision::Single)
    }
}

/// What `blocks`, the body of a function, leave in each of `registers`, which return floats,
/// up to the first that some path to a return leaves without one whatever the calls return.
pub(super) fn floats_shown(
    image: &Image,
    blocks: &[Block],
    registers: &[RegisterIndex],
) -> FloatsShown {
    if blocks.is_empty() {
        return FloatsShown::default();
    }
    let shown = |(position, &register)| {
        let found = written_at_returns(blocks, image, register);
        let called = |at: &Place| {
            let stmt = &blocks[at.block].stmts[at.position];
            let stated = prototypes::called(image, stmt).filter(|_| position == 0);
            match (stated, crate::lift::called(image, stmt)) {
                (Some(prototype), _) => FloatOfCall::Stated(prototype.ret.precision()),
                (None, Some(callee)) => FloatOfCall::Of(callee),
                (None, None) => FloatOfCall::Stated(None),
            }
        };
        (found.told && always_left(&found.returns)).then(|| {
            let left_by = |state: &Written| {
                let calls = found.calls.iter().enumerate();
                calls
                    .filter(|(number, _)| state.calls.contains(*number))
                    .map(|(_, at)| called(at))
                    .collect()
            };
            let returns = found.returns.iter();
            returns.map(|state| (state.held, left_by(state))).collect()
        })
    };
    registers.iter().enumerate().map_while(shown).collect()
}

/// Whether every path leaves a float where `returns` tell what each does and `of_call` what a
/// call does, with its precision where the code tells one.
pub(super) fn left_on_every_path<'a>(
    returns: impl Iterator<Item = (FloatHeld, &'a [FloatOfCall])>,
    of_call: impl Fn(&FloatOfCall) -> Option<Precision>,
) -> Option<Option<Precision>> {
    let held = |(held, calls): (FloatHeld, &[FloatOfCall])| {
        calls.iter().try_fold(held, |held, call| {
            Some(held.join(FloatHeld::Float(of_call(call)?)))
        })
    };
    let held: Vec<FloatHeld> = returns.map(held).collect::<Option<_>>()?;
    Some(precision_left(held.into_iter()))
}

/// Every path to a return writes the float return register, and some path leaves
/// the integer one as it came in or every path writes it first. On `AArch64` an
/// untouched integer register is the first argument, which says nothing. Where a path
/// returns the register as it was passed, or all callers leave alone what it holds, the
/// value another leaves there has to serve nothing else. A float computed last serves the
/// return, whatever a call or an instruction made for another value left before it. Where
/// only the integer serves nothing else, it is the result.
pub(super) fn float_result_read(
    blocks: &[Block],
    image: &Image,
    callee_float: &dyn Fn(u64) -> u8,
    read_by_callers: impl FnOnce() -> bool,
    ignored_by_callers: impl FnOnce() -> bool,
    serving: impl FnOnce(CallResults, bool) -> Option<Returned>,
) -> Option<Precision> {
    let slot = float_return_slot(image)?;
    if blocks.is_empty() {
        return None;
    }
    let AtReturns {
        returns,
        calls,
        told,
    } = written_at_returns(blocks, image, slot);
    let returned = |call: Place| {
        returned_precision(
            image,
            &blocks[call.block].stmts[call.position],
            callee_float,
        )
    };
    let returns: Vec<Written> = returns
        .into_iter()
        .map(|state| state.after_calls(&calls, returned))
        .collect();
    // A float the function itself puts there for nothing else shows a parameter as well.
    let made = || returns.iter().any(|state| state.held != FloatHeld::Either);
    let floats = always_left(&returns) && (told || made());
    let integer_unwritten_or_float_last = returns
        .iter()
        .all(|state| !state.entered && (!state.int || state.float_last == Some(true)));
    // What a caller reads is the function's own where that writes the register.
    let left = || {
        !returns.is_empty()
            && blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .any(|stmt| statement_writes_register(stmt, slot))
            && read_by_callers()
    };
    let returned = floats && {
        let ignored = ignored_by_callers();
        let results = if ignored || !told {
            CallResults::Dropped
        } else {
            CallResults::Returned
        };
        // A path that writes neither register tells nothing.
        let mut deciding = returns
            .iter()
            .filter(|state| state.float_last.is_some())
            .peekable();
        let computed_last = deciding.peek().is_some()
            && deciding.all(|state| {
                (state.float_last == Some(true) || !state.entered && !state.int)
                    && matches!(state.held, FloatHeld::Float(_))
            });
        if integer_unwritten_or_float_last && !ignored {
            // A float written last may only be stored, and the integer be the result. A vector
            // that is only copied is none.
            let served = || serving(results, computed_last);
            if returns.iter().any(|state| state.int) {
                served() != Some(Returned::Integer)
            } else {
                !returns.iter().any(|state| state.vector) || served() == Some(Returned::Float)
            }
        } else {
            serving(results, computed_last) == Some(Returned::Float)
        }
    };
    (returned || left()).then(|| {
        precision_left(returns.iter().map(|state| state.held)).unwrap_or(Precision::Double)
    })
}

const LOWER: u64 = 0xffff_ffff;
const UPPER: u64 = !LOWER;

/// The half of the register `slot` that a write of `value` leaves as it was, and what it puts
/// in the other where that is not zero.
fn half_kept(value: &Expr, slot: RegisterIndex) -> Option<(u64, Option<&Expr>)> {
    use vlk_ir::ir::BinOp;
    let half = |side: &Expr| match side {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (Expr::Reg { index, .. }, Expr::Const(kept @ (LOWER | UPPER), _)) if *index == slot => {
                Some(*kept)
            }
            _ => None,
        },
        _ => None,
    };
    if let Some(kept) = half(value) {
        return Some((kept, None));
    }
    let Expr::Bin {
        op: BinOp::Or,
        lhs,
        rhs,
        ..
    } = value
    else {
        return None;
    };
    half(lhs)
        .map(|kept| (kept, Some(rhs.as_ref())))
        .or_else(|| half(rhs).map(|kept| (kept, Some(lhs.as_ref()))))
}

/// The precision of the float that `value` writes to the register `slot`. The bits above a
/// single are zero, all ones on RISC-V, or what the register held.
pub(super) fn written_precision(value: &Expr, slot: RegisterIndex) -> Option<Precision> {
    use vlk_ir::ir::BinOp;
    if let Some((kept, written)) = half_kept(value, slot) {
        return written
            .filter(|_| kept == UPPER)
            .and_then(|written| written_precision(written, slot));
    }
    match value {
        Expr::Apply { op, .. } => op.result_precision(),
        Expr::Load { width: 4, .. } | Expr::Reg { width: 32, .. } => Some(Precision::Single),
        Expr::Load { width: 8, .. } => Some(Precision::Double),
        Expr::Const(1..=LOWER | UPPER..=0xffff_ffff_ffff_fffe, _) => Some(Precision::Single),
        Expr::Select(select) => written_precision(&select.then, slot)
            .filter(|then| written_precision(&select.els, slot) == Some(*then)),
        Expr::Bin {
            op: op @ (BinOp::And | BinOp::Or),
            lhs,
            rhs,
            ..
        } => match (op, lhs.as_ref(), rhs.as_ref()) {
            (BinOp::And, _, Expr::Const(LOWER, _)) | (BinOp::Or, _, Expr::Const(UPPER, _)) => {
                Some(Precision::Single)
            }
            (_, changed, Expr::Const(..)) | (_, Expr::Const(..), changed) => {
                written_precision(changed, slot)
            }
            _ => None,
        },
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lift;

    /// `sub(a, b)`, which returns the difference of two singles, and `pass(a, b)`, which jumps
    /// to it. Neither writes x0, which their return names too.
    #[test]
    fn a_function_returning_a_float_takes_no_integer_for_it() {
        // fsub s0, s0, s1; ret; b sub
        let words = [0x1e21_3800_u32, 0xd65f_03c0, 0x17ff_fffe];
        let code: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
        let mut image = Image::from_code(Isa::AArch64, 0, code);
        for (addr, size) in [(0, 8), (8, 4)] {
            let function = vlk_loader::loader::Function {
                addr,
                size: Some(size),
                size_estimated: false,
                name: None,
                aliases: Vec::new(),
                library: None,
                sources: Vec::new(),
            };
            image.functions.insert(addr, function);
        }
        let program = Program::new(image);
        for addr in [0, 8] {
            let summary = super::super::summary::summary(&program, addr);
            let arguments = summary.arguments.expect("known arguments");
            assert_eq!(
                arguments.registers().collect::<Vec<_>>(),
                [32, 34],
                "{addr}"
            );
            assert_eq!(arguments.singles().collect::<Vec<_>>(), [32, 34], "{addr}");
        }
    }

    #[test]
    fn a_float_alone_in_its_register_is_a_single() {
        use vlk_ir::ir::BinOp;
        let low = Expr::reg(50, 64).low(32);
        assert_eq!(written_precision(&low, 32), Some(Precision::Single));
        let boxed = Expr::bin(BinOp::Or, low, Expr::number(0xffff_ffff_0000_0000));
        assert_eq!(written_precision(&boxed, 32), Some(Precision::Single));
        assert_eq!(written_precision(&Expr::reg(50, 64), 32), None);
        let constant = |value| written_precision(&Expr::number(value), 32);
        assert_eq!(constant(0x3f80_0000), Some(Precision::Single));
        assert_eq!(constant(0xffff_ffff_3f80_0000), Some(Precision::Single));
        assert_eq!(constant(0x3ff0_0000_0000_0000), None);
    }

    /// `runtime.modf` clears bits of its argument in the integer return register and moves
    /// them back, and returns a zero as it got it. `runtime.floor` returns what it does.
    #[test]
    fn the_bits_a_returned_float_is_made_of_are_no_integer_result() {
        let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
            .join("tests/fixtures/go_probe_arm64_1_27");
        let program = Program::new(lift::load(&path).unwrap());
        for name in ["runtime.modf", "runtime.floor"] {
            let mut functions = program.image().functions.values();
            let function = functions
                .find(|function| function.name.as_deref() == Some(name))
                .expect(name);
            let summary = super::super::summary::summary(&program, function.addr);
            assert_eq!(summary.float_return, 8, "{name}");
        }
    }

    #[test]
    fn a_float_made_only_to_return_is_the_result_though_the_callers_ignore_it() {
        let words = [
            // str x30, [sp, #-16]!; blr x0; fmov s0, #1.0; ldr x30, [sp], #16; ret
            0xf81f_0ffe_u32,
            0xd63f_0000,
            0x1e2e_1000,
            0xf841_07fe,
            0xd65f_03c0,
            // Its caller: str x30, [sp, #-16]!; bl; mov w0, #1; ldr x30, [sp], #16; ret
            0xf81f_0ffe,
            0x97ff_fffa,
            0x5280_0020,
            0xf841_07fe,
            0xd65f_03c0,
        ];
        let aarch64 = words.iter().flat_map(|word| word.to_le_bytes()).collect();
        let x86_64 = vec![
            // push rax; call rdi; movss xmm0, [rip + 0x25]; add rsp, 8; ret
            0x50, 0xff, 0xd7, 0xf3, 0x0f, 0x10, 0x05, 0x25, 0, 0, 0, 0x48, 0x83, 0xc4, 0x08, 0xc3,
            // Its caller, which then calls a third: push rax; call; call; mov eax, 1;
            // add rsp, 8; ret; nop; nop; nop
            0x50, 0xe8, 0xea, 0xff, 0xff, 0xff, 0xe8, 0x0d, 0, 0, 0, 0xb8, 1, 0, 0, 0, 0x48, 0x83,
            0xc4, 0x08, 0xc3, 0x90, 0x90, 0x90, // mov eax, 2; ret; nop; nop; 1.0f
            0xb8, 2, 0, 0, 0, 0xc3, 0x90, 0x90, 0, 0, 0x80, 0x3f,
        ];
        let divided = vec![
            // mov rax, rdi; cqo; idiv rsi; mov [rcx], rdx; cvtss2sd xmm0, xmm0; ret
            0x48, 0x89, 0xf8, 0x48, 0x99, 0x48, 0xf7, 0xfe, 0x48, 0x89, 0x11, 0xf3, 0x0f, 0x5a,
            0xc0, 0xc3, // Its caller: push rax; call; mov eax, 1; add rsp, 8; ret
            0x50, 0xe8, 0xea, 0xff, 0xff, 0xff, 0xb8, 1, 0, 0, 0, 0x48, 0x83, 0xc4, 0x08, 0xc3,
        ];
        let programs = [
            (Isa::AArch64, aarch64, vec![(0, 0x14), (0x14, 0x14)], 4),
            (
                Isa::X86_64,
                x86_64,
                vec![(0, 0x10), (0x10, 0x15), (0x28, 6)],
                4,
            ),
            (Isa::X86_64, divided, vec![(0, 0x10), (0x10, 0x10)], 8),
        ];
        for (isa, code, functions, bytes) in programs {
            let mut image = Image::from_code(isa, 0, code);
            for (addr, size) in functions {
                let function = vlk_loader::loader::Function {
                    addr,
                    size: Some(size),
                    size_estimated: false,
                    name: None,
                    aliases: Vec::new(),
                    library: None,
                    sources: Vec::new(),
                };
                image.functions.insert(addr, function);
            }
            let program = Program::new(image);
            let summary = super::super::summary::summary(&program, 0);
            assert_eq!(summary.float_return, bytes, "{isa:?}");
        }
    }
}
