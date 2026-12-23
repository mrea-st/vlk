use rustc_hash::{FxHashMap, FxHashSet};

use vlk_base::target::Isa;
use vlk_ir::ir::{Block, Call, Expr, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_program::program::Program;
use vlk_prototypes::prototypes;
use vlk_types::types::Precision;

use crate::lift;

/// The register the code of a function shows to return a float in. ARM code tells too
/// little of a value's precision, and i386 code returns one on the x87 stack.
pub(super) fn float_return_slot(image: &Image) -> Option<u16> {
    vlk_types::types::Convention::of(image.isa, image.format, false)
        .float_result()
        .filter(|_| !matches!(image.isa, Isa::Arm32 | Isa::I386))
}

/// On MIPS a compiler may write the integer return register after the float result,
/// so there a caller reading the float register after the call decides it. A float
/// the ABI has no register for is returned as integer bits.
pub(super) fn float_result_of(
    blocks: &[Block],
    program: &Program,
    addr: u64,
    callee_float: &dyn Fn(u64) -> u8,
) -> Option<Precision> {
    let image = program.image();
    let read = image.isa.mips()
        && program
            .facts()
            .float_readers
            .get_or_init(|| float_readers(program))
            .contains(&addr);
    let only_float = || {
        only_float_is_made_to_return(
            super::summary::whole(image, addr, blocks),
            addr,
            float_return_slot(image)?,
            callee_float,
        )
    };
    let ignored = || {
        float_return_slot(image)
            .is_some_and(|slot| super::results::float_ignored_by_callers(program, addr, slot))
    };
    float_result_read(blocks, image, callee_float, read, ignored, only_float).filter(|precision| {
        image
            .float_abi
            .in_registers(u64::from(precision.bits() / 8))
    })
}

pub(super) fn float_readers(program: &Program) -> FxHashSet<u64> {
    let image = program.image();
    let Some(slot) = float_return_slot(image) else {
        return FxHashSet::default();
    };
    let mut readers = FxHashSet::default();
    let mut forwards: Vec<(u64, u64)> = Vec::new();
    for function in image.functions.values() {
        let Some(size) = function.size.filter(|size| *size > 0) else {
            continue;
        };
        let Ok(blocks) =
            lift::lift_with(program, function.addr, size, &FxHashSet::default(), &|_| {
                vlk_program::program::Summary::default()
            })
        else {
            continue;
        };
        for block in &blocks {
            let mut called = None;
            for stmt in &block.stmts {
                if let StmtKind::Call(Call {
                    kind,
                    target,
                    through: None,
                    ..
                }) = &stmt.kind
                {
                    match (kind, target) {
                        (vlk_types::types::CallKind::Invoke, Some(target)) => {
                            called = Some(*target)
                        }
                        (vlk_types::types::CallKind::Tail, Some(target)) => {
                            forwards.push((function.addr, *target));
                            called = None;
                        }
                        _ => called = None,
                    }
                    continue;
                }
                let Some(target) = called else {
                    continue;
                };
                // A write of one half of the register keeps the other and
                // so reads it: that is no use of what the call left.
                if vlk_ir::ir::visit::statement_writes_register(stmt, slot) {
                    called = None;
                    continue;
                }
                let mut read = FxHashSet::default();
                for operand in stmt.operands() {
                    vlk_ir::ir::visit::collect_reads(operand, &mut read);
                }
                if read.contains(&slot) {
                    readers.insert(target);
                }
            }
        }
    }
    loop {
        let before = readers.len();
        for (from, to) in &forwards {
            if readers.contains(from) {
                readers.insert(*to);
            }
        }
        if readers.len() == before {
            return readers;
        }
    }
}

/// Whether some value `ir` leaves in the float return register `slot` serves nothing
/// but its return, and none does that it leaves in the integer one: a counter, an
/// address or the bits the float is made of may be left there, and a pop that only frees
/// the stack fills it. What a call of the function at `addr` itself leaves tells nothing.
fn only_float_is_made_to_return(
    mut ir: vlk_ir::ir::FunctionIr,
    addr: u64,
    slot: u16,
    callee_float: &dyn Fn(u64) -> u8,
) -> Option<bool> {
    let results = [vlk_arch::arch::RETURN, slot].map(|register| Expr::reg(register, 64));
    super::lifted::set_returns(
        &mut ir.blocks,
        &Expr::apply(vlk_ir::ir::Operation::Results, results.to_vec()),
    );
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let at_stack = |addr: &Expr| matches!(addr, Expr::Reg { index, .. } if *index == sp);
    let pushed = pushes_result(&ir.blocks, sp);
    let ssa = crate::ssa::build(&ir)?;
    let mut sources: FxHashMap<u16, Vec<u16>> = FxHashMap::default();
    for phi in ssa.phis.iter().flatten() {
        sources.insert(phi.value, phi.args.clone());
    }
    let joined: FxHashSet<u16> = sources.keys().copied().collect();
    // The values the function makes, but the ones that free the stack.
    let mut made = FxHashSet::default();
    let mut returned: [Vec<u16>; 2] = Default::default();
    let mut pending = Vec::new();
    for (block, body) in ssa.ir.blocks.iter().enumerate() {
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
                    ..
                } => {
                    let mut read = Vec::new();
                    vlk_ir::ir::visit::for_each_expr_read(value, &mut |value| read.push(value));
                    sources.insert(dest.index, read);
                    let frees = pushed
                        && matches!(&ir.blocks[block].stmts[position].kind, StmtKind::Assign {
                            dest,
                            value: Expr::Load { addr, width: 8, .. },
                            ..
                        } if dest.index == vlk_arch::arch::RETURN && at_stack(addr));
                    if !frees {
                        made.insert(dest.index);
                    }
                }
                stmt => {
                    vlk_ir::ir::visit::for_each_read(stmt, |value| pending.push(value));
                    let implicit = ssa.implicit_reads.get(&(block, position));
                    pending.extend(implicit.into_iter().flatten().map(|(_, value)| *value));
                    let undecided = matches!(&stmt.kind, StmtKind::Call(Call { target: Some(target), .. })
                        if *target == addr || callee_float(*target) != 0);
                    let written = ssa.implicit_writes.get(&(block, position));
                    if !undecided {
                        made.extend(
                            written
                                .into_iter()
                                .flatten()
                                .filter(|(register, _)| *register == vlk_arch::arch::RETURN)
                                .map(|(_, value)| *value),
                        );
                        vlk_ir::ir::visit::for_each_write(stmt, |value| {
                            made.insert(value);
                        });
                    }
                }
            }
        }
    }
    let made_of = |mut pending: Vec<u16>| {
        let mut found = FxHashSet::default();
        while let Some(value) = pending.pop() {
            if found.insert(value) {
                pending.extend(sources.get(&value).into_iter().flatten());
            }
        }
        found
    };
    let used = made_of(pending);
    let [of_integer, of_float] = returned.clone().map(made_of);
    let [integers, floats] = returned;
    let [integer, float] = [(integers, of_float), (floats, of_integer)].map(|(values, other)| {
        let mut pending = values;
        let mut seen = FxHashSet::default();
        while let Some(value) = pending.pop() {
            if !seen.insert(value) {
                continue;
            }
            if joined.contains(&value) {
                pending.extend(&sources[&value]);
            } else if made.contains(&value) && !used.contains(&value) && !other.contains(&value) {
                return true;
            }
        }
        false
    });
    Some(float && !integer)
}

/// Whether the function pushes the integer return register on entry, which
/// only makes room on the stack.
fn pushes_result(blocks: &[Block], sp: u16) -> bool {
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

/// What the float return register holds.
#[derive(Clone, Copy, Default, PartialEq)]
enum Held {
    #[default]
    Unknown,
    /// Zero, or what the caller passed: a value of either precision.
    Either,
    Float(Precision),
}

impl Held {
    fn of(precision: Option<Precision>) -> Self {
        precision.map_or(Held::Unknown, Held::Float)
    }

    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Held::Either, held) | (held, Held::Either) => held,
            _ if self == other => self,
            _ => Held::Unknown,
        }
    }
}

#[derive(Clone, Copy, Default, PartialEq)]
struct Written {
    float: bool,
    int: bool,
    float_last: bool,
    /// Some path leaves the float register as the caller passed it.
    entered: bool,
    held: Held,
}

impl Written {
    fn join(self, other: Self) -> Self {
        Written {
            float: self.float && other.float,
            int: self.int && other.int,
            float_last: self.float_last && other.float_last,
            entered: self.entered || other.entered,
            held: self.held.join(other.held),
        }
    }
}

fn returned_precision(
    image: &Image,
    stmt: &Stmt,
    callee_float: &dyn Fn(u64) -> u8,
) -> Option<Precision> {
    match prototypes::called(image, stmt) {
        Some(prototype) => prototype.ret.precision(),
        None => match &stmt.kind {
            StmtKind::Call(Call {
                target: Some(target),
                through: None,
                ..
            }) => match callee_float(*target) {
                4 => Some(Precision::Single),
                8 => Some(Precision::Double),
                _ => None,
            },
            _ => None,
        },
    }
}

fn written_at_returns(
    blocks: &[Block],
    image: &Image,
    slot: u16,
    callee_float: &dyn Fn(u64) -> u8,
) -> Vec<Written> {
    use vlk_ir::ir::cfg;
    // A push of the integer return register on entry, which only aligns
    // the stack: the pop that undoes it gives the register what it had.
    let sp = vlk_arch::arch::stack_pointer(image.isa);
    let at_stack = |addr: &Expr| matches!(addr, Expr::Reg { index, .. } if *index == sp);
    let pushed = pushes_result(blocks, sp);
    let mut analysis = cfg::analysis(
        |state: &mut Written, _, stmt| match &stmt.kind {
            StmtKind::Assign {
                dest,
                value: Expr::Load { addr, width: 8, .. },
                ..
            } if pushed && dest.index == vlk_arch::arch::RETURN && at_stack(addr) => {}
            StmtKind::Assign { dest, .. } if dest.index == vlk_arch::arch::RETURN => {
                state.int = true;
                state.float_last = false;
            }
            StmtKind::Assign { dest, value, .. } if dest.index == slot => {
                state.float = true;
                state.float_last = true;
                state.entered = false;
                state.held = match value {
                    Expr::Const(0, _) => Held::Either,
                    _ => Held::of(written_precision(value, slot)),
                };
            }
            StmtKind::Call(_) => {
                let written = vlk_ir::ir::visit::statement_writes(stmt);
                if written.contains(&slot) {
                    state.float = false;
                    state.float_last = false;
                    state.entered = false;
                    state.held = Held::Unknown;
                }
                if written.contains(&vlk_arch::arch::RETURN) {
                    state.int = true;
                    state.float_last = false;
                }
                let returned = returned_precision(image, stmt, callee_float);
                if written.contains(&slot)
                    && let Some(precision) = returned
                {
                    state.float = true;
                    state.float_last = true;
                    state.held = Held::Float(precision);
                }
            }
            _ => {}
        },
        |known, other| cfg::replace(known, known.join(*other)),
    );
    let passed = Written {
        float: true,
        entered: true,
        held: Held::Either,
        ..Written::default()
    };
    let entries = cfg::forward_on_known_ways(
        &mut analysis,
        blocks,
        &cfg::Cfg::normal(blocks),
        [(0, passed)],
    );
    let mut returns = Vec::new();
    let mut parameter = false;
    cfg::visit(&mut analysis, blocks, &entries, |state, _, stmt| {
        if matches!(&stmt.kind, StmtKind::Ret { .. }) {
            returns.push(*state);
        } else if state.entered {
            // A write of one half of the register reads the other only to keep it.
            let merges = vlk_ir::ir::visit::statement_writes_register(stmt, slot);
            parameter |= stmt.operands().into_iter().any(|operand| {
                super::import_arguments::used_as(operand, slot).is_some()
                    || !merges && vlk_ir::ir::visit::reads_register(operand, slot)
            });
        }
    });
    // Only a parameter is a value on the paths that leave it.
    for state in &mut returns {
        state.float &= parameter || !state.entered;
    }
    returns
}

/// Every path to a return writes the float return register, and some path leaves
/// the integer one as it came in or every path writes it first. On `AArch64` an
/// untouched integer register is the first argument, which says nothing. Where a path
/// returns the register as it was passed, or all callers leave alone what it holds, the
/// value another leaves there has to serve nothing else.
pub(super) fn float_result_read(
    blocks: &[Block],
    image: &Image,
    callee_float: &dyn Fn(u64) -> u8,
    read_by_callers: bool,
    ignored_by_callers: impl FnOnce() -> bool,
    only_float: impl FnOnce() -> Option<bool>,
) -> Option<Precision> {
    let Some(slot) = float_return_slot(image) else {
        return None;
    };
    if blocks.is_empty() {
        return None;
    }
    let returns = written_at_returns(blocks, image, slot, callee_float);
    let floats = !returns.is_empty() && returns.iter().all(|state| state.float);
    let integer_unwritten_or_float_last = returns
        .iter()
        .all(|state| !state.entered && (!state.int || state.float_last));
    let single = returns
        .iter()
        .any(|state| state.held == Held::Float(Precision::Single))
        && returns
            .iter()
            .all(|state| state.held != Held::Float(Precision::Double));
    // What a caller reads is the function's own when it writes the
    // register or calls something that may.
    let left_by_function = read_by_callers
        && !returns.is_empty()
        && blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
            matches!(&stmt.kind, StmtKind::Call(_))
                || matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index == slot)
        });
    let returned = floats
        && (integer_unwritten_or_float_last && !ignored_by_callers() || only_float() == Some(true));
    (returned || left_by_function).then_some(if single {
        Precision::Single
    } else {
        Precision::Double
    })
}

/// x86 merges a single into the register's other bits, and `AArch64` clears them.
pub(super) fn written_precision(value: &Expr, slot: u16) -> Option<Precision> {
    use vlk_ir::ir::BinOp;
    match value {
        Expr::Apply { op, .. } => op.result_precision(),
        Expr::Load { width: 4, .. } => Some(Precision::Single),
        Expr::Load { width: 8, .. } => Some(Precision::Double),
        Expr::Bin {
            op: BinOp::And | BinOp::Or,
            lhs,
            rhs,
            ..
        } => {
            let kept = |side: &Expr| match side {
                Expr::Const(..) => true,
                Expr::Bin { lhs, rhs, .. } => {
                    matches!(lhs.as_ref(), Expr::Reg { index, .. } if *index == slot)
                        && matches!(rhs.as_ref(), Expr::Const(..))
                }
                _ => false,
            };
            match (kept(lhs), kept(rhs)) {
                (true, false) => written_precision(rhs, slot),
                (false, true) => written_precision(lhs, slot),
                _ => None,
            }
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
}
