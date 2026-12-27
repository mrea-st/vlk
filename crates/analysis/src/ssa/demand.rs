use std::borrow::Borrow;

use super::{Ssa, build, lower, own, take};
use crate::registers::{RegisterMap, RegisterSet};
use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::frame::{Address, MayBeVolatile, VolatileSlots};
use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, Operation, Stmt, StmtKind};

/// The bits of each value that something needs, while they are gathered.
#[derive(Default)]
struct Demand {
    bits: RegisterMap<u64>,
    /// The values whose definitions were asked already for what they are needed for.
    passed: RegisterSet,
    /// Whether more was needed of one of those since.
    grew: bool,
}

impl Demand {
    fn of(&self, value: RegisterIndex) -> u64 {
        self.bits.get(value).copied().unwrap_or(0)
    }

    fn need(&mut self, value: RegisterIndex, bits: u64) {
        let needed = self.bits.or_default(value);
        self.grew |= bits & !*needed != 0 && self.passed.contains(value);
        *needed |= bits;
    }

    /// Needs what `expr` reads for its `needed` bits.
    fn walk(&mut self, expr: &Expr, needed: u64) {
        if let Expr::Reg { index, width } = expr {
            self.need(*index, needed & mask(u32::from(*width)));
            return;
        }
        let below = operand_demand(expr, needed);
        for (child, needed) in vlk_ir::ir::visit::children(expr).into_iter().zip(below) {
            self.walk(child, needed);
        }
    }
}

/// The bits needed of each of a number of operands, without an end.
type Needs = std::iter::Chain<std::array::IntoIter<u64, 2>, std::iter::Repeat<u64>>;

/// The bits needed of each operand of `expr` for its `needed` bits, in the
/// order of [`vlk_ir::ir::visit::children`].
pub(crate) fn operand_demand(expr: &Expr, needed: u64) -> Needs {
    const ALL: u64 = u64::MAX;
    // Those of the first operands, and those of all the others.
    let (first, others) = match expr {
        Expr::Bin {
            op,
            width,
            lhs,
            rhs,
        } => {
            // A carry goes up only.
            let below = needed
                .checked_ilog2()
                .map_or(0, |highest| mask(highest + 1));
            match (op, lhs.as_ref(), rhs.as_ref()) {
                (BinOp::And, _, rhs) if let Some(kept) = rhs.known_bits() => {
                    ([needed & kept, 0], 0)
                }
                (BinOp::And, lhs, _) if let Some(kept) = lhs.known_bits() => {
                    ([0, needed & kept], 0)
                }
                (BinOp::And | BinOp::Or | BinOp::Xor, ..) => ([needed; 2], 0),
                (BinOp::Shr, _, Expr::Const(count, _)) => ([needed << (count & 63), ALL], 0),
                (BinOp::Shl, _, Expr::Const(count, _)) => ([needed >> (count & 63), ALL], 0),
                (BinOp::Add | BinOp::Sub | BinOp::Mul, ..) => ([below; 2], 0),
                // A shift amount is needed whole.
                (BinOp::Shl, ..) => ([below, ALL], 0),
                _ => ([mask(u32::from(*width)); 2], 0),
            }
        }
        Expr::SignExtend { width, .. } => ([mask(u32::from(*width) * 8); 2], 0),
        Expr::Select(select) => ([mask(u32::from(select.width)); 2], needed),
        Expr::Apply { op, .. } => {
            let bits = match needed {
                0 => 0,
                _ => vlk_ir::ir::semantics::argument_mask(*op),
            };
            ([bits; 2], bits)
        }
        Expr::Load { .. } | Expr::Reg { .. } | Expr::Const(..) => ([ALL; 2], 0),
    };
    first.into_iter().chain(std::iter::repeat(others))
}

/// The bits `stmt` needs of each of its operands where `set` are needed of
/// the register it assigns, in the order of [`Stmt::operands`].
pub(crate) fn statement_demand(stmt: &Stmt, set: impl Fn(RegisterIndex) -> u64) -> Needs {
    let first = match &stmt.kind {
        StmtKind::Assign { dest, .. } => [set(dest.index) & mask(u32::from(dest.width)), u64::MAX],
        StmtKind::Store { width, .. } => [u64::MAX, mask(u32::from(*width) * 8)],
        StmtKind::Brif { width, .. } | StmtKind::Switch { width, .. } => {
            [mask(u32::from(*width)); 2]
        }
        _ => [u64::MAX; 2],
    };
    first.into_iter().chain(std::iter::repeat(u64::MAX))
}

/// The bits of each register that the expressions of `stmts` need where everything
/// they set is.
pub(crate) fn needed<'a>(stmts: impl IntoIterator<Item = &'a Stmt>) -> RegisterMap<u64> {
    let mut demand = Demand::default();
    for stmt in stmts {
        let needs = statement_demand(stmt, |_| u64::MAX);
        for (operand, needed) in stmt.operands().into_iter().zip(needs) {
            demand.walk(operand, needed);
        }
    }
    demand.bits
}

/// The bits of `register` that `expr` reads for its `needed` bits, where it reads any of it.
pub(crate) fn read_for(expr: &Expr, register: RegisterIndex, needed: u64) -> Option<u64> {
    if let Expr::Reg { index, width } = expr {
        return (*index == register).then(|| needed & mask(u32::from(*width)));
    }
    vlk_ir::ir::visit::children(expr)
        .into_iter()
        .zip(operand_demand(expr, needed))
        .filter_map(|(child, needed)| read_for(child, register, needed))
        .reduce(|one, other| one | other)
}

/// The bits of `register` that `stmt` needs where everything it sets is.
pub(crate) fn needed_by(stmt: &Stmt, register: RegisterIndex) -> u64 {
    stmt.operands()
        .into_iter()
        .zip(statement_demand(stmt, |_| u64::MAX))
        .filter_map(|(operand, needed)| read_for(operand, register, needed))
        .fold(0, |one, other| one | other)
}

/// Those of `registers` of which nothing needs more than the low 32 bits, where they are
/// needed for one another at most.
pub fn needed_as_words(
    ir: &FunctionIr,
    mut registers: FxHashSet<RegisterIndex>,
) -> FxHashSet<RegisterIndex> {
    let word = mask(32);
    loop {
        let mut demand = Demand::default();
        for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
            let set = |register| {
                if registers.contains(&register) {
                    word
                } else {
                    u64::MAX
                }
            };
            for (operand, needed) in stmt.operands().into_iter().zip(statement_demand(stmt, set)) {
                demand.walk(operand, needed);
            }
        }
        let known = registers.len();
        registers.retain(|register| demand.of(*register) & !word == 0);
        if registers.len() == known {
            return registers;
        }
    }
}

/// A store needs its width, a mask its bits, and the low bits of a sum, product or
/// bitwise operation only the operands' bits up to the highest one needed. Anything
/// else needs every bit. Callees, signal handlers and the caller find the stack pointer
/// whole without naming it.
pub(crate) fn demanded_bits(
    ssa: &Ssa,
    returns: &[u64],
    stores: &FxHashMap<(usize, usize), u64>,
) -> RegisterMap<u64> {
    let mut demand = Demand {
        bits: RegisterMap::for_values(ssa.origin.len()),
        ..Demand::default()
    };
    let sp = vlk_arch::arch::stack_pointer(ssa.ir.isa);
    for (value, origin) in (vlk_ir::ir::VALUE_BASE..).zip(&ssa.origin) {
        if *origin == sp {
            demand.need(value, u64::MAX);
        }
    }
    // What an assignment or a φ needs of its operands is what its own uses
    // need of it, so the needs flow back from the uses until they settle.
    loop {
        demand.grew = false;
        demand.passed = RegisterSet::default();
        for (block, body) in ssa.ir.code.blocks.iter().enumerate().rev() {
            for (position, stmt) in body.stmts.iter().enumerate().rev() {
                statement(ssa, stmt, (block, position), returns, stores, &mut demand);
                match &stmt.kind {
                    StmtKind::Assign { dest, .. } => {
                        demand.passed.insert(dest.index);
                    }
                    _ => demand.passed.extend(super::destinations(stmt)),
                }
            }
            for phi in &ssa.phis[block] {
                let needed = demand.of(phi.value);
                for arg in &phi.args {
                    demand.need(*arg, needed);
                }
                demand.passed.insert(phi.value);
            }
        }
        if !demand.grew {
            return demand.bits;
        }
    }
}

fn statement(
    ssa: &Ssa,
    stmt: &Stmt,
    position: (usize, usize),
    returns: &[u64],
    stores: &FxHashMap<(usize, usize), u64>,
    demand: &mut Demand,
) {
    match stmt {
        Stmt {
            kind: StmtKind::Store {
                addr, value, width, ..
            },
            ..
        } => {
            demand.walk(addr, u64::MAX);
            let needed = stores
                .get(&position)
                .copied()
                .unwrap_or_else(|| mask(u32::from(*width) * 8));
            demand.walk(value, needed);
        }
        Stmt {
            kind: StmtKind::Ret { value, .. },
            ..
        } if !returns.is_empty() => {
            let values = match value {
                Expr::Apply {
                    op: Operation::Results,
                    args,
                } => &args[..],
                value => std::slice::from_ref(value),
            };
            for (value, needed) in values.iter().zip(returns) {
                demand.walk(value, *needed);
            }
        }
        other => {
            let needed = statement_demand(other, |register| demand.of(register));
            for (expr, needed) in other.operands().into_iter().zip(needed) {
                demand.walk(expr, needed);
            }
        }
    }
    let Some(reads) = ssa.implicit_reads.get(&position) else {
        return;
    };
    let named: Vec<RegisterIndex> = stmt.unnamed_call_reads().collect();
    let sources: Vec<_> = stmt.preserved_output_sources().collect();
    let outputs = stmt.call_outputs();
    for (register, value) in reads {
        let read = match stmt.call() {
            Some(call) if named.contains(register) => call.convention.unnamed_bits(*register),
            Some(_) => 0,
            // A return hands the whole register on.
            None => u64::MAX,
        };
        let needed = sources
            .iter()
            .filter(|(_, source)| source == register)
            .map(|(index, _)| &outputs[*index].dest)
            .fold(read, |needed, dest| {
                needed | demand.of(dest.index) & mask(u32::from(dest.width))
            });
        demand.need(*value, needed);
    }
}

fn private_store_demands(ir: &FunctionIr) -> Option<FxHashMap<(usize, usize), u64>> {
    let mut stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
    if !stmts.any(|stmt| matches!(&stmt.kind, StmtKind::Store { .. })) {
        return None;
    }
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    if vlk_ir::ir::memory::frame_addresses_escape(&ir.code.blocks, sp)
        || ir
            .code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            // A call whose arguments are known reads its stack arguments
            // through them; any other may read the frame below its own.
            .any(vlk_ir::ir::Stmt::may_read_passed_stack)
    {
        return None;
    }
    fn slot(addr: &Expr, frame: i64, sp: RegisterIndex) -> Option<i64> {
        vlk_ir::ir::frame::frame_slot(addr, frame, sp)
    }
    fn range(addr: &Expr, width: u8, frame: i64, sp: RegisterIndex) -> Option<(i64, i64)> {
        if !(1..=8).contains(&width) {
            return None;
        }
        let start = slot(addr, frame, sp)?;
        let end = start.checked_add(i64::from(width))?;
        Some((start, end))
    }
    fn loads(expr: &Expr, frame: i64, sp: RegisterIndex, read: &mut Vec<(i64, i64)>) -> Option<()> {
        if let Expr::Load { addr, width, .. } = expr {
            let range = range(addr, *width, frame, sp)?;
            read.push(range);
        }
        for child in vlk_ir::ir::visit::children(expr) {
            loads(child, frame, sp, read)?;
        }
        Some(())
    }
    let volatile = VolatileSlots::of(ir);
    let frames = vlk_ir::ir::frame::displacements(ir);
    let mut read = Vec::new();
    let mut stores = Vec::new();
    for (block, body) in ir.code.blocks.iter().enumerate() {
        for ((at, stmt), frame) in body.stmts.iter().enumerate().zip(&frames[block]) {
            let frame = (*frame)?;
            if matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index == sp) {
                continue;
            }
            if let StmtKind::Store { addr, width, .. } = &stmt.kind {
                let (start, end) = range(addr, *width, frame, sp)?;
                if start >= -(vlk_arch::arch::STACK_SPAN as i64)
                    && end <= 0
                    && !volatile.hold(Address::stack(start), *width)
                {
                    stores.push(((block, at), start, end));
                }
            }
            for operand in stmt.operands() {
                loads(operand, frame, sp, &mut read)?;
            }
            if let Some((addr, accessed)) = stmt.machine_memory()
                && accessed.reads
            {
                let start = slot(addr, frame, sp)?;
                read.push((start, start.checked_add(i64::from(accessed.bytes))?));
            }
        }
    }
    // Those that touch as one, ascending.
    read.sort_unstable();
    read.dedup_by(|(from, to), (_, end)| {
        let touches = *from <= *end;
        if touches {
            *end = (*end).max(*to);
        }
        touches
    });
    Some(
        stores
            .into_iter()
            .map(|(position, start, end)| {
                let mut bits = 0;
                for byte in start..end {
                    let before = read.partition_point(|(from, _)| *from <= byte);
                    if before > 0 && byte < read[before - 1].1 {
                        // Which byte of the stored value the one at this
                        // address is.
                        let place = if ir.big_endian {
                            end - 1 - byte
                        } else {
                            byte - start
                        };
                        bits |= 0xffu64 << (place * 8);
                    }
                }
                (position, bits)
            })
            .collect(),
    )
}

/// What the variable `register` of `ir` holds wherever it is read, where one statement
/// alone writes it.
fn only_value(ir: &FunctionIr, register: RegisterIndex) -> Option<&Expr> {
    if !vlk_ir::ir::is_temp(register) {
        return None;
    }
    let mut found = None;
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        let mut writes = false;
        vlk_ir::ir::visit::for_each_write(stmt, |written| writes |= written == register);
        if writes {
            let StmtKind::Assign { dest, value, .. } = &stmt.kind else {
                return None;
            };
            if dest.width != 64 || found.replace(value).is_some() {
                return None;
            }
        }
    }
    found
}

/// Whether a switch of `ir` has a case for every value its index can be computed to.
fn cases_cover(ir: &FunctionIr, index: &Expr, cases: &[(i64, u64)]) -> bool {
    use super::ranges::{Fact, expression};
    let index = match index {
        Expr::Reg {
            index: register,
            width: 64,
        } => only_value(ir, *register).unwrap_or(index),
        index => index,
    };
    let values: FxHashSet<u64> = cases.iter().map(|(value, _)| *value as u64).collect();
    expression(index, &|_, _| Some(Fact::TOP)).is_some_and(|fact| {
        fact.hi < values.len() as u64 && (0..=fact.hi).all(|value| values.contains(&value))
    })
}

/// Whether every statement and edge of the function is modeled, and it returns
/// as many values as `returns` has masks, if it has any.
pub(super) fn demands_known(ir: &FunctionIr, returns: &[u64]) -> bool {
    if ir.code.blocks.is_empty() {
        return false;
    }
    let starts: FxHashSet<_> = ir.code.blocks.iter().map(|block| block.start).collect();
    if ir
        .code
        .landing_pads
        .iter()
        .any(|(pad, _)| !starts.contains(pad))
    {
        return false;
    }
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        match &stmt.kind {
            StmtKind::Unsupported { .. }
            | StmtKind::BrIndirect { .. }
            | StmtKind::BrifFlags { .. } => return false,
            StmtKind::Br { target, .. } | StmtKind::Brif { target, .. }
                if !starts.contains(target) =>
            {
                return false;
            }
            StmtKind::Switch {
                index,
                cases,
                default,
                ..
            } if (default.is_none() && !cases_cover(ir, index, cases))
                || cases.iter().any(|(_, target)| !starts.contains(target))
                || default.is_some_and(|target| !starts.contains(&target)) =>
            {
                return false;
            }
            _ => {}
        }
    }
    returns.is_empty() || returns_values(ir, returns.len())
}

/// Whether every return gives `count` values.
pub(crate) fn returns_values(ir: &FunctionIr, count: usize) -> bool {
    let mut stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
    stmts.all(|stmt| match &stmt.kind {
        StmtKind::Ret {
            value:
                Expr::Apply {
                    op: Operation::Results,
                    args,
                },
            ..
        } => args.len() == count,
        StmtKind::Ret { .. } => count == 1,
        _ => true,
    })
}

/// The entry-register bits observed by effects and the requested result pieces.
/// An empty result mask list keeps every returned bit observable.
pub fn entry_demands(ir: &FunctionIr, returns: &[u64]) -> Option<FxHashMap<RegisterIndex, u64>> {
    let built = std::cell::OnceCell::new();
    let ssa = |ir| built.get_or_init(|| build(ir)).as_ref();
    let [demands] = entry_demands_in(ir, ssa, [returns])?;
    Some(demands)
}

/// The [`entry_demands`] for each of `returns`, all of one length, where `ssa` gives the SSA
/// form of the function `ir` is or borrows.
pub(crate) fn entry_demands_in<'s, F: Borrow<FunctionIr>, const N: usize>(
    ir: F,
    ssa: impl FnOnce(F) -> Option<&'s Ssa>,
    returns: [&[u64]; N],
) -> Option<[FxHashMap<RegisterIndex, u64>; N]> {
    if !demands_known(ir.borrow(), returns[0]) {
        return None;
    }
    let stores = private_store_demands(ir.borrow()).unwrap_or_default();
    let ssa = ssa(ir)?;
    Some(returns.map(|returns| {
        let demand = demanded_bits(ssa, returns, &stores);
        ssa.entry
            .iter()
            .map(|(register, value)| (*register, demand.get(*value).copied().unwrap_or(0)))
            .collect()
    }))
}

/// The bits observed of what the direct calls of each callee leave in the return register,
/// for each of the masks `returned` of the bits observed of a value the function itself
/// returns.
pub fn result_demands(ir: FunctionIr, returned: [u64; 2]) -> Option<FxHashMap<u64, [u64; 2]>> {
    if !demands_known(&ir, &returned[..1]) {
        return None;
    }
    let stores = private_store_demands(&ir).unwrap_or_default();
    let ssa = own(ir)?;
    let demands = returned.map(|returned| demanded_bits(&ssa, &[returned], &stores));
    let mut observed: FxHashMap<u64, [u64; 2]> = FxHashMap::default();
    for (block, body) in ssa.ir.code.blocks.iter().enumerate() {
        for (position, stmt) in body.stmts.iter().enumerate() {
            let Some(Call {
                target: Some(target),
                ..
            }) = stmt.call()
            else {
                continue;
            };
            let left = ssa.implicit_writes.get(&(block, position));
            let values = (stmt.primary_call_output().map(|output| output.dest.index))
                .into_iter()
                .chain(
                    left.into_iter()
                        .flatten()
                        .filter(|(register, _)| *register == vlk_arch::arch::RETURN)
                        .map(|(_, value)| *value),
                );
            let observed = observed.entry(*target).or_default();
            for value in values {
                for (observed, demand) in observed.iter_mut().zip(&demands) {
                    *observed |= demand.get(value).copied().unwrap_or(0);
                }
            }
        }
    }
    Some(observed)
}

/// The registers of `candidates` no bit of whose entry value is observed;
/// None where [`entry_demands`] knows nothing.
pub fn unobserved_on_entry(
    ir: &FunctionIr,
    returns: &[u64],
    mut candidates: FxHashSet<RegisterIndex>,
) -> Option<FxHashSet<RegisterIndex>> {
    if !demands_known(ir, returns) || !super::distinct_outputs(ir) {
        return None;
    }
    // Only a register live where the code starts can be read as it entered,
    // so most functions need no SSA form to tell.
    let cfg = vlk_ir::ir::cfg::Cfg::of(ir);
    let live = vlk_ir::ir::cfg::Liveness::of(ir);
    let read = cfg.reached().iter().enumerate().any(|(block, reached)| {
        (block == 0 || !*reached)
            && candidates
                .iter()
                .any(|candidate| live.enters(block, *candidate))
    });
    if read {
        let demanded = entry_demands(ir, returns)?;
        candidates.retain(|register| demanded.get(register).copied().unwrap_or(0) == 0);
    }
    Some(candidates)
}

/// A partial write keeps the register's other bits: `v = (r & ~m) | x`. Where nothing
/// looks at the kept bits, they never matter and the write is just `v = x`; with nothing
/// written, `v = r & ~m`, it is zero. The same holds inside a larger value.
pub fn narrow_partial_writes(ir: &mut FunctionIr) {
    crate::observer::checked(
        "ssa::demand::narrow_partial_writes",
        ir,
        narrow_partial_writes_unchecked,
    )
}

fn narrow_partial_writes_unchecked(ir: &mut FunctionIr) {
    fn combines(expr: &Expr) -> bool {
        matches!(
            expr,
            Expr::Bin {
                op: BinOp::Or | BinOp::And,
                ..
            }
        ) || vlk_ir::ir::visit::children(expr).into_iter().any(combines)
    }
    let mut statements = ir.code.blocks.iter().flat_map(|block| &block.stmts);
    if !statements.any(|stmt| stmt.operands().into_iter().any(combines)) {
        return;
    }
    // An unmodeled instruction or an unknown jump may read any bit.
    if ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| {
            matches!(
                &stmt.kind,
                StmtKind::Unsupported { .. } | StmtKind::BrIndirect { .. }
            )
        })
    {
        return;
    }
    let mut volatile = MayBeVolatile::of(ir);
    let Some(mut ssa) = take(ir) else {
        return;
    };
    let demand = demanded_bits(&ssa, &[], &FxHashMap::default());
    if let Some(entry) = ssa.entry.get(&volatile.sp) {
        volatile.sp = *entry;
    }
    for stmt in ssa
        .ir
        .code
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.stmts)
    {
        let needed = statement_demand(stmt, |value| demand.get(value).copied().unwrap_or(0));
        for (operand, needed) in stmt.operands_mut().into_iter().zip(needed) {
            drop_unread(operand, needed, &volatile);
        }
    }
    *ir = lower(ssa);
}

/// Takes out of `expr`, of which `needed` bits are read, the operands that set none of them.
fn drop_unread(expr: &mut Expr, needed: u64, volatile: &MayBeVolatile) {
    /// The bits that may be set.
    fn set(expr: &Expr) -> u64 {
        match expr {
            Expr::Bin {
                op: BinOp::And,
                rhs,
                ..
            } => rhs.known_bits().unwrap_or(u64::MAX),
            Expr::Bin {
                op: BinOp::Shl,
                lhs,
                rhs,
                ..
            } => match rhs.as_ref() {
                Expr::Const(count, _) if *count < 64 => set(lhs) << count,
                _ => u64::MAX,
            },
            Expr::Const(..) => super::ranges::of(expr).possible(),
            _ => u64::MAX,
        }
    }
    let unread = |expr: &Expr| {
        needed & set(expr) == 0 && !volatile.reads(expr) && !vlk_ir::ir::visit::faults(expr)
    };
    while let Expr::Bin {
        op: BinOp::Or,
        lhs,
        rhs,
        ..
    } = expr
    {
        let read = if unread(lhs) {
            rhs
        } else if unread(rhs) {
            lhs
        } else {
            break;
        };
        *expr = std::mem::replace(read.as_mut(), Expr::number(0));
    }
    if matches!(expr, Expr::Bin { op: BinOp::And, .. }) && unread(expr) {
        *expr = Expr::number(0);
        return;
    }
    let below = operand_demand(expr, needed);
    for (child, needed) in vlk_ir::ir::visit::children_mut(expr).into_iter().zip(below) {
        drop_unread(child, needed, volatile);
    }
}
