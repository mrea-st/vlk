//! What the code of a function shows of the objects its pointers point to: the accesses
//! through each pointer, with their addresses taken apart, and what holds the pointer.

use std::collections::BTreeMap;
use vlk_arch::arch::RegisterIndex;

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::{pointer_bits, pointer_bytes};
use vlk_ir::ir::visit::address_terms;
use vlk_ir::ir::{BinOp, Cond, Expr, FunctionIr, MachineAccess, Stmt, StmtKind, visit};
use vlk_types::types::{CType, Precision};

use super::bits::{Use, Uses, for_each_operand};
use super::members::{self, Layout};
use super::{Shown, field_type, index_constants, pointers, settle};
use crate::types::declared_pointers::{FrameSlots, holds_pointer};
use crate::types::variables::{MixedAccess, variable_types};
use crate::types::widths::registers_read_narrow;

/// Where a statement is: its block and its place there.
type Position = (usize, usize);

struct MemoryAccess {
    addr: Expr,
    at: Position,
    width: u8,
    /// None where it tells nothing.
    shown: Option<Shown>,
    /// Whether it loads a byte of which the code only tests bits.
    tested: bool,
}

/// The terms of [`address_terms`] but the constants that are subtracted.
fn terms_mut(expr: &mut Expr, pointer: u8) -> Vec<&mut Expr> {
    // How many operands of `expr` are sums of terms in turn.
    let sums = match expr {
        Expr::Bin { op: BinOp::Add, .. } => 2,
        Expr::Bin {
            op: BinOp::And,
            rhs,
            ..
        } if pointer == 4 && matches!(rhs.as_ref(), Expr::Const(0xffff_ffff, _)) => 1,
        Expr::Bin {
            op: BinOp::Sub,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(..)) => 1,
        _ => return vec![expr],
    };
    visit::children_mut(expr)
        .into_iter()
        .take(sums)
        .flat_map(|operand| terms_mut(operand, pointer))
        .collect()
}

/// `value` as an index and its scale, also for `i + i * k`, where there is one.
fn index_scale(value: &Expr) -> Option<(&Expr, u64)> {
    let (inner, scale) = visit::scaled(value);
    match repeated(inner) {
        Some((index, times)) => Some((index, times.wrapping_mul(scale))),
        None => (scale != 1).then_some((inner, scale)),
    }
}

fn repeated(value: &Expr) -> Option<(&Expr, u64)> {
    let Expr::Bin {
        op: BinOp::Add,
        lhs,
        rhs,
        ..
    } = value
    else {
        return None;
    };
    [(lhs, rhs), (rhs, lhs)]
        .into_iter()
        .find_map(|(one, other)| {
            let (index, times) = visit::scaled(other);
            (index == one.as_ref()).then_some((one.as_ref(), times.wrapping_add(1)))
        })
}

/// The constant terms of the sum `expr`, added up.
pub(crate) fn summed_constant(expr: &Expr) -> u64 {
    let mut terms = Vec::new();
    visit::sum_terms(expr, false, &mut terms);
    constant_of(&terms)
}

/// The constants among the `terms` of a sum, added up.
pub(crate) fn constant_of(terms: &[(&Expr, bool)]) -> u64 {
    terms.iter().fold(0u64, |sum, (term, negative)| match term {
        Expr::Const(value, _) if *negative => sum.wrapping_sub(*value),
        Expr::Const(value, _) => sum.wrapping_add(*value),
        _ => sum,
    })
}

fn gcd(a: u64, b: u64) -> u64 {
    if b == 0 { a } else { gcd(b, a % b) }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
enum Base {
    Register(RegisterIndex),
    Slot,
}

/// An address taken apart at the pointer it adds to.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
struct Place {
    base: Base,
    /// The constants its indexes are scaled by.
    scales: Vec<u64>,
    /// Whether it adds something else, which may have been scaled elsewhere.
    unscaled: bool,
    constant: i64,
    /// What the constants inside its indexes add: (i + c) * scale reaches c * scale
    /// past i * scale.
    within_indexes: u64,
}

impl Place {
    fn steps_by_elements(&self) -> bool {
        !self.unscaled && !self.scales.contains(&0)
    }

    /// What divides both `scale` and everything its indexes are scaled by.
    fn scale(&self, scale: u64) -> u64 {
        self.scales.iter().copied().fold(scale, gcd)
    }

    fn split(&self) -> Split {
        Split {
            base: self.base,
            constant: self.constant,
        }
    }

    fn fixed(&self) -> bool {
        self.scales.is_empty() && !self.unscaled
    }
}

/// What holds a pointer: registers, and slots that only ever hold it.
#[derive(Default)]
struct Holders<'a> {
    registers: FxHashSet<RegisterIndex>,
    slots: FxHashSet<&'a Expr>,
    pointer: u8,
}

impl Holders<'_> {
    /// The holder that `term` reads whole.
    fn base(&self, term: &Expr) -> Option<Base> {
        match term {
            Expr::Reg { index, width }
                if *width == self.pointer * 8 && self.registers.contains(index) =>
            {
                Some(Base::Register(*index))
            }
            Expr::Load { addr, width, .. }
                if *width == self.pointer && self.slots.contains(&**addr) =>
            {
                Some(Base::Slot)
            }
            _ => None,
        }
    }

    /// Whether the value of `expr` comes from the pointer; one loaded through it is
    /// another value.
    fn used_in(&self, expr: &Expr) -> bool {
        match expr {
            Expr::Reg { index, .. } => self.registers.contains(index),
            Expr::Load { .. } => self.base(expr).is_some(),
            other => visit::children(other)
                .into_iter()
                .any(|child| self.used_in(child)),
        }
    }

    /// `addr` taken apart, or None where it uses the pointer in another way than adding
    /// to it once. `scale` gives what a register holds an index scaled by.
    fn place(
        &self,
        addr: &Expr,
        constants: &FxHashMap<RegisterIndex, u64>,
        scale: impl Fn(RegisterIndex) -> Option<u64>,
    ) -> Option<Place> {
        let whole = |term: &Expr| match term {
            Expr::Reg { index, width } if *width == self.pointer * 8 => Some(*index),
            _ => None,
        };
        let mut terms = Vec::new();
        address_terms(addr, false, self.pointer, &mut terms);
        let mut base = None;
        let mut scales = Vec::new();
        let mut unscaled = false;
        let mut constant = 0u64;
        let mut within_indexes = 0u64;
        for (term, negative) in terms {
            if let Expr::Const(value, _) = term {
                if term.is_address() {
                    return None;
                }
                constant = if negative {
                    constant.wrapping_sub(*value)
                } else {
                    constant.wrapping_add(*value)
                };
                continue;
            }
            if negative {
                return None;
            }
            if let Some(found) = self.base(term) {
                if base.replace(found).is_some() {
                    return None;
                }
                continue;
            }
            if self.used_in(term) {
                return None;
            }
            let (index, factor) = visit::scaled(term);
            if let Some(scale) = whole(index).and_then(&scale) {
                scales.push(scale.wrapping_mul(factor));
            } else if index == term {
                unscaled = true;
            } else {
                scales.push(factor);
                let inner = whole(index)
                    .and_then(|index| constants.get(&index).copied())
                    .unwrap_or_else(|| summed_constant(index));
                within_indexes = within_indexes.wrapping_add(inner.wrapping_mul(factor));
            }
        }
        let unused = 64 - u32::from(self.pointer) * 8;
        Some(Place {
            base: base?,
            scales,
            unscaled,
            constant: (constant << unused) as i64 >> unused,
            within_indexes,
        })
    }
}

/// Each register some definition of which copies another whole, with the register each of its
/// definitions copies, if it is such a copy: of the register itself, or a whole load of a
/// frame slot that only ever holds it.
pub(crate) struct Copies {
    sources: BTreeMap<RegisterIndex, Vec<Option<RegisterIndex>>>,
    copied_to: FxHashMap<RegisterIndex, Vec<RegisterIndex>>,
}

impl Copies {
    pub(crate) fn of(ir: &FunctionIr, frame: &FrameSlots) -> Self {
        let bits = pointer_bits(ir.isa);
        let stmts = || ir.code.blocks.iter().flat_map(|block| &block.stmts);
        let copied = |stmt: &Stmt| match &stmt.kind {
            StmtKind::Assign { dest, value, .. } if holds_pointer(dest.width, bits) => {
                let source = match value {
                    Expr::Reg { index, width } if holds_pointer(*width, bits) => *index,
                    _ => *frame.held.get(&frame.loaded(value)?)?,
                };
                Some((dest.index, source))
            }
            _ => None,
        };
        let mut sources: BTreeMap<RegisterIndex, Vec<Option<RegisterIndex>>> = stmts()
            .filter_map(copied)
            .map(|(dest, _)| (dest, Vec::new()))
            .collect();
        // A parameter holds what the caller passed before any copy.
        for param in &ir.declaration.params {
            if let Some(sources) = sources.get_mut(&param.index) {
                sources.push(None);
            }
        }
        if !sources.is_empty() {
            for stmt in stmts() {
                let source = copied(stmt).map(|(_, source)| source);
                visit::for_each_write(stmt, |register| {
                    if let Some(sources) = sources.get_mut(&register) {
                        sources.push(source);
                    }
                });
            }
        }
        let mut copied_to: FxHashMap<RegisterIndex, Vec<RegisterIndex>> = FxHashMap::default();
        for (dest, sources) in &sources {
            for source in sources.iter().flatten() {
                copied_to.entry(*source).or_default().push(*dest);
            }
        }
        Copies { sources, copied_to }
    }

    /// `base` and the registers that only ever hold a copy of it. A reload of a
    /// register from its own slot copies the register.
    fn among(&self, base: RegisterIndex) -> FxHashSet<RegisterIndex> {
        let mut aliases = FxHashSet::from_iter([base]);
        let mut pending = vec![base];
        while let Some(register) = pending.pop() {
            for dest in self.copied_to.get(&register).into_iter().flatten() {
                if !aliases.contains(dest)
                    && self.sources[dest].iter().all(|source| {
                        source.is_some_and(|source| source == *dest || aliases.contains(&source))
                    })
                {
                    aliases.insert(*dest);
                    pending.push(*dest);
                }
            }
        }
        aliases
    }

    /// The register `base` copies, through copies every definition of which is one, from
    /// registers that are `taken`.
    pub(crate) fn copied_from(
        &self,
        base: RegisterIndex,
        taken: impl Fn(RegisterIndex) -> bool,
    ) -> RegisterIndex {
        let mut root = base;
        let mut seen = vec![root];
        loop {
            let Some(sources) = self.sources.get(&root) else {
                return root;
            };
            let mut others = sources.iter().filter(|source| **source != Some(root));
            let Some(Some(source)) = others.next().copied() else {
                return root;
            };
            if others.any(|other| *other != Some(source))
                || seen.contains(&source)
                || !taken(source)
            {
                return root;
            }
            root = source;
            seen.push(root);
        }
    }
}

/// How a function writes its registers and memory, for finding what holds a pointer.
struct Writes {
    /// The assignments to each register that only assignments as wide as a pointer write.
    values: FxHashMap<RegisterIndex, Vec<Position>>,
    /// A store to each address that every store writes the same whole register to, by
    /// that register.
    slots: FxHashMap<RegisterIndex, Vec<Position>>,
    /// The registers of `values` that some assignment sets to a sum with each register,
    /// or with what is loaded whole from the address of a store in `slots`.
    register_sums: FxHashMap<RegisterIndex, Vec<RegisterIndex>>,
    slot_sums: FxHashMap<Position, Vec<RegisterIndex>>,
}

fn positions(ir: &FunctionIr) -> impl Iterator<Item = (Position, &Stmt)> {
    ir.code.blocks.iter().enumerate().flat_map(|(at, block)| {
        block
            .stmts
            .iter()
            .enumerate()
            .map(move |(position, stmt)| ((at, position), stmt))
    })
}

fn stmt_at(ir: &FunctionIr, (block, position): Position) -> &Stmt {
    &ir.code.blocks[block].stmts[position]
}

impl Writes {
    fn of(ir: &FunctionIr) -> Self {
        let pointer = pointer_bytes(ir.isa);
        let mut stored: FxHashMap<&Expr, (Position, Option<RegisterIndex>)> = FxHashMap::default();
        let mut values: FxHashMap<RegisterIndex, Vec<Position>> = FxHashMap::default();
        let mut others: FxHashSet<RegisterIndex> = FxHashSet::default();
        let mut atomic = false;
        for (at, stmt) in positions(ir) {
            match &stmt.kind {
                StmtKind::Store {
                    addr, value, width, ..
                } => {
                    let register = match value {
                        Expr::Reg { index, .. } if *width == pointer => Some(*index),
                        _ => None,
                    };
                    let (_, known) = stored.entry(addr).or_insert((at, register));
                    if *known != register {
                        *known = None;
                    }
                }
                StmtKind::Assign { dest, .. } => {
                    if dest.width == pointer * 8 {
                        values.entry(dest.index).or_default().push(at);
                    } else {
                        others.insert(dest.index);
                    }
                }
                _ => {
                    atomic |= stmt.machine_access() != MachineAccess::None;
                    visit::for_each_write(stmt, |register| {
                        others.insert(register);
                    });
                }
            }
        }
        values.retain(|register, _| !others.contains(register));
        let sp = vlk_arch::arch::stack_pointer(ir.isa);
        if atomic && !crate::passes::memory::fixed_private_frame(ir, sp) {
            stored.clear();
        } else if atomic {
            stored.retain(|addr, _| crate::passes::memory::private_address(addr, pointer, sp));
        }
        let stored: FxHashMap<_, _> = stored
            .into_iter()
            .filter_map(|(addr, (at, register))| Some((addr, (at, register?))))
            .collect();
        let mut slots: FxHashMap<RegisterIndex, Vec<Position>> = FxHashMap::default();
        for (at, register) in stored.values() {
            slots.entry(*register).or_default().push(*at);
        }
        let mut register_sums: FxHashMap<RegisterIndex, Vec<RegisterIndex>> = FxHashMap::default();
        let mut slot_sums: FxHashMap<Position, Vec<RegisterIndex>> = FxHashMap::default();
        for (_, stmt) in positions(ir) {
            let StmtKind::Assign { dest, value, .. } = &stmt.kind else {
                continue;
            };
            if !values.contains_key(&dest.index) {
                continue;
            }
            let mut terms = Vec::new();
            address_terms(value, false, pointer, &mut terms);
            for (term, negative) in terms {
                match term {
                    Expr::Reg { index, width } if !negative && *width == pointer * 8 => {
                        register_sums.entry(*index).or_default().push(dest.index);
                    }
                    Expr::Load { addr, width, .. } if !negative && *width == pointer => {
                        if let Some((at, _)) = stored.get(&**addr) {
                            slot_sums.entry(*at).or_default().push(dest.index);
                        }
                    }
                    _ => {}
                }
            }
        }
        Writes {
            values,
            slots,
            register_sums,
            slot_sums,
        }
    }
}

/// How often the code sets each register, to tell those that hold one value throughout.
#[derive(Default)]
pub(crate) struct Settings {
    counts: FxHashMap<RegisterIndex, usize>,
    params: FxHashSet<RegisterIndex>,
}

impl Settings {
    pub(crate) fn of(ir: &FunctionIr) -> Self {
        let mut counts: FxHashMap<RegisterIndex, usize> = FxHashMap::default();
        for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
            let mut count = |register| *counts.entry(register).or_insert(0) += 1;
            match &stmt.kind {
                // What a call clobbers is the machine's: a parameter read after it is
                // still the parameter.
                StmtKind::Call(call) => {
                    let set: FxHashSet<RegisterIndex> = call
                        .outputs
                        .iter()
                        .map(|output| output.dest.index)
                        .collect();
                    set.into_iter().for_each(&mut count);
                }
                _ => visit::statement_writes(stmt)
                    .into_iter()
                    .for_each(&mut count),
            }
        }
        let params: FxHashSet<RegisterIndex> = ir
            .declaration
            .params
            .iter()
            .map(|param| param.index)
            .collect();
        // A variable some way reads before it is set may hold its last value there.
        if !ir.code.blocks.is_empty() {
            for register in vlk_ir::ir::cfg::Liveness::of(ir).entering(0) {
                if !params.contains(&register) {
                    *counts.entry(register).or_insert(0) += 1;
                }
            }
        }
        Settings { counts, params }
    }

    /// Whether `register` is a parameter or a variable, and none of the machine.
    pub(crate) fn is_variable(&self, register: RegisterIndex) -> bool {
        self.params.contains(&register) || register >= vlk_ir::ir::TEMP_BASE
    }

    /// Whether `register` is a parameter that is never set or a variable set once.
    pub(crate) fn single(&self, register: RegisterIndex) -> bool {
        let count = self.counts.get(&register).copied().unwrap_or(0);
        if self.params.contains(&register) {
            count == 0
        } else {
            count == 1 && register >= vlk_ir::ir::TEMP_BASE
        }
    }
}

/// The registers that hold a scaled index (`i << n`, `i * k`, `i + i * k`).
#[derive(Default)]
struct Indexes {
    /// The index and the scale of each, with the place of its assignment.
    scaled: FxHashMap<RegisterIndex, (Expr, u64, Position)>,
    settings: Settings,
}

impl Indexes {
    fn of(ir: &FunctionIr, settings: Settings) -> Self {
        let scaled = positions(ir)
            .filter_map(|(at, stmt)| match &stmt.kind {
                StmtKind::Assign { dest, value, .. }
                    if dest.index >= vlk_ir::ir::VARIABLE_BASE && settings.single(dest.index) =>
                {
                    let (index, scale) = index_scale(value)?;
                    Some((dest.index, (index.clone(), scale, at)))
                }
                _ => None,
            })
            .collect();
        Indexes { scaled, settings }
    }

    /// The index and the scale that `register` holds, where the index reads the same at
    /// `used` as where the register is set: in the same block when nothing between
    /// writes what it reads, elsewhere when it reads no memory and only registers that
    /// hold one value.
    fn at(&self, ir: &FunctionIr, register: RegisterIndex, used: Position) -> Option<(&Expr, u64)> {
        let (index, scale, (block, set)) = self.scaled.get(&register)?;
        let mut reads = FxHashSet::default();
        visit::collect_reads(index, &mut reads);
        let memory = visit::reads_memory(index);
        let same = if used.0 == *block && used.1 > *set {
            ir.code.blocks[*block].stmts[set + 1..used.1]
                .iter()
                .all(|stmt| {
                    visit::statement_writes(stmt)
                        .iter()
                        .all(|register| !reads.contains(&register))
                        && !(memory
                            && !matches!(
                                vlk_ir::ir::memory::may_write(stmt),
                                vlk_ir::ir::memory::MayWrite::Nothing
                            ))
                })
        } else {
            !memory && reads.iter().all(|register| self.settings.single(*register))
        };
        same.then_some((index, *scale))
    }

    /// The statements of `ir` that add a register holding a scaled index to a pointer of
    /// `holders`, with the index itself in its place.
    fn put_back(&self, ir: &FunctionIr, holders: &Holders<'_>) -> Vec<(Position, Stmt)> {
        if self.scaled.is_empty() {
            return Vec::new();
        }
        positions(ir)
            .filter(|(_, stmt)| {
                visit::statement_reads(stmt)
                    .iter()
                    .any(|register| self.scaled.contains_key(register))
            })
            .filter_map(|(at, stmt)| {
                let mut stmt = stmt.clone();
                let mut changed = false;
                for operand in stmt.operands_mut() {
                    changed |= put_back(operand, holders, &|register| self.at(ir, register, at));
                }
                changed.then_some((at, stmt))
            })
            .collect()
    }

    /// Writes the statements of [`Indexes::put_back`] to `ir` and takes out the
    /// assignments of the registers that nothing reads any more.
    fn write_back(&self, ir: &mut FunctionIr, changed: Vec<(Position, Stmt)>) {
        for ((block, position), stmt) in changed {
            ir.code.blocks[block].stmts[position] = stmt;
        }
        let read: FxHashSet<RegisterIndex> = ir
            .code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .flat_map(visit::statement_reads)
            .collect();
        for block in &mut ir.code.blocks {
            block.stmts.retain(|stmt| {
                !matches!(&stmt.kind, StmtKind::Assign { dest, .. }
                    if self.scaled.contains_key(&dest.index) && !read.contains(&dest.index))
            });
        }
    }
}

fn put_back<'i>(
    expr: &mut Expr,
    holders: &Holders<'_>,
    index_of: &impl Fn(RegisterIndex) -> Option<(&'i Expr, u64)>,
) -> bool {
    let sum = matches!(
        expr,
        Expr::Bin {
            op: BinOp::Add | BinOp::Sub,
            ..
        }
    ) && {
        let mut terms = Vec::new();
        address_terms(expr, false, holders.pointer, &mut terms);
        terms
            .iter()
            .any(|(term, negative)| !negative && holders.base(term).is_some())
    };
    let parts: Vec<&mut Expr> = if sum {
        terms_mut(expr, holders.pointer)
    } else {
        visit::children_mut(expr).into_iter().collect()
    };
    let mut changed = false;
    for part in parts {
        let found = match visit::scaled(part) {
            (Expr::Reg { index, width }, factor) if sum && *width == holders.pointer * 8 => {
                index_of(*index).map(|(index, scale)| (index, scale.wrapping_mul(factor)))
            }
            _ => None,
        };
        match found {
            Some((index, scale)) => {
                *part = Expr::bin(BinOp::Mul, index.clone(), Expr::number(scale));
                changed = true;
            }
            None => changed |= put_back(part, holders, index_of),
        }
    }
    changed
}

/// What the pointers of a function are found from, gathered once for the many pointers
/// asked about. It holds until the code changes.
pub(in crate::analysis) struct Accesses {
    accesses: Vec<MemoryAccess>,
    /// The accesses whose address takes a value from each register, and from what each
    /// address holds.
    by_register: FxHashMap<RegisterIndex, Vec<usize>>,
    by_slot: FxHashMap<Expr, Vec<usize>>,
    constants: FxHashMap<RegisterIndex, u64>,
    indexes: Indexes,
    writes: Writes,
    copies: Copies,
    pub(super) frame: FrameSlots,
    pointer: u8,
}

/// The registers and slots that hold a pointer or one stepped from it, with the parts of
/// each value the registers are assigned.
struct Sources<'ir> {
    holders: Holders<'ir>,
    definitions: BTreeMap<RegisterIndex, Vec<Place>>,
}

/// How a register holds a pointer.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Held {
    Throughout,
    /// Unless it is an index, and then what it is added to points to no structure.
    MayBeIndex,
    /// It is written later, and only the slots it was stored to keep the pointer.
    InSlots,
}

/// The structure that the accesses through a pointer show.
pub(super) struct Pointed {
    pub(super) layout: Layout,
    /// The size of an element where it points into an array of them.
    pub(super) size: Option<u64>,
    /// The other registers that hold a pointer to the start of one.
    pub(super) copies: Vec<RegisterIndex>,
}

impl Accesses {
    pub(in crate::analysis) fn of(ir: &FunctionIr) -> Self {
        let frame = FrameSlots::of(ir);
        let copies = Copies::of(ir, &frame);
        Self::with(ir, frame, copies, Settings::of(ir))
    }

    /// [`Self::of`], from what is known of `ir` already.
    pub(in crate::analysis) fn with(
        ir: &FunctionIr,
        frame: FrameSlots,
        copies: Copies,
        settings: Settings,
    ) -> Self {
        fn sources(
            addr: &Expr,
            pointer: u8,
            registers: &mut Vec<RegisterIndex>,
            slots: &mut Vec<Expr>,
        ) {
            match addr {
                Expr::Reg { index, .. } => registers.push(*index),
                Expr::Load { addr, width, .. } => {
                    if *width == pointer {
                        slots.push(addr.as_ref().clone());
                    }
                }
                other => {
                    for child in visit::children(other) {
                        sources(child, pointer, registers, slots);
                    }
                }
            }
        }
        let pointer = pointer_bytes(ir.isa);
        let accesses = memory_accesses(ir);
        let mut by_register: FxHashMap<RegisterIndex, Vec<usize>> = FxHashMap::default();
        let mut by_slot: FxHashMap<Expr, Vec<usize>> = FxHashMap::default();
        for (at, access) in accesses.iter().enumerate() {
            let (mut registers, mut slots) = (Vec::new(), Vec::new());
            sources(&access.addr, pointer, &mut registers, &mut slots);
            for register in registers {
                by_register.entry(register).or_default().push(at);
            }
            for slot in slots {
                by_slot.entry(slot).or_default().push(at);
            }
        }
        Accesses {
            accesses,
            by_register,
            by_slot,
            constants: index_constants(ir),
            indexes: Indexes::of(ir, settings),
            writes: Writes::of(ir),
            copies,
            frame,
            pointer,
        }
    }

    /// The registers `register` is copied to whole.
    pub(super) fn copies_of(&self, register: RegisterIndex) -> &[RegisterIndex] {
        self.copies
            .copied_to
            .get(&register)
            .map_or(&[], Vec::as_slice)
    }

    /// The number that the first access a number past `register` reaches, which holds a
    /// pointer then.
    /// None where a copy of it is used as a number, or an access adds it to a place in the
    /// image, which it is an index into: `mapped` tells whether something lies at an
    /// address.
    pub(super) fn pointee(
        &self,
        ir: &FunctionIr,
        register: RegisterIndex,
        mapped: &dyn Fn(u64) -> bool,
    ) -> Option<CType> {
        let copies = self.copies.among(register);
        if !copies.iter().all(|copy| super::only_offset(ir, *copy)) {
            return None;
        }
        let holders = self.holding(copies);
        let through = self.through(&holders);
        let indexes = through.iter().any(|access| {
            let mut terms = Vec::new();
            address_terms(&access.addr, false, self.pointer, &mut terms);
            terms
                .iter()
                .any(|(term, _)| term.is_address() || term.place().is_some_and(mapped))
        });
        if indexes {
            return None;
        }
        through.into_iter().find_map(|access| {
            let place = holders.place(&access.addr, &self.constants, |_| None)?;
            let float = access.shown.filter(|shown| *shown == Shown::Float);
            (place.fixed() && matches!(access.width, 1 | 2 | 4 | 8))
                .then(|| field_type(access.width, float.unwrap_or_default()))
        })
    }

    /// The registers whose value the addresses of the accesses take, or that a slot
    /// they load from holds.
    pub(super) fn pointers(&self) -> impl Iterator<Item = RegisterIndex> {
        let held = self.by_slot.keys().filter_map(|addr| {
            let slot = self.frame.places.get(addr)?;
            self.frame.held.get(slot).copied()
        });
        self.by_register.keys().copied().chain(held)
    }

    fn through(&self, holders: &Holders<'_>) -> Vec<&MemoryAccess> {
        let registers = holders
            .registers
            .iter()
            .filter_map(|register| self.by_register.get(register));
        let slots = holders
            .slots
            .iter()
            .filter_map(|slot| self.by_slot.get(*slot));
        let mut found: Vec<usize> = registers.chain(slots).flatten().copied().collect();
        found.sort_unstable();
        found.dedup();
        found.into_iter().map(|at| &self.accesses[at]).collect()
    }

    /// What holds the pointer in `register`, or in a slot alone unless it is `direct`,
    /// and what steps it by whole elements.
    fn sources<'ir>(
        &self,
        ir: &'ir FunctionIr,
        register: RegisterIndex,
        direct: bool,
        indexes: &Indexes,
    ) -> Sources<'ir> {
        let writes = &self.writes;
        let slots = writes.slots.get(&register).map_or(&[][..], Vec::as_slice);
        // Every register some definition of which adds to a holder, and then
        // only those every definition of which splits, stepping themselves or
        // each other as loops do. Only registers assignments alone define can
        // become holders.
        let sums =
            |register: RegisterIndex| writes.register_sums.get(&register).into_iter().flatten();
        let mut reached: Vec<RegisterIndex> = slots
            .iter()
            .filter_map(|at| writes.slot_sums.get(at))
            .flatten()
            .chain(direct.then(|| sums(register)).into_iter().flatten())
            .copied()
            .collect();
        let mut definitions: BTreeMap<RegisterIndex, Vec<Place>> = BTreeMap::new();
        while let Some(found) = reached.pop() {
            if found != register && !definitions.contains_key(&found) {
                definitions.insert(found, Vec::new());
                reached.extend(sums(found));
            }
        }
        let mut holders = Holders {
            registers: definitions
                .keys()
                .copied()
                .chain(direct.then_some(register))
                .collect(),
            slots: slots
                .iter()
                .filter_map(|at| match &stmt_at(ir, *at).kind {
                    StmtKind::Store { addr, .. } => Some(addr),
                    _ => None,
                })
                .collect(),
            pointer: self.pointer,
        };
        loop {
            let before = definitions.len();
            definitions.retain(|register, places| {
                let found: Option<Vec<Place>> = writes.values[register]
                    .iter()
                    .map(|at| match &stmt_at(ir, *at).kind {
                        StmtKind::Assign { value, .. } => holders
                            .place(value, &self.constants, |register| {
                                indexes.at(ir, register, *at).map(|(_, scale)| scale)
                            })
                            .filter(Place::steps_by_elements),
                        _ => None,
                    })
                    .collect();
                match found {
                    Some(found) => {
                        *places = found;
                        true
                    }
                    None => {
                        holders.registers.remove(register);
                        false
                    }
                }
            });
            if definitions.len() == before {
                return Sources {
                    holders,
                    definitions,
                };
            }
        }
    }

    /// None where an access uses the pointer in a way no split shows.
    fn strides(
        &self,
        ir: &FunctionIr,
        sources: &Sources<'_>,
        register: RegisterIndex,
        direct: bool,
        indexes: &Indexes,
    ) -> Option<Strides> {
        let mut scale = 0;
        let touched = self
            .through(&sources.holders)
            .into_iter()
            .map(|access| {
                let place = sources
                    .holders
                    .place(&access.addr, &self.constants, |register| {
                        indexes.at(ir, register, access.at).map(|(_, scale)| scale)
                    })
                    .filter(Place::steps_by_elements)?;
                scale = place.scale(scale);
                Some((place.split(), access.width, access.shown))
            })
            .collect::<Option<Vec<_>>>()?;
        let definitions = sources.definitions.iter().map(|(register, places)| {
            scale = places.iter().fold(scale, |scale, place| place.scale(scale));
            (*register, each_once(places.iter().map(Place::split)))
        });
        Some(Strides {
            param: register,
            direct,
            definitions: definitions.collect(),
            touched: each_once(touched),
            scale,
            pointer: self.pointer,
        })
    }

    pub(in crate::analysis) fn strides_of(
        &self,
        ir: &FunctionIr,
        base: RegisterIndex,
    ) -> Option<Strides> {
        let indexes = Indexes::default();
        let sources = self.sources(ir, base, true, &indexes);
        self.strides(ir, &sources, base, true, &indexes)
    }

    /// The members read through `holders`, each register of which may point past the
    /// start of the structure by its offset in `offsets`.
    fn layout(
        &self,
        holders: &Holders<'_>,
        offsets: &FxHashMap<RegisterIndex, i64>,
        minimum: usize,
    ) -> Option<Layout> {
        let mut fields: BTreeMap<(u64, u8), Shown> = BTreeMap::new();
        let mut indexed: Vec<members::Indexed> = Vec::new();
        for access in self.through(holders) {
            if !matches!(access.width, 1 | 2 | 4 | 8) {
                return None;
            }
            let shown = access.shown.unwrap_or_default();
            let place = holders.place(&access.addr, &self.constants, |_| None)?;
            let from = match place.base {
                Base::Register(register) => offsets.get(&register).copied().unwrap_or(0),
                Base::Slot => 0,
            };
            let constant = place.constant.wrapping_add(from) as u64;
            if !place.fixed() {
                indexed.push(members::Indexed {
                    constant: constant.wrapping_add(place.within_indexes),
                    width: access.width,
                    stride: if place.unscaled {
                        0
                    } else {
                        place.scales.iter().copied().fold(0, gcd)
                    },
                    shown,
                });
                continue;
            }
            if constant >= 1 << 31 {
                return None;
            }
            // An access C could not place as a member, such as one wide access to
            // two adjacent fields, leaves the members it overlaps.
            if constant.is_multiple_of(u64::from(access.width)) {
                let known = fields.entry((constant, access.width)).or_default();
                *known = shown.max(*known);
            }
        }
        // Indexed accesses of one width, which every fixed one shares, may be
        // the elements of an array of scalars rather than members.
        if let Some(first) = indexed.first() {
            let element = u64::from(first.width);
            if indexed.iter().all(|access| {
                access.width == first.width
                    && access.stride.is_multiple_of(element)
                    && access.constant.is_multiple_of(element)
            }) && fields
                .keys()
                .all(|(offset, other)| *other == first.width && offset.is_multiple_of(element))
            {
                return None;
            }
        }
        if reads_several(&fields, &indexed) {
            return None;
        }
        // An access that fits no member reads through a cast.
        let arrays = members::place(&indexed, &mut fields);
        let layout = Layout {
            fields: settle(&fields)?,
            arrays,
            tested: Vec::new(),
        }
        .with_tested(self.tested(holders, offsets));
        (layout.placed(None, self.pointer) && layout.members(self.pointer) >= minimum)
            .then_some(layout)
    }

    /// The offsets, ascending, of the bytes read through `holders` as in [`Self::layout`]
    /// of which the code only tests bits.
    fn tested(&self, holders: &Holders<'_>, offsets: &FxHashMap<RegisterIndex, i64>) -> Vec<u64> {
        let through = self.through(holders);
        if !through.iter().any(|access| access.tested) {
            return Vec::new();
        }
        let mut bytes: BTreeMap<u64, bool> = BTreeMap::new();
        for access in through.iter().filter(|access| access.width == 1) {
            let Some(place) = holders.place(&access.addr, &self.constants, |_| None) else {
                return Vec::new();
            };
            let from = match place.base {
                Base::Register(register) => offsets.get(&register).copied().unwrap_or(0),
                Base::Slot => 0,
            };
            if place.fixed() {
                let offset = place.constant.wrapping_add(from) as u64;
                *bytes.entry(offset).or_insert(true) &= access.tested;
            }
        }
        bytes
            .into_iter()
            .filter_map(|(offset, tested)| tested.then_some(offset))
            .collect()
    }

    /// [`Self::tested`] through any of `registers` and `slots`.
    pub(in crate::analysis) fn tested_through(
        &self,
        registers: FxHashSet<RegisterIndex>,
        slots: &[i64],
    ) -> Vec<u64> {
        let mut holders = self.holding(registers);
        let slots = slots.iter().flat_map(|slot| self.frame.addresses(*slot));
        holders.slots.extend(slots);
        self.tested(&holders, &FxHashMap::default())
    }

    fn holding(&self, registers: FxHashSet<RegisterIndex>) -> Holders<'_> {
        Holders {
            slots: self.frame.holding(&registers),
            registers,
            pointer: self.pointer,
        }
    }

    /// The fields read through `base` and the registers and slots holding what it
    /// copies, or the copies of it.
    pub(in crate::analysis) fn layout_at_least(
        &self,
        base: RegisterIndex,
        minimum: usize,
    ) -> Option<Layout> {
        let holders = self.holding(self.copies.among(self.copies.copied_from(base, |_| true)));
        self.layout(&holders, &FxHashMap::default(), minimum)
    }

    /// The fields read through the pointers a frame slot holds.
    pub(in crate::analysis) fn slot_layout(&self, slot: i64, minimum: usize) -> Option<Layout> {
        let holders = Holders {
            registers: FxHashSet::default(),
            slots: self.frame.addresses(slot),
            pointer: self.pointer,
        };
        self.layout(&holders, &FxHashMap::default(), minimum)
    }

    /// The structure the pointer in `register` points at: an element of an array, or
    /// else, for one held throughout, one read at fixed offsets. The code of `ir` changes where another form shows it: an index scaled
    /// in a register of its own goes back into the addresses, and a register that
    /// points past the start of the structure comes to point at the start.
    pub(super) fn pointed(
        &mut self,
        ir: &mut FunctionIr,
        register: RegisterIndex,
        held: Held,
    ) -> Option<Pointed> {
        let direct = held != Held::InSlots;
        let indexes = &self.indexes;
        let sources = self.sources(ir, register, direct, indexes);
        let array = self
            .strides(ir, &sources, register, direct, indexes)
            .and_then(|strides| strides.array(2));
        let mut changed = false;
        let (pointed, offsets) = match array {
            Some(array) => {
                let put_back = indexes.put_back(ir, &sources.holders);
                changed = !put_back.is_empty();
                if changed {
                    indexes.write_back(ir, put_back);
                }
                let pointed = Pointed {
                    layout: Layout::scalars(array.fields),
                    size: Some(array.size),
                    copies: array.elements,
                };
                (pointed, pointers::movable(ir, &array.phases))
            }
            None if held == Held::Throughout => self.fixed(ir, register)?,
            None => return None,
        };
        let mut pointed = pointed;
        let moved = pointers::normalize(ir, offsets);
        if changed || !moved.is_empty() {
            *self = Accesses::of(ir);
        }
        pointed.copies.extend(moved);
        pointed.copies.retain(|copy| *copy != register);
        pointed.copies.sort_unstable();
        pointed.copies.dedup();
        Some(pointed)
    }

    /// The structure read at fixed offsets from `base`, its copies and the registers that
    /// always point a constant past it, with the constant of each of those.
    fn fixed(
        &self,
        ir: &FunctionIr,
        base: RegisterIndex,
    ) -> Option<(Pointed, Vec<(RegisterIndex, u64)>)> {
        let copies = self.copies.among(base);
        self.adjusted(ir, base, &copies).or_else(|| {
            let mut aliases: Vec<RegisterIndex> = copies.iter().copied().collect();
            aliases.sort_unstable();
            let layout = self.layout(&self.holding(copies), &FxHashMap::default(), 2)?;
            let pointed = Pointed {
                layout,
                size: None,
                copies: aliases,
            };
            Some((pointed, Vec::new()))
        })
    }

    fn adjusted(
        &self,
        ir: &FunctionIr,
        base: RegisterIndex,
        copies: &FxHashSet<RegisterIndex>,
    ) -> Option<(Pointed, Vec<(RegisterIndex, u64)>)> {
        let mut offsets = self.constant_offsets(ir, base);
        offsets.extend(copies.iter().map(|copy| (*copy, 0)));
        let mut moved: Vec<(RegisterIndex, u64)> = offsets
            .iter()
            .filter(|(_, offset)| **offset != 0)
            .map(|(register, offset)| (*register, *offset as u64))
            .collect();
        // Nothing tells which bytes these reach.
        let unknown = ir
            .code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| stmt.machine_access() == MachineAccess::Unknown);
        if moved.is_empty() || unknown {
            return None;
        }
        moved.sort_unstable();
        let (at_start, past): (FxHashSet<RegisterIndex>, FxHashSet<RegisterIndex>) =
            offsets.keys().partition(|register| offsets[register] == 0);
        let mut aliases: Vec<RegisterIndex> = at_start.iter().copied().collect();
        aliases.sort_unstable();
        let mut holders = self.holding(at_start);
        holders.registers.extend(past);
        let layout = self.layout(&holders, &offsets, 2)?;
        let distinct = layout.arrays.is_empty() && !layout.has_union(self.pointer);
        (distinct && pointers::movable(ir, &moved).len() == moved.len()).then_some((
            Pointed {
                layout,
                size: None,
                copies: aliases,
            },
            moved,
        ))
    }

    /// How far past `base` each register points that every definition gives one constant
    /// distance from it.
    fn constant_offsets(
        &self,
        ir: &FunctionIr,
        base: RegisterIndex,
    ) -> FxHashMap<RegisterIndex, i64> {
        let mut definitions = self
            .sources(ir, base, true, &Indexes::default())
            .definitions;
        definitions.retain(|_, places| places.iter().all(Place::fixed));
        let from = |offsets: &FxHashMap<RegisterIndex, i64>, place: &Place| match place.base {
            Base::Slot => Some(place.constant),
            Base::Register(register) => offsets.get(&register)?.checked_add(place.constant),
        };
        let mut offsets = FxHashMap::from_iter([(base, 0i64)]);
        loop {
            let before = offsets.len();
            for (register, places) in &definitions {
                if !offsets.contains_key(register)
                    && let Some(offset) = places.iter().find_map(|place| from(&offsets, place))
                {
                    offsets.insert(*register, offset);
                }
            }
            if offsets.len() == before {
                break;
            }
        }
        loop {
            let wrong: Vec<RegisterIndex> = offsets
                .iter()
                .filter(|(register, offset)| {
                    definitions.get(register).is_some_and(|places| {
                        places
                            .iter()
                            .any(|place| from(&offsets, place) != Some(**offset))
                    })
                })
                .map(|(register, _)| *register)
                .collect();
            if wrong.is_empty() {
                return offsets;
            }
            for register in wrong {
                offsets.remove(&register);
            }
        }
    }
}

/// The variables of a function that hold floats.
struct Floats {
    registers: FxHashMap<RegisterIndex, Precision>,
    returned: Option<Precision>,
}

impl Floats {
    fn of(ir: &FunctionIr) -> Self {
        let params = ir.declaration.params.iter();
        let mut registers: FxHashMap<RegisterIndex, Precision> = params
            .filter_map(|param| Some((param.index, param.ty.precision()?)))
            .collect();
        let returned = ir.held_result();
        fn computes(expr: &Expr) -> bool {
            matches!(expr, Expr::Apply { op, .. }
                if op.result_precision().or(op.argument_precision()).is_some())
                || visit::children(expr).into_iter().any(computes)
        }
        let mut stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
        if !registers.is_empty()
            || returned.is_some()
            || stmts.any(|stmt| stmt.operands().into_iter().any(computes))
        {
            let narrow = registers_read_narrow(ir);
            let types = variable_types(ir, &narrow, returned, MixedAccess::Untyped);
            let types = types.into_iter();
            registers.extend(types.filter_map(|(register, ty)| Some((register, ty.precision()?))));
        }
        Self {
            registers,
            returned,
        }
    }

    /// Whether `value` is a float of so many `bytes`.
    fn holds(&self, value: &Expr, bytes: u8) -> bool {
        let precision = match visit::low_word(value) {
            Expr::Reg { index, .. } => self.registers.get(index).copied(),
            Expr::Apply { op, .. } => op.result_precision(),
            _ => None,
        };
        precision.is_some_and(|precision| precision.bits() == bytes * 8)
    }

    /// Whether what `stmt` loads whole is a float of so many `bytes`.
    fn takes(&self, stmt: &Stmt, bytes: u8) -> bool {
        let precision = match &stmt.kind {
            StmtKind::Assign { dest, .. } => self.registers.get(&dest.index).copied(),
            StmtKind::Ret { .. } => self.returned,
            _ => None,
        };
        precision.is_some_and(|precision| precision.bits() == bytes * 8)
    }
}

fn memory_accesses(ir: &FunctionIr) -> Vec<MemoryAccess> {
    let mut accesses = Vec::new();
    // A load into a variable only ever used as a signed number, or compared as one
    // itself, reads a signed field.
    let signs = crate::types::signs::SignEvidence::of(ir);
    let uses = Uses::of(ir);
    let floats = Floats::of(ir);
    for (at, stmt) in positions(ir) {
        if let StmtKind::Store { addr, value, width } = &stmt.kind {
            accesses.push(MemoryAccess {
                addr: addr.clone(),
                at,
                width: *width,
                shown: floats.holds(value, *width).then_some(Shown::Float),
                tested: false,
            });
        }
        if let Some((addr, accessed)) = stmt.machine_memory() {
            // Lanes side by side are touched as the slots of a whole vector are.
            let width = if accessed.element == accessed.bytes {
                accessed.bytes
            } else {
                accessed.bytes.min(8)
            };
            for offset in (0..accessed.bytes).step_by(usize::from(width.max(1))) {
                accesses.push(MemoryAccess {
                    addr: if offset == 0 {
                        addr.clone()
                    } else {
                        Expr::bin(BinOp::Add, addr.clone(), Expr::number(offset.into()))
                    },
                    at,
                    width,
                    shown: None,
                    tested: false,
                });
            }
        }
        let compared = matches!(
            &stmt.kind,
            StmtKind::Brif {
                cond: Cond::Lt | Cond::Le | Cond::Gt | Cond::Ge,
                ..
            }
        );
        for (position, operand) in stmt.operands().into_iter().enumerate() {
            match operand {
                Expr::Load {
                    addr,
                    width,
                    signed: false,
                } if compared
                    || matches!(&stmt.kind, StmtKind::Assign { dest, .. }
                        if u32::from(dest.width) == u32::from(*width) * 8
                            && signs.signed.contains(&dest.index)
                            && !signs.unsigned.contains(&dest.index)) =>
                {
                    accesses.push(MemoryAccess {
                        addr: addr.as_ref().clone(),
                        at,
                        width: *width,
                        shown: Some(Shown::Signed),
                        tested: false,
                    });
                    loads(addr, Use::Other, at, &mut accesses);
                }
                Expr::Load { width, .. } if floats.takes(stmt, *width) => {
                    loads(operand, Use::Float(*width), at, &mut accesses);
                }
                _ => loads(operand, uses.of_operand(stmt, position), at, &mut accesses),
            }
        }
    }
    join_copies(ir, &mut accesses);
    accesses
}

/// Has what the code copies from one place to another be a float in both where it is in one.
fn join_copies(ir: &FunctionIr, accesses: &mut [MemoryAccess]) {
    let is_float = |access: &&MemoryAccess| access.shown == Some(Shown::Float);
    let mut pending: Vec<(Expr, u8)> = (accesses.iter().filter(is_float))
        .map(|access| (access.addr.clone(), access.width))
        .collect();
    if pending.is_empty() {
        return;
    }
    let stmts = || ir.code.blocks.iter().flat_map(|block| &block.stmts);
    let load = |value: &Expr| match value {
        Expr::Load { addr, width, .. } => Some((addr.as_ref().clone(), *width)),
        _ => None,
    };
    let mut loaded: FxHashMap<RegisterIndex, Option<(Expr, u8)>> = FxHashMap::default();
    for stmt in stmts() {
        visit::for_each_write(stmt, |register| {
            let from = match &stmt.kind {
                StmtKind::Assign { value, .. } if !loaded.contains_key(&register) => load(value),
                _ => None,
            };
            loaded.insert(register, from);
        });
    }
    let mut copies: FxHashMap<(Expr, u8), Vec<Expr>> = FxHashMap::default();
    for stmt in stmts() {
        let StmtKind::Store { addr, value, width } = &stmt.kind else {
            continue;
        };
        let from = match value {
            Expr::Reg { index, .. } => loaded.get(index).cloned().flatten(),
            value => load(value),
        };
        if let Some((from, _)) = from.filter(|(_, read)| read == width) {
            let places = copies.entry((from.clone(), *width)).or_default();
            places.push(addr.clone());
            let places = copies.entry((addr.clone(), *width)).or_default();
            places.push(from);
        }
    }
    let mut floats: FxHashSet<(Expr, u8)> = FxHashSet::default();
    while let Some(place) = pending.pop() {
        if floats.contains(&place) {
            continue;
        }
        let others = copies.get(&place).into_iter().flatten();
        pending.extend(others.map(|other| (other.clone(), place.1)));
        floats.insert(place);
    }
    for access in accesses {
        // Only what is copied is new.
        let place = (access.addr.clone(), access.width);
        if copies.contains_key(&place) && floats.contains(&place) {
            access.shown = Some(Shown::Float);
        }
    }
}

/// Adds the loads of `expr`, whose value is `used` so.
fn loads(expr: &Expr, used: Use, at: Position, out: &mut Vec<MemoryAccess>) {
    let (loaded, extended) = match expr {
        Expr::SignExtend { value, width } if matches!(value.as_ref(), Expr::Load { width: loaded, .. } if loaded == width) => {
            (value.as_ref(), true)
        }
        _ => (expr, false),
    };
    if let Expr::Load {
        addr,
        width,
        signed,
    } = loaded
    {
        out.push(MemoryAccess {
            addr: addr.as_ref().clone(),
            at,
            width: *width,
            shown: Some(if used == Use::Float(*width) {
                Shown::Float
            } else if *signed || extended {
                Shown::Signed
            } else {
                Shown::Unsigned
            }),
            tested: *width == 1 && used == Use::Tested && !extended,
        });
    }
    for_each_operand(loaded, used, |operand, used| loads(operand, used, at, out));
}

const MAX_STRUCTURE_SIZE: u64 = 1 << 16;

struct Array {
    size: u64,
    fields: Vec<(u64, CType)>,
    elements: Vec<RegisterIndex>,
    phases: Vec<(RegisterIndex, u64)>,
}

/// What the accesses through a pointer show of the array of structures it points
/// into, apart from the IR they come from: each access split at the pointer or at a
/// register stepping it, with its width and sign, and the definitions of those
/// registers.
#[derive(serde::Serialize, serde::Deserialize)]
pub(crate) struct Strides {
    param: RegisterIndex,
    direct: bool,
    /// By register, ascending.
    definitions: Box<[(RegisterIndex, Box<[Split]>)]>,
    touched: Box<[(Split, u8, Option<Shown>)]>,
    /// The greatest number that divides what every index in them is scaled by.
    scale: u64,
    pointer: u8,
}

/// The pointer an address adds to, and the constant it adds.
#[derive(Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
struct Split {
    base: Base,
    constant: i64,
}

/// `items` in order, each where it comes first.
fn each_once<T: Copy + Eq + std::hash::Hash>(items: impl IntoIterator<Item = T>) -> Box<[T]> {
    let mut seen = FxHashSet::default();
    let items = items.into_iter().filter(|item| seen.insert(*item));
    items.collect()
}

impl Strides {
    /// The fields of an element `size` bytes long.
    pub(in crate::analysis) fn with_size(&self, size: u64) -> Option<Vec<(u64, CType)>> {
        if !(2..=MAX_STRUCTURE_SIZE).contains(&size) || !self.scale.is_multiple_of(size) {
            return None;
        }
        self.arrange(size, 0).map(|array| array.fields)
    }

    /// The element size the accesses show.
    pub(in crate::analysis) fn size(&self) -> Option<u64> {
        self.array(1).map(|array| array.size)
    }

    /// The fields must sit where C would place them, so that the size is the
    /// structure's own and indexing by it moves as the code does.
    fn array(&self, minimum: usize) -> Option<Array> {
        let sizes = 2..=MAX_STRUCTURE_SIZE;
        if self.scale != 0 {
            return sizes
                .contains(&self.scale)
                .then(|| self.arrange(self.scale, minimum))
                .flatten();
        }
        // Without an index, the steps of a loop's pointer give the size, or a
        // multiple of it when the loop handles several elements a turn: then
        // the fields repeat within a step.
        let step = self
            .definitions
            .iter()
            .flat_map(|(register, splits)| {
                splits
                    .iter()
                    .filter(move |split| split.base == Base::Register(*register))
            })
            .map(|split| split.constant.unsigned_abs())
            .fold(0, gcd);
        if !sizes.contains(&step) {
            return None;
        }
        let whole = self.arrange(step, minimum)?;
        let fields: FxHashMap<u64, &CType> = whole
            .fields
            .iter()
            .map(|(offset, ty)| (*offset, ty))
            .collect();
        let period = (2..step).filter(|size| step % size == 0).find(|size| {
            whole
                .fields
                .iter()
                .all(|(offset, ty)| fields.get(&((offset + size) % step)) == Some(&ty))
        });
        match period {
            Some(size) => self.arrange(size, minimum),
            None => Some(whole),
        }
    }

    fn arrange(&self, size: u64, minimum: usize) -> Option<Array> {
        // Where in an element each pointer points; a register stepped by whole
        // elements keeps its place.
        let mut phases: FxHashMap<Base, u64> = FxHashMap::from_iter([(Base::Slot, 0)]);
        if self.direct {
            phases.insert(Base::Register(self.param), 0);
        }
        let within = |phase: u64, constant: i64| {
            (i128::from(phase) + i128::from(constant)).rem_euclid(i128::from(size)) as u64
        };
        loop {
            let mut progress = false;
            for (register, splits) in &self.definitions {
                let own = Base::Register(*register);
                if phases.contains_key(&own) {
                    continue;
                }
                if let Some(phase) = splits.iter().find_map(|split| {
                    if split.base == own {
                        return None;
                    }
                    Some(within(*phases.get(&split.base)?, split.constant))
                }) {
                    phases.insert(own, phase);
                    progress = true;
                }
            }
            if !progress {
                break;
            }
        }
        for (register, splits) in &self.definitions {
            let own = Base::Register(*register);
            let phase = *phases.get(&own)?;
            for split in splits {
                let (from, to) = if split.base == own {
                    (0, 0)
                } else {
                    (*phases.get(&split.base)?, phase)
                };
                if within(from, split.constant) != to {
                    return None;
                }
            }
        }

        let mut fields: BTreeMap<u64, (u8, Option<Shown>)> = BTreeMap::new();
        for (split, width, shown) in &self.touched {
            if !matches!(*width, 1 | 2 | 4 | 8) {
                return None;
            }
            let offset = within(phases[&split.base], split.constant);
            let field = fields.entry(offset).or_insert((*width, *shown));
            if field.0 != *width {
                return None;
            }
            match (field.1, *shown) {
                (Some(known), Some(shown)) if known != shown && *width < 4 => return None,
                (known, shown) => field.1 = known.max(shown),
            }
        }
        let layout = Layout::scalars(
            fields
                .into_iter()
                .map(|(offset, (width, shown))| {
                    (offset, field_type(width, shown.unwrap_or_default()))
                })
                .collect(),
        );
        if layout.fields.len() < minimum
            || layout.has_union(self.pointer)
            || !layout.placed(Some(size), self.pointer)
        {
            return None;
        }
        Some(Array {
            size,
            fields: layout.fields,
            elements: self
                .definitions
                .iter()
                .map(|(register, _)| *register)
                .filter(|register| phases[&Base::Register(*register)] == 0)
                .collect(),
            phases: self
                .definitions
                .iter()
                .filter_map(|(register, _)| {
                    let phase = phases[&Base::Register(*register)];
                    (phase != 0).then_some((*register, phase))
                })
                .collect(),
        })
    }
}

/// Whether the accesses are those of an array of scalars that starts at the pointer and is
/// also read several elements at a time, as vector code reads a text: its elements begin
/// where a wider access does, and what is at fixed offsets has one width.
fn reads_several(fields: &BTreeMap<(u64, u8), Shown>, indexed: &[members::Indexed]) -> bool {
    let first = || indexed.iter().filter(|access| access.constant == 0);
    let elements = first().filter(|access| match access.stride {
        0 => access.width == 1,
        stride => stride == u64::from(access.width),
    });
    let Some(element) = elements.map(|access| access.width).min() else {
        return false;
    };
    let mut widths = fields.keys().map(|(_, width)| *width);
    let read = widths.next();
    widths.all(|width| Some(width) == read)
        && read.is_none_or(|width| width > element)
        && (fields.contains_key(&(0, read.unwrap_or(0)))
            || first().any(|access| access.width > element))
}
