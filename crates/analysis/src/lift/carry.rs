use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;

use vlk_base::target::Isa;
use vlk_ir::ir::temporaries::{CONDITION_BYTE, CONDITION_OVERFLOW, FLAG_DISPLACED, ZERO_CARRIED};
use vlk_ir::ir::{Block, Cond, Expr, FLAG_CARRIED, FLAG_OPERANDS, RegRef, Stmt, StmtKind};

use super::{constants, flags, rounding};

/// How a block leaves the flags: as its own code set them, if it changed
/// them, or else as they came in.
#[derive(Clone, Default)]
pub(super) struct Exit {
    pub(super) flags: Option<flags::Flags>,
    pub(super) touched: bool,
    /// The flags an instruction of the block read and did not know.
    pub(super) wanted: u16,
}

impl Exit {
    /// Flags the block sets when they are known, else as they came in.
    pub(super) fn setting(flags: Option<flags::Flags>) -> Self {
        Self {
            touched: flags.is_some(),
            flags,
            wanted: 0,
        }
    }
}

/// The form in which flags pass from the blocks that set them to one that
/// reads them, the most telling first.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Form {
    /// The operands of the operation that set them, the same operation in
    /// every block.
    Operands,
    /// Their values, as a byte and the overflow flag.
    Condition,
    /// The values of those every block knows, in the same way.
    Known,
    /// The zero flag alone.
    Zero,
}

impl Form {
    const ALL: [Self; 4] = [Self::Operands, Self::Condition, Self::Known, Self::Zero];

    fn serves(self, isa: Isa) -> bool {
        match self {
            Self::Operands => true,
            Self::Condition | Self::Known => {
                matches!(isa, Isa::Arm32 | Isa::AArch64 | Isa::I386 | Isa::X86_64)
            }
            Self::Zero => matches!(isa, Isa::X86_64 | Isa::I386 | Isa::Arm32),
        }
    }

    /// What a block receives whatever set the flags.
    fn values(self) -> Option<flags::Flags> {
        match self {
            Self::Operands => None,
            Self::Condition | Self::Known => Some(received(0, 0)),
            Self::Zero => Some(flags::Flags::zero(Expr::reg(ZERO_CARRIED, 64))),
        }
    }

    /// `flags` as a block after them receives them, and the values the
    /// block that sets them passes on.
    fn pass(
        self,
        flags: &flags::Flags,
        isa: Isa,
    ) -> Option<(flags::Flags, Vec<(RegisterIndex, Expr)>)> {
        let values = match self {
            Self::Operands => {
                let (received, values) = flags.carried();
                return Some((received, FLAG_CARRIED.into_iter().zip(values).collect()));
            }
            Self::Condition => {
                let (byte, overflow) = condition_values(flags, isa)?;
                vec![(CONDITION_BYTE, byte), (CONDITION_OVERFLOW, overflow)]
            }
            Self::Known => {
                let flags = flags.settled(isa);
                let unknown = flags.unknown();
                let values = [
                    (
                        CONDITION_BYTE,
                        flags.lhs.clone(),
                        flags::ALL & !flags::OVERFLOW,
                    ),
                    (CONDITION_OVERFLOW, flags.rhs.clone(), flags::OVERFLOW),
                ];
                let values: Vec<_> = values
                    .into_iter()
                    .filter(|(_, _, held)| held & !unknown != 0)
                    .map(|(register, value, _)| (register, value))
                    .collect();
                let received = received(unknown, flags.undefined());
                return (!values.is_empty()).then_some((received, values));
            }
            Self::Zero => {
                let zero = flags
                    .test(Cond::Eq, isa)
                    .select(Expr::number(1), Expr::number(0))?;
                vec![(ZERO_CARRIED, zero)]
            }
        };
        Some((self.values()?, values))
    }

    /// What reaches a block that `first` and `second` both reach.
    fn meet(self, first: &Leaves, second: &Leaves) -> Leaves {
        match (first, second) {
            (first, second) if first == second => first.clone(),
            (Leaves::Known(first), Leaves::Known(second)) if self == Self::Known => {
                let unknown = first.unknown() | second.unknown();
                let undefined = first.undefined() & second.undefined();
                if unknown == flags::ALL {
                    Leaves::Unknown
                } else {
                    Leaves::Known(Box::new(received(unknown, undefined)))
                }
            }
            _ => Leaves::Unknown,
        }
    }
}

/// Leaves the values of `flags` for the code after a function that returns.
pub(super) fn leave(flags: &flags::Flags, isa: Isa) -> Option<Vec<Stmt>> {
    let (byte, overflow) = condition_values(flags, isa)?;
    Some(assigned_together(vec![
        (CONDITION_BYTE, byte),
        (CONDITION_OVERFLOW, overflow),
    ]))
}

/// The flags a block receives as values, but `unknown`.
pub(super) fn received(unknown: u16, undefined: u16) -> flags::Flags {
    let flags = flags::Flags::stored(
        Expr::reg(CONDITION_BYTE, 64),
        Some(Expr::reg(CONDITION_OVERFLOW, 64)),
    );
    if unknown == 0 {
        return flags;
    }
    flags.lacking(unknown, undefined)
}

/// What blocks begin with, found by lifting: the flags each block that
/// reads them unknown should start from, with the blocks before them that
/// pass their flags on, and the constants the registers hold.
#[derive(Default)]
pub(super) struct Carried {
    pub(super) constants: FxHashMap<u64, constants::Facts>,
    /// What is known of the float control register before each instruction where
    /// it need not hold its defaults.
    pub(super) controls: FxHashMap<u64, rounding::Control>,
    pub(super) entry: FxHashMap<u64, (Form, flags::Flags)>,
    exporters: FxHashMap<u64, Vec<Form>>,
    /// The flags that blocks read and did not know in some lift.
    readers: FxHashMap<u64, u16>,
    /// The blocks looked at so far. Their next flags come in no form more
    /// telling than their last, and with no flag that was not known then.
    tried: FxHashSet<u64>,
}

impl Carried {
    /// Whether the flags pass between the blocks as in `other`.
    pub(super) fn passes_as(&self, other: &Self) -> bool {
        self.entry == other.entry && self.exporters == other.exporters
    }
}

/// The flags as a byte laid out as x86's `lahf` gives them, and the
/// overflow flag, where the value of each is known.
pub(super) fn condition_values(flags: &flags::Flags, isa: Isa) -> Option<(Expr, Expr)> {
    use vlk_ir::ir::{BinOp, Cond};
    let [
        (negative, _),
        (zero, _),
        (adjust, _),
        (parity, _),
        (not_carry, _),
    ] = flags.byte_tests(isa);
    let bit = |test: flags::Test| test.select(Expr::number(1), Expr::number(0));
    let (Some(negative), Some(zero), Some(not_carry), Some(overflow)) = (
        bit(negative),
        bit(zero),
        bit(not_carry),
        bit(flags.test(Cond::Vs, isa)),
    ) else {
        return None;
    };
    let mut byte = Expr::bin(
        BinOp::Or,
        Expr::bin(
            BinOp::Or,
            Expr::bin(BinOp::Shl, negative, Expr::number(7)),
            Expr::bin(BinOp::Shl, zero, Expr::number(6)),
        ),
        not_carry,
    );
    if matches!(isa, Isa::I386 | Isa::X86_64) {
        let parity = bit(parity)?;
        let adjust = bit(adjust)?;
        byte = Expr::bin(
            BinOp::Or,
            byte,
            Expr::bin(BinOp::Shl, parity, Expr::number(2)),
        );
        byte = Expr::bin(
            BinOp::Or,
            byte,
            Expr::bin(BinOp::Shl, adjust, Expr::number(4)),
        );
    }
    Some((byte, overflow))
}

/// Which flags the blocks that read them unknown begin with, after a lift in
/// which they began as `last` says, each in the first form that every block
/// before it can pass. A block that leaves its flags unknown may do so only
/// because it did not know those before it, so it is taken to pass them until
/// a lift that gives it those shows otherwise.
pub(super) fn flags(
    isa: Isa,
    blocks: &[Block],
    exits: &FxHashMap<u64, Exit>,
    extra_targets: &FxHashSet<u64>,
    last: &Carried,
) -> Carried {
    let mut carried = Carried {
        readers: last.readers.clone(),
        tried: last.tried.clone(),
        ..Carried::default()
    };
    for (start, exit) in exits {
        if exit.wanted != 0 {
            *carried.readers.entry(*start).or_default() |= exit.wanted;
        }
    }
    let mut wanted: Vec<u16> = blocks
        .iter()
        .map(|block| carried.readers.get(&block.start).copied().unwrap_or(0))
        .collect();
    let mut readers: Vec<usize> = (0..blocks.len())
        .filter(|index| wanted[*index] != 0)
        .collect();
    if readers.is_empty() {
        return carried;
    }
    let predecessors = flag_predecessors(blocks);
    let mut forms: Vec<Passing<'_>> = Form::ALL
        .into_iter()
        .filter(|form| form.serves(isa))
        .map(|form| Passing {
            isa,
            form,
            blocks,
            exits,
            tried: &last.tried,
            extra_targets,
            predecessors: &predecessors,
            left: vec![None; blocks.len()],
            arriving: vec![None; blocks.len()],
        })
        .collect();
    let mut seen: FxHashSet<usize> = readers.iter().copied().collect();
    while let Some(index) = readers.pop() {
        let start = blocks[index].start;
        carried.tried.insert(start);
        let before = last.entry.get(&start);
        let allowed = |form: Form, flags: &flags::Flags| {
            !last.tried.contains(&start)
                || before.is_some_and(|(last, held)| {
                    let fewer = held.unknown() & !flags.unknown() == 0;
                    (*last as u8) < form as u8
                        || *last == form && (held == flags || form == Form::Known && fewer)
                })
        };
        let found = forms.iter_mut().find_map(|passing| {
            let form = passing.form;
            let Leaves::Known(flags) = passing.arriving(index) else {
                return None;
            };
            // The zero flag alone passes in its own form.
            let supplied = wanted[index] & !flags.unknown();
            let zero = supplied == flags::ZERO && Form::Zero.serves(isa);
            let useful = form != Form::Known || supplied != 0 && !zero;
            (useful && allowed(form, flags)).then(|| (form, (**flags).clone()))
        });
        let Some((form, flags)) = found else {
            continue;
        };
        carried.entry.insert(start, (form, flags));
        for setter in setters(blocks, exits, &predecessors, index) {
            let start = blocks[setter].start;
            let forms = carried.exporters.entry(start).or_default();
            if !forms.contains(&form) {
                forms.push(form);
                forms.sort_unstable_by_key(|form| *form as u8);
            }
            let passed = exits[&start]
                .flags
                .as_ref()
                .and_then(|flags| form.pass(flags, isa));
            let known = passed.is_some_and(|(flags, _)| flags.unknown() & wanted[index] == 0);
            if known && !last.tried.contains(&start) {
                continue;
            }
            let more = wanted[index] & !wanted[setter] != 0;
            wanted[setter] |= wanted[index];
            if seen.insert(setter) || more {
                readers.push(setter);
            }
        }
    }
    carried
}

/// Normal predecessors in block and successor order, including repeated edges.
pub(super) fn flag_predecessors(blocks: &[Block]) -> vlk_ir::ir::cfg::Lists<usize> {
    vlk_ir::ir::cfg::Cfg::normal(blocks).predecessors
}

/// The flags that a block leaves, or that reach one.
#[derive(Clone, PartialEq)]
enum Leaves {
    /// Those that reach the block; at the start of one, none that has been
    /// looked at yet.
    Passed,
    Known(Box<flags::Flags>),
    Unknown,
}

/// Whether `block` leaves the flags as they came in.
fn passes(block: &Block, exits: &FxHashMap<u64, Exit>) -> bool {
    exits.get(&block.start).is_some_and(|exit| !exit.touched)
}

/// The flags that pass between the blocks in one form, found for the blocks asked about and
/// those they come through.
struct Passing<'a> {
    isa: Isa,
    form: Form,
    blocks: &'a [Block],
    exits: &'a FxHashMap<u64, Exit>,
    tried: &'a FxHashSet<u64>,
    extra_targets: &'a FxHashSet<u64>,
    predecessors: &'a vlk_ir::ir::cfg::Lists<usize>,
    left: Vec<Option<Leaves>>,
    arriving: Vec<Option<Leaves>>,
}

impl Passing<'_> {
    fn leaves(&self, block: &Block) -> Leaves {
        let form = self.form;
        let Some(exit) = self.exits.get(&block.start) else {
            return Leaves::Unknown;
        };
        if !exit.touched {
            return Leaves::Passed;
        }
        let passed = (exit.flags.as_ref()).and_then(|flags| form.pass(flags, self.isa));
        // An instruction left unsupported may set flags in a way not known here.
        let decided = !matches!(form, Form::Condition | Form::Known) || !unsupported(block);
        let flags = match passed {
            Some((flags, _)) if decided => Some(flags),
            Some(_) if exit.wanted == 0 => None,
            _ if self.tried.contains(&block.start) => None,
            _ => form.values(),
        };
        flags.map_or(Leaves::Unknown, |flags| Leaves::Known(Box::new(flags)))
    }

    /// What reaches block `index`, by a forward pass over the blocks it comes through: a join
    /// keeps flags only where every block before it leaves the same, or those that each of
    /// them knows. A jump-table case may be entered by a jump the blocks do not show, so it
    /// never takes flags.
    fn arriving(&mut self, index: usize) -> &Leaves {
        let mut through = Vec::new();
        let mut pending = vec![index];
        while let Some(index) = pending.pop() {
            if self.arriving[index].is_some() {
                continue;
            }
            let before = &self.predecessors[index];
            let open = index == 0
                || self.extra_targets.contains(&self.blocks[index].start)
                || before.is_empty();
            if open {
                self.arriving[index] = Some(Leaves::Unknown);
                continue;
            }
            self.arriving[index] = Some(Leaves::Passed);
            through.push(index);
            for &before in before {
                if self.left[before].is_none() {
                    self.left[before] = Some(self.leaves(&self.blocks[before]));
                }
                if self.left[before] == Some(Leaves::Passed) {
                    pending.push(before);
                }
            }
        }
        through.sort_unstable();
        let mut changed = true;
        while changed {
            changed = false;
            for &index in &through {
                let merged = self.merged(index);
                if self.arriving[index].as_ref() != Some(&merged) {
                    self.arriving[index] = Some(merged);
                    changed = true;
                }
            }
        }
        self.arriving[index].as_ref().expect("a block just found")
    }

    fn merged(&self, index: usize) -> Leaves {
        let mut merged = Leaves::Passed;
        for &before in &self.predecessors[index] {
            let leaves = match &self.left[before] {
                Some(Leaves::Passed) => &self.arriving[before],
                leaves => leaves,
            };
            let leaves = leaves.as_ref().expect("a block flags come through");
            if merged == Leaves::Passed {
                merged = leaves.clone();
            } else if *leaves != Leaves::Passed {
                merged = self.form.meet(&merged, leaves);
            }
        }
        merged
    }
}

fn unsupported(block: &Block) -> bool {
    block
        .stmts
        .iter()
        .any(|stmt| matches!(&stmt.kind, StmtKind::Unsupported { .. }))
}

/// The blocks that set the flags block `index` begins with: those reached
/// backwards from it through blocks that leave the flags alone.
fn setters(
    blocks: &[Block],
    exits: &FxHashMap<u64, Exit>,
    predecessors: &vlk_ir::ir::cfg::Lists<usize>,
    index: usize,
) -> Vec<usize> {
    let mut work = predecessors[index].to_vec();
    let mut seen = FxHashSet::default();
    let mut found = Vec::new();
    while let Some(before) = work.pop() {
        if !seen.insert(before) {
            continue;
        }
        if passes(&blocks[before], exits) {
            work.extend(predecessors[before].iter().copied());
        } else {
            found.push(before);
        }
    }
    found
}

/// Ends a block: a block whose flags carry on passes their values, before
/// the branches that leave it.
pub(super) fn finish_block(
    exit: Exit,
    isa: Isa,
    start: u64,
    mut stmts: Vec<Stmt>,
    carried: &Carried,
    exits: &mut FxHashMap<u64, Exit>,
) -> Block {
    if exit.touched
        && let Some(flags) = &exit.flags
        && let Some(forms) = carried.exporters.get(&start)
    {
        let mut values: Vec<(RegisterIndex, Expr)> = Vec::new();
        for (_, passed) in forms.iter().filter_map(|form| form.pass(flags, isa)) {
            for (register, value) in passed {
                if values.iter().all(|(other, _)| *other != register) {
                    values.push((register, value));
                }
            }
        }
        let branches = stmts
            .iter()
            .rev()
            .take_while(|stmt| {
                matches!(
                    &stmt.kind,
                    StmtKind::Br { .. }
                        | StmtKind::Brif { .. }
                        | StmtKind::BrifFlags { .. }
                        | StmtKind::Switch { .. }
                        | StmtKind::BrIndirect { .. }
                )
            })
            .count();
        let at = stmts.len() - branches;
        stmts.splice(at..at, assigned_together(values));
    }
    let calls = stmts
        .iter()
        .any(|stmt| matches!(&stmt.kind, StmtKind::Call(_)));
    exits.insert(
        start,
        Exit {
            touched: exit.touched || calls,
            ..exit
        },
    );
    Block { start, stmts }
}

/// Assignments that give each register its value as if all were made at
/// once: a value that reads a register another assigns comes before it.
fn assigned_together(mut values: Vec<(RegisterIndex, Expr)>) -> Vec<Stmt> {
    let assign = |index, value| Stmt::assign(RegRef { index, width: 64 }, value);
    let mut stmts = Vec::new();
    while !values.is_empty() {
        let free = values.iter().enumerate().position(|(index, (slot, _))| {
            values.iter().enumerate().all(|(other, (_, value))| {
                other == index || vlk_ir::ir::visit::count_register(value, *slot) == 0
            })
        });
        let (slot, value) = values.remove(free.unwrap_or(0));
        if free.is_none() {
            stmts.push(assign(FLAG_DISPLACED, Expr::reg(slot, 64)));
            let renamed = FxHashMap::from_iter([(slot, FLAG_DISPLACED)]);
            for (_, value) in &mut values {
                vlk_ir::ir::visit::rename_registers(value, &renamed);
            }
        }
        stmts.push(assign(slot, value));
    }
    stmts
}

/// Removes the copies of compare operands no branch went on to read: most
/// instructions set flags that nothing tests.
pub(super) fn drop_unread_compare_operands(blocks: &mut [Block]) {
    let stmts = || blocks.iter().flat_map(|block| &block.stmts);
    let assigned = |stmt: &Stmt| match &stmt.kind {
        StmtKind::Assign { dest, .. } => Some(dest.index),
        _ => None,
    };
    let mut unread: Vec<RegisterIndex> = Vec::new();
    for register in stmts().filter_map(assigned) {
        if FLAG_OPERANDS.contains(&register) && !unread.contains(&register) {
            unread.push(register);
        }
    }
    for stmt in stmts() {
        if unread.is_empty() {
            break;
        }
        vlk_ir::ir::visit::for_each_read(stmt, |register| {
            unread.retain(|other| *other != register)
        });
    }
    if !unread.is_empty() {
        for block in blocks.iter_mut() {
            let stmts = &mut block.stmts;
            stmts.retain(|stmt| assigned(stmt).is_none_or(|register| !unread.contains(&register)));
        }
    }
    let saved = [
        vlk_ir::ir::temporaries::STRING_FLAGS,
        vlk_ir::ir::temporaries::STRING_OVERFLOW,
    ];
    let mut stmts = blocks.iter().flat_map(|block| &block.stmts);
    if !stmts.any(|stmt| assigned(stmt).is_some_and(|register| saved.contains(&register))) {
        return;
    }
    let bit = |register: RegisterIndex| {
        u8::from(register == saved[0]) | (u8::from(register == saved[1]) << 1)
    };
    let step = |stmt: &Stmt, mut live: u8| {
        vlk_ir::ir::visit::for_each_write(stmt, |register| live &= !bit(register));
        vlk_ir::ir::visit::for_each_read(stmt, |register| live |= bit(register));
        live
    };
    let cfg = vlk_ir::ir::cfg::Cfg::normal(blocks);
    let leaving = |entries: &[u8], index: usize| {
        cfg.successors[index]
            .iter()
            .fold(0, |live, next| live | entries[*next])
    };
    let entries = vlk_ir::ir::cfg::backward(&cfg, &0, |index, known, live| {
        *live = blocks[index]
            .stmts
            .iter()
            .rev()
            .fold(leaving(known, index), |live, stmt| step(stmt, live));
    });
    for (index, block) in blocks.iter_mut().enumerate() {
        let mut live = leaving(&entries, index);
        let mut kept = Vec::new();
        for stmt in block.stmts.drain(..).rev() {
            if matches!(&stmt.kind, StmtKind::Assign { dest, .. }
                if saved.contains(&dest.index) && live & (1 << (dest.index - saved[0])) == 0)
            {
                continue;
            }
            live = step(&stmt, live);
            kept.push(stmt);
        }
        kept.reverse();
        block.stmts = kept;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn values_that_read_each_others_registers_are_assigned_as_if_at_once() {
        let [a, b, ..] = FLAG_CARRIED;
        let swapped = vec![(a, Expr::reg(b, 64)), (b, Expr::reg(a, 64))];
        let assigned: Vec<(RegisterIndex, Expr)> = assigned_together(swapped)
            .into_iter()
            .map(|stmt| match stmt.kind {
                StmtKind::Assign { dest, value } => (dest.index, value),
                other => panic!("{other:?}"),
            })
            .collect();
        assert_eq!(
            assigned,
            [
                (FLAG_DISPLACED, Expr::reg(a, 64)),
                (a, Expr::reg(b, 64)),
                (b, Expr::reg(FLAG_DISPLACED, 64)),
            ]
        );
    }
}
