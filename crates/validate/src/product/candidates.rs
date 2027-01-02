use std::collections::{BTreeMap, BTreeSet};
use vlk_arch::arch::RegisterIndex;

use super::run::observable;
use super::walk::{Graph, Walk, Way, walk};
use super::{Application, Candidate};
use crate::{determined, registers_read, shape};
use rustc_hash::{FxHashMap, FxHashSet};
use vlk_ir::ir::cfg::{Cfg, backward};
use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::visit::{children, for_each_write, reads_memory};
use vlk_ir::ir::{BinOp, Block, Cond, Expr, RegRef, Stmt, StmtKind};

/// The statements of the two sides that come from the same instruction, in
/// order, when the statements of an instruction both sides keep are as many
/// on each: a rewrite that drops a copy leaves the rest paired with what they
/// replace. Where an instruction's statements differ in number, those that
/// compute a value are paired, without the copies, if they are as many.
/// Statements no instruction gave are left unpaired.
fn by_instruction<'a>(old: &'a [Stmt], new: &'a [Stmt]) -> Option<Vec<(&'a Stmt, &'a Stmt)>> {
    let groups = |stmts: &'a [Stmt]| -> Option<Vec<(u64, Vec<&'a Stmt>)>> {
        let mut groups: Vec<(u64, Vec<&'a Stmt>)> = Vec::new();
        for stmt in stmts {
            let Some(at) = stmt.at else {
                continue;
            };
            match groups.last_mut() {
                Some((last, members)) if *last == at => members.push(stmt),
                _ => groups.push((at, vec![stmt])),
            }
        }
        (!groups.is_empty()).then_some(groups)
    };
    let (old, new) = (groups(old)?, groups(new)?);
    let mut paired = Vec::new();
    let mut rest = old.iter();
    for (at, members) in &new {
        let (_, originals) = rest.by_ref().find(|(original, _)| original == at)?;
        if originals.len() == members.len() {
            paired.extend(originals.iter().copied().zip(members.iter().copied()));
            continue;
        }
        let computed = |stmts: &[&'a Stmt]| -> Vec<&'a Stmt> {
            stmts
                .iter()
                .copied()
                .filter(|stmt| {
                    !matches!(
                        &stmt.kind,
                        StmtKind::Assign {
                            value: Expr::Reg { .. },
                            ..
                        }
                    )
                })
                .collect()
        };
        let (originals, members) = (computed(originals), computed(members));
        if originals.len() != members.len() {
            return None;
        }
        paired.extend(originals.into_iter().zip(members));
    }
    Some(paired)
}

/// The statements of `new` with those of `old` they are in place of.
fn paired<'a>(old: &'a Block, new: &'a Block) -> Vec<(&'a Stmt, &'a Stmt)> {
    if old.stmts.len() == new.stmts.len() {
        return old.stmts.iter().zip(&new.stmts).collect();
    }
    by_instruction(&old.stmts, &new.stmts).unwrap_or_else(|| {
        let [old, new] = [old, new].map(|block| block.stmts.iter().filter(|stmt| observable(stmt)));
        old.zip(new).collect()
    })
}

/// Every register equal on the two sides, and an equation for each pair of differing
/// subexpressions of paired statements, while what they read is what the block entered with.
/// Registers renamed to one another are related where a block enters with both to be read,
/// or `every` pair of them unless those are too many; and whether these are all.
pub(super) fn candidates(application: &Application, every: bool) -> (Vec<Candidate>, bool) {
    let mut registers: BTreeSet<RegisterIndex> = application.compared.keys().copied().collect();
    // The widths each register is read, written, stored or masked at: a
    // register whose low bits alone agree on the two sides is equal at those
    // widths only.
    let mut widths: BTreeMap<RegisterIndex, BTreeSet<u8>> = BTreeMap::new();
    for block in application.before.iter().chain(&application.after) {
        for stmt in &block.stmts {
            for expr in stmt.operands() {
                registers_read(expr, &mut registers);
                register_widths(expr, &mut widths);
            }
            match &stmt.kind {
                StmtKind::Assign { dest, .. } => {
                    registers.insert(dest.index);
                    widths.entry(dest.index).or_default().insert(dest.width);
                }
                // A narrow store keeps the low bits of what it stores.
                StmtKind::Store { value, width, .. } if *width < 8 => {
                    demand(value, width * 8, &mut widths);
                }
                StmtKind::Call(_) => {
                    registers.extend(stmt.unnamed_call_reads());
                }
                _ => {}
            }
        }
    }
    // A callee is entered with the stack pointer, which the entries of a block may not relate.
    let (sp, entries) = &application.stack_entries;
    let unrelated = |block: usize| {
        entries
            .iter()
            .any(|entries| !matches!(entries.get(block), Some(Some(_))))
    };
    if application.before.iter().enumerate().any(|(index, block)| {
        unrelated(index) && block.stmts.iter().any(|stmt| stmt.call().is_some())
    }) {
        registers.insert(*sp);
    }
    // The low bits of a register an assignment demands are demanded of
    // what it is assigned.
    loop {
        let before = widths.clone();
        for block in application.before.iter().chain(&application.after) {
            for stmt in &block.stmts {
                if let StmtKind::Assign { dest, value, .. } = &stmt.kind {
                    for &bits in before.get(&dest.index).into_iter().flatten() {
                        demand(value, bits, &mut widths);
                    }
                }
            }
        }
        if widths == before {
            break;
        }
    }
    let mut found: Vec<Candidate> = registers
        .into_iter()
        .map(|index| (Expr::reg(index, 64), Expr::reg(index, 64)))
        .collect();
    let narrow = |a: RegisterIndex, b: RegisterIndex| -> Vec<u8> {
        let none = BTreeSet::new();
        let (x, y) = (
            widths.get(&a).unwrap_or(&none),
            widths.get(&b).unwrap_or(&none),
        );
        x.union(y).copied().filter(|&width| width < 64).collect()
    };
    for &index in widths.keys() {
        for width in narrow(index, index) {
            found.push((Expr::reg(index, width), Expr::reg(index, width)));
        }
    }
    // A register the ABI extends at entry stays extended where the
    // function leaves it alone.
    for (&index, extension) in &application.entry_extensions {
        let low = Expr::reg(index, extension.bits);
        let extended = if !extension.signed {
            low
        } else if extension.width == 64 {
            Expr::SignExtend {
                value: Box::new(low),
                width: extension.bits / 8,
            }
        } else {
            Expr::bin(
                vlk_ir::ir::BinOp::And,
                Expr::SignExtend {
                    value: Box::new(low),
                    width: extension.bits / 8,
                },
                Expr::number(vlk_ir::ir::semantics::mask(u32::from(extension.width))),
            )
        };
        let difference = Expr::bin(
            vlk_ir::ir::BinOp::Sub,
            Expr::reg(index, extension.width),
            extended,
        );
        found.push((difference.clone(), Expr::number(0)));
        found.push((Expr::number(0), difference));
    }
    let mut seen: FxHashSet<Candidate> = found.iter().cloned().collect();
    // A partial write keeps the register's bits under a mask, which may agree
    // on the two sides where the bits it writes do not.
    for stmt in application
        .before
        .iter()
        .chain(&application.after)
        .flat_map(|block| &block.stmts)
    {
        if let StmtKind::Assign { dest, value, .. } = &stmt.kind {
            for mask in kept_masks(value, dest.index) {
                let kept = Expr::bin(
                    vlk_ir::ir::BinOp::And,
                    Expr::reg(dest.index, 64),
                    Expr::number(mask),
                );
                let pair = (kept.clone(), kept);
                if seen.insert(pair.clone()) {
                    found.push(pair);
                }
            }
        }
    }
    // A register read under a mask of its low bits may hold only those bits,
    // as a flag kept as zero or one does, on either side.
    let mut ranges = BTreeSet::new();
    for stmt in application
        .before
        .iter()
        .chain(&application.after)
        .flat_map(|block| &block.stmts)
    {
        for expr in stmt.operands() {
            low_masks(expr, &mut ranges);
        }
    }
    ranges.extend(bits_entered_with(application));
    for (index, bits) in ranges {
        let high = Expr::bin(
            vlk_ir::ir::BinOp::Shr,
            Expr::reg(index, 64),
            Expr::number(u64::from(bits)),
        );
        for pair in [(high.clone(), Expr::number(0)), (Expr::number(0), high)] {
            if seen.insert(pair.clone()) {
                found.push(pair);
            }
        }
    }
    // The registers a statement of the original reads and the statement in
    // its place does not.
    let mut replaced: BTreeSet<RegisterIndex> = BTreeSet::new();
    for (old, new) in application.before.iter().zip(&application.after) {
        let paired = paired(old, new);
        let mut written = (Written::new(*sp), Written::new(*sp));
        // With statements one side lacks, the paired ones are not all of
        // them: what each side has written counting the others too, which
        // puts a register one of them assigns over the entry values.
        let unpaired = old.stmts.len() != new.stmts.len();
        let mut every = (Written::new(*sp), Written::new(*sp));
        let mut rest = (old.stmts.iter(), new.stmts.iter());
        for (old_stmt, new_stmt) in paired {
            if unpaired {
                for stmt in rest.0.by_ref() {
                    if std::ptr::eq(stmt, old_stmt) {
                        break;
                    }
                    every.0.record(stmt);
                }
                for stmt in rest.1.by_ref() {
                    if std::ptr::eq(stmt, new_stmt) {
                        break;
                    }
                    every.1.record(stmt);
                }
            }
            if old_stmt != new_stmt {
                let read = |stmt: &Stmt| {
                    let mut read = BTreeSet::new();
                    for expr in stmt.operands() {
                        registers_read(expr, &mut read);
                    }
                    read
                };
                replaced.extend(read(old_stmt).difference(&read(new_stmt)));
            }
            // Two assignments at one place may assign different registers,
            // as a renaming does: the registers may then correspond too.
            let assignments = match (old_stmt, new_stmt) {
                (
                    Stmt {
                        kind: StmtKind::Assign { dest: a, .. },
                        ..
                    },
                    Stmt {
                        kind: StmtKind::Assign { dest: b, .. },
                        ..
                    },
                ) => {
                    if a.index != b.index {
                        let pair = (Expr::reg(a.index, 64), Expr::reg(b.index, 64));
                        if seen.insert(pair.clone()) {
                            found.push(pair);
                        }
                    }
                    true
                }
                // A call may leave an output in another register on each side.
                (
                    Stmt {
                        kind: StmtKind::Call(_),
                        ..
                    },
                    Stmt {
                        kind: StmtKind::Call(_),
                        ..
                    },
                ) => {
                    for a in old_stmt.call_outputs() {
                        let same = new_stmt
                            .call_outputs()
                            .iter()
                            .find(|b| a.register == b.register);
                        if let Some(b) = same
                            && a.dest.index != b.dest.index
                        {
                            let pair = (Expr::reg(a.dest.index, 64), Expr::reg(b.dest.index, 64));
                            if seen.insert(pair.clone()) {
                                found.push(pair);
                            }
                        }
                    }
                    false
                }
                _ => false,
            };
            if assignments || shape(old_stmt) == shape(new_stmt) {
                for (a, b) in old_stmt.operands().into_iter().zip(new_stmt.operands()) {
                    differences(a, b, &written, &mut |pair| {
                        if seen.insert(pair.clone()) {
                            found.push(pair);
                        }
                    });
                    if unpaired {
                        differences(a, b, &every, &mut |pair| {
                            if seen.insert(pair.clone()) {
                                found.push(pair);
                            }
                        });
                    }
                }
            }
            // A narrow store keeps the low bits of what it stores, which
            // may agree where the whole values do not.
            if let (
                Stmt {
                    kind:
                        StmtKind::Store {
                            value: a, width, ..
                        },
                    ..
                },
                Stmt {
                    kind: StmtKind::Store { value: b, .. },
                    ..
                },
            ) = (old_stmt, new_stmt)
                && *width < 8
                && a != b
                && written.0.keeps(a)
                && written.1.keeps(b)
                && determined(a)
                && determined(b)
            {
                let pair = (kept(a.clone(), width * 8), kept(b.clone(), width * 8));
                if seen.insert(pair.clone()) {
                    found.push(pair);
                }
            }
            written.0.record(old_stmt);
            written.1.record(new_stmt);
            if unpaired {
                every.0.record(old_stmt);
                every.1.record(new_stmt);
            }
        }
    }
    copied_slots(application, &mut found, &mut seen);
    // Registers a copy or a renaming joins, on the two sides.
    let mut renamed: Vec<(RegisterIndex, RegisterIndex)> = found
        .iter()
        .filter_map(|pair| match pair {
            (Expr::Reg { index: a, .. }, Expr::Reg { index: b, .. }) if a != b => Some((*a, *b)),
            _ => None,
        })
        .collect();
    let narrow_constants: Vec<(RegisterIndex, u8, u64)> = found
        .iter()
        .filter_map(|pair| match pair {
            (Expr::Reg { index, width }, Expr::Const(constant, _)) if *width < 64 => {
                Some((*index, *width, *constant))
            }
            _ => None,
        })
        .collect();
    let mut push = |pair: Candidate| {
        if determined(&pair.0) && determined(&pair.1) && seen.insert(pair.clone()) {
            found.push(pair);
        }
    };
    // A register no longer read where it was may hold a constant there, as
    // when a constant takes its place, or be computed from one, as a quotient
    // is from its factor: each constant they are assigned.
    let mut computed: Vec<RegisterIndex> = replaced.iter().copied().collect();
    while let Some(register) = computed.pop() {
        for block in &application.before {
            for stmt in &block.stmts {
                if let StmtKind::Assign { dest, value, .. } = &stmt.kind
                    && dest.index == register
                {
                    let mut read = BTreeSet::new();
                    registers_read(value, &mut read);
                    computed.extend(read.into_iter().filter(|&index| replaced.insert(index)));
                }
            }
        }
    }
    for block in &application.before {
        for stmt in &block.stmts {
            if let StmtKind::Assign { dest, value, .. } = &stmt.kind
                && dest.width == 64
                && matches!(value, Expr::Const(..))
                && replaced.contains(&dest.index)
            {
                push((Expr::reg(dest.index, 64), value.clone()));
            }
        }
    }
    for pair in range_facts(application) {
        push(pair);
    }
    // Where its low bits alone do, a branch that leaves one value may say so of bits that
    // stay within the constant, as those of a flag do.
    for (register, width, constant) in narrow_constants {
        for cond in [Cond::Ls, Cond::Cs] {
            let low = Expr::reg(register, width);
            let holds = Expr::holds(cond, 64, low, Expr::number(constant));
            push((holds, Expr::number(1)));
        }
    }
    decided_tests(application, &mut push);
    // An assignment one side has and the other lacks: its register on that
    // side may hold what its expression computes on the other.
    let mut copies: Vec<(RegisterIndex, RegisterIndex)> = Vec::new();
    for (old, new) in application.before.iter().zip(&application.after) {
        for (block, others, original) in [(old, new, true), (new, old, false)] {
            let others: FxHashSet<&Stmt> = others.stmts.iter().collect();
            let mut written = Written::new(*sp);
            for stmt in &block.stmts {
                let StmtKind::Assign { dest, value, .. } = &stmt.kind else {
                    written.record(stmt);
                    continue;
                };
                // The other side may not have made the assignments before it either.
                let entered = written.at_entry(value).filter(|entered| entered != value);
                written.record(stmt);
                match value {
                    Expr::Reg { index, .. } => copies.push((dest.index, *index)),
                    // A mask of the low bits copies a value that fits in them.
                    Expr::Bin {
                        op: vlk_ir::ir::BinOp::And,
                        lhs,
                        rhs,
                        ..
                    } if let (Expr::Reg { index, .. }, Expr::Const(mask, _)) =
                        (lhs.as_ref(), rhs.as_ref())
                        && mask.wrapping_add(1).is_power_of_two() =>
                    {
                        copies.push((dest.index, *index));
                    }
                    _ => {}
                }
                if others.contains(stmt) {
                    continue;
                }
                for value in std::iter::once(value.clone()).chain(entered) {
                    let register = Expr::reg(dest.index, 64);
                    let value = kept(value, dest.width);
                    push(if original {
                        (register, value)
                    } else {
                        (value, register)
                    });
                }
            }
        }
    }
    renamed.extend(copies);
    let mut classes: BTreeMap<RegisterIndex, RegisterIndex> = BTreeMap::new();
    fn root(
        classes: &BTreeMap<RegisterIndex, RegisterIndex>,
        mut register: RegisterIndex,
    ) -> RegisterIndex {
        while let Some(&parent) = classes.get(&register) {
            if parent == register {
                break;
            }
            register = parent;
        }
        register
    }
    for (a, b) in renamed {
        let (a, b) = (root(&classes, a), root(&classes, b));
        classes.entry(a).or_insert(a);
        classes.entry(b).or_insert(b);
        if a != b {
            classes.insert(a.max(b), a.min(b));
        }
    }
    let mut members: BTreeMap<RegisterIndex, Vec<RegisterIndex>> = BTreeMap::new();
    for &register in classes.keys() {
        members
            .entry(root(&classes, register))
            .or_default()
            .push(register);
    }
    // First only registers some block enters with both still to be read, the first on
    // the original side and the second on the rewritten one, as a variable split into
    // many registers has a few of them live in each block. One no longer read may still
    // say what another holds.
    let cfg = Cfg::new(&application.before, &application.landing_pads);
    let (old, new) = (
        live(&application.before, &cfg),
        live(&application.after, &cfg),
    );
    let mut related: BTreeSet<(RegisterIndex, RegisterIndex)> = BTreeSet::new();
    let pairs = members
        .values()
        .map(|class| class.len() * (class.len() - 1))
        .sum::<usize>();
    let every = every && pairs.saturating_mul(old.len()) <= super::LOOKED_AT;
    for class in members.values() {
        if every {
            for &a in class {
                related.extend(class.iter().filter(|&&b| a != b).map(|&b| (a, b)));
            }
            continue;
        }
        let entering = |live: &BTreeSet<RegisterIndex>| -> Vec<RegisterIndex> {
            class
                .iter()
                .copied()
                .filter(|&register| {
                    live.contains(&register) || read_anywhere(application, register)
                })
                .collect()
        };
        for (old, new) in old.iter().zip(&new) {
            let (old, new) = (entering(old), entering(new));
            for &a in &old {
                related.extend(new.iter().filter(|&&b| a != b).map(|&b| (a, b)));
            }
        }
    }
    let all = related.len() == pairs;
    for (a, b) in related {
        push((Expr::reg(a, 64), Expr::reg(b, 64)));
        for width in narrow(a, b) {
            push((Expr::reg(a, width), Expr::reg(b, width)));
        }
    }
    // A register assigned under a mask, or from a narrow load, may keep
    // within the mask, as a range the equations can say: a register equal
    // to one on the other side is equal to its masked value too. The mask
    // is that of the bits the value can set on its side, so a 32-bit mask of
    // a register that holds a byte keeps it within a byte, and a register the
    // rewrite also uses for a wider value keeps its narrow range on the side
    // that does not.
    let stmts = |blocks: &[Block]| -> FxHashSet<Stmt> {
        blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .cloned()
            .collect()
    };
    let sides = [
        (&application.before, stmts(&application.after)),
        (&application.after, stmts(&application.before)),
    ];
    // A register read under a mask only one side applies, as when a rewrite drops a
    // 32-bit copy of a counter that already fits, may keep within the bits its own
    // writes set on each side.
    let mut sources: BTreeSet<(RegisterIndex, u64)> = BTreeSet::new();
    for (blocks, others) in &sides {
        for stmt in blocks.iter().flat_map(|block| &block.stmts) {
            if !others.contains(stmt) {
                for expr in stmt.operands() {
                    masked_registers(expr, &mut sources);
                }
            }
        }
    }
    // What such a register is computed from fits as well.
    let mut dropped = sources.clone();
    dropped.retain(|(_, mask)| *mask < 0xffff_ffff && mask.wrapping_add(1).is_power_of_two());
    let mut left: Vec<(RegisterIndex, u64)> = dropped.iter().copied().collect();
    while let Some((register, mask)) = left.pop() {
        for stmt in sides
            .iter()
            .flat_map(|(blocks, _)| blocks.iter())
            .flat_map(|block| &block.stmts)
        {
            if let StmtKind::Assign { dest, value } = &stmt.kind
                && dest.index == register
            {
                let mut from = BTreeSet::new();
                bits_of(value, &mut from);
                let new = from.into_iter().map(|register| (register, mask));
                left.extend(new.filter(|pair| dropped.insert(*pair)));
            }
        }
    }
    let masks: Vec<BTreeSet<(RegisterIndex, u64)>> = sides
        .iter()
        .map(|(blocks, others)| {
            let bounds = bounds(blocks);
            let mut masks: BTreeMap<RegisterIndex, u64> = BTreeMap::new();
            let mut keep = |register: RegisterIndex, mask: u64| {
                let widest = masks.entry(register).or_insert(mask);
                *widest = (*widest).max(mask);
            };
            if application.narrow_stack.is_none() {
                for &(register, mask) in &sources {
                    if let Some(&bits) = bounds.get(&register)
                        && bits & !mask == 0
                        && bits.wrapping_add(1).is_power_of_two()
                    {
                        keep(register, bits);
                    }
                }
            }
            for stmt in blocks.iter().flat_map(|block| &block.stmts) {
                let StmtKind::Assign { dest, value, .. } = &stmt.kind else {
                    continue;
                };
                let only_here = !others.contains(stmt);
                let masked = match value {
                    Expr::Bin {
                        op: vlk_ir::ir::BinOp::And,
                        rhs,
                        ..
                    } => matches!(rhs.as_ref(), Expr::Const(..)),
                    Expr::Load {
                        width,
                        signed: false,
                        ..
                    } => *width < 8,
                    Expr::Const(..) => only_here,
                    _ => false,
                };
                if !masked {
                    continue;
                }
                let mask = settable(value, &bounds);
                // A 32-bit mask is on nearly every value of a 32-bit architecture:
                // candidates for it made whole-function queries too slow. Where addresses
                // are 64-bit, a 32-bit load gives one, and so does a mask only one side
                // applies, as when a rewrite drops a 32-bit copy of a value that already
                // fits.
                if mask.wrapping_add(1).is_power_of_two()
                    && (mask < 0xffff_ffff
                        || (mask == 0xffff_ffff
                            && (matches!(value, Expr::Load { .. }) || only_here)
                            && application.narrow_stack.is_none()))
                {
                    keep(dest.index, mask);
                }
            }
            masks.into_iter().chain(dropped.iter().copied()).collect()
        })
        .collect();
    let pairs: Vec<(RegisterIndex, RegisterIndex)> = found
        .iter()
        .filter_map(|pair| match pair {
            (
                Expr::Reg {
                    index: a,
                    width: 64,
                },
                Expr::Reg {
                    index: b,
                    width: 64,
                },
            ) => Some((*a, *b)),
            _ => None,
        })
        .collect();
    let masked = |register: RegisterIndex, mask: u64| {
        Expr::bin(
            vlk_ir::ir::BinOp::And,
            Expr::reg(register, 64),
            Expr::number(mask),
        )
    };
    let held = |side: usize, register: RegisterIndex| {
        let of = masks[side].range((register, 0)..=(register, u64::MAX));
        of.map(|&(_, mask)| mask)
    };
    for (a, b) in pairs {
        let old = held(0, a).map(|mask| (masked(a, mask), Expr::reg(b, 64)));
        let new = held(1, b).map(|mask| (Expr::reg(a, 64), masked(b, mask)));
        for pair in old.chain(new) {
            if seen.insert(pair.clone()) {
                found.push(pair);
            }
        }
    }
    // A register a branch compares with a constant may stay within it, as a loop's
    // counter does: on each side the comparison holding is a candidate too.
    let mut bounded: BTreeSet<(RegisterIndex, u8, u64, bool)> = BTreeSet::new();
    const UNSIGNED_AT_MOST: u8 = 0;
    const AT_MOST: u8 = 1;
    const AT_LEAST: u8 = 2;
    for stmt in application
        .before
        .iter()
        .chain(&application.after)
        .flat_map(|block| &block.stmts)
    {
        if let StmtKind::Brif { cond, lhs, rhs, .. } = &stmt.kind
            && let Expr::Const(limit, _) = rhs
            && let Some((index, low)) = match lhs {
                Expr::Reg { index, width: 64 } => Some((index, false)),
                Expr::Bin {
                    op: vlk_ir::ir::BinOp::And,
                    lhs,
                    rhs,
                    ..
                } if matches!(rhs.as_ref(), Expr::Const(0xffff_ffff, _)) => match lhs.as_ref() {
                    Expr::Reg { index, width: 64 } => Some((index, true)),
                    _ => None,
                },
                _ => None,
            }
        {
            let limit = *limit;
            match cond {
                Cond::Cs | Cond::Cc | Cond::Hi | Cond::Ls => {
                    bounded.insert((*index, UNSIGNED_AT_MOST, limit, low));
                    if let Some(below) = limit.checked_sub(1) {
                        bounded.insert((*index, UNSIGNED_AT_MOST, below, low));
                    }
                }
                Cond::Lt | Cond::Ge | Cond::Le | Cond::Gt => {
                    let signed = if low {
                        i64::from(limit as u32 as i32)
                    } else {
                        limit as i64
                    };
                    for (kind, bound) in [
                        (AT_MOST, Some(signed)),
                        (AT_MOST, signed.checked_sub(1)),
                        (AT_LEAST, Some(signed)),
                        (AT_LEAST, signed.checked_add(1)),
                    ] {
                        if let Some(bound) = bound {
                            bounded.insert((
                                *index,
                                kind,
                                if low {
                                    u64::from(bound as i32 as u32)
                                } else {
                                    bound as u64
                                },
                                low,
                            ));
                        }
                    }
                }
                _ => {}
            }
        }
    }
    // So may a register copied from one, or chosen between copies.
    loop {
        let known = bounded.len();
        for stmt in application
            .before
            .iter()
            .chain(&application.after)
            .flat_map(|block| &block.stmts)
        {
            let StmtKind::Assign { dest, value, .. } = &stmt.kind else {
                continue;
            };
            let sources: Vec<RegisterIndex> = match value {
                Expr::Reg { index, width: 64 } => vec![*index],
                Expr::Select(select) => [&select.then, &select.els]
                    .into_iter()
                    .filter_map(|arm| match arm {
                        Expr::Reg { index, width: 64 } => Some(*index),
                        _ => None,
                    })
                    .collect(),
                _ => Vec::new(),
            };
            let limits: Vec<(u8, u64, bool)> = sources
                .iter()
                .flat_map(|source| {
                    bounded
                        .range((*source, 0, 0, false)..=(*source, u8::MAX, u64::MAX, true))
                        .map(|(_, kind, limit, low)| (*kind, *limit, *low))
                })
                .collect();
            bounded.extend(
                limits
                    .into_iter()
                    .map(|(kind, limit, low)| (dest.index, kind, limit, low)),
            );
        }
        if bounded.len() == known {
            break;
        }
    }
    for pair in super::loops::candidates(&application.before, &application.after) {
        if determined(&pair.0) && determined(&pair.1) && seen.insert(pair.clone()) {
            found.push(pair);
        }
    }
    // A register a side follows as a frame address at a block holds the stack
    // pointer's entry value plus its offset, which the other side's stack pointer
    // reaches by the offset that side enters the block at.
    let (sp, entries) = &application.stack_entries;
    for (side, frames) in application.frame_addresses.iter().enumerate() {
        let other = &entries[1 - side];
        for (block, frame) in frames.iter().flatten().enumerate() {
            let (Some(Some(at)), Some(frame)) = (other.get(block), frame) else {
                continue;
            };
            for (&register, &offset) in &frame.bases {
                if register == *sp {
                    continue;
                }
                let address = Expr::bin(
                    vlk_ir::ir::BinOp::Add,
                    Expr::reg(*sp, 64),
                    Expr::number(offset.wrapping_sub(*at) as u64),
                );
                let pair = if side == 0 {
                    (Expr::reg(register, 64), address)
                } else {
                    (address, Expr::reg(register, 64))
                };
                if seen.insert(pair.clone()) {
                    found.push(pair);
                }
            }
        }
    }
    for (register, kind, limit, low) in bounded {
        let within = || {
            Expr::holds(
                match kind {
                    UNSIGNED_AT_MOST => Cond::Ls,
                    AT_MOST => Cond::Le,
                    _ => Cond::Ge,
                },
                if low { 32 } else { 64 },
                if low {
                    Expr::bin(
                        vlk_ir::ir::BinOp::And,
                        Expr::reg(register, 64),
                        Expr::number(0xffff_ffff),
                    )
                } else {
                    Expr::reg(register, 64)
                },
                Expr::number(limit),
            )
        };
        for pair in [(within(), Expr::number(1)), (Expr::number(1), within())] {
            if seen.insert(pair.clone()) {
                found.push(pair);
            }
        }
    }
    (found, all)
}

/// A slot of the frame may hold what a register or another slot did, copied there earlier,
/// and a register what it was copied or loaded from: an equation of the one is offered of
/// each of the others too. An equation of one register on both sides is offered only of
/// what one side alone loads into it.
fn copied_slots(
    application: &Application,
    found: &mut Vec<Candidate>,
    seen: &mut FxHashSet<Candidate>,
) {
    /// What a place was copied from, and whether one side alone does so.
    type Copies = FxHashMap<Expr, Vec<(Expr, bool)>>;
    let sp = Expr::reg(application.stack_entries.0, 64);
    let slot = |addr: &Expr| *vlk_ir::ir::memory::split_offset(addr).0 == sp;
    let copies = |blocks: &[Block], others: &[Block]| {
        let mut copies = Copies::default();
        let mut add = |place: Expr, value: &Expr, alone: bool| {
            let held = copies.entry(place).or_default();
            if !held.iter().any(|(known, _)| known == value) {
                held.push((value.clone(), alone));
            }
        };
        for (block, other) in blocks.iter().zip(others) {
            for stmt in &block.stmts {
                match &stmt.kind {
                    StmtKind::Store { addr, value, width } if slot(addr) && determined(value) => {
                        let place = Expr::load(addr.clone(), *width);
                        match value {
                            Expr::Reg { index, .. } if *width <= 8 => {
                                add(place, &Expr::reg(*index, width * 8), true);
                            }
                            Expr::Load { width: read, .. } if read == width => {
                                add(place, value, true);
                            }
                            _ => {}
                        }
                    }
                    StmtKind::Assign {
                        dest: RegRef { index, width: 64 },
                        value: value @ Expr::Load { addr, width, .. },
                    } if slot(addr) && *width <= 8 => {
                        let alone = !other.stmts.contains(stmt);
                        add(Expr::reg(*index, width * 8), value, alone);
                    }
                    StmtKind::Assign {
                        dest: RegRef { index, width: 64 },
                        value: value @ Expr::Reg { width: 64, .. },
                    } => add(Expr::reg(*index, 64), value, false),
                    _ => {}
                }
            }
        }
        copies
    };
    let old = copies(&application.before, &application.after);
    let new = copies(&application.after, &application.before);
    let mut next = 0;
    while let Some((a, b)) = found.get(next).cloned() {
        next += 1;
        let held = |copies: &Copies, place: &Expr| -> Vec<Expr> {
            let held = copies.get(place).into_iter().flatten();
            held.filter(|(_, alone)| *alone || a != b)
                .map(|(value, _)| value.clone())
                .collect()
        };
        let first = held(&old, &a).into_iter().map(|held| (held, b.clone()));
        let second = held(&new, &b).into_iter().map(|held| (a.clone(), held));
        for pair in first.chain(second) {
            if seen.insert(pair.clone()) {
                found.push(pair);
            }
        }
    }
}

/// Adds to `compared` the registers that the selects of `old` compare where `new` has one value.
fn decided_selects(old: &Expr, new: &Expr, compared: &mut BTreeSet<RegisterIndex>) {
    if old == new {
        return;
    }
    if let (Expr::Select(select), false) = (old, matches!(new, Expr::Select(_))) {
        registers_read(&select.lhs, compared);
        registers_read(&select.rhs, compared);
        return;
    }
    let [old, new] = [old, new].map(|expr| children(expr).into_iter().collect::<Vec<_>>());
    if old.len() == new.len() {
        for (old, new) in old.into_iter().zip(new) {
            decided_selects(old, new, compared);
        }
    }
}

/// What may say why a branch goes the one way the rewritten side leaves it, a select has the one
/// value it leaves, or a switch goes no way but those of its cases: the registers it compares may
/// be copies of others or stay a constant apart from them, or never be equal in their low bits,
/// and other branches on any of these may have gone either way.
fn decided_tests(application: &Application, push: &mut impl FnMut(Candidate)) {
    let constant = |stmt: &&Stmt| {
        matches!(
            &stmt.kind,
            StmtKind::Brif {
                lhs: Expr::Const(..),
                rhs: Expr::Const(..),
                ..
            }
        )
    };
    let mut compared = BTreeSet::new();
    for (old, new) in application.before.iter().zip(&application.after) {
        for (old, new) in paired(old, new) {
            for (old, new) in old.operands().into_iter().zip(new.operands()) {
                decided_selects(old, new, &mut compared);
            }
        }
        let (Some(old), Some(new)) = (old.stmts.last(), new.stmts.last()) else {
            continue;
        };
        let decided = match (&old.kind, &new.kind) {
            (StmtKind::Brif { .. }, _) => !constant(&old) && constant(&new),
            (
                StmtKind::Switch {
                    default: Some(_), ..
                },
                StmtKind::Switch { default, .. },
            ) => default.is_none(),
            _ => false,
        };
        if decided {
            for expr in old.operands() {
                registers_read(expr, &mut compared);
            }
        }
    }
    if compared.is_empty() {
        return;
    }
    let sp = application.stack_entries.0;
    let stmts = || application.before.iter().flat_map(|block| &block.stmts);
    for (register, bits, value) in low_bits(application, compared.clone()) {
        let low = Expr::bin(
            BinOp::And,
            Expr::reg(register, 64),
            Expr::number(mask(bits)),
        );
        push((low, Expr::number(value)));
    }
    // What the compared registers get, from others too, may set only some low bits.
    let mut sources = compared.clone();
    loop {
        let known = sources.len();
        for stmt in stmts() {
            if let StmtKind::Assign { dest, value, .. } = &stmt.kind
                && sources.contains(&dest.index)
            {
                bits_of(value, &mut sources);
            }
        }
        if sources.len() == known {
            break;
        }
    }
    let mut within = settable_on_entry(application);
    within.retain(|(register, _)| sources.contains(register));
    for (register, bits) in within {
        let bits = Expr::number(u64::from(64 - bits.leading_zeros()));
        let high = Expr::bin(BinOp::Shr, Expr::reg(register, 64), bits);
        push((high, Expr::number(0)));
    }
    // An earlier branch may have compared the register one of these is a copy of, or another
    // copy of it.
    loop {
        let known = compared.len();
        for stmt in stmts() {
            if let StmtKind::Assign {
                dest,
                value: Expr::Reg { index, width: 64 },
                ..
            } = &stmt.kind
                && dest.width == 64
                && (compared.contains(&dest.index) || compared.contains(index))
            {
                compared.extend([dest.index, *index]);
            }
        }
        if compared.len() == known {
            break;
        }
    }
    let mut related = compared.clone();
    let mut moved: Vec<(RegisterIndex, RegisterIndex, u64)> = Vec::new();
    for stmt in stmts() {
        if let StmtKind::Assign { dest, value, .. } = &stmt.kind
            && dest.width == 64
            && let Expr::Reg { index, width: 64 } = value
        {
            moved.push((*index, dest.index, 0));
        }
        if let StmtKind::Assign { dest, value, .. } = &stmt.kind
            && dest.width == 64
            && let sum = vlk_ir::ir::visit::unmasked(value, 32)
            && let Expr::Bin {
                op: op @ (BinOp::Add | BinOp::Sub),
                lhs,
                rhs,
                ..
            } = sum
            && let (Expr::Reg { index, width: 64 }, Expr::Const(by, _)) =
                (lhs.as_ref(), rhs.as_ref())
            && *index != dest.index
            && *index != sp
            && (compared.contains(index) || compared.contains(&dest.index))
        {
            related.extend([*index, dest.index]);
            let by = if *op == BinOp::Add {
                *by
            } else {
                by.wrapping_neg()
            };
            // One of 32 bits may wrap, which moves a limit elsewhere.
            if std::ptr::eq(sum, value) {
                moved.push((*index, dest.index, by));
            }
            push((Expr::reg(dest.index, 64), value.clone()));
        }
    }
    for stmt in stmts() {
        let StmtKind::Brif {
            cond,
            width,
            lhs,
            rhs,
            ..
        } = &stmt.kind
        else {
            continue;
        };
        let mut read = BTreeSet::new();
        registers_read(lhs, &mut read);
        registers_read(rhs, &mut read);
        if reads_memory(lhs) || reads_memory(rhs) || read.is_disjoint(&related) {
            continue;
        }
        // A register a constant away from one that stays within a limit stays within one as
        // far away.
        let mut limited = vec![(lhs.clone(), rhs.clone())];
        if let (Expr::Reg { index, .. }, Expr::Const(limit, _)) = (lhs, rhs) {
            for &(from, to, by) in &moved {
                let (other, limit) = match *index {
                    index if index == from => (to, limit.wrapping_add(by)),
                    index if index == to => (from, limit.wrapping_sub(by)),
                    _ => continue,
                };
                limited.push((Expr::reg(other, *width), Expr::number(limit)));
            }
        }
        for (lhs, rhs) in limited {
            let mut conds = vec![*cond, cond.invert()];
            // Ways that meet may each stay on one side of a constant that one of them equals.
            if matches!(cond, Cond::Eq | Cond::Ne) && matches!(rhs, Expr::Const(..)) {
                conds.extend([Cond::Cs, Cond::Ls]);
            }
            for cond in conds {
                let holds = Expr::holds(cond, *width, lhs.clone(), rhs.clone());
                push((holds, Expr::number(1)));
            }
        }
    }
}

/// What the range of a value must hold for a rewrite that took a constant for it, or left out
/// a mask or an extension of it: the equation of the two before each assignment of a register
/// it reads, and how many bits the registers it is computed from hold.
fn range_facts(application: &Application) -> Vec<Candidate> {
    let mut simplified = Vec::new();
    for (old, new) in application.before.iter().zip(&application.after) {
        for (old, new) in paired(old, new) {
            for (a, b) in old.operands().into_iter().zip(new.operands()) {
                simplifications(a, b, &mut simplified);
            }
        }
    }
    let assignments = |blocks: &[Block]| {
        let mut found: BTreeMap<RegisterIndex, Vec<Expr>> = BTreeMap::new();
        for stmt in blocks.iter().flat_map(|block| &block.stmts) {
            if let StmtKind::Assign { dest, value, .. } = &stmt.kind {
                let value = kept(value.clone(), dest.width);
                found.entry(dest.index).or_default().push(value);
            }
        }
        found
    };
    let (before, after) = (
        assignments(&application.before),
        assignments(&application.after),
    );
    let mut facts = Vec::new();
    let mut computed = BTreeSet::new();
    for root in simplified {
        registers_read(&root.0, &mut computed);
        let mut reached = vec![root];
        let mut next = 0;
        while let Some((old, new)) = reached.get(next).cloned() {
            next += 1;
            let mut read = BTreeSet::new();
            registers_read(&old, &mut read);
            for register in read {
                let (Some(olds), Some(news)) = (before.get(&register), after.get(&register)) else {
                    continue;
                };
                if olds.len() != news.len() {
                    continue;
                }
                for (a, b) in olds.iter().zip(news) {
                    let assigned = |expr: &Expr, value: &Expr| {
                        let values = [(register, value.clone())];
                        vlk_ir::ir::visit::substitute_values(expr.clone(), &values)
                    };
                    let fact = (assigned(&old, a), assigned(&new, b));
                    if reached.len() < RANGE_FACTS
                        && nodes(&fact.0) <= RANGE_NODES
                        && !reached.contains(&fact)
                    {
                        reached.push(fact);
                    }
                }
            }
        }
        facts.extend(reached);
    }
    if facts.is_empty() {
        return facts;
    }
    let mut left: Vec<RegisterIndex> = computed.iter().copied().collect();
    while let Some(register) = left.pop() {
        for value in before.get(&register).into_iter().flatten() {
            let mut read = BTreeSet::new();
            registers_read(value, &mut read);
            left.extend(
                read.into_iter()
                    .filter(|&register| computed.insert(register)),
            );
        }
    }
    for (register, bits) in settable_on_entry(application) {
        if computed.contains(&register) {
            let bits = u64::from(64 - bits.leading_zeros());
            let high = Expr::bin(
                vlk_ir::ir::BinOp::Shr,
                Expr::reg(register, 64),
                Expr::number(bits),
            );
            facts.push((high.clone(), Expr::number(0)));
            facts.push((Expr::number(0), high));
        }
    }
    facts
}

/// The equations [`range_facts`] follows from one place, and how large they may become.
const RANGE_FACTS: usize = 12;
const RANGE_NODES: usize = 24;

/// The parts of `old` for which `new` has a constant, or what they mask or extend.
fn simplifications(old: &Expr, new: &Expr, found: &mut Vec<Candidate>) {
    if old == new {
        return;
    }
    let inner = match old {
        Expr::SignExtend { value, .. } => Some(&**value),
        Expr::Bin {
            op: vlk_ir::ir::BinOp::And,
            lhs,
            rhs,
            ..
        } if matches!(**rhs, Expr::Const(..)) => Some(&**lhs),
        _ => None,
    };
    if matches!(new, Expr::Const(..)) && !matches!(old, Expr::Const(..)) || inner == Some(new) {
        let pair = (old.clone(), new.clone());
        if !found.contains(&pair) {
            found.push(pair);
        }
        return;
    }
    let children = |expr| {
        vlk_ir::ir::visit::children(expr)
            .into_iter()
            .collect::<Vec<_>>()
    };
    let (a, b) = (children(old), children(new));
    if std::mem::discriminant(old) == std::mem::discriminant(new) && a.len() == b.len() {
        for (a, b) in a.into_iter().zip(b) {
            simplifications(a, b, found);
        }
    }
}

/// The low bits that hold one value on every way into some block, as those of the counter of an
/// unrolled loop do, of `registers` and those they are computed from: how many and the value.
fn low_bits(
    application: &Application,
    mut registers: BTreeSet<RegisterIndex>,
) -> BTreeSet<(RegisterIndex, u32, u64)> {
    let blocks = &application.before;
    loop {
        let known = registers.len();
        for stmt in blocks.iter().flat_map(|block| &block.stmts) {
            if let StmtKind::Assign { dest, value, .. } = &stmt.kind
                && registers.contains(&dest.index)
            {
                registers_read(value, &mut registers);
            }
        }
        if registers.len() == known {
            break;
        }
    }
    let graph = Graph {
        blocks,
        landing_pads: &application.landing_pads,
        index: &vlk_ir::ir::cfg::index(blocks),
    };
    let Ok(entries) = walk(&mut LowBits, graph, (0, 0), BTreeMap::new());
    entries
        .into_iter()
        .flatten()
        .flatten()
        .filter(|(register, _)| registers.contains(register))
        .map(|(register, (bits, value))| {
            let bits = bits.min(32);
            (register, bits, value & mask(bits))
        })
        .collect()
}

/// The registers read by statements only the original has, each with how many low bits hold
/// all it is entered with in some block, as a sum of values that fit needs no mask.
fn bits_entered_with(application: &Application) -> BTreeSet<(RegisterIndex, u32)> {
    let after = application.after.iter().flat_map(|block| &block.stmts);
    let after: FxHashSet<&Stmt> = after.collect();
    let mut masked = BTreeSet::new();
    for stmt in application.before.iter().flat_map(|block| &block.stmts) {
        if !after.contains(stmt) {
            for expr in stmt.operands() {
                masked_registers(expr, &mut masked);
            }
        }
    }
    if masked.is_empty() {
        return BTreeSet::new();
    }
    settable_on_entry(application)
        .into_iter()
        .filter(|&(register, bits)| {
            let mut masks = masked.range((register, 0)..=(register, u64::MAX));
            masks.any(|&(_, mask)| bits & !mask == 0 && bits != mask)
        })
        .map(|(register, bits)| (register, 64 - bits.leading_zeros()))
        .collect()
}

/// The registers that can hold only some low bits where a block of the original is entered,
/// each with those bits.
fn settable_on_entry(application: &Application) -> BTreeSet<(RegisterIndex, u64)> {
    let graph = Graph {
        blocks: &application.before,
        landing_pads: &application.landing_pads,
        index: &vlk_ir::ir::cfg::index(&application.before),
    };
    let Ok(entries) = walk(&mut SettableBits, graph, (0, 0), BTreeMap::new());
    entries.into_iter().flatten().flatten().collect()
}

/// Follows the low bits each register can hold, of those that hold only some.
struct SettableBits;

impl Walk for SettableBits {
    type State = BTreeMap<RegisterIndex, u64>;
    type Stop = std::convert::Infallible;

    fn step(
        &mut self,
        registers: &mut Self::State,
        _: (usize, usize),
        stmt: &Stmt,
    ) -> Result<Way, Self::Stop> {
        let assigned = match &stmt.kind {
            StmtKind::Assign { dest, value, .. } if dest.width >= 32 => {
                let bits = settable(value, registers) & mask(u32::from(dest.width));
                Some((dest.index, bits))
            }
            _ => None,
        };
        for_each_write(stmt, |register| {
            registers.remove(&register);
        });
        registers.extend(assigned.filter(|(_, bits)| *bits != u64::MAX));
        Ok(Way::On)
    }

    fn join(&self, known: &Self::State, other: &Self::State) -> Result<Self::State, Self::Stop> {
        let either = known
            .iter()
            .filter_map(|(register, bits)| Some((*register, bits | other.get(register)?)));
        Ok(either.collect())
    }
}

/// Follows how many low bits of each register are known, and their value.
struct LowBits;

impl LowBits {
    fn of(expr: &Expr, registers: &BTreeMap<RegisterIndex, (u32, u64)>) -> (u32, u64) {
        let (bits, value) = match expr {
            Expr::Const(value, _) => (64, *value),
            Expr::Reg { index, width } => {
                let (bits, value) = registers.get(index).copied().unwrap_or_default();
                if bits >= u32::from(*width) {
                    (64, value & mask(u32::from(*width)))
                } else {
                    (bits, value)
                }
            }
            Expr::Bin { op, lhs, rhs, .. } => {
                let (a, b) = (Self::of(lhs, registers), Self::of(rhs, registers));
                let both = a.0.min(b.0);
                match op {
                    BinOp::Add => (both, a.1.wrapping_add(b.1)),
                    BinOp::Sub => (both, a.1.wrapping_sub(b.1)),
                    BinOp::Mul => (both, a.1.wrapping_mul(b.1)),
                    BinOp::Or => (both, a.1 | b.1),
                    BinOp::Xor => (both, a.1 ^ b.1),
                    BinOp::And => {
                        let cleared = |(bits, value): (u32, u64)| value.trailing_zeros().min(bits);
                        (both.max(cleared(a)).max(cleared(b)), a.1 & b.1)
                    }
                    BinOp::Shl if b.0 == 64 && b.1 < 64 => ((a.0 + b.1 as u32).min(64), a.1 << b.1),
                    _ => (0, 0),
                }
            }
            _ => (0, 0),
        };
        (bits, value & mask(bits))
    }
}

impl Walk for LowBits {
    type State = BTreeMap<RegisterIndex, (u32, u64)>;
    type Stop = std::convert::Infallible;

    fn step(
        &mut self,
        registers: &mut Self::State,
        _: (usize, usize),
        stmt: &Stmt,
    ) -> Result<Way, Self::Stop> {
        let assigned = match &stmt.kind {
            StmtKind::Assign { dest, value, .. } => {
                let (bits, value) = Self::of(value, registers);
                let bits = bits.min(u32::from(dest.width));
                Some((dest.index, (bits, value & mask(bits))))
            }
            _ => None,
        };
        for_each_write(stmt, |register| {
            registers.remove(&register);
        });
        registers.extend(assigned.filter(|(_, (bits, _))| *bits > 0));
        Ok(Way::On)
    }

    fn join(&self, known: &Self::State, other: &Self::State) -> Result<Self::State, Self::Stop> {
        let same = known.iter().filter_map(|(register, &(bits, value))| {
            let &(others, other) = other.get(register)?;
            let bits = bits.min(others).min((value ^ other).trailing_zeros());
            (bits > 0).then(|| (*register, (bits, value & mask(bits))))
        });
        Ok(same.collect())
    }
}

pub(super) fn register_widths(expr: &Expr, widths: &mut BTreeMap<RegisterIndex, BTreeSet<u8>>) {
    match expr {
        Expr::Reg { index, width } => {
            widths.entry(*index).or_default().insert(*width);
        }
        Expr::Bin {
            op: vlk_ir::ir::BinOp::And,
            lhs,
            rhs,
            ..
        } => {
            if let Expr::Const(mask, _) = rhs.as_ref()
                && let Some(bits) = [8u8, 16, 32]
                    .into_iter()
                    .find(|&bits| *mask == (1u64 << bits) - 1)
            {
                demand(lhs, bits, widths);
            }
        }
        _ => {}
    }
    for child in vlk_ir::ir::visit::children(expr) {
        register_widths(child, widths);
    }
}

/// The low bits `expr` can set, given the low bits each register in
/// `bounds` can hold.
fn settable(expr: &Expr, bounds: &BTreeMap<RegisterIndex, u64>) -> u64 {
    match expr {
        Expr::Const(value, _) => mask(64 - value.leading_zeros()),
        Expr::Reg { index, width } => {
            mask(u32::from(*width)) & bounds.get(index).copied().unwrap_or(u64::MAX)
        }
        Expr::Load {
            width,
            signed: false,
            ..
        } => mask(8 * u32::from(*width)),
        Expr::Bin {
            op: vlk_ir::ir::BinOp::And,
            lhs,
            rhs,
            ..
        } => settable(lhs, bounds) & settable(rhs, bounds),
        Expr::Select(select) => settable(&select.then, bounds) | settable(&select.els, bounds),
        Expr::Bin {
            op: op @ (BinOp::Mul | BinOp::Add),
            lhs,
            rhs,
            ..
        } => {
            let (lhs, rhs) = (settable(lhs, bounds), settable(rhs, bounds));
            let most = if *op == BinOp::Mul {
                lhs.checked_mul(rhs)
            } else {
                lhs.checked_add(rhs)
            };
            most.map_or(u64::MAX, |most| mask(64 - most.leading_zeros()))
        }
        Expr::Bin {
            op: BinOp::Shr,
            lhs,
            rhs,
            ..
        } if let Expr::Const(places @ ..64, _) = **rhs => settable(lhs, bounds) >> places,
        Expr::Bin {
            op: BinOp::ModU,
            rhs,
            ..
        } if let Expr::Const(divisor @ 1.., _) = **rhs => mask(64 - (divisor - 1).leading_zeros()),
        _ => u64::MAX,
    }
}

/// The low bits each register can hold, of those every write of which in
/// `blocks` sets only some of the low bits.
pub(super) fn bounds(blocks: &[Block]) -> BTreeMap<RegisterIndex, u64> {
    let mut writes: Vec<(RegisterIndex, Option<&Expr>)> = Vec::new();
    for stmt in blocks.iter().flat_map(|block| &block.stmts) {
        match &stmt.kind {
            StmtKind::Assign { dest, value, .. } => {
                writes.push((dest.index, (dest.width >= 32).then_some(value)));
            }
            StmtKind::Call(_) => writes.extend(
                stmt.call_clobbers()
                    .into_iter()
                    .chain(stmt.call_outputs().iter().map(|output| output.dest.index))
                    .map(|register| (register, None)),
            ),
            StmtKind::Machine { outputs, .. } => {
                writes.extend(outputs.iter().map(|output| (output.index, None)));
            }
            _ => {}
        }
    }
    // Each pass bounds a register by the bounds of the last, which only
    // narrow, so the passes end.
    let mut bounds = BTreeMap::new();
    loop {
        let mut next: BTreeMap<RegisterIndex, u64> = BTreeMap::new();
        let mut unbounded = BTreeSet::new();
        for &(register, value) in &writes {
            match value.map(|value| settable(value, &bounds)) {
                Some(bits) if bits != u64::MAX => *next.entry(register).or_default() |= bits,
                _ => {
                    unbounded.insert(register);
                }
            }
        }
        next.retain(|register, _| !unbounded.contains(register));
        if next == bounds {
            return bounds;
        }
        bounds = next;
    }
}

/// The registers whose bits `expr` puts together one by one.
fn bits_of(expr: &Expr, found: &mut BTreeSet<RegisterIndex>) {
    match expr {
        Expr::Reg { index, .. } => {
            found.insert(*index);
        }
        Expr::Select(select) => {
            bits_of(&select.then, found);
            bits_of(&select.els, found);
        }
        Expr::Bin {
            op: BinOp::And | BinOp::Or | BinOp::Xor,
            lhs,
            rhs,
            ..
        } => {
            bits_of(lhs, found);
            bits_of(rhs, found);
        }
        _ => {}
    }
}

/// The registers `expr` reads under a mask, with the mask.
fn masked_registers(expr: &Expr, found: &mut BTreeSet<(RegisterIndex, u64)>) {
    if let Expr::Bin {
        op: BinOp::And,
        lhs,
        rhs,
        ..
    } = expr
        && let (Expr::Reg { index, .. }, Expr::Const(mask, _)) = (lhs.as_ref(), rhs.as_ref())
    {
        found.insert((*index, *mask));
    }
    for child in vlk_ir::ir::visit::children(expr) {
        masked_registers(child, found);
    }
}

/// The registers `expr` reads under a mask of their low bits, fewer than
/// eight, with the number of bits.
fn low_masks(expr: &Expr, found: &mut BTreeSet<(RegisterIndex, u32)>) {
    if let Expr::Bin {
        op: vlk_ir::ir::BinOp::And,
        lhs,
        rhs,
        ..
    } = expr
        && let (Expr::Reg { index, .. }, Expr::Const(mask, _)) = (lhs.as_ref(), rhs.as_ref())
        && mask & mask.wrapping_add(1) == 0
        && (1..8).contains(&mask.count_ones())
    {
        found.insert((*index, mask.count_ones()));
    }
    for child in vlk_ir::ir::visit::children(expr) {
        low_masks(child, found);
    }
}

/// The masks `expr` reads `register` under, other than masks of low bits,
/// whose equations the narrow widths give.
fn kept_masks(expr: &Expr, register: RegisterIndex) -> Vec<u64> {
    let mut masks = Vec::new();
    if let Expr::Bin {
        op: vlk_ir::ir::BinOp::And,
        lhs,
        rhs,
        ..
    } = expr
        && let (Expr::Reg { index, width: 64 }, Expr::Const(mask, _)) = (lhs.as_ref(), rhs.as_ref())
        && *index == register
        && mask & mask.wrapping_add(1) != 0
    {
        masks.push(*mask);
    }
    for child in vlk_ir::ir::visit::children(expr) {
        masks.extend(kept_masks(child, register));
    }
    masks
}

/// Records that only the low `bits` of `expr` matter, for each register
/// whose low `bits` alone decide them: through the operations whose low
/// bits depend on the low bits of their operands alone.
pub(super) fn demand(expr: &Expr, bits: u8, widths: &mut BTreeMap<RegisterIndex, BTreeSet<u8>>) {
    use vlk_ir::ir::BinOp;
    match expr {
        Expr::Reg { index, width } if bits < *width => {
            widths.entry(*index).or_default().insert(bits);
        }
        Expr::Bin {
            op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::And | BinOp::Or | BinOp::Xor,
            lhs,
            rhs,
            ..
        } => {
            demand(lhs, bits, widths);
            demand(rhs, bits, widths);
        }
        Expr::Bin {
            op: BinOp::Shl,
            lhs,
            ..
        } => demand(lhs, bits, widths),
        _ => {}
    }
}

pub(super) fn kept(value: Expr, width: u8) -> Expr {
    if width >= 64 {
        return value;
    }
    Expr::bin(
        vlk_ir::ir::BinOp::And,
        value,
        Expr::number(vlk_ir::ir::semantics::mask(u32::from(width))),
    )
}

pub(super) struct Written {
    sp: RegisterIndex,
    registers: BTreeSet<RegisterIndex>,
    stores: Vec<(Expr, u8)>,
    /// Whether a call or a machine statement may have written any memory.
    memory: bool,
    /// What each register assigned whole holds, over what the block entered
    /// with.
    values: Vec<(RegisterIndex, Expr)>,
}

const ENTRY_NODES: usize = 64;

fn nodes(expr: &Expr) -> usize {
    1 + vlk_ir::ir::visit::children(expr)
        .into_iter()
        .map(nodes)
        .sum::<usize>()
}

fn reads_part(expr: &Expr, registers: &BTreeSet<RegisterIndex>) -> bool {
    matches!(expr, Expr::Reg { index, width } if *width < 64 && registers.contains(index))
        || vlk_ir::ir::visit::children(expr)
            .into_iter()
            .any(|child| reads_part(child, registers))
}

impl Written {
    fn new(sp: RegisterIndex) -> Self {
        Self {
            sp,
            registers: BTreeSet::new(),
            stores: Vec::new(),
            memory: false,
            values: Vec::new(),
        }
    }

    fn record(&mut self, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::Assign { dest, value, .. } => {
                let held = if dest.width == 64 && determined(value) {
                    self.at_entry(value)
                } else {
                    None
                };
                self.values.retain(|(register, _)| *register != dest.index);
                if let Some(held) = held {
                    self.values.push((dest.index, held));
                }
                self.registers.insert(dest.index);
            }
            StmtKind::Store { addr, width, .. } => self.stores.push((addr.clone(), *width)),
            StmtKind::Call(_) => {
                for_each_write(stmt, |register| {
                    self.registers.insert(register);
                });
                self.memory = true;
                self.values.clear();
            }
            StmtKind::Machine { outputs, .. } => {
                self.registers
                    .extend(outputs.iter().map(|output| output.index));
                self.memory = true;
                self.values.clear();
            }
            _ => {}
        }
    }

    /// `expr` over what the block entered with: itself when it still has
    /// the value it had there, and otherwise with each register written
    /// since replaced by what it was assigned, when that is known.
    fn at_entry(&self, expr: &Expr) -> Option<Expr> {
        if self.keeps(expr) {
            return Some(expr.clone());
        }
        let mut read = BTreeSet::new();
        registers_read(expr, &mut read);
        let written: BTreeSet<RegisterIndex> =
            read.intersection(&self.registers).copied().collect();
        if written
            .iter()
            .any(|register| !self.values.iter().any(|(valued, _)| valued == register))
            || reads_part(expr, &written)
        {
            return None;
        }
        let held = vlk_ir::ir::visit::substitute_values(expr.clone(), &self.values);
        if nodes(&held) > ENTRY_NODES || !self.loads_kept(&held) {
            return None;
        }
        Some(held)
    }

    /// Whether each load of `expr`, whose registers are unwritten, reads
    /// bytes no store since the block's entry wrote. A slot of the frame is
    /// taken to be left by a call and by a store at another base: what is
    /// offered on that is still to be proved.
    fn loads_kept(&self, expr: &Expr) -> bool {
        use vlk_ir::ir::memory::{disjoint, split_offset};
        let sp = Expr::reg(self.sp, 64);
        let of_frame = |addr: &Expr| *split_offset(addr).0 == sp;
        let kept = match expr {
            Expr::Load { addr, width, .. } => {
                let slot = of_frame(addr);
                (slot || !self.memory)
                    && self.stores.iter().all(|(stored, stored_width)| {
                        (slot && !of_frame(stored)) || disjoint(addr, *width, stored, *stored_width)
                    })
            }
            _ => true,
        };
        kept && vlk_ir::ir::visit::children(expr)
            .into_iter()
            .all(|child| self.loads_kept(child))
    }

    /// The registers of the addresses are unwritten, so a load and a store at constant
    /// offsets from one base compare by offset.
    fn keeps(&self, expr: &Expr) -> bool {
        let mut read = BTreeSet::new();
        registers_read(expr, &mut read);
        read.is_disjoint(&self.registers) && self.loads_kept(expr)
    }
}

pub(super) fn differences(
    old: &Expr,
    new: &Expr,
    written: &(Written, Written),
    found: &mut impl FnMut(Candidate),
) {
    if old == new {
        return;
    }
    if determined(old)
        && determined(new)
        && let Some(old) = written.0.at_entry(old)
        && let Some(new) = written.1.at_entry(new)
        && old != new
    {
        found((old, new));
    }
    let old_children: Vec<_> = vlk_ir::ir::visit::children(old).into_iter().collect();
    let new_children: Vec<_> = vlk_ir::ir::visit::children(new).into_iter().collect();
    if std::mem::discriminant(old) == std::mem::discriminant(new)
        && old_children.len() == new_children.len()
    {
        for (a, b) in old_children.into_iter().zip(new_children) {
            differences(a, b, written, found);
        }
    }
}

/// Registers every block's facts and comparisons may read: the stack pointer, the
/// private frame's and the narrow stack's registers, those compared at a return, and the
/// undefined-bit masks.
fn read_anywhere(application: &Application, register: RegisterIndex) -> bool {
    super::poison::is(register)
        || register == application.stack_entries.0
        || application.private_frame == Some(register)
        || application.narrow_stack == Some(register)
        || application.compared.contains_key(&register)
}

/// The registers each block's side reads from its entry on before assigning them, along the
/// edges of `cfg`. One a call changes counts as read past it all the same: what the call leaves
/// is related too.
pub(super) fn live(blocks: &[Block], cfg: &Cfg) -> Vec<BTreeSet<RegisterIndex>> {
    backward(cfg, &BTreeSet::new(), |block, entering, live| {
        for &next in &cfg.successors[block] {
            live.extend(&entering[next]);
        }
        for stmt in blocks[block].stmts.iter().rev() {
            if let StmtKind::Assign { dest, .. } = &stmt.kind {
                live.remove(&dest.index);
            }
            for expr in stmt.operands() {
                registers_read(expr, live);
            }
            live.extend(stmt.unnamed_call_reads());
        }
    })
}

/// The candidates each block needs, leaving out those it mostly does without: those that
/// read no memory and only registers neither side reads from that block on before
/// assigning them, which matter only where they relate kept candidates through a
/// register. A register a call
/// reads counts as read, and so do the stack pointer and the undefined-bit masks,
/// which every block's facts and comparisons may read. A register's equation with
/// itself stays where a candidate that reads memory reads the register, as it makes
/// the two sides' addresses one term.
pub(super) fn read(application: &Application, candidates: &[Candidate]) -> Vec<BTreeSet<usize>> {
    let read_anywhere = |register: RegisterIndex| read_anywhere(application, register);
    let cfg = Cfg::new(&application.before, &application.landing_pads);
    let (old, new) = (
        live(&application.before, &cfg),
        live(&application.after, &cfg),
    );
    let reads = |expr: &Expr, live: &BTreeSet<RegisterIndex>| {
        let mut read = BTreeSet::new();
        registers_read(expr, &mut read);
        reads_memory(expr)
            || read
                .into_iter()
                .any(|register| read_anywhere(register) || live.contains(&register))
    };
    let mut addressing = BTreeSet::new();
    for (a, b) in candidates {
        if reads_memory(a) || reads_memory(b) {
            registers_read(a, &mut addressing);
            registers_read(b, &mut addressing);
        }
    }
    let addresses = |a: &Expr, b: &Expr| {
        matches!((a, b), (Expr::Reg { index, .. }, Expr::Reg { index: other, .. })
            if index == other && addressing.contains(index))
    };
    (0..application.before.len())
        .map(|block| {
            candidates
                .iter()
                .enumerate()
                .filter(|(_, (a, b))| {
                    reads(a, &old[block]) || reads(b, &new[block]) || addresses(a, b)
                })
                .map(|(candidate, _)| candidate)
                .collect()
        })
        .collect()
}
