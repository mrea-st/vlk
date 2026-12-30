//! Registers that code writes only where a condition holds and reads only where it still does.
//! On the other ways such a register keeps what it held before, which nothing reads.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::cfg::{Cfg, Lists};
use vlk_ir::ir::visit::{
    collect_reads, for_each_write, low_word, reads_memory, reads_register,
    statement_reads_register, statement_writes_register, substitute_values, unsupported_reads,
};
use vlk_ir::ir::{BinOp, Block, Cond, Expr, Operation, RegRef, Select, Stmt, StmtKind, is_temp};
use vlk_types::types::Convention;

use crate::analysis::results::partial_write;

/// The stack pointer of 32-bit ARM.
const STACK: RegisterIndex = 13;
/// The conditions followed in one function, and the statements looked at for each block of it.
const CONDITIONS: usize = 64;
const LOOKS: usize = 256;

/// Leaves nothing in a register where a conditional instruction that would write it does not
/// run, when no way that the code can take from there reads it: each read is of an instruction
/// that runs under the same condition, and what that compares has not changed.
pub(super) fn forget_unchosen(convention: Convention, blocks: &mut [Block]) {
    let choices = choices(blocks);
    if choices.is_empty() {
        return;
    }
    let conditions = Conditions::of(blocks);
    if !choices.iter().any(|choice| conditions.recurs(choice.at)) {
        return;
    }
    let successors = Cfg::normal(blocks).successors;
    let mut follow = Follow {
        convention,
        blocks,
        successors: &successors,
        conditions: &conditions,
        left: blocks.len().saturating_mul(LOOKS),
    };
    let mut unset = Vec::new();
    for Choice { at, next, written } in choices {
        if !conditions.recurs(at) {
            continue;
        }
        let mut known = Known::default();
        for stmt in &blocks[at.0].stmts[..at.1] {
            if passes_on(stmt) {
                conditions.pass(&mut known, stmt);
            } else {
                known = Known::default();
            }
        }
        // A branch passes over the instruction where its condition holds.
        let Some(known) = conditions.after(&known, at, at.0 != next.0) else {
            continue;
        };
        for dest in written {
            if follow.unread(next, dest.index, known.clone()) {
                unset.push((at, dest));
            }
        }
    }
    for ((index, position), dest) in unset.into_iter().rev() {
        let stmts = &mut blocks[index].stmts;
        if let StmtKind::Assign { value, .. } = &mut stmts[position].kind {
            take_first(value);
        } else {
            let nothing = Expr::apply(Operation::Undefined, Vec::new());
            stmts.insert(position, Stmt::assign(dest, nothing));
        }
    }
}

/// An instruction that writes registers only where a condition holds.
struct Choice {
    /// Where that is decided.
    at: (usize, usize),
    /// Where the code goes on without it.
    next: (usize, usize),
    written: Vec<RegRef>,
}

fn choices(blocks: &[Block]) -> Vec<Choice> {
    let mut found = Vec::new();
    for (index, block) in blocks.iter().enumerate() {
        for (position, stmt) in block.stmts.iter().enumerate() {
            let at = (index, position);
            let (next, written) = match &stmt.kind {
                StmtKind::Assign { dest, value }
                    if keeping(value, dest.index)
                        .is_some_and(|select| !reads_register(&select.then, dest.index)) =>
                {
                    ((index, position + 1), vec![*dest])
                }
                StmtKind::Brif { target, .. } => {
                    let mut written = written_instead(blocks, index, *target);
                    written.retain(|dest| !statement_reads_register(stmt, dest.index));
                    if written.is_empty() {
                        continue;
                    }
                    let Some(next) = blocks.iter().position(|block| block.start == *target) else {
                        continue;
                    };
                    ((next, 0), written)
                }
                _ => continue,
            };
            found.push(Choice { at, next, written });
        }
    }
    found
}

/// Whether what is known of registers stays so past `stmt`, but of those it names.
fn passes_on(stmt: &Stmt) -> bool {
    !matches!(
        stmt.kind,
        StmtKind::Call(_) | StmtKind::Unsupported { .. } | StmtKind::Machine { .. }
    )
}

/// The choice that `value`, written to `register`, is or puts into a part of it.
fn choice(value: &Expr, register: RegisterIndex) -> Option<&Select> {
    match partial_write(value, register) {
        Some((
            _,
            Expr::Bin {
                op: BinOp::Shl,
                lhs,
                ..
            },
        )) => lhs.as_select(),
        Some((_, part)) => part.as_select(),
        None => value.as_select(),
    }
}

/// Whether `value` is what `register` holds, or a part of that.
fn held(value: &Expr, register: RegisterIndex) -> bool {
    match value {
        Expr::Reg { index, .. } => *index == register,
        Expr::Bin {
            op: BinOp::And | BinOp::Shr,
            lhs,
            rhs,
            ..
        } => matches!(rhs.as_ref(), Expr::Const(..)) && held(lhs, register),
        _ => false,
    }
}

/// The [`choice`] of `value` where that is one between another value and what `register` holds.
pub(super) fn keeping(value: &Expr, register: RegisterIndex) -> Option<&Select> {
    choice(value, register).filter(|select| held(&select.els, register))
}

/// Puts the first value in the place of the [`choice`] of `value`.
pub(super) fn take_first(value: &mut Expr) {
    let part = match value {
        Expr::Bin {
            op: BinOp::Or, rhs, ..
        } => rhs.as_mut(),
        value => value,
    };
    let chosen = match part {
        Expr::Bin {
            op: BinOp::Shl,
            lhs,
            ..
        } => lhs.as_mut(),
        part => part,
    };
    if let Expr::Select(select) = chosen {
        *chosen = select.then.clone();
    }
}

/// The registers that the block after `index` writes before it reads them, where it holds one
/// conditional instruction that a branch to `target` passes over.
fn written_instead(blocks: &[Block], index: usize, target: u64) -> Vec<RegRef> {
    let Some(body) = blocks.get(index + 1) else {
        return Vec::new();
    };
    let leads_on = match body.stmts.last().map(|stmt| &stmt.kind) {
        Some(StmtKind::Br { target: next, .. }) => *next == target,
        _ => (blocks.get(index + 2)).is_some_and(|next| next.start == target),
    };
    // The block of a conditional instruction begins at the byte after its first.
    let conditional =
        (body.stmts.iter()).any(|stmt| stmt.at.is_some_and(|at| at + 1 == body.start));
    if !leads_on || !conditional {
        return Vec::new();
    }
    let mut found: Vec<RegRef> = Vec::new();
    for (position, stmt) in body.stmts.iter().enumerate() {
        let StmtKind::Assign { dest, .. } = &stmt.kind else {
            continue;
        };
        let read = body.stmts[..=position]
            .iter()
            .any(|stmt| statement_reads_register(stmt, dest.index));
        let known = found.iter().any(|other| other.index == dest.index);
        if !is_temp(dest.index) && dest.index != STACK && !read && !known {
            found.push(*dest);
        }
    }
    found
}

/// A comparison that instructions depend on.
#[derive(PartialEq, Eq)]
struct Condition {
    cond: Cond,
    width: u8,
    lhs: Expr,
    rhs: Expr,
}

impl Condition {
    /// A comparison of 32 bits reads no more of its operands, whether or not they say so.
    fn new(cond: Cond, width: u8, lhs: &Expr, rhs: &Expr) -> Self {
        let read = |value: &Expr| if width == 32 { low_word(value) } else { value }.clone();
        Self {
            cond,
            width,
            lhs: read(lhs),
            rhs: read(rhs),
        }
    }

    fn reads(&self, register: RegisterIndex) -> bool {
        reads_register(&self.lhs, register) || reads_register(&self.rhs, register)
    }

    /// The same of what `copies` are of.
    fn of_copied(&self, copies: &[(RegisterIndex, Expr)]) -> Self {
        Self::new(
            self.cond,
            self.width,
            &substitute_values(self.lhs.clone(), copies),
            &substitute_values(self.rhs.clone(), copies),
        )
    }
}

#[derive(Default)]
struct Conditions {
    all: Vec<Condition>,
    /// How many branches and choices depend on each.
    count: Vec<usize>,
    read: FxHashSet<RegisterIndex>,
    /// The condition each branch and choice depends on, by its place, and whether it takes the
    /// branch or the first value where that holds.
    sites: FxHashMap<(usize, usize), (usize, bool)>,
}

impl Conditions {
    fn of(blocks: &[Block]) -> Self {
        let mut found = Self::default();
        for (index, block) in blocks.iter().enumerate() {
            for (position, stmt) in block.stmts.iter().enumerate() {
                if let Some(condition) = compared(stmt)
                    && let Some(site) = found.add(condition)
                {
                    found.count.resize(found.all.len(), 0);
                    found.count[site.0] += 1;
                    found.sites.insert((index, position), site);
                }
            }
        }
        found
    }

    /// The place of `condition` among all, and whether that holds where it does.
    fn add(&mut self, condition: Condition) -> Option<(usize, bool)> {
        self.find(&condition).or_else(|| {
            let known = self.all.len() < CONDITIONS
                && !reads_memory(&condition.lhs)
                && !reads_memory(&condition.rhs);
            known.then(|| {
                collect_reads(&condition.lhs, &mut self.read);
                collect_reads(&condition.rhs, &mut self.read);
                self.all.push(condition);
                (self.all.len() - 1, true)
            })
        })
    }

    fn find(&self, condition: &Condition) -> Option<(usize, bool)> {
        self.all.iter().enumerate().find_map(|(id, known)| {
            let same = (known.width, &known.lhs, &known.rhs)
                == (condition.width, &condition.lhs, &condition.rhs);
            let equal = known.cond == condition.cond;
            (same && (equal || known.cond == condition.cond.invert())).then_some((id, equal))
        })
    }

    /// Whether anything else may depend on the condition at `at`, itself or by a copy.
    fn recurs(&self, at: (usize, usize)) -> bool {
        let site = self.sites.get(&at);
        site.is_some_and(|(id, _)| {
            self.count[*id] > 1 || self.read.iter().any(|read| is_temp(*read))
        })
    }

    /// Whether the condition `id` holds, by what is `known` of it or of the same comparison of
    /// the registers whose copies it reads.
    fn get(&self, known: &Known, id: usize) -> Option<bool> {
        known.get(id).or_else(|| {
            let condition = &self.all[id];
            let mut copies = known.copies.iter();
            if !copies.any(|(copy, _)| condition.reads(*copy)) {
                return None;
            }
            let (id, same) = self.find(&condition.of_copied(&known.copies))?;
            Some(known.get(id)? == same)
        })
    }

    /// Whether the condition at `at` holds, by what is `known`.
    fn holds(&self, known: &Known, at: (usize, usize)) -> Option<bool> {
        let (id, same) = self.sites.get(&at)?;
        Some(self.get(known, *id)? == *same)
    }

    /// What is known where the condition at `at` holds or not, on top of what was before.
    fn after(&self, known: &Known, at: (usize, usize), holds: bool) -> Option<Known> {
        let (id, same) = self.sites.get(&at)?;
        let mut known = known.clone();
        known.set(*id, holds == *same);
        Some(known)
    }

    /// Takes `known` past `stmt`, which is no call.
    fn pass(&self, known: &mut Known, stmt: &Stmt) {
        for_each_write(stmt, |written| {
            if known.copies.is_empty() && !self.read.contains(&written) {
                return;
            }
            // What a register held is known of the copies that stay.
            if known
                .copies
                .iter()
                .any(|(_, value)| reads_register(value, written))
            {
                for id in 0..self.all.len() {
                    if let Some(holds) = self.get(known, id) {
                        known.set(id, holds);
                    }
                }
            }
            (known.copies)
                .retain(|(copy, value)| *copy != written && !reads_register(value, written));
            for (id, condition) in self.all.iter().enumerate() {
                if condition.reads(written) {
                    known.forget(id);
                }
            }
        });
        if let StmtKind::Assign { dest, value } = &stmt.kind
            && is_temp(dest.index)
            && !reads_memory(value)
            && self.read.contains(&dest.index)
        {
            known.copies.push((dest.index, value.clone()));
            known.copies.sort_unstable_by_key(|(copy, _)| *copy);
        }
    }
}

/// What `stmt` compares to choose its way or its value.
fn compared(stmt: &Stmt) -> Option<Condition> {
    match &stmt.kind {
        StmtKind::Brif {
            cond,
            width,
            lhs,
            rhs,
            ..
        } => Some(Condition::new(*cond, *width, lhs, rhs)),
        StmtKind::Assign { dest, value } => {
            let select = choice(value, dest.index)?;
            Some(Condition::new(
                select.cond,
                select.width,
                &select.lhs,
                &select.rhs,
            ))
        }
        _ => None,
    }
}

/// Which of the conditions hold, and which do not, by their bits, and what the copies hold
/// that the flags keep of the operands the code writes.
#[derive(Clone, Default, PartialEq, Eq, Hash)]
struct Known {
    holding: u64,
    failing: u64,
    copies: Vec<(RegisterIndex, Expr)>,
}

impl Known {
    fn set(&mut self, id: usize, holds: bool) {
        self.forget(id);
        if holds {
            self.holding |= 1 << id;
        } else {
            self.failing |= 1 << id;
        }
    }

    fn get(&self, id: usize) -> Option<bool> {
        if self.holding >> id & 1 != 0 {
            Some(true)
        } else {
            (self.failing >> id & 1 != 0).then_some(false)
        }
    }

    fn forget(&mut self, id: usize) {
        self.holding &= !(1 << id);
        self.failing &= !(1 << id);
    }
}

/// What becomes of a value on the way past a statement.
enum After {
    Read,
    /// Something else is there now, or the function ends.
    Gone,
    Kept(Known),
}

struct Follow<'a> {
    convention: Convention,
    blocks: &'a [Block],
    successors: &'a Lists<usize>,
    conditions: &'a Conditions,
    /// How many more statements to look at.
    left: usize,
}

impl Follow<'_> {
    /// Whether no way from `from`, where `known` holds, reads what `register` holds there.
    fn unread(&mut self, from: (usize, usize), register: RegisterIndex, known: Known) -> bool {
        let mut seen = FxHashSet::default();
        let mut work = vec![(from.0, from.1, known)];
        'ways: while let Some((index, start, mut known)) = work.pop() {
            for (position, stmt) in self.blocks[index].stmts.iter().enumerate().skip(start) {
                let Some(left) = self.left.checked_sub(1) else {
                    return false;
                };
                self.left = left;
                match self.pass((index, position), stmt, register, known) {
                    After::Read => return false,
                    After::Gone => continue 'ways,
                    After::Kept(after) => known = after,
                }
            }
            let last = self.blocks[index].stmts.last().map(|stmt| &stmt.kind);
            let next = &self.successors[index];
            // The C goes to a place that no way is known to without the registers.
            if next.is_empty() && !matches!(last, Some(StmtKind::BrIndirect { .. })) {
                return false;
            }
            let end = (index, self.blocks[index].stmts.len().saturating_sub(1));
            let decided = match last {
                // Both ways lead to the next block where that is the target.
                Some(StmtKind::Brif { target, .. })
                    if self.blocks.get(index + 1).map(|block| block.start) != Some(*target) =>
                {
                    Some(*target)
                }
                _ => None,
            };
            for &next in next {
                let mut known = known.clone();
                if let Some(target) = decided {
                    let holds = self.blocks[next].start == target;
                    if self.conditions.holds(&known, end) == Some(!holds) {
                        continue;
                    }
                    known = self.conditions.after(&known, end, holds).unwrap_or(known);
                }
                if seen.insert((next, known.clone())) {
                    work.push((next, 0, known));
                }
            }
        }
        true
    }

    fn pass(
        &self,
        at: (usize, usize),
        stmt: &Stmt,
        register: RegisterIndex,
        mut known: Known,
    ) -> After {
        match &stmt.kind {
            StmtKind::Assign { dest, value } => {
                if let Some(after) = self.choose(at, dest.index, value, register, &known) {
                    return after;
                }
            }
            StmtKind::Call(call) => {
                let unlisted = call.args.is_none()
                    && (call.convention.arguments().contains(&register)
                        || call.convention.float_arguments().contains(&register));
                if unlisted || statement_reads_register(stmt, register) {
                    return After::Read;
                }
                if call
                    .convention
                    .clobbered_by(call.clobbers)
                    .contains(register)
                    || statement_writes_register(stmt, register)
                {
                    return After::Gone;
                }
                return After::Kept(Known::default());
            }
            // What the function does not have to keep for its caller is gone, but the result.
            StmtKind::Ret { .. } => {
                let gone = self.convention.clobbered().contains(register)
                    && !self.convention.results().contains(&register)
                    && !self.convention.integer_results().contains(&register)
                    && !self.convention.float_results().contains(&register)
                    && !statement_reads_register(stmt, register);
                return if gone { After::Gone } else { After::Read };
            }
            StmtKind::Trap(_) => return After::Gone,
            StmtKind::Unsupported { .. } | StmtKind::Machine { .. } => {
                let read = match &stmt.kind {
                    StmtKind::Unsupported { .. } => {
                        unsupported_reads(stmt, register) != Some(false)
                    }
                    _ => statement_reads_register(stmt, register),
                };
                if read {
                    return After::Read;
                }
                if statement_writes_register(stmt, register) {
                    return After::Gone;
                }
                return After::Kept(Known::default());
            }
            _ if statement_reads_register(stmt, register) => return After::Read,
            _ => {}
        }
        self.conditions.pass(&mut known, stmt);
        After::Kept(known)
    }

    /// What becomes of the value of `register` where `value` is written to `dest`, none where
    /// it stays and nothing decides that.
    fn choose(
        &self,
        at: (usize, usize),
        dest: RegisterIndex,
        value: &Expr,
        register: RegisterIndex,
        known: &Known,
    ) -> Option<After> {
        let Some(select) = choice(value, dest) else {
            return if reads_register(value, register) {
                Some(After::Read)
            } else {
                (dest == register).then_some(After::Gone)
            };
        };
        if reads_register(&select.lhs, register) || reads_register(&select.rhs, register) {
            return Some(After::Read);
        }
        let chosen = self.conditions.holds(known, at);
        let keeps = |value: &Expr| dest == register && held(value, register);
        let arms: &[&Expr] = match chosen {
            Some(true) => &[&select.then],
            Some(false) => &[&select.els],
            None => &[&select.then, &select.els],
        };
        if (arms.iter()).any(|arm| !keeps(arm) && reads_register(arm, register)) {
            Some(After::Read)
        } else if dest == register
            && matches!(value, Expr::Select(_))
            && !arms.iter().any(|arm| keeps(arm))
        {
            Some(After::Gone)
        } else {
            None
        }
    }
}

#[cfg(test)]
mod tests {
    use vlk_base::target::Isa;
    use vlk_ir::ir::{Block, Expr, Operation, StmtKind};
    use vlk_loader::loader::Image;
    use vlk_program::program::Program;

    fn lifted(code: &[u32]) -> Vec<Block> {
        let code: Vec<u8> = code.iter().flat_map(|word| word.to_le_bytes()).collect();
        let size = code.len() as u64;
        let program = Program::new(Image::from_code(Isa::Arm32, 0, code));
        crate::lift::lift_unpaired(&program, 0, size, &Default::default(), &|_| {
            Default::default()
        })
        .unwrap()
    }

    /// The registers that `code` leaves nothing in where it does not write them.
    fn forgotten(code: &[u32]) -> Vec<u8> {
        let blocks = lifted(code);
        let stmts = blocks.iter().flat_map(|block| &block.stmts);
        let mut found: Vec<u8> = stmts
            .filter_map(|stmt| match &stmt.kind {
                StmtKind::Assign {
                    dest,
                    value:
                        Expr::Apply {
                            op: Operation::Undefined,
                            ..
                        },
                } => u8::try_from(dest.index).ok(),
                _ => None,
            })
            .collect();
        found.sort_unstable();
        found
    }

    #[test]
    fn a_register_written_and_read_under_one_condition_holds_nothing_otherwise() {
        // lsls r2, r2, #31; ldrbne r3, [r1], #1; ldrbcs r12, [r1], #1; strbne r3, [r0], #1;
        // strbcs r12, [r0], #1; bx lr
        let two = [
            0xe1b0_2f82,
            0x14d1_3001,
            0x24d1_c001,
            0x14c0_3001,
            0x24c0_c001,
            0xe12f_ff1e,
        ];
        assert_eq!(forgotten(&two), [3, 12]);
        // cmp r2, #0; ldrne r3, [r1]; mov r2, #1; str r2, [r1]; strne r3, [r0]; bx lr:
        // the flags keep what r2 held.
        let moved = [
            0xe352_0000,
            0x1591_3000,
            0xe3a0_2001,
            0xe581_2000,
            0x1580_3000,
            0xe12f_ff1e,
        ];
        assert_eq!(forgotten(&moved), [3]);
    }

    #[test]
    fn a_choice_that_is_read_only_where_it_is_made_is_none() {
        // cmp r2, #0; movne r3, #1; str r2, [r1]; strne r3, [r0]; bx lr
        let chosen = [
            0xe352_0000,
            0x13a0_3001,
            0xe581_2000,
            0x1580_3000,
            0xe12f_ff1e,
        ];
        let choices = |code: &[u32]| {
            let blocks = lifted(code);
            let stmts = blocks.iter().flat_map(|block| &block.stmts);
            let choice = |kind: &StmtKind| {
                matches!(
                    kind,
                    StmtKind::Assign {
                        value: Expr::Select(_),
                        ..
                    }
                )
            };
            stmts.filter(|stmt| choice(&stmt.kind)).count()
        };
        assert_eq!(choices(&chosen), 0);
        // The same with str r3, [r0].
        let mut read = chosen;
        read[3] = 0xe580_3000;
        assert_eq!(choices(&read), 1);
    }

    #[test]
    fn a_register_that_may_be_read_otherwise_keeps_what_it_held() {
        for code in [
            // cmp r2, #0; ldrne r3, [r1]; subs r2, r2, #1; strne r3, [r0]; bx lr
            &[
                0xe352_0000,
                0x1591_3000,
                0xe252_2001,
                0x1580_3000,
                0xe12f_ff1e,
            ][..],
            // cmp r2, #0; ldrne r3, [r1]; streq r3, [r0]; bx lr
            &[0xe352_0000, 0x1591_3000, 0x0580_3000, 0xe12f_ff1e],
            // cmp r2, #0; ldrne r0, [r1]; strne r0, [r1, #4]; bx lr
            &[0xe352_0000, 0x1591_0000, 0x1581_0004, 0xe12f_ff1e],
            // push {r4, r5, r6, lr}; mov r4, r2; cmp r4, #0; ldrne r5, [r1]; blx r3;
            // cmp r4, #0; strne r5, [r4]; pop {r4, r5, r6, pc}
            &[
                0xe92d_4070,
                0xe1a0_4002,
                0xe354_0000,
                0x1591_5000,
                0xe12f_ff33,
                0xe354_0000,
                0x1584_5000,
                0xe8bd_8070,
            ],
        ] {
            assert!(forgotten(code).is_empty(), "{code:#x?}");
        }
    }
}
