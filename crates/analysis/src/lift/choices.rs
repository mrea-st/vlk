//! Registers that code writes only where a condition holds and reads only where it still does.
//! On the other ways such a register keeps what it held before, which nothing reads.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::{RegisterIndex, arm32};
use vlk_base::target::FloatAbi;
use vlk_ir::ir::cfg::{Cfg, Lists};
use vlk_ir::ir::visit::{
    children, collect_reads, for_each_write, low_word, partial_write, reads_memory, reads_register,
    statement_reads_register, statement_writes_register, substitute_values, unsupported_reads,
};
use vlk_ir::ir::{BinOp, Block, Cond, Expr, Operation, RegRef, Select, Stmt, StmtKind, is_temp};
use vlk_types::types::Convention;

/// The stack pointer of 32-bit ARM.
const STACK: RegisterIndex = 13;
/// The conditions followed in one function, and the statements looked at for each block of it.
const CONDITIONS: usize = 64;
const LOOKS: usize = 256;

/// Leaves nothing in a register where a conditional instruction that would write it does not
/// run, when no way that the code can take from there reads it: each read is of an instruction
/// that runs under the same condition, and what that compares has not changed. Floats
/// are passed and returned as `float_abi` tells.
pub(super) fn forget_unchosen(convention: Convention, float_abi: FloatAbi, blocks: &mut [Block]) {
    let choices = choices(blocks);
    if choices.is_empty() {
        return;
    }
    let conditions = Conditions::of(blocks);
    if !choices.iter().any(|choice| conditions.recurs(choice.at)) {
        return;
    }
    let successors = Cfg::normal(blocks).successors;
    let floats = passed_floats(float_abi, blocks);
    let mut follow = Follow {
        convention,
        floats: &floats,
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
        for (dest, part) in written {
            // The instruction itself may read the other bits, which it keeps.
            if follow.unread(next, dest.index, part, known.clone()) {
                unset.push((at, dest, part));
            }
        }
    }
    for ((index, position), dest, part) in unset.into_iter().rev() {
        let stmts = &mut blocks[index].stmts;
        if let StmtKind::Assign { value, .. } = &mut stmts[position].kind {
            take_first(value);
        } else {
            let nothing = Expr::apply(Operation::Undefined, Vec::new());
            let value = if part == u64::MAX {
                nothing
            } else {
                let bits = |value, mask| Expr::bin(BinOp::And, value, Expr::number(mask));
                let kept = bits(Expr::reg(dest.index, dest.width), !part);
                Expr::bin(BinOp::Or, kept, bits(nothing, part))
            };
            stmts.insert(position, Stmt::assign(dest, value));
        }
    }
}

/// The float registers of 32-bit ARM that may hold an argument: d0 to d3, which a function may
/// hand on untouched, and those after them as far as its code names each.
fn passed_floats(float_abi: FloatAbi, blocks: &[Block]) -> Vec<RegisterIndex> {
    if float_abi == FloatAbi::Soft {
        return Vec::new();
    }
    let mut named = FxHashSet::from_iter(arm32::D0..arm32::D0 + 4);
    for stmt in blocks.iter().flat_map(|block| &block.stmts) {
        for operand in stmt.operands() {
            collect_reads(operand, &mut named);
        }
        if let StmtKind::Assign { dest, .. } = &stmt.kind {
            named.insert(dest.index);
        }
    }
    (arm32::D0..arm32::D0 + 8)
        .take_while(|register| named.contains(register))
        .collect()
}

/// An instruction that writes registers only where a condition holds.
struct Choice {
    /// Where that is decided.
    at: (usize, usize),
    /// Where the code goes on without it.
    next: (usize, usize),
    /// The registers, and the bits that are written of each.
    written: Vec<(RegRef, u64)>,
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
                    let part = !put(value, dest.index).0;
                    ((index, position + 1), vec![(*dest, part)])
                }
                StmtKind::Brif { target, .. } => {
                    let mut written = written_instead(blocks, index, *target);
                    written.retain(|(dest, _)| !statement_reads_register(stmt, dest.index));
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

/// The bits of `register` that `value`, written to it, keeps, and what it puts into the others.
fn put(value: &Expr, register: RegisterIndex) -> (u64, &Expr) {
    partial_write(value, register).unwrap_or((0, value))
}

/// The choice that `value`, written to `register`, is or puts into a part of it.
fn choice(value: &Expr, register: RegisterIndex) -> Option<&Select> {
    match put(value, register) {
        (
            1..,
            Expr::Bin {
                op: BinOp::Shl,
                lhs,
                ..
            },
        ) => lhs.as_select(),
        (_, part) => part.as_select(),
    }
}

/// Whether `value` is what `register` holds in the bits that a write of it leaving `kept` alone
/// puts it into.
fn held(value: &Expr, register: RegisterIndex, kept: u64) -> bool {
    let whole = |value: &Expr| matches!(value, Expr::Reg { index, .. } if *index == register);
    if kept == 0 {
        return whole(value);
    }
    match low_word(value) {
        Expr::Bin {
            op: BinOp::Shr,
            lhs,
            rhs,
            ..
        } => {
            matches!(rhs.as_ref(), Expr::Const(shift, _) if *shift == u64::from(kept.trailing_ones()))
                && whole(lhs)
        }
        value => kept & 1 == 0 && whole(value),
    }
}

/// Whether `expr` reads any of the bits `part` of `register`, where the bits `wanted` of `expr`
/// are read.
fn reads(expr: &Expr, register: RegisterIndex, part: u64, wanted: u64) -> bool {
    match expr {
        Expr::Reg { index, width } => {
            *index == register && part & wanted & vlk_ir::ir::semantics::mask((*width).into()) != 0
        }
        Expr::Bin {
            op: op @ (BinOp::And | BinOp::Shl | BinOp::Shr),
            width: 64,
            lhs,
            rhs,
            ..
        } if let Expr::Const(by, _) = rhs.as_ref()
            && (*op == BinOp::And || *by < 64) =>
        {
            let wanted = match op {
                BinOp::And => wanted & by,
                BinOp::Shl => wanted >> by,
                _ => wanted << by,
            };
            reads(lhs, register, part, wanted)
        }
        _ => (children(expr).into_iter()).any(|child| reads(child, register, part, u64::MAX)),
    }
}

/// Whether `stmt` reads any of the bits `part` of `register`, but to keep them there.
fn statement_reads(stmt: &Stmt, register: RegisterIndex, part: u64) -> bool {
    let read = |value: &Expr| reads(value, register, part, u64::MAX);
    match &stmt.kind {
        StmtKind::Assign { dest, value } if dest.index == register => read(put(value, register).1),
        StmtKind::Call(_) => statement_reads_register(stmt, register),
        _ => stmt.operands().into_iter().any(read),
    }
}

/// The [`choice`] of `value` where that is one between another value and what `register` holds.
pub(super) fn keeping(value: &Expr, register: RegisterIndex) -> Option<&Select> {
    let (kept, _) = put(value, register);
    choice(value, register).filter(|select| held(&select.els, register, kept))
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

/// The registers that the block after `index` writes before it reads them, and the bits it
/// writes, where it holds one conditional instruction that a branch to `target` passes over.
fn written_instead(blocks: &[Block], index: usize, target: u64) -> Vec<(RegRef, u64)> {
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
    let mut found: Vec<(RegRef, u64)> = Vec::new();
    for (position, stmt) in body.stmts.iter().enumerate() {
        let StmtKind::Assign { dest, value } = &stmt.kind else {
            continue;
        };
        let read = body.stmts[..=position]
            .iter()
            .any(|stmt| statement_reads(stmt, dest.index, u64::MAX));
        if is_temp(dest.index) || dest.index == STACK || read {
            continue;
        }
        let part = !put(value, dest.index).0;
        match found
            .iter_mut()
            .find(|(other, _)| other.index == dest.index)
        {
            Some((_, written)) => *written |= part,
            None => found.push((*dest, part)),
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
    /// The conditions that read each register, by their bits.
    readers: FxHashMap<RegisterIndex, u64>,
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
                let mut read = FxHashSet::default();
                collect_reads(&condition.lhs, &mut read);
                collect_reads(&condition.rhs, &mut read);
                for register in read {
                    *self.readers.entry(register).or_default() |= 1 << self.all.len();
                }
                self.all.push(condition);
                (self.all.len() - 1, true)
            })
        })
    }

    fn find(&self, condition: &Condition) -> Option<(usize, bool)> {
        self.all.iter().enumerate().find_map(|(id, known)| {
            let equal = known.cond == condition.cond;
            let same = (equal || known.cond == condition.cond.invert())
                && (known.width, &known.lhs, &known.rhs)
                    == (condition.width, &condition.lhs, &condition.rhs);
            same.then_some((id, equal))
        })
    }

    /// Whether anything else may depend on the condition at `at`, itself or by a copy.
    fn recurs(&self, at: (usize, usize)) -> bool {
        let site = self.sites.get(&at);
        site.is_some_and(|(id, _)| {
            self.count[*id] > 1 || self.readers.keys().any(|read| is_temp(*read))
        })
    }

    /// Whether the condition `id` holds, by what is `known` of it or of the same comparison of
    /// the registers whose copies it reads.
    fn get(&self, known: &Known, id: usize) -> Option<bool> {
        known.get(id).or_else(|| {
            let mut copies = known.copies.iter();
            if !copies.any(|(copy, _)| self.readers_of(*copy) >> id & 1 != 0) {
                return None;
            }
            let (id, same) = self.find(&self.all[id].of_copied(&known.copies))?;
            Some(known.get(id)? == same)
        })
    }

    fn readers_of(&self, register: RegisterIndex) -> u64 {
        self.readers.get(&register).copied().unwrap_or_default()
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
            let readers = self.readers_of(written);
            if known.copies.is_empty() {
                known.forget(readers);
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
            known.forget(readers);
        });
        if let StmtKind::Assign { dest, value } = &stmt.kind
            && is_temp(dest.index)
            && !reads_memory(value)
            && self.readers.contains_key(&dest.index)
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
        self.forget(1 << id);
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

    fn forget(&mut self, conditions: u64) {
        self.holding &= !conditions;
        self.failing &= !conditions;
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
    /// The registers among d0 to d7 that a call may take a float in, of which the function's
    /// caller may take one in the first four.
    floats: &'a [RegisterIndex],
    blocks: &'a [Block],
    successors: &'a Lists<usize>,
    conditions: &'a Conditions,
    /// How many more statements to look at.
    left: usize,
}

impl Follow<'_> {
    /// Whether no way from `from`, where `known` holds, reads what the bits `part` of `register`
    /// hold there.
    fn unread(
        &mut self,
        from: (usize, usize),
        register: RegisterIndex,
        part: u64,
        known: Known,
    ) -> bool {
        let mut seen = FxHashSet::default();
        let mut work = vec![(from.0, from.1, part, known)];
        'ways: while let Some((index, start, mut part, mut known)) = work.pop() {
            for (position, stmt) in self.blocks[index].stmts.iter().enumerate().skip(start) {
                let Some(left) = self.left.checked_sub(1) else {
                    return false;
                };
                self.left = left;
                match self.pass((index, position), stmt, (register, &mut part), known) {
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
                if seen.insert((next, part, known.clone())) {
                    work.push((next, 0, part, known));
                }
            }
        }
        true
    }

    fn pass(
        &self,
        at: (usize, usize),
        stmt: &Stmt,
        (register, part): (RegisterIndex, &mut u64),
        mut known: Known,
    ) -> After {
        match &stmt.kind {
            StmtKind::Assign { dest, value } => {
                if let Some(after) = self.choose(at, dest.index, value, (register, part), &known) {
                    return after;
                }
            }
            StmtKind::Call(call) => {
                let unlisted = call.args.is_none()
                    && (call.convention.arguments().contains(&register)
                        || call.convention.float_arguments().contains(&register));
                // What is listed of a call are the words it takes.
                if unlisted
                    || self.floats.contains(&register)
                    || statement_reads(stmt, register, *part)
                {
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
                    && !self.floats.iter().take(4).any(|float| *float == register)
                    && !statement_reads_register(stmt, register);
                return if gone { After::Gone } else { After::Read };
            }
            StmtKind::Trap(_) => return After::Gone,
            StmtKind::Unsupported { .. } | StmtKind::Machine { .. } => {
                let read = match &stmt.kind {
                    StmtKind::Unsupported { .. } => {
                        unsupported_reads(stmt, register) != Some(false)
                    }
                    _ => statement_reads(stmt, register, *part),
                };
                if read {
                    return After::Read;
                }
                if statement_writes_register(stmt, register) {
                    return After::Gone;
                }
                return After::Kept(Known::default());
            }
            _ if statement_reads(stmt, register, *part) => return After::Read,
            _ => {}
        }
        self.conditions.pass(&mut known, stmt);
        After::Kept(known)
    }

    /// What becomes of the bits `part` of `register` where `value` is written to `dest`, none
    /// where any of them stay, which are then left in `part`, and nothing decides that.
    fn choose(
        &self,
        at: (usize, usize),
        dest: RegisterIndex,
        value: &Expr,
        (register, part): (RegisterIndex, &mut u64),
        known: &Known,
    ) -> Option<After> {
        let read = |value: &Expr| reads(value, register, *part, u64::MAX);
        let (kept, written) = if dest == register {
            put(value, dest)
        } else {
            (u64::MAX, value)
        };
        let mut stays = false;
        let reads = if let Some(select) = choice(value, dest) {
            let chosen = self.conditions.holds(known, at);
            stays = chosen != Some(true) && dest == register && held(&select.els, register, kept);
            read(&select.lhs)
                || read(&select.rhs)
                || chosen != Some(false) && read(&select.then)
                || chosen != Some(true) && !stays && read(&select.els)
        } else {
            read(written)
        };
        if reads {
            return Some(After::Read);
        }
        if !stays {
            *part &= kept;
        }
        (*part == 0).then_some(After::Gone)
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

    /// A random instruction that may run only under a condition, on r0 to r3 and s0 to s7.
    fn conditional(random: &mut impl FnMut(u32) -> u32) -> u32 {
        let single =
            |number: u32, field: u32, bit: u32| (number >> 1) << field | (number & 1) << bit;
        let condition = [0x0, 0x1, 0xa, 0xb, 0xe][random(5) as usize] << 28;
        let [a, b, c] = [(); 3].map(|()| random(4));
        let [d, n, m] = [(); 3].map(|()| random(8));
        let word = match random(10) {
            // cmp a, #imm; mov a, #imm; add a, b, c
            0 => return 0xe350_0000 | a << 16 | random(3),
            1 => 0x03a0_0000 | a << 12 | random(256),
            2 => 0x0080_0000 | b << 16 | a << 12 | c,
            // vmov.f32 d, m; vmov.f32 d, #1.0; vadd.f32 d, n, m; vmov.f64
            3 => 0x0eb0_0a40 | single(d, 12, 22) | single(m, 0, 5),
            4 => 0x0eb7_0a00 | single(d, 12, 22),
            5 => 0x0e30_0a00 | single(d, 12, 22) | single(n, 16, 7) | single(m, 0, 5),
            6 => 0x0eb0_0b40 | (d / 2) << 12 | (m / 2),
            // vldr d, [sp, #n * 4]; vstr; str a, [sp, #n * 4]
            7 => 0x0d9d_0a00 | single(d, 12, 22) | n,
            8 => 0x0d8d_0a00 | single(d, 12, 22) | n,
            _ => 0x058d_0000 | a << 12 | (n * 4),
        };
        condition | word
    }

    /// What a function leaves for its caller is the same whether the code was lifted for a run,
    /// which rewrites nothing, or to be read.
    #[test]
    fn code_that_runs_under_conditions_returns_the_same() {
        use vlk_eval::eval::{Outcome, Setup, run};
        use vlk_ir::ir::{FunctionIr, Stmt};
        let mut state = 0x9e37_79b9_7f4a_7c15_u64;
        let mut random = |below: u32| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            ((state >> 32) % u64::from(below)) as u32
        };
        for _ in 0..4000 {
            let mut code: Vec<u32> = (0..3 + random(6))
                .map(|_| conditional(&mut random))
                .collect();
            code.push(0xe12f_ff1e);
            let bytes: Vec<u8> = code.iter().flat_map(|word| word.to_le_bytes()).collect();
            let size = bytes.len() as u64;
            let program = Program::new(Image::from_code(Isa::Arm32, 0, bytes));
            let run_as_is =
                crate::lift::lift_for_execution(&program, 0, size, &Default::default()).unwrap();
            let read = lifted(&code);
            let mut registers = vec![(13, 0x8000)];
            registers.extend((0..4).map(|register| (register, u64::from(random(3)))));
            for register in 64..68 {
                let [low, high] = [(); 2].map(|()| (1.0 + random(64) as f32).to_bits());
                registers.push((register, u64::from(high) << 32 | u64::from(low)));
            }
            let setup = Setup {
                registers: &registers,
                ..Setup::default()
            };
            for result in [0, 64, 65, 66, 67] {
                let outcome = |blocks: &[Block]| {
                    let mut blocks = blocks.to_vec();
                    let stmts = blocks.iter_mut().flat_map(|block| &mut block.stmts);
                    for stmt in stmts.filter(|stmt| matches!(stmt.kind, StmtKind::Ret { .. })) {
                        let bits = if result == 0 { 32 } else { 64 };
                        *stmt = Stmt::ret(Expr::reg(result, bits));
                    }
                    let convention = vlk_types::types::Convention::Aapcs32;
                    run(&FunctionIr::new(Isa::Arm32, convention, blocks), &setup)
                };
                let (expected, found) = (outcome(&run_as_is), outcome(&read));
                assert!(
                    matches!(expected, Outcome::Return { .. }),
                    "{expected:?} {code:#010x?}"
                );
                assert_eq!(expected, found, "register {result} of {code:#010x?}");
            }
        }
    }
}
