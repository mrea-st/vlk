mod decode;
mod disassembly;
mod execute;
mod float;
mod instruction;
mod literals;
mod media;
mod simd;
mod system;

pub use disassembly::disassembly;
pub(in crate::lift) use instruction::{
    Alu, Amount, Offset, Op as InstructionKind, Operand, Shift, length,
};
pub use instruction::{Instruction, decode as instruction};
pub use literals::literal_address;

use rustc_hash::FxHashSet;
use vlk_arch::arch::RegisterIndex;

use decode::Step;
pub(super) use decode::decode_known;
use execute::Place;
use instruction::Op;

use super::flags::{Flags, Test};
use super::{Decoded, Machine, Write};
use vlk_base::target::Isa;
use vlk_ir::ir::visit::partial_write;
use vlk_ir::ir::{BinOp, Block, Cond, Expr, ReturnInstruction, Stmt, StmtKind};
#[cfg(test)]
use vlk_loader::loader::ArmMode;
use vlk_loader::loader::Image;
use vlk_program::program::Program;
use vlk_types::types::CallKind;

/// Whether ARM code of this image at `addr` can be lifted.
pub(super) fn lifts(image: &Image, addr: u64, bytes: &[u8]) -> bool {
    let end = addr.checked_add(bytes.len() as u64);
    (image.byte_order() == Some(object::Endianness::Little) || image.arm_be8)
        && end.is_some_and(|end| end <= u64::from(u32::MAX) + 1)
}

pub(super) struct Lifter<'a> {
    program: &'a Program,
    image: &'a Image,
    out: super::Emitter,
    /// Whether the floating-point flags are those of the block's last
    /// comparison, whose operands are still at hand.
    float_compared: bool,
    /// Whether the block came here past the branch of the run of
    /// conditional instructions it is in.
    guarded: bool,
    /// The general registers that hold an address of the frame wherever the
    /// function gives them a value, each a bit.
    frames: u16,
}

impl<'a> Lifter<'a> {
    pub(super) fn new(program: &'a Program) -> Self {
        Self {
            program,
            image: program.image(),
            out: super::Emitter::default(),
            float_compared: false,
            guarded: false,
            frames: 0,
        }
    }
}

pub(super) fn low(value: Expr) -> Expr {
    Expr::bin(BinOp::And, value, Expr::number(0xffff_ffff))
}

fn signed_word(value: Expr) -> Expr {
    Expr::SignExtend {
        value: Box::new(value),
        width: 4,
    }
}

fn extend(value: Expr, width: u8, signed: bool, rotation: u8) -> Expr {
    let value = super::rotate(
        value,
        Expr::number(u64::from(rotation)),
        32,
        /* right */ true,
    );
    if signed {
        Expr::SignExtend {
            value: Box::new(value),
            width,
        }
    } else {
        Expr::bin(BinOp::And, value, Expr::number((1u64 << (width * 8)) - 1))
    }
}

fn divide(left: Expr, right: Expr, signed: bool) -> Expr {
    let operand = |value| {
        if signed {
            signed_word(value)
        } else {
            low(value)
        }
    };
    let right = operand(right);
    Expr::select(
        Cond::Eq,
        32,
        right.clone(),
        Expr::number(0),
        Expr::number(0),
        Expr::op(
            if signed { BinOp::DivS } else { BinOp::DivU },
            64,
            operand(left),
            right,
        ),
    )
}

/// The carry after `value` is shifted by the byte `amount`.
fn shifted_carry(value: Expr, shift: Shift, amount: &Expr, old: Option<Expr>) -> Option<Expr> {
    if shift == Shift::RotateExtend {
        return Some(Expr::bin(BinOp::And, value, Expr::number(1)));
    }
    let Expr::Const(amount, _) = amount else {
        let old = old?;
        let bit = |index: Expr| {
            Expr::bin(
                BinOp::And,
                Expr::bin(BinOp::Shr, value.clone(), index),
                Expr::number(1),
            )
        };
        let last = Expr::bin(BinOp::Sub, amount.clone(), Expr::number(1));
        let within = |then: Expr, beyond: Expr| {
            Expr::select(Cond::Ls, 8, amount.clone(), Expr::number(32), then, beyond)
        };
        let out = match shift {
            Shift::Left => within(
                bit(Expr::bin(BinOp::Sub, Expr::number(32), amount.clone())),
                Expr::number(0),
            ),
            Shift::Right => within(bit(last), Expr::number(0)),
            Shift::ArithmeticRight => within(bit(last), bit(Expr::number(31))),
            _ => bit(Expr::bin(BinOp::And, last, Expr::number(31))),
        };
        return Some(Expr::select(
            Cond::Eq,
            8,
            amount.clone(),
            Expr::number(0),
            old,
            out,
        ));
    };
    let index = match (shift, *amount) {
        (_, 0) => return old,
        (Shift::Left, 1..=32) => 32 - amount,
        (Shift::Right, 1..=32) | (Shift::ArithmeticRight, 1..=31) => amount - 1,
        (Shift::ArithmeticRight, _) => 31,
        (Shift::Rotate, _) => (amount - 1) & 31,
        _ => return Some(Expr::number(0)),
    };
    Some(Expr::bin(
        BinOp::And,
        Expr::bin(BinOp::Shr, value, Expr::number(index)),
        Expr::number(1),
    ))
}

/// `value`, a word, shifted by any byte `amount`; a rotation that brings in the
/// carry is not one of these.
fn shift_value(value: Expr, shift: Shift, amount: Expr) -> Expr {
    let value = if shift == Shift::ArithmeticRight {
        signed_word(value)
    } else {
        value
    };
    let op = match shift {
        Shift::Left => Some(BinOp::Shl),
        Shift::Right => Some(BinOp::Shr),
        Shift::ArithmeticRight => Some(BinOp::Sar),
        Shift::Rotate | Shift::RotateExtend => None,
    };
    match op {
        Some(op) => {
            let beyond = if shift == Shift::ArithmeticRight {
                Expr::op(BinOp::Sar, 64, value.clone(), Expr::number(31))
            } else {
                Expr::number(0)
            };
            if let Expr::Const(count, _) = amount {
                return if count >= 32 {
                    beyond
                } else {
                    Expr::op(op, 64, value, amount)
                };
            }
            Expr::select(
                Cond::Cs,
                8,
                amount.clone(),
                Expr::number(32),
                beyond,
                Expr::op(op, 64, value, amount),
            )
        }
        None => super::rotate(value, amount, 32, /* right */ true),
    }
}

impl Machine for Lifter<'_> {
    type Instruction = Step;

    fn out(&mut self) -> &mut super::Emitter {
        &mut self.out
    }
    fn branch_target(&self, instruction: &Step, _: u64) -> Option<u64> {
        match instruction {
            Step::Guard { target, .. } => Some(*target),
            Step::Execute {
                target,
                instruction:
                    Instruction {
                        op: Op::Branch { .. } | Op::BranchZero { .. },
                        ..
                    },
                ..
            } => *target,
            _ => None,
        }
    }
    fn step(&mut self, instruction: &Step, pc: u64) -> bool {
        self.step_instruction(instruction, pc)
    }

    fn written(&mut self, instruction: &Step) -> Option<Vec<RegisterIndex>> {
        let Step::Execute { instruction, .. } = instruction else {
            return None;
        };
        instruction.changed().map(registers)
    }

    fn sets_flags(&self, instruction: &Step) -> bool {
        matches!(instruction, Step::Execute { instruction, .. }
            if instruction.changes_flags() && !instruction.leaves())
    }

    fn used(&mut self, instruction: &Step) -> Option<Vec<RegisterIndex>> {
        let Step::Execute { instruction, .. } = instruction else {
            return None;
        };
        instruction.used().map(registers)
    }

    fn returned(&self, instruction: &Step) -> Option<ReturnInstruction> {
        let Step::Execute { instruction, .. } = instruction else {
            return None;
        };
        instruction.returns().then(|| ReturnInstruction {
            target: execute::return_target(&instruction.op),
            released: 0,
        })
    }

    fn origin(&self, instruction: &Step, pc: u64) -> u64 {
        match instruction {
            Step::Execute { pc, .. } => *pc,
            Step::Guard { .. } | Step::Undecodable => pc,
        }
    }

    fn prepare(&mut self, decoded: &[Decoded<Step>], _: &FxHashSet<u64>, _: &dyn Fn(u64) -> bool) {
        self.frames = frame_registers(decoded);
    }

    fn resolve_jumps(
        &self,
        program: &Program,
        blocks: &mut [Block],
        decoded: &[Decoded<Step>],
    ) -> Vec<u64> {
        literals::resolve_jumps(program, blocks, decoded)
    }

    fn finish(&self, blocks: &mut Vec<Block>) {
        for block in &mut *blocks {
            refuse_writing_jump(block);
        }
        float::join_moves(blocks);
        float::status_on_entry(blocks);
        system::flags_on_entry(blocks);
        system::refuse_replaced(blocks);
        let observed = vlk_ir::ir::temporaries::EXCLUSIVE_OBSERVED;
        super::exclusive_loops::recover(blocks, observed, self.image.isa);
        disassembly::refuse_unplaced_declarations(self.image, blocks);
    }

    fn enter_block(&mut self) {
        self.float_compared = false;
        self.guarded = false;
    }
}

/// The registers of a mask of the general ones.
fn registers(mask: u16) -> Vec<RegisterIndex> {
    (0..16)
        .filter(|register| mask >> register & 1 != 0)
        .collect()
}

impl Lifter<'_> {
    fn step_instruction(&mut self, instruction: &Step, at: u64) -> bool {
        match instruction {
            Step::Guard {
                condition,
                target,
                first,
            } => {
                if self.guarded && !first {
                    return false;
                }
                let test = self.out.test(*condition, Isa::Arm32);
                if let Some(branch) = test.branch(*condition, *target) {
                    self.out.stmts.push(branch);
                    return true;
                }
                false
            }
            Step::Execute {
                condition,
                guarded,
                instruction,
                pc,
                next,
                target,
            } => {
                let place = Place {
                    pc: *pc,
                    next: *next,
                    thumb: instruction.thumb,
                    target: *target,
                };
                let Some(condition) = condition.filter(|_| !guarded) else {
                    self.guarded = *guarded;
                    return self.run(instruction, place);
                };
                match self.out.test(condition, Isa::Arm32) {
                    Test::Never => false,
                    Test::Always => self.run(instruction, place),
                    _ => self.conditional(condition, instruction, place),
                }
            }
            Step::Undecodable => {
                self.out.stmts.push(super::undecodable(at));
                self.out.set_flags(None);
                self.float_compared = false;
                false
            }
        }
    }
}

impl Lifter<'_> {
    fn run(&mut self, instruction: &Instruction, place: Place) -> bool {
        let first = self.out.stmts.len();
        self.execute(instruction, place).unwrap_or_else(|| {
            // An effect that is only partly known is none.
            let pc = place.pc;
            self.out
                .give_up(first, format!("ARM {} at 0x{pc:x}", instruction.text(pc)));
            self.float_compared = false;
            false
        })
    }

    /// An instruction that runs only when `condition` holds under flags the
    /// block may not decide. When it only writes registers and the flags
    /// decide the condition, each write keeps the register's value unless the
    /// condition holds. Otherwise the block ends in a branch past the
    /// instruction, which runs in a block of its own.
    fn conditional(&mut self, condition: Cond, instruction: &Instruction, place: Place) -> bool {
        let Place { pc, next, .. } = place;
        let before = self.out.flags.pending.clone();
        let compared = self.float_compared;
        let touched = std::mem::take(&mut self.out.flags.touched);
        let first = self.out.stmts.len();
        self.out.conditional = true;
        let ended = self.run(instruction, place);
        self.out.conditional = false;
        let changed = self.out.flags.touched || self.out.flags.written;
        self.out.flags.touched = touched;
        if !ended
            && !changed
            && compared == self.float_compared
            && let Test::Compare(cond, width, lhs, rhs) = self.out.test(condition, Isa::Arm32)
            && select_writes(
                &mut self.out.stmts[first..],
                self.frames,
                (cond, width, &lhs, &rhs),
            )
        {
            let (before, chosen) = self.out.stmts.split_at_mut(first);
            for write in chosen.iter() {
                complete_choice(before, write, false);
            }
            return false;
        }
        let mut body = self.out.stmts.split_off(first);
        for stmt in &mut body {
            if !matches!(&mut stmt.kind, StmtKind::Assign { dest, .. }
                if vlk_ir::ir::is_temp(dest.index))
            {
                stmt.at = Some(pc);
            }
        }
        if !ended {
            body.push(Stmt::branch(next));
        }
        let after = std::mem::replace(&mut self.out.flags.pending, before);
        self.out.flags.written = false;
        self.out.extra.push((
            Block {
                start: pc + 1,
                stmts: body,
            },
            super::carry::Exit {
                flags: after.filter(|_| changed),
                touched: changed,
                ..Default::default()
            },
        ));
        let test = self.out.test(condition, Isa::Arm32).invert();
        if let Some(branch) = test.branch(condition.invert(), next) {
            self.out.stmts.push(branch);
        }
        true
    }
}

/// Refuses a jump out of the function by an instruction that also writes a register the
/// function has to keep, such as a load with writeback: the C of a tail call cannot
/// hand the new value on.
fn refuse_writing_jump(block: &mut Block) {
    let Some((
        Stmt {
            at,
            kind: StmtKind::BrIndirect { .. },
        },
        before,
    )) = block.stmts.split_last()
    else {
        return;
    };
    let writes = before.iter().rev().take_while(|stmt| stmt.at == *at).any(
        |stmt| matches!(&stmt.kind, StmtKind::Assign { dest, .. } if matches!(dest.index, 4..=11 | 13)),
    );
    if writes {
        block.stmts.pop();
        block.stmts.push(Stmt::unsupported(
            "ARM PC load with writeback requires a proven internal target",
        ));
        block.stmts.push(Stmt::trap());
    }
}

/// Of r7 and r11, those the function writes only with an address of its
/// frame, except where it brings back its caller's value from the stack.
fn frame_registers(decoded: &[Decoded<Step>]) -> u16 {
    let instructions = decoded.iter().filter_map(|step| match &step.instruction {
        Step::Execute { instruction, .. } => Some(instruction),
        _ => None,
    });
    let (mut set, mut other) = (0, 0);
    for instruction in instructions {
        let written = instruction.written();
        match instruction.sets_frame() {
            Some(true) => set |= written,
            Some(false) => {}
            None => other |= written,
        }
    }
    set & !other & (1 << 7 | 1 << 11)
}

/// Rewrites the statements of an instruction that runs only when `cond`
/// holds between `lhs` and `rhs` so that it writes each register's own value
/// when it does not; false, leaving them, unless they only write registers
/// without reading memory and the condition reads none of those registers.
/// The pending flags' copies of operands the instruction overwrites move
/// first, since the flags read them whether or not it runs.
fn select_writes(
    stmts: &mut [Stmt],
    frames: u16,
    (cond, width, lhs, rhs): (Cond, u8, &Expr, &Expr),
) -> bool {
    let scratch = |index: RegisterIndex| {
        index == vlk_ir::ir::EXCHANGE || vlk_ir::ir::FLAG_OPERANDS.contains(&index)
    };
    let mut read = FxHashSet::default();
    vlk_ir::ir::visit::collect_reads(lhs, &mut read);
    vlk_ir::ir::visit::collect_reads(rhs, &mut read);
    for stmt in stmts.iter() {
        let StmtKind::Assign { dest, value, .. } = &stmt.kind else {
            return false;
        };
        let copy = vlk_ir::ir::FLAG_OPERANDS.contains(&dest.index);
        if (read.contains(&dest.index) && !copy)
            || vlk_ir::ir::visit::reads_memory(value)
            || vlk_ir::ir::visit::faults(value)
            || !(scratch(dest.index) || (!vlk_ir::ir::is_temp(dest.index) && dest.index != 13))
        {
            return false;
        }
    }
    let copies = |stmt: &Stmt| matches!(&stmt.kind, StmtKind::Assign { dest, .. } if vlk_ir::ir::FLAG_OPERANDS.contains(&dest.index));
    // A stable sort by key keeps the order within copies and within the rest.
    stmts.sort_by_key(|stmt| !copies(stmt));
    for stmt in stmts.iter_mut() {
        if let StmtKind::Assign { dest, value, .. } = &mut stmt.kind
            && !scratch(dest.index)
        {
            let written = std::mem::replace(value, Expr::number(0));
            // Core registers hold 32-bit values, except frame addresses.
            let kept = if dest.index < 16 && frames >> dest.index & 1 == 0 {
                32
            } else {
                dest.width
            };
            let kept = Expr::reg(dest.index, kept);
            let choose = |then, els| Expr::select(cond, width, lhs.clone(), rhs.clone(), then, els);
            // A write of one single leaves the other of its register alone in either case.
            *value = match partial_write(&written, dest.index) {
                Some((mask @ (0xffff_ffff | 0xffff_ffff_0000_0000), single)) => {
                    let shift = Expr::number(if mask == 0xffff_ffff { 32 } else { 0 });
                    let down = |value| Expr::bin(BinOp::Shr, value, shift.clone());
                    let chosen = choose(down(single.clone()), low(down(kept.clone())));
                    Expr::bin(
                        BinOp::Or,
                        Expr::bin(BinOp::And, kept, Expr::number(mask)),
                        Expr::bin(BinOp::Shl, chosen, shift),
                    )
                }
                _ => choose(written, kept),
            };
        }
    }
    true
}

/// Has the first of two opposite conditional writes of a register run in either case, once
/// [`super::choices::forget_unchosen`] has looked for the reads of what the register held.
pub(super) fn complete_choices(blocks: &mut [Block]) {
    for block in blocks {
        for position in 1..block.stmts.len() {
            let (before, rest) = block.stmts.split_at_mut(position);
            complete_choice(before, &rest[0], true);
        }
    }
}

/// Where `write` keeps the value of a register unless a condition holds, and the last write
/// of the register in `before` was made where the opposite one holds, has that one write in
/// either case: `write` replaces what it leaves wherever it did not run. The two then keep
/// nothing of what the register held. Nothing between them may change what decides. A first
/// write of what it makes of the register reads that in either case then, so it is left to
/// [`complete_choices`] unless `reading`.
fn complete_choice(before: &mut [Stmt], write: &Stmt, reading: bool) {
    let chosen = |stmt: &Stmt| match &stmt.kind {
        StmtKind::Assign { dest, value } => {
            super::choices::keeping(value, dest.index).map(|select| (dest.index, select.clone()))
        }
        _ => None,
    };
    let Some((register, write)) = chosen(write) else {
        return;
    };
    let reads = |lhs: &Expr, rhs: &Expr| {
        let mut read = FxHashSet::default();
        vlk_ir::ir::visit::collect_reads(lhs, &mut read);
        vlk_ir::ir::visit::collect_reads(rhs, &mut read);
        read
    };
    let (mut lhs, mut rhs) = (write.lhs.clone(), write.rhs.clone());
    let mut compared = reads(&lhs, &rhs);
    if compared.contains(&register) || vlk_ir::ir::visit::reads_register(&write.then, register) {
        return;
    }
    for stmt in before.iter_mut().rev() {
        if let Some((other, first)) = chosen(stmt)
            && other == register
        {
            if first.cond == write.cond.invert()
                && first.els == write.els
                && (reading || !vlk_ir::ir::visit::reads_register(&first.then, register))
                && (first.width, &first.lhs, &first.rhs) == (write.width, &lhs, &rhs)
                && let StmtKind::Assign { value, .. } = &mut stmt.kind
            {
                super::choices::take_first(value);
            }
            return;
        }
        // Before the flags took a copy of an operand, they read the operand itself.
        if let StmtKind::Assign { dest, value } = &stmt.kind
            && vlk_ir::ir::FLAG_OPERANDS.contains(&dest.index)
            && compared.contains(&dest.index)
            && !vlk_ir::ir::visit::reads_register(value, register)
        {
            let copied = [(dest.index, value.clone())];
            lhs = vlk_ir::ir::visit::substitute_values(lhs, &copied);
            rhs = vlk_ir::ir::visit::substitute_values(rhs, &copied);
            compared = reads(&lhs, &rhs);
            continue;
        }
        if !matches!(stmt.kind, StmtKind::Assign { .. } | StmtKind::Store { .. })
            || vlk_ir::ir::visit::statement_reads_register(stmt, register)
            || vlk_ir::ir::visit::statement_writes_register(stmt, register)
            || (compared.iter())
                .any(|read| vlk_ir::ir::visit::statement_writes_register(stmt, *read))
        {
            return;
        }
    }
}

#[cfg(test)]
mod smt_tests;

#[cfg(test)]
mod tests;
