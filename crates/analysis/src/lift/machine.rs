use rustc_hash::FxHashSet;

use vlk_base::target::Isa;
use vlk_ir::ir::visit::{collect_reads, reads_memory};
use vlk_ir::ir::{Block, Expr, FLAG_OPERANDS, RegRef, Stmt};

use super::{carry, constants, flags};

pub(super) struct Decoded<I> {
    pub(super) pc: u64,
    pub(super) next: u64,
    pub(super) instruction: I,
}

pub(super) trait Machine {
    type Instruction;

    fn branch_target(&self, instruction: &Self::Instruction, pc: u64) -> Option<u64>;
    /// Appends the instruction's statements and reports whether it ends the block.
    fn step(&mut self, instruction: &Self::Instruction, pc: u64) -> bool;
    fn out(&mut self) -> &mut Emitter;
    fn origin(&self, _: &Self::Instruction, pc: u64) -> u64 {
        pc
    }
    /// The registers the instruction may write, for a statement that
    /// leaves it unsupported without saying which.
    fn written(&mut self, _: &Self::Instruction) -> Option<Vec<u16>> {
        None
    }
    fn sets_flags(&self, _: &Self::Instruction) -> bool {
        false
    }
    /// Whether the instruction only reads the flags, so that leaving it
    /// unsupported leaves them as they were.
    fn reads_flags(&self, _: &Self::Instruction) -> bool {
        false
    }
    /// A block begins: what the lifter remembers of the instructions before
    /// it no longer holds.
    fn enter_block(&mut self) {}
    /// Looks at all of the function's instructions before the first is lifted.
    /// `returns` tells whether the function at an address returns.
    fn prepare(
        &mut self,
        _: &[Decoded<Self::Instruction>],
        _extra_targets: &FxHashSet<u64>,
        _returns: &dyn Fn(u64) -> bool,
    ) {
    }
    /// Looks at all of the function's blocks once they are lifted for analysis.
    fn finish(&self, _: &mut Vec<Block>) {}
    fn rules(&self) -> constants::Rules {
        constants::Rules::default()
    }
    /// Blocks an instruction adds after the one it ends, with how each leaves
    /// the flags: an x86 `rep` string instruction's body, or the body of an
    /// instruction run only under a condition.
    fn take_extra_blocks(&mut self) -> Vec<(Block, carry::Exit)> {
        Vec::new()
    }
}

pub(super) enum Write<'a> {
    /// A register and, when the register then holds exactly it, the value it receives.
    Register(u16, Option<&'a Expr>),
    Memory,
}

#[derive(Default)]
pub(super) struct Emitter {
    pub(super) stmts: Vec<Stmt>,
    pub(super) flags: flags::State,
    /// Whether the instruction being lifted runs only under a condition, so
    /// that a register it writes need not hold the value it computes.
    pub(super) conditional: bool,
}

impl Emitter {
    #[cfg(test)]
    pub(super) fn pending(flags: Option<flags::Flags>) -> Self {
        Self {
            stmts: Vec::new(),
            flags: flags::State {
                pending: flags,
                touched: false,
                written: false,
            },
            conditional: false,
        }
    }

    pub(super) fn set_flags(&mut self, flags: Option<flags::Flags>) {
        self.flags.pending = flags;
        self.flags.written = true;
    }

    /// Says in `note` that the instruction whose statements begin at `from` is not
    /// lifted, and takes back what its handler had done before it gave up.
    pub(super) fn give_up(&mut self, from: usize, note: String) {
        if self.stmts.len() > from || self.flags.written {
            self.stmts.truncate(from);
            // The flags may name registers those statements kept them in.
            self.set_flags(None);
        }
        self.stmts.push(Stmt::unsupported(note));
    }

    pub(super) fn store(&mut self, addr: Expr, value: Expr, width: u8) {
        self.preserve(Write::Memory);
        self.stmts.push(Stmt::store(addr, value, width));
    }

    /// `cond` under the pending flags; flags set in another block are
    /// unknown.
    pub(super) fn test(&self, cond: vlk_ir::ir::Cond, isa: Isa) -> flags::Test {
        self.flags
            .pending
            .as_ref()
            .map_or(flags::Test::Unknown, |flags| flags.test(cond, isa))
    }

    pub(super) fn hold(&mut self, value: Expr) -> Expr {
        self.preserve(Write::Register(vlk_ir::ir::EXCHANGE, None));
        self.stmts.push(Stmt::assign(
            RegRef {
                index: vlk_ir::ir::EXCHANGE,
                width: 64,
            },
            value,
        ));
        Expr::reg(vlk_ir::ir::EXCHANGE, 64)
    }

    /// Before a write, keeps the pending compare testing the values its flags were set from:
    /// an operand overwritten is recovered from the result or moved into a register of its own.
    pub(super) fn preserve(&mut self, write: Write<'_>) {
        let Some(flags) = &mut self.flags.pending else {
            return;
        };
        let clobbered = |expr: &Expr| match write {
            Write::Register(index, _) => {
                let mut reads = FxHashSet::default();
                collect_reads(expr, &mut reads);
                reads.contains(&index)
            }
            Write::Memory => reads_memory(expr),
        };
        for (slot, operand) in FLAG_OPERANDS.into_iter().zip(flags.operands_mut()) {
            if !clobbered(operand) {
                continue;
            }
            let width = match vlk_ir::ir::semantics::width(operand) {
                0 => 64,
                bits => bits as u8,
            };
            if let Write::Register(index, Some(value)) = write
                && !self.conditional
            {
                if operand == value {
                    *operand = Expr::reg(index, width);
                    continue;
                }
                if let Some(recovered) = recover_operand(operand, value, index, width) {
                    *operand = recovered;
                    continue;
                }
            }
            self.stmts.push(Stmt::assign(
                RegRef {
                    index: slot,
                    width: 64,
                },
                operand.clone(),
            ));
            *operand = Expr::reg(slot, width);
        }
    }
}

/// `a` from the register that receives `a - b`, `a + b` or `0 - a`, when
/// `b` does not read that register.
pub(super) fn recover_operand(operand: &Expr, value: &Expr, index: u16, width: u8) -> Option<Expr> {
    let Expr::Bin { op, lhs, rhs } = value else {
        return None;
    };
    if *op == vlk_ir::ir::BinOp::Sub && matches!(lhs.as_ref(), Expr::Const(0)) && **rhs == *operand
    {
        return Some(Expr::bin(
            vlk_ir::ir::BinOp::Sub,
            Expr::constant(0),
            Expr::reg(index, width),
        ));
    }
    let inverse = match op {
        vlk_ir::ir::BinOp::Sub => vlk_ir::ir::BinOp::Add,
        vlk_ir::ir::BinOp::Add => vlk_ir::ir::BinOp::Sub,
        _ => return None,
    };
    let mut reads = FxHashSet::default();
    collect_reads(rhs, &mut reads);
    (**lhs == *operand && !reads.contains(&index))
        .then(|| Expr::bin(inverse, Expr::reg(index, width), rhs.as_ref().clone()))
}
