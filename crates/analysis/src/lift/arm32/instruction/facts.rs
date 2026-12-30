//! What an instruction does to the registers and the flags, for those who
//! only need to know that.

use super::{
    Address, Alu, Amount, Coprocessor, Index, Instruction, LR, Offset, Op, Operand, PC, SP, Shift,
    Special, float, media,
};

impl Operand {
    fn reads(self) -> [Option<u8>; 2] {
        match self {
            Self::Immediate { .. } => [None, None],
            Self::Register {
                register, amount, ..
            } => [
                Some(register),
                match amount {
                    Amount::Register(count) => Some(count),
                    Amount::Constant(_) => None,
                },
            ],
        }
    }
}

impl Address {
    fn reads(self) -> [Option<u8>; 2] {
        [
            Some(self.base),
            match self.offset {
                Offset::Register { register, .. } => Some(register),
                Offset::Immediate(_) => None,
            },
        ]
    }

    fn writes(self) -> u16 {
        u16::from(self.writes_back()) << self.base
    }
}

impl Instruction {
    /// The general registers the instruction writes, each a bit. A call
    /// writes the link register only: what its callee leaves is not counted.
    pub fn written(&self) -> u16 {
        let one = |register: u8| 1u16 << register;
        match self.op {
            Op::Alu { d, .. } => d.map_or(0, one),
            Op::Move { d, .. }
            | Op::MoveHalf { d, .. }
            | Op::ProgramAddress { d, .. }
            | Op::Multiply { d, .. }
            | Op::HighMultiply { d, .. }
            | Op::Divide { d, .. }
            | Op::Extend { d, .. }
            | Op::ExtendPair { d, .. }
            | Op::Extract { d, .. }
            | Op::Insert { d, .. }
            | Op::Pack { d, .. }
            | Op::Reverse { d, .. }
            | Op::CountLeadingZeros { d, .. }
            | Op::Checksum { d, .. }
            | Op::Swap { d, .. }
            | Op::ReadSpecial { d, .. } => one(d),
            Op::MultiplyLong { low, high, .. } => one(low) | one(high),
            Op::Transfer {
                load, t, address, ..
            } => address.writes() | if load { one(t) } else { 0 },
            Op::TransferPair {
                load,
                t,
                t2,
                address,
            } => address.writes() | if load { one(t) | one(t2) } else { 0 },
            Op::TransferMultiple {
                load,
                n,
                list,
                writeback,
                ..
            } => u16::from(writeback) << n | if load { list } else { 0 },
            Op::Synchronize {
                load,
                status,
                t,
                t2,
                ..
            } => status.map_or(0, one) | if load { one(t) | t2.map_or(0, one) } else { 0 },
            Op::Call { .. } | Op::CallRegister { .. } => one(14) | one(PC),
            Op::Branch { .. }
            | Op::BranchZero { .. }
            | Op::BranchRegister { .. }
            | Op::BranchJazelle { .. }
            | Op::BranchTable { .. }
            | Op::ExceptionReturn { .. } => one(PC),
            Op::ReturnFromException { n, writeback, .. } => one(PC) | u16::from(writeback) << n,
            Op::StoreReturnState { writeback, .. } => u16::from(writeback) << SP,
            Op::Coprocessor { operation, .. } => match operation {
                Coprocessor::Transfer { load: true, t, .. } if t != PC => one(t),
                Coprocessor::TransferPair {
                    load: true, t, t2, ..
                } => one(t) | one(t2),
                Coprocessor::Memory { address, .. } => address.writes(),
                _ => 0,
            },
            Op::Media(operation) => operation.written(),
            Op::Float(operation) => operation.written(),
            Op::Simd(operation) => operation.written(),
            Op::IfThen { .. }
            | Op::Hint(_)
            | Op::Preload { .. }
            | Op::Barrier { .. }
            | Op::ClearExclusive
            | Op::Breakpoint(_)
            | Op::Undefined(_)
            | Op::SupervisorCall(_)
            | Op::HypervisorCall(_)
            | Op::MonitorCall(_)
            | Op::SetEndian { .. }
            | Op::ChangeState { .. }
            | Op::WriteSpecial { .. } => 0,
        }
    }

    /// All registers that are others after an instruction the lifter leaves out, each a bit,
    /// where only general ones may be. That is not known of a call into the system or a
    /// monitor, nor of the coprocessors 10 and 11, which hold the floating-point registers.
    pub fn changed(&self) -> Option<u16> {
        // What each processor mode has of its own.
        let banked = 0x7f00;
        Some(match self.op {
            Op::WriteSpecial { to, .. } => match to {
                Special::Status {
                    saved: false,
                    fields,
                } if fields & 1 != 0 => banked,
                // MSP, PSP and CONTROL, which says which of the two is the stack pointer.
                Special::System {
                    number: 8 | 9 | 20, ..
                } => 1 << SP,
                _ => 0,
            },
            Op::ChangeState { mode: Some(_), .. } => banked,
            Op::SupervisorCall(_)
            | Op::HypervisorCall(_)
            | Op::MonitorCall(_)
            | Op::Coprocessor {
                number: 10 | 11, ..
            }
            | Op::Float(_)
            | Op::Simd(_) => return None,
            _ if self.leaves() => return None,
            _ => self.written(),
        })
    }

    /// The general registers whose values an instruction the lifter leaves out may use, each
    /// a bit, where that is known.
    pub fn used(&self) -> Option<u16> {
        let of = |registers: &[Option<u8>]| {
            let registers = registers.iter().flatten();
            registers.fold(0, |mask, register| mask | 1u16 << register)
        };
        Some(match self.op {
            Op::ReadSpecial { .. }
            | Op::ChangeState { .. }
            | Op::SetEndian { .. }
            | Op::ClearExclusive => 0,
            Op::WriteSpecial { source, .. } => match source {
                media::Status::Register(n) => of(&[Some(n)]),
                media::Status::Immediate(_) => 0,
            },
            Op::Synchronize { load, t, t2, n, .. } => {
                of(&[Some(n)]) | if load { 0 } else { of(&[Some(t), t2]) }
            }
            Op::Swap { m, n, .. } | Op::Checksum { m, n, .. } => of(&[Some(m), Some(n)]),
            Op::TransferMultiple { load, n, list, .. } => {
                of(&[Some(n)]) | if load { 0 } else { list }
            }
            Op::Coprocessor { operation, .. } => match operation {
                Coprocessor::Transfer { load: false, t, .. } => of(&[Some(t)]),
                Coprocessor::TransferPair {
                    load: false, t, t2, ..
                } => of(&[Some(t), Some(t2)]),
                Coprocessor::Memory { address, .. } => of(&address.reads()),
                _ => 0,
            },
            _ => return None,
        })
    }

    /// Whether what the instruction writes is an address a constant away from
    /// the stack pointer, or, when false, words from the stack. None for
    /// anything else.
    pub fn sets_frame(&self) -> Option<bool> {
        match self.op {
            Op::Alu {
                op: Alu::Add | Alu::Subtract,
                n: SP,
                operand: Operand::Immediate { .. },
                ..
            } => Some(true),
            Op::Move {
                inverted: false,
                operand:
                    Operand::Register {
                        register: SP,
                        shift: Shift::Left,
                        amount: Amount::Constant(0),
                    },
                ..
            } => Some(true),
            Op::Transfer {
                load: true,
                address: Address { base: SP, .. },
                ..
            }
            | Op::TransferPair {
                load: true,
                address: Address { base: SP, .. },
                ..
            }
            | Op::TransferMultiple {
                load: true, n: SP, ..
            } => Some(false),
            _ => None,
        }
    }

    /// Whether the instruction uses its own address, other than to go on
    /// from it: a branch by an offset, or the program counter as an operand.
    pub fn uses_counter(&self) -> bool {
        let any = |registers: &[Option<u8>]| registers.contains(&Some(PC));
        match self.op {
            Op::Alu { n, operand, .. } => n == PC || any(&operand.reads()),
            Op::Move { operand, .. } => any(&operand.reads()),
            Op::ProgramAddress { .. }
            | Op::Branch { .. }
            | Op::Call { .. }
            | Op::BranchZero { .. } => true,
            Op::Transfer {
                load, t, address, ..
            } => any(&address.reads()) || (!load && t == PC),
            Op::TransferPair { address, .. } | Op::Preload { address, .. } => any(&address.reads()),
            Op::TransferMultiple { load, list, .. } => !load && list >> PC != 0,
            Op::BranchRegister { m } => m == PC,
            // The table follows the instruction when it is the base.
            Op::BranchTable { .. } => true,
            Op::Coprocessor {
                operation: Coprocessor::Memory { address, .. },
                ..
            } => any(&address.reads()),
            Op::Float(operation) => operation.base() == Some(PC),
            Op::Simd(operation) => operation.base() == Some(PC),
            // The others do not decode with it as an operand.
            Op::MoveHalf { .. }
            | Op::Multiply { .. }
            | Op::MultiplyLong { .. }
            | Op::HighMultiply { .. }
            | Op::Divide { .. }
            | Op::Extend { .. }
            | Op::ExtendPair { .. }
            | Op::Extract { .. }
            | Op::Insert { .. }
            | Op::Pack { .. }
            | Op::Reverse { .. }
            | Op::CountLeadingZeros { .. }
            | Op::Checksum { .. }
            | Op::Synchronize { .. }
            | Op::Swap { .. }
            | Op::BranchJazelle { .. }
            | Op::CallRegister { .. }
            | Op::IfThen { .. }
            | Op::Hint(_)
            | Op::Barrier { .. }
            | Op::ClearExclusive
            | Op::Breakpoint(_)
            | Op::Undefined(_)
            | Op::SupervisorCall(_)
            | Op::HypervisorCall(_)
            | Op::MonitorCall(_)
            | Op::ExceptionReturn { .. }
            | Op::ReturnFromException { .. }
            | Op::StoreReturnState { .. }
            | Op::SetEndian { .. }
            | Op::ChangeState { .. }
            | Op::ReadSpecial { .. }
            | Op::WriteSpecial { .. }
            | Op::Coprocessor { .. }
            | Op::Media(_) => false,
        }
    }

    /// Whether the condition flags after the instruction may be others than
    /// before it.
    pub fn changes_flags(&self) -> bool {
        match self.op {
            Op::Alu { flags, .. }
            | Op::Move { flags, .. }
            | Op::Multiply { flags, .. }
            | Op::MultiplyLong { flags, .. } => flags,
            Op::Media(media::Instruction::WriteStatus { flags, .. }) => flags,
            Op::Float(float::Instruction::ReadFlags)
            | Op::Call { .. }
            | Op::CallRegister { .. }
            | Op::SupervisorCall(_)
            | Op::HypervisorCall(_)
            | Op::MonitorCall(_) => true,
            Op::WriteSpecial { to, .. } => match to {
                Special::Status { saved, fields } => !saved && fields & 8 != 0,
                Special::System { number, .. } => number <= 3,
                Special::Banked { .. } => false,
            },
            // MRC to the flags.
            Op::Coprocessor {
                operation: Coprocessor::Transfer { load, t, .. },
                ..
            } => load && t == PC,
            _ => false,
        }
    }

    /// Whether the instruction may go elsewhere than to the next.
    pub fn leaves(&self) -> bool {
        self.written() >> PC != 0
            || matches!(
                self.op,
                Op::Breakpoint(_)
                    | Op::Undefined(_)
                    | Op::SupervisorCall(_)
                    | Op::HypervisorCall(_)
                    | Op::MonitorCall(_)
            )
    }

    /// Whether the instruction reads or writes memory.
    pub fn accesses_memory(&self) -> bool {
        match self.op {
            Op::Transfer { .. }
            | Op::TransferPair { .. }
            | Op::TransferMultiple { .. }
            | Op::Synchronize { .. }
            | Op::Swap { .. }
            | Op::ReturnFromException { .. }
            | Op::StoreReturnState { .. }
            | Op::Coprocessor {
                operation: Coprocessor::Memory { .. },
                ..
            } => true,
            Op::Float(operation) => operation.base().is_some(),
            Op::Simd(operation) => operation.base().is_some(),
            _ => false,
        }
    }

    /// Whether the instruction is a direct call.
    pub fn calls(&self) -> bool {
        matches!(self.op, Op::Call { .. })
    }

    /// Whether the instruction goes on in the other instruction set at a
    /// direct target.
    pub fn exchanges(&self) -> bool {
        matches!(self.op, Op::Call { exchange: true, .. })
    }

    /// Whether the code after the instruction runs only when something else
    /// goes there.
    pub fn ends(&self) -> bool {
        self.condition.is_none()
            && self.written() >> PC != 0
            && !matches!(
                self.op,
                Op::Call { .. } | Op::CallRegister { .. } | Op::BranchZero { .. }
            )
    }

    /// Whether the instruction goes back to the caller where it runs: through the link
    /// register, or through a word that comes off the stack, by a load that moves the
    /// stack pointer past it or that brings the stack pointer back too.
    pub fn returns(&self) -> bool {
        match self.op {
            Op::BranchRegister { m: LR }
            | Op::Move {
                inverted: false,
                d: PC,
                operand:
                    Operand::Register {
                        register: LR,
                        shift: Shift::Left,
                        amount: Amount::Constant(0),
                    },
                flags: false,
            } => true,
            Op::Transfer {
                load: true,
                t: PC,
                address,
                ..
            } => address.base == SP && address.index == Index::Post,
            Op::TransferMultiple {
                load: true,
                n,
                list,
                user: false,
                ..
            } => list >> PC != 0 && (n == SP || list >> SP & 1 != 0),
            _ => false,
        }
    }

    /// What the instruction adds to the register, when it is a constant and
    /// all that the register gets.
    pub(in crate::lift) fn adds_to(&self, register: u8) -> Option<i64> {
        let moved = |address: Address| match address.offset {
            Offset::Immediate(value) if address.writes_back() && address.base == register => {
                let value = i64::from(value);
                Some(if address.add { value } else { -value })
            }
            _ => None,
        };
        match self.op {
            Op::Alu {
                op: op @ (Alu::Add | Alu::Subtract),
                d: Some(d),
                n,
                operand: Operand::Immediate { value, .. },
                ..
            } if d == register && n == register => {
                let value = i64::from(value);
                Some(if op == Alu::Add { value } else { -value })
            }
            Op::Transfer { address, .. } | Op::TransferPair { address, .. } => moved(address),
            Op::TransferMultiple {
                n,
                list,
                direction,
                writeback: true,
                ..
            } if n == register => {
                let bytes = i64::from(list.count_ones()) * 4;
                Some(if direction.up { bytes } else { -bytes })
            }
            Op::Float(float::Instruction::Multiple {
                first,
                count,
                base,
                down,
                writeback: true,
                spare,
                ..
            }) if base == register => {
                let bytes = float::transferred(first, count, spare);
                Some(if down { -bytes } else { bytes })
            }
            _ => None,
        }
    }

    /// The base register, the offset from it and the number of bytes that a
    /// load with a constant offset reads.
    pub(in crate::lift) fn loads(&self) -> Option<(u8, i64, u64)> {
        match self.op {
            Op::Transfer {
                load: true,
                width,
                address,
                ..
            } => Some((address.base, address.constant()?.into(), width.into())),
            Op::TransferPair {
                load: true,
                address,
                ..
            } => Some((address.base, address.constant()?.into(), 8)),
            Op::Float(float::Instruction::Transfer {
                register,
                base,
                offset,
                load: true,
            }) => Some((base, offset, register.bytes().into())),
            _ => None,
        }
    }

    /// The address of the word that a load at `pc` reads from beside the
    /// code.
    pub fn literal_word(&self, pc: u64) -> Option<u64> {
        match self.op {
            Op::Transfer {
                load: true,
                width: 4,
                ..
            } => self.relative_address(pc),
            _ => None,
        }
    }

    /// The addresses of all whole words that a load at `pc` reads from beside the code, into
    /// whatever registers.
    pub fn words_beside(&self, pc: u64) -> impl Iterator<Item = u64> + use<> {
        let bytes = match self.loads() {
            Some((PC, _, bytes)) => bytes,
            _ => 0,
        };
        let start = self.relative_address(pc);
        start
            .into_iter()
            .flat_map(move |start| (start..start + bytes / 4 * 4).step_by(4))
    }

    /// Where a direct branch or call at `pc` goes.
    pub fn target(&self, pc: u64) -> Option<u64> {
        let (offset, exchange) = match self.op {
            Op::Branch { offset } | Op::BranchZero { offset, .. } => (offset, false),
            Op::Call { offset, exchange } => (offset, exchange),
            _ => return None,
        };
        let counter = (pc as u32).wrapping_add(if self.thumb { 4 } else { 8 });
        // BLX of T32 goes to A32 code, at a multiple of four.
        let counter = if exchange && self.thumb {
            counter & !3
        } else {
            counter
        };
        Some(u64::from(counter.wrapping_add_signed(offset)))
    }

    /// The address that the instruction at `pc` computes, or loads from,
    /// with an immediate offset from the program counter.
    pub fn relative_address(&self, pc: u64) -> Option<u64> {
        let counter = (pc as u32).wrapping_add(if self.thumb { 4 } else { 8 }) & !3;
        let offset = match self.op {
            Op::ProgramAddress { offset, .. } => offset,
            Op::Transfer { address, .. } | Op::TransferPair { address, .. }
                if address.base == PC =>
            {
                address.constant()?
            }
            Op::Float(float::Instruction::Transfer {
                base: PC, offset, ..
            }) => offset as i32,
            _ => return None,
        };
        Some(u64::from(counter.wrapping_add_signed(offset)))
    }
}

impl Address {
    /// The offset of the location from the base, when it is a constant.
    pub(super) fn constant(self) -> Option<i32> {
        match (self.index, self.offset) {
            (Index::Post, _) => Some(0),
            (_, Offset::Immediate(value)) if self.add => Some(i32::from(value)),
            (_, Offset::Immediate(value)) => Some(-i32::from(value)),
            _ => None,
        }
    }
}
