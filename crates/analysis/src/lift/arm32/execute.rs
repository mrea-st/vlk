//! What each instruction does, in IR.

use super::instruction::{
    Accumulate, Address, Alu, Amount, Barrier, Coprocessor, Index, Instruction, Offset, Op,
    Operand, Reversal, Shift,
};
use super::{
    BinOp, CallKind, Cond, Expr, Flags, FxHashSet, Isa, Lifter, Stmt, StmtKind, Write, divide,
    extend, low, shift_value, shifted_carry, signed_word,
};
use crate::lift::constant_data::fixed_load;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::{MachineInstruction, RegRef};

const WORD: u64 = 0xffff_ffff;
/// The number of the T32 breakpoint that calls the host of the program, which M-profile
/// processors have for it.
const SEMIHOST: u16 = 0xab;

/// Where the instruction is and where it may go.
#[derive(Clone, Copy)]
pub(super) struct Place {
    pub(super) pc: u64,
    pub(super) next: u64,
    pub(super) thumb: bool,
    pub(super) target: Option<u64>,
}

impl Place {
    /// The program counter as an instruction reads it.
    fn counter(self) -> u32 {
        (self.pc as u32).wrapping_add(if self.thumb { 4 } else { 8 })
    }

    fn link(self) -> Expr {
        Expr::address(self.next | u64::from(self.thumb))
    }
}

fn sum(left: Expr, right: Expr) -> Expr {
    Expr::bin(BinOp::Add, left, right)
}

/// Where the return `op` goes back to, once it has moved its base; none where it loads the
/// base or moves it by a register.
pub(super) fn return_target(op: &Op) -> Option<Expr> {
    let word = |base: u8, offset: i64| Expr::Load {
        addr: Box::new(low(sum(
            Expr::reg(RegisterIndex::from(base), 32),
            Expr::number(offset as u64),
        ))),
        width: 4,
        signed: false,
    };
    match *op {
        Op::Transfer { address, .. } => {
            let Offset::Immediate(offset) = address.offset else {
                return None;
            };
            let moved = i64::from(offset);
            Some(word(address.base, if address.add { -moved } else { moved }))
        }
        Op::TransferMultiple {
            n,
            list,
            direction,
            writeback,
            ..
        } => {
            let bytes = i64::from(list.count_ones()) * 4;
            // The program counter is the last word of the list.
            let slot = direction.first(bytes) + bytes - 4;
            let moved = match (writeback, direction.up) {
                (false, _) => 0,
                (true, true) => bytes,
                (true, false) => -bytes,
            };
            (list >> n & 1 == 0).then(|| word(n, slot - moved))
        }
        _ => Some(Expr::reg(14, 32)),
    }
}

impl Lifter<'_> {
    /// Whether the register holds an address of the frame, which stack
    /// analysis follows only through whole registers.
    fn frame(&self, register: u8) -> bool {
        register == 13 || self.frames >> register & 1 != 0
    }

    pub(super) fn read(&self, register: u8, place: Place) -> Expr {
        if register == 15 {
            Expr::address(u64::from(place.counter()))
        } else {
            Expr::reg(
                RegisterIndex::from(register),
                if self.frame(register) { 64 } else { 32 },
            )
        }
    }

    pub(super) fn assign(&mut self, register: u8, value: Expr) {
        let value = if self.frame(register) {
            value
        } else {
            low(value)
        };
        self.out.assign(RegisterIndex::from(register), value);
    }

    /// A flag of the pending ones as 0 or 1, for flags that keep it.
    fn flag(&self, condition: Cond) -> Option<Expr> {
        let flags = self.out.flags.pending.as_ref()?;
        flags
            .test(condition, Isa::Arm32)
            .select(Expr::number(1), Expr::number(0))
    }

    /// The carry flag, for an instruction that cannot do without it.
    fn needed_carry(&self) -> Option<Expr> {
        self.out
            .test(Cond::Cs, Isa::Arm32)
            .select(Expr::number(1), Expr::number(0))
    }

    fn operand(&mut self, operand: Operand, place: Place) -> Option<Expr> {
        match operand {
            Operand::Immediate { value, .. } => Some(Expr::number(u64::from(value))),
            Operand::Register {
                register,
                shift,
                amount,
            } => {
                let value = self.read(register, place);
                self.shifted(value, shift, amount, place)
            }
        }
    }

    fn shifted(&mut self, value: Expr, shift: Shift, amount: Amount, place: Place) -> Option<Expr> {
        if shift == Shift::RotateExtend {
            let carry = self.needed_carry()?;
            return Some(Expr::bin(
                BinOp::Or,
                Expr::bin(BinOp::Shr, low(value), Expr::number(1)),
                Expr::bin(BinOp::Shl, carry, Expr::number(31)),
            ));
        }
        let amount = self.amount(amount, place);
        if amount == Expr::number(0) {
            return Some(value);
        }
        Some(shift_value(low(value), shift, amount))
    }

    fn amount(&self, amount: Amount, place: Place) -> Expr {
        match amount {
            Amount::Constant(amount) => Expr::number(u64::from(amount)),
            Amount::Register(register) => {
                Expr::bin(BinOp::And, self.read(register, place), Expr::number(255))
            }
        }
    }

    /// The carry the second operand's shifter gives, as `Shift_C`,
    /// `ARMExpandImm_C` and `ThumbExpandImm_C` do: the bit shifted out last,
    /// or the carry as it was where nothing was shifted.
    fn shifter_carry(&mut self, operand: Operand, place: Place) -> Option<Expr> {
        match operand {
            Operand::Immediate { carry, .. } => match carry {
                Some(carry) => Some(Expr::number(u64::from(carry))),
                None => self.flag(Cond::Cs),
            },
            Operand::Register {
                register,
                shift,
                amount,
            } => {
                let old = self.flag(Cond::Cs);
                let value = low(self.read(register, place));
                shifted_carry(value, shift, &self.amount(amount, place), old)
            }
        }
    }

    /// The flags of a result that leaves the overflow flag as it was, and
    /// the carry flag too unless it is `carry`.
    fn set_result_flags(&mut self, value: Expr, carry: Option<Expr>) {
        let flags = match carry {
            Some(carry) => {
                let overflow = self.flag(Cond::Vs);
                Flags::shift(32, low(value), carry).keeping_overflow(overflow)
            }
            None => Flags::result(32, low(value)),
        };
        self.set_flags(flags);
    }

    /// The address an offset from `base` gives, wrapped to 32 bits unless
    /// the base is of the frame.
    pub(super) fn displaced(&self, base: u8, address: Expr, op: BinOp, offset: Expr) -> Expr {
        let address = Expr::bin(op, address, offset);
        if self.frame(base) {
            address
        } else {
            low(address)
        }
    }

    /// The address `offset` bytes past `base`; the program counter reads as
    /// a multiple of four.
    pub(super) fn located(&self, base: u8, offset: i64, pc: u64, thumb: bool) -> Expr {
        let place = Place {
            pc,
            next: pc,
            thumb,
            target: None,
        };
        let address = if base == 15 {
            Expr::address(u64::from(place.counter() & !3))
        } else {
            self.read(base, place)
        };
        if offset == 0 {
            return address;
        }
        self.displaced(base, address, BinOp::Add, Expr::number(offset as u64))
    }

    /// The address of a transfer, and the base register's new value if it
    /// gets one.
    pub(super) fn address(
        &mut self,
        address: Address,
        place: Place,
    ) -> Option<(Expr, Option<(u8, Expr)>)> {
        let base = if address.base == 15 {
            Expr::address(u64::from(place.counter() & !3))
        } else {
            self.read(address.base, place)
        };
        let offset = match address.offset {
            Offset::Immediate(value) => Expr::number(u64::from(value)),
            Offset::Register {
                register,
                shift,
                amount,
            } => {
                let value = self.read(register, place);
                self.shifted(value, shift, Amount::Constant(amount), place)?
            }
        };
        let op = if address.add { BinOp::Add } else { BinOp::Sub };
        let moved = self.displaced(address.base, base.clone(), op, offset);
        Some(match address.index {
            Index::Offset => (moved, None),
            Index::Pre => (moved.clone(), Some((address.base, moved))),
            Index::Post => (base, Some((address.base, moved))),
        })
    }

    pub(super) fn load(&self, address: Expr, width: u8, signed: bool) -> Expr {
        fixed_load(self.image, &address, width, signed).unwrap_or_else(|| Expr::Load {
            addr: Box::new(address),
            width,
            signed,
        })
    }

    /// Keeps a value an instruction still needs after its first write.
    fn held_if(&mut self, value: Expr, overwritten: &[u8]) -> Expr {
        let mut reads = FxHashSet::default();
        vlk_ir::ir::visit::collect_reads(&value, &mut reads);
        if overwritten
            .iter()
            .any(|register| reads.contains(&RegisterIndex::from(*register)))
        {
            self.out.hold(value)
        } else {
            value
        }
    }

    /// A 64-bit value to a register for each half.
    pub(super) fn assign_pair(&mut self, low: u8, high: u8, value: Expr) {
        let value = self.out.hold(value);
        self.assign(low, value.clone());
        self.assign(high, Expr::bin(BinOp::Shr, value, Expr::number(32)));
    }

    /// Lifts an instruction and says whether it ends the block, or None
    /// where its effect is not modelled; the caller then drops what it
    /// appended.
    pub(super) fn execute(&mut self, instruction: &Instruction, place: Place) -> Option<bool> {
        match instruction.op {
            Op::Alu {
                op,
                d,
                n,
                operand,
                flags,
            } => return self.arithmetic(op, d, n, operand, flags, place),
            Op::Move {
                inverted,
                d,
                operand,
                flags,
            } => {
                let mut value = self.operand(operand, place)?;
                if inverted {
                    value = Expr::bin(BinOp::Xor, low(value), Expr::number(WORD));
                }
                if flags {
                    let carry = self.shifter_carry(operand, place);
                    self.set_result_flags(value.clone(), carry);
                }
                if d == 15 {
                    return (!flags).then(|| self.write_counter(value, place));
                }
                self.assign(d, value);
            }
            Op::MoveHalf {
                d,
                value,
                top: false,
            } => self.assign(d, Expr::number(u64::from(value))),
            Op::MoveHalf {
                d,
                value,
                top: true,
            } => {
                let kept = Expr::bin(BinOp::And, self.read(d, place), Expr::number(0xffff));
                self.assign(
                    d,
                    Expr::bin(BinOp::Or, kept, Expr::number(u64::from(value) << 16)),
                );
            }
            Op::ProgramAddress { d, offset } => {
                let address = (place.counter() & !3).wrapping_add_signed(offset);
                let address = Expr::address(u64::from(address));
                if d == 15 {
                    return Some(self.write_counter(address, place));
                }
                self.assign(d, address);
            }
            Op::Multiply {
                d,
                n,
                m,
                a,
                subtract,
                flags,
            } => {
                let mut value = Expr::bin(
                    BinOp::Mul,
                    low(self.read(n, place)),
                    low(self.read(m, place)),
                );
                if let Some(a) = a {
                    let op = if subtract { BinOp::Sub } else { BinOp::Add };
                    value = Expr::bin(op, self.read(a, place), value);
                }
                if flags {
                    let carry = self.flag(Cond::Cs);
                    self.set_result_flags(value.clone(), carry);
                }
                self.assign(d, value);
            }
            Op::MultiplyLong {
                low: least,
                high,
                n,
                m,
                signed,
                accumulate,
                flags,
            } => {
                let extended = |value| {
                    if signed {
                        signed_word(value)
                    } else {
                        low(value)
                    }
                };
                let mut value = Expr::bin(
                    BinOp::Mul,
                    extended(self.read(n, place)),
                    extended(self.read(m, place)),
                );
                let words = [self.read(least, place), self.read(high, place)];
                value = match (accumulate, words) {
                    (Accumulate::Nothing, _) => value,
                    (Accumulate::Doubleword, [least, high]) => {
                        sum(value, crate::conventions::words::join(least, high))
                    }
                    (Accumulate::Words, [least, high]) => sum(sum(value, low(least)), low(high)),
                };
                self.assign_pair(least, high, value);
                if flags {
                    // Negative as the high word is, zero when both are.
                    let some = Expr::select(
                        Cond::Ne,
                        32,
                        self.read(least, place),
                        Expr::number(0),
                        Expr::number(1),
                        Expr::number(0),
                    );
                    let carry = self.flag(Cond::Cs);
                    let value = Expr::bin(BinOp::Or, self.read(high, place), some);
                    self.set_result_flags(value, carry);
                }
            }
            Op::HighMultiply {
                d,
                n,
                m,
                a,
                subtract,
                round,
            } => {
                let mut value = Expr::bin(
                    BinOp::Mul,
                    signed_word(self.read(n, place)),
                    signed_word(self.read(m, place)),
                );
                if let Some(a) = a {
                    let high = Expr::bin(BinOp::Shl, self.read(a, place), Expr::number(32));
                    let op = if subtract { BinOp::Sub } else { BinOp::Add };
                    value = Expr::bin(op, high, value);
                }
                if round {
                    value = sum(value, Expr::number(0x8000_0000));
                }
                self.assign(d, Expr::bin(BinOp::Shr, value, Expr::number(32)));
            }
            Op::Divide { d, n, m, signed } => {
                let value = divide(self.read(n, place), self.read(m, place), signed);
                self.assign(d, value);
            }
            Op::Extend {
                d,
                n,
                m,
                rotation,
                width,
                signed,
            } => {
                let mut value = extend(self.read(m, place), width, signed, rotation);
                if let Some(n) = n {
                    value = sum(self.read(n, place), value);
                }
                self.assign(d, value);
            }
            Op::ExtendPair {
                d,
                n,
                m,
                rotation,
                signed,
            } => {
                let half = |lane: u8| {
                    let byte = extend(self.read(m, place), 1, signed, (rotation + lane * 16) % 32);
                    let value = match n {
                        Some(n) => sum(
                            Expr::bin(
                                BinOp::Shr,
                                self.read(n, place),
                                Expr::number(u64::from(lane) * 16),
                            ),
                            byte,
                        ),
                        None => byte,
                    };
                    Expr::bin(BinOp::And, value, Expr::number(0xffff))
                };
                let value = Expr::bin(
                    BinOp::Or,
                    half(0),
                    Expr::bin(BinOp::Shl, half(1), Expr::number(16)),
                );
                self.assign(d, value);
            }
            Op::Extract {
                d,
                n,
                start,
                width,
                signed,
            } => {
                let value = self.read(n, place);
                let value = if signed {
                    // The field's top bit goes to bit 31 and back.
                    let up = Expr::number(u64::from(32 - width - start));
                    let down = Expr::number(u64::from(32 - width));
                    let raised = signed_word(Expr::bin(BinOp::Shl, value, up));
                    Expr::op(BinOp::Sar, 64, raised, down)
                } else {
                    let shifted = Expr::bin(BinOp::Shr, value, Expr::number(u64::from(start)));
                    Expr::bin(BinOp::And, shifted, Expr::number((1 << width) - 1))
                };
                self.assign(d, value);
            }
            Op::Insert { d, n, start, width } => {
                let field = ((1u64 << width) - 1) << start;
                let mut value =
                    Expr::bin(BinOp::And, self.read(d, place), Expr::number(!field & WORD));
                if let Some(n) = n {
                    let moved = Expr::bin(
                        BinOp::Shl,
                        self.read(n, place),
                        Expr::number(u64::from(start)),
                    );
                    let inserted = Expr::bin(BinOp::And, moved, Expr::number(field));
                    value = Expr::bin(BinOp::Or, value, inserted);
                }
                self.assign(d, value);
            }
            Op::Pack {
                d,
                n,
                m,
                amount,
                top,
            } => {
                let source = self.read(m, place);
                let (moved, mask) = if top {
                    let amount = Expr::number(u64::from(amount.min(31)));
                    (
                        Expr::op(BinOp::Sar, 64, signed_word(source), amount),
                        0xffff,
                    )
                } else {
                    let amount = Expr::number(u64::from(amount));
                    (Expr::bin(BinOp::Shl, source, amount), 0xffff_0000)
                };
                let kept = Expr::bin(BinOp::And, self.read(n, place), Expr::number(!mask & WORD));
                let moved = Expr::bin(BinOp::And, moved, Expr::number(mask));
                self.assign(d, Expr::bin(BinOp::Or, kept, moved));
            }
            Op::Reverse { d, m, kind } => {
                let value = self.read(m, place);
                let value = match kind {
                    Reversal::Bytes => super::super::reverse_bytes(value, 32, 4),
                    Reversal::HalfwordBytes => super::super::reverse_bytes(value, 32, 2),
                    Reversal::SignedHalfword => Expr::SignExtend {
                        value: Box::new(super::super::reverse_bytes(value, 32, 2)),
                        width: 2,
                    },
                    Reversal::Bits => {
                        Expr::apply(vlk_ir::ir::Operation::ReverseBits(32), vec![low(value)])
                    }
                };
                self.assign(d, value);
            }
            Op::CountLeadingZeros { d, m } => {
                let value = Expr::apply(
                    vlk_ir::ir::Operation::CountLeadingZeros(32),
                    vec![low(self.read(m, place))],
                );
                self.assign(d, value);
            }
            Op::Transfer {
                load,
                width,
                signed,
                t,
                address,
                ..
            } => {
                let (location, back) = self.address(address, place)?;
                if load && t == 15 {
                    if instruction.returns() {
                        self.write_back(back);
                        self.return_result();
                        return Some(true);
                    }
                    return Some(self.load_program_counter(location, back, place));
                }
                if load {
                    let value = self.load(location, width, signed);
                    let back = back.map(|(base, value)| (base, self.held_if(value, &[t])));
                    self.assign(t, value);
                    self.write_back(back);
                } else {
                    let value = self.read(t, place);
                    self.out.store(location, value, width);
                    self.write_back(back);
                }
            }
            Op::TransferPair {
                load,
                t,
                t2,
                address,
            } => {
                let base = address.base;
                let (first, back) = self.address(address, place)?;
                let next = |lifter: &Self, first: &Expr| {
                    lifter.displaced(base, first.clone(), BinOp::Add, Expr::number(4))
                };
                if load {
                    // The second word waits in the temporary where the first
                    // register or the writeback would change its address.
                    let value = self.load(first.clone(), 4, false);
                    let second = self.load(next(self, &first), 4, false);
                    let mut reads = FxHashSet::default();
                    if let Some((_, back)) = &back {
                        vlk_ir::ir::visit::collect_reads(back, &mut reads);
                    }
                    if [t, t2]
                        .iter()
                        .any(|register| reads.contains(&RegisterIndex::from(*register)))
                    {
                        let joined = crate::conventions::words::join(value, second);
                        let held = self.out.hold(joined);
                        self.write_back(back);
                        self.assign(t, held.clone());
                        self.assign(t2, Expr::bin(BinOp::Shr, held, Expr::number(32)));
                    } else {
                        let second = self.held_if(second, &[t]);
                        self.assign(t, value);
                        self.assign(t2, second);
                        self.write_back(back);
                    }
                } else {
                    let second = next(self, &first);
                    self.out.store(first, self.read(t, place), 4);
                    self.out.store(second, self.read(t2, place), 4);
                    self.write_back(back);
                }
            }
            Op::TransferMultiple { user: false, .. } => {
                return self.transfer_multiple(instruction, place);
            }
            Op::Branch { .. } => {
                self.out.stmts.push(Stmt::branch(place.target?));
                return Some(true);
            }
            Op::BranchZero { n, nonzero, .. } => {
                self.out.stmts.push(Stmt::branch_if(
                    if nonzero { Cond::Ne } else { Cond::Eq },
                    32,
                    low(self.read(n, place)),
                    Expr::number(0),
                    place.target?,
                ));
                return Some(true);
            }
            Op::BranchRegister { m } | Op::BranchJazelle { m } => {
                let value = self.read(m, place);
                return Some(self.branch_to(value, place));
            }
            // A jump through the table of byte or halfword offsets after the
            // instruction, each counting half the distance from the table.
            Op::BranchTable { n, m, halfwords } => {
                let table = self.read(n, place);
                let index = shift_value(
                    low(self.read(m, place)),
                    Shift::Left,
                    Expr::number(u64::from(halfwords)),
                );
                let entry = Expr::Load {
                    addr: Box::new(low(sum(table, low(index)))),
                    width: 1 + u8::from(halfwords),
                    signed: false,
                };
                let distance = Expr::bin(BinOp::Shl, entry, Expr::number(1));
                // The code there is T32 again.
                self.out.stmts.push(Stmt::jump(low(sum(
                    Expr::address(u64::from(place.counter()) | 1),
                    distance,
                ))));
                return Some(true);
            }
            Op::Call { .. } => {
                let target = place.target?;
                self.assign(14, place.link());
                // One to the next instruction, where no function starts, only
                // writes the link register: a linker resolves a call of an
                // undefined weak function so.
                if target != place.next || self.image.functions.contains_key(&target) {
                    self.call(super::super::calls::bare(
                        CallKind::Invoke,
                        self.program,
                        Some(target),
                    ));
                }
            }
            Op::CallRegister { m } => {
                // The target may be the link register, which the call writes.
                let through = low(self.read(m, place));
                let through = self.out.hold(through);
                self.assign(14, place.link());
                self.call(super::super::call_through(
                    CallKind::Invoke,
                    self.image,
                    through,
                ));
            }
            Op::Hint(number) => {
                if let Some(hint) = crate::lift::arm_hint(number) {
                    self.out.preserve(Write::Memory);
                    self.out.stmts.push(hint);
                }
            }
            Op::Barrier { kind, option } => {
                let kind = match kind {
                    Barrier::Memory => 0,
                    Barrier::Synchronization => 1,
                    Barrier::Instruction => 2,
                };
                self.out.preserve(Write::Memory);
                self.out.stmts.push(Stmt::machine(
                    MachineInstruction::ArmBarrier { kind, option },
                    Vec::new(),
                    Vec::new(),
                ));
            }
            Op::IfThen { .. } | Op::Preload { .. } => {}
            Op::Breakpoint(number) if place.thumb && number == SEMIHOST => {
                self.out.preserve(Write::Memory);
                let outputs = [0, 1].map(|offset| RegRef {
                    index: vlk_ir::ir::temporaries::ARM32_HELD + offset,
                    width: 64,
                });
                self.out.stmts.push(Stmt::machine(
                    MachineInstruction::ArmSemihost { wide: false },
                    vec![self.read(0, place), self.read(1, place)],
                    outputs.to_vec(),
                ));
                for (register, output) in (0..).zip(outputs) {
                    self.assign(register, Expr::reg(output.index, 32));
                }
            }
            Op::Breakpoint(_) | Op::Undefined(_) => {
                self.out.stmts.push(Stmt::trap());
                return Some(true);
            }
            Op::Float(operation) => operation.execute(self, place.pc, place.thumb),
            Op::Simd(operation) => operation.execute(self, place.pc, place.thumb),
            Op::Media(operation) => operation.execute(self),
            Op::Coprocessor {
                number: 15,
                second: false,
                operation:
                    Coprocessor::Transfer {
                        load: true,
                        opc1: 0,
                        t,
                        n: 13,
                        m: 0,
                        opc2: number @ (2 | 3),
                    },
            } if t != 15 => {
                let output = RegRef {
                    index: vlk_ir::ir::temporaries::ARM32_HELD,
                    width: 64,
                };
                self.out.preserve(Write::Register(output.index, None));
                self.out.stmts.push(Stmt::machine(
                    MachineInstruction::ArmThreadRegister { number },
                    Vec::new(),
                    vec![output],
                ));
                self.assign(t, Expr::reg(output.index, 32));
            }
            Op::Synchronize { .. }
            | Op::Swap { .. }
            | Op::Checksum { .. }
            | Op::ClearExclusive
            | Op::SupervisorCall(_)
            | Op::HypervisorCall(_)
            | Op::MonitorCall(_)
            | Op::ChangeState(_)
            | Op::ReadSpecial { .. }
            | Op::WriteSpecial { .. }
            | Op::Coprocessor { .. } => self.system(instruction.op, place)?,
            Op::TransferMultiple { .. }
            | Op::ExceptionReturn { .. }
            | Op::ReturnFromException { .. }
            | Op::StoreReturnState { .. }
            | Op::SetEndian { .. } => return None,
        }
        Some(false)
    }

    pub(super) fn write_back(&mut self, back: Option<(u8, Expr)>) {
        if let Some((base, value)) = back {
            self.assign(base, value);
        }
    }

    fn arithmetic(
        &mut self,
        op: Alu,
        d: Option<u8>,
        n: u8,
        operand: Operand,
        flags: bool,
        place: Place,
    ) -> Option<bool> {
        let left = self.read(n, place);
        let right = self.operand(operand, place)?;
        // An address of the frame is computed in whole registers.
        if let Some(d) = d
            && self.frame(d)
            && !flags
            && let Some(op) = match op {
                Alu::Add => Some(BinOp::Add),
                Alu::Subtract => Some(BinOp::Sub),
                _ => None,
            }
        {
            self.assign(d, Expr::bin(op, left, right));
            return Some(false);
        }
        let (left, right) = (low(left), low(right));
        let inverted = |value| Expr::bin(BinOp::Xor, value, Expr::number(WORD));
        let logic = match op {
            Alu::And => Some((BinOp::And, right.clone())),
            Alu::Or => Some((BinOp::Or, right.clone())),
            Alu::ExclusiveOr => Some((BinOp::Xor, right.clone())),
            Alu::BitClear => Some((BinOp::And, inverted(right.clone()))),
            Alu::OrNot => Some((BinOp::Or, inverted(right.clone()))),
            _ => None,
        };
        let value = if let Some((op, right)) = logic {
            let value = Expr::bin(op, left, right);
            if flags {
                let carry = self.shifter_carry(operand, place);
                self.set_result_flags(value.clone(), carry);
            }
            value
        } else {
            let (left, right) = match op {
                Alu::ReverseSubtract | Alu::ReverseSubtractCarry => (right, left),
                _ => (left, right),
            };
            match op {
                Alu::Add => {
                    if flags {
                        self.set_flags(Flags::sum(32, left.clone(), right.clone()));
                    }
                    sum(left, right)
                }
                Alu::AddCarry => {
                    let carry = self.needed_carry()?;
                    let carry = self.out.hold(carry);
                    let value = sum(sum(left.clone(), right.clone()), carry.clone());
                    if flags {
                        self.set_flags(super::super::flags::add_with_carry(
                            &left,
                            &right,
                            carry,
                            &low(value.clone()),
                            32,
                        ));
                    }
                    value
                }
                Alu::SubtractCarry | Alu::ReverseSubtractCarry => {
                    let carry = self.needed_carry()?;
                    let carry = self.out.hold(carry);
                    let value = Expr::bin(
                        BinOp::Sub,
                        Expr::bin(BinOp::Sub, left.clone(), right.clone()),
                        Expr::bin(BinOp::Xor, carry.clone(), Expr::number(1)),
                    );
                    if flags {
                        self.set_flags(Flags::subtract_with_carry(32, left, right, carry));
                    }
                    value
                }
                _ => {
                    if flags {
                        self.set_flags(Flags::difference(32, left.clone(), right.clone()));
                    }
                    Expr::bin(BinOp::Sub, left, right)
                }
            }
        };
        match d {
            // One that sets the flags returns from an exception.
            Some(15) if flags => return None,
            Some(15) => return Some(self.write_counter(value, place)),
            Some(d) => self.assign(d, value),
            None => {}
        }
        Some(false)
    }

    /// Writes the program counter with the result of an operation, as `ALUWritePC`
    /// does: T32 code goes on as T32 whatever the lowest bit is.
    fn write_counter(&mut self, value: Expr, place: Place) -> bool {
        let ends = self.branch_to(value, place);
        if place.thumb
            && let Some(Stmt {
                kind: StmtKind::BrIndirect { target },
                ..
            }) = self.out.stmts.last_mut()
        {
            *target = Expr::bin(BinOp::Or, target.clone(), Expr::number(1));
        }
        ends
    }

    /// Writes the program counter, as `BXWritePC` does: a
    /// return where the value is the link register, a call where that holds
    /// the address of the next instruction, and otherwise a jump. Whether
    /// the block ends.
    fn branch_to(&mut self, value: Expr, place: Place) -> bool {
        if value == Expr::reg(14, 32) {
            self.return_result();
            return true;
        }
        // What a load put in the temporary is a word already.
        let target = if value == Expr::reg(vlk_ir::ir::EXCHANGE, 64) {
            value
        } else {
            low(value)
        };
        if self
            .constant_in(14)
            .is_some_and(|link| u64::from(link & !1) == place.next)
        {
            let through = self.out.hold(target);
            self.call(super::super::call_through(
                CallKind::Invoke,
                self.image,
                through,
            ));
            return false;
        }
        self.out.stmts.push(Stmt::jump(target));
        true
    }

    fn return_result(&mut self) {
        self.out.stmts.push(Stmt::ret(Expr::reg(0, 32)));
    }

    fn call(&mut self, call: Stmt) {
        self.out.stmts.push(call);
        self.float_compared = false;
        self.out.set_flags(None);
    }

    /// A load into the program counter that is no return: a jump through the loaded
    /// word, which `LoadWritePC` takes to Thumb code when its bit 0 is set.
    fn load_program_counter(
        &mut self,
        address: Expr,
        back: Option<(u8, Expr)>,
        place: Place,
    ) -> bool {
        let target = self.load(address, 4, false);
        let target = self.out.hold(target);
        self.write_back(back);
        self.branch_to(target, place)
    }

    fn transfer_multiple(&mut self, instruction: &Instruction, place: Place) -> Option<bool> {
        let Op::TransferMultiple {
            load,
            n,
            list,
            direction,
            writeback,
            ..
        } = instruction.op
        else {
            return None;
        };
        let count = i64::from(list.count_ones()) * 4;
        let first = direction.first(count);
        let base = self.read(n, place);
        let at = |lifter: &Self, offset: i64| {
            lifter.displaced(n, base.clone(), BinOp::Add, Expr::number(offset as u64))
        };
        let branches = load && list >> 15 != 0;
        let returns = instruction.returns();
        let mut slots: Vec<(u8, i64)> = (0..16)
            .filter(|index| list >> index & 1 != 0)
            .zip((0..).map(|position| first + position * 4))
            .collect();
        if load {
            // The word for the program counter goes to the temporary before
            // the registers change, and the base changes last.
            slots.sort_by_key(|(index, _)| (*index != 15, *index == n));
        }
        let mut target = None;
        for (index, offset) in slots {
            let address = at(self, offset);
            if !load {
                let value = self.read(index, place);
                self.out.store(address, value, 4);
                continue;
            }
            let value = self.load(address, 4, false);
            match index {
                15 if returns => {}
                15 => target = Some(self.out.hold(value)),
                _ => self.assign(index, value),
            }
        }
        if writeback {
            let moved = at(self, if direction.up { count } else { -count });
            self.assign(n, moved);
        }
        if returns {
            self.return_result();
        } else if let Some(target) = target {
            return Some(self.branch_to(target, place));
        }
        Some(branches)
    }

    /// The constant a general register holds, when the block's last write
    /// of it assigns one.
    pub(super) fn constant_in(&self, register: u8) -> Option<u32> {
        let register = RegisterIndex::from(register);
        let last = self
            .out
            .stmts
            .iter()
            .rfind(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, register));
        match last {
            Some(Stmt {
                kind:
                    StmtKind::Assign {
                        value: Expr::Const(value, _),
                        ..
                    },
                ..
            }) => Some(*value as u32),
            _ => None,
        }
    }

    pub(super) fn set_flags(&mut self, mut flags: Flags) {
        for (operand, _) in flags.operands_mut() {
            if matches!(operand, Expr::Const(..)) {
                // Carried flags must keep constant operands at the instruction's width.
                *operand = low(operand.clone());
            }
        }
        self.out.set_flags(Some(flags));
    }
}
