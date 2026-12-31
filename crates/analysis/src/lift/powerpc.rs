//! Lifting of PowerPC. In 32-bit code each general register holds 32 bits,
//! zero-extended, except that r1 (sp), and r31 while it holds a frame
//! address, are followed at full width for the stack analysis; in 64-bit
//! code each holds 64 bits. A float register holds a double; a single is
//! kept in it as the double of the same value, as the hardware keeps it.
//! Each condition register bit is a slot of its own holding zero or one.

pub mod decode;
mod elements;
mod starts;
pub mod text;
mod vector;

pub use starts::Variant;
pub(super) use starts::units;

use decode::{Arith, Barrier, ConditionLogic, Instruction, Logic, Op, Rotate, Second, Shift, Size};
use vlk_arch::arch::RegisterIndex;

use super::calls::{self, links_only};
use super::constants::{Known, Rules};
use super::machine::exclusive;
use super::registers::{self, WORD, low, offset_by, sign_extend};
use super::{Decoded, Machine};
use vlk_arch::arch::powerpc::{CA, CTR, F0, LR, R2, R31, SO, SP, condition, slot};
use vlk_ir::ir::{BinOp, Cond, Expr, Operation, Ordering, Origin, RegRef, Stmt, StmtKind};
use vlk_types::types::{Convention, Precision};

/// The temporaries whose values outlive the instruction that sets them.
pub(crate) const TEMPORARIES: std::ops::Range<RegisterIndex> = vlk_ir::ir::temporaries::POWERPC;
const RESERVED: RegisterIndex = TEMPORARIES.start;
const HELD: [RegisterIndex; 2] = [TEMPORARIES.start + 1, TEMPORARIES.start + 2];
const FIELD: RegisterIndex = TEMPORARIES.start + 4;
/// The single each float register holds, where the block put one there.
const SINGLE: RegisterIndex = TEMPORARIES.start + 0x20;

pub(super) struct Lifter<'a> {
    out: super::Emitter,
    program: &'a vlk_program::program::Program,
    image: &'a vlk_loader::loader::Image,
    /// Whether the code is 64-bit, with registers of 64 bits.
    wide: bool,
    /// Where the lifted code begins.
    start: u64,
    /// The address of the `mfcr` just lifted, the register it wrote and
    /// the fields it copied.
    copied: Option<(u64, u8, u8)>,
    /// The singles the instruction being lifted left in their temporaries.
    kept: u32,
    /// The register an `mflr` copied the return address to, while it
    /// holds it.
    link: Option<u8>,
    /// The register an `mfcr` copied the condition register to, while it holds it.
    condition: Option<u8>,
    /// The size of the frame the code before opened.
    opened: i64,
    /// The float registers whose single is in their `SINGLE` temporary.
    singles: u32,
}

/// The fields of the condition register an `mfcr` or `mfocrf` copies, one
/// bit each, cr0's the highest.
fn copied_fields(instruction: &Instruction) -> u8 {
    if instruction.word & (1 << 20) == 0 {
        0xff
    } else {
        instruction.field_mask()
    }
}

/// Whether a division of `dividend` by `divisor`, of `width` bits, overflows: the divisor is
/// zero, or, for a signed division whose least value is `least`, the
/// dividend is that value and the divisor is -1.
fn divide_overflow(width: u8, dividend: Expr, divisor: Expr, least: Option<u64>) -> Expr {
    let by_zero = Expr::holds(Cond::Eq, width, divisor.clone(), Expr::number(0));
    let Some(least) = least else {
        return by_zero;
    };
    let ones = least | (least - 1);
    let negated = Expr::bin(
        BinOp::And,
        Expr::holds(Cond::Eq, width, dividend, Expr::number(least)),
        Expr::holds(Cond::Eq, width, divisor, Expr::number(ones)),
    );
    Expr::bin(BinOp::Or, by_zero, negated)
}

fn not(value: Expr) -> Expr {
    Expr::bin(BinOp::Xor, value, Expr::number(1))
}

/// The bits from `start` to `end` of a word, numbered from its most
/// significant bit, wrapping around when `start` is past `end`.
pub(crate) fn mask(start: u8, end: u8) -> u64 {
    let from = WORD >> (start & 31);
    let to = (WORD << (31 - (end & 31))) & WORD;
    if start <= end { from & to } else { from | to }
}

fn precision(single: bool) -> Precision {
    if single {
        Precision::Single
    } else {
        Precision::Double
    }
}

pub(crate) fn to_single(value: Expr) -> Expr {
    Expr::apply(
        Operation::FloatConvert {
            from: Precision::Double,
            to: Precision::Single,
        },
        vec![value],
    )
}

pub(crate) fn to_double(value: Expr) -> Expr {
    Expr::apply(
        Operation::FloatConvert {
            from: Precision::Single,
            to: Precision::Double,
        },
        vec![value],
    )
}

/// Where a function whose code at `address` follows the setup of its TOC
/// pointer begins: the local entry of a 64-bit function sets nothing up,
/// and its global entry eight bytes before it does, from r12 or from an
/// absolute address.
pub(crate) fn global_entry(image: &vlk_loader::loader::Image, address: u64) -> u64 {
    let Some(bytes) = address
        .checked_sub(8)
        .and_then(|start| image.read_vaddr(start, 8))
    else {
        return address;
    };
    let variant = Variant::of(image);
    match toc_pairs(bytes, variant.big).next() {
        Some((_, Some(_))) => address - 8,
        _ => address,
    }
}

/// What two instructions that set the TOC pointer add up to.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum TocSetup {
    /// `addis r2, r12, high; addi r2, r2, low`: an offset from the address
    /// of the first.
    FromEntry(i64),
    /// `lis r2, high; addi r2, r2, low`: an address.
    Absolute,
}

pub(crate) fn toc_setup(high: u32, low: u32) -> Option<TocSetup> {
    if low >> 16 != 0x3842 {
        return None;
    }
    match high >> 16 {
        0x3c4c => Some(TocSetup::FromEntry(
            (i64::from(high as u16 as i16) << 16) + i64::from(low as u16 as i16),
        )),
        0x3c40 => Some(TocSetup::Absolute),
        _ => None,
    }
}

/// Each word of `bytes` with the word after it, as its offset and what the
/// two set the TOC pointer to.
fn toc_pairs(bytes: &[u8], big: bool) -> impl Iterator<Item = (u64, Option<TocSetup>)> {
    let words = bytes.as_chunks::<4>().0;
    words.windows(2).enumerate().map(move |(index, pair)| {
        let [high, low] = [pair[0], pair[1]].map(|bytes| super::word(bytes, big));
        (index as u64 * 4, toc_setup(high, low))
    })
}

/// The TOC pointer of 64-bit code, from the first global entry that sets it
/// up from r12.
pub(crate) fn toc_from_code(image: &vlk_loader::loader::Image) -> Option<u64> {
    let variant = Variant::of(image);
    if !variant.wide {
        return None;
    }
    image
        .sections
        .iter()
        .filter(|section| section.executable)
        .find_map(|section| {
            let bytes = image.bytes_from(section.vaddr, section.size)?;
            toc_pairs(bytes, variant.big).find_map(|(at, setup)| match setup {
                Some(TocSetup::FromEntry(offset)) => {
                    Some(section.vaddr.wrapping_add(at).wrapping_add_signed(offset))
                }
                _ => None,
            })
        })
}

impl<'a> Lifter<'a> {
    pub(super) fn new(program: &'a vlk_program::program::Program, start: u64) -> Self {
        let image = program.image();
        Self {
            out: super::Emitter::default(),
            program,
            image,
            wide: image.isa == vlk_base::target::Isa::PowerPc64,
            start,
            copied: None,
            kept: 0,
            link: None,
            condition: None,
            opened: 0,
            singles: 0,
        }
    }

    /// All the bits of a register: 32 or 64.
    fn ones(&self) -> u64 {
        if self.wide { u64::MAX } else { WORD }
    }

    /// The bits of a register.
    fn width(&self) -> u8 {
        if self.wide { 64 } else { 32 }
    }

    /// A value cut to the register width.
    fn fit(&self, value: Expr) -> Expr {
        if self.wide { value } else { low(value) }
    }

    /// The address past an instruction at `pc`.
    fn next(&self, pc: u64) -> u64 {
        let next = pc.wrapping_add(4);
        if self.wide { next } else { next & WORD }
    }

    /// A register's value: in 32-bit code 32 bits, but the whole of sp and
    /// r31.
    fn read(&self, register: u8) -> Expr {
        registers::read(self.image.isa, slot(register))
    }

    /// A register's value as an operand of an operation that is not an
    /// addition: in 32-bit code its 32 bits, sp and r31 included.
    fn operand(&self, register: u8) -> Expr {
        registers::operand(self.image.isa, self.read(register))
    }

    fn pointer_bytes(&self) -> u8 {
        vlk_arch::arch::pointer_bytes(self.image.isa)
    }

    /// The low word of a register, zero-extended.
    fn word(register: u8) -> Expr {
        Expr::reg(slot(register), 32)
    }

    /// The low word of a register, sign-extended.
    fn signed_word(register: u8) -> Expr {
        sign_extend(Self::word(register), 4)
    }

    /// ra, or zero for r0, as an address base reads it.
    fn base(&self, register: u8) -> Option<Expr> {
        (register != 0).then(|| self.read(register))
    }

    fn assign(&mut self, index: RegisterIndex, value: Expr) {
        self.out
            .stmts
            .push(Stmt::assign(RegRef { index, width: 64 }, value));
    }

    fn write(&mut self, register: u8, value: Expr) {
        let index = slot(register);
        let value = registers::kept(self.image.isa, index, value);
        self.assign(index, value);
    }

    fn address(&self, base: u8, offset: i64) -> Expr {
        if self.wide {
            return match self.base(base) {
                None => Expr::number(offset as u64),
                Some(value) => offset_by(value, offset),
            };
        }
        match self.base(base) {
            None => Expr::number(offset as u64 & WORD),
            Some(value @ Expr::Reg { width: 64, .. }) => {
                Expr::bin(BinOp::Add, value, Expr::number(offset as u64))
            }
            Some(value) => low(offset_by(value, offset)),
        }
    }

    fn indexed_address(&self, base: u8, index: u8) -> Expr {
        let index = self.read(index);
        if self.wide {
            return match self.base(base) {
                None => index,
                Some(value) => Expr::bin(BinOp::Add, value, index),
            };
        }
        match self.base(base) {
            None => index,
            Some(value @ Expr::Reg { width: 64, .. }) => {
                Expr::bin(BinOp::Add, value, sign_extend(index, 4))
            }
            Some(value) => low(Expr::bin(BinOp::Add, value, index)),
        }
    }

    fn bit(&self, bit: u8) -> Expr {
        Expr::reg(condition(bit), 64)
    }

    /// Bit `bit` alone: what the caller left in its slot is unknown, so may have more set.
    fn held(&self, bit: u8) -> Expr {
        Expr::bin(BinOp::And, self.bit(bit), Expr::number(1))
    }

    fn set_bit(&mut self, bit: u8, value: Expr) {
        self.assign(condition(bit), value);
    }

    /// Sets field `field` to the comparison of the low `width` bits of `a` and `b`,
    /// which `signed` compares as signed words.
    fn compare(&mut self, field: u8, width: u8, a: Expr, b: Expr, signed: bool) {
        let (less, greater) = if signed {
            (Cond::Lt, Cond::Gt)
        } else {
            (Cond::Cc, Cond::Hi)
        };
        let first = field * 4;
        self.set_bit(first, Expr::holds(less, width, a.clone(), b.clone()));
        self.set_bit(first + 1, Expr::holds(greater, width, a.clone(), b.clone()));
        self.set_bit(first + 2, Expr::holds(Cond::Eq, width, a, b));
        self.set_bit(first + 3, Expr::reg(SO, 64));
    }

    /// cr0 from a recording instruction's result in `register`, compared as
    /// a signed register.
    fn record(&mut self, register: u8) {
        let value = self.operand(register);
        self.compare(0, self.width(), value, Expr::number(0), true);
    }

    fn float(register: u8) -> Expr {
        Expr::reg(F0 + RegisterIndex::from(register & 31), 64)
    }

    fn write_float(&mut self, register: u8, value: Expr) {
        self.assign(F0 + RegisterIndex::from(register & 31), value);
    }

    /// A float register read as a single.
    fn single(&self, register: u8) -> Expr {
        let register = register & 31;
        if self.singles >> register & 1 != 0 {
            Expr::reg(SINGLE + RegisterIndex::from(register), 32)
        } else {
            to_single(Self::float(register))
        }
    }

    /// Writes the single `value` to a float register as its double, and
    /// keeps the single for the instructions after.
    fn write_single(&mut self, register: u8, value: Expr) {
        let register = register & 31;
        let held = SINGLE + RegisterIndex::from(register);
        self.assign(held, value);
        self.write_float(register, to_double(Expr::reg(held, 32)));
        self.kept |= 1 << register;
    }

    fn unsupported(&mut self, instruction: &Instruction, pc: u64, writes: Vec<RegisterIndex>) {
        self.out.stmts.push(Stmt {
            at: None,
            kind: StmtKind::Unsupported {
                text: format!("{} at 0x{pc:x}", text::text(instruction, pc, self.wide)),
                writes: Some(writes),
                reads: None,
            },
        });
    }

    fn hold(&mut self, value: Expr) -> Expr {
        self.hold_in(0, value)
    }

    fn hold_in(&mut self, place: usize, value: Expr) -> Expr {
        self.assign(HELD[place], value);
        Expr::reg(HELD[place], 64)
    }

    fn call(&mut self, target: Option<u64>, through: Option<Expr>) {
        let target = target.map(|target| self.entry_of(target));
        self.out
            .stmts
            .extend(calls::bare_through(self.program, target, through));
    }

    /// Counts the count register down where BO asks it to, and gives the
    /// branch's condition: None when it always holds, else a value that is
    /// not zero when it holds.
    fn condition(&mut self, bo: u8, bi: u8) -> Option<(Cond, u8, Expr, Expr)> {
        let counts = bo & 4 == 0;
        let width = if self.wide { 64 } else { 32 };
        if counts {
            let value = self.fit(Expr::bin(
                BinOp::Sub,
                Expr::reg(CTR, width),
                Expr::number(1),
            ));
            self.assign(CTR, value);
        }
        let count = counts.then(|| {
            let cond = if bo & 2 == 0 { Cond::Ne } else { Cond::Eq };
            (cond, width, Expr::reg(CTR, width), Expr::number(0))
        });
        let bit = (bo & 0x10 == 0).then(|| {
            let cond = if bo & 8 != 0 { Cond::Ne } else { Cond::Eq };
            (cond, 64, self.bit(bi), Expr::number(0))
        });
        match (count, bit) {
            (None, None) => None,
            (Some(test), None) | (None, Some(test)) => Some(test),
            (Some((a, m, b, c)), Some((d, n, e, f))) => Some((
                Cond::Ne,
                64,
                Expr::bin(BinOp::And, Expr::holds(a, m, b, c), Expr::holds(d, n, e, f)),
                Expr::number(0),
            )),
        }
    }

    /// Runs `stmt`, which leaves the instruction at `pc`, when `test` holds.
    /// Returns whether it ends the block.
    fn leave(&mut self, pc: u64, test: Option<(Cond, u8, Expr, Expr)>, stmt: Stmt) -> bool {
        match test {
            None => self.out.stmts.push(stmt),
            Some(test) => self.out.when(pc, self.next(pc), test, vec![stmt]),
        }
        true
    }

    /// Calls `target` or `through` when `test` holds. Returns whether it ends
    /// the block.
    fn call_when(
        &mut self,
        pc: u64,
        test: Option<(Cond, u8, Expr, Expr)>,
        target: Option<u64>,
        through: Option<Expr>,
    ) -> bool {
        let from = self.out.stmts.len();
        self.call(target, through);
        let Some(test) = test else {
            return false;
        };
        let call = self.out.stmts.split_off(from);
        self.out.when(pc, self.next(pc), test, call);
        true
    }

    /// Whether the instruction stores the return address or the condition register where the
    /// ABI keeps it, in the frame of the caller; a return needs neither from there.
    fn saves_for_return(&self, instruction: &Instruction) -> bool {
        let Op::Store {
            bytes,
            update: false,
            indexed: false,
        } = instruction.op
        else {
            return false;
        };
        let stored = Some(instruction.rt());
        let displacement = instruction.displacement();
        let at = |place| displacement == place || displacement == self.opened + place;
        instruction.ra() == 1
            && (bytes == self.pointer_bytes()
                && stored == self.link
                && at(if self.wide { 16 } else { 4 })
                || self.wide && bytes == 4 && stored == self.condition && at(8))
    }

    fn ret(&self) -> Stmt {
        Stmt::ret(Expr::reg(
            vlk_arch::arch::RETURN,
            if self.wide { 64 } else { 32 },
        ))
    }

    /// The statements of a branch; whether it ends the block.
    fn branch(&mut self, instruction: &Instruction, pc: u64) -> bool {
        let next = self.next(pc);
        let (bo, bi) = (instruction.rt(), instruction.ra());
        let link = instruction.record();
        let wide = self.wide;
        let width = if wide { 64 } else { 32 };
        match instruction.op {
            Op::Branch => {
                let Some(target) = self.target_of(instruction, pc) else {
                    return false;
                };
                if link {
                    // The word before the table is a `blrl`, which leaves the table's address.
                    if !wide && self.image.global_pointer == Some(target.wrapping_add(4)) {
                        self.assign(LR, Expr::address(target.wrapping_add(4)));
                        return false;
                    }
                    self.assign(LR, Expr::address(next));
                    if !links_only(self.image, target, next) {
                        self.call(Some(target), None);
                    }
                    return false;
                }
                self.out.stmts.push(Stmt::branch(target));
                true
            }
            Op::BranchConditional => {
                let Some(target) = self.target_of(instruction, pc) else {
                    return false;
                };
                let test = self.condition(bo, bi);
                if link {
                    self.assign(LR, Expr::address(next));
                    if links_only(self.image, target, next) {
                        return false;
                    }
                    return self.call_when(pc, test, Some(target), None);
                }
                match test {
                    None => self.out.stmts.push(Stmt::branch(target)),
                    Some((cond, width, lhs, rhs)) => self
                        .out
                        .stmts
                        .push(Stmt::branch_if(cond, width, lhs, rhs, target)),
                }
                true
            }
            Op::BranchToLink => {
                let test = self.condition(bo, bi);
                if link {
                    let through = self.hold(Expr::reg(LR, width));
                    self.assign(LR, Expr::address(next));
                    return self.call_when(pc, test, None, Some(through));
                }
                let ret = self.ret();
                self.leave(pc, test, ret)
            }
            _ => {
                // bcctr may not count the count register down.
                if bo & 4 == 0 {
                    self.unsupported(instruction, pc, vec![LR, CTR]);
                    return false;
                }
                let test = self.condition(bo, bi);
                if link {
                    self.assign(LR, Expr::address(next));
                    return self.call_when(pc, test, None, Some(Expr::reg(CTR, width)));
                }
                let jump = Stmt::jump(Expr::reg(CTR, width));
                self.leave(pc, test, jump)
            }
        }
    }

    /// The function a call to `target` enters: a 64-bit function called at
    /// its local entry, past the code that sets up its TOC pointer, starts
    /// at that code.
    fn entry_of(&self, target: u64) -> u64 {
        if self.wide {
            global_entry(self.image, target)
        } else {
            target
        }
    }

    /// Where a jump to `target` goes: another function's local entry is
    /// entered as the function, while a jump to this function's own local
    /// entry stays inside it.
    fn jump_target(&self, target: u64) -> u64 {
        match self.entry_of(target) {
            entry if entry == self.start => target,
            entry => entry,
        }
    }

    /// Where the branch or call at `pc` goes: in an object, where its relocation says.
    fn target_of(&self, instruction: &Instruction, pc: u64) -> Option<u64> {
        let encoded = instruction.target(pc, self.wide)?;
        let relocated = self.image.relocations.get(&pc);
        let target = *relocated
            .filter(|_| self.image.relocatable)
            .unwrap_or(&encoded);
        Some(if instruction.record() {
            target
        } else {
            self.jump_target(target)
        })
    }

    /// The XO-form arithmetic: each sum is `x + y + carry in`, a subtraction
    /// adding the complement, and the carry and overflow come from that sum.
    fn arith(&mut self, op: Arith, instruction: &Instruction) {
        let (rt, ra, rb) = (instruction.rt(), instruction.ra(), instruction.rb());
        let (a, b) = (self.operand(ra), self.operand(rb));
        let (ones, zero) = (Expr::number(self.ones()), Expr::number(0));
        let (x, y, extended) = match op {
            Arith::Add | Arith::AddCarrying => (a, b, false),
            Arith::AddExtended => (a, b, true),
            Arith::AddToZero => (a, zero, true),
            Arith::AddToMinusOne => (a, ones, true),
            Arith::SubtractFromExtended => (self.complement(a), b, true),
            Arith::SubtractFromZero => (self.complement(a), zero, true),
            Arith::SubtractFromMinusOne => (self.complement(a), ones, true),
            Arith::SubtractFrom | Arith::SubtractFromCarrying | Arith::Negate => {
                let from = if op == Arith::Negate { zero } else { b };
                let value = Expr::bin(BinOp::Sub, from.clone(), a.clone());
                // No borrow: the minuend at least the subtrahend.
                let carried = (op == Arith::SubtractFromCarrying)
                    .then(|| Expr::holds(Cond::Cs, self.width(), from.clone(), a.clone()));
                let overflowed = self.overflowed(&from, &self.complement(a), &value, instruction);
                self.finish(rt, value, carried, overflowed, instruction);
                return;
            }
            _ => {
                let (value, overflowed) = self.product_or_quotient(op, instruction);
                let overflowed = instruction.overflow().then_some(overflowed).flatten();
                self.finish(rt, value, None, overflowed, instruction);
                return;
            }
        };
        let plus = |x: &Expr, y: Expr| Expr::bin(BinOp::Add, x.clone(), y);
        let carry = || Expr::reg(CA, 64);
        let value = match (&y, extended) {
            (_, false) => plus(&x, y.clone()),
            (Expr::Const(0, _), true) => plus(&x, carry()),
            (Expr::Const(..), true) => plus(&plus(&x, carry()), y.clone()),
            (_, true) => plus(&plus(&x, y.clone()), carry()),
        };
        let beyond = |cond| Expr::holds(cond, self.width(), x.clone(), self.complement(y.clone()));
        let carried = match op {
            Arith::Add => None,
            Arith::AddCarrying => Some(beyond(Cond::Hi)),
            // x + y + c carries out where x passes the complement of y, or
            // reaches it with a carry in.
            _ if self.wide => Some(Expr::select(
                Cond::Ne,
                64,
                carry(),
                Expr::number(0),
                beyond(Cond::Cs),
                beyond(Cond::Hi),
            )),
            _ => Some(Expr::bin(BinOp::Shr, value.clone(), Expr::number(32))),
        };
        let overflowed = self.overflowed(&x, &y, &value, instruction);
        self.finish(rt, value, carried, overflowed, instruction);
    }

    fn complement(&self, value: Expr) -> Expr {
        Expr::bin(BinOp::Xor, value, Expr::number(self.ones()))
    }

    /// What a multiplication or division gives, and whether it overflows.
    fn product_or_quotient(&self, op: Arith, instruction: &Instruction) -> (Expr, Option<Expr>) {
        let (ra, rb) = (instruction.ra(), instruction.rb());
        let doublewords = || (self.operand(ra), self.operand(rb));
        let words = || (Self::word(ra), Self::word(rb));
        let signed_words = || (Self::signed_word(ra), Self::signed_word(rb));
        let apply = |op, (a, b): (Expr, Expr)| Expr::bin(op, a, b);
        let high_word = |product| Expr::bin(BinOp::Shr, product, Expr::number(32));
        match op {
            Arith::MultiplyLow if !self.wide && !instruction.overflow() => {
                (apply(BinOp::Mul, words()), None)
            }
            // The product overflows where it does not fit the operands' width
            // as a signed number.
            Arith::MultiplyLow => {
                let product = apply(BinOp::Mul, signed_words());
                let word = sign_extend(low(product.clone()), 4);
                let overflowed = Expr::holds(Cond::Ne, 64, word, product.clone());
                (product, Some(overflowed))
            }
            Arith::MultiplyLowDouble => {
                let product = apply(BinOp::Mul, doublewords());
                let sign = Expr::op(BinOp::Sar, 64, product.clone(), Expr::number(63));
                let high = apply(BinOp::MulHighS, doublewords());
                (product, Some(Expr::holds(Cond::Ne, 64, sign, high)))
            }
            Arith::MultiplyHigh => {
                let high = high_word(apply(BinOp::Mul, signed_words()));
                (if self.wide { low(high) } else { high }, None)
            }
            Arith::MultiplyHighUnsigned => (high_word(apply(BinOp::Mul, words())), None),
            Arith::MultiplyHighDouble => (apply(BinOp::MulHighS, doublewords()), None),
            Arith::MultiplyHighDoubleUnsigned => (apply(BinOp::MulHigh, doublewords()), None),
            Arith::Divide => {
                let (a, b) = words();
                let overflowed = divide_overflow(32, a, b, Some(0x8000_0000));
                // The quotient of words fills the low word; the high word is
                // the sign of a signed one.
                let (a, b) = if self.wide { signed_words() } else { words() };
                (Expr::op(BinOp::DivS, self.width(), a, b), Some(overflowed))
            }
            Arith::DivideUnsigned => {
                let (a, b) = words();
                (
                    apply(BinOp::DivU, words()),
                    Some(divide_overflow(32, a, b, None)),
                )
            }
            Arith::DivideDouble => {
                let (a, b) = doublewords();
                let overflowed = divide_overflow(64, a.clone(), b.clone(), Some(1 << 63));
                (Expr::op(BinOp::DivS, 64, a, b), Some(overflowed))
            }
            Arith::DivideDoubleUnsigned => {
                let (a, b) = doublewords();
                let overflowed = divide_overflow(64, a, b, None);
                (apply(BinOp::DivU, doublewords()), Some(overflowed))
            }
            Arith::Add
            | Arith::AddCarrying
            | Arith::AddExtended
            | Arith::AddToZero
            | Arith::AddToMinusOne
            | Arith::SubtractFrom
            | Arith::SubtractFromCarrying
            | Arith::SubtractFromExtended
            | Arith::SubtractFromZero
            | Arith::SubtractFromMinusOne
            | Arith::Negate => unreachable!("a sum"),
        }
    }

    /// Whether the sum `value` of `x` and `y` overflows as a signed number,
    /// for an instruction that records overflow: the two agree in sign and
    /// the sum does not.
    fn overflowed(
        &self,
        x: &Expr,
        y: &Expr,
        value: &Expr,
        instruction: &Instruction,
    ) -> Option<Expr> {
        instruction.overflow().then(|| {
            let sum = self.fit(value.clone());
            let flipped = Expr::bin(
                BinOp::And,
                Expr::bin(BinOp::Xor, x.clone(), sum.clone()),
                Expr::bin(BinOp::Xor, y.clone(), sum),
            );
            let sign = if self.wide { 63 } else { 31 };
            Expr::bin(BinOp::Shr, self.fit(flipped), Expr::number(sign))
        })
    }

    /// Writes `value` to `rt`, then the carry and the overflow, both
    /// computed from the operands as they were, and cr0 for a recording
    /// form.
    fn finish(
        &mut self,
        rt: u8,
        value: Expr,
        carried: Option<Expr>,
        overflowed: Option<Expr>,
        instruction: &Instruction,
    ) {
        let carried = carried.map(|carried| self.hold_in(0, carried));
        let overflowed = overflowed.map(|overflowed| self.hold_in(1, overflowed));
        self.write(rt, value);
        if let Some(carried) = carried {
            self.assign(CA, carried);
        }
        if let Some(overflowed) = overflowed {
            self.assign(SO, Expr::bin(BinOp::Or, Expr::reg(SO, 64), overflowed));
        }
        if instruction.record() {
            self.record(rt);
        }
    }

    /// `rlwinm` of the word an `mfcr` just copied the fields `fields` of
    /// the condition register to: the bits it keeps, each read where it is.
    fn condition_bits(&mut self, instruction: &Instruction, fields: u8) {
        let (ra, sh) = (instruction.ra(), instruction.rb());
        let bits = mask(instruction.rc(), instruction.me());
        let value = (0..32u8)
            .filter(|bit| fields & (0x80 >> (bit / 4)) != 0)
            .filter_map(|bit| {
                let place = 31 - ((bit + 32 - sh) % 32);
                (bits >> place & 1 != 0).then(|| match place {
                    0 => self.held(bit),
                    _ => Expr::bin(BinOp::Shl, self.held(bit), Expr::number(u64::from(place))),
                })
            })
            .reduce(|all, bit| Expr::bin(BinOp::Or, all, bit))
            .unwrap_or(Expr::number(0));
        self.write(ra, value);
        if instruction.record() {
            self.record(ra);
        }
    }

    /// In 64-bit code a word rotate turns the low word, whose copy fills the
    /// high word as it does in a doubleword, and its mask is that of the low
    /// word's bits, or wraps through the high word.
    fn rotate(&mut self, rotate: Rotate, instruction: &Instruction) {
        let (rs, ra) = (instruction.rt(), instruction.ra());
        let (sh, mb) = (instruction.shift6(), instruction.mask6());
        let value = self.operand(rs);
        let (turned, bits) = match rotate {
            Rotate::WordImmediateMask | Rotate::WordImmediateInsert | Rotate::WordMask => {
                let (start, end) = (instruction.rc(), instruction.me());
                let bits = if start <= end || !self.wide {
                    mask(start, end)
                } else {
                    mask(start, end) | !WORD
                };
                let word = Self::word(rs);
                let turned = match rotate {
                    Rotate::WordMask => {
                        let amount =
                            Expr::bin(BinOp::And, Self::word(instruction.rb()), Expr::number(31));
                        low(super::rotate(word, amount, 32, false))
                    }
                    _ if bits & !WORD == 0 => rotated(word, instruction.rb(), bits, 32),
                    _ => low(super::rotate(
                        word,
                        Expr::number(u64::from(instruction.rb() & 31)),
                        32,
                        false,
                    )),
                };
                // Bits of the high word take the low word's copy.
                let turned = if bits & !WORD == 0 {
                    turned
                } else {
                    let held = self.hold(low(turned));
                    Expr::bin(
                        BinOp::Or,
                        Expr::bin(BinOp::Shl, held.clone(), Expr::number(32)),
                        held,
                    )
                };
                (turned, bits)
            }
            Rotate::DoubleRegisterClearLeft | Rotate::DoubleRegisterClearRight => {
                let amount =
                    Expr::bin(BinOp::And, self.operand(instruction.rb()), Expr::number(63));
                let bits = if rotate == Rotate::DoubleRegisterClearLeft {
                    u64::MAX >> mb
                } else {
                    u64::MAX << (63 - mb)
                };
                (super::rotate(value, amount, 64, false), bits)
            }
            _ => {
                let bits = match rotate {
                    Rotate::DoubleClearLeft => u64::MAX >> mb,
                    Rotate::DoubleClearRight => u64::MAX << (63 - mb),
                    _ => double_mask(mb, 63 - sh),
                };
                (rotated(value, sh, bits, 64), bits)
            }
        };
        let result = match rotate {
            Rotate::WordImmediateInsert | Rotate::DoubleInsert => Expr::bin(
                BinOp::Or,
                masked(turned, bits, self.width()),
                Expr::bin(
                    BinOp::And,
                    self.operand(ra),
                    Expr::number(!bits & self.ones()),
                ),
            ),
            _ => masked(turned, bits, self.width()),
        };
        self.write(ra, result);
        if instruction.record() {
            self.record(ra);
        }
    }

    /// An amount past the width leaves nothing, or the sign. The carry of an
    /// algebraic shift is set where a negative value lost one bits.
    fn shift(&mut self, shift: Shift, instruction: &Instruction) {
        let (rs, ra, rb) = (instruction.rt(), instruction.ra(), instruction.rb());
        let double = matches!(
            shift,
            Shift::LeftDouble
                | Shift::RightDouble
                | Shift::RightAlgebraicDouble
                | Shift::RightAlgebraicDoubleImmediate
        );
        let bits: u64 = if double { 64 } else { 32 };
        let value = if double {
            self.operand(rs)
        } else {
            Self::word(rs)
        };
        // The amount takes one bit past the width: 6 bits for a word, 7
        // for a doubleword.
        let amount = || Expr::bin(BinOp::And, self.operand(rb), Expr::number(2 * bits - 1));
        let beyond = |amount: Expr, then: Expr, els: Expr| {
            Expr::select(Cond::Cs, 64, amount, Expr::number(bits), then, els)
        };
        match shift {
            Shift::Left | Shift::Right | Shift::LeftDouble | Shift::RightDouble => {
                let left = matches!(shift, Shift::Left | Shift::LeftDouble);
                let op = if left { BinOp::Shl } else { BinOp::Shr };
                let held = self.hold(amount());
                let shifted = Expr::bin(op, value, held.clone());
                let shifted = if left && !double && self.wide {
                    low(shifted)
                } else {
                    shifted
                };
                self.write(ra, beyond(held, Expr::number(0), shifted));
            }
            _ => {
                let signed = if double {
                    value.clone()
                } else {
                    sign_extend(value.clone(), 4)
                };
                let (result, lost) = match shift {
                    Shift::RightAlgebraicImmediate | Shift::RightAlgebraicDoubleImmediate => {
                        let amount = if double {
                            u64::from(instruction.shift6())
                        } else {
                            u64::from(rb)
                        };
                        (
                            Expr::op(BinOp::Sar, 64, signed.clone(), Expr::number(amount)),
                            Expr::bin(
                                BinOp::And,
                                value,
                                Expr::number((1u64 << amount).wrapping_sub(1)),
                            ),
                        )
                    }
                    _ => {
                        let held = self.hold(amount());
                        let shift = beyond(held.clone(), Expr::number(bits - 1), held.clone());
                        // Every bit is lost past the width.
                        let below = beyond(
                            held.clone(),
                            Expr::number(u64::MAX),
                            Expr::bin(
                                BinOp::Sub,
                                Expr::bin(BinOp::Shl, Expr::number(1), held),
                                Expr::number(1),
                            ),
                        );
                        (
                            Expr::op(BinOp::Sar, 64, signed.clone(), shift),
                            Expr::bin(BinOp::And, value, below),
                        )
                    }
                };
                let carried = Expr::bin(
                    BinOp::And,
                    Expr::holds(Cond::Lt, 64, signed, Expr::number(0)),
                    Expr::holds(Cond::Ne, 64, lost, Expr::number(0)),
                );
                let held = self.hold_in(1, carried);
                self.write(ra, result);
                self.assign(CA, held);
            }
        }
        if instruction.record() {
            self.record(ra);
        }
    }

    fn load_store(&mut self, instruction: &Instruction, pc: u64) {
        let (rt, ra, rb) = (instruction.rt(), instruction.ra(), instruction.rb());
        let address = |lifter: &Self, indexed: bool| {
            if indexed {
                lifter.indexed_address(ra, rb)
            } else {
                lifter.address(ra, instruction.displacement())
            }
        };
        match instruction.op {
            Op::Load {
                bytes,
                signed,
                update,
                indexed,
            } => {
                let mut addr = address(self, indexed);
                // The base takes the address the index gave before the load.
                if update && indexed && rt == rb {
                    addr = self.hold(addr);
                }
                let value = Expr::Load {
                    addr: Box::new(addr.clone()),
                    width: bytes,
                    signed: signed && bytes < self.pointer_bytes(),
                };
                self.write(rt, value);
                if update {
                    self.write(ra, addr);
                }
            }
            Op::Store {
                bytes,
                update,
                indexed,
            } => {
                let addr = address(self, indexed);
                // Opening a frame stores the caller's stack pointer at its
                // bottom, a link for walking the stack that C code does not
                // read: the frame is opened without it. Where its size is computed, the
                // function finds the caller's by the link as it returns.
                let links =
                    update && !indexed && rt == 1 && ra == 1 && bytes == self.pointer_bytes();
                if !links {
                    self.out
                        .stmts
                        .push(Stmt::store(addr.clone(), self.operand(rt), bytes));
                }
                if links {
                    self.opened = -instruction.displacement();
                }
                if update {
                    self.write(ra, addr);
                }
            }
            Op::LoadReversed { bytes } => {
                let value = Expr::Load {
                    addr: Box::new(self.indexed_address(ra, rb)),
                    width: bytes,
                    signed: false,
                };
                self.write(rt, super::reverse_bytes(value, bytes * 8, bytes));
            }
            Op::StoreReversed { bytes } => {
                let value = super::reverse_bytes(self.operand(rt), bytes * 8, bytes);
                self.out
                    .stmts
                    .push(Stmt::store(self.indexed_address(ra, rb), value, bytes));
            }
            Op::LoadMultiple | Op::StoreMultiple => {
                let offset = instruction.displacement();
                let load = instruction.op == Op::LoadMultiple;
                // The base is read before any register is loaded.
                let base = if load && ra >= rt {
                    let held = self.hold(self.address(ra, offset));
                    Some(held)
                } else {
                    None
                };
                for (position, register) in (rt..32).enumerate() {
                    let at = offset + 4 * position as i64;
                    let addr = match &base {
                        Some(base) => self.fit(offset_by(base.clone(), at - offset)),
                        None => self.address(ra, at),
                    };
                    if load {
                        let value = Expr::Load {
                            addr: Box::new(addr),
                            width: 4,
                            signed: false,
                        };
                        self.write(register, value);
                    } else {
                        self.out
                            .stmts
                            .push(Stmt::store(addr, self.operand(register), 4));
                    }
                }
            }
            Op::FloatLoad {
                double,
                update,
                indexed,
            } => {
                let addr = address(self, indexed);
                let value = Expr::Load {
                    addr: Box::new(addr.clone()),
                    width: if double { 8 } else { 4 },
                    signed: false,
                };
                if double {
                    self.write_float(rt, value);
                } else {
                    self.write_single(rt, value);
                }
                if update {
                    self.write(ra, addr);
                }
            }
            Op::FloatStore {
                double,
                update,
                indexed,
            } => {
                let addr = address(self, indexed);
                let value = if double {
                    Self::float(rt)
                } else {
                    self.single(rt)
                };
                self.out
                    .stmts
                    .push(Stmt::store(addr.clone(), value, if double { 8 } else { 4 }));
                if update {
                    self.write(ra, addr);
                }
            }
            Op::StoreFloatWord => {
                self.out.stmts.push(Stmt::store(
                    self.indexed_address(ra, rb),
                    low(Self::float(rt)),
                    4,
                ));
            }
            Op::LoadReserved { bytes } => {
                let address = self.indexed_address(ra, rb);
                self.out
                    .stmts
                    .push(exclusive(address, None, bytes, false, RESERVED));
                self.write(rt, Expr::reg(RESERVED, 64));
            }
            Op::StoreConditional { bytes } => {
                let (address, value) = (self.indexed_address(ra, rb), self.operand(rt));
                self.out
                    .stmts
                    .push(exclusive(address, Some(value), bytes, false, RESERVED));
                // The store succeeded where the status is zero.
                self.set_bit(0, Expr::number(0));
                self.set_bit(1, Expr::number(0));
                self.set_bit(
                    2,
                    Expr::holds(Cond::Eq, 64, Expr::reg(RESERVED, 64), Expr::number(0)),
                );
                self.set_bit(3, Expr::reg(SO, 64));
            }
            _ => self.unsupported(instruction, pc, Vec::new()),
        }
    }

    fn condition_op(&mut self, instruction: &Instruction) {
        let (bt, ba, bb) = (instruction.rt(), instruction.ra(), instruction.rb());
        match instruction.op {
            Op::ConditionLogical(op) => {
                let (a, b) = (self.bit(ba), self.bit(bb));
                let value = match op {
                    ConditionLogic::And => Expr::bin(BinOp::And, a, b),
                    ConditionLogic::AndComplement => Expr::bin(BinOp::And, a, not(b)),
                    ConditionLogic::Or => Expr::bin(BinOp::Or, a, b),
                    ConditionLogic::OrComplement => Expr::bin(BinOp::Or, a, not(b)),
                    ConditionLogic::Xor if ba == bb => Expr::number(0),
                    ConditionLogic::Xor => Expr::bin(BinOp::Xor, a, b),
                    ConditionLogic::Nand => not(Expr::bin(BinOp::And, a, b)),
                    ConditionLogic::Nor => not(Expr::bin(BinOp::Or, a, b)),
                    ConditionLogic::Equivalent if ba == bb => Expr::number(1),
                    ConditionLogic::Equivalent => not(Expr::bin(BinOp::Xor, a, b)),
                };
                self.set_bit(bt, value);
            }
            Op::MoveConditionField => {
                let (to, from) = (
                    instruction.field_written() * 4,
                    instruction.field_read() * 4,
                );
                let values: Vec<Expr> = (0..4).map(|bit| self.bit(from + bit)).collect();
                let held: Vec<Expr> = values
                    .into_iter()
                    .enumerate()
                    .map(|(bit, value)| {
                        let index = FIELD + bit as RegisterIndex;
                        self.assign(index, value);
                        Expr::reg(index, 64)
                    })
                    .collect();
                for (bit, value) in held.into_iter().enumerate() {
                    self.set_bit(to + bit as u8, value);
                }
            }
            Op::MoveFromCondition => {
                let fields = copied_fields(instruction);
                let value = (0..32u8)
                    .filter(|bit| fields & (0x80 >> (bit / 4)) != 0)
                    .map(|bit| {
                        Expr::bin(
                            BinOp::Shl,
                            self.held(bit),
                            Expr::number(u64::from(31 - bit)),
                        )
                    })
                    .reduce(|all, bit| Expr::bin(BinOp::Or, all, bit))
                    .unwrap_or(Expr::number(0));
                self.write(bt, value);
            }
            Op::MoveToCondition => {
                let fields = instruction.field_mask();
                let value = Self::word(bt);
                for bit in (0..32u8).filter(|bit| fields & (0x80 >> (bit / 4)) != 0) {
                    let set = Expr::bin(
                        BinOp::And,
                        Expr::bin(BinOp::Shr, value.clone(), Expr::number(u64::from(31 - bit))),
                        Expr::number(1),
                    );
                    self.set_bit(bit, set);
                }
            }
            _ => {}
        }
    }

    /// Returns whether it ends the block.
    fn trap(&mut self, instruction: &Instruction, pc: u64, size: Size, second: Second) -> bool {
        if instruction.always_traps() {
            self.out.stmts.push(Stmt::trap());
            return true;
        }
        // A word trap compares sign-extended words, whose order
        // signed and unsigned is that of the words.
        let operand = |register: u8| {
            if self.wide && size == Size::Word {
                Self::signed_word(register)
            } else {
                self.operand(register)
            }
        };
        let a = operand(instruction.ra());
        let b = match second {
            Second::Immediate => Expr::number(instruction.signed_immediate() as u64 & self.ones()),
            Second::Register => operand(instruction.rb()),
        };
        let tests: Vec<Expr> = [
            (0x10, Cond::Lt),
            (0x08, Cond::Gt),
            (0x04, Cond::Eq),
            (0x02, Cond::Cc),
            (0x01, Cond::Hi),
        ]
        .into_iter()
        .filter(|(bit, _)| instruction.rt() & bit != 0)
        .map(|(_, cond)| Expr::holds(cond, self.width(), a.clone(), b.clone()))
        .collect();
        let Some(test) = tests
            .into_iter()
            .reduce(|all, test| Expr::bin(BinOp::Or, all, test))
        else {
            return false;
        };
        self.leave(
            pc,
            Some((Cond::Ne, 64, test, Expr::number(0))),
            Stmt::trap(),
        )
    }

    /// What a sign extension or a count of zeros makes of `rs`.
    fn extended_or_counted(&self, instruction: &Instruction) -> Expr {
        let rs = instruction.rt();
        let count = |leading: bool, double: bool| {
            let (bits, value) = if double {
                (64, self.operand(rs))
            } else {
                (32, Self::word(rs))
            };
            let operation = if leading {
                Operation::CountLeadingZeros(bits)
            } else {
                Operation::CountTrailingZeros(bits)
            };
            Expr::apply(operation, vec![value])
        };
        match instruction.op {
            Op::Extend(bytes) => sign_extend(self.operand(rs), bytes),
            Op::ExtendShift => Expr::bin(
                BinOp::Shl,
                sign_extend(self.operand(rs), 4),
                Expr::number(instruction.shift6().into()),
            ),
            Op::CountLeadingZeros { double } => count(true, double),
            Op::CountTrailingZeros { double } => count(false, double),
            op => unreachable!("{op:?}"),
        }
    }

    /// The moves to and from the special registers.
    fn special_op(&mut self, instruction: &Instruction, pc: u64) {
        let rt = instruction.rt();
        if instruction.op == Op::MoveFromSpecial {
            let width = if self.wide { 64 } else { 32 };
            match instruction.special() {
                decode::LR => self.write(rt, Expr::reg(LR, width)),
                decode::CTR => self.write(rt, Expr::reg(CTR, width)),
                _ => self.unsupported(instruction, pc, vec![slot(rt)]),
            }
            return;
        }
        match instruction.special() {
            decode::LR => self.assign(LR, self.operand(rt)),
            decode::CTR => self.assign(CTR, self.operand(rt)),
            // The overflow bit and the byte count are not followed.
            decode::XER => {
                let value = Self::word(rt);
                let bit = |shift: u64| {
                    Expr::bin(
                        BinOp::And,
                        Expr::bin(BinOp::Shr, value.clone(), Expr::number(shift)),
                        Expr::number(1),
                    )
                };
                self.assign(CA, bit(29));
                self.assign(SO, bit(31));
            }
            _ => self.unsupported(instruction, pc, vec![CA, SO]),
        }
    }

    fn instruction(&mut self, instruction: &Instruction, pc: u64) -> bool {
        let (rt, ra, rb) = (instruction.rt(), instruction.ra(), instruction.rb());
        let simm = instruction.signed_immediate();
        let uimm = instruction.unsigned_immediate();
        match instruction.op {
            Op::AddImmediate { shifted } => {
                let amount = if shifted { simm << 16 } else { simm };
                let value = match self.base(ra) {
                    None => Expr::number(amount as u64 & self.ones()),
                    Some(value @ Expr::Reg { width: 64, .. }) => {
                        Expr::bin(BinOp::Add, value, Expr::number(amount as u64))
                    }
                    Some(value) => offset_by(value, amount),
                };
                self.write(rt, value);
            }
            Op::AddImmediateCarrying { record } => {
                let a = self.operand(ra);
                let carried = Expr::holds(
                    Cond::Hi,
                    self.width(),
                    a.clone(),
                    Expr::number(!(simm as u64) & self.ones()),
                );
                let held = self.hold(carried);
                self.write(rt, offset_by(a, simm));
                self.assign(CA, held);
                if record {
                    self.record(rt);
                }
            }
            Op::SubtractFromImmediate => {
                let a = self.operand(ra);
                let b = Expr::number(simm as u64 & self.ones());
                let carried = Expr::holds(Cond::Cs, self.width(), b.clone(), a.clone());
                let held = self.hold(carried);
                self.write(rt, Expr::bin(BinOp::Sub, b, a));
                self.assign(CA, held);
            }
            Op::MultiplyImmediate => {
                let value = Expr::bin(BinOp::Mul, self.operand(ra), Expr::number(simm as u64));
                self.write(rt, value);
            }
            Op::Compare { signed, immediate } => {
                // In 64-bit code words compare as their low halves, extended
                // by their kind.
                let words = self.wide && !instruction.compares_doublewords();
                let operand = |register: u8| match (words, signed) {
                    (false, _) => self.operand(register),
                    (true, true) => Self::signed_word(register),
                    (true, false) => Self::word(register),
                };
                let a = operand(ra);
                let b = match (immediate, signed) {
                    (false, _) => operand(rb),
                    (true, true) => Expr::number(simm as u64 & self.ones()),
                    (true, false) => Expr::number(uimm),
                };
                let width = if words && !signed { 32 } else { self.width() };
                self.compare(instruction.field_written(), width, a, b, signed);
            }
            Op::Unknown => {
                self.out.stmts.push(super::undecodable(pc));
                self.singles = 0;
                self.link = None;
                self.condition = None;
            }
            Op::Illegal => {
                self.out.stmts.push(Stmt::trap());
                return true;
            }
            Op::Trap { size, second } => return self.trap(instruction, pc, size, second),
            Op::LogicalImmediate { op, shifted } => {
                let amount = if shifted { uimm << 16 } else { uimm };
                let value = self.operand(rt);
                let result = match op {
                    Logic::Or if amount == 0 => value,
                    Logic::Or => Expr::bin(BinOp::Or, value, Expr::number(amount)),
                    Logic::Xor => Expr::bin(BinOp::Xor, value, Expr::number(amount)),
                    _ => Expr::bin(BinOp::And, value, Expr::number(amount)),
                };
                if op == Logic::Or && amount == 0 && ra == rt {
                    return false;
                }
                let result = match (op, self.read(rt)) {
                    (Logic::Or, frame @ Expr::Reg { width: 64, .. }) if amount == 0 => frame,
                    _ => result,
                };
                self.write(ra, result);
                if op == Logic::And {
                    self.record(ra);
                }
            }
            Op::Arith(op) => self.arith(op, instruction),
            Op::Logical(op) => {
                let (a, b) = (self.operand(rt), self.operand(rb));
                let ones = Expr::number(self.ones());
                let complement = |value: Expr| Expr::bin(BinOp::Xor, value, ones.clone());
                let value = match op {
                    // mr keeps a frame address whole.
                    Logic::Or if rt == rb => self.read(rt),
                    Logic::And => Expr::bin(BinOp::And, a, b),
                    Logic::AndComplement => Expr::bin(BinOp::And, a, complement(b)),
                    Logic::Or => Expr::bin(BinOp::Or, a, b),
                    Logic::OrComplement => Expr::bin(BinOp::Or, a, complement(b)),
                    Logic::Xor => Expr::bin(BinOp::Xor, a, b),
                    Logic::Nand => complement(Expr::bin(BinOp::And, a, b)),
                    Logic::Nor => complement(Expr::bin(BinOp::Or, a, b)),
                    Logic::Equivalent => complement(Expr::bin(BinOp::Xor, a, b)),
                };
                self.write(ra, value);
                if instruction.record() {
                    self.record(ra);
                }
            }
            Op::Shift(shift) => self.shift(shift, instruction),
            Op::Extend(_)
            | Op::ExtendShift
            | Op::CountLeadingZeros { .. }
            | Op::CountTrailingZeros { .. } => {
                let value = self.extended_or_counted(instruction);
                self.write(ra, value);
                if instruction.record() {
                    self.record(ra);
                }
            }
            Op::Modulo { double, signed } => {
                let op = if signed { BinOp::ModS } else { BinOp::ModU };
                let value = if double {
                    super::operation(op, 64, self.operand(ra), self.operand(rb))
                } else {
                    super::operation(op, 32, Self::word(ra), Self::word(rb))
                };
                self.write(rt, value);
            }
            Op::CompareBytes => {
                let value = Expr::apply(
                    Operation::Lanes(decode::LaneOp::Equal, 8),
                    vec![self.operand(rt), self.operand(rb)],
                );
                self.write(ra, value);
            }
            Op::TimeBase => self.unsupported(instruction, pc, vec![slot(rt)]),
            Op::ClearCacheBlock => self.unsupported(instruction, pc, Vec::new()),
            Op::Rotate(rotate) => self.rotate(rotate, instruction),
            Op::Load { .. }
            | Op::Store { .. }
            | Op::LoadReversed { .. }
            | Op::StoreReversed { .. }
            | Op::LoadMultiple
            | Op::StoreMultiple
            | Op::LoadReserved { .. }
            | Op::StoreConditional { .. }
            | Op::FloatLoad { .. }
            | Op::FloatStore { .. }
            | Op::StoreFloatWord => self.load_store(instruction, pc),
            Op::Branch | Op::BranchConditional | Op::BranchToLink | Op::BranchToCount => {
                return self.branch(instruction, pc);
            }
            Op::ConditionLogical(_)
            | Op::MoveConditionField
            | Op::MoveFromCondition
            | Op::MoveToCondition => self.condition_op(instruction),
            Op::MoveFromSpecial | Op::MoveToSpecial => self.special_op(instruction, pc),
            Op::SystemCall => {
                let convention = if self.wide {
                    Convention::SyscallPowerPc64
                } else {
                    Convention::SyscallPowerPc
                };
                self.out
                    .stmts
                    .push(calls::syscall(convention, self.image.isa, None));
            }
            Op::Barrier(barrier) => self.out.fence(match barrier {
                Barrier::Sync if instruction.rt() & 3 == 1 => Ordering::AcqRel,
                // eieio orders the accesses to devices in all pairs too.
                Barrier::Sync | Barrier::EnforceOrder => Ordering::SeqCst,
                // After a branch on a loaded value, no later access comes first.
                Barrier::InstructionSync => Ordering::Acquire,
            }),
            Op::CacheHint => {}
            Op::Select => {
                let first = match self.base(ra) {
                    None => Expr::number(0),
                    Some(_) => self.operand(ra),
                };
                let value = Expr::select(
                    Cond::Ne,
                    64,
                    self.bit(instruction.rc()),
                    Expr::number(0),
                    first,
                    self.operand(rb),
                );
                self.write(rt, value);
            }
            Op::Float { .. }
            | Op::FloatUnary(_)
            | Op::FloatToInteger { .. }
            | Op::IntegerToFloat { .. }
            | Op::FloatCompare { .. }
            | Op::MoveFromFloatStatus
            | Op::MoveToFloatStatus
            | Op::MoveToFloatStatusBit { .. }
            | Op::MoveToFloatStatusImmediate
            | Op::VectorScalarWord { .. }
            | Op::CopySign
            | Op::QuadAdd => {
                let from = self.out.stmts.len();
                self.float_op(instruction, pc);
                if let Some(writes) = self.out.take_unrounded(from) {
                    self.kept = 0;
                    self.unsupported(instruction, pc, writes);
                }
            }
            Op::FloatLoadWord { .. }
            | Op::PopCount { .. }
            | Op::VectorLoad(_)
            | Op::VectorStore(_)
            | Op::MoveFromVector { .. }
            | Op::MoveToVector { .. }
            | Op::VectorFloat(_)
            | Op::VectorFloatCompare { .. }
            | Op::VectorFromInteger { .. }
            | Op::VectorLogical(_)
            | Op::VectorPermuteDoublewords
            | Op::VectorShiftWords
            | Op::VectorShiftBytes
            | Op::VectorShiftWhole { .. }
            | Op::VectorShift { .. }
            | Op::VectorShiftVariable { .. }
            | Op::VectorRotateMask { .. }
            | Op::VectorMergeWords { .. }
            | Op::VectorSplat { .. }
            | Op::VectorSplatImmediate { .. }
            | Op::VectorLanes { .. }
            | Op::VectorPermute
            | Op::VectorPack { .. }
            | Op::VectorElements(_) => {
                let from = self.out.stmts.len();
                if let Op::VectorElements(of) = instruction.op {
                    self.elements(instruction, of, pc);
                } else {
                    self.vector_op(instruction);
                }
                if let Some(writes) = self.out.take_unrounded(from) {
                    self.kept = 0;
                    self.unsupported(instruction, pc, writes);
                }
            }
        }
        false
    }
}

/// The bits from `start` to `end` of a doubleword, numbered from its most
/// significant bit, wrapping around when `start` is past `end`.
pub(crate) fn double_mask(start: u8, end: u8) -> u64 {
    let from = u64::MAX >> (start & 63);
    let to = u64::MAX << (63 - (end & 63));
    if start <= end { from & to } else { from | to }
}

/// `value` rotated left by `amount` within `width` bits, where only the bits
/// of `bits` are kept: a shift alone when they all come from one side.
fn rotated(value: Expr, amount: u8, bits: u64, width: u8) -> Expr {
    let ones = vlk_ir::ir::semantics::mask(u32::from(width));
    let amount = u64::from(amount & (width - 1));
    if amount == 0 {
        return value;
    }
    let shifted_in = (1u64 << amount) - 1;
    if bits & shifted_in == 0 {
        return Expr::bin(BinOp::Shl, value, Expr::number(amount));
    }
    if bits & !shifted_in & ones == 0 {
        return Expr::bin(BinOp::Shr, value, Expr::number(u64::from(width) - amount));
    }
    let rotated = super::rotate(value, Expr::number(amount), width, false);
    if width == 32 { low(rotated) } else { rotated }
}

/// `value` with only `bits` of a register of `width` bits kept, leaving out a
/// mask the value already fits.
fn masked(value: Expr, bits: u64, width: u8) -> Expr {
    let ones = vlk_ir::ir::semantics::mask(u32::from(width));
    let fits = match &value {
        Expr::Bin {
            op: BinOp::Shr,
            rhs,
            lhs,
            ..
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (Expr::Reg { width, .. }, Expr::Const(amount, _)) if *amount < 64 => {
                let held = vlk_ir::ir::semantics::mask(u32::from(*width)) >> amount;
                held & !bits == 0
            }
            _ => false,
        },
        Expr::Bin {
            op: BinOp::Shl,
            rhs,
            ..
        } => {
            matches!(rhs.as_ref(), Expr::Const(amount, _) if *amount < 64 && ones << amount & ones == bits)
        }
        _ => bits == ones,
    };
    if fits {
        value
    } else {
        Expr::bin(BinOp::And, value, Expr::number(bits))
    }
}

pub(super) fn decode_words(
    bytes: &[u8],
    addr: u64,
    variant: Variant,
) -> (Vec<Decoded<Instruction>>, Option<String>) {
    // The zeros a function ends with are no code: a traceback table, whose
    // first word is zero, and padding.
    let code = bytes.len() - bytes.iter().rev().take_while(|byte| **byte == 0).count();
    let bytes = &bytes[..bytes.len().min(code.next_multiple_of(4))];
    let mut decoded = Vec::new();
    for (index, bytes) in bytes.as_chunks::<4>().0.iter().enumerate() {
        let pc = addr.wrapping_add(index as u64 * 4);
        let word = super::word(*bytes, variant.big);
        let instruction = decode::decode(word, variant.wide).unwrap_or(Instruction {
            op: Op::Unknown,
            word,
        });
        decoded.push(Decoded {
            pc,
            next: pc.wrapping_add(4),
            instruction,
        });
    }
    super::known(decoded, |instruction| instruction.op == Op::Unknown)
}

impl Machine for Lifter<'_> {
    type Instruction = Instruction;

    fn used(&mut self, instruction: &Instruction) -> Option<Vec<RegisterIndex>> {
        matches!(instruction.op, Op::TimeBase | Op::MoveFromSpecial).then(Vec::new)
    }

    fn out(&mut self) -> &mut super::Emitter {
        &mut self.out
    }

    fn branch_target(&self, instruction: &Instruction, pc: u64) -> Option<u64> {
        self.target_of(instruction, pc)
            .filter(|_| !instruction.record())
    }

    fn step(&mut self, instruction: &Instruction, pc: u64) -> bool {
        let copied = self.copied.take().filter(|(at, register, _)| {
            at.wrapping_add(4) == pc
                && *register == instruction.rt()
                && matches!(self.out.stmts.last(),
                    Some(Stmt { kind: StmtKind::Assign { dest, .. }, .. }) if dest.index == slot(*register))
        });
        if instruction.op == Op::Rotate(Rotate::WordImmediateMask)
            && let Some((_, _, fields)) = copied
        {
            self.condition_bits(instruction, fields);
            return false;
        }
        if self.saves_for_return(instruction) {
            return false;
        }
        let from = self.out.stmts.len();
        self.kept = 0;
        let ends = self.instruction(instruction, pc);
        let holds = |kept: Option<u8>, written| kept.map(slot) == Some(written);
        let (link, condition) = (self.link, self.condition);
        for stmt in &self.out.stmts[from.min(self.out.stmts.len())..] {
            vlk_ir::ir::visit::for_each_write(stmt, |written| {
                if let Some(register) = written.checked_sub(F0).filter(|register| *register < 32) {
                    self.singles &= !(1 << register);
                }
                if holds(link, written) {
                    self.link = None;
                }
                if holds(condition, written) {
                    self.condition = None;
                }
            });
        }
        self.singles |= self.kept;
        if ends {
            self.link = None;
            self.condition = None;
            self.singles = 0;
        }
        if instruction.op == Op::MoveFromCondition {
            self.copied = Some((pc, instruction.rt(), copied_fields(instruction)));
            self.condition = Some(instruction.rt());
        }
        if instruction.op == Op::MoveFromSpecial && instruction.special() == decode::LR {
            self.link = Some(instruction.rt());
        }
        ends
    }

    fn enter_block(&mut self) {
        self.singles = 0;
    }

    fn finish(&self, blocks: &mut Vec<vlk_ir::ir::Block>) {
        let observed = vlk_ir::ir::temporaries::EXCLUSIVE_OBSERVED;
        super::exclusive_loops::recover(blocks, observed, self.image.isa);
    }

    fn rules(&self) -> Rules {
        if self.wide {
            // Entered at its global entry, a function finds that address in
            // r12; its TOC pointer is in r2 throughout, as the caller
            // restores it after each call.
            let mut at_entry = Known::default();
            at_entry.insert(slot(12), (self.start, Origin::Address));
            if let Some(toc) = self.image.global_pointer {
                at_entry.insert(R2, (toc, Origin::Address));
            }
            return Rules {
                at_entry,
                fixed: &[R2],
                frame: &[SP, R31],
                saved: &[],
                stored_by_calls: Some(if self.image.powerpc_elfv2 { 24 } else { 40 }),
                folds: true,
                calls_through_registers: false,
            };
        }
        Rules {
            at_entry: Known::default(),
            // r30 holds the table of addresses position-independent code
            // reads, once its entry code sets it.
            fixed: &[27],
            frame: &[SP, R31],
            saved: &[27],
            stored_by_calls: None,
            folds: true,
            calls_through_registers: false,
        }
    }
}

#[cfg(test)]
mod tests;
