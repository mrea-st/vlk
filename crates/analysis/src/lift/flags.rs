//! Each condition becomes the comparison that decides it exactly: a subtraction's
//! flags are a comparison of its operands, but a sum's carry and overflow, and the
//! carry a logical operation clears, are not.

use std::cell::Cell;

use vlk_base::target::Isa;
use vlk_ir::ir::semantics::{mask, width};
use vlk_ir::ir::{BinOp, Cond, Expr, Operation, Stmt};
use vlk_types::types::Precision;

#[cfg(test)]
mod smt_tests;

/// The x86 flags as sets, each at its place in the flags register.
pub(super) const CARRY: u16 = 1;
pub(super) const PARITY: u16 = 1 << 2;
pub(super) const ADJUST: u16 = 1 << 4;
pub(super) const ZERO: u16 = 1 << 6;
pub(super) const SIGN: u16 = 1 << 7;
pub(super) const OVERFLOW: u16 = 1 << 11;
pub(super) const ALL: u16 = CARRY | PARITY | ADJUST | ZERO | SIGN | OVERFLOW;

#[derive(Default)]
pub(super) struct State {
    pub pending: Option<Flags>,
    pub touched: bool,
    pub written: bool,
    /// The flags an instruction of the block read that are not known.
    pub wanted: Cell<u16>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Source {
    /// `lhs - rhs`, as a compare or a subtraction sets them.
    Difference,
    /// `lhs + rhs`.
    Sum,
    /// A logical result `lhs`, with carry and overflow cleared.
    Logic,
    /// Only zero and sign follow the result `lhs`; carry and overflow mean
    /// something else (an x86 shift by its width or more, `bsf`).
    Result,
    /// Only the zero flag, as a bit in `lhs`.
    Zero,
    /// A shift's result `lhs`, with the carry the bit `rhs` it shifted out
    /// last. Overflow is unknown on x86; an ARM shift leaves the earlier one,
    /// which `kept_overflow` holds where known.
    Shift,
    /// `lhs - rhs - 1 + carry`, for the incoming carry, one or zero, in
    /// `carry_in`, as Arm's `sbcs` sets them. After a compare of lower
    /// words set that carry, they compare the whole multiword values.
    SubtractWithCarry,
    /// Set to the given N, Z, C and V bits, from high to low (`AArch64`).
    Fixed(u8),
    /// Only the carry is known, equal to the bit `lhs` (x86 `bt`).
    Carry,
    /// Only the carry and the overflow are known, both set when `lhs` is
    /// nonzero (an x86 multiply whose product did not fit).
    CarryOverflow,
    /// A floating-point comparison of `lhs` with `rhs`: x86 `ucomisd`,
    /// `AArch64` `fcmp`.
    FloatCompare(Precision),
    /// Loaded from the byte `lhs` as x86 `sahf` loads them: sign from bit
    /// 7, zero 6, adjust 4, parity 2 and carry 0. Overflow, which the byte
    /// does not hold, is one or zero in `rhs` when known.
    Stored { overflow: bool },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Flags {
    pub source: Source,
    pub lhs: Expr,
    pub rhs: Expr,
    /// The condition these flags hold under, and the flags where it fails: those a
    /// conditional compare names, or the earlier ones where an x86 shift counts zero.
    pub chosen: Option<Choice>,
    /// The x86 flags `source` does not decide though its kind would.
    pub rest: Option<Rest>,
    /// The width the operation computed at, which may be more than its result reads:
    /// a 64-bit `ands` with `0xff` leaves a result whose sign bit is clear.
    pub width: u8,
    /// The overflow, one or zero, that earlier flags set and these leave.
    pub kept_overflow: Option<Expr>,
    /// The incoming carry, one or zero, of a subtraction with carry.
    pub carry_in: Option<Expr>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Choice {
    pub cond: Cond,
    pub width: u8,
    pub lhs: Expr,
    pub rhs: Expr,
    pub otherwise: Box<Flags>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Rest {
    unknown: u16,
    /// The unknown ones the manual leaves undefined.
    undefined: u16,
    /// Those `from` decides.
    kept: u16,
    from: Option<Box<Flags>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Test {
    Always,
    Never,
    /// A comparison of the low bits of two values, as many as the width says.
    Compare(Cond, u8, Expr, Expr),
    /// The flags do not decide it.
    Unknown,
}

impl Flags {
    pub(super) fn byte_tests(&self, isa: Isa) -> [(Test, u32); 5] {
        [
            (self.test(Cond::Mi, isa), 7),
            (self.test(Cond::Eq, isa), 6),
            (self.adjust(), 4),
            (self.parity(true), 2),
            (self.test(Cond::Cc, isa), 0),
        ]
    }

    /// The flags as `lahf` gives them, beside the bits `others`. `unknown` gives the
    /// value of the bit of a flag that is not known.
    pub(super) fn byte(
        &self,
        isa: Isa,
        others: u64,
        mut unknown: impl FnMut(u32) -> Option<Expr>,
    ) -> Option<Expr> {
        self.byte_tests(isa)
            .into_iter()
            .try_fold(Expr::number(others), |byte, (test, bit)| {
                let value = test
                    .select(Expr::number(1 << bit), Expr::number(0))
                    .or_else(|| unknown(bit))?;
                Some(Expr::bin(BinOp::Or, byte, value))
            })
    }

    pub fn difference(width: u8, lhs: Expr, rhs: Expr) -> Self {
        Self::new(Source::Difference, width, lhs, rhs)
    }

    pub fn sum(width: u8, lhs: Expr, rhs: Expr) -> Self {
        Self::new(Source::Sum, width, lhs, rhs)
    }

    pub fn subtract_with_carry(width: u8, lhs: Expr, rhs: Expr, carry: Expr) -> Self {
        Self {
            carry_in: Some(carry),
            ..Self::new(Source::SubtractWithCarry, width, lhs, rhs)
        }
    }

    pub fn logic(width: u8, result: Expr) -> Self {
        Self::new(Source::Logic, width, result, Expr::number(0))
    }

    pub fn result(width: u8, result: Expr) -> Self {
        Self::new(Source::Result, width, result, Expr::number(0))
    }

    pub fn zero(bit: Expr) -> Self {
        Self::of_bits(Source::Zero, bit, Expr::number(0))
    }

    pub fn shift(width: u8, result: Expr, carry: Expr) -> Self {
        Self::new(Source::Shift, width, result, carry)
    }

    pub fn keeping_overflow(self, overflow: Option<Expr>) -> Self {
        Self {
            kept_overflow: overflow,
            ..self
        }
    }

    pub fn float_compare(lhs: Expr, rhs: Expr, precision: Precision) -> Self {
        Self::new(Source::FloatCompare(precision), precision.bits(), lhs, rhs)
    }

    /// Whether the x86 parity flag is set (`even`) or clear: set by an even
    /// count of ones in the result's low byte, and after a floating-point
    /// comparison by a NaN.
    pub fn parity(&self, even: bool) -> Test {
        let set = self.one(PARITY, &|flags| flags.parity(true), &|| match self.source {
            Source::FloatCompare(precision) => {
                holds(Operation::FloatUnordered(precision), &self.lhs, &self.rhs)
            }
            Source::Stored { .. } => bit_set(&self.lhs, 2),
            Source::Difference | Source::Sum | Source::Logic | Source::Shift => {
                let low = Expr::bin(BinOp::And, self.value(), Expr::number(0xff));
                let folded = Expr::bin(
                    BinOp::And,
                    Expr::bin(
                        BinOp::Xor,
                        low.clone(),
                        Expr::bin(BinOp::Shr, low, Expr::number(4)),
                    ),
                    Expr::number(0xf),
                );
                // Bit n of 0x9669 is set when n has an even count of ones.
                bit_set(&Expr::bin(BinOp::Shr, Expr::number(0x9669), folded), 0)
            }
            _ => Test::Unknown,
        });
        if even { set } else { not(set) }
    }

    /// Whether the x86 adjust flag is set: by a carry or borrow out of the
    /// result's low four bits.
    pub fn adjust(&self) -> Test {
        self.one(ADJUST, &Flags::adjust, &|| match self.source {
            Source::FloatCompare(_) => Test::Never,
            Source::Stored { .. } => bit_set(&self.lhs, 4),
            Source::Difference | Source::Sum => {
                let operands = Expr::bin(BinOp::Xor, self.lhs.clone(), self.rhs.clone());
                bit_set(&Expr::bin(BinOp::Xor, operands, self.value()), 4)
            }
            _ => Test::Unknown,
        })
    }

    /// The test `ask` of the flag `flag`, which `own` answers from the source.
    fn one(&self, flag: u16, ask: &dyn Fn(&Flags) -> Test, own: &dyn Fn() -> Test) -> Test {
        let own = match &self.rest {
            Some(rest) if rest.unknown & flag != 0 => Test::Unknown,
            Some(Rest {
                kept,
                from: Some(from),
                ..
            }) if kept & flag != 0 => ask(from),
            _ => own(),
        };
        self.choose(flag, own, ask)
    }

    /// `own` where these flags hold, and what `ask` finds in the others where they do not.
    /// Where those leave what the test reads undefined, any answer is right there.
    fn choose(&self, read: u16, own: Test, ask: &dyn Fn(&Flags) -> Test) -> Test {
        let Some(choice) = &self.chosen else {
            return own;
        };
        if read & !choice.otherwise.undefined() == 0 {
            return own;
        }
        let when = Test::Compare(
            choice.cond,
            choice.width,
            choice.lhs.clone(),
            choice.rhs.clone(),
        );
        match ask(&choice.otherwise) {
            Test::Always => not(both(when, not(own))),
            Test::Never => both(when, own),
            other => {
                let bit = |test: Test| test.select(Expr::number(1), Expr::number(0));
                let (Some(own), Some(other)) = (bit(own), bit(other)) else {
                    return Test::Unknown;
                };
                // Where the count is zero comes first.
                let chosen = if choice.cond == Cond::Ne {
                    not(when).select(other, own)
                } else {
                    when.select(own, other)
                };
                chosen.map_or(Test::Unknown, |chosen| nonzero(&chosen))
            }
        }
    }

    fn value(&self) -> Expr {
        let op = match self.source {
            Source::Difference => BinOp::Sub,
            Source::Sum => BinOp::Add,
            _ => return self.lhs.clone(),
        };
        Expr::bin(op, self.lhs.clone(), self.rhs.clone())
    }

    pub fn stored(byte: Expr, overflow: Option<Expr>) -> Self {
        let known = overflow.is_some();
        Self::of_bits(
            Source::Stored { overflow: known },
            byte,
            overflow.unwrap_or(Expr::number(0)),
        )
    }

    /// The flags that bits 31 to 28 of `status` hold, as a status register of ARM has them.
    pub fn of_status(status: &Expr) -> Self {
        let bit = |at| {
            let shifted = Expr::bin(BinOp::Shr, status.clone(), Expr::number(at));
            Expr::bin(BinOp::And, shifted, Expr::number(1))
        };
        // N and Z at bits 7 and 6, and the carry inverted.
        let byte = Expr::bin(
            BinOp::Or,
            Expr::bin(
                BinOp::And,
                Expr::bin(BinOp::Shr, status.clone(), Expr::number(24)),
                Expr::number(0xc0),
            ),
            Expr::bin(BinOp::Xor, bit(29), Expr::number(1)),
        );
        Self::stored(byte, Some(bit(28)))
    }

    /// The carry a bit test leaves; it keeps the zero flag.
    pub fn bit_tested(bit: Expr, earlier: Option<&Flags>) -> Self {
        Self::carry(bit)
            .without(ALL & !(CARRY | ZERO))
            .keeping(ZERO, earlier)
    }

    /// The carry and overflow of a multiplication, one where the product lost its high part.
    pub fn product(lost: Expr) -> Self {
        Self::carry_overflow(lost).without(ALL & !(CARRY | OVERFLOW))
    }

    pub fn carry_if_known(carry: Option<Expr>) -> Self {
        match carry {
            Some(carry) => Self::carry(carry),
            None => Self::carry(Expr::number(0)).lacking(CARRY, 0),
        }
    }

    /// The overflow alone, one or zero.
    pub fn overflow(bit: Expr) -> Self {
        Self::stored(Expr::number(0), Some(bit)).without(ALL & !OVERFLOW)
    }

    /// These flags but `undefined`, which the manual says the instruction leaves so.
    pub fn without(self, undefined: u16) -> Self {
        self.lacking(undefined, undefined)
    }

    /// These flags but `unknown`, of which the manual leaves `undefined` undefined.
    pub fn lacking(mut self, unknown: u16, undefined: u16) -> Self {
        let rest = self.rest.get_or_insert(Rest {
            unknown: 0,
            undefined: 0,
            kept: 0,
            from: None,
        });
        rest.unknown |= unknown;
        rest.undefined |= undefined;
        self
    }

    /// The x86 flags that are not known although the kind of the source decides them.
    pub fn unknown(&self) -> u16 {
        self.rest.as_ref().map_or(0, |rest| rest.unknown)
    }

    /// The flags the manual leaves undefined.
    pub fn undefined(&self) -> u16 {
        let source = match self.source {
            Source::Logic | Source::Shift => ADJUST,
            _ => 0,
        };
        let own = self
            .rest
            .as_ref()
            .map_or(source, |rest| source & !rest.kept | rest.undefined);
        self.chosen
            .as_ref()
            .map_or(own, |choice| own & choice.otherwise.undefined())
    }

    /// These flags but `kept`, which stay as `earlier` has them: unknown where it does
    /// not decide them.
    pub fn keeping(self, kept: u16, earlier: Option<&Flags>) -> Self {
        let (known, from) = earlier.and_then(|flags| flags.only(kept)).unzip();
        let known = known.unwrap_or(0);
        let lost = kept & !known;
        let undefined = lost & earlier.map_or(0, Flags::undefined);
        let mut flags = self.lacking(lost, undefined);
        if let Some(rest) = &mut flags.rest {
            debug_assert!(
                rest.from.is_none(),
                "flags of one instruction are kept once"
            );
            rest.kept = known;
            rest.from = from.map(Box::new);
        }
        flags
    }

    /// These flags unless the count in the low byte `count` is zero, where they stay as
    /// `earlier` has them.
    pub fn unless_zero(self, count: Expr, earlier: Option<&Flags>) -> Option<Self> {
        Some(Self {
            chosen: Some(Choice {
                cond: Cond::Ne,
                width: 8,
                lhs: count,
                rhs: Expr::number(0),
                otherwise: Box::new(earlier?.clone()),
            }),
            ..self
        })
    }

    /// The least of these flags that decides what they decide of `flags`, and which
    /// those are.
    fn only(&self, flags: u16) -> Option<(u16, Flags)> {
        if self.chosen.is_some() {
            return Some((flags, self.clone()));
        }
        let (unknown, undefined, kept) = match &self.rest {
            Some(rest) => (rest.unknown, rest.undefined, rest.kept),
            None => (0, 0, 0),
        };
        let own = flags & self.source.decides() & !(unknown | kept);
        let from = self
            .rest
            .as_ref()
            .and_then(|rest| rest.from.as_ref()?.only(flags & rest.kept));
        if own == 0 {
            return from;
        }
        let (known, from) = from.unzip();
        let known = known.unwrap_or(0);
        let rest = Rest {
            unknown: unknown | kept & !known,
            undefined,
            kept: known,
            from: from.map(Box::new),
        };
        let least = Flags {
            rest: (rest.unknown | rest.kept != 0).then_some(rest),
            ..self.clone()
        };
        Some((own | known, least))
    }

    /// The same flags as a stored byte and overflow.
    pub fn settled(&self, isa: Isa) -> Self {
        let mut unknown = 0;
        let byte = self.byte(isa, 0, |bit| {
            unknown |= 1 << bit;
            Some(Expr::number(0))
        });
        let byte = byte.expect("every flag has a value");
        let overflow = self
            .test(Cond::Vs, isa)
            .select(Expr::number(1), Expr::number(0));
        if overflow.is_none() {
            unknown |= OVERFLOW;
        }
        Self::stored(byte, overflow).lacking(unknown, self.undefined())
    }

    pub fn carry(bit: Expr) -> Self {
        Self::of_bits(Source::Carry, bit, Expr::number(0))
    }

    pub fn carry_overflow(lost: Expr) -> Self {
        Self::of_bits(Source::CarryOverflow, lost, Expr::number(0))
    }

    pub fn fixed(nzcv: u8) -> Self {
        Self::of_bits(Source::Fixed(nzcv), Expr::number(0), Expr::number(0))
    }

    /// Flags kept as bits, with zeros above them.
    fn of_bits(source: Source, lhs: Expr, rhs: Expr) -> Self {
        Self::new(source, 64, lhs, rhs)
    }

    /// The flags an operation of `width` bits sets.
    fn new(source: Source, width: u8, lhs: Expr, rhs: Expr) -> Self {
        Self {
            source,
            width,
            lhs,
            rhs,
            chosen: None,
            rest: None,
            kept_overflow: None,
            carry_in: None,
        }
    }

    /// These flags when `earlier` holds, and `otherwise` when it does not,
    /// as a conditional compare sets them; None when `earlier` is unknown.
    pub fn chosen_by(self, earlier: Test, otherwise: u8) -> Option<Self> {
        match earlier {
            Test::Always => Some(self),
            Test::Never => Some(Self::fixed(otherwise)),
            Test::Compare(cond, width, lhs, rhs) => Some(Self {
                chosen: Some(Choice {
                    cond,
                    width,
                    lhs,
                    rhs,
                    otherwise: Box::new(Self::fixed(otherwise)),
                }),
                ..self
            }),
            Test::Unknown => None,
        }
    }

    /// The same flags with each operand read from a `FLAG_CARRIED` register
    /// of its width, and the operands those registers receive.
    pub fn carried(&self) -> (Flags, Vec<Expr>) {
        let mut template = self.clone();
        let mut values = Vec::new();
        for (slot, (operand, width)) in vlk_ir::ir::FLAG_CARRIED
            .into_iter()
            .zip(template.operands_mut())
        {
            values.push(std::mem::replace(operand, Expr::reg(slot, width)));
        }
        (template, values)
    }

    /// Every expression the flags read, with how many of its low bits they read.
    pub fn operands_mut(&mut self) -> Vec<(&mut Expr, u8)> {
        let mut operands = Vec::new();
        if !matches!(self.source, Source::Fixed(_)) {
            operands.extend([&mut self.lhs, &mut self.rhs].map(|operand| (operand, self.width)));
        }
        if let Some(choice) = &mut self.chosen {
            operands
                .extend([&mut choice.lhs, &mut choice.rhs].map(|operand| (operand, choice.width)));
            operands.extend(choice.otherwise.operands_mut());
        }
        // A flag is zero or one.
        let kept = self.kept_overflow.iter_mut().chain(&mut self.carry_in);
        operands.extend(kept.map(|flag| (flag, 64)));
        if let Some(from) = self.rest.as_mut().and_then(|rest| rest.from.as_mut()) {
            operands.extend(from.operands_mut());
        }
        operands
    }

    /// `cond` under these flags. Conditions are named as after a compare,
    /// so on x86, whose carry is a borrow, `Cs` is "above or equal".
    pub fn test(&self, cond: Cond, isa: Isa) -> Test {
        let read = flags_read(cond);
        if let Some(choice) = &self.chosen
            && read.count_ones() > 1
            && read & choice.otherwise.undefined() != 0
        {
            return of_single_flags(cond, &|cond| self.test(cond, isa));
        }
        self.choose(read, self.under_rest(cond, isa), &|flags| {
            flags.test(cond, isa)
        })
    }

    /// `cond` under the source's flags and the rest.
    fn under_rest(&self, cond: Cond, isa: Isa) -> Test {
        let Some(rest) = &self.rest else {
            return self.own_test(cond, isa);
        };
        let read = flags_read(cond);
        match &rest.from {
            _ if read & (rest.unknown | rest.kept) == 0 => self.own_test(cond, isa),
            Some(from) if read & !rest.kept == 0 => from.test(cond, isa),
            _ if read.count_ones() == 1 => Test::Unknown,
            _ => of_single_flags(cond, &|cond| self.under_rest(cond, isa)),
        }
    }

    fn own_test(&self, cond: Cond, isa: Isa) -> Test {
        let (a, b) = (&self.lhs, &self.rhs);
        let compare = |cond, lhs: &Expr, rhs: &Expr| {
            Test::Compare(cond, self.width, lhs.clone(), rhs.clone())
        };
        let zero = Expr::number(0);
        match self.source {
            Source::Zero => match cond {
                Cond::Eq => compare(Cond::Ne, a, &zero),
                Cond::Ne => compare(Cond::Eq, a, &zero),
                _ => Test::Unknown,
            },
            Source::CarryOverflow => match cond {
                Cond::Cc | Cond::Vs => compare(Cond::Ne, a, &zero),
                Cond::Cs | Cond::Vc => compare(Cond::Eq, a, &zero),
                _ => Test::Unknown,
            },
            Source::Carry => {
                // On x86 "below" asks for a set carry, on AArch64 `hs`.
                let set = if carry_is_borrow(isa) {
                    Cond::Cc
                } else {
                    Cond::Cs
                };
                if cond == set {
                    compare(Cond::Ne, a, &zero)
                } else if cond == set.invert() {
                    compare(Cond::Eq, a, &zero)
                } else {
                    Test::Unknown
                }
            }
            Source::FloatCompare(precision) => float_test(a, b, precision, cond, isa),
            Source::Stored { overflow } => stored_test(a, b, overflow, cond),
            Source::Fixed(nzcv) => {
                if fixed_holds(cond, nzcv) {
                    Test::Always
                } else {
                    Test::Never
                }
            }
            Source::Difference => {
                let difference = || Expr::bin(BinOp::Sub, a.clone(), b.clone());
                // Overflow when the operands differ in sign and the
                // difference differs from the first.
                let overflow = || {
                    Expr::bin(
                        BinOp::And,
                        Expr::bin(BinOp::Xor, a.clone(), b.clone()),
                        Expr::bin(BinOp::Xor, a.clone(), difference()),
                    )
                };
                match (cond, b) {
                    (Cond::Mi, Expr::Const(0, _)) => compare(Cond::Lt, a, b),
                    (Cond::Pl, Expr::Const(0, _)) => compare(Cond::Ge, a, b),
                    (Cond::Mi, _) => Test::Compare(Cond::Lt, self.width, difference(), zero),
                    (Cond::Pl, _) => Test::Compare(Cond::Ge, self.width, difference(), zero),
                    (Cond::Vs, _) => Test::Compare(Cond::Lt, self.width, overflow(), zero),
                    (Cond::Vc, _) => Test::Compare(Cond::Ge, self.width, overflow(), zero),
                    _ => compare(cond, a, b),
                }
            }
            // The result reads narrower than the operation computed it: its
            // sign bit, that of the operation, is clear.
            Source::Logic
                if u32::from(self.width) > width(a)
                    && matches!(
                        cond,
                        Cond::Mi | Cond::Pl | Cond::Lt | Cond::Ge | Cond::Gt | Cond::Le
                    ) =>
            {
                match cond {
                    Cond::Mi | Cond::Lt => Test::Never,
                    Cond::Pl | Cond::Ge => Test::Always,
                    Cond::Gt => compare(Cond::Ne, a, &zero),
                    _ => compare(Cond::Eq, a, &zero),
                }
            }
            Source::Shift if !matches!(isa, Isa::I386 | Isa::X86_64) => {
                shift_test(a, b, self.kept_overflow.as_ref(), self.width, cond)
            }
            Source::Logic | Source::Result | Source::Shift => {
                let sign = |cond| match cond {
                    Cond::Mi => Cond::Lt,
                    Cond::Pl => Cond::Ge,
                    other => other,
                };
                match cond {
                    Cond::Eq | Cond::Ne | Cond::Mi | Cond::Pl => compare(sign(cond), a, &zero),
                    // On x86, where "below" asks for a set carry.
                    Cond::Cc if self.source == Source::Shift => compare(Cond::Ne, b, &zero),
                    Cond::Cs if self.source == Source::Shift => compare(Cond::Eq, b, &zero),
                    Cond::Hi | Cond::Ls if self.source == Source::Shift => {
                        let above = both(
                            Test::Compare(Cond::Eq, self.width, b.clone(), zero.clone()),
                            Test::Compare(Cond::Ne, self.width, a.clone(), zero),
                        );
                        if cond == Cond::Hi { above } else { not(above) }
                    }
                    _ if self.source != Source::Logic => Test::Unknown,
                    Cond::Vs => Test::Never,
                    Cond::Vc => Test::Always,
                    Cond::Ge | Cond::Lt | Cond::Gt | Cond::Le => compare(cond, a, &zero),
                    // The carry is clear. Where it is a borrow that passes
                    // "above or equal", and "above" asks for nonzero; where
                    // it is "no borrow", `hs` and `hi` fail.
                    Cond::Cs if carry_is_borrow(isa) => Test::Always,
                    Cond::Cc if carry_is_borrow(isa) => Test::Never,
                    Cond::Hi if carry_is_borrow(isa) => compare(Cond::Ne, a, &zero),
                    Cond::Ls if carry_is_borrow(isa) => compare(Cond::Eq, a, &zero),
                    Cond::Cc | Cond::Ls => Test::Always,
                    _ => Test::Never,
                }
            }
            Source::Sum => sum(a, b, self.width, cond, isa),
            Source::SubtractWithCarry => match &self.carry_in {
                Some(carry) => subtract_with_carry(a, b, carry, self.width, cond),
                None => Test::Unknown,
            },
        }
    }
}

impl Source {
    /// The x86 flags this decides.
    fn decides(self) -> u16 {
        match self {
            Source::Difference | Source::Sum | Source::FloatCompare(_) => ALL,
            Source::Stored { overflow: true } => ALL,
            Source::Stored { overflow: false } => ALL & !OVERFLOW,
            Source::Logic => ALL & !ADJUST,
            Source::Shift => CARRY | PARITY | ZERO | SIGN,
            Source::Result => ZERO | SIGN,
            Source::Zero => ZERO,
            Source::Carry => CARRY,
            Source::CarryOverflow => CARRY | OVERFLOW,
            Source::SubtractWithCarry | Source::Fixed(_) => 0,
        }
    }
}

/// `cond`, which reads several flags, from the test `flag` of each.
fn of_single_flags(cond: Cond, flag: &dyn Fn(Cond) -> Test) -> Test {
    let above = || both(not(flag(Cond::Cc)), not(flag(Cond::Eq)));
    let not_less = || same(flag(Cond::Mi), flag(Cond::Vs));
    let greater = || both(not(flag(Cond::Eq)), not_less());
    match cond {
        Cond::Hi => above(),
        Cond::Ls => not(above()),
        Cond::Ge => not_less(),
        Cond::Lt => not(not_less()),
        Cond::Gt => greater(),
        _ => not(greater()),
    }
}

/// The flags `cond` reads, at the places of the x86 ones.
pub(super) fn flags_read(cond: Cond) -> u16 {
    match cond {
        Cond::Eq | Cond::Ne => ZERO,
        Cond::Cs | Cond::Cc => CARRY,
        Cond::Mi | Cond::Pl => SIGN,
        Cond::Vs | Cond::Vc => OVERFLOW,
        Cond::Hi | Cond::Ls => CARRY | ZERO,
        Cond::Ge | Cond::Lt => SIGN | OVERFLOW,
        Cond::Gt | Cond::Le => ZERO | SIGN | OVERFLOW,
    }
}

/// Whether a subtraction leaves a borrow in the carry flag, as on x86, so
/// that the conditions, named as after a compare, read it inverted; Arm
/// sets it on no borrow.
fn carry_is_borrow(isa: Isa) -> bool {
    matches!(isa, Isa::I386 | Isa::X86_64)
}

/// A comparison of a few bits, or of a truth value, with zeros above them.
pub(super) fn compared(cond: Cond, lhs: Expr, rhs: Expr) -> Test {
    Test::Compare(cond, 64, lhs, rhs)
}

fn bit_set(value: &Expr, bit: u64) -> Test {
    let shifted = match bit {
        0 => value.clone(),
        _ => Expr::bin(BinOp::Shr, value.clone(), Expr::number(bit)),
    };
    nonzero(&Expr::bin(BinOp::And, shifted, Expr::number(1)))
}

fn nonzero(value: &Expr) -> Test {
    match value {
        Expr::Const(0, _) => Test::Never,
        Expr::Const(..) => Test::Always,
        _ => compared(Cond::Ne, value.clone(), Expr::number(0)),
    }
}

/// `cond` after `a - b - 1 + carry` at `bits`, for a carry of one or zero.
/// The borrow out, and the sign where it differs from the overflow, are
/// those of the exact difference `a - b - borrow`: it is negative when `a`
/// is below `b`, or equal to it with a borrow in.
fn subtract_with_carry(a: &Expr, b: &Expr, carry: &Expr, width: u8, cond: Cond) -> Test {
    let zero = || Expr::number(0);
    let result = Expr::bin(
        BinOp::Sub,
        Expr::bin(BinOp::Sub, a.clone(), b.clone()),
        Expr::bin(BinOp::Xor, carry.clone(), Expr::number(1)),
    )
    .low(width);
    let is_zero = || Test::Compare(Cond::Eq, width, result.clone(), zero());
    let below = |cond| {
        let borrowed = both(
            Test::Compare(Cond::Eq, width, a.clone(), b.clone()),
            Test::Compare(Cond::Eq, width, carry.clone(), zero()),
        );
        not(both(
            not(Test::Compare(cond, width, a.clone(), b.clone())),
            not(borrowed),
        ))
    };
    // Overflow when the operands differ in sign and the result differs
    // from the first.
    let overflow = || {
        Test::Compare(
            Cond::Lt,
            width,
            Expr::bin(
                BinOp::And,
                Expr::bin(BinOp::Xor, a.clone(), b.clone()),
                Expr::bin(BinOp::Xor, a.clone(), result.clone()),
            ),
            zero(),
        )
    };
    let above = |cond| both(not(below(cond)), not(is_zero()));
    match cond {
        Cond::Eq => is_zero(),
        Cond::Ne => not(is_zero()),
        Cond::Mi => Test::Compare(Cond::Lt, width, result.clone(), zero()),
        Cond::Pl => Test::Compare(Cond::Ge, width, result.clone(), zero()),
        Cond::Vs => overflow(),
        Cond::Vc => not(overflow()),
        Cond::Cc => below(Cond::Cc),
        Cond::Cs => not(below(Cond::Cc)),
        Cond::Lt => below(Cond::Lt),
        Cond::Ge => not(below(Cond::Lt)),
        Cond::Hi => above(Cond::Cc),
        Cond::Ls => not(above(Cond::Cc)),
        Cond::Gt => above(Cond::Lt),
        Cond::Le => not(above(Cond::Lt)),
    }
}

/// `cond` after an ARM shift whose result is `result` and carry the bit
/// `carry`, with the overflow left as `overflow` says.
fn shift_test(result: &Expr, carry: &Expr, overflow: Option<&Expr>, width: u8, cond: Cond) -> Test {
    let zero = || Expr::number(0);
    let negative = || Test::Compare(Cond::Lt, width, result.clone(), zero());
    let is_zero = || Test::Compare(Cond::Eq, width, result.clone(), zero());
    let carry_set = || Test::Compare(Cond::Ne, width, carry.clone(), zero());
    let above = || both(carry_set(), not(is_zero()));
    let Some(overflow) = overflow else {
        return match cond {
            Cond::Eq => is_zero(),
            Cond::Ne => not(is_zero()),
            Cond::Cs => carry_set(),
            Cond::Cc => not(carry_set()),
            Cond::Mi => negative(),
            Cond::Pl => not(negative()),
            Cond::Hi => above(),
            Cond::Ls => not(above()),
            _ => Test::Unknown,
        };
    };
    let sign = Expr::bin(
        BinOp::And,
        Expr::bin(
            BinOp::Shr,
            result.clone(),
            Expr::number(u64::from(width - 1)),
        ),
        Expr::number(1),
    );
    let sign_is_overflow = || Test::Compare(Cond::Eq, width, sign.clone(), overflow.clone());
    let greater = || both(not(is_zero()), sign_is_overflow());
    match cond {
        Cond::Vs => Test::Compare(Cond::Ne, width, overflow.clone(), zero()),
        Cond::Vc => Test::Compare(Cond::Eq, width, overflow.clone(), zero()),
        Cond::Ge => sign_is_overflow(),
        Cond::Lt => not(sign_is_overflow()),
        Cond::Gt => greater(),
        Cond::Le => not(greater()),
        _ => shift_test(result, carry, None, width, cond),
    }
}

fn stored_test(byte: &Expr, overflow: &Expr, known: bool, cond: Cond) -> Test {
    let zero = || Expr::number(0);
    let sign = || {
        Expr::bin(
            BinOp::And,
            Expr::bin(BinOp::Shr, byte.clone(), Expr::number(7)),
            Expr::number(1),
        )
    };
    // Neither carry nor zero: "above".
    let above = compared(
        Cond::Eq,
        Expr::bin(BinOp::And, byte.clone(), Expr::number(0x41)),
        zero(),
    );
    let sign_is_overflow = || compared(Cond::Eq, sign(), overflow.clone());
    let greater = || both(not(bit_set(byte, 6)), sign_is_overflow());
    match cond {
        Cond::Eq => bit_set(byte, 6),
        Cond::Ne => not(bit_set(byte, 6)),
        Cond::Cc => bit_set(byte, 0),
        Cond::Cs => not(bit_set(byte, 0)),
        Cond::Mi => bit_set(byte, 7),
        Cond::Pl => not(bit_set(byte, 7)),
        Cond::Hi => above,
        Cond::Ls => not(above),
        _ if !known => Test::Unknown,
        Cond::Vs => nonzero(overflow),
        Cond::Vc => not(nonzero(overflow)),
        Cond::Ge => sign_is_overflow(),
        Cond::Lt => not(sign_is_overflow()),
        Cond::Gt => greater(),
        Cond::Le => not(greater()),
    }
}

fn holds(op: Operation, a: &Expr, b: &Expr) -> Test {
    compared(
        Cond::Ne,
        Expr::apply(op, vec![a.clone(), b.clone()]),
        Expr::number(0),
    )
}

/// `cond` after comparing the floats `a` and `b`. On x86 a NaN sets zero,
/// parity and carry, and a smaller `a` the carry, while sign and overflow
/// are clear; on `AArch64` a smaller `a` sets N, an equal one Z and C, a
/// larger one C, and a NaN C and V.
fn float_test(a: &Expr, b: &Expr, precision: Precision, cond: Cond, isa: Isa) -> Test {
    let less = |x, y| holds(Operation::FloatLess(precision), x, y);
    let less_equal = |x, y| holds(Operation::FloatLessEqual(precision), x, y);
    let equal = holds(Operation::FloatEqual(precision), a, b);
    let unordered = holds(Operation::FloatUnordered(precision), a, b);
    let equal_or_unordered = || not(both(not(equal.clone()), not(unordered.clone())));
    match isa {
        Isa::I386 | Isa::X86_64 => match cond {
            Cond::Eq | Cond::Le => equal_or_unordered(),
            Cond::Ne | Cond::Gt => not(equal_or_unordered()),
            Cond::Cc => not(less_equal(b, a)),
            Cond::Cs => less_equal(b, a),
            Cond::Hi => less(b, a),
            Cond::Ls => not(less(b, a)),
            Cond::Mi | Cond::Vs | Cond::Lt => Test::Never,
            Cond::Pl | Cond::Vc | Cond::Ge => Test::Always,
        },
        _ => match cond {
            Cond::Eq => equal,
            Cond::Ne => not(equal),
            Cond::Cc | Cond::Mi => less(a, b),
            Cond::Cs | Cond::Pl => not(less(a, b)),
            Cond::Vs => unordered,
            Cond::Vc => not(unordered),
            Cond::Hi => not(less_equal(a, b)),
            Cond::Ls => less_equal(a, b),
            Cond::Ge => less_equal(b, a),
            Cond::Lt => not(less_equal(b, a)),
            Cond::Gt => less(b, a),
            Cond::Le => not(less(b, a)),
        },
    }
}

fn sum(a: &Expr, b: &Expr, width: u8, cond: Cond, isa: Isa) -> Test {
    let all = mask(u32::from(width));
    let lowest = 1u64 << (width - 1);
    let s = Expr::bin(BinOp::Add, a.clone(), b.clone());
    if let Expr::Const(c, _) = b {
        let c = c & all;
        // Adding zero carries nothing and cannot overflow: the flags are
        // those of a compare with zero where the carry is a borrow, and of
        // a logical result where it is not.
        if c == 0 {
            let flags = if carry_is_borrow(isa) {
                Flags::difference(width, a.clone(), Expr::number(0))
            } else {
                Flags::logic(width, a.clone())
            };
            return flags.test(cond, isa);
        }
        // `a + c` against zero is `a` against `-c`, which fits unless `c`
        // is the lowest signed value.
        if c != lowest {
            let negated = Expr::number(c.wrapping_neg() & all);
            let cond = match (isa, cond) {
                (_, Cond::Mi) => return Test::Compare(Cond::Lt, width, s, Expr::number(0)),
                (_, Cond::Pl) => return Test::Compare(Cond::Ge, width, s, Expr::number(0)),
                (_, Cond::Vs | Cond::Vc) => cond,
                // On x86 the carry of a sum is set when `a >= -c`, which
                // fails "above or equal" and "above".
                (_, Cond::Cs | Cond::Hi) if carry_is_borrow(isa) => Cond::Cc,
                (_, Cond::Cc | Cond::Ls) if carry_is_borrow(isa) => Cond::Cs,
                (_, other) => other,
            };
            if !matches!(cond, Cond::Vs | Cond::Vc) {
                return Test::Compare(cond, width, a.clone(), negated);
            }
        }
    }
    let zero = || Expr::number(0);
    let negated = match b {
        Expr::Const(c, _) => Expr::number(c.wrapping_neg() & all),
        _ => Expr::bin(BinOp::Sub, zero(), b.clone()),
    };
    let is_zero = Test::Compare(Cond::Eq, width, a.clone(), negated);
    // A carry out of the sum: `a > ~b`.
    let inverted = Expr::bin(BinOp::Xor, b.clone(), Expr::number(all));
    let carry = Test::Compare(Cond::Hi, width, a.clone(), inverted);
    // The flags' carry: set by a carry on AArch64, clear on x86.
    let carry_flag = if carry_is_borrow(isa) {
        not(carry)
    } else {
        carry
    };
    // Overflow when both operands differ in sign from the sum.
    let overflow_bits = Expr::bin(
        BinOp::And,
        Expr::bin(BinOp::Xor, a.clone(), s.clone()),
        Expr::bin(BinOp::Xor, b.clone(), s.clone()),
    );
    let overflow = Test::Compare(Cond::Lt, width, overflow_bits.clone(), zero());
    // Sign equal to overflow: the sum before wrapping is not negative.
    let not_negative = Test::Compare(
        Cond::Ge,
        width,
        Expr::bin(BinOp::Xor, s.clone(), overflow_bits),
        zero(),
    );
    match cond {
        Cond::Eq => is_zero,
        Cond::Ne => not(is_zero),
        Cond::Mi => Test::Compare(Cond::Lt, width, s, zero()),
        Cond::Pl => Test::Compare(Cond::Ge, width, s, zero()),
        Cond::Vs => overflow,
        Cond::Vc => not(overflow),
        Cond::Cs => carry_flag,
        Cond::Cc => not(carry_flag),
        Cond::Hi => both(carry_flag, not(is_zero)),
        Cond::Ls => not(both(carry_flag, not(is_zero))),
        Cond::Ge => not_negative,
        Cond::Lt => not(not_negative),
        Cond::Gt => both(not(is_zero), not_negative),
        Cond::Le => not(both(not(is_zero), not_negative)),
    }
}

/// One when `a + b + carry` carries out of `bits`, for a carry of one or zero.
pub(super) fn carry_out(a: &Expr, b: &Expr, carry: Expr, width: u8) -> Expr {
    let inverted = Expr::bin(BinOp::Xor, b.clone(), Expr::number(mask(u32::from(width))));
    let beyond = |cond| truth(Test::Compare(cond, width, a.clone(), inverted.clone()));
    choose(carry, beyond(Cond::Cs), beyond(Cond::Hi))
}

/// The flags Arm's `AddWithCarry` sets from `a + addend + carry`, for a
/// carry of one or zero, whose `bits`-bit result is `result`: those of
/// `adcs`, and of `sbcs` with the complement of its second operand.
pub(super) fn add_with_carry(
    a: &Expr,
    addend: &Expr,
    carry: Expr,
    result: &Expr,
    width: u8,
) -> Flags {
    let carry = carry_out(a, addend, carry, width);
    let zero = Test::Compare(Cond::Eq, width, result.clone(), Expr::number(0))
        .select(Expr::number(64), Expr::number(0))
        .expect("a comparison is decided");
    let sign = Expr::bin(
        BinOp::And,
        Expr::bin(
            BinOp::Shr,
            result.clone(),
            Expr::number(u64::from(width - 8)),
        ),
        Expr::number(128),
    );
    // Overflow when both operands differ in sign from the result.
    let overflow = Expr::bin(
        BinOp::Shr,
        Expr::bin(
            BinOp::And,
            Expr::bin(BinOp::Xor, a.clone(), result.clone()),
            Expr::bin(BinOp::Xor, addend.clone(), result.clone()),
        ),
        Expr::number(u64::from(width - 1)),
    );
    // The stored byte keeps the carry as x86 does, inverted.
    let byte = Expr::bin(
        BinOp::Or,
        Expr::bin(BinOp::Or, zero, sign),
        Expr::bin(BinOp::Xor, carry, Expr::number(1)),
    );
    Flags::stored(byte, Some(overflow))
}

/// One when `a - b - borrow` borrows, for a borrow of one or zero.
pub(super) fn borrow_out(a: &Expr, b: &Expr, borrow: Expr, width: u8) -> Expr {
    let below = |cond| truth(Test::Compare(cond, width, a.clone(), b.clone()));
    choose(borrow, below(Cond::Ls), below(Cond::Cc))
}

fn choose(bit: Expr, then: Expr, els: Expr) -> Expr {
    Expr::select(Cond::Ne, 64, bit, Expr::number(0), then, els)
}

fn truth(test: Test) -> Expr {
    test.select(Expr::number(1), Expr::number(0))
        .expect("a decided test")
}

fn not(test: Test) -> Test {
    match test {
        Test::Always => Test::Never,
        Test::Never => Test::Always,
        Test::Compare(cond, width, lhs, rhs) => Test::Compare(cond.invert(), width, lhs, rhs),
        Test::Unknown => Test::Unknown,
    }
}

fn both(first: Test, second: Test) -> Test {
    match (first, second) {
        (Test::Never, _) | (_, Test::Never) => Test::Never,
        (Test::Always, other) | (other, Test::Always) => other,
        (Test::Unknown, _) | (_, Test::Unknown) => Test::Unknown,
        (Test::Compare(c1, w1, l1, r1), Test::Compare(c2, w2, l2, r2)) => {
            let inner = Expr::holds(c2, w2, l2, r2);
            let outer = Expr::select(c1, w1, l1, r1, inner, Expr::number(0));
            compared(Cond::Ne, outer, Expr::number(0))
        }
    }
}

/// Whether both hold or neither does.
fn same(first: Test, second: Test) -> Test {
    match (first, second) {
        (Test::Unknown, _) | (_, Test::Unknown) => Test::Unknown,
        (Test::Always, other) | (other, Test::Always) => other,
        (Test::Never, other) | (other, Test::Never) => not(other),
        (first, second) => compared(Cond::Eq, truth(first), truth(second)),
    }
}

impl Test {
    pub fn select(self, then: Expr, els: Expr) -> Option<Expr> {
        // A test that a truth value is nonzero, choosing one or zero, is
        // that truth value.
        if let (
            Test::Compare(Cond::Ne, _, value, Expr::Const(0, _)),
            Expr::Const(1, _),
            Expr::Const(0, _),
        ) = (&self, &then, &els)
            && is_truth(value)
        {
            return Some(value.clone());
        }
        match self {
            Test::Always => Some(then),
            Test::Never => Some(els),
            Test::Compare(cond, width, lhs, rhs) => {
                Some(Expr::select(cond, width, lhs, rhs, then, els))
            }
            Test::Unknown => None,
        }
    }

    pub fn invert(self) -> Test {
        not(self)
    }

    /// A branch to `target` when the test holds; none when it never does,
    /// and one on flags from elsewhere, named by `cond`, when the flags
    /// here do not decide it.
    pub fn branch(self, cond: Cond, target: u64) -> Option<Stmt> {
        match self {
            Test::Always => Some(Stmt::branch(target)),
            Test::Never => None,
            Test::Compare(cond, width, lhs, rhs) => {
                Some(Stmt::branch_if(cond, width, lhs, rhs, target))
            }
            Test::Unknown => Some(Stmt::branch_on_flags(cond, target)),
        }
    }
}

fn fixed_holds(cond: Cond, nzcv: u8) -> bool {
    let (n, z, c, v) = (nzcv & 8 != 0, nzcv & 4 != 0, nzcv & 2 != 0, nzcv & 1 != 0);
    match cond {
        Cond::Eq => z,
        Cond::Ne => !z,
        Cond::Cs => c,
        Cond::Cc => !c,
        Cond::Mi => n,
        Cond::Pl => !n,
        Cond::Vs => v,
        Cond::Vc => !v,
        Cond::Hi => c && !z,
        Cond::Ls => !(c && !z),
        Cond::Ge => n == v,
        Cond::Lt => n != v,
        Cond::Gt => !z && n == v,
        Cond::Le => !(!z && n == v),
    }
}

fn is_truth(expr: &Expr) -> bool {
    match expr {
        Expr::Const(0 | 1, _) => true,
        Expr::Select(select) => is_truth(&select.then) && is_truth(&select.els),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::{Flags, Test, fixed_holds};
    use vlk_base::target::Isa;
    use vlk_eval::eval::hash;
    use vlk_ir::ir::semantics::{evaluate, holds, mask, sign_extend};
    use vlk_ir::ir::{Cond, Expr};

    const CONDITIONS: [Cond; 14] = [
        Cond::Eq,
        Cond::Ne,
        Cond::Cs,
        Cond::Cc,
        Cond::Mi,
        Cond::Pl,
        Cond::Vs,
        Cond::Vc,
        Cond::Hi,
        Cond::Ls,
        Cond::Ge,
        Cond::Lt,
        Cond::Gt,
        Cond::Le,
    ];

    /// N, Z, C and V as four bits, with C as `AArch64` means it: a
    /// difference's "no borrow" and a sum's carry. x86 keeps a borrow and
    /// a carry, which the conditions read inverted.
    fn reference(kind: u8, a: u64, b: u64, bits: u32, isa: Isa) -> u8 {
        let all = mask(bits);
        let (a, b) = (a & all, b & all);
        let (result, carry, overflow) = match kind {
            0 => {
                let r = a.wrapping_sub(b) & all;
                (r, a >= b, ((a ^ b) & (a ^ r)) >> (bits - 1) & 1 == 1)
            }
            1 => {
                let r = a.wrapping_add(b) & all;
                let carry = u128::from(a) + u128::from(b) > u128::from(all);
                let carry = if matches!(isa, Isa::I386 | Isa::X86_64) {
                    !carry
                } else {
                    carry
                };
                (r, carry, ((a ^ r) & (b ^ r)) >> (bits - 1) & 1 == 1)
            }
            _ => (a, matches!(isa, Isa::I386 | Isa::X86_64), false),
        };
        let negative = sign_extend(result, bits) < 0;
        u8::from(negative) << 3
            | u8::from(result == 0) << 2
            | u8::from(carry) << 1
            | u8::from(overflow)
    }

    fn decided(test: &Test, registers: &[u64; 2]) -> Option<bool> {
        let value = |expr: &Expr| evaluate(expr, &|index| registers.get(index as usize).copied());
        match test {
            Test::Always => Some(true),
            Test::Never => Some(false),
            Test::Compare(cond, width, lhs, rhs) => {
                Some(holds(*cond, value(lhs)?, value(rhs)?, u32::from(*width)))
            }
            Test::Unknown => None,
        }
    }

    #[test]
    fn every_condition_decides_as_the_flags_do() {
        const EDGES: [u64; 7] = [0, 1, 0x7f, 0x80, 0x7fff_ffff, 0x8000_0000, 1 << 63];
        for isa in [Isa::Arm32, Isa::AArch64, Isa::X86_64] {
            for bits in [8u32, 32, 64] {
                for seed in 0..600u64 {
                    let pick = |key: u64| match hash(seed, key) % 3 {
                        0 => EDGES[(hash(seed, key + 9) % 7) as usize].wrapping_sub(hash(seed, 5) % 2),
                        _ => hash(seed, key + 3),
                    } & mask(bits);
                    let (a, b) = (pick(1), pick(2));
                    let lhs = Expr::reg(0, bits as u8);
                    for rhs in [Expr::reg(1, bits as u8), Expr::number(b)] {
                        for kind in 0..3u8 {
                            let flags = match kind {
                                0 => Flags::difference(bits as u8, lhs.clone(), rhs.clone()),
                                1 => Flags::sum(bits as u8, lhs.clone(), rhs.clone()),
                                _ => Flags::logic(bits as u8, lhs.clone()),
                            };
                            let nzcv = reference(kind, a, b, bits, isa);
                            for cond in CONDITIONS {
                                let test = flags.test(cond, isa);
                                assert_eq!(
                                    decided(&test, &[a, b]),
                                    Some(fixed_holds(cond, nzcv)),
                                    "{isa:?} {bits}-bit kind {kind} {cond:?} a={a:#x} b={b:#x} rhs={rhs:?}: {test:?}"
                                );
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn a_conditional_compare_tests_both_conditions() {
        // cmp x0, x1; ccmp x2, x3, #0, eq: `eq` holds when both pairs match.
        let earlier = Flags::difference(64, Expr::reg(0, 64), Expr::reg(1, 64));
        let flags = Flags::difference(64, Expr::reg(2, 64), Expr::reg(3, 64))
            .chosen_by(earlier.test(Cond::Eq, Isa::AArch64), 0)
            .expect("known");
        let test = flags.test(Cond::Eq, Isa::AArch64);
        let value = |registers: [u64; 4]| match &test {
            Test::Compare(cond, width, lhs, rhs) => {
                let read = |expr: &Expr| {
                    evaluate(expr, &|index| registers.get(index as usize).copied())
                        .expect("registers")
                };
                holds(*cond, read(lhs), read(rhs), u32::from(*width))
            }
            other => panic!("{other:?}"),
        };
        assert!(value([1, 1, 2, 2]));
        assert!(!value([1, 0, 2, 2]));
        assert!(!value([1, 1, 2, 3]));
    }
}
