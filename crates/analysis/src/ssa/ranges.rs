//! Known bits and unsigned ranges, joined at φs and narrowed on the edge a branch takes.
//! As with constant propagation, only edges that can run carry values.

mod inputs;

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;

use super::{ENTRY, Ssa};
use inputs::{Evaluated, Inputs, Progress};
use vlk_ir::ir::cfg::Cfg;
use vlk_ir::ir::semantics::{self, Constant, mask, sign_extend, width};
use vlk_ir::ir::visit::{children, children_mut};
use vlk_ir::ir::{
    BinOp, Cond, Estimated, Expr, FunctionIr, Operation, Origin, Select, Stmt, StmtKind, VALUE_BASE,
};
use vlk_types::types::Precision;

/// What is known of a 64-bit value: the bits known clear, the bits known
/// set, and unsigned bounds `lo..=hi`. Every operation keeps both views
/// consistent, each tightened by the other.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Fact {
    pub zeros: u64,
    pub ones: u64,
    pub lo: u64,
    pub hi: u64,
    /// `Address` or `Part` where this describes an address as the image has it, else
    /// `Number`.
    pub origin: Origin,
}

#[derive(Clone, Copy)]
enum Widening {
    Enabled,
    Disabled,
}

impl Fact {
    pub const TOP: Fact = Fact {
        zeros: 0,
        ones: 0,
        lo: 0,
        hi: u64::MAX,
        origin: Origin::Number,
    };

    #[must_use]
    pub fn constant(value: u64) -> Fact {
        Fact {
            zeros: !value,
            ones: value,
            lo: value,
            hi: value,
            origin: Origin::Number,
        }
    }

    fn from(self, origin: Origin) -> Fact {
        let origin = if origin.is_place() {
            origin
        } else {
            Origin::Number
        };
        Fact { origin, ..self }
    }

    /// The origin of what may come from either.
    fn either(self, other: Fact) -> Origin {
        if self.origin == other.origin {
            self.origin
        } else {
            Origin::Address
        }
    }

    /// What holds wherever the code lies: no address is null.
    #[must_use]
    pub fn anywhere(self) -> Fact {
        if !self.origin.is_place() {
            return self;
        }
        let word = mask(if self.hi <= mask(32) { 32 } else { 64 });
        Fact::new(!word, 0, self.lo.min(1), word).unwrap_or(Fact::TOP)
    }

    /// The values satisfying both views, or None when there are none.
    #[must_use]
    pub fn new(zeros: u64, ones: u64, lo: u64, hi: u64) -> Option<Fact> {
        let (mut zeros, mut ones, mut lo, mut hi) = (zeros, ones, lo, hi);
        for _ in 0..2 {
            if zeros & ones != 0 {
                return None;
            }
            lo = lo.max(ones);
            hi = hi.min(!zeros);
            if lo > hi {
                return None;
            }
            // The bits above the highest one in which the bounds differ are
            // the same in every value between them.
            let differ = lo ^ hi;
            let prefix = !mask(64 - differ.leading_zeros());
            ones |= lo & prefix;
            zeros |= !lo & prefix;
        }
        (zeros & ones == 0).then_some(Fact {
            zeros,
            ones,
            lo,
            hi,
            origin: Origin::Number,
        })
    }

    #[must_use]
    pub fn range(lo: u64, hi: u64) -> Option<Fact> {
        Fact::new(0, 0, lo, hi)
    }

    #[must_use]
    pub fn bits(zeros: u64, ones: u64) -> Option<Fact> {
        Fact::new(zeros, ones, 0, u64::MAX)
    }

    #[must_use]
    pub fn width(bits: u32) -> Fact {
        Fact::TOP.truncate(bits)
    }

    #[must_use]
    pub fn singleton(self) -> Option<u64> {
        (self.lo == self.hi).then_some(self.lo)
    }

    #[must_use]
    pub fn contains(self, value: u64) -> bool {
        self.lo <= value
            && value <= self.hi
            && value & self.zeros == 0
            && value & self.ones == self.ones
    }

    /// The values `self` may be, ascending.
    pub fn values(self) -> impl Iterator<Item = u64> {
        let mut next = Some(self.lo);
        std::iter::from_fn(move || {
            loop {
                let value = next.filter(|value| *value <= self.hi)?;
                let wrong = (value & self.zeros) | (!value & self.ones);
                let Some(bit) = wrong.checked_ilog2() else {
                    next = value.checked_add(1);
                    return Some(value);
                };
                // Every value up to the next that changes the wrong bit has it wrong too.
                next = ((value >> bit) + 1).checked_mul(1 << bit);
            }
        })
    }

    #[must_use]
    pub fn possible(self) -> u64 {
        !self.zeros
    }

    #[must_use]
    pub fn join(self, other: Fact) -> Fact {
        Fact::new(
            self.zeros & other.zeros,
            self.ones & other.ones,
            self.lo.min(other.lo),
            self.hi.max(other.hi),
        )
        .unwrap_or(Fact::TOP)
        .from(self.either(other))
    }

    #[must_use]
    pub fn meet(self, other: Fact) -> Option<Fact> {
        Fact::new(
            self.zeros | other.zeros,
            self.ones | other.ones,
            self.lo.max(other.lo),
            self.hi.min(other.hi),
        )
        .map(|fact| fact.from(self.either(other)))
    }

    #[must_use]
    pub fn truncate(self, bits: u32) -> Fact {
        if bits >= 64 {
            return self;
        }
        let low = mask(bits);
        if bits < 32 && self.origin.is_place() {
            return self.anywhere().truncate(bits);
        }
        let (lo, hi) = if self.hi <= low {
            (self.lo, self.hi)
        } else if self.lo >> bits == self.hi >> bits {
            (self.lo & low, self.hi & low)
        } else {
            (0, low)
        };
        Fact::new(self.zeros | !low, self.ones & low, lo, hi)
            .unwrap_or(Fact {
                zeros: !low,
                ones: 0,
                lo: 0,
                hi: low,
                origin: Origin::Number,
            })
            .from(self.origin)
    }

    /// The values of `self` that hold their low bits as `extension` says.
    /// The signed ones lie in two runs of unsigned values, at either end of
    /// the extension's width; the known bits or bounds of `self` that pick
    /// one run bound the value to it.
    #[must_use]
    pub fn extended(self, extension: vlk_types::types::Extension) -> Fact {
        let (bits, width) = (u32::from(extension.bits), u32::from(extension.width));
        let field = mask(width);
        let above = mask(width) & !mask(bits);
        let within = if self.hi <= field {
            let half = mask(bits - 1);
            if !extension.signed {
                Fact::range(0, mask(bits))
            } else if self.hi <= field >> 1 {
                Fact::range(0, half)
            } else if self.lo > field >> 1 {
                Fact::range(field - half, field)
            } else {
                None
            }
        } else if !extension.signed {
            Fact::bits(above, 0)
        } else {
            None
        };
        within.and_then(|known| self.meet(known)).unwrap_or(self)
    }

    #[must_use]
    pub fn sign_extend(self, bits: u32) -> Fact {
        let low = self.truncate(bits);
        if bits >= 64 || bits == 0 {
            return low;
        }
        let sign = 1u64 << (bits - 1);
        let kept = mask(bits);
        if low.zeros & sign != 0 {
            return low;
        }
        if low.ones & sign != 0 {
            return Fact::new(
                low.zeros & kept,
                low.ones | !kept,
                low.lo | !kept,
                low.hi | !kept,
            )
            .unwrap_or(Fact::TOP)
            .from(low.origin);
        }
        Fact::bits(low.zeros & (kept >> 1), low.ones & (kept >> 1)).unwrap_or(Fact::TOP)
    }

    fn signed_bounds(self, bits: u32) -> (i64, i64) {
        let sign = 1u64 << (bits - 1);
        if self.hi < sign {
            (self.lo as i64, self.hi as i64)
        } else if self.lo >= sign {
            (sign_extend(self.lo, bits), sign_extend(self.hi, bits))
        } else {
            (sign_extend(sign, bits), sign_extend(sign - 1, bits))
        }
    }

    fn known_low_bit_count(self) -> u32 {
        (self.zeros | self.ones).trailing_ones()
    }

    /// The known low bits alone, which are those a step of a loop leaves as they are.
    fn low_bits(self) -> Fact {
        let low = mask(self.known_low_bit_count());
        Fact::bits(self.zeros & low, self.ones & low)
            .unwrap_or(Fact::TOP)
            .from(self.origin)
    }

    /// The low bits a sum, difference or product of two facts determines
    /// exactly: those below the lowest bit unknown in either.
    fn known_low_bits(self, other: Fact, value: u64) -> (u64, u64) {
        let low = mask(self.known_low_bit_count().min(other.known_low_bit_count()));
        (!value & low, value & low)
    }

    fn plus(self, other: Fact) -> Fact {
        let (zeros, ones) = self.known_low_bits(other, self.ones.wrapping_add(other.ones));
        let (lo, hi) = match (self.hi.checked_add(other.hi), self.lo.checked_add(other.lo)) {
            (Some(hi), _) => (self.lo + other.lo, hi),
            // Every sum wraps exactly once.
            (None, None) => (
                self.lo.wrapping_add(other.lo),
                self.hi.wrapping_add(other.hi),
            ),
            _ => (0, u64::MAX),
        };
        Fact::new(zeros, ones, lo, hi).unwrap_or(Fact::TOP)
    }

    fn minus(self, other: Fact) -> Fact {
        let (zeros, ones) = self.known_low_bits(other, self.ones.wrapping_sub(other.ones));
        let (lo, hi) = if self.lo >= other.hi {
            (self.lo - other.hi, self.hi - other.lo)
        } else if self.hi < other.lo {
            // Every difference wraps exactly once.
            (
                self.lo.wrapping_sub(other.hi),
                self.hi.wrapping_sub(other.lo),
            )
        } else {
            (0, u64::MAX)
        };
        Fact::new(zeros, ones, lo, hi).unwrap_or(Fact::TOP)
    }

    fn times(self, other: Fact) -> Fact {
        let (mut zeros, ones) = self.known_low_bits(other, self.ones.wrapping_mul(other.ones));
        // A product has the trailing zeros of both factors.
        let trailing = (self.zeros.trailing_ones() + other.zeros.trailing_ones()).min(64);
        zeros |= mask(trailing);
        let (lo, hi) = match self.hi.checked_mul(other.hi) {
            Some(hi) => (self.lo * other.lo, hi),
            None => (0, u64::MAX),
        };
        Fact::new(zeros & !ones, ones, lo, hi).unwrap_or(Fact::TOP)
    }

    fn and(self, other: Fact) -> Fact {
        Fact::new(
            self.zeros | other.zeros,
            self.ones & other.ones,
            0,
            self.hi.min(other.hi),
        )
        .unwrap_or(Fact::TOP)
    }

    fn or(self, other: Fact) -> Fact {
        Fact::new(
            self.zeros & other.zeros,
            self.ones | other.ones,
            self.lo.max(other.lo),
            u64::MAX,
        )
        .unwrap_or(Fact::TOP)
    }

    fn xor(self, other: Fact) -> Fact {
        Fact::bits(
            (self.zeros & other.zeros) | (self.ones & other.ones),
            (self.zeros & other.ones) | (self.ones & other.zeros),
        )
        .unwrap_or(Fact::TOP)
    }

    /// Shifted left by `amount`, which wraps at 64 as the operation does.
    fn shifted_left(self, amount: Fact) -> Fact {
        let Some(shift) = amount.singleton().map(|shift| (shift & 63) as u32) else {
            // Shifting left only adds zeros at the bottom.
            return Fact::bits(mask(self.zeros.trailing_ones()), 0).unwrap_or(Fact::TOP);
        };
        let (lo, hi) = if self.hi.leading_zeros() >= shift {
            (self.lo << shift, self.hi << shift)
        } else {
            (0, u64::MAX)
        };
        Fact::new(
            (self.zeros << shift) | mask(shift),
            self.ones << shift,
            lo,
            hi,
        )
        .unwrap_or(Fact::TOP)
    }

    fn shifted_right(self, amount: Fact) -> Fact {
        let Some(shift) = amount.singleton().map(|shift| (shift & 63) as u32) else {
            return Fact::range(0, self.hi).unwrap_or(Fact::TOP);
        };
        Fact::new(
            (self.zeros >> shift) | !(u64::MAX >> shift),
            self.ones >> shift,
            self.lo >> shift,
            self.hi >> shift,
        )
        .unwrap_or(Fact::TOP)
    }

    /// The low `bits` shifted right with their sign, as the operation does.
    fn shifted_right_signed(self, amount: Fact, bits: u32) -> Fact {
        let Some(shift) = amount.singleton().map(|shift| (shift & 63) as u32) else {
            return Fact::width(bits);
        };
        let extended = self.sign_extend(bits);
        let spread = |known: u64| ((known as i64) >> shift) as u64;
        let (lo, hi) = if extended.hi < 1 << 63 || extended.lo >= 1 << 63 {
            (spread(extended.lo), spread(extended.hi))
        } else {
            (0, u64::MAX)
        };
        Fact::new(spread(extended.zeros), spread(extended.ones), lo, hi)
            .unwrap_or(Fact::TOP)
            .truncate(bits)
    }

    fn quotient(self, divisor: Fact) -> Fact {
        let (lo, hi) = match self.hi.checked_div(divisor.lo) {
            Some(hi) => (self.lo / divisor.hi, hi),
            None => (0, self.hi),
        };
        Fact::range(lo, hi).unwrap_or(Fact::TOP)
    }

    fn remainder(self, divisor: Fact) -> Fact {
        if divisor.lo > 0 && self.hi < divisor.lo {
            return self;
        }
        if let Some(power) = divisor.singleton()
            && power.is_power_of_two()
        {
            return self.and(Fact::constant(power - 1));
        }
        let hi = match divisor.hi {
            0 => self.hi,
            hi => self.hi.min(hi - 1),
        };
        Fact::range(0, hi).unwrap_or(Fact::TOP)
    }
}

/// What `expr` may hold, given what each register read of a width may; None
/// when it reads a value no path has defined yet.
pub fn expression(expr: &Expr, read: &dyn Fn(RegisterIndex, u32) -> Option<Fact>) -> Option<Fact> {
    Some(match expr {
        Expr::Reg { index, width } => read(*index, u32::from(*width))?,
        Expr::Const(value, origin) => Fact::constant(*value).from(*origin),
        Expr::Load {
            addr,
            width,
            signed,
        } => {
            expression(addr, read)?;
            let bits = u32::from(*width) * 8;
            if *signed {
                Fact::TOP.sign_extend(bits)
            } else {
                Fact::width(bits)
            }
        }
        Expr::SignExtend { value, width } => {
            let bits = u32::from(*width) * 8;
            low_part(value, bits, read)?.sign_extend(bits)
        }
        Expr::Select(select) => {
            let Select {
                cond,
                width,
                lhs,
                rhs,
                then,
                els,
                ..
            } = &**select;
            let bits = u32::from(*width);
            let left = expression(lhs, read)?;
            let right = expression(rhs, read)?;
            let decided = decide(*cond, left, right, bits);
            let then_range = expression(then, read)?;
            let else_range = expression(els, read)?;
            match decided {
                Some(true) => then_range,
                Some(false) => else_range,
                None => then_range.join(else_range),
            }
        }
        Expr::Apply { op, args } => {
            let mut constants = Vec::with_capacity(args.len());
            for arg in args {
                constants.extend(expression(arg, read)?.singleton());
            }
            let folded = if constants.len() == args.len() {
                vlk_ir::ir::semantics::fold(*op, &constants)
            } else {
                None
            };
            folded.map_or_else(|| applied(*op), Fact::constant)
        }
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if let Some(low) = rhs.known_bits()
            && low != 0
            && low.wrapping_add(1).is_power_of_two() =>
        {
            low_part(lhs, low.count_ones(), read)?
        }
        Expr::Bin {
            op,
            width,
            lhs,
            rhs,
            ..
        } => {
            let (a, b) = (expression(lhs, read)?, expression(rhs, read)?);
            let bits = u32::from(*width);
            if let (Some(x), Some(y)) = (a.singleton(), b.singleton())
                && let Some((value, origin)) =
                    semantics::combined(*op, (x, a.origin), (y, b.origin), bits)
            {
                return Some(Fact::constant(value).from(origin));
            }
            let origin = match op {
                BinOp::Add => a.either(b),
                BinOp::Sub if !b.origin.is_place() => a.origin,
                _ => Origin::Number,
            };
            // Only the distance between places is the same wherever the code lies.
            let (a, b) = match op {
                BinOp::Add | BinOp::Sub if origin.is_place() || a.origin == b.origin => (a, b),
                _ => (a.anywhere(), b.anywhere()),
            };
            let whole = match op {
                BinOp::Add => a.plus(b),
                BinOp::Sub => a.minus(b),
                BinOp::Mul => a.times(b),
                BinOp::MulHigh => {
                    let high = |x: u64, y: u64| ((u128::from(x) * u128::from(y)) >> bits) as u64;
                    Fact::range(high(a.lo, b.lo), high(a.hi, b.hi)).unwrap_or(Fact::TOP)
                }
                BinOp::MulHighS => Fact::TOP,
                BinOp::And => a.and(b),
                BinOp::Or => a.or(b),
                BinOp::Xor => a.xor(b),
                BinOp::Shl => a.shifted_left(b),
                BinOp::Shr => a.shifted_right(b),
                BinOp::Sar => a.shifted_right_signed(b, bits),
                BinOp::DivU => a.quotient(b),
                BinOp::ModU => a.remainder(b),
                BinOp::DivS | BinOp::ModS => {
                    // Operands that are never negative divide as unsigned ones.
                    let sign = 1u64 << (bits - 1);
                    match (a.hi < sign && b.hi < sign, op) {
                        (true, BinOp::DivS) => a.quotient(b),
                        (true, _) => a.remainder(b),
                        (false, _) => Fact::width(bits),
                    }
                }
            };
            whole.from(origin).truncate(bits)
        }
    })
}

/// What the low `bits` of `expr` may hold. Those of a register are read as that part too,
/// which a branch may have bounded where it bounds nothing of the whole.
fn low_part(
    expr: &Expr,
    bits: u32,
    read: &dyn Fn(RegisterIndex, u32) -> Option<Fact>,
) -> Option<Fact> {
    let whole = expression(expr, read)?.truncate(bits);
    let (register, width) = match expr {
        Expr::Reg { index, width } => (*index, *width),
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (Expr::Reg { index, width }, Expr::Const(kept, _))
                if kept & mask(bits) == mask(bits) =>
            {
                (*index, *width)
            }
            _ => return Some(whole),
        },
        _ => return Some(whole),
    };
    if u32::from(width) <= bits {
        return Some(whole);
    }
    read(register, bits)?.truncate(bits).meet(whole)
}

fn applied(op: Operation) -> Fact {
    let bits = match op {
        Operation::CountLeadingZeros(bits)
        | Operation::CountTrailingZeros(bits)
        | Operation::PopCount(bits) => {
            return Fact::range(0, u64::from(bits)).unwrap_or(Fact::TOP);
        }
        Operation::FloatEqual(_)
        | Operation::FloatLess(_)
        | Operation::FloatLessEqual(_)
        | Operation::FloatUnordered(_)
        | Operation::Extended(
            vlk_ir::ir::ExtendedOp::Equal
            | vlk_ir::ir::ExtendedOp::Less
            | vlk_ir::ir::ExtendedOp::LessEqual
            | vlk_ir::ir::ExtendedOp::Unordered,
        ) => return Fact::range(0, 1).unwrap_or(Fact::TOP),
        Operation::ReverseBits(bits) | Operation::FloatToInt { bits, .. } => u32::from(bits),
        Operation::SignBits(bits) => 64 / u32::from(bits),
        Operation::Crc32 { .. }
        | Operation::ReciprocalEstimate {
            of: Estimated::Fraction | Estimated::Single { .. },
            ..
        } => 32,
        _ if op.result_precision() == Some(Precision::Single) => 32,
        _ => 64,
    };
    Fact::width(bits)
}

#[must_use]
pub fn of(expr: &Expr) -> Fact {
    expression(expr, &|_, bits| Some(Fact::width(bits)))
        .unwrap_or(Fact::TOP)
        .anywhere()
}

/// Whether `cond` holds between values of the two facts at `bits`, when
/// every pair of them decides it the same way.
#[must_use]
pub fn decide(cond: Cond, lhs: Fact, rhs: Fact, bits: u32) -> Option<bool> {
    let (a, b) = (lhs.truncate(bits), rhs.truncate(bits));
    let (sa, sb) = (a.signed_bounds(bits), b.signed_bounds(bits));
    let either = |yes: bool, no: bool| {
        if yes {
            Some(true)
        } else if no {
            Some(false)
        } else {
            None
        }
    };
    match cond {
        Cond::Eq => match (a.singleton(), b.singleton()) {
            (Some(x), Some(y)) => Some(x == y),
            _ => a.meet(b).is_none().then_some(false),
        },
        Cond::Ne => decide(Cond::Eq, a, b, bits).map(|equal| !equal),
        Cond::Cc => either(a.hi < b.lo, a.lo >= b.hi),
        Cond::Cs => either(a.lo >= b.hi, a.hi < b.lo),
        Cond::Hi => either(a.lo > b.hi, a.hi <= b.lo),
        Cond::Ls => either(a.hi <= b.lo, a.lo > b.hi),
        Cond::Lt => either(sa.1 < sb.0, sa.0 >= sb.1),
        Cond::Ge => either(sa.0 >= sb.1, sa.1 < sb.0),
        Cond::Gt => either(sa.0 > sb.1, sa.1 <= sb.0),
        Cond::Le => either(sa.1 <= sb.0, sa.0 > sb.1),
        Cond::Mi | Cond::Pl | Cond::Vs | Cond::Vc => None,
    }
}

/// What the left operand may hold, as `bits` wide, where `cond` holds
/// between it and the right one; None when no value lets it hold.
#[must_use]
pub fn refine(cond: Cond, lhs: Fact, rhs: Fact, bits: u32) -> Option<Fact> {
    let (a, b) = (lhs.truncate(bits), rhs.truncate(bits));
    let top = mask(bits);
    match cond {
        Cond::Eq => a.meet(b),
        Cond::Ne => match b.singleton() {
            Some(value) if a.singleton() == Some(value) => None,
            Some(value) if a.lo == value => {
                let above_range = Fact::range(value + 1, top)?;
                a.meet(above_range)
            }
            Some(value) if a.hi == value => {
                let below_range = Fact::range(0, value - 1)?;
                a.meet(below_range)
            }
            _ => Some(a),
        },
        Cond::Cc => {
            let limit = b.hi.checked_sub(1)?;
            let below_limit = Fact::range(0, limit)?;
            a.meet(below_limit)
        }
        Cond::Ls => {
            let up_to = Fact::range(0, b.hi)?;
            a.meet(up_to)
        }
        Cond::Hi => {
            let first_above = b.lo.checked_add(1)?;
            let above_range = Fact::range(first_above, top)?;
            a.meet(above_range)
        }
        Cond::Cs => {
            let from_lo = Fact::range(b.lo, top)?;
            a.meet(from_lo)
        }
        Cond::Lt | Cond::Le | Cond::Gt | Cond::Ge => {
            let ((mut lo, mut hi), (blo, bhi)) = (a.signed_bounds(bits), b.signed_bounds(bits));
            match cond {
                Cond::Lt => {
                    let new_hi = bhi.checked_sub(1)?;
                    hi = hi.min(new_hi)
                }
                Cond::Le => hi = hi.min(bhi),
                Cond::Gt => {
                    let new_lo = blo.checked_add(1)?;
                    lo = lo.max(new_lo)
                }
                _ => lo = lo.max(blo),
            }
            if lo > hi {
                return None;
            }
            if lo >= 0 || hi < 0 {
                let signed_range = Fact::range(lo as u64 & top, hi as u64 & top)?;
                a.meet(signed_range)
            } else {
                Some(a)
            }
        }
        Cond::Mi | Cond::Pl | Cond::Vs | Cond::Vc => Some(a),
    }
}

/// A read of `bits` of a value known as `fact`, narrowed by a constraint on
/// its low `low` bits.
fn constrained(fact: Fact, bits: u32, low: u32, constraint: Fact) -> Option<Fact> {
    if low >= bits {
        fact.meet(constraint.truncate(bits))
    } else if fact.hi <= mask(low) {
        fact.meet(constraint)
    } else {
        let constrained = Fact::bits(constraint.zeros & mask(low), constraint.ones & mask(low))?;
        fact.meet(constrained)
    }
}

/// How many definitions a constraint is followed back through.
const MAX_DEFINITION_DEPTH: usize = 4;
/// How many branches a read's narrowing looks back through.
pub(crate) const MAX_GUARD_DEPTH: usize = 2;
/// Changes to a φ before its moving bounds jump to their ends; twice as
/// many, and only the low bits it always holds stay known.
const WIDEN_AFTER_CHANGES: u8 = 3;

pub struct Ranges<'a> {
    ssa: &'a Ssa,
    /// The blocks in the order each sweep takes them.
    facts: Vec<Option<Fact>>,
    executable: Vec<bool>,
    edges: FxHashSet<(usize, usize)>,
    starts: FxHashMap<u64, usize>,
    pads: FxHashSet<usize>,
    /// What each value is assigned, and at what width.
    definitions: Vec<Option<(&'a Expr, u32)>>,
    /// The blocks entered by one edge only whose branch narrows each value.
    guards: Vec<Vec<usize>>,
    /// The values the ABI extends from their low bits.
    extensions: FxHashMap<RegisterIndex, vlk_types::types::Extension>,
    /// Only while the facts are not settled.
    progress: Progress,
    /// What each edge tells of each value, from the facts when first asked in this sweep.
    /// The last sweep changes nothing and a narrowing sweep only lowers facts, so a stale
    /// answer is looser, never wrong.
    told: std::cell::RefCell<FxHashMap<EdgeConstraintKey, Option<Constraints>>>,
    /// Where what each edge tells was followed to in this sweep, by the depth of guards.
    followed: std::cell::RefCell<FxHashMap<(usize, usize, usize), Followed>>,
    /// Asked for only once the facts are settled.
    origins: std::cell::OnceCell<FxHashMap<RegisterIndex, Origin>>,
}

/// The registers that what an edge tells was followed to.
struct Followed {
    /// The number of changes to the facts before.
    time: u32,
    registers: Vec<RegisterIndex>,
    /// Whether the edge can be taken.
    taken: bool,
}

type EdgeConstraintKey = (usize, usize, RegisterIndex, usize);
type Constraints = Vec<(u32, Fact)>;

impl<'a> Ranges<'a> {
    fn index(value: RegisterIndex) -> Option<usize> {
        Some(value.checked_sub(VALUE_BASE)? as usize)
    }

    /// What `value` may be wherever it is defined; none when no path defines it.
    pub(crate) fn fact(&self, value: RegisterIndex) -> Option<Fact> {
        match Self::index(value).and_then(|index| self.facts.get(index)) {
            Some(fact) => *fact,
            None => Some(Fact::TOP),
        }
    }

    fn definition(&self, value: RegisterIndex) -> Option<(&'a Expr, u32)> {
        *self.definitions.get(Self::index(value)?)?
    }

    fn guards(&self, value: RegisterIndex) -> &[usize] {
        let guards = Self::index(value).and_then(|index| self.guards.get(index));
        guards.map_or(&[], Vec::as_slice)
    }

    fn dominates(&self, a: usize, b: usize) -> bool {
        let dominators = self.ssa.cfg.dominators();
        dominators.reachable(b) && dominators.dominates(a, b)
    }

    /// What a read of `bits` of `value` may hold in `block`, narrowed by the
    /// branches on the way there.
    pub fn read(
        &self,
        value: RegisterIndex,
        bits: u32,
        block: usize,
        depth: usize,
    ) -> Option<Fact> {
        let fact = self.fact(value)?;
        let extension = self.extensions.get(&value).copied();
        let fact = extension.map_or(fact, |extension| fact.extended(extension));
        let mut fact = fact.truncate(bits);
        if depth == 0 {
            return Some(fact);
        }
        for guard in self.guards(value) {
            if !self.dominates(*guard, block) {
                continue;
            }
            let from = self.ssa.predecessors[*guard][0];
            let constraints = self.edge(from, *guard, value, depth - 1, false)?;
            for (low, constraint) in constraints {
                // A value the ABI extends is the extension of any of its
                // low bits that cover the extended ones.
                let (low, constraint) = match extension {
                    Some(extension)
                        if (u32::from(extension.bits)..=u32::from(extension.width))
                            .contains(&low) =>
                    {
                        let wide = if extension.signed {
                            constraint.sign_extend(low)
                        } else {
                            constraint.truncate(low)
                        };
                        let width = u32::from(extension.width);
                        (width, wide.truncate(width))
                    }
                    _ => (low, constraint),
                };
                let narrowed = constrained(fact, bits, low, constraint)?;
                fact = narrowed;
            }
        }
        if let Some(extension) = extension.filter(|_| bits >= 64) {
            fact = fact.extended(extension);
        }
        Some(fact)
    }

    /// Whether the ABI makes `value` the sign extension of its low `bits`.
    fn sign_extended(&self, value: RegisterIndex, bits: u32) -> bool {
        self.extensions.get(&value).is_some_and(|extension| {
            extension.signed
                && extension.width == 64
                && (u32::from(extension.bits)..64).contains(&bits)
        })
    }

    pub fn eval(&self, expr: &Expr, block: usize, depth: usize) -> Option<Fact> {
        expression(expr, &|value, bits| self.read(value, bits, block, depth))
    }

    /// The least and the most that the low `bits` of `expr`, of which `fact` is known, may
    /// be as a signed number.
    pub(crate) fn signed_bounds(&self, expr: &Expr, fact: Fact, bits: u32) -> (i64, i64) {
        let (least, most) = fact.truncate(bits).signed_bounds(bits);
        // A fact holds no range of both signs.
        let extended = match expr {
            Expr::SignExtend { width, .. }
            | Expr::Load {
                width,
                signed: true,
                ..
            } => u32::from(*width) * 8,
            Expr::Reg { index, width: 64 } => (self.extensions.get(index))
                .filter(|extension| extension.signed && extension.width == 64)
                .map_or(64, |extension| u32::from(extension.bits)),
            _ => 64,
        };
        let end = (mask(extended.min(bits)) >> 1) as i64;
        (least.max(-end - 1), most.min(end))
    }

    /// What the edge from `from` to `to` tells of `value`: constraints, each
    /// on its low bits; None when the edge cannot be taken. With `joining`, `value` is one of
    /// several that may have nothing to do with the branch.
    fn edge(
        &self,
        from: usize,
        to: usize,
        value: RegisterIndex,
        depth: usize,
        joining: bool,
    ) -> Option<Constraints> {
        // Only a choice between ways tells anything.
        if !inputs::chooses(self.ssa, from) {
            return Some(Vec::new());
        }
        let key = (from, to, value, depth);
        if let Some(told) = self.told.borrow().get(&key) {
            return told.clone();
        }
        let mut constraints = Vec::new();
        let passed_by = joining.then(|| self.passes_by(from, to, value, depth));
        let taken = passed_by.flatten().unwrap_or_else(|| {
            let told = self.tell(from, to, depth, &mut |index, low, constraint| {
                if index == value {
                    constraints.push((low, constraint));
                }
                index != value
            });
            told.is_some()
        });
        let told = taken.then_some(constraints);
        self.told.borrow_mut().insert(key, told.clone());
        told
    }

    /// Whether the edge from `from` to `to` can be taken, where what it tells is not followed
    /// to `value`. It is followed in the same way for every such value, so one walk answers
    /// for all of them until a fact changes.
    fn passes_by(
        &self,
        from: usize,
        to: usize,
        value: RegisterIndex,
        depth: usize,
    ) -> Option<bool> {
        let key = (from, to, depth);
        let now = self.progress.time;
        let known = (self.followed.borrow().get(&key)).is_some_and(|walk| walk.time == now);
        if !known {
            let mut registers = Vec::new();
            let told = self.tell(from, to, depth, &mut |index, _, _| {
                registers.push(index);
                true
            });
            let walk = Followed {
                time: now,
                registers,
                taken: told.is_some(),
            };
            self.followed.borrow_mut().insert(key, walk);
        }
        let followed = self.followed.borrow();
        let walk = &followed[&key];
        (!walk.registers.contains(&value)).then_some(walk.taken)
    }

    /// Gives `see` what the edge from `from` to `to` tells of each register, as
    /// [`Self::constrain`] does; None when the edge cannot be taken.
    fn tell(
        &self,
        from: usize,
        to: usize,
        depth: usize,
        see: &mut dyn FnMut(RegisterIndex, u32, Fact) -> bool,
    ) -> Option<()> {
        if self.pads.contains(&to) {
            return Some(());
        }
        match self.ssa.ir.code.blocks[from].stmts.last() {
            Some(Stmt {
                kind:
                    StmtKind::Brif {
                        cond,
                        width,
                        lhs,
                        rhs,
                        target,
                        ..
                    },
                ..
            }) => {
                let taken = self.starts.get(target) == Some(&to);
                if taken == (to == from + 1) {
                    return Some(());
                }
                let cond = if taken { *cond } else { cond.invert() };
                let bits = u32::from(*width);
                let a = self.eval(lhs, from, depth)?;
                let b = self.eval(rhs, from, depth)?;
                let left = refine(cond, a, b, bits)?;
                self.constrain(lhs, bits, left, MAX_DEFINITION_DEPTH, see)?;
                if let Some(cond) = cond.swap() {
                    let right = refine(cond, b, a, bits)?;
                    self.constrain(rhs, bits, right, MAX_DEFINITION_DEPTH, see)?;
                }
            }
            Some(Stmt {
                kind:
                    StmtKind::Switch {
                        width,
                        index,
                        cases,
                        default,
                        open: false,
                        ..
                    },
                ..
            }) => {
                if default.and_then(|default| self.starts.get(&default).copied()) == Some(to) {
                    return Some(());
                }
                let fact = cases
                    .iter()
                    .filter(|(_, target)| self.starts.get(target) == Some(&to))
                    .map(|(case, _)| Fact::constant(vlk_ir::ir::semantics::case(*case, *width)))
                    .reduce(Fact::join);
                if let Some(fact) = fact {
                    self.constrain(index, u32::from(*width), fact, MAX_DEFINITION_DEPTH, see)?;
                }
            }
            _ => {}
        }
        Some(())
    }

    /// Follows a constraint on the low `bits` of `expr` back through what it is computed
    /// from. Gives `see` each register on the way with what is known of its low bits; it says
    /// whether to go on to what the register is assigned. None when the constraint leaves no
    /// value possible.
    fn constrain(
        &self,
        expr: &Expr,
        bits: u32,
        constraint: Fact,
        definitions: usize,
        see: &mut dyn FnMut(RegisterIndex, u32, Fact) -> bool,
    ) -> Option<()> {
        match expr {
            Expr::Reg { index, width } => {
                let low = bits.min(u32::from(*width));
                let constraint = constraint.meet(Fact::width(low))?;
                if see(*index, low, constraint)
                    && definitions > 0
                    && let Some((defined, assigned)) = self.definition(*index)
                {
                    let low = low.min(assigned);
                    let constraint = constraint.truncate(low);
                    self.constrain(defined, low, constraint, definitions - 1, see)?;
                }
            }
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            } => {
                let Expr::Const(kept, _) = rhs.as_ref() else {
                    return Some(());
                };
                let kept = kept & mask(bits);
                if kept != 0 && kept.wrapping_add(1).is_power_of_two() {
                    let low = kept.count_ones();
                    let constraint = constraint.meet(Fact::width(low))?;
                    self.constrain(lhs, low, constraint, definitions, see)?;
                } else {
                    let known = Fact::bits(constraint.zeros & kept, constraint.ones & kept)?;
                    self.constrain(lhs, bits, known, definitions, see)?;
                }
            }
            Expr::Bin {
                op: op @ (BinOp::Add | BinOp::Sub),
                lhs,
                rhs,
                ..
            } => {
                let Expr::Const(offset, _) = rhs.as_ref() else {
                    return Some(());
                };
                let back = |bound: u64| {
                    let moved = if *op == BinOp::Add {
                        bound.wrapping_sub(*offset)
                    } else {
                        bound.wrapping_add(*offset)
                    };
                    moved & mask(bits)
                };
                let (lo, hi) = (back(constraint.lo), back(constraint.hi));
                if lo <= hi && hi - lo == constraint.hi - constraint.lo {
                    let range = Fact::range(lo, hi)?;
                    self.constrain(lhs, bits, range, definitions, see)?;
                } else if let Some((inner, further, definitions)) =
                    self.offset(lhs, bits, definitions)
                {
                    // Only the constants together leave a range.
                    let offset = match op {
                        BinOp::Add => further.wrapping_add(*offset),
                        _ => further.wrapping_sub(*offset),
                    };
                    let sum = Expr::bin(BinOp::Add, inner.clone(), Expr::number(offset));
                    self.constrain(&sum, bits, constraint, definitions, see)?;
                }
            }
            Expr::SignExtend {
                value: inner,
                width,
            } => {
                let low = u32::from(*width) * 8;
                let constraint = if bits <= low {
                    constraint.truncate(bits)
                } else if bits < 64 {
                    constraint.truncate(low)
                } else {
                    // The extensions of values at most `half - 1` are those
                    // values; of the others, the values with the bits above
                    // set.
                    let half = 1u64 << (low - 1);
                    let positive = constraint.meet(Fact::range(0, half - 1)?);
                    let negative = constraint
                        .meet(Fact::range(half.wrapping_neg(), u64::MAX)?)
                        .map(|fact| fact.truncate(low));
                    match (positive, negative) {
                        (Some(a), Some(b)) => a.join(b),
                        (Some(one), None) | (None, Some(one)) => one,
                        (None, None) => return None,
                    }
                };
                self.constrain(inner, bits.min(low), constraint, definitions, see)?;
            }
            // Which of its two values a select is tells how its comparison came out.
            Expr::Select(select) => {
                let Select {
                    cond,
                    width,
                    lhs,
                    rhs,
                    then,
                    els,
                } = &**select;
                let may = |arm: &Expr| match arm {
                    Expr::Const(arm, _) => constraint.contains(arm & mask(bits)),
                    _ => true,
                };
                let cond = match (may(then), may(els)) {
                    (true, true) => return Some(()),
                    (true, false) => *cond,
                    (false, true) => cond.invert(),
                    (false, false) => return None,
                };
                let bits = u32::from(*width);
                let (Some(a), Some(b)) = (self.eval(lhs, 0, 0), self.eval(rhs, 0, 0)) else {
                    return None;
                };
                self.constrain(lhs, bits, refine(cond, a, b, bits)?, definitions, see)?;
                if let Some(cond) = cond.swap() {
                    self.constrain(rhs, bits, refine(cond, b, a, bits)?, definitions, see)?;
                }
            }
            _ => {}
        }
        Some(())
    }

    /// The low `bits` of `expr` as those of another expression plus a constant, when it is
    /// computed so, and how many definitions may still be followed.
    fn offset<'e>(
        &'e self,
        mut expr: &'e Expr,
        bits: u32,
        mut definitions: usize,
    ) -> Option<(&'e Expr, u64, usize)> {
        loop {
            match vlk_ir::ir::visit::unmasked(expr, bits) {
                Expr::Reg { index, width } if u32::from(*width) >= bits => {
                    definitions = definitions.checked_sub(1)?;
                    let (defined, assigned) = self.definition(*index)?;
                    expr = (assigned >= bits).then_some(defined)?;
                }
                Expr::Bin { op, lhs, rhs, .. } if let Expr::Const(by, _) = rhs.as_ref() => {
                    let by = match op {
                        BinOp::Add => *by,
                        BinOp::Sub => by.wrapping_neg(),
                        _ => return None,
                    };
                    return Some((lhs, by, definitions));
                }
                _ => return None,
            }
        }
    }

    /// Gives `see` each part of `expr`, and of what its registers are assigned, that
    /// [`Self::constrain`] may follow a constraint to.
    fn visit_constrained(&self, expr: &Expr, definitions: usize, see: &mut dyn FnMut(&Expr)) {
        see(expr);
        match expr {
            Expr::Reg { index, .. } => {
                if definitions > 0
                    && let Some((defined, _)) = self.definition(*index)
                {
                    self.visit_constrained(defined, definitions - 1, see);
                }
            }
            Expr::Bin {
                op: BinOp::And | BinOp::Add | BinOp::Sub,
                lhs,
                rhs,
                ..
            } if matches!(rhs.as_ref(), Expr::Const(..)) => {
                self.visit_constrained(lhs, definitions, see);
            }
            Expr::SignExtend { value, .. } => {
                self.visit_constrained(value, definitions, see);
            }
            Expr::Select(select) => {
                self.visit_constrained(&select.lhs, definitions, see);
                self.visit_constrained(&select.rhs, definitions, see);
            }
            _ => {}
        }
    }

    fn set(&mut self, value: RegisterIndex, fact: Fact, widen: Widening, narrowing: bool) {
        let widen = matches!(widen, Widening::Enabled);
        let Some(index) = Self::index(value) else {
            return;
        };
        let old = self.facts[index];
        let mut new = match (old, narrowing) {
            (Some(old), false) => old.join(fact),
            _ => fact,
        };
        let moved = old != Some(new);
        if widen
            && !narrowing
            && let Some(old) = old
            && moved
        {
            let count = &mut self.progress.moves[index];
            *count += 1;
            if *count >= 2 * WIDEN_AFTER_CHANGES {
                new = new.low_bits();
            } else if *count >= WIDEN_AFTER_CHANGES {
                // Bounds still moving jump to the end they move towards;
                // narrowing later brings back what the branches bound.
                if new.hi > old.hi {
                    new.hi = u64::MAX;
                }
                if new.lo < old.lo {
                    new.lo = 0;
                }
                new = Fact::new(new.zeros, new.ones, new.lo, new.hi)
                    .unwrap_or(Fact::TOP)
                    .from(new.origin);
            }
        }
        let current = &mut self.progress.current;
        current.exact &= new == fact;
        current.settled &= !moved || new.join(fact) == new;
        if old != Some(new) {
            self.facts[index] = Some(new);
            self.progress.time += 1;
            self.progress.changed[index] = self.progress.time;
        }
    }

    fn mark(&mut self, from: usize, to: usize) {
        if self.edges.insert((from, to)) {
            self.executable[to] = true;
            self.progress.time += 1;
            self.progress.entered[to] = self.progress.time;
        }
    }

    fn live_successors(&self, block: usize) -> Vec<usize> {
        let successors = &self.ssa.cfg.successors[block];
        match self.ssa.ir.code.blocks[block].stmts.last() {
            Some(Stmt {
                kind:
                    StmtKind::Brif {
                        cond,
                        width,
                        lhs,
                        rhs,
                        target,
                        ..
                    },
                ..
            }) => {
                let (Some(a), Some(b)) = (
                    self.eval(lhs, block, MAX_GUARD_DEPTH),
                    self.eval(rhs, block, MAX_GUARD_DEPTH),
                ) else {
                    return Vec::new();
                };
                let target = self.starts.get(target).copied();
                let skipped = match decide(*cond, a, b, u32::from(*width)) {
                    Some(true) if target != Some(block + 1) => Some(block + 1),
                    Some(false) if target != Some(block + 1) => target,
                    _ => None,
                };
                successors
                    .iter()
                    .copied()
                    .filter(|next| self.pads.contains(next) || Some(*next) != skipped)
                    .collect()
            }
            Some(Stmt {
                kind:
                    StmtKind::Switch {
                        width,
                        index,
                        cases,
                        default,
                        open,
                        ..
                    },
                ..
            }) => {
                let Some(fact) = self.eval(&index.clone().low(*width), block, MAX_GUARD_DEPTH)
                else {
                    return Vec::new();
                };
                if *open && !covered(fact, *width, cases) {
                    return successors.to_vec();
                }
                let mut live: Vec<usize> = cases
                    .iter()
                    .filter(|(case, _)| fact.contains(vlk_ir::ir::semantics::case(*case, *width)))
                    .filter_map(|(_, target)| self.starts.get(target).copied())
                    .collect();
                if !covered(fact, *width, cases) {
                    live.extend(default.and_then(|default| self.starts.get(&default).copied()));
                }
                live.extend(successors.iter().filter(|next| self.pads.contains(next)));
                live
            }
            _ => successors.to_vec(),
        }
    }

    /// One pass over those of `blocks` that can run; true when anything changed. Given the
    /// `inputs` of the blocks, it leaves out those that would come out as they are.
    fn sweep(&mut self, blocks: &[usize], inputs: Option<&Inputs>, narrowing: bool) -> bool {
        self.told.borrow_mut().clear();
        self.followed.borrow_mut().clear();
        let before = self.progress.time;
        for &block in blocks {
            if !self.executable[block] {
                continue;
            }
            let early = inputs.is_some_and(|inputs| inputs.early[block]);
            if early {
                self.join_phis(block, narrowing);
            }
            if inputs.is_none_or(|inputs| !self.progress.stays(block, inputs, narrowing)) {
                self.progress.current = Evaluated {
                    settled: true,
                    exact: true,
                    ..Evaluated::default()
                };
                let begun = self.progress.time;
                if !early {
                    self.join_phis(block, narrowing);
                }
                self.evaluate(block, narrowing);
                let done = self.progress.time;
                self.progress.evaluated[block] = Evaluated {
                    begun,
                    done,
                    // No edge back into a loop runs yet in the first pass.
                    asked: inputs.map_or(done, |_| before),
                    ..self.progress.current
                };
            }
            if let Some(inputs) = inputs {
                self.progress.pass(block, inputs);
            }
        }
        self.progress.time != before
    }

    fn join_phis(&mut self, block: usize, narrowing: bool) {
        let ssa = self.ssa;
        for phi in &ssa.phis[block] {
            let mut joined: Option<Fact> = None;
            for (predecessor, arg) in ssa.predecessors[block].iter().zip(&phi.args) {
                if !self.edges.contains(&(*predecessor, block)) {
                    continue;
                }
                let incoming = if *predecessor == ENTRY {
                    self.fact(*arg)
                } else {
                    self.incoming(*predecessor, block, *arg, 64)
                };
                if let Some(incoming) = incoming {
                    joined = Some(joined.map_or(incoming, |fact| fact.join(incoming)));
                }
            }
            if let Some(joined) = joined {
                self.set(phi.value, joined, Widening::Enabled, narrowing);
            }
        }
    }

    /// Finds what the assignments of `block` give and which of its successors can run.
    fn evaluate(&mut self, block: usize, narrowing: bool) {
        let ssa = self.ssa;
        for stmt in &ssa.ir.code.blocks[block].stmts {
            if let StmtKind::Assign { dest, value, .. } = &stmt.kind
                && let Some(fact) = self.eval(value, block, MAX_GUARD_DEPTH)
            {
                let fact = fact.truncate(u32::from(dest.width));
                self.set(dest.index, fact, Widening::Disabled, narrowing);
            }
        }
        if !narrowing {
            for next in self.live_successors(block) {
                self.mark(block, next);
            }
        }
    }

    /// What `expr` may be on the edge from `from` to `to`.
    pub(crate) fn eval_on(&self, expr: &Expr, from: usize, to: usize) -> Option<Fact> {
        expression(expr, &|value, bits| self.incoming(from, to, value, bits))
    }

    fn incoming(&self, from: usize, to: usize, arg: RegisterIndex, bits: u32) -> Option<Fact> {
        let mut fact = self.read(arg, bits, from, MAX_GUARD_DEPTH)?;
        let constraints = self.edge(from, to, arg, MAX_GUARD_DEPTH - 1, true)?;
        for (low, constraint) in constraints {
            let narrowed = constrained(fact, bits, low, constraint)?;
            fact = narrowed;
        }
        Some(fact)
    }

    /// Solves the facts of every value.
    #[must_use]
    pub fn solve(ssa: &'a Ssa) -> Ranges<'a> {
        let count = ssa.ir.code.blocks.len();
        let values = ssa.origin.len();
        let mut facts = vec![Some(Fact::TOP); values];
        let mut definitions = vec![None; values];
        // Values assigned or chosen by a φ start undefined; any other, as a call's result,
        // what it clobbers or what the function is entered with, may hold anything.
        for stmt in ssa.ir.code.blocks.iter().flat_map(|block| &block.stmts) {
            if let StmtKind::Assign { dest, value, .. } = &stmt.kind {
                let index = (dest.index - VALUE_BASE) as usize;
                definitions[index] = Some((value, u32::from(dest.width)));
                facts[index] = None;
            }
        }
        for phi in ssa.phis.iter().flatten() {
            facts[(phi.value - VALUE_BASE) as usize] = None;
        }
        let starts = vlk_ir::ir::cfg::index(&ssa.ir.code.blocks);
        let pads = ssa
            .ir
            .code
            .landing_pads
            .iter()
            .filter_map(|(pad, _)| starts.get(pad).copied())
            .collect();
        let mut ranges = Ranges {
            ssa,
            facts,
            executable: vec![false; count],
            edges: FxHashSet::default(),
            starts,
            pads,
            definitions,
            guards: vec![Vec::new(); values],
            extensions: super::extended_values(ssa),
            progress: Progress::new(count, values),
            told: std::cell::RefCell::default(),
            followed: std::cell::RefCell::default(),
            origins: std::cell::OnceCell::new(),
        };
        for block in 0..count {
            let [from] = ssa.predecessors[block][..] else {
                continue;
            };
            if from == ENTRY || ranges.pads.contains(&block) {
                continue;
            }
            let mut narrowed = Vec::new();
            let mut see = |expr: &Expr| {
                if let Expr::Reg { index, .. } = expr {
                    narrowed.push(*index);
                }
            };
            match ssa.ir.code.blocks[from].stmts.last() {
                Some(Stmt {
                    kind: StmtKind::Brif { lhs, rhs, .. },
                    ..
                }) => {
                    ranges.visit_constrained(lhs, MAX_DEFINITION_DEPTH, &mut see);
                    ranges.visit_constrained(rhs, MAX_DEFINITION_DEPTH, &mut see);
                }
                Some(Stmt {
                    kind: StmtKind::Switch { index, .. },
                    ..
                }) => {
                    ranges.visit_constrained(index, MAX_DEFINITION_DEPTH, &mut see);
                }
                _ => {}
            }
            narrowed.sort_unstable();
            narrowed.dedup();
            for value in narrowed {
                if let Some(guards) = Self::index(value).and_then(|at| ranges.guards.get_mut(at)) {
                    guards.push(block);
                }
            }
        }
        if let Some(entry) = ranges.executable.first_mut() {
            *entry = true;
        }
        ranges.edges.insert((ENTRY, 0));
        // Facts only grow, and a φ that keeps growing soon has only known low bits left to
        // lose, so this ends.
        ranges.sweep(ssa.cfg.order(), None, false);
        // What is known before every loop is settled.
        let mut positions = vec![usize::MAX; count];
        for (position, block) in ssa.cfg.order().iter().enumerate() {
            positions[*block] = position;
        }
        let looped = after_loops(ssa, &positions);
        let inputs = Inputs::of(&ranges, &looped, &positions);
        while ranges.sweep(&looped, Some(&inputs), false) {}
        // Jumping ahead may have overshot; recomputing from the settled
        // facts stays above every value that can occur.
        for _ in 0..2 {
            ranges.sweep(&looped, Some(&inputs), true);
        }
        ranges.progress = Progress::default();
        ranges.followed = std::cell::RefCell::default();
        ranges
    }

    /// What `value` is assigned, of which it may keep the low bits alone.
    pub(crate) fn assigned(&self, value: RegisterIndex) -> Option<&'a Expr> {
        self.definition(value).map(|(assigned, _)| assigned)
    }

    /// The constant `value` is wherever it is defined.
    pub fn constant(&self, value: RegisterIndex) -> Option<u64> {
        self.fact(value)?.singleton()
    }

    /// The value of `expr` in `block` when all it reads are constants there. An access of
    /// memory and a division by zero have none.
    pub(crate) fn folded(&self, expr: &Expr, block: usize) -> Option<Constant> {
        let known = |value| {
            let known = self.read(value, 64, block, MAX_GUARD_DEPTH)?.singleton()?;
            Some((known, self.origin(value, known, block)))
        };
        semantics::constant(expr, &known, &|_| None)
    }

    /// Where `value`, which is `known` in `block`, has that from: what it is assigned, or
    /// the constant a branch on the way found it equal to.
    fn origin(&self, value: RegisterIndex, known: u64, block: usize) -> Origin {
        if let Some(origin) = self.origins().get(&value) {
            return *origin;
        }
        let guards = self.guards(value).iter();
        guards
            .filter(|guard| self.dominates(**guard, block))
            .find_map(|guard| {
                let from = self.ssa.predecessors[*guard][0];
                let Some(StmtKind::Brif { lhs, rhs, .. }) = self.ssa.ir.code.blocks[from]
                    .stmts
                    .last()
                    .map(|stmt| &stmt.kind)
                else {
                    return None;
                };
                [lhs, rhs].into_iter().find_map(|side| match side {
                    Expr::Const(compared, origin) if *compared == known => Some(*origin),
                    _ => None,
                })
            })
            .unwrap_or(Origin::Number)
    }

    /// Where each value that is one constant wherever it is defined has that from. A way
    /// round a loop that only brings a value back to itself adds nothing to it.
    fn origins(&self) -> &FxHashMap<RegisterIndex, Origin> {
        self.origins.get_or_init(|| {
            let phis: FxHashMap<RegisterIndex, &[RegisterIndex]> = (self.ssa.phis.iter().flatten())
                .map(|phi| (phi.value, phi.args.as_slice()))
                .collect();
            let constants: Vec<(RegisterIndex, u64)> = (VALUE_BASE..)
                .take(self.facts.len())
                .filter_map(|value| Some((value, self.constant(value)?)))
                .collect();
            let mut origins = FxHashMap::default();
            loop {
                let mut changed = false;
                for &(value, known) in &constants {
                    let found = match phis.get(&value) {
                        Some(args) => args
                            .iter()
                            .filter(|arg| self.constant(**arg) == Some(known))
                            .filter_map(|arg| origins.get(arg).copied())
                            .reduce(Origin::either),
                        None => self.computed(value, known, &origins),
                    };
                    let Some(mut found) = found else {
                        continue;
                    };
                    let before = origins.get(&value).copied();
                    if let Some(before) = before {
                        found = found.either(before);
                    }
                    if before != Some(found) {
                        origins.insert(value, found);
                        changed = true;
                    }
                }
                if !changed {
                    return origins;
                }
            }
        })
    }

    /// Where the definition of `value` has the constant `known` from, by the `origins` of
    /// what it reads; none while one of them is still open.
    fn computed(
        &self,
        value: RegisterIndex,
        known: u64,
        origins: &FxHashMap<RegisterIndex, Origin>,
    ) -> Option<Origin> {
        let open = std::cell::Cell::new(false);
        let read = |value| {
            let known = self.constant(value)?;
            let origin = origins.get(&value).copied();
            open.set(open.get() || origin.is_none());
            Some((known, origin?))
        };
        let defined = self
            .definition(value)
            .and_then(|(defined, _)| semantics::constant(defined, &read, &|_| None));
        match defined {
            Some((defined, origin)) if defined == known => Some(origin),
            _ if open.get() => None,
            _ => Some(Origin::Number),
        }
    }

    /// The edge nearest above `block` whose branch gives `value` the upper bound it has
    /// there.
    pub(crate) fn bounding_edge(
        &self,
        value: RegisterIndex,
        block: usize,
    ) -> Option<(usize, usize)> {
        let bounds = |to: usize| {
            self.edge(
                self.ssa.predecessors[to][0],
                to,
                value,
                MAX_GUARD_DEPTH - 1,
                false,
            )
            .into_iter()
            .flatten()
            .any(|(low, constraint)| {
                constraint.hi < mask(low)
                    && self
                        .read(value, low, block, MAX_GUARD_DEPTH)
                        .is_some_and(|fact| fact.hi == constraint.hi)
            })
        };
        self.guards(value)
            .iter()
            .copied()
            .filter(|to| self.dominates(*to, block) && bounds(*to))
            .reduce(|one, other| {
                if self.dominates(one, other) {
                    other
                } else {
                    one
                }
            })
            .map(|to| (self.ssa.predecessors[to][0], to))
    }

    pub fn executable(&self, block: usize) -> bool {
        self.executable[block]
    }
}

/// The blocks that a block after them in the order leads to, and all that those lead to, in
/// the order. `positions` are those of the blocks in it.
fn after_loops(ssa: &Ssa, positions: &[usize]) -> Vec<usize> {
    let mut looped = vec![false; positions.len()];
    let mut found = Vec::new();
    for &block in ssa.cfg.order() {
        let mut entering = ssa.predecessors[block].iter();
        if entering
            .any(|from| *from != ENTRY && (positions[*from] >= positions[block] || looped[*from]))
        {
            looped[block] = true;
            found.push(block);
        }
    }
    found
}

fn covered(fact: Fact, width: u8, cases: &[(i64, u64)]) -> bool {
    let values: FxHashSet<u64> = cases
        .iter()
        .map(|(case, _)| vlk_ir::ir::semantics::case(*case, width))
        .collect();
    fact.values().all(|value| values.contains(&value))
}

#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct Changes {
    pub masks: usize,
    pub shifts: usize,
    pub extensions: usize,
    pub constants: usize,
    pub branches: usize,
    pub comparisons: usize,
    pub cases: usize,
    pub defaults: usize,
}

impl Changes {
    pub(super) fn any(self) -> bool {
        self != Changes::default()
    }
}

/// A mask or an extension goes only where the expression keeps its width, which types
/// are read from; reads under a comparison or a signed operation keep the width it
/// acts at, as constant propagation's do.
pub fn simplify(ir: &mut FunctionIr) -> Changes {
    crate::observer::checked("ssa::ranges::simplify", ir, simplify_unchecked)
}

fn simplify_unchecked(ir: &mut FunctionIr) -> Changes {
    let Some(mut ssa) = super::take(ir) else {
        return Changes::default();
    };
    let ranges = Ranges::solve(&ssa);
    let mut changes = Changes::default();
    let mut rewritten = Vec::new();
    for (block, contents) in ssa.ir.code.blocks.iter().enumerate() {
        if !ranges.executable(block) {
            continue;
        }
        let before = changes;
        let first = rewritten.len();
        for (position, stmt) in contents.stmts.iter().enumerate() {
            if let Some(stmt) = rewrite_stmt(stmt, &ranges, block, &mut changes) {
                rewritten.push((block, position, Some(stmt)));
            }
        }
        if let Some((position, last)) = contents.stmts.iter().enumerate().next_back() {
            let known = rewritten[first..]
                .last()
                .filter(|(_, at, _)| *at == position);
            let last = known.and_then(|(_, _, stmt)| stmt.as_ref()).unwrap_or(last);
            let next = ssa.ir.code.blocks.get(block + 1).map(|next| next.start);
            if let Some(end) = terminate(last, &ranges, block, next, &mut changes) {
                rewritten.push((block, position, end));
            }
        }
        if changes == before {
            rewritten.truncate(first);
        }
    }
    for (block, position, stmt) in rewritten {
        let stmts = &mut ssa.ir.code.blocks[block].stmts;
        match stmt {
            Some(stmt) => stmts[position] = stmt,
            None => stmts.truncate(position),
        }
    }
    *ir = super::lower(ssa);
    if changes.branches + changes.cases + changes.defaults > 0 {
        drop_unreachable(ir);
    }
    changes
}

/// Removes the blocks no path from the entry reaches any more, unless one leads to a
/// place not known.
fn drop_unreachable(ir: &mut FunctionIr) {
    let cfg = Cfg::of(ir);
    let Some(reached) = cfg.reached_within() else {
        return;
    };
    let mut reached = reached.iter();
    ir.code.blocks.retain(|_| reached.next() == Some(&true));
}

/// What `stmt` becomes, where anything in it changes.
fn rewrite_stmt(stmt: &Stmt, ranges: &Ranges, block: usize, changes: &mut Changes) -> Option<Stmt> {
    let mut rewritten = None;
    for (position, expr) in stmt.operands().into_iter().enumerate() {
        let expr = match &stmt.kind {
            StmtKind::Assign { .. } | StmtKind::Ret { .. } => {
                rewrite_value(expr, ranges, block, changes)
            }
            StmtKind::Brif { .. } => rewrite(expr, ranges, block, Width::Free, changes),
            _ => rewrite(expr, ranges, block, Width::Typed, changes),
        };
        if let Some(expr) = expr {
            let stmt = rewritten.get_or_insert_with(|| stmt.clone());
            let operand = stmt.operands_mut().into_iter().nth(position);
            *operand.expect("an operand of the same statement") = expr;
        }
    }
    // A value that is one or zero is above zero when it is not
    // zero: the outcome of a comparison, tested as a signed number.
    if let StmtKind::Brif { cond, lhs, rhs, .. } = &rewritten.as_ref().unwrap_or(stmt).kind
        && matches!(rhs, Expr::Const(0, _))
        && matches!(cond, Cond::Gt | Cond::Le)
        && ranges
            .eval(lhs, block, MAX_GUARD_DEPTH)
            .is_some_and(|fact| fact.hi <= 1)
    {
        if let StmtKind::Brif { cond, .. } = &mut rewritten.get_or_insert_with(|| stmt.clone()).kind
        {
            *cond = if *cond == Cond::Gt {
                Cond::Ne
            } else {
                Cond::Eq
            };
        }
        changes.comparisons += 1;
    }
    rewritten
}

/// Whether what a variable is assigned may take its type from the expression, or only
/// an operation of a width of its own reads it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Width {
    Typed,
    Free,
}

/// What a variable is assigned or the function returns becomes, where anything in it
/// changes, keeping the shapes its type is read from: a mask to a register's width, and the
/// bits a partial register write keeps.
fn rewrite_value(
    value: &Expr,
    ranges: &Ranges,
    block: usize,
    changes: &mut Changes,
) -> Option<Expr> {
    if let Some(constant) = fold(value, ranges, block, changes) {
        return Some(constant);
    }
    let kept = |expr: &Expr| {
        matches!(expr, Expr::Bin { op: BinOp::And, lhs, rhs, .. }
            if matches!(lhs.as_ref(), Expr::Reg { .. })
                && matches!(rhs.as_ref(), Expr::Const(keep, _) if [8, 16, 32].iter().any(|bits| *keep == !mask(*bits))))
    };
    match value {
        Expr::Bin {
            op: BinOp::And,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(0xff | 0xffff | 0xffff_ffff, _)) => {
            with_children(value, |position, lhs| {
                (position == 0)
                    .then(|| rewrite(lhs, ranges, block, Width::Typed, changes))
                    .flatten()
            })
        }
        Expr::Bin {
            op: BinOp::Or,
            lhs,
            rhs,
            ..
        } if kept(lhs) || kept(rhs) => {
            let written = usize::from(kept(lhs));
            with_children(value, |position, expr| {
                (position == written)
                    .then(|| rewrite_value(expr, ranges, block, changes))
                    .flatten()
            })
        }
        other => rewrite(other, ranges, block, Width::Typed, changes),
    }
}

/// `expr` with what `rewrite` makes of its operands, each given with its position, where it
/// makes anything of one.
fn with_children(
    expr: &Expr,
    mut rewrite: impl FnMut(usize, &Expr) -> Option<Expr>,
) -> Option<Expr> {
    let mut rewritten = None;
    for (position, child) in children(expr).into_iter().enumerate() {
        if let Some(child) = rewrite(position, child) {
            let expr = rewritten.get_or_insert_with(|| expr.clone());
            let operand = children_mut(expr).into_iter().nth(position);
            *operand.expect("an operand of the same expression") = child;
        }
    }
    rewritten
}

/// A branch the facts decide becomes a jump or falls through; a switch
/// loses the cases its index never takes, and its default when every value
/// it takes has a case. What the `last` statement becomes, where it changes; none in its place
/// where the code only runs on.
fn terminate(
    last: &Stmt,
    ranges: &Ranges,
    block: usize,
    next: Option<u64>,
    changes: &mut Changes,
) -> Option<Option<Stmt>> {
    let jump = |target| {
        (Some(target) != next).then_some(Stmt {
            at: last.at,
            kind: StmtKind::Br { target },
        })
    };
    match &last.kind {
        StmtKind::Brif {
            cond,
            width,
            lhs,
            rhs,
            target,
            ..
        } => {
            let a = ranges.eval(lhs, block, MAX_GUARD_DEPTH)?;
            let b = ranges.eval(rhs, block, MAX_GUARD_DEPTH)?;
            let taken = decide(*cond, a, b, u32::from(*width))?;
            if next.is_none() || !ranges.starts.contains_key(target) {
                return None;
            }
            changes.branches += 1;
            Some(taken.then(|| jump(*target)).flatten())
        }
        StmtKind::Switch {
            width,
            index,
            cases,
            default,
            open,
            ..
        } => {
            let fact = ranges.eval(&index.clone().low(*width), block, MAX_GUARD_DEPTH)?;
            if *open && !covered(fact, *width, cases) {
                return None;
            }
            let kept: Vec<(i64, u64)> = cases
                .iter()
                .copied()
                .filter(|(case, _)| fact.contains(vlk_ir::ir::semantics::case(*case, *width)))
                .collect();
            // A default that cases lead to as well stays, so they read as it.
            let shared = kept.iter().any(|(_, target)| Some(*target) == *default);
            let default_kept = if covered(fact, *width, cases) && !shared {
                None
            } else {
                *default
            };
            let mut targets: Vec<u64> = kept
                .iter()
                .map(|(_, target)| *target)
                .chain(default_kept)
                .collect();
            targets.sort_unstable();
            targets.dedup();
            let whole = kept.len() == cases.len() && default_kept == *default;
            if targets.is_empty() || whole && !*open && targets.len() > 1 {
                return None;
            }
            changes.cases += cases.len() - kept.len();
            if default_kept != *default || *open {
                changes.defaults += 1;
            }
            if let [target] = targets[..] {
                changes.branches += usize::from(whole);
                return Some(jump(target));
            }
            let mut switch = last.clone();
            if let StmtKind::Switch {
                cases,
                default,
                open,
                ..
            } = &mut switch.kind
            {
                *cases = kept;
                *default = default_kept;
                *open = false;
            }
            Some(Some(switch))
        }
        _ => None,
    }
}

/// The constant `expr` is. The results of a function stay apart.
fn fold(expr: &Expr, ranges: &Ranges, block: usize, changes: &mut Changes) -> Option<Expr> {
    if matches!(
        expr,
        Expr::Const(..)
            | Expr::Apply {
                op: Operation::Results,
                ..
            }
    ) {
        return None;
    }
    let (value, origin) = ranges.folded(expr, block)?;
    changes.constants += 1;
    Some(Expr::literal(value, origin))
}

/// What `expr` becomes, where anything in it changes, keeping its width as `context` asks.
fn rewrite(
    expr: &Expr,
    ranges: &Ranges,
    block: usize,
    context: Width,
    changes: &mut Changes,
) -> Option<Expr> {
    if let Some(constant) = fold(expr, ranges, block, changes) {
        return Some(constant);
    }
    let rewritten = with_children(expr, |position, child| {
        let part = match expr {
            Expr::Bin {
                op: BinOp::Sar | BinOp::DivS | BinOp::ModS,
                ..
            } => Width::Free,
            Expr::Bin { .. } => context,
            Expr::Select(_) if position < 2 => Width::Free,
            Expr::Select(_) => context,
            _ => Width::Typed,
        };
        rewrite(child, ranges, block, part, changes)
    });
    let outer = width(expr);
    let operands_settled = rewritten.as_ref().unwrap_or(expr);
    settle(operands_settled, outer, ranges, block, context, changes).or(rewritten)
}

/// What `expr` of the width `outer`, whose operands are rewritten already, becomes itself.
fn settle(
    expr: &Expr,
    outer: u32,
    ranges: &Ranges,
    block: usize,
    context: Width,
    changes: &mut Changes,
) -> Option<Expr> {
    match expr {
        Expr::Reg { index, width } => {
            let value = ranges
                .read(*index, u32::from(*width), block, MAX_GUARD_DEPTH)
                .and_then(Fact::singleton)?;
            changes.constants += 1;
            Some(Expr::literal(value, ranges.origin(*index, value, block)))
        }
        Expr::SignExtend { value, width } => {
            let bits = u32::from(*width) * 8;
            if let Expr::Reg { index, width: read } = value.as_ref()
                && u32::from(*read) == bits
                && ranges.sign_extended(*index, bits)
            {
                changes.extensions += 1;
                return Some(Expr::reg(*index, 64));
            }
            let extended = bits < 64
                && vlk_ir::ir::semantics::width(value) == 64
                && ranges
                    .eval(value, block, MAX_GUARD_DEPTH)
                    .is_some_and(|fact| fact.hi < 1 << (bits - 1));
            extended.then(|| {
                changes.extensions += 1;
                (**value).clone()
            })
        }
        Expr::Bin {
            op,
            width,
            lhs,
            rhs,
            ..
        } => {
            let fits =
                |expr: &Expr| vlk_ir::ir::semantics::width(expr) == outer || context == Width::Free;
            if *op == BinOp::And
                && let Some(kept) = rhs.known_bits()
                && let Some(fact) = ranges.eval(lhs, block, MAX_GUARD_DEPTH)
            {
                let fact = fact.anywhere();
                if fact.possible() & !kept == 0 && fits(lhs) {
                    changes.masks += 1;
                    return Some((**lhs).clone());
                }
                if fact.possible() & kept == 0 {
                    changes.masks += 1;
                    return Some(Expr::number(0));
                }
            }
            let computed = matches!((&**lhs, &**rhs), (Expr::Const(..), Expr::Const(..)))
                .then(|| Expr::op(*op, *width, (**lhs).clone(), (**rhs).clone()));
            let highest =
                |term: &Expr| Some(ranges.eval(term, block, MAX_GUARD_DEPTH)?.anywhere().hi);
            if *op == BinOp::Shr
                && let Some(shorter) =
                    crate::ssa::multiples::shifted_back(computed.as_ref().unwrap_or(expr), highest)
                && fits(&shorter)
            {
                changes.shifts += 1;
                return Some(shorter);
            }
            computed
        }
        Expr::Select(select) => {
            // A choice the facts decide is the value chosen, as a branch
            // they decide is a jump.
            let a = ranges.eval(&select.lhs, block, MAX_GUARD_DEPTH)?;
            let b = ranges.eval(&select.rhs, block, MAX_GUARD_DEPTH)?;
            let holds = decide(select.cond, a, b, u32::from(select.width))?;
            changes.branches += 1;
            let chosen = if holds { &select.then } else { &select.els };
            Some(chosen.clone())
        }
        Expr::Const(..) | Expr::Load { .. } | Expr::Apply { .. } => None,
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod constants_tests;

#[cfg(kani)]
mod proofs;
