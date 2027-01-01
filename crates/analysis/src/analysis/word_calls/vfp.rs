//! The floats a function built for the VFP variant of the ARM procedure call
//! standard takes and returns, from how its code reads s0 to s15 and the
//! stack: a single register read alone is a float, a double register read
//! whole a double.

use std::collections::BTreeMap;
use vlk_arch::arch::RegisterIndex;

use vlk_arch::arch::arm32::D0;
use vlk_base::target::{FloatAbi, Isa};
use vlk_ir::ir::{BinOp, Expr, Stmt, StmtKind};
use vlk_types::types::{CType, Precision};

use crate::conventions::words::Location;

/// The double register d0 to d7 that `index` names, by number.
fn argument_double(index: RegisterIndex) -> Option<RegisterIndex> {
    index.checked_sub(D0).filter(|number| *number < 8)
}

/// The single registers of d0 to d7 that `expr` reads, one bit each: those
/// it reads alone, and those it reads as halves of a double register.
pub(super) fn reads(expr: &Expr) -> (u16, u16) {
    let low = |expr: &Expr| match expr {
        Expr::Reg { index, .. } => argument_double(*index).map(|number| 1u16 << (number * 2)),
        Expr::Bin {
            op: BinOp::Shr,
            lhs,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(32, _)) => match lhs.as_ref() {
            Expr::Reg { index, .. } => argument_double(*index).map(|number| 2u16 << (number * 2)),
            _ => None,
        },
        _ => None,
    };
    match expr {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(0xffff_ffff, _))
            && let Some(single) = low(lhs) =>
        {
            (single, 0)
        }
        Expr::Reg { index, .. } => (
            0,
            argument_double(*index).map_or(0, |number| 3 << (number * 2)),
        ),
        _ => vlk_ir::ir::visit::children(expr).into_iter().fold(
            (0, 0),
            |(singles, doubles), child| {
                let (more, wider) = reads(child);
                (singles | more, doubles | wider)
            },
        ),
    }
}

/// The single registers of d0 to d7 an assignment of `value` to `register`
/// writes, and the part of `value` that reads: writing one single, or a
/// lane, keeps the rest of its double register, which is no read.
pub(super) fn written(register: RegisterIndex, value: &Expr) -> (u16, &Expr) {
    let Some(number) = argument_double(register) else {
        return (0, value);
    };
    let kept = |expr: &Expr| match expr {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if matches!(lhs.as_ref(), Expr::Reg { index, .. } if *index == register) => {
            match rhs.as_ref() {
                Expr::Const(mask, _) => Some(*mask),
                _ => None,
            }
        }
        _ => None,
    };
    let (mask, rest) = match value {
        Expr::Bin {
            op: BinOp::Or,
            lhs,
            rhs,
            ..
        } => match (kept(lhs), kept(rhs)) {
            (Some(mask), _) => (mask, rhs.as_ref()),
            (_, Some(mask)) => (mask, lhs.as_ref()),
            _ => (0, value),
        },
        // What remains of the register once a zero is written in part.
        _ => match kept(value) {
            Some(mask) => (mask, &Expr::Const(0, vlk_ir::ir::Origin::Number)),
            None => (0, value),
        },
    };
    let halves = u16::from(mask as u32 != u32::MAX) | u16::from(mask >> 32 != 0xffff_ffff) << 1;
    (halves << (number * 2), rest)
}

/// Which of s0 to s15 an assignment sets, alone and as halves of a double register.
pub(crate) fn set_halves(stmts: &[Stmt], position: usize) -> (u16, u16) {
    let StmtKind::Assign { dest, value } = &stmts[position].kind else {
        return (0, 0);
    };
    let (halves, _) = written(dest.index, value);
    if halves & (halves >> 1) & 0x5555 == 0 {
        (halves, 0)
    } else {
        (0, halves)
    }
}

/// Which of s0 to s15 `calls` set as floats, each given as by [`set_halves`]. A double is
/// set whole, but for what sets its halves one after the other, so that a call that sets the
/// lower one alone tells a float.
pub(crate) fn singles_set(calls: &[(u16, u16)]) -> u16 {
    let mut singles = 0;
    for lower in (0..16).step_by(2) {
        let of = |mask: u16| mask >> lower & 3;
        let any = calls.iter().fold(0, |any, (alone, _)| any | of(*alone));
        let whole = calls.iter().any(|(_, whole)| of(*whole) != 0);
        if any != 0 && (!whole || calls.iter().any(|(alone, _)| of(*alone) == 1)) {
            singles |= if any & 2 != 0 { 3 } else { 1 } << lower;
        }
    }
    singles
}

/// The loads of `value`, a value given to a float register, and the
/// precision each loads.
pub(super) fn loads(value: &Expr) -> Vec<(&Expr, Precision)> {
    let mut found = Vec::new();
    let mut pending = vec![value];
    while let Some(expr) = pending.pop() {
        match expr {
            Expr::Load { addr, width: 4, .. } => found.push((addr.as_ref(), Precision::Single)),
            Expr::Load { addr, width: 8, .. } => found.push((addr.as_ref(), Precision::Double)),
            _ => pending.extend(vlk_ir::ir::visit::children(expr)),
        }
    }
    found
}

pub(crate) fn float(precision: Precision) -> CType {
    CType::Named(precision.name().to_owned())
}

/// The parameters that put the floats read in single registers `singles`
/// and double registers `doubles` after the core register ones in `params`,
/// then the stack's by offset: floats take the registers in order of
/// number, a double or float filling any register the code leaves unread
/// below the last, and all of them when a float lies on the stack, as the
/// standard passes one there only once the registers run out. A word left
/// out on the stack is an integer once `core_full`, else a float. `None`
/// where the standard would not place them so.
pub(super) fn parameters(
    mut params: Vec<CType>,
    core_full: bool,
    singles: u16,
    doubles: u16,
    stack: &BTreeMap<i64, CType>,
) -> Option<Vec<CType>> {
    let mut expected = Vec::new();
    let stack_float = stack.values().any(|ty| ty.precision().is_some());
    let end = if stack_float {
        16
    } else {
        16 - (singles | doubles).leading_zeros()
    };
    let mut single = 0;
    while single < end {
        // A double register left unread is one double.
        if single % 2 == 0 && (doubles >> single & 3 != 0 || (singles | doubles) >> single & 3 == 0)
        {
            expected.push((params.len(), Location::Float(single as u8), true));
            params.push(float(Precision::Double));
            single += 2;
        } else {
            expected.push((params.len(), Location::Float(single as u8), false));
            params.push(float(Precision::Single));
            single += 1;
        }
    }
    let gap = if core_full {
        CType::U32
    } else {
        float(Precision::Single)
    };
    let mut next = 0;
    for (offset, ty) in stack {
        let pair = ty.precision() == Some(Precision::Double) || crate::conventions::words::wide(ty);
        if *offset < next || (pair && offset % 8 != 0) {
            return None;
        }
        while next < *offset {
            if !(pair && next + 4 == *offset) {
                expected.push((params.len(), Location::Stack(next), false));
                params.push(gap.clone());
            }
            next += 4;
        }
        expected.push((params.len(), Location::Stack(*offset), pair));
        params.push(ty.clone());
        next = offset + if pair { 8 } else { 4 };
    }
    let placed = crate::conventions::words::locations(
        Isa::Arm32,
        vlk_types::types::Convention::Aapcs32,
        FloatAbi::Double,
        &params,
        None,
    )?;
    expected
        .iter()
        .all(|(index, location, pair)| {
            let (found, wide) = placed[*index];
            wide == *pair
                && match (found, location) {
                    (Location::Float(a), Location::Float(b)) => a == *b,
                    (Location::Stack(a), Location::Stack(b)) => a == *b,
                    _ => false,
                }
        })
        .then_some(params)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn d(number: RegisterIndex) -> Expr {
        Expr::reg(D0 + number, 64)
    }

    fn low(value: Expr) -> Expr {
        Expr::bin(BinOp::And, value, Expr::number(0xffff_ffff))
    }

    fn high(value: Expr) -> Expr {
        Expr::bin(BinOp::Shr, value, Expr::number(32))
    }

    #[test]
    fn a_half_read_alone_is_a_single_and_a_whole_register_a_double() {
        assert_eq!(reads(&low(d(1))), (1 << 2, 0));
        assert_eq!(reads(&low(high(d(1)))), (1 << 3, 0));
        assert_eq!(reads(&d(3)), (0, 3 << 6));
        // A double moved to two core registers is read whole.
        assert_eq!(reads(&high(d(0))), (0, 3));
        // d8 and above pass nothing.
        assert_eq!(reads(&low(d(8))), (0, 0));
        assert_eq!(
            reads(&Expr::bin(BinOp::Add, low(d(0)), low(high(d(2))))),
            (1 | 1 << 5, 0)
        );
    }

    #[test]
    fn writing_a_single_keeps_the_other_half_unread() {
        let value = low(d(5));
        let even = Expr::bin(
            BinOp::Or,
            Expr::bin(BinOp::And, d(1), Expr::number(0xffff_ffff_0000_0000)),
            value.clone(),
        );
        assert_eq!(written(D0 + 1, &even), (1 << 2, &value));
        let odd = Expr::bin(
            BinOp::Or,
            Expr::bin(BinOp::And, d(1), Expr::number(0xffff_ffff)),
            value.clone(),
        );
        assert_eq!(written(D0 + 1, &odd), (1 << 3, &value));
        // A zero written to a single leaves only the kept half.
        let zeroed = Expr::bin(BinOp::And, d(0), Expr::number(0xffff_ffff_0000_0000));
        assert_eq!(written(D0, &zeroed), (1, &Expr::number(0)));
        // A lane of sixteen bits writes part of s1.
        let lane = Expr::bin(
            BinOp::Or,
            value.clone(),
            Expr::bin(BinOp::And, d(2), Expr::number(0x0000_ffff_ffff_ffff)),
        );
        assert_eq!(written(D0 + 2, &lane), (1 << 5, &value));
        assert_eq!(written(D0 + 2, &value), (3 << 4, &value));
        assert_eq!(written(D0 + 9, &value), (0, &value));
    }

    fn kinds(params: &[CType]) -> String {
        params
            .iter()
            .map(|ty| match ty.precision() {
                Some(Precision::Single) => 'f',
                Some(Precision::Double) => 'd',
                None if crate::conventions::words::wide(ty) => 'l',
                None => 'i',
            })
            .collect()
    }

    #[test]
    fn floats_take_registers_in_order_of_number() {
        let none = BTreeMap::new();
        // s0, d1, s1, d2, s6: the floats back-fill s1.
        let params = parameters(Vec::new(), false, 1 | 2 | 1 << 6, 0xf << 2, &none);
        assert_eq!(kinds(&params.expect("placed")), "ffddf");
        // An unread s1 below the last read register takes a float, an
        // unread d0 a double.
        let params = parameters(vec![CType::I32], false, 1 | 1 << 2, 0, &none);
        assert_eq!(kinds(&params.expect("placed")), "ifff");
        let params = parameters(Vec::new(), false, 0, 3 << 2, &none);
        assert_eq!(kinds(&params.expect("placed")), "dd");
    }

    #[test]
    fn a_float_on_the_stack_follows_every_float_register() {
        let mut stack = BTreeMap::new();
        stack.insert(0, float(Precision::Double));
        stack.insert(8, float(Precision::Single));
        // s1, which a double's alignment skipped, is taken though unread.
        let params = parameters(Vec::new(), false, 1, 0xfffc, &stack);
        assert_eq!(kinds(&params.expect("placed")), "ffddddddddf");
        // A float after a gap on the stack.
        let mut stack = BTreeMap::new();
        stack.insert(4, float(Precision::Single));
        let params = parameters(Vec::new(), false, 0xffff, 0, &stack);
        assert_eq!(kinds(&params.expect("placed")), "ffffffffffffffffff");
    }

    #[test]
    fn integers_on_the_stack_need_every_core_register() {
        let mut stack = BTreeMap::new();
        stack.insert(0, CType::U64);
        stack.insert(12, CType::U32);
        let core = vec![CType::U64, CType::U32, CType::U32];
        let params = parameters(core, true, 1, 4, &stack);
        assert_eq!(kinds(&params.expect("placed")), "liiffdlii");
        // Without them the words would go in core registers.
        let mut stack = BTreeMap::new();
        stack.insert(0, CType::U32);
        assert!(parameters(vec![CType::I32], false, 1, 0, &stack).is_none());
        // A double on the stack is aligned to eight bytes.
        let mut stack = BTreeMap::new();
        stack.insert(4, float(Precision::Double));
        assert!(parameters(Vec::new(), false, 0xffff, 0, &stack).is_none());
    }
}
