use super::operation::{is_comparison, operation};
use super::{Ctx, load, print};
use crate::render::int::{ALL, Int, Printed, converted, value_width};
use vlk_ir::ir::{BinOp, Cond, Expr, Select};
use vlk_types::types::CType;

pub(crate) fn condition(cond: Cond, width: u8, lhs: &Expr, rhs: &Expr, ctx: &Ctx<'_>) -> String {
    if matches!(cond, Cond::Eq | Cond::Ne)
        && matches!(lhs, Expr::Const(0, _))
        && !matches!(rhs, Expr::Const(0, _))
    {
        return condition(cond, width, rhs, lhs, ctx);
    }
    let bits = u32::from(width);
    // A plain char is zero exactly when its byte is zero, with either sign.
    let zero_test = match lhs {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(mask, _) if mask & 0xff == 0xff) => lhs.as_ref(),
        _ => lhs,
    };
    if matches!(cond, Cond::Eq | Cond::Ne)
        && matches!(rhs, Expr::Const(0, _))
        && let Expr::Load { addr, width: 1, .. } = zero_test
        && (crate::render::naming::plain_char_access(addr, ctx)
            || crate::render::naming::member_access(addr, 1, ctx)
                .is_some_and(|member| member.plain_char()))
    {
        let value = load(addr, 1, false, ctx).within(7, false).text;
        return format!("{value} {} 0", if cond == Cond::Eq { "==" } else { "!=" });
    }
    // A test of the sign bit of a signed variable is a comparison with zero.
    if let (Cond::Ne | Cond::Eq, Expr::Const(0, _)) = (cond, rhs)
        && let Expr::Bin {
            op: BinOp::And,
            lhs: value,
            rhs: mask,
            ..
        } = lhs
        && let (Expr::Reg { index, width }, Expr::Const(mask, _)) = (value.as_ref(), mask.as_ref())
        && let Some(bits) = [8u8, 16, 32, 64]
            .into_iter()
            .find(|bits| *bits <= *width && *mask == 1 << (bits - 1))
        && ctx
            .known(*index)
            .declared
            .is_some_and(|declared| declared.signed && declared.bits == u32::from(bits))
    {
        let signed = if cond == Cond::Eq { Cond::Ge } else { Cond::Lt };
        return condition(signed, bits, &Expr::reg(*index, bits), rhs, ctx);
    }
    if let (Cond::Ne | Cond::Eq, Expr::Const(0, _)) = (cond, rhs)
        && let Some((tested, bits)) = tested_field(lhs, bits, ctx)
    {
        return condition(cond, bits, &tested, rhs, ctx);
    }
    if let (Cond::Ne | Cond::Eq, Expr::Const(0, _)) = (cond, rhs)
        && let Some((text, _)) = logic(lhs, cond == Cond::Eq, ctx)
    {
        return text;
    }
    if let (Cond::Ne | Cond::Eq, Expr::Const(0, _), Expr::Apply { op, args }) = (cond, rhs, lhs)
        && is_comparison(*op)
    {
        let text = operation(*op, args, ctx).text;
        return if cond == Cond::Eq {
            format!("!({text})")
        } else {
            text
        };
    }
    if let Some(sign) = flag_word(cond, lhs, rhs) {
        let negative = matches!(cond, Cond::Mi | Cond::Vs);
        let sign_test = if negative { Cond::Lt } else { Cond::Ge };
        return condition(sign_test, width, &sign, &Expr::number(0), ctx);
    }
    let strength = match cond {
        Cond::Eq | Cond::Ne => 7,
        _ => 8,
    };
    let [mut a, mut b] = compared(cond, bits, lhs, rhs, ctx);
    // A value tested against the descriptor of a Go type, as a type switch
    // tests it, reads against the type's name.
    if matches!(cond, Cond::Eq | Cond::Ne)
        && let Expr::Const(address, _) = rhs
        && ctx.symbols.go_types.contains(address)
        && let Some(name) =
            crate::render::naming::global_pointer(rhs, crate::render::globals::View::Address, ctx)
    {
        b = Printed::new(
            format!("(uintptr_t){}", crate::render::naming::whole(name)),
            Int::U64,
            ALL,
            13,
        );
    }
    // C compares in the common type of the two sides: an unsigned test of
    // values one of which may be negative there reads one side unsigned,
    // which takes the other along.
    let common = a.ty.common(b.ty);
    let below_sign = |printed: &crate::render::int::Printed, expr: &Expr| match expr {
        Expr::Const(value, _) => *value >> (common.bits - 1) == 0,
        _ => {
            matches!(printed.range, crate::render::int::Range::Unsigned(bits) if bits < common.bits)
        }
    };
    if matches!(cond, Cond::Cs | Cond::Cc | Cond::Hi | Cond::Ls)
        && common.signed
        && !(below_sign(&a, lhs) && below_sign(&b, rhs))
    {
        if matches!(lhs, Expr::Const(..)) {
            b = b.clone().cast(common.bits, false, b.exact);
        } else {
            a = a.clone().cast(common.bits, false, a.exact);
        }
    }
    // A bounded unsigned operand can keep C's common type unsigned even
    // after the other operand has been reread as signed.
    if matches!(cond, Cond::Lt | Cond::Ge | Cond::Gt | Cond::Le)
        && !common.signed
        && !(below_sign(&a, lhs) && below_sign(&b, rhs))
    {
        a = a.cast(bits, true, bits);
        b = b.cast(bits, true, bits);
    }
    let a = a.within(strength, false).text;
    let b = b.within(strength, true).text;
    match cond {
        Cond::Eq => format!("{a} == {b}"),
        Cond::Ne => format!("{a} != {b}"),
        Cond::Lt => format!("{a} < {b}"),
        Cond::Ge => format!("{a} >= {b}"),
        Cond::Gt => format!("{a} > {b}"),
        Cond::Le => format!("{a} <= {b}"),
        Cond::Cs => format!("{a} >= {b}"),
        Cond::Cc => format!("{a} < {b}"),
        Cond::Hi => format!("{a} > {b}"),
        Cond::Ls => format!("{a} <= {b}"),
        Cond::Mi | Cond::Pl | Cond::Vs | Cond::Vc => {
            unreachable!("a test of one flag is printed as a test of a sign")
        }
    }
}

/// Some bits of a byte of which `tested` keeps the low `bits` bits, as those bits of the
/// wider field the byte is in, and the field's width in bits.
fn tested_field(tested: &Expr, bits: u32, ctx: &Ctx<'_>) -> Option<(Expr, u8)> {
    let Expr::Bin {
        op: BinOp::And,
        lhs,
        rhs,
        ..
    } = tested
    else {
        return None;
    };
    let (
        Expr::Load {
            addr,
            width: 1,
            signed,
        },
        Expr::Const(mask, _),
    ) = (lhs.as_ref(), rhs.as_ref())
    else {
        return None;
    };
    let kept = mask & vlk_ir::ir::semantics::mask(bits);
    let sign = if *signed && kept > 0xff { 0x80 } else { 0 };
    let kept = kept & 0xff | sign;
    if matches!(kept, 0 | 0xff) {
        return None;
    }
    let field = crate::render::naming::field_around(addr, ctx)?;
    let place = if ctx.ir.big_endian {
        field.width - 1 - field.byte
    } else {
        field.byte
    };
    let value = Expr::load(field.addr, field.width);
    let kept = Expr::number(kept << (8 * place));
    Some((Expr::bin(BinOp::And, value, kept), field.width * 8))
}

/// The value whose sign is the flag `cond` tests after comparing `lhs` with
/// `rhs`: their difference for the negative flag, and for the overflow flag
/// what is negative where the difference has the wrong sign.
fn flag_word(cond: Cond, lhs: &Expr, rhs: &Expr) -> Option<Expr> {
    let difference = match rhs {
        Expr::Const(0, _) => lhs.clone(),
        _ => Expr::bin(BinOp::Sub, lhs.clone(), rhs.clone()),
    };
    match cond {
        Cond::Mi | Cond::Pl => Some(difference),
        Cond::Vs | Cond::Vc => Some(Expr::bin(
            BinOp::And,
            Expr::bin(BinOp::Xor, lhs.clone(), rhs.clone()),
            Expr::bin(BinOp::Xor, lhs.clone(), difference),
        )),
        _ => None,
    }
}

/// The index a switch compares with its case values, which it reads as an
/// equality does.
pub(crate) fn switch_index(index: &Expr, width: u8, ctx: &Ctx<'_>) -> Printed {
    let [index, _] = compared(Cond::Eq, u32::from(width), index, &Expr::number(0), ctx);
    index.address_integer()
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Reading {
    Equal,
    Signed,
    Unsigned,
}

fn reading(cond: Cond) -> Reading {
    match cond {
        Cond::Lt | Cond::Ge | Cond::Gt | Cond::Le => Reading::Signed,
        Cond::Cs | Cond::Cc | Cond::Hi | Cond::Ls => Reading::Unsigned,
        _ => Reading::Equal,
    }
}

/// C compares at the type it converts both operands to; an operand it would read
/// otherwise is cast to the type of the comparison's width and sign.
fn compared(cond: Cond, bits: u32, lhs: &Expr, rhs: &Expr, ctx: &Ctx<'_>) -> [Printed; 2] {
    let reading = reading(cond);
    let side = |side: &Expr| match side {
        // A signed comparison reads a constant with the top bit of the
        // operands' width set as the negative number it is.
        Expr::Const(value, _)
            if reading == Reading::Signed
                && *value & vlk_ir::ir::semantics::mask(bits) == *value
                && (*value >> (bits - 1)) & 1 == 1 =>
        {
            super::signed_constant(*value, bits)
        }
        _ if bits == u32::from(vlk_arch::arch::pointer_bits(ctx.isa))
            && vlk_ir::ir::frame::frame_slot(side, 0, vlk_arch::arch::stack_pointer(ctx.isa))
                .is_some() =>
        {
            match ctx.bound_at(side) {
                Some(address) => super::pointer(side, address.clone(), 10, ctx),
                None => super::print_value_at(side, ctx, bits, /* integer */ false),
            }
        }
        _ => print(side, ctx, bits),
    };
    let exprs = [lhs, rhs];
    let mut sides = [side(lhs), side(rhs)];
    if reading == Reading::Equal
        && ctx.whole_address(bits as u8)
        && (sides[0].is_pointer() || sides[1].is_pointer())
        && sides
            .iter()
            .zip(exprs)
            .all(|(printed, expr)| printed.is_pointer() || matches!(expr, Expr::Const(0, _)))
    {
        for (index, expr) in exprs.iter().enumerate() {
            if sides[index].is_pointer()
                && sides[1 - index].is_pointer()
                && vlk_ir::ir::frame::frame_slot(expr, 0, vlk_arch::arch::stack_pointer(ctx.isa))
                    .is_some()
                && sides[index].kind != sides[1 - index].kind
            {
                sides[index] = Printed::pointer(
                    format!("(void *)({})", sides[index].text),
                    12,
                    Some(CType::Void),
                );
            }
        }
        return sides;
    }
    let whole_addresses = reading != Reading::Signed
        && ctx.whole_address(bits as u8)
        && sides
            .iter()
            .zip(exprs)
            .all(|(printed, expr)| printed.is_pointer() || holds_address(expr, ctx));
    sides = sides.map(Printed::address_integer);
    if whole_addresses {
        return sides;
    }
    // Against zero an equality asks only whether the compared bits are
    // clear, which any extension of them keeps: a value that fits in them
    // needs no cast to their width.
    if reading == Reading::Equal {
        for index in 0..2 {
            let bare = sides[index].uncast(bits);
            if matches!(exprs[1 - index], Expr::Const(0, _))
                && bare.kind == crate::render::int::ValueKind::Integer
                && bare.exact >= bits
                && (bare.signed_bits() <= bits || bare.unsigned_bits() <= bits)
            {
                sides[index] = bare;
                return sides;
            }
        }
    }
    // A cast changes the type the other operand is converted to.
    for _ in 0..2 {
        let ty = sides[0].ty.common(sides[1].ty);
        for (printed, expr) in sides.iter_mut().zip(exprs) {
            if !compares(printed, expr, ty, reading, bits, ctx) {
                *printed = reread(printed, expr, reading, bits, ctx);
            }
        }
    }
    sides
}

/// Whether `expr` is a variable that holds an address of the host's width, or an offset
/// from one.
fn holds_address(expr: &Expr, ctx: &Ctx<'_>) -> bool {
    match expr {
        // A parameter declared with 32 bits holds an address cut to them.
        Expr::Reg { index, .. } => {
            let known = ctx.known(*index);
            known.address && known.declared.is_none_or(|declared| declared.bits == 64)
        }
        Expr::Bin {
            op: BinOp::Add | BinOp::Sub,
            lhs,
            rhs,
            ..
        } => matches!(rhs.as_ref(), Expr::Const(..)) && holds_address(lhs, ctx),
        _ => false,
    }
}

/// Whether C, converting `printed` to `ty`, compares the value the IR
/// compares for `expr`.
fn compares(
    printed: &Printed,
    expr: &Expr,
    ty: Int,
    reading: Reading,
    bits: u32,
    ctx: &Ctx<'_>,
) -> bool {
    if converted(printed, ty) < bits {
        return false;
    }
    // C compares no more bits than the IR, extended as the IR's are, with the
    // comparison's sign.
    if ty.bits <= bits
        && match reading {
            Reading::Equal => true,
            Reading::Signed => ty.signed,
            Reading::Unsigned => !ty.signed,
        }
    {
        return true;
    }
    // Or the value C compares is the IR's operand, extended as the
    // comparison reads it.
    let unsigned = if printed.exact == ALL {
        printed.unsigned_bits().min(value_width(expr, ctx))
    } else {
        printed.unsigned_bits()
    };
    let as_unsigned = unsigned <= bits && (!ty.signed || unsigned < ty.bits);
    match reading {
        Reading::Equal | Reading::Unsigned => as_unsigned,
        Reading::Signed => {
            let signed = printed.signed_bits().min(unsigned.saturating_add(1));
            unsigned < bits || (ty.signed && signed <= bits)
        }
    }
}

/// A mask to the comparison's width goes, as the cast truncates; memory read as signed
/// names the signed type instead; a narrow unsigned mask stays.
fn reread(printed: &Printed, expr: &Expr, reading: Reading, bits: u32, ctx: &Ctx<'_>) -> Printed {
    if !matches!(bits, 8 | 16 | 32 | 64) {
        return printed.clone();
    }
    let unmasked = match expr {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(mask, _) if *mask == vlk_ir::ir::semantics::mask(bits)) => {
            Some(lhs.as_ref())
        }
        _ => None,
    };
    if reading == Reading::Signed {
        if let Expr::Load { addr, width, .. } = expr
            && u32::from(*width) * 8 == bits
        {
            let as_signed = load(addr, *width, true, ctx);
            if as_signed.text != printed.text {
                return as_signed;
            }
        }
    } else if bits < 32 && unmasked.is_some() {
        let whole = print(expr, ctx, ALL);
        if whole.exact == ALL {
            return whole;
        }
    }
    let inner = match unmasked {
        Some(lhs) => print(lhs, ctx, bits),
        None => printed.clone(),
    };
    inner.cast(bits, reading == Reading::Signed, bits)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Joined {
    Single,
    And,
    Or,
}

/// The truth value a constant is.
fn truth(value: &Expr) -> Option<bool> {
    match value {
        Expr::Const(value @ (0 | 1), _) => Some(*value == 1),
        _ => None,
    }
}

/// Whether `expr` is a choice [`logic`] prints.
pub(super) fn is_logic(expr: &Expr) -> bool {
    let Some(Select { then, els, .. }) = expr.as_select() else {
        return false;
    };
    match (truth(then), truth(els)) {
        (Some(then), Some(els)) => then != els,
        (None, Some(_)) => is_logic(then),
        (Some(_), None) => is_logic(els),
        (None, None) => false,
    }
}

/// A choice between truth values (one or zero) as `&&` and `||` of its
/// conditions, negated when `negate` is set; None for any other expression.
pub(super) fn logic(expr: &Expr, negate: bool, ctx: &Ctx<'_>) -> Option<(String, Joined)> {
    let Select {
        cond,
        width,
        lhs,
        rhs,
        then,
        els,
        ..
    } = expr.as_select()?;
    // Decided before anything is printed: whoever gets nothing prints the condition itself.
    if !is_logic(expr) {
        return None;
    }
    let truth = |value: &Expr| truth(value).map(|holds| holds != negate);
    // The select's own condition, itself perhaps a truth value against zero.
    let test = |holds: bool| -> (String, Joined) {
        let cond = if holds { *cond } else { cond.invert() };
        let (lhs, rhs) = if matches!(cond, Cond::Eq | Cond::Ne) && matches!(lhs, Expr::Const(0, _))
        {
            (rhs, lhs)
        } else {
            (lhs, rhs)
        };
        if let (Cond::Ne | Cond::Eq, Expr::Const(0, _)) = (cond, rhs)
            && let Some(joined) = logic(lhs, cond == Cond::Eq, ctx)
        {
            return joined;
        }
        (condition(cond, *width, lhs, rhs, ctx), Joined::Single)
    };
    let within = |(text, joined): (String, Joined), join: Joined| {
        if joined == join || joined == Joined::Single {
            text
        } else {
            format!("({text})")
        }
    };
    let join = |first: (String, Joined), rest: &Expr, join: Joined| -> Option<(String, Joined)> {
        let rest = logic(rest, negate, ctx)?;
        let operator = if join == Joined::And { "&&" } else { "||" };
        Some((
            format!("{} {operator} {}", within(first, join), within(rest, join)),
            join,
        ))
    };
    match (truth(then), truth(els)) {
        (Some(true), Some(false)) => Some(test(true)),
        (Some(false), Some(true)) => Some(test(false)),
        (Some(_), Some(_)) => None,
        (None, Some(false)) => join(test(true), then, Joined::And),
        (Some(true), None) => join(test(true), els, Joined::Or),
        (Some(false), None) => join(test(false), els, Joined::And),
        (None, Some(true)) => join(test(false), then, Joined::Or),
        (None, None) => None,
    }
}
