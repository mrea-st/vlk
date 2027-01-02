mod condition;
mod context;
mod conversion;
pub(super) mod extended;
mod memo;
mod memory;
pub(super) mod operation;
pub(in crate::render) use context::Scales;
pub(crate) use context::{Ctx, Declared};

use crate::render::globals::View;
use crate::render::naming::{global_pointer, object, whole};
use condition::logic;
pub(crate) use condition::{condition, switch_index};
pub(crate) use memo::Memo;
pub(crate) use memory::local_plus_offset;
pub(super) use memory::{
    as_pointer, byte_pointer, copy_address, local_offset_integer, lvalue, object_address,
};
use memory::{byte_sum, load};
pub(in crate::render) use operation::float_argument;
use operation::operation;
#[cfg(test)]
use operation::unmasked_float;
pub(super) use operation::{bits_to_float, float_assignment, float_bits};
pub(crate) use operation::{float, float_operand};
use vlk_arch::arch::RegisterIndex;
use vlk_types::types::type_of;

use rustc_hash::FxHashMap;
use std::sync::Arc;

use crate::render::int::{
    ALL, Form, Int, Printed, Range, ValueKind, converted, fit, value_width, wrapped,
};
use vlk_base::target::Isa;
use vlk_ir::ir::frame::frame_slot;
use vlk_ir::ir::{BinOp, Cond, Expr, Select, reg_name};
use vlk_types::types::{CType, Member, Precision};

pub(crate) fn operator(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::MulHigh => "__umulh",
        BinOp::MulHighS => "__smulh",
        BinOp::And => "&",
        BinOp::Or => "|",
        BinOp::Xor => "^",
        BinOp::Shl => "<<",
        BinOp::Shr => ">>",
        BinOp::Sar => ">>",
        BinOp::DivS => "/",
        BinOp::ModS => "%",
        BinOp::DivU => "/",
        BinOp::ModU => "%",
    }
}

fn binding(op: BinOp) -> u8 {
    match op {
        BinOp::Or => 4,
        BinOp::Xor => 5,
        BinOp::And => 6,
        BinOp::Shl | BinOp::Shr | BinOp::Sar => 9,
        BinOp::Add | BinOp::Sub => 10,
        BinOp::Mul
        | BinOp::DivS
        | BinOp::DivU
        | BinOp::ModS
        | BinOp::ModU
        | BinOp::MulHigh
        | BinOp::MulHighS => 11,
    }
}

pub(crate) fn render_value(value: &Expr, ctx: &Ctx<'_>) -> String {
    render_value_at(value, ctx, 64, false)
}

/// A value whose reader looks at its low `bits` bits; `integer` marks a
/// reader of an integer type, which takes a function's address as a number.
pub(crate) fn render_value_at(value: &Expr, ctx: &Ctx<'_>, bits: u32, integer: bool) -> String {
    print_value_at(value, ctx, bits, integer).text
}

/// A value after address names have been recovered, with the C category
/// of the recovered expression kept alongside its text.
pub(crate) fn print_value_at(value: &Expr, ctx: &Ctx<'_>, bits: u32, integer: bool) -> Printed {
    let printed = value_at(value, ctx, bits, integer);
    // Integer registers carry the floats a convention passes as bits.
    let bits_of_float = matches!(printed.kind, ValueKind::Float(_)) && ctx.bit_values();
    if integer || bits_of_float {
        printed.address_integer()
    } else {
        printed
    }
}

/// `text` in quotes.
pub(super) fn quoted(text: &str) -> String {
    let escaped: String = text.chars().flat_map(char::escape_default).collect();
    format!("\"{escaped}\"")
}

fn value_at(value: &Expr, ctx: &Ctx<'_>, bits: u32, integer: bool) -> Printed {
    if let Some(address) = local_address(value, ctx, bits, integer) {
        return address;
    }
    if matches!(value, Expr::Bin { op: BinOp::Add, .. })
        && let Some(text) = crate::render::naming::field_address(value, ctx)
    {
        return pointer(value, text, 12, ctx);
    }
    match value {
        Expr::Const(..)
            if let Some(address) = value.place()
                && let Some(text) = ctx.strings.get(&address) =>
        {
            Printed::pointer(quoted(text), 13, Some(CType::Named("char".to_owned())))
        }
        Expr::Const(..)
            if let Some(address) = value.place()
                && (value.is_address()
                    || ctx.symbols.data.contains_key(&address)
                    || ctx.symbols.import_slots.contains_key(&address)
                    || ctx.globals.target(address).is_some())
                && let Some(datum) = datum(value, ctx) =>
        {
            datum
        }
        // Only a top-level constant becomes a function name: an immediate inside
        // arithmetic can coincidentally equal a function address.
        Expr::Const(..) if let Some(function) = function_at(value, ctx) => function,
        // Each arm of a choice between addresses is a value of its own.
        Expr::Select(select)
            if let Select {
                cond,
                width,
                lhs,
                rhs,
                then,
                els,
            } = &**select
                && matches!(then, Expr::Const(..))
                && matches!(els, Expr::Const(..))
                && !condition::is_logic(value) =>
        {
            selected(
                (*cond, *width, lhs, rhs),
                (then, print_value_at(then, ctx, bits, integer)),
                (els, print_value_at(els, ctx, bits, integer)),
                ctx,
                bits,
            )
        }
        _ => print(value, ctx, bits),
    }
}

/// The function whose address is `value`.
fn function_at(value: &Expr, ctx: &Ctx<'_>) -> Option<Printed> {
    let place = value.place()?;
    let address = ctx.symbols.code_address(place);
    let known = ctx.symbols.functions.contains_key(&address)
        || ctx.symbols.unnamed_functions.contains(&address);
    // A pointer to Thumb code has the low bit set.
    if !known || address == place && ctx.symbols.thumb_functions.contains(&place) {
        return None;
    }
    let name = ctx.symbols.function_name(address);
    ctx.taken.borrow_mut().insert(name.clone());
    Some(Printed::pointer(
        name,
        13,
        Some(function_type(address, ctx)),
    ))
}

/// The address `value` of data, that of its first byte where its type is not known.
fn datum(value: &Expr, ctx: &Ctx<'_>) -> Option<Printed> {
    if let Some(name) = (value.place()).and_then(|address| ctx.globals.object_pointer(address)) {
        let precedence = if object(&name).is_some() { 12 } else { 13 };
        return Some(pointer(value, whole(name), precedence, ctx));
    }
    if let Some((member, _)) = crate::render::naming::member_pointer(value, ctx) {
        return Some(Printed::pointer(member.text, 12, Some(member.ty)));
    }
    let bytes = global_pointer(value, View::Unsigned(1), ctx)?;
    let address = global_pointer(value, View::Address, ctx)?;
    let volatile = ctx.is_volatile(value);
    let ty = (!volatile).then(|| CType::int(1, false));
    Some(Printed {
        form: Form::Converted(Arc::new(Printed::pointer(address, 13, None))),
        ..Printed::pointer(bytes, 13, ty)
    })
}

/// The address `value`, printed as `text`.
pub(super) fn pointer(value: &Expr, text: String, precedence: u8, ctx: &Ctx<'_>) -> Printed {
    Printed::pointer(
        text,
        precedence,
        crate::render::naming::pointer_target(value, ctx),
    )
}

/// The type the function at `address` is declared with. One of an unknown type
/// is that of a function declared without parameters.
fn function_type(address: u64, ctx: &Ctx<'_>) -> CType {
    let signature = ctx.ir.callee_signature(address);
    CType::Function {
        params: signature.map_or_else(Vec::new, |signature| {
            signature.params.iter().map(|(_, ty)| ty.clone()).collect()
        }),
        ret: Box::new(signature.map_or(CType::Void, |signature| signature.ret.clone())),
        variadic: signature.is_none_or(|signature| signature.variadic),
        convention: vlk_types::types::Convention::Cdecl,
    }
}

/// An operand of an operation C applies to integers only: a pointer is
/// taken as its address, an integer.
fn integral(expr: &Expr, ctx: &Ctx<'_>, bits: u32) -> Printed {
    integral_in(expr, ctx, bits, ConstantUse::Number)
}

fn integral_in(expr: &Expr, ctx: &Ctx<'_>, bits: u32, usage: ConstantUse) -> Printed {
    print_in(expr, ctx, bits, usage).address_integer()
}

fn shift_count(expr: &Expr, ctx: &Ctx<'_>) -> (Printed, u32) {
    if let Expr::Const(amount, _) = expr {
        let amount = (amount & 63) as u32;
        return (constant(u64::from(amount), ConstantUse::Number), amount);
    }
    if let Some(range) = value_range(expr, ctx)
        && range.hi <= 63
    {
        (integral(expr, ctx, 64), range.hi as u32)
    } else {
        (masked(expr, 63, ctx, 64), 63)
    }
}

fn shift(op: BinOp, width: u32, lhs: &Expr, rhs: &Expr, ctx: &Ctx<'_>, bits: u32) -> Printed {
    let (count, maximum) = shift_count(rhs, ctx);
    if op != BinOp::Sar && maximum == 0 {
        return integral(lhs, ctx, bits);
    }
    // Where the bits read stay below those a shift right by a constant
    // brings in, C's shift of either sign gives them.
    let either_sign = |value: &Printed| match rhs {
        Expr::Const(amount, _) => {
            let held = value.ty.bits;
            *amount < u64::from(held)
                && value.exact >= held
                && vlk_ir::ir::semantics::width(lhs) <= held
                && u64::from(bits) <= u64::from(held) - amount
        }
        _ => false,
    };
    if op == BinOp::Sar {
        let mut value = integral(lhs, ctx, width);
        if !value.ty.signed && value.ty.bits == width && either_sign(&value) {
            let ty = value.ty;
            return Printed::binary(">>", (value, count), ty, bits, 9);
        }
        if !value.ty.signed || value.ty.bits > width || value.exact < width {
            value = value.cast(width, true, width);
        }
        if maximum >= value.ty.bits {
            value = value.cast(64, true, width);
        }
        let ty = value.ty;
        let shifted = if maximum == 0 {
            Printed {
                exact: width,
                ..value
            }
        } else {
            Printed::binary(">>", (value, count), ty, width, 9)
        };
        return shifted.ranging(Range::Signed(width));
    }

    let amount = match rhs {
        Expr::Const(amount, _) if op == BinOp::Shl => (amount & 63) as u32,
        _ => 0,
    };
    let read = if op == BinOp::Shl && matches!(rhs, Expr::Const(..)) {
        bits.saturating_sub(amount)
    } else {
        64
    };
    // A signed value shifted right where only bits below those it brings
    // in are read is that value: the shift may stay arithmetic.
    if op == BinOp::Shr
        && let Expr::Const(amount, _) = rhs
        && let Some(read) = u32::try_from(*amount)
            .ok()
            .and_then(|amount| bits.checked_add(amount))
            .filter(|read| *read < 64)
    {
        let value = integral_in(lhs, ctx, read, ConstantUse::Hex);
        if value.ty.signed && either_sign(&value) {
            let ty = value.ty;
            return Printed::binary(">>", (value, count), ty, bits, 9);
        }
    }
    let mut value = integral_in(lhs, ctx, read, ConstantUse::Hex);
    if op == BinOp::Shl && bits > 32 && value.ty == Int::U64 && is_narrow_address(lhs, ctx) {
        value = address_in_64_bits(value);
    }
    let value_bits = value.unsigned_bits().min(if value.exact == ALL {
        value_width(lhs, ctx)
    } else {
        ALL
    });
    let result_bits = value_bits.saturating_add(maximum);
    let safe = maximum < value.ty.bits
        && match op {
            BinOp::Shl if value.ty.signed => result_bits < value.ty.bits,
            BinOp::Shl => bits <= value.ty.bits || result_bits <= value.ty.bits,
            _ => !value.ty.signed || value_bits < value.ty.bits,
        };
    if !safe {
        value = if matches!(lhs, Expr::Const(..)) {
            widen(value, /* constant */ true, WidenSign::Unsigned)
        } else {
            let exact = converted(&value, Int::U64);
            value.cast(64, false, exact)
        };
    }
    let exact = if op == BinOp::Shr
        || (value.exact == ALL && result_bits < value.ty.bits + u32::from(!value.ty.signed))
    {
        ALL
    } else {
        wrapped(value.exact.saturating_add(amount), value.ty)
    };
    let ty = value.ty;
    Printed::binary(operator(op), (value, count), ty, exact, 9)
}

pub(super) fn print_address(value: &Expr, ctx: &Ctx<'_>) -> Printed {
    print_in(value, ctx, 64, ConstantUse::Hex)
}

/// `value` as the address an instruction accesses, by the name of the local there.
pub(super) fn print_accessed(value: &Expr, ctx: &Ctx<'_>) -> Printed {
    local_address(value, ctx, 64, false).unwrap_or_else(|| print_address(value, ctx))
}

/// `value` as the operand of a cast to a pointer. An integer of at most 64
/// bits converts to a pointer as to a 64-bit integer, keeping its low bits
/// and extending as its type says, so outer casts to 64 bits are left out.
pub(crate) fn pointer_operand(value: &Expr, ctx: &Ctx<'_>) -> Printed {
    pointer_source(value, print_address(value, ctx).assigned(64)).unconverted()
}

/// `value` cast to a pointer to `ty` for an access, parenthesized only where
/// the cast would bind tighter than it. An access that is not the member's
/// own at a member's address stays bytes from the structure's pointer.
pub(crate) fn pointer_cast(ty: impl std::fmt::Display, value: &Expr, ctx: &Ctx<'_>) -> String {
    let qualifier = if ctx.is_volatile(value) {
        "volatile "
    } else {
        ""
    };
    format!("({qualifier}{ty} *){}", cast_operand(value, ctx))
}

fn cast_operand(value: &Expr, ctx: &Ctx<'_>) -> String {
    if let Some(address) = local_address(value, ctx, 64, false) {
        return address.within(12, false).text;
    }
    match member_bytes(value, ctx) {
        Some(address) => format!("({address})"),
        None => pointer_operand(value, ctx).within(12, false).text,
    }
}

/// `value`, the address of a structure's member, as bytes from the
/// structure's pointer: `(uint8_t *)p + 0x1c`.
pub(crate) fn member_bytes(value: &Expr, ctx: &Ctx<'_>) -> Option<String> {
    crate::render::naming::member_pointer(value, ctx)?;
    let Expr::Bin {
        op: BinOp::Add,
        lhs,
        rhs,
        ..
    } = value
    else {
        return None;
    };
    let ((pointer, Expr::Const(offset, _)) | (Expr::Const(offset, _), pointer)) =
        (lhs.as_ref(), rhs.as_ref())
    else {
        return None;
    };
    Some(format!("{} + 0x{offset:x}", byte_pointer(pointer, ctx)?))
}

/// `printed`, the C of `value`, as the operand of a cast to a pointer. A constant
/// converts as is.
pub(crate) fn pointer_source(value: &Expr, printed: Printed) -> Printed {
    if matches!(value, Expr::Const(..)) {
        printed
    } else {
        printed.address_sized()
    }
}

pub(crate) fn render_expr(value: &Expr, ctx: &Ctx<'_>) -> String {
    print_in(value, ctx, 64, ConstantUse::Hex).text
}

/// A whole 64-bit register's worth, as an inline assembly operand takes it.
pub(crate) fn render_word(value: &Expr, ctx: &Ctx<'_>) -> String {
    let printed = print_in(value, ctx, 64, ConstantUse::Hex);
    if printed.kind == ValueKind::Integer && printed.ty.bits == 64 && printed.exact == ALL {
        printed.text
    } else {
        format!("(uint64_t)({})", printed.text)
    }
}

pub(super) fn integer_sum(expr: &Expr, ctx: &Ctx<'_>) -> Printed {
    match expr {
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
            ..
        } => binary(
            BinOp::Add,
            (integer_sum(lhs, ctx), lhs),
            (integer_sum(rhs, ctx), rhs),
            64,
            ctx,
        ),
        _ => integral(expr, ctx, 64),
    }
}

/// `expr` as C whose value agrees with the IR's in the low `bits` bits
/// wherever C's types allow it: operations C would compute narrower are
/// widened, and values C would extend otherwise are cast.
pub(crate) fn print(expr: &Expr, ctx: &Ctx<'_>, bits: u32) -> Printed {
    print_in(expr, ctx, bits, ConstantUse::Number)
}

#[derive(Clone, Copy)]
enum ConstantUse {
    Number,
    Hex,
    Bits,
}

fn print_in(expr: &Expr, ctx: &Ctx<'_>, bits: u32, usage: ConstantUse) -> Printed {
    if !matches!(expr, Expr::Load { .. } | Expr::Bin { .. }) {
        return print_anew(expr, ctx, bits, usage);
    }
    ctx.memo.printed(expr, bits, usage as u8, || {
        print_anew(expr, ctx, bits, usage)
    })
}

fn print_anew(expr: &Expr, ctx: &Ctx<'_>, bits: u32, usage: ConstantUse) -> Printed {
    if !ctx.frame_addresses.is_empty()
        && ctx.end(expr).is_none()
        && let Some(offset) = frame_slot(expr, 0, vlk_arch::arch::stack_pointer(ctx.isa))
        && let Some(text) = ctx.frame_addresses.get(&offset)
    {
        return fit(
            Printed::pointer(text.clone(), 13, None).address_integer(),
            expr,
            bits,
            ctx,
        );
    }
    fit(unfitted(expr, ctx, bits, usage), expr, bits, ctx)
}

/// The address `place` as the distance before the data at `start`.
fn before_data(place: u64, start: u64, ctx: &Ctx<'_>) -> Printed {
    let pointer = whole(ctx.globals.pointer(start, View::Address));
    Printed::new(
        format!("(uintptr_t){pointer} - 0x{:x}", start - place),
        Int::U64,
        ALL,
        10,
    )
}

fn unfitted(value: &Expr, ctx: &Ctx<'_>, bits: u32, usage: ConstantUse) -> Printed {
    match value {
        Expr::Apply { op, args } => operation(*op, args, ctx),
        Expr::Reg { index, width } => register(*index, *width, ctx),
        Expr::Const(..)
            if value.is_address()
                && let Some(function) = function_at(value, ctx) =>
        {
            function.address_integer()
        }
        // An address page may start in code even when it addresses data
        // later in the page. Express the base through that data object.
        Expr::Const(..)
            if ctx.isa == Isa::AArch64
                && value.is_address()
                && let Some(page) = value.place()
                && page.is_multiple_of(0x1000)
                && ctx.globals.ty(&page).is_none()
                && let Some(start) = ctx.data_after(page) =>
        {
            before_data(page, start, ctx)
        }
        Expr::Const(..)
            if value.is_address()
                && let Some(datum) = datum(value, ctx) =>
        {
            datum.address_integer()
        }
        // A loop that counts from one adds to the address of what would be the element
        // before the first.
        Expr::Const(..)
            if value.is_address()
                && let Some(place) = value.place()
                && !ctx.is_data(place, 1)
                && !ctx.symbols.functions.contains_key(&place)
                && let Some(start) = ctx.data_after(place) =>
        {
            before_data(place, start, ctx)
        }
        // What may be an address in the image's data stays hexadecimal.
        Expr::Const(..) if let Some(place) = value.place().filter(|at| ctx.is_data(*at, 1)) => {
            constant(place, ConstantUse::Hex)
        }
        Expr::Const(value, _) => constant(*value, usage),
        Expr::Bin {
            op: BinOp::Sub,
            lhs,
            rhs,
            ..
        } if matches!(lhs.as_ref(), Expr::Const(0, _)) => {
            // A value equal to the IR's and short of the sign bit negates
            // without overflow.
            let small = value_width(rhs, ctx);
            let keeps = |negated: &Printed| {
                if negated.exact == ALL && negated.ty.signed && small < negated.ty.bits {
                    64
                } else {
                    wrapped(negated.exact, negated.ty)
                }
            };
            let mut negated = widened(integral(rhs, ctx, bits), rhs, bits, keeps);
            let signed_type = negated.ty;
            let wraps = signed_type.signed
                && negated.signed_bits() >= signed_type.bits
                && negated.unsigned_bits() >= signed_type.bits
                && !(negated.exact == ALL && small < signed_type.bits);
            if wraps {
                let unsigned = Int {
                    bits: signed_type.bits,
                    signed: false,
                };
                let exact = converted(&negated, unsigned);
                negated = negated.cast(unsigned.bits, false, exact);
            }
            let exact = keeps(&negated);
            let operand = negated.within(12, false).text;
            let separator = if operand.starts_with('-') { " " } else { "" };
            let printed = Printed::new(format!("-{separator}{operand}"), negated.ty, exact, 12);
            if wraps && signed_type.bits == 64 {
                printed.cast(64, true, exact.min(64))
            } else {
                printed
            }
        }
        Expr::Bin {
            op: BinOp::Xor,
            lhs,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(u64::MAX, _)) => {
            // A signed value inverts its sign bits too, as the IR's 64 bits.
            let keeps = |inverted: &Printed| {
                if inverted.ty.signed {
                    inverted.exact.min(64)
                } else {
                    wrapped(inverted.exact, inverted.ty)
                }
            };
            let inverted = widened(
                integral_in(lhs, ctx, bits, ConstantUse::Bits),
                lhs,
                bits,
                keeps,
            );
            let exact = keeps(&inverted);
            Printed::new(
                format!("~{}", inverted.within(12, false).text),
                inverted.ty,
                exact,
                12,
            )
        }
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if let Some(mask) = rhs.known_bits()
            && mask.wrapping_add(1).is_power_of_two()
            && mask != 0 =>
        {
            masked(lhs, mask, ctx, bits)
        }
        Expr::Bin {
            op: op @ (BinOp::Add | BinOp::Sub),
            lhs,
            rhs,
            ..
        } => arithmetic(value, *op, (lhs, rhs), ctx, bits, usage),
        Expr::Bin {
            op: op @ (BinOp::MulHigh | BinOp::MulHighS),
            lhs,
            rhs,
            ..
        } => {
            let signed = *op == BinOp::MulHighS;
            high_product(lhs, rhs, signed, ctx).cast(64, signed, if signed { 64 } else { ALL })
        }
        // C divides a signed value with a sign: each operand is read as the
        // signed type of the operation's width unless it already is one.
        Expr::Bin {
            op: op @ (BinOp::DivS | BinOp::ModS),
            width,
            lhs,
            rhs,
            ..
        } => {
            let width = u32::from(*width);
            // A narrower signed value divides as its extension does, but
            // for the quotient of the least value by -1.
            let narrower = matches!(rhs.as_ref(), Expr::Const(divisor, _)
                if vlk_ir::ir::semantics::sign_extend(*divisor, width) != -1);
            let side = |side: &Expr, narrower: bool| match side {
                Expr::Const(value, _) => {
                    let printed = signed_constant(*value, width);
                    let bits = printed.signed_bits();
                    (printed, bits)
                }
                _ => {
                    let printed = integral(side, ctx, width);
                    let exact = printed.exact >= width;
                    let bits = if exact { printed.signed_bits() } else { width };
                    let fits = printed.ty.bits == width || narrower && printed.ty.bits < width;
                    if printed.ty.signed && fits && exact {
                        (printed, bits)
                    } else {
                        (printed.cast(width, true, width), bits)
                    }
                }
            };
            let (dividend, dividend_bits) = side(lhs, narrower);
            // The least value of a narrower type does not overflow in a wider division.
            let widened = dividend_bits < width && dividend.ty.bits == width;
            let (divisor, _) = side(rhs, narrower || widened);
            if !narrower && width < 32 && *op == BinOp::DivS {
                let ty = dividend.ty.common(divisor.ty);
                return Printed::binary("/", (dividend, divisor), ty, width, 11)
                    .cast(width, true, width);
            }
            if !narrower && width >= 32 && dividend_bits >= width {
                // The IR wraps MIN / -1; C needs a wider operation even
                // for remainder, whose mathematical result is zero.
                let wide = if width == 64 { "__int128" } else { "int64_t" };
                return Printed::new(
                    format!(
                        "({wide}){} {} {}",
                        dividend.within(12, false).text,
                        operator(*op),
                        divisor.within(11, true).text
                    ),
                    Int {
                        bits: 2 * width,
                        signed: true,
                    },
                    width,
                    11,
                )
                .cast(width, true, width)
                .ranging(Range::Signed(width));
            }
            let ty = dividend.ty.common(divisor.ty);
            Printed::binary(operator(*op), (dividend, divisor), ty, width, 11)
                .ranging(Range::Signed(width))
        }
        // C divides without a sign only when the type it converts both
        // operands to has none and holds both whole.
        Expr::Bin {
            op: op @ (BinOp::DivU | BinOp::ModU),
            lhs,
            rhs,
            ..
        } => {
            let (mut dividend, mut divisor) = (integral(lhs, ctx, ALL), integral(rhs, ctx, ALL));
            let whole = |dividend: &Printed, divisor: &Printed| {
                let ty = dividend.ty.common(divisor.ty);
                converted(dividend, ty).min(converted(divisor, ty))
            };
            if whole(&dividend, &divisor) < ALL && dividend.exact >= 64 && divisor.exact >= 64 {
                if matches!(lhs.as_ref(), Expr::Const(..)) {
                    divisor = widen(divisor, /* constant */ true, WidenSign::Unsigned);
                } else {
                    dividend = widen(dividend, /* constant */ false, WidenSign::Unsigned);
                }
            }
            let ty = dividend.ty.common(divisor.ty);
            let exact = whole(&dividend, &divisor);
            let exact = if exact == ALL {
                ALL
            } else {
                exact.min(ty.bits)
            };
            Printed::binary(operator(*op), (dividend, divisor), ty, exact, 11)
        }
        Expr::Bin {
            op: op @ (BinOp::Shl | BinOp::Shr | BinOp::Sar),
            width,
            lhs,
            rhs,
        } => shift(*op, u32::from(*width), lhs, rhs, ctx, bits),
        Expr::Bin { op, lhs, rhs, .. } => {
            // A mask reads no bits of the other side above its own.
            let read = match lhs.known_bits().or_else(|| rhs.known_bits()) {
                Some(mask) if *op == BinOp::And => bits.min(64 - mask.leading_zeros()),
                _ => bits,
            };
            let side = |side: &Expr| match side {
                // A bitwise operation reads a constant as its bits.
                side if matches!(op, BinOp::And | BinOp::Or | BinOp::Xor)
                    && let Some(value) = side.known_bits() =>
                {
                    constant(value, ConstantUse::Bits)
                }
                // An address with a tag in its low bits.
                _ if *op == BinOp::Or
                    && let Some(address) = local_address(side, ctx, 64, false) =>
                {
                    address.address_integer()
                }
                _ => integral_in(side, ctx, read, usage),
            };
            binary(*op, (side(lhs), lhs), (side(rhs), rhs), bits, ctx)
        }
        Expr::Load {
            addr,
            width,
            signed,
        } => load(addr, *width, *signed, ctx),
        // A narrower signed value extends with its sign wherever C widens
        // it, so only a value of another type is cast.
        Expr::SignExtend { value, width } => {
            let from = u32::from(*width) * 8;
            let inner = match value.as_ref() {
                Expr::Load {
                    addr,
                    width: loaded,
                    ..
                } if loaded == width => load(addr, *width, true, ctx).address_integer(),
                _ => integral(value, ctx, from),
            };
            if inner.ty.signed && inner.signed_bits() <= from && inner.exact >= from {
                Printed { exact: 64, ..inner }.ranging(Range::Signed(from))
            } else {
                Printed::new(
                    format!(
                        "({}){}",
                        type_of(*width, true),
                        inner.within(12, false).text
                    ),
                    Int::promoted(from, true),
                    64,
                    12,
                )
                .ranging(Range::Signed(from))
            }
        }
        Expr::Select(_) if let Some((text, joined)) = logic(value, false, ctx) => Printed::new(
            text,
            Int::INT,
            ALL,
            match joined {
                condition::Joined::Single => 7,
                condition::Joined::And => 3,
                condition::Joined::Or => 2,
            },
        )
        .ranging(Range::Unsigned(1)),
        Expr::Select(select) => {
            let Select {
                cond,
                width,
                lhs,
                rhs,
                then,
                els,
            } = &**select;
            // An arm is no part of an address a local is looked up by.
            let arm = |arm: &Expr| {
                if !matches!(arm, Expr::Bin { .. }) {
                    return print_in(arm, ctx, bits, usage);
                }
                match local_address(arm, ctx, bits, true) {
                    Some(address) => address.address_integer(),
                    None => print_in(arm, ctx, bits, usage),
                }
            };
            selected(
                (*cond, *width, lhs, rhs),
                (then, arm(then)),
                (els, arm(els)),
                ctx,
                bits,
            )
        }
    }
}

/// The address of a local, or of a place in one.
fn local_address(value: &Expr, ctx: &Ctx<'_>, bits: u32, integer: bool) -> Option<Printed> {
    if integer
        && bits == 64
        && let Some(text) = local_offset_integer(value, ctx)
    {
        return Some(Printed::new(text, Int::U64, ALL, 10));
    }
    if let Some(text) = local_plus_offset(value, ctx) {
        return Some(pointer(value, text, 10, ctx));
    }
    if !matches!(value, Expr::Bin { .. }) {
        return None;
    }
    let name = ctx.named_at(value)?;
    Some(pointer(value, format!("&{name}"), 12, ctx))
}

fn arithmetic(
    value: &Expr,
    op: BinOp,
    (lhs, rhs): (&Expr, &Expr),
    ctx: &Ctx<'_>,
    bits: u32,
    usage: ConstantUse,
) -> Printed {
    if !ctx.stack_pointer_moves
        && frame_slot(value, 0, vlk_arch::arch::stack_pointer(ctx.isa)).is_some()
        && let Some(address) = local_address(value, ctx, bits, true)
    {
        return address.address_integer();
    }
    let side = |expr: &Expr| {
        let printed = print_in(expr, ctx, bits, usage);
        let is_number = matches!(expr, Expr::Reg { index, .. } if ctx.known(*index).held.is_some());
        if printed.is_pointer() && !is_number {
            printed
        } else {
            printed.address_integer()
        }
    };
    let (left, right) = (side(lhs), side(rhs));
    // The IR subtracts addresses as bytes modulo the machine width. C's
    // pointer difference also requires a shared allocation and ptrdiff_t fit.
    if right.is_pointer() && (op == BinOp::Sub || left.is_pointer()) {
        return binary(
            op,
            (left.address_integer(), lhs),
            (right.address_integer(), rhs),
            bits,
            ctx,
        );
    }
    if left.is_pointer() || right.is_pointer() {
        if let Some((name, _, index)) = crate::render::naming::element_index(value, ctx) {
            let target = crate::render::naming::pointer_target(value, ctx);
            let base = Printed::pointer(name, 13, target.clone());
            let moved = |operator, index: &Expr| {
                let index = print_in(index, ctx, 64, ConstantUse::Hex).address_integer();
                Printed::moved(operator, (base.clone(), index), target.clone())
            };
            return match index {
                Expr::Const(0, _) => base,
                Expr::Const(value, _) if (value as i64) < 0 => {
                    moved("-", &Expr::number(value.wrapping_neg()))
                }
                index => moved("+", &index),
            };
        }
        if op == BinOp::Add
            && let Some((member, _)) = crate::render::naming::member_pointer(value, ctx)
        {
            return Printed::pointer(member.text, 12, Some(member.ty));
        }
        if let Some(text) = byte_sum(value, ctx) {
            return Printed::pointer(text, 10, Some(CType::int(1, false)));
        }
    }
    let pointer = left.is_pointer() || right.is_pointer();
    let bytes = |expr: &Expr, printed: Printed| {
        if printed.is_pointer()
            && let Some(text) = byte_pointer(expr, ctx)
        {
            Printed::pointer(text, 12, Some(CType::int(1, false)))
        } else if printed.is_pointer() && matches!(expr, Expr::Reg { width, .. } if *width < 64) {
            // The element facts of a pointer register describe its full
            // read, so a sum through a narrower one is a sum of addresses.
            printed.address_integer()
        } else if matches!(&printed.kind, ValueKind::Pointer(Some(target))
            if target.structure().is_some() || target.size(8).is_some_and(|size| size != 1))
        {
            // C would count what is left to add or subtract in elements.
            printed.address_integer()
        } else if pointer && matches!(expr, Expr::Const(..)) {
            print_in(expr, ctx, bits, ConstantUse::Hex)
        } else {
            printed
        }
    };
    let left = bytes(lhs, left);
    let right = bytes(rhs, right);
    let usage = if pointer { ConstantUse::Hex } else { usage };
    match (op, rhs) {
        // Only the low `bits` are read, so a constant with the sign bit of
        // their word set is a subtraction there.
        (BinOp::Add, Expr::Const(value, _))
            if *value >= 1 << 63 || (bits <= 32 && *value as u32 >= 1 << 31) =>
        {
            let magnitude = if bits <= 32 {
                u64::from((*value as u32).wrapping_neg())
            } else {
                value.wrapping_neg()
            };
            binary(
                BinOp::Sub,
                (left, lhs),
                (constant(magnitude, usage), rhs),
                bits,
                ctx,
            )
        }
        _ => binary(op, (left, lhs), (right, rhs), bits, ctx),
    }
}

fn selected(
    (cond, width, lhs, rhs): (Cond, u8, &Expr, &Expr),
    (then, mut chosen): (&Expr, Printed),
    (els, mut other): (&Expr, Printed),
    ctx: &Ctx<'_>,
    bits: u32,
) -> Printed {
    let choice = |chosen: Printed, other: Printed| {
        format!(
            "({} ? {} : {})",
            condition(cond, width, lhs, rhs, ctx),
            chosen.within(1, false).text,
            other.within(1, true).text
        )
    };
    let pointer = (chosen.is_pointer() || matches!(then, Expr::Const(0, _)))
        && (other.is_pointer() || matches!(els, Expr::Const(0, _)))
        && (chosen.is_pointer() || other.is_pointer());
    if pointer {
        let target = match (&chosen.kind, &other.kind) {
            (ValueKind::Pointer(target), ValueKind::Integer)
            | (ValueKind::Integer, ValueKind::Pointer(target)) => target.clone(),
            (ValueKind::Pointer(one), ValueKind::Pointer(other)) if one == other => one.clone(),
            _ => None,
        };
        return Printed::pointer(choice(chosen, other), 13, target);
    }
    if let (ValueKind::Float(precision), true) = (&chosen.kind, chosen.kind == other.kind) {
        let precision = *precision;
        return Printed::float(choice(chosen, other), precision, 13);
    }
    chosen = chosen.address_integer();
    other = other.address_integer();
    // The bound of a signed value is a number of that sign.
    let compared = u32::from(width);
    if matches!(cond, Cond::Lt | Cond::Le | Cond::Gt | Cond::Ge) && bits <= compared {
        let bound = |arm: &Expr, beside: &Printed| match arm {
            Expr::Const(value, _) if beside.ty.signed && beside.ty.bits <= compared => {
                Some(signed_constant(*value, compared))
            }
            _ => None,
        };
        chosen = bound(then, &other).unwrap_or(chosen);
        other = bound(els, &chosen).unwrap_or(other);
    }
    let keeps = |then: &Printed, els: &Printed| {
        let ty = then.ty.common(els.ty);
        converted(then, ty).min(converted(els, ty))
    };
    if keeps(&chosen, &other) < bits && chosen.ty.common(other.ty).bits < 64 {
        if matches!(then, Expr::Const(..)) {
            other = widen(other, matches!(els, Expr::Const(..)), WidenSign::Preserve);
        } else {
            chosen = widen(chosen, /* constant */ false, WidenSign::Preserve);
        }
    }
    let exact = keeps(&chosen, &other);
    let ty = chosen.ty.common(other.ty);
    let kind = if chosen.kind == ValueKind::Opaque || other.kind == ValueKind::Opaque {
        ValueKind::Opaque
    } else {
        ValueKind::Integer
    };
    Printed {
        kind,
        ..Printed::new(choice(chosen, other), ty, exact, 13)
    }
}

/// `lhs op rhs` for an operator C applies at the type it converts both
/// operands to. When that type is narrower than the bits the reader
/// needs, the operand that keeps fewer of them is computed on at 64 bits.
fn binary(
    op: BinOp,
    (lhs, left): (Printed, &Expr),
    (rhs, right): (Printed, &Expr),
    bits: u32,
    ctx: &Ctx<'_>,
) -> Printed {
    let strength = binding(op);
    if let (ValueKind::Pointer(target), _) | (_, ValueKind::Pointer(target)) =
        (&lhs.kind, &rhs.kind)
    {
        let target = target.clone();
        return Printed::moved(operator(op), (lhs, rhs), target);
    }
    let narrow = |side: &Printed, expr| side.ty.bits <= 32 || is_narrow_address(expr, ctx);
    let (lhs, rhs) = if op == BinOp::Mul && bits > 32 && narrow(&lhs, left) && narrow(&rhs, right) {
        if is_narrow_address(left, ctx) {
            (address_in_64_bits(lhs), rhs)
        } else if is_narrow_address(right, ctx) {
            (lhs, address_in_64_bits(rhs))
        } else {
            (lhs, rhs)
        }
    } else {
        (lhs, rhs)
    };
    let (zero_left, zero_right) = (value_width(left, ctx), value_width(right, ctx));
    let keeps = |lhs: &Printed, rhs: &Printed| {
        let ty = lhs.ty.common(rhs.ty);
        let (a, b) = (converted(lhs, ty), converted(rhs, ty));
        // Operands equal to the IR's and too small to overflow C's type
        // give the IR's result.
        let room = ty.bits - u32::from(ty.signed);
        let whole = a == ALL && b == ALL;
        match op {
            BinOp::Add if whole && zero_left.max(zero_right) < room => ALL,
            BinOp::Mul if whole && zero_left + zero_right <= room => ALL,
            BinOp::Sub if whole && ty.signed && zero_left.max(zero_right) < ty.bits => 64,
            BinOp::And => {
                // What an operand equal to the IR's leaves clear is clear on
                // both sides.
                if (a == ALL && b >= zero_left) || (b == ALL && a >= zero_right) {
                    ALL
                } else {
                    a.min(b)
                }
            }
            BinOp::Or | BinOp::Xor => a.min(b),
            _ => wrapped(a.min(b), ty),
        }
    };
    let (mut lhs, mut rhs) = (lhs, rhs);
    if keeps(&lhs, &rhs) < bits && lhs.ty.common(rhs.ty).bits < 64 {
        let ty = lhs.ty.common(rhs.ty);
        let (constant_left, constant_right) = (
            matches!(left, Expr::Const(..)),
            matches!(right, Expr::Const(..)),
        );
        let widen_left = if constant_left == constant_right {
            converted(&lhs, ty) <= converted(&rhs, ty)
        } else {
            constant_right
        };
        if widen_left {
            lhs = widen(lhs, constant_left, WidenSign::Preserve);
        } else {
            rhs = widen(rhs, constant_right, WidenSign::Preserve);
        }
    }
    let mut wrapping_type = None;
    let ty = lhs.ty.common(rhs.ty);
    if ty.signed && matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
        let signed_bits = |value: &Printed, zero: u32| {
            let bits = value.with_sign_bits();
            if value.exact == ALL {
                bits.min(zero.saturating_add(1))
            } else {
                bits
            }
        };
        let (a, b) = (signed_bits(&lhs, zero_left), signed_bits(&rhs, zero_right));
        // A result right in more bits than the type has did not leave it.
        if keeps(&lhs, &rhs) <= ty.bits && super::int::overflows(operator(op), a, b, ty) {
            // A mask on the result does not make signed overflow defined in C.
            let unsigned = Int {
                bits: ty.bits,
                signed: false,
            };
            if matches!(left, Expr::Const(..)) {
                let exact = converted(&rhs, unsigned);
                rhs = rhs.cast(ty.bits, false, exact);
            } else {
                let exact = converted(&lhs, unsigned);
                lhs = lhs.cast(ty.bits, false, exact);
            }
            // Address indexes still need negative 64-bit offsets after wrapping.
            wrapping_type = (ty.bits == 64).then_some(ty);
        }
    }
    let exact = keeps(&lhs, &rhs);
    let ty = lhs.ty.common(rhs.ty);
    let printed = Printed::binary(operator(op), (lhs, rhs), ty, exact, strength);
    match wrapping_type {
        Some(ty) => printed.cast(ty.bits, true, exact.min(ty.bits)),
        None => printed,
    }
}

#[derive(Clone, Copy)]
enum WidenSign {
    Unsigned,
    Preserve,
}

/// `printed` computed on at 64 bits when what `keeps` says the result
/// keeps falls short of the reader's `bits`.
fn widened(printed: Printed, expr: &Expr, bits: u32, keeps: impl Fn(&Printed) -> u32) -> Printed {
    if keeps(&printed) >= bits || printed.ty.bits >= 64 {
        printed
    } else {
        widen(
            printed,
            matches!(expr, Expr::Const(..)),
            WidenSign::Preserve,
        )
    }
}

/// Whether `expr` is a register declared `uintptr_t` on a target with 32-bit addresses, which
/// computes on it in 32 bits.
fn is_narrow_address(expr: &Expr, ctx: &Ctx<'_>) -> bool {
    vlk_arch::arch::pointer_bits(ctx.isa) <= 32
        && matches!(vlk_ir::ir::visit::low_word(expr), Expr::Reg { index, .. }
            if ctx.known(*index).address)
}

/// `printed`, a register declared `uintptr_t`, cast to 64 bits.
fn address_in_64_bits(printed: Printed) -> Printed {
    let exact = printed.exact;
    Printed {
        ty: Int::U32,
        ..printed
    }
    .cast(64, false, exact)
}

/// `printed` converted to the 64-bit type of its sign, so that C computes
/// on it at 64 bits: a constant takes a suffix, which is unsigned when
/// `unsigned` asks for it.
fn widen(printed: Printed, constant: bool, unsigned: WidenSign) -> Printed {
    let unsigned = matches!(unsigned, WidenSign::Unsigned);
    let exact = printed.exact;
    if constant {
        let signed = printed.ty.signed && !unsigned;
        Printed {
            text: format!("{}{}", printed.text, if signed { "LL" } else { "ULL" }),
            ty: Int { bits: 64, signed },
            ..printed
        }
    } else {
        let signed = printed.ty.signed && !unsigned;
        let range = match printed.range {
            Range::Any => Range::Signed(printed.ty.bits),
            known => known,
        };
        let widened = printed.cast(64, signed, exact);
        if signed {
            widened.ranging(range)
        } else {
            widened
        }
    }
}

/// What a variable of the type `held` would be declared, for one that is `declared`.
fn values_of(held: &CType, declared: Declared) -> Declared {
    let (bits, signed) = held.integer().unwrap_or((64, false));
    Declared {
        bits,
        signed,
        ..declared
    }
}

/// A register read `width` bits wide, as the variable or parameter that
/// holds it is declared, or as the call read in its place.
fn register(index: RegisterIndex, width: u8, ctx: &Ctx<'_>) -> Printed {
    let call = ctx
        .fused
        .borrow()
        .as_ref()
        .filter(|(fused, _)| *fused == index)
        .map(|(_, call)| call.clone());
    let text = ctx.register(index, width);
    let read = u32::from(width);
    if let Some(precision) = ctx.known(index).float {
        let bits = float_bits(Printed::float(text, precision, 13), precision);
        return if read < u32::from(precision.bits()) {
            bits.cast(read, false, ALL)
        } else {
            bits
        };
    }
    if let Some(CType::Pointer(target)) = ctx.known(index).pointer.as_ref() {
        let pointer =
            call.unwrap_or_else(|| Printed::pointer(text, 13, Some(target.as_ref().clone())));
        // A pointer holds no more bits than the target's addresses have; the
        // printed one, on a 64-bit host, agrees with them only in those bits.
        return if read < u32::from(vlk_arch::arch::pointer_bits(ctx.isa)) {
            pointer.address_integer().cast(read, false, ALL)
        } else if read < 64 {
            Printed {
                exact: read,
                ..pointer
            }
        } else {
            pointer
        };
    }
    let Some(declared) = ctx.known(index).declared else {
        let ty = if read <= 32 { Int::U32 } else { Int::U64 };
        return call.unwrap_or_else(|| Printed::new(text, ty, ALL, 13));
    };
    let held = ctx.known(index).held.as_ref();
    let held = held.filter(|_| read > declared.bits);
    let declared = held.map_or(declared, |held| values_of(held, declared));
    // A parameter arrives extended to 64 bits as its type says; a variable
    // holds no more than its own bits, which are all of a value that fits.
    let fits = !declared.param
        && ctx.value_bits.get(&index).is_some_and(|bits| {
            *bits < declared.bits || (*bits == declared.bits && !declared.signed)
        });
    // A signed variable extends its values just as those of a register do that all extend
    // their sign.
    let extended = ctx
        .sign_extended
        .get(&index)
        .filter(|held| !declared.param && declared.signed && held.bits <= declared.bits)
        .map(|held| read.min(held.whole));
    let truncated = read < declared.bits
        && !(fits && ctx.value_bits.get(&index).is_some_and(|bits| *bits <= read));
    let exact = if truncated {
        read
    } else if fits || (!declared.signed && (declared.param || read == declared.bits)) {
        ALL
    } else if declared.param {
        read
    } else {
        extended.unwrap_or(declared.bits)
    };
    match call {
        Some(call) => call.cast(declared.bits, declared.signed, exact),
        None => {
            let (text, precedence) =
                held.map_or((text.clone(), 13), |held| (format!("({held}){text}"), 12));
            let ty = Int::promoted(declared.bits, declared.signed);
            Printed::new(text, ty, exact, precedence)
        }
    }
    .ranging(if fits {
        Range::Unsigned(ctx.value_bits[&index])
    } else if declared.signed {
        Range::Signed(declared.bits)
    } else if declared.param && declared.truth {
        Range::Unsigned(1)
    } else {
        Range::Unsigned(declared.bits)
    })
}

fn literal(value: u64, usage: ConstantUse) -> String {
    let decimal = value.to_string();
    if matches!(usage, ConstantUse::Number)
        && (value < 256
            || value.is_multiple_of(1000)
            || (value.is_multiple_of(100) && decimal.len() < format!("0x{value:x}").len()))
    {
        // Decimal spelling must keep the hexadecimal literal's width and sign.
        let suffix = match Int::literal(value) {
            Int {
                bits: 32,
                signed: false,
            } => "U",
            Int {
                bits: 64,
                signed: false,
            } => "ULL",
            Int {
                bits: 64,
                signed: true,
            } => "LL",
            _ => "",
        };
        format!("{decimal}{suffix}")
    } else {
        format!("0x{value:x}")
    }
}

fn constant(value: u64, usage: ConstantUse) -> Printed {
    // A 64-bit constant just below zero is a small negative number.
    if !matches!(usage, ConstantUse::Bits) && value >= 1 << 63 && value.wrapping_neg() < 1 << 31 {
        Printed::new(
            format!(
                "-{}",
                if matches!(usage, ConstantUse::Number) {
                    value.wrapping_neg().to_string()
                } else {
                    literal(value.wrapping_neg(), usage)
                }
            ),
            Int::INT,
            64,
            13,
        )
        .ranging(Range::Signed(32))
    } else {
        Printed {
            form: Form::Number,
            ..Printed::new(literal(value, usage), Int::literal(value), ALL, 13)
        }
    }
}

pub(super) fn print_declared_value(
    value: &Expr,
    ctx: &Ctx<'_>,
    declared: Option<Declared>,
) -> Printed {
    let integer = declared.is_some_and(|declared| declared.integer);
    let mut value = value;
    // An unsigned byte declaration may be _Bool, whose conversion tests
    // for zero instead of truncating to its low bits.
    if let Some(declared) = declared
        && integer
        && (declared.signed || declared.bits > 8)
    {
        let mask = vlk_ir::ir::semantics::mask(declared.bits);
        loop {
            value = match value {
                Expr::SignExtend {
                    value: inner,
                    width,
                } if declared.bits <= u32::from(*width) * 8 => inner,
                Expr::Bin {
                    op: BinOp::And,
                    lhs,
                    rhs,
                    ..
                } if matches!(rhs.as_ref(), Expr::Const(bits, _) if bits & mask == mask) => lhs,
                _ => break,
            };
        }
    }
    // The destination performs the final truncation of a wide product.
    if integer
        && let Expr::Bin {
            op: op @ (BinOp::MulHigh | BinOp::MulHighS),
            lhs,
            rhs,
            ..
        } = value
    {
        return high_product(lhs, rhs, *op == BinOp::MulHighS, ctx);
    }
    let printed = value_at(
        value,
        ctx,
        declared.map_or(64, |declared| declared.bits),
        integer,
    );
    let printed = declared_constant(value, printed, declared);
    if integer {
        // Unsigned bytes can denote _Bool, whose conversion tests the whole value.
        let declared = declared.expect("an integer destination has a declaration");
        let printed = printed.address_integer();
        // Some 32-bit address locals are emitted as uintptr_t, which can be wider
        // when the C is compiled on another architecture.
        let narrow_address = declared.bits <= 32 && vlk_arch::arch::pointer_bytes(ctx.isa) == 4;
        if (declared.signed || declared.bits > 8) && !narrow_address {
            printed.assigned(declared.bits)
        } else {
            printed
        }
    } else {
        printed
    }
}

fn high_product(lhs: &Expr, rhs: &Expr, signed: bool, ctx: &Ctx<'_>) -> Printed {
    let wide = if signed {
        "__int128"
    } else {
        "unsigned __int128"
    };
    let lhs = integral(lhs, ctx, 64).cast(64, signed, 64);
    let rhs = integral(rhs, ctx, 64).cast(64, signed, 64);
    Printed::new(
        format!(
            "(({wide}){} * {}) >> 64",
            lhs.within(12, false).text,
            rhs.within(11, true).text
        ),
        Int { bits: 128, signed },
        if signed { 64 } else { ALL },
        9,
    )
}

fn declared_constant(value: &Expr, printed: Printed, declared: Option<Declared>) -> Printed {
    let Expr::Const(value, _) = value else {
        return printed;
    };
    let Some(declared) = declared.filter(|declared| declared.integer && !printed.is_pointer())
    else {
        return printed;
    };
    let kept = value & vlk_ir::ir::semantics::mask(declared.bits);
    if declared.signed {
        signed_constant(*value, declared.bits)
    } else if declared.bits > 8 && kept != *value {
        constant(kept, ConstantUse::Number)
    } else {
        printed
    }
}

/// A constant operand of a signed operation `width` bits wide, as the
/// number of that sign it is.
fn signed_constant(value: u64, width: u32) -> Printed {
    let number = vlk_ir::ir::semantics::sign_extend(value, width);
    let magnitude = number.unsigned_abs();
    let long = Int {
        bits: 64,
        signed: true,
    };
    let (text, ty) = if number >= 0 {
        (
            literal(magnitude, ConstantUse::Number),
            Int::literal(magnitude),
        )
    } else if magnitude < 1 << 31 {
        (format!("-{magnitude}"), Int::INT)
    } else if magnitude < 1 << 63 {
        (format!("-{magnitude}LL"), long)
    } else {
        ("(-9223372036854775807LL - 1)".to_owned(), long)
    };
    Printed {
        form: if number >= 0 {
            Form::Number
        } else {
            Form::Negative
        },
        ..Printed::new(text, ty, width, 13).ranging(Range::Signed(width))
    }
}

/// `lhs & mask` for a mask of the low bits. The mask is left out when the
/// value already fits in them or the reader looks at no more bits.
fn masked(lhs: &Expr, mask: u64, ctx: &Ctx<'_>, bits: u32) -> Printed {
    let kept = mask.count_ones();
    let inner = integral(lhs, ctx, bits.min(kept));
    let alone = if (inner.exact == ALL && value_width(lhs, ctx) <= kept)
        || (inner.exact >= kept && inner.unsigned_bits() <= kept)
    {
        ALL
    } else {
        inner.exact.min(kept)
    };
    if alone >= bits {
        return Printed {
            exact: alone,
            ..inner
        };
    }
    let ty = inner.ty.common(Int::literal(mask));
    let exact = match converted(&inner, ty) {
        exact if exact >= kept => ALL,
        exact => exact,
    };
    let (text, strength) = if mask == 0xffff_ffff {
        // Arithmetic and shifts bind tighter than `&`, but are
        // parenthesised anyway for readability.
        let left = if inner.precedence > 6 && inner.precedence < 12 {
            format!("({})", inner.text)
        } else {
            inner.within(6, false).text
        };
        (format!("{left} & 0xffffffff"), 6)
    } else {
        (format!("{} & 0x{mask:x}", inner.within(6, false).text), 6)
    };
    Printed::new(text, ty, exact, strength).ranging(Range::Unsigned(kept))
}

pub(crate) fn fits(expr: &Expr, bits: u32, ctx: &Ctx<'_>) -> bool {
    bits >= 64
        || value_range(expr, ctx).is_some_and(|range| range.hi <= vlk_ir::ir::semantics::mask(bits))
}

fn value_range(expr: &Expr, ctx: &Ctx<'_>) -> Option<vlk_analysis::ssa::ranges::Fact> {
    vlk_analysis::ssa::ranges::expression(expr, &|index, width| {
        let known = ctx.value_bits.get(&index).copied().unwrap_or(64);
        let register = ctx.known(index);
        let held = register.held.as_ref();
        let parameter = register
            .declared
            .map(|declared| held.map_or(declared, |held| values_of(held, declared)))
            .filter(|declared| declared.param && declared.integer && !declared.signed)
            .map_or(64, |declared| declared.bits);
        Some(vlk_analysis::ssa::ranges::Fact::width(
            width.min(known).min(parameter),
        ))
    })
    .map(vlk_analysis::ssa::ranges::Fact::anywhere)
}

#[cfg(test)]
mod tests;
