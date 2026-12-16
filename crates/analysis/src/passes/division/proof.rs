use vlk_ir::ir::semantics::{mask, operand_width};
use vlk_ir::ir::visit::assignment_at;
use vlk_ir::ir::{BinOp, Cond, Expr, Stmt};

use super::divisor::{magic_divisor, magic_divisor_signed64, signed_reciprocal_divisor};

#[cfg(test)]
mod smt_tests;

// Register definitions stay distinct, including when a register is overwritten
// between the multiply and the proposed replacement.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    Input(u16),
    Const(u64),
    Bits(u32, Box<Value>),
    Signed(u32, Box<Value>),
    Bin(BinOp, u32, Box<Value>, Box<Value>),
    Select(Cond, u32, Box<Value>, Box<Value>, Box<Value>, Box<Value>),
    /// The bytes a load reads at an address, while the statements before it
    /// write no memory since the one it names, if any: the load itself, which
    /// reads the same value wherever it stands in that span.
    Load(Box<Value>, u8, Option<usize>, Box<Expr>),
}

fn constant(value: u64) -> Value {
    Value::Const(value)
}

fn bits(value: Value, width: u32) -> Value {
    if width == 64 || value_bits(&value) <= width {
        return value;
    }
    match value {
        Value::Const(value) => constant(value & mask(width)),
        Value::Bits(old, value) => bits(*value, old.min(width)),
        Value::Signed(old, value) if old >= width => bits(*value, width),
        Value::Bin(op @ (BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::And), old, a, b) => {
            bin(op, old.min(width), *a, *b)
        }
        Value::Bin(BinOp::Shl, old, a, b) => {
            Value::Bin(BinOp::Shl, old.min(width), Box::new(bits(*a, width)), b)
        }
        // The bits a sign extension spans keep, after an arithmetic shift,
        // what the shift at its narrower width gives them.
        Value::Bin(BinOp::Sar, old, a, b) => match *a {
            Value::Signed(inner, a) if width <= inner && inner < old => {
                bits(Value::Bin(BinOp::Sar, inner, a, b), width)
            }
            a => Value::Bits(width, Box::new(Value::Bin(BinOp::Sar, old, Box::new(a), b))),
        },
        Value::Select(cond, compare, a, b, then, els) => Value::Select(
            cond,
            compare,
            a,
            b,
            Box::new(bits(*then, width)),
            Box::new(bits(*els, width)),
        ),
        value => Value::Bits(width, Box::new(value)),
    }
}

fn value_bits(value: &Value) -> u32 {
    match value {
        Value::Const(value) => 64 - value.leading_zeros(),
        Value::Bits(width, _) => *width,
        Value::Bin(BinOp::Shr, _, value, amount) => {
            if let Value::Const(amount) = amount.as_ref() {
                value_bits(value).saturating_sub((*amount & 63) as u32)
            } else {
                64
            }
        }
        Value::Bin(
            BinOp::Add
            | BinOp::Sub
            | BinOp::Mul
            | BinOp::And
            | BinOp::Shl
            | BinOp::Sar
            | BinOp::DivS
            | BinOp::ModS,
            width,
            ..,
        ) => *width,
        Value::Bin(BinOp::DivU, _, value, _) => value_bits(value),
        Value::Load(_, bytes, ..) => u32::from(*bytes) * 8,
        _ => 64,
    }
}

fn signed(value: Value, width: u32) -> Value {
    if width == 64 {
        return value;
    }
    let value = bits(value, width);
    if let Value::Const(value) = value {
        return constant(((value << (64 - width)) as i64 >> (64 - width)) as u64);
    }
    Value::Signed(width, Box::new(value))
}

fn bin(op: BinOp, width: u32, a: Value, b: Value) -> Value {
    if op == BinOp::And
        && let Value::Const(value) = b
    {
        if value == 0xffff_ffff {
            return bits(a, 32.min(width));
        }
        return Value::Bin(
            op,
            width,
            Box::new(bits(a, width)),
            Box::new(constant(value & mask(width))),
        );
    }
    let modular = matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul);
    let (a, b) = if modular {
        (bits(a, width), bits(b, width))
    } else if op == BinOp::Sar {
        // An arithmetic shift reads the bits of its width alone.
        (bits(a, width), b)
    } else {
        (a, b)
    };
    Value::Bin(op, width, Box::new(a), Box::new(b))
}

fn equal(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Bin(op, w, a, b), Value::Bin(other, v, c, d)) if op == other && w == v => {
            (equal(a, c) && equal(b, d))
                || (matches!(op, BinOp::Add | BinOp::Mul | BinOp::And)
                    && equal(a, d)
                    && equal(b, c))
        }
        (Value::Bits(w, a), Value::Bits(v, b)) | (Value::Signed(w, a), Value::Signed(v, b)) => {
            w == v && equal(a, b)
        }
        _ => a == b,
    }
}

fn read(stmts: &[Stmt], at: usize, expr: &Expr, budget: &mut usize) -> Option<Value> {
    if *budget == 0 {
        return None;
    }
    *budget -= 1;
    match expr {
        Expr::Const(value) => Some(constant(*value)),
        Expr::Reg { index, width } => {
            for before in (0..at).rev() {
                let writes = vlk_ir::ir::visit::statement_writes(&stmts[before]);
                if !writes.contains(index) {
                    continue;
                }
                let Some((dest, value)) = assignment_at(stmts, before) else {
                    return None;
                };
                let Some(value) = read(stmts, before, value, budget) else {
                    return None;
                };
                return Some(bits(bits(value, u32::from(dest.width)), u32::from(*width)));
            }
            Some(bits(Value::Input(*index), u32::from(*width)))
        }
        Expr::Load {
            addr,
            width,
            signed: extended,
        } if matches!(width, 1 | 2 | 4 | 8) => {
            let address = read(stmts, at, addr, budget)?;
            // Only an assignment leaves memory as it was.
            let written = (0..at)
                .rev()
                .find(|&before| !matches!(stmts[before], Stmt::Assign { .. }));
            let loaded = Value::Load(Box::new(address), *width, written, Box::new(expr.clone()));
            Some(if *extended {
                signed(loaded, u32::from(*width) * 8)
            } else {
                loaded
            })
        }
        Expr::SignExtend { value, width } if matches!(width, 1 | 2 | 4 | 8) => {
            let Some(value) = read(stmts, at, value, budget) else {
                return None;
            };
            Some(signed(value, u32::from(*width) * 8))
        }
        Expr::Bin { op, lhs, rhs } => {
            let Some(a) = read(stmts, at, lhs, budget) else {
                return None;
            };
            let Some(b) = read(stmts, at, rhs, budget) else {
                return None;
            };
            // Add/subtract/multiply in the IR are modulo 2^64; only signed
            // operations take their interpretation width from the operands.
            let width = if matches!(op, BinOp::Sar | BinOp::DivS | BinOp::ModS) {
                operand_width(lhs, rhs)
            } else {
                64
            };
            Some(bin(*op, width, a, b))
        }
        Expr::Select {
            cond,
            lhs,
            rhs,
            then,
            els,
        } => {
            let [Some(a), Some(b), Some(then), Some(els)] =
                [lhs, rhs, then, els].map(|expr| read(stmts, at, expr, budget))
            else {
                return None;
            };
            let width = operand_width(lhs, rhs);
            Some(Value::Select(
                *cond,
                width,
                Box::new(bits(a, width)),
                Box::new(bits(b, width)),
                Box::new(then),
                Box::new(els),
            ))
        }
        _ => None,
    }
}

fn products(value: &Value, found: &mut Vec<(BinOp, Value, u64)>) {
    match value {
        Value::Bin(op, _, a, b) => {
            if matches!(op, BinOp::Mul | BinOp::MulHigh | BinOp::MulHighS) {
                match (a.as_ref(), b.as_ref()) {
                    (input, Value::Const(magic)) | (Value::Const(magic), input) => {
                        found.push((*op, input.clone(), *magic));
                    }
                    _ => {}
                }
            }
            products(a, found);
            products(b, found);
        }
        Value::Bits(_, value) | Value::Signed(_, value) => products(value, found),
        _ => {}
    }
}

fn shift(value: Value, amount: u64, arithmetic: bool, width: u32) -> Value {
    if amount == 0 {
        return value;
    }
    bin(
        if arithmetic { BinOp::Sar } else { BinOp::Shr },
        if arithmetic { width } else { 64 },
        value,
        constant(amount),
    )
}

fn division(value: &Value, input: &Value, divisor: u64, signed_div: bool, width: u32) -> bool {
    if !matches!(width, 32 | 64) {
        return false;
    }
    let unused = 64 - width;
    let signed_divisor = ((divisor << unused) as i64) >> unused;
    let magnitude = if signed_div {
        signed_divisor.unsigned_abs()
    } else {
        divisor
    };
    if magnitude < 2 || (signed_div && magnitude >= 1u64 << (width - 1)) {
        return false;
    }
    let existing = bin(
        if signed_div { BinOp::DivS } else { BinOp::DivU },
        if signed_div { width } else { 64 },
        input.clone(),
        constant(divisor),
    );
    if equal(value, &bits(existing, width)) {
        return true;
    }
    // A narrow dividend is either explicitly extended or read at 32 bits.
    let narrow = bits(input.clone(), 32);
    let domain = if equal(input, &narrow) || equal(input, &signed(narrow.clone(), 32)) {
        32
    } else {
        64
    };
    if signed_div && domain == 32 && width == 64 && equal(input, &narrow) {
        return false;
    }
    let base = if domain == 32 { narrow } else { input.clone() };
    let reciprocal_of = |value: &Value| {
        reciprocal(value, width)
            .is_some_and(|(dividend, found)| found == signed_divisor && equal(&dividend, &base))
    };
    if signed_div && signed_divisor < 0 {
        // C's division truncates, so `x / -d` is `-(x / d)`.
        if let Value::Bin(BinOp::Sub, at, zero, negated) = value
            && *at == width
            && **zero == constant(0)
            && division(negated, input, magnitude, true, width)
        {
            return true;
        }
        return reciprocal_of(value);
    }
    if signed_div && divisor.is_power_of_two() && divisor < (1u64 << (width - 1)) {
        let delta = constant(divisor - 1);
        let adjusted = bin(BinOp::Add, width, base.clone(), delta);
        for cond in [Cond::Ge, Cond::Lt] {
            let (then, els) = if cond == Cond::Ge {
                (base.clone(), adjusted.clone())
            } else {
                (adjusted.clone(), base.clone())
            };
            let select = Value::Select(
                cond,
                width,
                Box::new(base.clone()),
                Box::new(constant(0)),
                Box::new(then),
                Box::new(els),
            );
            let expected = bits(
                shift(select, u64::from(divisor.trailing_zeros()), true, width),
                width,
            );
            if equal(value, &expected) {
                return true;
            }
        }
    }
    let mut candidates = Vec::new();
    products(value, &mut candidates);
    for (op, source, magic) in candidates {
        let expected_source = if signed_div && domain == 32 {
            signed(base.clone(), 32)
        } else {
            base.clone()
        };
        if !equal(&source, &expected_source) || magic == 0 {
            continue;
        }
        let high = matches!(op, BinOp::MulHigh | BinOp::MulHighS);
        if (signed_div && (op == BinOp::MulHigh || magic > i64::MAX as u64))
            || (!signed_div && op == BinOp::MulHighS)
            || (!high && (domain != 32 || magic > 0xffff_ffff))
        {
            continue;
        }
        let product = bin(op, 64, source, constant(magic));
        for extra in 0..64 {
            let total = extra + if high { 64 } else { 0 };
            let found = if signed_div {
                magic_divisor_signed64(magic, total, domain)
            } else {
                magic_divisor(magic, total, domain)
            };
            if found != Some(divisor) {
                continue;
            }
            if !signed_div {
                if equal(
                    value,
                    &bits(shift(product.clone(), extra, false, 64), width),
                ) {
                    return true;
                }
                continue;
            }
            for arithmetic in [false, true] {
                // Logical shifts preserve a signed quotient only after a
                // narrowing write discards the product's upper sign bits.
                if !arithmetic && (width != 32 || high || extra < 32) {
                    continue;
                }
                let main = bits(shift(product.clone(), extra, arithmetic, 64), width);
                let mut signs = vec![
                    shift(product.clone(), 63, false, 64),
                    shift(base.clone(), domain - 1, false, 64),
                ];
                if u64::from(width) >= domain {
                    signs.push(shift(main.clone(), u64::from(width - 1), false, width));
                }
                for sign in signs {
                    let expected = bin(BinOp::Add, width, main.clone(), sign);
                    if equal(value, &expected) {
                        return true;
                    }
                }
            }
        }
    }
    signed_div && reciprocal_of(value)
}

/// A signed quotient written as `floor(x * m / 2^s) + [x * m < 0]`: its
/// dividend `x`, and the divisor, of either sign, of which `m / 2^s` is an
/// exact reciprocal over the dividend's domain. The floor is the `n`-bit
/// high half of `x` times a constant `c`, alone or plus or minus `x`, which
/// makes `m` `c`, `c + 2^n` or `c - 2^n`, then shifted right arithmetically;
/// one is added back for a negative floor, or, where `m` is positive, for a
/// negative `x`.
fn reciprocal(value: &Value, width: u32) -> Option<(Value, i64)> {
    let mut candidates = Vec::new();
    products(value, &mut candidates);
    if candidates.is_empty() {
        return None;
    }
    let mut amounts = vec![0];
    shift_amounts(value, &mut amounts);
    for (op, source, magic) in candidates {
        let (base, half_bits) = match (op, &source) {
            (BinOp::Mul, Value::Signed(32, base)) => (base.as_ref().clone(), 32u32),
            (BinOp::MulHighS, base) if width == 64 => (base.clone(), 64),
            _ => continue,
        };
        let c = i128::from(magic as i64);
        let product = bin(op, 64, source.clone(), constant(magic));
        if half_bits < width {
            // The whole 64-bit product of a 32-bit dividend, shifted and
            // corrected at 64 bits, holds the quotient sign-extended.
            if c == 0 || c.unsigned_abs() >= 1u128 << 32 {
                continue;
            }
            for &amount in &amounts {
                let Some(total) = amount.checked_add(32).filter(|total| *total < 64) else {
                    continue;
                };
                let main = shift(product.clone(), total, true, 64);
                let logical = shift(product.clone(), 63, false, 64);
                let arithmetic = shift(product.clone(), 63, true, 64);
                if (equal(value, &bin(BinOp::Add, 64, main.clone(), logical))
                    || equal(value, &bin(BinOp::Sub, 64, main, arithmetic)))
                    && let Some(divisor) = signed_reciprocal_divisor(c, total, 32)
                {
                    return Some((base, divisor));
                }
            }
            continue;
        }
        let halves = if half_bits == 32 {
            vec![
                bits(shift(product.clone(), 32, false, 64), 32),
                bits(shift(product.clone(), 32, true, 64), 32),
            ]
        } else {
            vec![product.clone()]
        };
        for half in &halves {
            for correction in [None, Some(BinOp::Add), Some(BinOp::Sub)] {
                let (floor, m) = match correction {
                    None => (half.clone(), c),
                    Some(op) => (
                        bin(op, width, half.clone(), base.clone()),
                        if op == BinOp::Add {
                            c + (1i128 << half_bits)
                        } else {
                            c - (1i128 << half_bits)
                        },
                    ),
                };
                // The floor then fits the width without wrapping.
                if m == 0 || m.unsigned_abs() >= 1u128 << half_bits {
                    continue;
                }
                for &amount in &amounts {
                    let mut mains = vec![shift(floor.clone(), amount, true, width)];
                    if correction.is_none() && half_bits == 32 && amount > 0 {
                        mains.push(bits(shift(product.clone(), 32 + amount, true, 64), 32));
                    }
                    let mut signs = vec![floor.clone()];
                    if correction.is_none() {
                        signs.push(product.clone());
                    }
                    if m > 0 {
                        signs.push(base.clone());
                    }
                    let matched = mains.iter().any(|main| {
                        signs.iter().chain([main]).any(|sign| {
                            let top = if *sign == product {
                                63
                            } else {
                                u64::from(width - 1)
                            };
                            let logical = shift(sign.clone(), top, false, 64);
                            let arithmetic =
                                shift(sign.clone(), top, true, if top == 63 { 64 } else { width });
                            equal(value, &bin(BinOp::Add, width, main.clone(), logical))
                                || equal(value, &bin(BinOp::Sub, width, main.clone(), arithmetic))
                        })
                    });
                    if matched
                        && let Some(divisor) = signed_reciprocal_divisor(
                            m,
                            u64::from(half_bits) + amount,
                            u64::from(width),
                        )
                    {
                        return Some((base, divisor));
                    }
                }
            }
        }
    }
    None
}

/// The constant amounts `value` shifts by, and those less the 32 bits a
/// high half drops.
fn shift_amounts(value: &Value, found: &mut Vec<u64>) {
    match value {
        Value::Bin(op, _, a, b) => {
            if matches!(op, BinOp::Shr | BinOp::Sar)
                && let Value::Const(amount) = b.as_ref()
            {
                for amount in [Some(*amount), amount.checked_sub(32)]
                    .into_iter()
                    .flatten()
                {
                    if amount < 64 && !found.contains(&amount) {
                        found.push(amount);
                    }
                }
            }
            shift_amounts(a, found);
            shift_amounts(b, found);
        }
        Value::Bits(_, value) | Value::Signed(_, value) => shift_amounts(value, found),
        Value::Select(_, _, a, b, then, els) => {
            for value in [a, b, then, els] {
                shift_amounts(value, found);
            }
        }
        Value::Input(_) | Value::Const(_) | Value::Load(..) => {}
    }
}

/// A signed quotient that `reciprocal` finds at `at`.
pub(super) struct Reciprocal {
    /// The dividend, as the statement at `at` would read it.
    pub dividend: Expr,
    /// The dividend's register, where it is one.
    pub register: Option<u16>,
    pub width: u8,
    pub divisor: u64,
    /// Whether the quotient of the 32-bit dividend is written sign-extended
    /// to 64 bits.
    pub extended: bool,
}

pub(super) fn reciprocal_at(stmts: &[Stmt], at: usize) -> Option<Reciprocal> {
    let (dest, original) = assignment_at(stmts, at)?;
    if !matches!(dest.width, 32 | 64) {
        return None;
    }
    let value = bits(read(stmts, at, original, &mut 512)?, u32::from(dest.width));
    // A 32-bit operation may write the whole of a 64-bit register.
    let width = if value_bits(&value) <= 32 { 32 } else { 64 };
    let (base, divisor) = reciprocal(&value, width)?;
    let (dividend, register, width) = match base {
        Value::Input(register) => (Expr::reg(register, width as u8), Some(register), width),
        Value::Bits(32, inner) => match *inner {
            Value::Input(register) => (Expr::reg(register, 32), Some(register), 32),
            _ => return None,
        },
        Value::Load(_, 4, _, expr) => (*expr, None, 32),
        Value::Load(_, 8, _, expr) if width == 64 => (*expr, None, 64),
        _ => return None,
    };
    Some(Reciprocal {
        dividend,
        register,
        width: width as u8,
        divisor: divisor as u64 & mask(width),
        extended: u32::from(dest.width) > width && value_bits(&value) > width,
    })
}

/// The quotient sign-extended to the 64 bits written at `at`, where the
/// value written there is that of a reciprocal of the divisor.
pub(super) fn extended(stmts: &[Stmt], at: usize, quotient: Expr) -> Option<Expr> {
    let (dest, original) = assignment_at(stmts, at)?;
    let Expr::Bin {
        op: BinOp::DivS,
        lhs,
        rhs,
    } = &quotient
    else {
        return None;
    };
    let Expr::Const(divisor) = rhs.as_ref() else {
        return None;
    };
    if dest.width != 64 || operand_width(lhs, rhs) != 32 {
        return None;
    }
    let value = read(stmts, at, original, &mut 512)?;
    let input = bits(read(stmts, at, lhs, &mut 512)?, 32);
    let (base, found) = reciprocal(&value, 64)?;
    (equal(&base, &input) && found == i64::from(*divisor as u32 as i32)).then(|| Expr::SignExtend {
        value: Box::new(quotient),
        width: 4,
    })
}

fn scaled(value: &Value, factor: u64, width: u32) -> Option<Value> {
    if factor == 1 {
        return Some(value.clone());
    }
    let Value::Bin(op, w, a, b) = value else {
        return None;
    };
    if *w != width {
        return None;
    }
    match (op, a.as_ref(), b.as_ref()) {
        (BinOp::Mul, a, Value::Const(n)) | (BinOp::Mul, Value::Const(n), a)
            if *n > 1 && factor.is_multiple_of(*n) =>
        {
            scaled(a, factor / n, width)
        }
        (BinOp::Add, a, b) if equal(a, b) && factor.is_multiple_of(2) => {
            scaled(a, factor / 2, width)
        }
        (BinOp::Add, a, b) => {
            for (plain, term) in [(a, b), (b, a)] {
                let Value::Bin(op, _, base, amount) = term else {
                    continue;
                };
                let Value::Const(amount) = amount.as_ref() else {
                    continue;
                };
                let n = match op {
                    BinOp::Shl => 1u64.checked_shl(u32::try_from(*amount).unwrap_or(u32::MAX)),
                    BinOp::Mul => Some(*amount),
                    _ => None,
                };
                let Some(n) = n.and_then(|n| n.checked_add(1)) else {
                    continue;
                };
                if equal(plain, base) && n > 1 && factor.is_multiple_of(n) {
                    return scaled(plain, factor / n, width);
                }
            }
            None
        }
        _ => None,
    }
}

fn remainder(value: &Value, input: &Value, divisor: u64, signed_div: bool, width: u32) -> bool {
    if !matches!(width, 32 | 64) || divisor < 2 || (signed_div && divisor >= 1u64 << (width - 1)) {
        return false;
    }
    if signed_div && divisor.is_power_of_two() && divisor < (1u64 << (width - 1)) {
        let input = bits(input.clone(), width);
        let adjusted = bin(BinOp::Add, width, input.clone(), constant(divisor - 1));
        for cond in [Cond::Ge, Cond::Lt] {
            let (then, els) = if cond == Cond::Ge {
                (input.clone(), adjusted.clone())
            } else {
                (adjusted.clone(), input.clone())
            };
            let select = Value::Select(
                cond,
                width,
                Box::new(input.clone()),
                Box::new(constant(0)),
                Box::new(then),
                Box::new(els),
            );
            let rounded = bin(BinOp::And, width, select, constant(divisor.wrapping_neg()));
            let expected = bin(BinOp::Sub, width, input.clone(), rounded);
            if equal(value, &expected) {
                return true;
            }
        }
        let negated = bin(BinOp::Sub, width, constant(0), input.clone());
        let positive = bin(BinOp::And, width, input.clone(), constant(divisor - 1));
        let negative = bin(
            BinOp::Sub,
            width,
            constant(0),
            bin(BinOp::And, width, negated.clone(), constant(divisor - 1)),
        );
        for cond in [Cond::Mi, Cond::Pl, Cond::Lt, Cond::Ge] {
            let (lhs, rhs) = if matches!(cond, Cond::Mi | Cond::Pl) {
                (constant(0), input.clone())
            } else {
                (negated.clone(), constant(0))
            };
            let (then, els) = if matches!(cond, Cond::Mi | Cond::Lt) {
                (positive.clone(), negative.clone())
            } else {
                (negative.clone(), positive.clone())
            };
            let expected = Value::Select(
                cond,
                width,
                Box::new(lhs),
                Box::new(rhs),
                Box::new(then),
                Box::new(els),
            );
            if equal(value, &expected) {
                return true;
            }
        }
    }
    let Value::Bin(BinOp::Sub, w, lhs, rhs) = value else {
        return false;
    };
    if *w != width || !equal(lhs, &bits(input.clone(), width)) {
        return false;
    }
    let Some(quotient) = scaled(rhs, divisor, width) else {
        return false;
    };
    division(&quotient, input, divisor, signed_div, width)
}

/// Prove the proposed replacement against the actual reaching definitions.
/// Candidate recognizers may skip copies, but the proof may not skip an
/// operation, a width change, or a write to a dividend or product register.
pub(super) fn equivalent(stmts: &[Stmt], at: usize, replacement: &Expr) -> bool {
    let Some((dest, original)) = assignment_at(stmts, at) else {
        return false;
    };
    let Expr::Bin { op, lhs, rhs } = replacement else {
        return false;
    };
    let Expr::Const(divisor) = rhs.as_ref() else {
        return false;
    };
    let Some(value) = read(stmts, at, original, &mut 512) else {
        return false;
    };
    let Some(input) = read(stmts, at, lhs, &mut 512) else {
        return false;
    };
    if matches!(op, BinOp::DivS | BinOp::ModS) && operand_width(lhs, rhs) > u32::from(dest.width) {
        return false;
    }
    let value = bits(value, u32::from(dest.width));
    let width = if matches!(op, BinOp::DivS | BinOp::ModS) {
        u32::from(dest.width).min(operand_width(lhs, rhs))
    } else {
        u32::from(dest.width)
    };
    match op {
        BinOp::DivU | BinOp::DivS => division(&value, &input, *divisor, *op == BinOp::DivS, width),
        BinOp::ModU | BinOp::ModS => remainder(&value, &input, *divisor, *op == BinOp::ModS, width),
        _ => false,
    }
}

pub(super) fn checked(stmts: &[Stmt], start: usize, at: usize, replacement: Expr) -> Option<Expr> {
    if equivalent(stmts, at, &replacement) {
        return Some(replacement);
    }
    let Expr::Bin { op, lhs, rhs } = replacement else {
        return None;
    };
    let Some(index) = super::unwrap_leaf(&lhs) else {
        return None;
    };
    let root = super::dividend_parameter(stmts, start, index);
    // A multiply may overwrite its input copy. Try the original source and
    // its narrow view, but prove each against the consumer's current values.
    for source in [root, index] {
        for width in [32, 64] {
            let proposed = Expr::bin(op, Expr::reg(source, width), rhs.as_ref().clone());
            if equivalent(stmts, at, &proposed) {
                return Some(proposed);
            }
        }
    }
    None
}
