//! Helpers for the float-to-integer conversions whose input may be a NaN or
//! round outside the integer type, where a C cast is undefined: each gives
//! the result the conversion defines for those inputs.

use std::collections::BTreeMap;
use vlk_ir::ir::semantics::fold;
use vlk_ir::ir::{Expr, FunctionIr, Limit, Operation, Rounding, Unrepresentable};
use vlk_types::types::Precision;

pub(super) fn name(op: Operation) -> Option<String> {
    let Operation::FloatToInt {
        signed,
        bits,
        from,
        invalid,
        rounding,
    } = op
    else {
        return None;
    };
    let limit = |limit| match limit {
        Limit::Zero => "zero",
        Limit::Least => "min",
        Limit::Greatest => "max",
    };
    let results = if invalid == Unrepresentable::saturating(Limit::Zero) {
        "_sat".to_owned()
    } else if invalid == Unrepresentable::saturating(invalid.nan) {
        format!("_sat_nan_{}", limit(invalid.nan))
    } else if invalid == Unrepresentable::constant(invalid.nan) {
        format!("_or_{}", limit(invalid.nan))
    } else {
        format!(
            "_nan_{}_below_{}_above_{}",
            limit(invalid.nan),
            limit(invalid.below),
            limit(invalid.above)
        )
    };
    let rounding = match rounding_function(rounding) {
        Some(function) => format!("_{function}"),
        None => String::new(),
    };
    Some(format!(
        "vlk_{}int{bits}_from_{}{rounding}{results}",
        if signed { "" } else { "u" },
        float_type(from)
    ))
}

/// The definitions of the helpers `code` calls for the conversions in `ir`.
pub(super) fn definitions(ir: &FunctionIr, code: &str) -> String {
    fn collect(expr: &Expr, found: &mut BTreeMap<String, Operation>) {
        if let Expr::Apply { op, .. } = expr
            && let Some(name) = name(*op)
        {
            found.insert(name, *op);
        }
        for child in vlk_ir::ir::visit::children(expr) {
            collect(child, found);
        }
    }
    let mut found = BTreeMap::new();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        for value in stmt.operands() {
            collect(value, &mut found);
        }
    }
    if found.is_empty() {
        return String::new();
    }
    let called: rustc_hash::FxHashSet<&str> = super::function::code_names(code).collect();
    found
        .into_iter()
        .filter(|(name, _)| called.contains(name.as_str()))
        .map(|(name, op)| definition(&name, op))
        .collect()
}

fn definition(name: &str, op: Operation) -> String {
    let Operation::FloatToInt {
        signed,
        bits,
        from,
        invalid,
        rounding,
    } = op
    else {
        unreachable!("only conversions have helpers");
    };
    let integer = format!("{}int{bits}_t", if signed { "" } else { "u" });
    let limit = |limit| match (limit, signed) {
        (Limit::Zero, _) | (Limit::Least, false) => "0".to_owned(),
        (Limit::Least, true) => format!("INT{bits}_MIN"),
        (Limit::Greatest, true) => format!("INT{bits}_MAX"),
        (Limit::Greatest, false) => format!("UINT{bits}_MAX"),
    };
    let (least, greatest) = valid_inputs(op);
    let converted = match rounding_function(rounding) {
        Some(function) => format!(
            "{function}{}(x)",
            if from == Precision::Single { "f" } else { "" }
        ),
        None => "x".to_owned(),
    };
    let guard = name.to_uppercase();
    format!(
        "#ifndef {guard}\n#define {guard}\nstatic inline {integer} {name}({} x) {{\n    if (x != x) return {};\n    if (x < {}) return {};\n    if (x > {}) return {};\n    return ({integer}){converted};\n}}\n#endif\n\n",
        float_type(from),
        limit(invalid.nan),
        literal(least, from),
        limit(invalid.below),
        literal(greatest, from),
        limit(invalid.above),
    )
}

fn float_type(precision: Precision) -> &'static str {
    match precision {
        Precision::Single => "float",
        Precision::Double => "double",
    }
}

/// The C function rounding as the conversion does before a cast truncates,
/// nothing for truncation itself.
fn rounding_function(rounding: Rounding) -> Option<&'static str> {
    match rounding {
        Rounding::TowardZero => None,
        Rounding::NearestEven => Some("rint"),
        Rounding::NearestAway => Some("round"),
        Rounding::Down => Some("floor"),
        Rounding::Up => Some("ceil"),
    }
}

/// The least and greatest input, as bits of the source precision, whose
/// rounded value is in the integer type. Floats other than NaNs are ordered
/// as the integers this order maps them to, so each is a binary search.
fn valid_inputs(op: Operation) -> (u64, u64) {
    let Operation::FloatToInt {
        signed,
        bits,
        from,
        rounding,
        ..
    } = op
    else {
        unreachable!("only conversions have bounds");
    };
    let width = u32::from(from.bits());
    let sign = 1u64 << (width - 1);
    let full = vlk_ir::ir::semantics::mask(width);
    let order = |bits: u64| {
        if bits & sign != 0 {
            !bits & full
        } else {
            bits | sign
        }
    };
    let value = |order: u64| {
        if order & sign != 0 {
            order & !sign
        } else {
            !order & full
        }
    };
    let rounded = |order: u64| {
        let bits = fold(Operation::FloatRound(from, rounding), &[value(order)])
            .expect("a number rounds to a number");
        match from {
            Precision::Single => f64::from(f32::from_bits(bits as u32)),
            Precision::Double => f64::from_bits(bits),
        }
    };
    let bits = i32::from(bits);
    let (low, high) = if signed {
        (-(2f64.powi(bits - 1)), 2f64.powi(bits - 1))
    } else {
        (0.0, 2f64.powi(bits))
    };
    let infinity = match from {
        Precision::Single => u64::from(f32::INFINITY.to_bits()),
        Precision::Double => f64::INFINITY.to_bits(),
    };
    // The first order, from negative to positive infinity, where `reached`
    // holds; it holds at positive infinity and from there on.
    let first = |reached: &dyn Fn(u64) -> bool| {
        let (mut lo, mut hi) = (order(infinity | sign), order(infinity));
        while lo < hi {
            let middle = lo + (hi - lo) / 2;
            if reached(middle) {
                hi = middle;
            } else {
                lo = middle + 1;
            }
        }
        lo
    };
    let least = first(&|order| rounded(order) >= low);
    let greatest = first(&|order| rounded(order) >= high) - 1;
    (value(least), value(greatest))
}

/// A float exactly, as a hexadecimal C constant of its precision.
fn literal(bits: u64, precision: Precision) -> String {
    let value = match precision {
        Precision::Single => f64::from(f32::from_bits(bits as u32)),
        Precision::Double => f64::from_bits(bits),
    };
    let suffix = if precision == Precision::Single {
        "f"
    } else {
        ""
    };
    if value == 0.0 {
        return format!("0.0{suffix}");
    }
    let bits = value.to_bits();
    let sign = if value < 0.0 { "-" } else { "" };
    let exponent = ((bits >> 52) & 0x7ff) as i64;
    let fraction = bits & vlk_ir::ir::semantics::mask(52);
    let (lead, exponent) = if exponent == 0 {
        (0, -1022)
    } else {
        (1, exponent - 1023)
    };
    let digits = format!("{fraction:013x}");
    let digits = digits.trim_end_matches('0');
    if digits.is_empty() {
        format!("{sign}0x{lead}p{exponent}{suffix}")
    } else {
        format!("{sign}0x{lead}.{digits}p{exponent}{suffix}")
    }
}

#[cfg(test)]
mod tests;
