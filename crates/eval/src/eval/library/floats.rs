//! Reading and writing numbers with a fraction or an exponent.

use super::Hook;
use super::integers::{self, accumulate, leading_digits, sign, skip_space};
use super::strings::string;
use crate::eval::domain::Domain;
use vlk_ir::ir::{BinOp, Operation};
use vlk_types::types::Precision;

/// The most digits whose number a double holds exactly, and the largest power of ten: one
/// rounding step from such a pair gives the nearest double.
const DIGITS: usize = 15;
const POWER: i64 = 22;

pub(super) fn call<D: Domain>(domain: &mut D, hook: Hook) -> Result<Option<D::Value>, D::Error> {
    let Hook::Float { end } = hook else {
        return Ok(None);
    };
    if vlk_arch::arch::pointer_bits(domain.image().isa) != 64 {
        return Err(domain.error("floating results are modeled for 64-bit programs only"));
    }
    let start = domain.argument(0)?;
    let text = string(domain, start, None)?;
    let (value, consumed) = parse(domain, &text)?;
    if end {
        let destination = domain.argument(1)?;
        if destination != 0 {
            domain.store_word(destination, start + consumed as u64)?;
        }
    }
    Ok(Some(value))
}

/// The digits after the point that any double has at most.
const FRACTION: usize = 1074;

/// The text of `value`, which is finite and not negative, for the `printf` conversion `f`,
/// `e` or `g`. An `alternate` form keeps a point without digits and the zeros that end `g`.
pub(super) fn text(value: f64, conversion: u8, precision: usize, alternate: bool) -> String {
    let zeros = |digits: usize| "0".repeat(digits.saturating_sub(FRACTION));
    let fixed = |digits: usize| format!("{value:.*}{}", digits.min(FRACTION), zeros(digits));
    let scientific = |digits: usize| {
        let text = format!("{value:.*e}", digits.min(FRACTION));
        let (number, power) = text.split_once('e').unwrap_or((&text, "0"));
        let power: i32 = power.parse().unwrap_or_default();
        (format!("{number}{}", zeros(digits)), power)
    };
    let (mut number, power) = match conversion {
        b'f' => (fixed(precision), None),
        b'e' => {
            let (number, power) = scientific(precision);
            (number, Some(power))
        }
        _ => {
            let digits = precision.max(1) - 1;
            let (number, power) = scientific(digits);
            let point = i64::from(power);
            let (mut number, power) = if (-4..=digits as i64).contains(&point) {
                (fixed((digits as i64 - point) as usize), None)
            } else {
                (number, Some(power))
            };
            if !alternate && number.contains('.') {
                number.truncate(number.trim_end_matches('0').trim_end_matches('.').len());
            }
            (number, power)
        }
    };
    if alternate && !number.contains('.') {
        number.push('.');
    }
    if let Some(power) = power {
        let sign = if power < 0 { '-' } else { '+' };
        number += &format!("e{sign}{:02}", power.abs());
    }
    number
}

/// The double at the start of `text`, after white space, and how much of the text it takes.
fn parse<D: Domain>(domain: &mut D, text: &[D::Value]) -> Result<(D::Value, usize), D::Error> {
    let mut position = skip_space(domain, text)?;
    let sign = sign(domain, text.get(position))?;
    position += usize::from(sign.is_some());
    for letter in *b"iInN" {
        if is(domain, text.get(position), letter)? {
            return Err(domain.error("infinities and NaNs as text are unsupported"));
        }
    }
    let mut digits = leading_digits(domain, &text[position..], 10)?;
    position += digits.len();
    let hexadecimal = digits.len() == 1
        && (is(domain, text.get(position), b'x')? || is(domain, text.get(position), b'X')?);
    if hexadecimal {
        return Err(domain.error("hexadecimal fractions are unsupported"));
    }
    let mut power = 0i64;
    if is(domain, text.get(position), b'.')? {
        let fraction = leading_digits(domain, &text[position + 1..], 10)?;
        if !digits.is_empty() || !fraction.is_empty() {
            position += 1 + fraction.len();
            power = -(fraction.len() as i64);
            digits.extend(fraction);
        }
    }
    if digits.is_empty() {
        return Ok((domain.constant(0), 0));
    }
    if is(domain, text.get(position), b'e')? || is(domain, text.get(position), b'E')? {
        let rest = &text[position + 1..];
        let negative = integers::sign(domain, rest.first())?;
        let signs = usize::from(negative.is_some());
        let exponent = leading_digits(domain, &rest[signs..], 10)?;
        if !exponent.is_empty() {
            position += 1 + signs + exponent.len();
            let (value, _) = accumulate(domain, &exponent, 10, i32::MAX as u64)?;
            let value = domain.resolve(&value)?.min(i32::MAX as u64) as i64;
            power += if negative == Some(b'-') {
                -value
            } else {
                value
            };
        }
    }
    let known: Option<String> = (digits.iter())
        .map(|digit| domain.known(digit).map(|digit| digit as u8 as char))
        .collect();
    let value = match known {
        Some(digits) => {
            let value: f64 = format!("{digits}e{power}").parse().unwrap_or_default();
            if !value.is_normal() && digits.contains(|digit| digit != '0') {
                let address = domain.errno_address()?;
                let range = domain.constant(integers::ERANGE);
                domain.store(address, &range, 4)?;
            }
            domain.constant(value.to_bits())
        }
        None if digits.len() > DIGITS || power.abs() > POWER => {
            return Err(domain.error("a fraction with so many unknown digits is unsupported"));
        }
        None => {
            let (value, _) = accumulate(domain, &digits, 10, u64::MAX)?;
            let to = Precision::Double;
            let integer = Operation::IntToFloat {
                signed: true,
                bits: 64,
                to,
            };
            let value = domain.operation(integer, &[value])?;
            let scale = domain.constant(10f64.powi(power.abs() as i32).to_bits());
            match power {
                0 => value,
                1.. => domain.operation(Operation::FloatMul(to), &[value, scale])?,
                _ => domain.operation(Operation::FloatDiv(to), &[value, scale])?,
            }
        }
    };
    let top = domain.constant(u64::from(sign == Some(b'-')) << 63);
    Ok((domain.binary(BinOp::Xor, &value, &top)?, position))
}

fn is<D: Domain>(domain: &mut D, byte: Option<&D::Value>, letter: u8) -> Result<bool, D::Error> {
    match byte {
        Some(byte) => domain.equal(byte, letter.into()),
        None => Ok(false),
    }
}
