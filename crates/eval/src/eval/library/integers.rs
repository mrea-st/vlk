use super::strings::string;
use super::{Hook, Width};
use crate::eval::domain::{Domain, Token, exceeds};
use vlk_ir::ir::{BinOp, Cond, semantics};

/// How a function reads an integer.
#[derive(Clone, Copy)]
pub(super) struct Form {
    /// Zero takes the base from the text's prefix.
    pub(super) base: u64,
    pub(super) bits: u32,
    pub(super) signed: bool,
    /// `scanf` accepts a prefix `0x` without a digit and has no result for a
    /// value that does not fit.
    pub(super) scan: bool,
    /// Whether the prefix `0b` is read in base 0 and 2.
    pub(super) binary: bool,
}

pub(super) struct Parsed<V> {
    pub(super) value: V,
    /// One where the value does not fit, otherwise zero.
    pub(super) overflow: V,
    /// How much of the text the function reads.
    pub(super) consumed: usize,
    pub(super) matched: bool,
}

pub(super) const ERANGE: u64 = 34;

pub(super) fn call<D: Domain>(domain: &mut D, hook: Hook) -> Result<Option<D::Value>, D::Error> {
    let Hook::Integer {
        width,
        signed,
        end,
        binary,
    } = hook
    else {
        return Ok(None);
    };
    let bits = width_bits(domain, width);
    let start = domain.argument(0)?;
    let base = if end {
        let base = domain.parameter(2, 32)?;
        domain.resolve(&base)?
    } else {
        10
    };
    if base != 0 && !(2..=36).contains(&base) {
        return Err(domain.error(&format!(
            "integer conversion base {base} is neither 0 nor in 2..=36"
        )));
    }
    let text = string(domain, start, None)?;
    let form = Form {
        base,
        bits,
        signed,
        scan: false,
        binary,
    };
    let parsed = parse(domain, &text, form)?;
    if end {
        let destination = domain.argument(1)?;
        if destination != 0 {
            let consumed = if parsed.matched { parsed.consumed } else { 0 };
            domain.store_word(destination, start + consumed as u64)?;
        }
        if domain.known(&parsed.overflow) != Some(0) {
            let errno = domain.errno_address()?;
            let (zero, range) = (domain.constant(0), domain.constant(ERANGE));
            let old = domain.load(errno, 4)?;
            let new = domain.choose((Cond::Ne, &parsed.overflow, &zero), &range, &old)?;
            domain.store(errno, &new, 4)?;
        }
    }
    Ok(Some(parsed.value))
}

pub(super) fn width_bits<D: Domain>(domain: &D, width: Width) -> u32 {
    let image = domain.image();
    match width {
        Width::Int => 32,
        Width::Long => u32::from(vlk_arch::arch::DataModel::of(image.isa, image.format).long) * 8,
        Width::LongLong => 64,
    }
}

/// Reads the integer at the start of `text`, after white space.
pub(super) fn parse<D: Domain>(
    domain: &mut D,
    text: &[D::Value],
    form: Form,
) -> Result<Parsed<D::Value>, D::Error> {
    let mut position = skip_space(domain, text)?;
    let sign = sign(domain, text.get(position))?;
    position += usize::from(sign.is_some());
    let mut base = form.base;
    let mut prefixed = false;
    for (letter, of) in [(b'x', 16), (b'b', 2)] {
        if !prefixed
            && (form.base == 0 || form.base == of)
            && (of == 16 || form.binary)
            && has_prefix(domain, &text[position..], (letter, of), form.scan)?
        {
            prefixed = true;
            position += 2;
            base = of;
        }
    }
    if base == 0 {
        base = match text.get(position) {
            Some(byte) if domain.equal(byte, u64::from(b'0'))? => 8,
            _ => 10,
        };
    }
    let digits = leading_digits(domain, &text[position..], base)?;
    let consumed = position + digits.len();
    let zero = domain.constant(0);
    if digits.is_empty() && !(prefixed && form.scan) {
        return Ok(Parsed {
            value: zero.clone(),
            overflow: zero,
            consumed,
            matched: false,
        });
    }
    let negative = sign == Some(b'-');
    let limit = if form.signed {
        (1u64 << (form.bits - 1)) - u64::from(!negative)
    } else {
        semantics::mask(form.bits)
    };
    let (value, overflow) = accumulate(domain, &digits, base, limit)?;
    let value = if negative {
        domain.binary(BinOp::Sub, &zero, &value)?
    } else {
        value
    };
    let largest = domain.constant(if form.signed && negative {
        limit.wrapping_neg()
    } else {
        limit
    });
    let value = domain.choose((Cond::Ne, &overflow, &zero), &largest, &value)?;
    Ok(Parsed {
        value: domain.low(&value, form.bits)?,
        overflow,
        consumed,
        matched: true,
    })
}

/// Reads a decimal integer of 32 bits from standard input as a value of its
/// own where the engine asks for that, so that no term ties it to its digits.
pub(super) fn scan_token<D: Domain>(
    domain: &mut D,
    text: &[D::Value],
    offset: usize,
    signed: bool,
) -> Result<Option<Parsed<D::Value>>, D::Error> {
    const LONGEST: usize = 11;
    if !domain.replaces_scanned_digits() {
        return Ok(None);
    }
    let overflow = domain.constant(0);
    if text.len() >= LONGEST {
        let one = domain.constant(1);
        let [plus, minus] = b"+-".map(|sign| domain.constant(sign.into()));
        let signed_text = domain.choose((Cond::Eq, &text[0], &minus), &one, &overflow)?;
        let signed_text = domain.choose((Cond::Eq, &text[0], &plus), &one, &signed_text)?;
        if domain.holds(&signed_text, true)? {
            let continues = match text.get(LONGEST) {
                Some(next) => {
                    let digit = domain.within(next, b'0'.into(), b'9'.into())?;
                    domain.holds(&digit, false)?
                }
                None => false,
            };
            if !continues {
                let value = domain.scanned_integer(Token {
                    offset,
                    length: LONGEST,
                    whitespace: 0,
                    sign: None,
                    digits: LONGEST - 1,
                    signed,
                    canonical: true,
                })?;
                return Ok(Some(Parsed {
                    value,
                    overflow,
                    consumed: LONGEST,
                    matched: true,
                }));
            }
        }
    }
    let whitespace = skip_space(domain, text)?;
    let sign = sign(domain, text.get(whitespace))?;
    let start = whitespace + usize::from(sign.is_some());
    let digits = leading_digits(domain, &text[start..], 10)?.len();
    if digits == 0 {
        return Ok(None);
    }
    let value = domain.scanned_integer(Token {
        offset,
        length: start + digits,
        whitespace,
        sign,
        digits,
        signed,
        canonical: false,
    })?;
    Ok(Some(Parsed {
        value,
        overflow,
        consumed: start + digits,
        matched: true,
    }))
}

pub(super) fn skip_space<D: Domain>(domain: &mut D, text: &[D::Value]) -> Result<usize, D::Error> {
    for (position, byte) in text.iter().enumerate() {
        if !domain.is_space(byte)? {
            return Ok(position);
        }
        domain.tick()?;
    }
    Ok(text.len())
}

pub(super) fn sign<D: Domain>(
    domain: &mut D,
    byte: Option<&D::Value>,
) -> Result<Option<u8>, D::Error> {
    if let Some(byte) = byte {
        for sign in *b"-+" {
            if domain.equal(byte, sign.into())? {
                return Ok(Some(sign));
            }
        }
    }
    Ok(None)
}

/// Whether the text starts with a zero and the letter, in either case, and
/// a digit in the base follows or need not.
fn has_prefix<D: Domain>(
    domain: &mut D,
    text: &[D::Value],
    (letter, base): (u8, u64),
    without_digit: bool,
) -> Result<bool, D::Error> {
    let [first, second, rest @ ..] = text else {
        return Ok(false);
    };
    let [one, no, zero, letter] =
        [1, 0, u64::from(b'0'), u64::from(letter)].map(|value| domain.constant(value));
    let second = lower_case(domain, second)?;
    let truth = domain.choose((Cond::Eq, &second, &letter), &one, &no)?;
    let truth = domain.choose((Cond::Eq, first, &zero), &truth, &no)?;
    if !domain.holds(&truth, false)? {
        return Ok(false);
    }
    match rest.first() {
        _ if without_digit => Ok(true),
        Some(byte) => {
            let digit = is_digit(domain, byte, base)?;
            domain.holds(&digit, false)
        }
        None => Ok(false),
    }
}

/// A letter in lower case; no other byte becomes a letter.
fn lower_case<D: Domain>(domain: &mut D, byte: &D::Value) -> Result<D::Value, D::Error> {
    let bit = domain.constant(0x20);
    domain.binary(BinOp::Or, byte, &bit)
}

/// One where the byte is a digit in `base`, otherwise zero.
fn is_digit<D: Domain>(domain: &mut D, byte: &D::Value, base: u64) -> Result<D::Value, D::Error> {
    let zero = u64::from(b'0');
    let decimal = domain.within(byte, zero, zero + base.min(10) - 1)?;
    if base <= 10 {
        return Ok(decimal);
    }
    let first = u64::from(b'a');
    let letter = lower_case(domain, byte)?;
    let letter = domain.within(&letter, first, first + base - 11)?;
    domain.binary(BinOp::Or, &decimal, &letter)
}

pub(super) fn leading_digits<D: Domain>(
    domain: &mut D,
    text: &[D::Value],
    base: u64,
) -> Result<Vec<D::Value>, D::Error> {
    let mut digits = Vec::new();
    for byte in text {
        domain.tick()?;
        let digit = is_digit(domain, byte, base)?;
        if !domain.holds(&digit, digits.is_empty())? {
            break;
        }
        digits.push(byte.clone());
    }
    Ok(digits)
}

/// The number that the digits stand for, and one where it exceeds `limit`,
/// otherwise zero.
pub(super) fn accumulate<D: Domain>(
    domain: &mut D,
    digits: &[D::Value],
    base: u64,
    limit: u64,
) -> Result<(D::Value, D::Value), D::Error> {
    let [mut value, mut overflow] = [0, 0].map(|value| domain.constant(value));
    let [radix, zero, nine, letters] =
        [base, b'0'.into(), b'9'.into(), u64::from(b'a') - 10].map(|value| domain.constant(value));
    let mut largest = Some(0u64);
    for byte in digits {
        let mut digit = domain.binary(BinOp::Sub, byte, &zero)?;
        if base > 10 {
            let letter = lower_case(domain, byte)?;
            let letter = domain.binary(BinOp::Sub, &letter, &letters)?;
            digit = domain.choose((Cond::Ls, byte, &nine), &digit, &letter)?;
        }
        largest = largest
            .and_then(|largest| largest.checked_mul(base))
            .and_then(|largest| largest.checked_add(base - 1));
        if largest.is_none_or(|largest| largest > limit) {
            let exceeds = exceeds(domain, &value, &digit, base, limit)?;
            overflow = domain.binary(BinOp::Or, &overflow, &exceeds)?;
        }
        value = domain.binary(BinOp::Mul, &value, &radix)?;
        value = domain.binary(BinOp::Add, &value, &digit)?;
        if let Some(largest) = largest {
            value = domain.at_most(value, largest)?;
        }
    }
    Ok((value, overflow))
}
