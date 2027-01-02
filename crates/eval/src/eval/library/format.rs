use super::arguments::Arguments;
use super::floats;
use super::strings::string;
use crate::emulation::HEAP_SIZE;
use crate::eval::domain::{Domain, digits};
use vlk_base::target::Format;
use vlk_ir::ir::{BinOp, Cond};
use vlk_loader::loader::Image;

/// A field width or precision a conversion specification gives, or takes
/// from the next argument (`*`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Count {
    Given(usize),
    Argument,
}

/// A `printf` conversion specification: flags, field width, precision,
/// length modifier and conversion character.
#[derive(Debug, Default, PartialEq, Eq)]
struct Spec {
    left: bool,
    plus: bool,
    space: bool,
    alternate: bool,
    zero: bool,
    width: Option<Count>,
    precision: Option<Count>,
    length: Vec<u8>,
    conversion: u8,
}

fn number(format: &[u8], position: &mut usize) -> Result<usize, &'static str> {
    let mut value = 0usize;
    while let Some(byte @ b'0'..=b'9') = format.get(*position) {
        let Some(next) = value
            .checked_mul(10)
            .and_then(|value| value.checked_add((byte - b'0') as usize))
            .filter(|value| *value <= HEAP_SIZE as usize)
        else {
            return Err("format width or precision exceeds 16 MiB");
        };
        value = next;
        *position += 1;
    }
    Ok(value)
}

fn count(format: &[u8], position: &mut usize) -> Result<Count, &'static str> {
    if format.get(*position) == Some(&b'*') {
        *position += 1;
        return Ok(Count::Argument);
    }
    number(format, position).map(Count::Given)
}

/// Reads the conversion specification that starts after a `%` at
/// `position`, up to and including its conversion character.
fn spec(format: &[u8], position: &mut usize) -> Result<Spec, &'static str> {
    let mut spec = Spec::default();
    loop {
        match format.get(*position) {
            Some(b'-') => spec.left = true,
            Some(b'+') => spec.plus = true,
            Some(b' ') => spec.space = true,
            Some(b'#') => spec.alternate = true,
            Some(b'0') => spec.zero = true,
            _ => break,
        }
        *position += 1;
    }
    if matches!(format.get(*position), Some(b'1'..=b'9' | b'*')) {
        spec.width = Some(count(format, position)?);
    }
    if format.get(*position) == Some(&b'.') {
        *position += 1;
        spec.precision = Some(count(format, position)?);
    }
    while let Some(byte @ (b'h' | b'l' | b'z' | b't' | b'j' | b'L')) = format.get(*position) {
        spec.length.push(*byte);
        *position += 1;
    }
    let Some(&conversion) = format.get(*position) else {
        return Err("unsupported format specifier: trailing %");
    };
    *position += 1;
    spec.conversion = conversion;
    Ok(spec)
}

/// The bytes of the integer a length modifier names; `long` is 32 bits on
/// Windows.
pub(super) fn integer_width(image: &Image, length: &[u8]) -> Result<u8, String> {
    match length {
        b"hh" => Ok(1),
        b"h" => Ok(2),
        b"" => Ok(4),
        b"l" => Ok(vlk_arch::arch::DataModel::of(image.isa, image.format).long),
        b"ll" | b"j" => Ok(8),
        b"z" | b"t" => Ok(vlk_arch::arch::pointer_bytes(image.isa)),
        _ => Err(format!(
            "unsupported format length {}",
            String::from_utf8_lossy(length)
        )),
    }
}

/// A specification with its counts taken.
struct Layout {
    left: bool,
    zero: bool,
    width: usize,
    precision: Option<usize>,
}

impl Layout {
    fn take<D: Domain>(
        domain: &mut D,
        arguments: &mut Arguments,
        spec: &Spec,
    ) -> Result<Self, D::Error> {
        let mut count = |count: Option<Count>| match count {
            Some(Count::Given(count)) => Ok(Some(count as i64)),
            Some(Count::Argument) => {
                let value = arguments.number(domain, 4)?;
                Ok(Some(i64::from(value as i32)))
            }
            None => Ok(None),
        };
        let width = count(spec.width)?.unwrap_or(0);
        let precision = count(spec.precision)?.filter(|precision| *precision >= 0);
        if width.unsigned_abs().max(precision.unwrap_or(0) as u64) > HEAP_SIZE {
            return Err(domain.error("format width or precision exceeds 16 MiB"));
        }
        Ok(Self {
            left: spec.left || width < 0,
            zero: spec.zero,
            width: width.unsigned_abs() as usize,
            precision: precision.map(|precision| precision as usize),
        })
    }
}

/// The text that `printf` writes for `format`.
pub(super) fn format<D: Domain>(
    domain: &mut D,
    format: &[u8],
    arguments: &mut Arguments,
) -> Result<Vec<D::Value>, D::Error> {
    let mut output = Vec::new();
    let mut position = 0;
    while let Some(&byte) = format.get(position) {
        domain.tick()?;
        let start = position;
        position += 1;
        if byte != b'%' || format.get(position) == Some(&b'%') {
            position += usize::from(byte == b'%');
            output.push(domain.constant(byte.into()));
            continue;
        }
        let spec = spec(format, &mut position).map_err(|message| domain.error(message))?;
        let layout = Layout::take(domain, arguments, &spec)?;
        let text = match spec.conversion {
            b's' if spec.length.is_empty() => {
                let start = arguments.pointer(domain)?;
                let limit = layout.precision.map(|precision| precision as u64);
                let text = string(domain, start, limit)?;
                pad(domain, layout, Vec::new(), text, false)
            }
            b'c' if spec.length.is_empty() => {
                let value = arguments.next(domain, 4)?;
                let byte = domain.low(&value, 8)?;
                pad(domain, layout, Vec::new(), vec![byte], false)
            }
            b'p' if spec.length.is_empty() => {
                let value = arguments.pointer(domain)?;
                pointer(domain, layout, value)?
            }
            b'f' | b'F' | b'e' | b'E' | b'g' | b'G' if matches!(&*spec.length, b"" | b"l") => {
                let value = f64::from_bits(arguments.double(domain)?);
                fraction(domain, &spec, layout, value)
            }
            b'd' | b'i' | b'u' | b'x' | b'X' | b'o' => integer(domain, arguments, &spec, layout)?,
            _ => {
                return Err(domain.error(&format!(
                    "unsupported format specifier {}",
                    String::from_utf8_lossy(&format[start..position])
                )));
            }
        };
        if output.len() + text.len() > HEAP_SIZE as usize {
            return Err(domain.error("formatted output exceeds 16 MiB"));
        }
        output.extend(text);
    }
    Ok(output)
}

fn pointer<D: Domain>(
    domain: &mut D,
    mut layout: Layout,
    value: u64,
) -> Result<Vec<D::Value>, D::Error> {
    let literal = |text: &str| -> Vec<D::Value> {
        text.bytes()
            .map(|byte| domain.constant(byte.into()))
            .collect()
    };
    let format = domain.image().format;
    if value == 0 && format == Format::Elf {
        let text = literal("(nil)");
        layout.zero = false;
        return Ok(pad(domain, layout, Vec::new(), text, false));
    }
    let windows = format == Format::Pe;
    let prefix = literal(if windows { "" } else { "0x" });
    let width = 2 * usize::from(vlk_arch::arch::pointer_bytes(domain.image().isa));
    let value = domain.constant(value);
    let mut digits = digits(domain, &value, 16, windows)?;
    if windows {
        let missing = width.saturating_sub(digits.len());
        digits.splice(
            0..0,
            std::iter::repeat_n(domain.constant(b'0'.into()), missing),
        );
    }
    Ok(pad(domain, layout, prefix, digits, true))
}

fn integer<D: Domain>(
    domain: &mut D,
    arguments: &mut Arguments,
    spec: &Spec,
    layout: Layout,
) -> Result<Vec<D::Value>, D::Error> {
    let width =
        integer_width(domain.image(), &spec.length).map_err(|message| domain.error(&message))?;
    let bits = u32::from(width) * 8;
    let value = arguments.next(domain, width.max(4))?;
    let mut value = domain.low(&value, bits)?;
    let mut prefix = Vec::new();
    if matches!(spec.conversion, b'd' | b'i') {
        let sign = domain.constant(1 << (bits - 1));
        let sign = if domain.decide((Cond::Cs, &value, &sign), false)? {
            let zero = domain.constant(0);
            let magnitude = domain.binary(BinOp::Sub, &zero, &value)?;
            value = domain.low(&magnitude, bits)?;
            Some(b'-')
        } else if spec.plus {
            Some(b'+')
        } else {
            spec.space.then_some(b' ')
        };
        prefix.extend(sign.map(|sign| domain.constant(sign.into())));
    }
    let base = match spec.conversion {
        b'x' | b'X' => 16,
        b'o' => 8,
        _ => 10,
    };
    let zero = (spec.alternate || layout.precision == Some(0)) && domain.equal(&value, 0)?;
    let mut text = if zero && layout.precision == Some(0) {
        Vec::new()
    } else {
        digits(domain, &value, base, spec.conversion == b'X')?
    };
    if spec.alternate {
        let digit = domain.constant(b'0'.into());
        match base {
            16 if !zero => prefix.extend([digit, domain.constant(spec.conversion.into())]),
            8 if (!zero || text.is_empty()) && layout.precision.unwrap_or(0) <= text.len() => {
                text.insert(0, digit);
            }
            _ => {}
        }
    }
    Ok(pad(domain, layout, prefix, text, true))
}

fn fraction<D: Domain>(domain: &D, spec: &Spec, mut layout: Layout, value: f64) -> Vec<D::Value> {
    let precision = layout.precision.take().unwrap_or(6);
    let conversion = spec.conversion.to_ascii_lowercase();
    let mut text = if value.is_finite() {
        floats::text(value.abs(), conversion, precision, spec.alternate)
    } else {
        layout.zero = false;
        (if value.is_nan() { "nan" } else { "inf" }).to_owned()
    };
    if spec.conversion.is_ascii_uppercase() {
        text.make_ascii_uppercase();
    }
    let constant = |byte: u8| domain.constant(byte.into());
    let sign = if value.is_sign_negative() {
        Some(b'-')
    } else if spec.plus {
        Some(b'+')
    } else {
        spec.space.then_some(b' ')
    };
    let prefix = sign.map(constant).into_iter().collect();
    pad(
        domain,
        layout,
        prefix,
        text.bytes().map(constant).collect(),
        true,
    )
}

/// Brings the text of a conversion to its precision and width.
fn pad<D: Domain>(
    domain: &D,
    layout: Layout,
    prefix: Vec<D::Value>,
    text: Vec<D::Value>,
    number: bool,
) -> Vec<D::Value> {
    let (space, zero) = (domain.constant(b' '.into()), domain.constant(b'0'.into()));
    let mut zeros = match layout.precision {
        Some(precision) if number => precision.saturating_sub(text.len()),
        _ => 0,
    };
    let mut spaces = layout
        .width
        .saturating_sub(prefix.len() + zeros + text.len());
    if number && layout.zero && !layout.left && layout.precision.is_none() {
        zeros = std::mem::take(&mut spaces);
    }
    let mut output = Vec::new();
    if !layout.left {
        output.resize(spaces, space.clone());
    }
    output.extend(prefix);
    output.resize(output.len() + zeros, zero);
    output.extend(text);
    if layout.left {
        output.resize(output.len() + spaces, space);
    }
    output
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_specification_reads_flags_counts_length_and_conversion() {
        let read = |format: &str| {
            let mut position = 1;
            let parsed = spec(format.as_bytes(), &mut position);
            (parsed, position)
        };
        assert_eq!(
            read("%-08.3lld!"),
            (
                Ok(Spec {
                    left: true,
                    zero: true,
                    width: Some(Count::Given(8)),
                    precision: Some(Count::Given(3)),
                    length: b"ll".to_vec(),
                    conversion: b'd',
                    ..Spec::default()
                }),
                9
            )
        );
        let (Ok(star), _) = read("%*.*x") else {
            panic!("a specification");
        };
        assert_eq!(
            (star.width, star.precision),
            (Some(Count::Argument), Some(Count::Argument))
        );
        assert_eq!(
            read("%.").0,
            Err("unsupported format specifier: trailing %")
        );
        let mut image = Image::from_code(vlk_base::target::Isa::X86_64, 0, Vec::new());
        image.format = vlk_base::target::Format::Pe;
        assert_eq!(integer_width(&image, b"l"), Ok(4));
        image.format = vlk_base::target::Format::Elf;
        assert_eq!(integer_width(&image, b"l"), Ok(8));
        assert!(integer_width(&image, b"L").is_err());
    }
}
