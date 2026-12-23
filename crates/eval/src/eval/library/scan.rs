use super::arguments::Arguments;
use super::format::integer_width;
use super::integers::{Form, parse, scan_token, skip_space};
use crate::emulation::HEAP_SIZE;
use crate::eval::domain::Domain;

/// What `scanf` reads.
pub(super) struct Input<V> {
    pub(super) text: Vec<V>,
    /// Whether it is standard input.
    pub(super) standard: bool,
    /// Whether `%i` reads the prefix `0b`.
    pub(super) binary: bool,
}

/// Stores what `scanf` reads from `input` for `format`. Returns the
/// function's result and how much of the input it takes.
pub(super) fn scan<D: Domain>(
    domain: &mut D,
    format: &[u8],
    source: &Input<D::Value>,
    arguments: &mut Arguments,
) -> Result<(u64, usize), D::Error> {
    let input = &source.text;
    let mut position = 0;
    let mut consumed = 0;
    let mut assignments = 0;
    let mut converted = false;
    while let Some(&byte) = format.get(position) {
        domain.tick()?;
        let start = position;
        position += 1;
        if matches!(byte, b'\t'..=b'\r' | b' ') {
            consumed += skip_space(domain, &input[consumed..])?;
            continue;
        }
        if byte != b'%' || format.get(position) == Some(&b'%') {
            position += usize::from(byte == b'%');
            let Some(next) = input.get(consumed) else {
                return Ok((ended(converted, assignments), consumed));
            };
            if !domain.equal(next, byte.into())? {
                break;
            }
            consumed += 1;
            continue;
        }
        let suppress = format.get(position) == Some(&b'*');
        position += usize::from(suppress);
        let mut width = 0;
        while let Some(digit @ b'0'..=b'9') = format.get(position) {
            width = width * 10 + usize::from(digit - b'0');
            if width > HEAP_SIZE as usize {
                return Err(domain.error("scanf width exceeds 16 MiB"));
            }
            position += 1;
        }
        let length_start = position;
        while matches!(
            format.get(position),
            Some(b'h' | b'l' | b'z' | b't' | b'j' | b'L')
        ) {
            position += 1;
        }
        let length = &format[length_start..position];
        let conversion = format.get(position).copied().unwrap_or_default();
        position += 1;
        let text = matches!(conversion, b'c' | b's');
        if !matches!(conversion, b'd' | b'i' | b'u' | b'x' | b'X' | b'o') && !text
            || text && !length.is_empty()
        {
            let end = position.min(format.len());
            return Err(domain.error(&format!(
                "unsupported scanf specifier {}",
                String::from_utf8_lossy(&format[start..end])
            )));
        }
        if conversion != b'c' {
            consumed += skip_space(domain, &input[consumed..])?;
        }
        let rest = &input[consumed..];
        if rest.is_empty() {
            return Ok((ended(converted, assignments), consumed));
        }
        let field = match (width, conversion) {
            (0, b'c') => &rest[..1],
            (0, _) => rest,
            _ => &rest[..width.min(rest.len())],
        };
        if text {
            let mut bytes = Vec::new();
            for byte in field {
                if conversion == b's' && domain.is_space(byte)? {
                    break;
                }
                domain.tick()?;
                bytes.push(byte.clone());
            }
            consumed += bytes.len();
            if conversion == b's' {
                bytes.push(domain.constant(0));
            }
            if !suppress {
                let destination = arguments.pointer(domain)?;
                domain.write(destination, &bytes)?;
            }
        } else {
            let token = if source.standard
                && !suppress
                && width == 0
                && length.is_empty()
                && matches!(conversion, b'd' | b'u')
            {
                scan_token(domain, field, consumed, conversion == b'd')?
            } else {
                None
            };
            let parsed = match token {
                Some(parsed) => parsed,
                None => {
                    let base = match conversion {
                        b'x' | b'X' => 16,
                        b'o' => 8,
                        b'i' => 0,
                        _ => 10,
                    };
                    let form = Form {
                        base,
                        bits: 64,
                        signed: false,
                        scan: true,
                        binary: source.binary,
                    };
                    parse(domain, field, form)?
                }
            };
            consumed += parsed.consumed;
            if !parsed.matched {
                break;
            }
            if domain.holds(&parsed.overflow, false)? {
                return Err(domain.error("scanf integer exceeds 64 bits"));
            }
            if !suppress {
                let width = integer_width(domain.image(), length)
                    .map_err(|message| domain.error(&message))?;
                let destination = arguments.pointer(domain)?;
                domain.store(destination, &parsed.value, width)?;
            }
        }
        converted = true;
        assignments += u64::from(!suppress);
    }
    Ok((assignments, consumed))
}

/// The result where the input ends before a conversion.
fn ended(converted: bool, assignments: u64) -> u64 {
    if converted {
        assignments
    } else {
        u64::from(u32::MAX)
    }
}
