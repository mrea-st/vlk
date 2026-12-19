//! The payload of an Image4 file: an `IM4P`, or an `IMG4` that holds one
//! with its manifest, as Apple's firmware and kernel caches come. Both are
//! DER-encoded sequences, and the payload, an octet string, may be
//! compressed with LZSS behind a `complzss` header, or with LZFSE, whose
//! size a sequence after the payload declares.

use vlk_base::error::{Error, Result};

use super::container::Container;

/// A payload is decompressed into memory, so a larger one is refused.
const MAX_PAYLOAD: usize = 1 << 30;

/// The size of the `complzss` header before the compressed bytes.
const LZSS_HEADER: usize = 0x180;

/// The payload of `input`, when it is an Image4 file, with what was done to
/// take it out.
pub(super) fn payload(input: &[u8]) -> Result<Option<(Vec<u8>, Container)>> {
    let Some(im4p) = im4p(input) else {
        return Ok(None);
    };
    let (kind, data, rest) = fields(im4p).ok_or_else(|| malformed("an IM4P without its fields"))?;
    // An octet string after the payload is the key bag of an encrypted one.
    if let Some((0x04, _, _)) = element(rest) {
        return Err(Error::Packed(format!(
            "the IM4P payload \"{kind}\" is encrypted"
        )));
    }
    let (bytes, note) = if data.starts_with(b"complzss") {
        (lzss_payload(data)?, "decompressed from LZSS")
    } else if data.starts_with(b"bvx") {
        (lzfse_payload(data, rest)?, "decompressed from LZFSE")
    } else {
        (data.to_vec(), "stored uncompressed")
    };
    Ok(Some((
        bytes,
        Container {
            format: "im4p",
            member: kind.clone(),
            members: vec![kind],
            notes: vec![format!("the payload was {note}")],
        },
    )))
}

fn malformed(what: &str) -> Error {
    Error::Packed(format!("malformed Image4 file: {what}"))
}

/// The contents of the `IM4P` sequence of `input`: the file itself, or the
/// second element of an `IMG4`.
fn im4p(input: &[u8]) -> Option<&[u8]> {
    let (0x30, contents, _) = element(input)? else {
        return None;
    };
    let (0x16, name, rest) = element(contents)? else {
        return None;
    };
    match name {
        b"IM4P" => Some(contents),
        b"IMG4" => {
            let (0x30, inner, _) = element(rest)? else {
                return None;
            };
            let (0x16, b"IM4P", _) = element(inner)? else {
                return None;
            };
            Some(inner)
        }
        _ => None,
    }
}

/// The type, the payload and what follows them in an `IM4P` sequence's
/// contents: its name, a type of four characters, a description and the
/// payload.
fn fields(contents: &[u8]) -> Option<(String, &[u8], &[u8])> {
    let (_, _, rest) = element(contents)?;
    let (0x16, kind, rest) = element(rest)? else {
        return None;
    };
    let (0x16, _, rest) = element(rest)? else {
        return None;
    };
    let (0x04, data, rest) = element(rest)? else {
        return None;
    };
    Some((String::from_utf8_lossy(kind).into_owned(), data, rest))
}

/// The first DER element of `bytes`: its tag, its contents and the bytes
/// after it.
fn element(bytes: &[u8]) -> Option<(u8, &[u8], &[u8])> {
    let (&tag, rest) = bytes.split_first()?;
    let (&first, mut rest) = rest.split_first()?;
    let length = if first & 0x80 == 0 {
        usize::from(first)
    } else {
        let count = usize::from(first & 0x7f);
        if count == 0 || count > std::mem::size_of::<usize>() {
            return None;
        }
        let (digits, after) = rest.split_at_checked(count)?;
        rest = after;
        digits
            .iter()
            .fold(0usize, |length, &digit| length << 8 | usize::from(digit))
    };
    let (contents, after) = rest.split_at_checked(length)?;
    Some((tag, contents, after))
}

/// The bytes a `complzss` payload holds: its header gives their size and
/// Adler-32 checksum, and the compressed bytes follow it.
fn lzss_payload(data: &[u8]) -> Result<Vec<u8>> {
    let header = data
        .get(..LZSS_HEADER)
        .ok_or_else(|| malformed("an LZSS header cut short"))?;
    let word = |at: usize| u32::from_be_bytes(header[at..at + 4].try_into().expect("4"));
    let (checksum, size, compressed) = (word(8), word(12) as usize, word(16) as usize);
    if size > MAX_PAYLOAD {
        return Err(Error::Packed(format!(
            "the IM4P payload of {size} bytes is too large"
        )));
    }
    let source = data
        .get(LZSS_HEADER..LZSS_HEADER.saturating_add(compressed))
        .ok_or_else(|| malformed("LZSS data cut short"))?;
    let bytes = lzss(source, size);
    if bytes.len() != size {
        return Err(malformed("LZSS data that ends before its size"));
    }
    if adler32(&bytes) != checksum {
        return Err(malformed("LZSS data whose checksum does not match"));
    }
    Ok(bytes)
}

/// The bytes an LZFSE payload holds, as many as the compression sequence
/// after it declares: the algorithm, one for LZFSE, and the size.
fn lzfse_payload(data: &[u8], rest: &[u8]) -> Result<Vec<u8>> {
    let (0x30, info, _) = element(rest).ok_or_else(|| malformed("LZFSE data without its size"))?
    else {
        return Err(malformed("LZFSE data without its size"));
    };
    let (algorithm, info) = integer(info).ok_or_else(|| malformed("an LZFSE algorithm"))?;
    let (size, _) = integer(info).ok_or_else(|| malformed("an LZFSE size"))?;
    if algorithm != 1 {
        return Err(Error::Packed(format!(
            "the IM4P payload is compressed with algorithm {algorithm}, which is not supported"
        )));
    }
    if size > MAX_PAYLOAD {
        return Err(Error::Packed(format!(
            "the IM4P payload of {size} bytes is too large"
        )));
    }
    let mut bytes = vec![0; size];
    let produced = ferrosys_lzfse::decompress_lzfse(data, &mut bytes)
        .map_err(|error| malformed(&format!("LZFSE data: {error}")))?;
    if produced != size {
        return Err(malformed("LZFSE data that ends before its size"));
    }
    Ok(bytes)
}

/// The first DER element of `bytes` as a non-negative integer, and the
/// bytes after it.
fn integer(bytes: &[u8]) -> Option<(usize, &[u8])> {
    let (0x02, digits, rest) = element(bytes)? else {
        return None;
    };
    if digits.first().is_none_or(|first| first & 0x80 != 0) {
        return None;
    }
    let value = digits.iter().try_fold(0usize, |value, &digit| {
        value.checked_mul(0x100)?.checked_add(usize::from(digit))
    })?;
    Some((value, rest))
}

/// Decodes the LZSS of `source`, up to `size` bytes: each bit of a flag
/// byte, lowest first, says whether a literal byte or a reference follows.
/// A reference of two bytes holds a position in a window of 4096 bytes in
/// twelve bits and a length less three in four.
fn lzss(source: &[u8], size: usize) -> Vec<u8> {
    const WINDOW: usize = 4096;
    const LONGEST: usize = 18;
    let mut window = [b' '; WINDOW];
    let mut at = WINDOW - LONGEST;
    let mut out = Vec::with_capacity(size);
    let mut bytes = source.iter().copied();
    'decode: while out.len() < size {
        let Some(flags) = bytes.next() else {
            break;
        };
        for bit in 0..8 {
            let (position, length) = if flags >> bit & 1 == 1 {
                let Some(byte) = bytes.next() else {
                    break 'decode;
                };
                window[at] = byte;
                (at, 1)
            } else {
                let (Some(low), Some(high)) = (bytes.next(), bytes.next()) else {
                    break 'decode;
                };
                (
                    usize::from(low) | usize::from(high & 0xf0) << 4,
                    usize::from(high & 0x0f) + 3,
                )
            };
            for offset in 0..length {
                if out.len() >= size {
                    break 'decode;
                }
                let byte = window[(position + offset) % WINDOW];
                out.push(byte);
                window[at] = byte;
                at = (at + 1) % WINDOW;
            }
        }
    }
    out
}

fn adler32(bytes: &[u8]) -> u32 {
    const MODULUS: u32 = 65521;
    let (mut low, mut high) = (1u32, 0u32);
    // 5552 bytes is the most that cannot overflow the sums before reducing.
    for chunk in bytes.chunks(5552) {
        for &byte in chunk {
            low += u32::from(byte);
            high += low;
        }
        low %= MODULUS;
        high %= MODULUS;
    }
    high << 16 | low
}

#[cfg(test)]
mod tests;
