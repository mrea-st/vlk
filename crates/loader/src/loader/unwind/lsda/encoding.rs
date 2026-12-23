/// An unsigned LEB128 value of at most `bits`, up to 64, read a byte at a time from
/// `take`; None when the bytes end first or the value does not fit.
pub(crate) fn uleb(bits: u32, mut take: impl FnMut(u64) -> Option<u64>) -> Option<u64> {
    let mut value = 0;
    for shift in (0..bits).step_by(7) {
        let byte = take(1)?;
        let group = byte & 0x7f;
        if bits - shift < 7 && group >> (bits - shift) != 0 {
            return None;
        }
        value |= group << shift;
        if byte & 0x80 == 0 {
            return Some(value);
        }
    }
    None
}

/// A signed one, sign-extended to 64 bits.
pub(crate) fn sleb(bits: u32, mut take: impl FnMut(u64) -> Option<u64>) -> Option<i64> {
    let mut value = 0i128;
    for shift in (0..bits).step_by(7) {
        let byte = take(1)?;
        value |= i128::from(byte & 0x7f) << shift;
        if byte & 0x80 == 0 {
            if byte & 0x40 != 0 {
                value |= -1 << (shift + 7);
            }
            let unused = 128 - bits;
            return (value << unused >> unused == value).then_some(value as i64);
        }
    }
    None
}

pub(crate) fn encoded(
    encoding: u8,
    place: u64,
    pointer_bytes: u8,
    mut take: impl FnMut(u64) -> Option<u64>,
) -> Option<u64> {
    let value = match encoding & 0x0f {
        0 => take(u64::from(pointer_bytes)),
        1 => uleb(64, &mut take),
        2 => take(2),
        3 => take(4),
        4 | 12 => take(8),
        9 => sleb(64, &mut take).map(|value| value as u64),
        10 => take(2).map(|value| value as i16 as i64 as u64),
        11 => take(4).map(|value| value as i32 as i64 as u64),
        _ => None,
    };
    let value = value?;
    if value == 0 {
        return Some(0);
    }
    match encoding & 0x70 {
        0 => Some(value),
        0x10 if encoding & 0x08 != 0 => place.checked_add_signed(value as i64),
        0x10 => place.checked_add(value),
        _ => None,
    }
}

#[cfg(kani)]
mod proofs;
