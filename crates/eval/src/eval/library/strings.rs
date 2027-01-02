use super::integers::width_bits;
use super::{Hook, Width};
use crate::eval::domain::Domain;
use vlk_ir::ir::{BinOp, Cond};

pub(super) fn call<D: Domain>(domain: &mut D, hook: Hook) -> Result<Option<D::Value>, D::Error> {
    let result = match hook {
        Hook::Upper | Hook::Lower => {
            let value = domain.parameter(0, 32)?;
            return change_case(domain, &value, matches!(hook, Hook::Upper)).map(Some);
        }
        Hook::Class(ranges) => {
            let value = domain.parameter(0, 32)?;
            return class(domain, &value, ranges).map(Some);
        }
        Hook::Absolute(width) => return absolute(domain, width).map(Some),
        Hook::MemorySearch | Hook::FindByteReverse => {
            let start = domain.argument(0)?;
            let count = size(domain, start, 2)?;
            return find(domain, Some(count), matches!(hook, Hook::FindByteReverse)).map(Some);
        }
        Hook::CharacterOrEnd => {
            let found = find(domain, None, false)?;
            let zero = domain.constant(0);
            if domain.decide((Cond::Ne, &found, &zero), true)? {
                return Ok(Some(found));
            }
            let start = domain.argument(0)?;
            start + string(domain, start, None)?.len() as u64
        }
        Hook::Fit { append } => fit(domain, append)?,
        Hook::Separate => separate(domain)?,
        Hook::Token { kept } => token(domain, kept)?,
        Hook::Clear => {
            let destination = domain.argument(0)?;
            let count = size(domain, destination, 1)?;
            fill(domain, destination, domain.constant(0), count)?
        }
        Hook::CopyEnd => {
            let count = domain.argument(2)?;
            copy(domain, false)?.wrapping_add(count)
        }
        Hook::Character | Hook::ReverseCharacter => {
            return find(domain, None, matches!(hook, Hook::ReverseCharacter)).map(Some);
        }
        Hook::FindSubstring => return find_substring(domain).map(Some),
        Hook::Compare
        | Hook::CompareN
        | Hook::MemoryCompare
        | Hook::CompareCase
        | Hook::CompareCaseN => return compare(domain, hook).map(Some),
        Hook::Set => set(domain)?,
        Hook::Copy | Hook::Move => copy(domain, matches!(hook, Hook::Move))?,
        Hook::Length => {
            let start = domain.argument(0)?;
            string(domain, start, None)?.len() as u64
        }
        Hook::LengthN => {
            let start = domain.argument(0)?;
            let limit = size(domain, start, 1)?;
            string(domain, start, Some(limit))?.len() as u64
        }
        Hook::Span { within } => {
            let (start, set) = (domain.argument(0)?, domain.argument(1)?);
            span(domain, start, set, within)?.0
        }
        Hook::FindAny => {
            let (start, set) = (domain.argument(0)?, domain.argument(1)?);
            match span(domain, start, set, false)? {
                (_, true) => 0,
                (length, false) => start + length,
            }
        }
        Hook::StringCopy | Hook::StringCopyEnd => {
            let destination = domain.argument(0)?;
            let source = domain.argument(1)?;
            let text = string(domain, source, None)?;
            let end = write_string(domain, destination, text)?;
            if matches!(hook, Hook::StringCopyEnd) {
                end
            } else {
                destination
            }
        }
        Hook::StringCopyN => {
            let destination = domain.argument(0)?;
            let source = domain.argument(1)?;
            let limit = size(domain, destination, 2)?;
            let mut text = string(domain, source, Some(limit))?;
            text.resize(limit as usize, domain.constant(0));
            domain.write(destination, &text)?;
            destination
        }
        Hook::Append | Hook::AppendN => {
            let destination = domain.argument(0)?;
            let source = domain.argument(1)?;
            let limit = match hook {
                Hook::AppendN => Some(domain.argument(2)?),
                _ => None,
            };
            let length = string(domain, destination, None)?.len();
            let text = string(domain, source, limit)?;
            let end = offset(domain, destination, length as u64)?;
            write_string(domain, end, text)?;
            destination
        }
        Hook::Duplicate | Hook::DuplicateN => {
            let source = domain.argument(0)?;
            let limit = match hook {
                Hook::DuplicateN => Some(domain.argument(1)?),
                _ => None,
            };
            let text = string(domain, source, limit)?;
            let copy = domain.request(text.len() as u64 + 1, 0)?;
            if copy != 0 {
                write_string(domain, copy, text)?;
            }
            copy
        }
        _ => return Ok(None),
    };
    Ok(Some(domain.constant(result)))
}

fn offset<D: Domain>(domain: &D, base: u64, offset: u64) -> Result<u64, D::Error> {
    base.checked_add(offset)
        .ok_or_else(|| domain.error("string address overflows"))
}

/// A parameter that counts the bytes at `address` that the function touches.
fn size<D: Domain>(domain: &mut D, address: u64, index: usize) -> Result<u64, D::Error> {
    let size = domain.argument(index)?;
    check_size(domain, address, Some(size))
}

/// The size, unless it is more than a model handles.
pub(super) fn check_size<D: Domain>(
    domain: &D,
    address: u64,
    size: Option<u64>,
) -> Result<u64, D::Error> {
    let largest = domain.largest();
    size.filter(|size| *size <= largest).ok_or_else(|| {
        let limit = if largest < 1 << 20 {
            format!("{} KiB", largest >> 10)
        } else {
            format!("{} MiB", largest >> 20)
        };
        domain.error(&format!(
            "memory operation at 0x{address:x} exceeds {limit}"
        ))
    })
}

fn byte<D: Domain>(domain: &mut D, base: u64, index: u64) -> Result<D::Value, D::Error> {
    let address = offset(domain, base, index)?;
    Ok(domain.read(address, 1)?.remove(0))
}

/// The string at `start` without its terminator; with a `limit`, at most
/// that many bytes of it.
pub(in crate::eval) fn string<D: Domain>(
    domain: &mut D,
    start: u64,
    limit: Option<u64>,
) -> Result<Vec<D::Value>, D::Error> {
    let bound = domain.bound() as u64;
    let mut text = Vec::new();
    for index in 0..limit.unwrap_or(bound).min(bound) {
        let byte = byte(domain, start, index)?;
        if domain.equal(&byte, 0)? {
            return Ok(text);
        }
        text.push(byte);
    }
    if limit.is_none_or(|limit| limit > bound) {
        return Err(domain.error("string exceeds the model bound"));
    }
    Ok(text)
}

/// Writes the text and its terminator, and returns the terminator's address.
fn write_string<D: Domain>(
    domain: &mut D,
    destination: u64,
    mut text: Vec<D::Value>,
) -> Result<u64, D::Error> {
    let end = offset(domain, destination, text.len() as u64)?;
    text.push(domain.constant(0));
    domain.write(destination, &text)?;
    Ok(end)
}

fn change_case<D: Domain>(
    domain: &mut D,
    value: &D::Value,
    upper: bool,
) -> Result<D::Value, D::Error> {
    let first = u64::from(if upper { b'a' } else { b'A' });
    let letter = domain.within(value, first, first + 25)?;
    let (zero, difference) = (domain.constant(0), domain.constant(0x20));
    let changed = domain.binary(BinOp::Xor, value, &difference)?;
    domain.choose((Cond::Ne, &letter, &zero), &changed, value)
}

/// Whether the value lies in one of the ranges, as a truth value of C.
fn class<D: Domain>(
    domain: &mut D,
    value: &D::Value,
    ranges: &[(u8, u8)],
) -> Result<D::Value, D::Error> {
    let mut member = domain.constant(0);
    for &(low, high) in ranges {
        let inside = domain.within(value, low.into(), high.into())?;
        member = domain.binary(BinOp::Or, &member, &inside)?;
    }
    Ok(member)
}

fn absolute<D: Domain>(domain: &mut D, width: Width) -> Result<D::Value, D::Error> {
    let bits = width_bits(domain, width);
    let value = domain.parameter(0, bits)?;
    let (zero, sign) = (domain.constant(0), domain.constant(1 << (bits - 1)));
    let negated = domain.binary(BinOp::Sub, &zero, &value)?;
    let negated = domain.low(&negated, bits)?;
    domain.choose((Cond::Cs, &value, &sign), &negated, &value)
}

/// The address of the first or `last` byte that equals the second argument,
/// among `count` bytes or in a string with its terminator; zero without one.
fn find<D: Domain>(domain: &mut D, count: Option<u64>, last: bool) -> Result<D::Value, D::Error> {
    let start = domain.argument(0)?;
    let wanted = domain.parameter(1, 8)?;
    let (one, zero) = (domain.constant(1), domain.constant(0));
    let mut matches = Vec::new();
    let mut ended = false;
    for index in 0..count.unwrap_or(domain.bound() as u64) {
        let byte = byte(domain, start, index)?;
        let equal = domain.choose((Cond::Eq, &byte, &wanted), &one, &zero)?;
        let known = domain.known(&equal);
        if known != Some(0) {
            matches.push((offset(domain, start, index)?, equal));
        }
        if (known == Some(1) && !last) || (count.is_none() && domain.equal(&byte, 0)?) {
            ended = true;
            break;
        }
    }
    if count.is_none() && !ended {
        return Err(domain.error("string exceeds the model bound"));
    }
    if !last {
        matches.reverse();
    }
    select(domain, matches)
}

/// The address of the last pair whose truth value is not zero, or zero.
fn select<D: Domain>(domain: &mut D, matches: Vec<(u64, D::Value)>) -> Result<D::Value, D::Error> {
    let zero = domain.constant(0);
    let mut result = zero.clone();
    for (address, truth) in matches {
        let address = domain.constant(address);
        result = domain.choose((Cond::Ne, &truth, &zero), &address, &result)?;
    }
    Ok(result)
}

fn find_substring<D: Domain>(domain: &mut D) -> Result<D::Value, D::Error> {
    let start = domain.argument(0)?;
    let needle = domain.argument(1)?;
    let needle = string(domain, needle, None)?;
    if needle.is_empty() {
        return Ok(domain.constant(start));
    }
    let text = string(domain, start, None)?;
    let mut matches = Vec::new();
    for (index, window) in text.windows(needle.len()).enumerate() {
        let equal = equal(domain, window, &needle)?;
        let known = domain.known(&equal);
        if known != Some(0) {
            matches.push((start + index as u64, equal));
        }
        if known == Some(1) {
            break;
        }
    }
    matches.reverse();
    select(domain, matches)
}

/// One where two texts of the same length are equal, otherwise zero.
fn equal<D: Domain>(
    domain: &mut D,
    left: &[D::Value],
    right: &[D::Value],
) -> Result<D::Value, D::Error> {
    let zero = domain.constant(0);
    let mut equal = domain.constant(1);
    for (left, right) in left.iter().zip(right) {
        domain.tick()?;
        equal = domain.choose((Cond::Eq, left, right), &equal, &zero)?;
        if domain.known(&equal) == Some(0) {
            break;
        }
    }
    Ok(equal)
}

fn compare<D: Domain>(domain: &mut D, hook: Hook) -> Result<D::Value, D::Error> {
    let left = domain.argument(0)?;
    let right = domain.argument(1)?;
    let limit = match hook {
        Hook::Compare | Hook::CompareCase => None,
        Hook::MemoryCompare => Some(size(domain, left, 2)?),
        _ => Some(domain.argument(2)?),
    };
    let ignore_case = matches!(hook, Hook::CompareCase | Hook::CompareCaseN);
    let bound = domain.largest();
    for index in 0..limit.unwrap_or(bound).min(bound) {
        let mut a = byte(domain, left, index)?;
        let mut b = byte(domain, right, index)?;
        if ignore_case {
            a = change_case(domain, &a, false)?;
            b = change_case(domain, &b, false)?;
        }
        if domain.decide((Cond::Ne, &a, &b), false)? {
            let difference = domain.binary(BinOp::Sub, &a, &b)?;
            return domain.low(&difference, 32);
        }
        if !matches!(hook, Hook::MemoryCompare) && domain.equal(&a, 0)? {
            return Ok(domain.constant(0));
        }
    }
    if limit.is_none_or(|limit| limit > bound) {
        return Err(domain.error("string exceeds the model bound"));
    }
    Ok(domain.constant(0))
}

fn set<D: Domain>(domain: &mut D) -> Result<u64, D::Error> {
    let destination = domain.argument(0)?;
    let value = domain.parameter(1, 8)?;
    let count = size(domain, destination, 2)?;
    fill(domain, destination, value, count)
}

fn fill<D: Domain>(
    domain: &mut D,
    destination: u64,
    value: D::Value,
    count: u64,
) -> Result<u64, D::Error> {
    for _ in 0..count {
        domain.tick()?;
    }
    domain.write(destination, &vec![value; count as usize])?;
    Ok(destination)
}

/// Writes as much of a string as the destination has room for, with a terminator. Returns the
/// length that the whole would have.
fn fit<D: Domain>(domain: &mut D, append: bool) -> Result<u64, D::Error> {
    let destination = domain.argument(0)?;
    let source = domain.argument(1)?;
    let size = domain.argument(2)?;
    let mut text = string(domain, source, None)?;
    let held = if append {
        string(domain, destination, Some(size))?.len() as u64
    } else {
        0
    };
    let length = held + text.len() as u64;
    if held < size {
        text.truncate((size - held - 1).min(text.len() as u64) as usize);
        let end = offset(domain, destination, held)?;
        write_string(domain, end, text)?;
    }
    Ok(length)
}

/// Ends the part that begins at `start` at the next separator. Returns where the next one
/// begins, or zero.
fn cut<D: Domain>(domain: &mut D, start: u64, set: u64) -> Result<u64, D::Error> {
    let (length, whole) = span(domain, start, set, false)?;
    if whole {
        return Ok(0);
    }
    let end = start + length;
    domain.store(end, &domain.constant(0), 1)?;
    Ok(end + 1)
}

fn separate<D: Domain>(domain: &mut D) -> Result<u64, D::Error> {
    let place = domain.argument(0)?;
    let set = domain.argument(1)?;
    let start = domain.word(place)?;
    if start != 0 {
        let next = cut(domain, start, set)?;
        domain.store_word(place, next)?;
    }
    Ok(start)
}

fn token<D: Domain>(domain: &mut D, kept: bool) -> Result<u64, D::Error> {
    let set = domain.argument(1)?;
    let place = if kept {
        Some(domain.argument(2)?)
    } else {
        None
    };
    let mut start = domain.argument(0)?;
    if start == 0 {
        start = match place {
            Some(place) => domain.word(place)?,
            None => domain.process().token,
        };
    }
    let (mut found, mut next) = (0, 0);
    if start != 0 {
        let (skipped, whole) = span(domain, start, set, true)?;
        if !whole {
            found = start + skipped;
            next = cut(domain, found, set)?;
        }
    }
    match place {
        Some(place) => domain.store_word(place, next)?,
        None => domain.process().token = next,
    }
    Ok(found)
}

fn copy<D: Domain>(domain: &mut D, may_overlap: bool) -> Result<u64, D::Error> {
    let destination = domain.argument(0)?;
    let source = domain.argument(1)?;
    let count = size(domain, source, 2)?;
    if !may_overlap
        && count != 0
        && destination < source.saturating_add(count)
        && source < destination.saturating_add(count)
    {
        return Err(domain.error(&format!(
            "memcpy ranges overlap at destination 0x{destination:x} and source 0x{source:x}; use memmove"
        )));
    }
    let bytes = domain.read(source, count as usize)?;
    domain.write(destination, &bytes)?;
    Ok(destination)
}

/// The length of the longest prefix of the string at `start` whose bytes all lie (`within`) or
/// all do not lie in the string at `set`, and whether that prefix is the whole string.
fn span<D: Domain>(
    domain: &mut D,
    start: u64,
    set: u64,
    within: bool,
) -> Result<(u64, bool), D::Error> {
    let set = string(domain, set, None)?;
    let (one, zero) = (domain.constant(1), domain.constant(0));
    for index in 0..domain.bound() as u64 {
        let byte = byte(domain, start, index)?;
        if domain.equal(&byte, 0)? {
            return Ok((index, true));
        }
        let mut member = zero.clone();
        for candidate in &set {
            member = domain.choose((Cond::Eq, &byte, candidate), &one, &member)?;
        }
        if domain.holds(&member, false)? != within {
            return Ok((index, false));
        }
    }
    Err(domain.error("string exceeds the model bound"))
}
