//! What a program asks of the C locale, of sets of signals and of its terminal.

use super::arguments::big_endian;
use super::{Characters, Hook, Member};
use crate::eval::domain::Domain;
use vlk_arch::arch::pointer_bytes;
use vlk_base::target::Format;

const ENOTTY: u64 = 25;
/// The signals that the C library keeps for itself.
const RESERVED: u64 = 3 << 31;

pub(super) fn call<D: Domain>(domain: &mut D, hook: Hook) -> Result<Option<D::Value>, D::Error> {
    let result = match hook {
        Hook::Number(value) => value,
        Hook::Given(index) => domain.argument(index)?,
        Hook::Plural(first) => {
            let count = domain.argument(first + 2)?;
            let several = count != 1;
            domain.argument(first + usize::from(several))?
        }
        Hook::Characters(what) => characters(domain, what)?,
        Hook::Signals { all } => {
            let place = domain.argument(0)?;
            store_signals(domain, place, if all { !RESERVED } else { 0 })?;
            0
        }
        Hook::SignalMember(member) => signal_member(domain, member)?,
        Hook::Terminal(failure) => {
            let errno = domain.errno_address()?;
            domain.store(errno, &domain.constant(ENOTTY), 4)?;
            failure
        }
        _ => return Ok(None),
    };
    Ok(Some(domain.constant(result)))
}

/// Requires the layout of a set that the C library of Linux has.
fn word_bytes<D: Domain>(domain: &D) -> Result<u8, D::Error> {
    if domain.image().format != Format::Elf {
        return Err(domain.error("signal model requires Linux ELF"));
    }
    Ok(pointer_bytes(domain.image().isa))
}

fn store_signals<D: Domain>(domain: &mut D, place: u64, signals: u64) -> Result<(), D::Error> {
    let width = word_bytes(domain)?;
    for offset in (0..8).step_by(width.into()) {
        domain.store_word(place.wrapping_add(offset), signals >> (offset * 8))?;
    }
    Ok(())
}

fn signal_member<D: Domain>(domain: &mut D, member: Member) -> Result<u64, D::Error> {
    let width = u64::from(word_bytes(domain)?);
    let place = domain.argument(0)?;
    let signal = domain.parameter(1, 32)?;
    let signal = domain.resolve(&signal)?;
    if !(1..=64).contains(&signal) {
        return Err(domain.error(&format!("unsupported signal number {signal}")));
    }
    let bits = width * 8;
    let place = place.wrapping_add((signal - 1) / bits * width);
    let bit = 1 << ((signal - 1) % bits);
    let held = domain.word(place)?;
    let changed = match member {
        Member::Add => held | bit,
        Member::Delete => held & !bit,
        Member::Test => return Ok(u64::from(held & bit != 0)),
    };
    domain.store_word(place, changed)?;
    Ok(0)
}

/// The address of a pointer to the entry of character zero; those of -128 to -1 precede it.
fn characters<D: Domain>(domain: &mut D, what: Characters) -> Result<u64, D::Error> {
    let known = domain.process().characters[what as usize];
    if known != 0 {
        return Ok(known);
    }
    if domain.image().format != Format::Elf {
        return Err(domain.error("the tables of characters require Linux ELF"));
    }
    let big_endian = big_endian(domain);
    let width: u8 = if matches!(what, Characters::Classes) {
        2
    } else {
        4
    };
    let place = domain.allocate(u64::from(pointer_bytes(domain.image().isa)))?;
    let table = domain.allocate(384 * u64::from(width))?;
    let mut bytes = Vec::with_capacity(384 * usize::from(width));
    for character in -128..256 {
        let entry: i32 = match what {
            Characters::Classes => classes(character, big_endian).into(),
            Characters::Lower if (0x41..=0x5a).contains(&character) => character + 0x20,
            Characters::Upper if (0x61..=0x7a).contains(&character) => character - 0x20,
            // The entry of -1 is that of the end of a file.
            _ if character < -1 => character + 256,
            _ => character,
        };
        let entry = entry.to_le_bytes();
        let entry = &entry[..usize::from(width)];
        let order: Vec<u8> = if big_endian {
            entry.iter().rev().copied().collect()
        } else {
            entry.to_vec()
        };
        bytes.extend(order.into_iter().map(|byte| domain.constant(byte.into())));
    }
    domain.write(table, &bytes)?;
    domain.store_word(place, table + 128 * u64::from(width))?;
    domain.process().characters[what as usize] = place;
    Ok(place)
}

/// The classes of a character as `<ctype.h>` numbers their bits, which depends on the order of
/// the bytes.
fn classes(character: i32, big_endian: bool) -> u16 {
    let Ok(byte) = u8::try_from(character) else {
        return 0;
    };
    let member = [
        byte.is_ascii_uppercase(),
        byte.is_ascii_lowercase(),
        byte.is_ascii_alphabetic(),
        byte.is_ascii_digit(),
        byte.is_ascii_hexdigit(),
        matches!(byte, b'\t'..=b'\r' | b' '),
        matches!(byte, b' '..=b'~'),
        byte.is_ascii_graphic(),
        matches!(byte, b'\t' | b' '),
        byte.is_ascii_control(),
        byte.is_ascii_punctuation(),
        byte.is_ascii_alphanumeric(),
    ];
    let bits = (0..).zip(member).map(|(bit, is)| u16::from(is) << bit);
    let bits = bits.fold(0, |all, bit| all | bit);
    if big_endian { bits } else { bits.swap_bytes() }
}
