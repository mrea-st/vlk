//! What a program asks of the C locale, of sets of signals and of its terminal.

use super::arguments::big_endian;
use super::process::Action;
use super::{Characters, Hook, Member};
use crate::eval::domain::Domain;
use vlk_arch::arch::pointer_bytes;
use vlk_base::target::{Format, Isa};

const ENOTTY: u64 = 25;
/// The item of the locale that names its character set.
const CODESET: u64 = 14;
const SIGKILL: u32 = 9;
const SIGSTOP: u32 = 19;
/// How large a set of signals is.
const SET_BYTES: u64 = 128;
/// The signals that the C library keeps for itself.
const RESERVED: u64 = 3 << 31;

pub(super) fn call<D: Domain>(domain: &mut D, hook: Hook) -> Result<Option<D::Value>, D::Error> {
    let result = match hook {
        Hook::Number(value) => value,
        Hook::Given(index) => domain.argument(index)?,
        Hook::Chosen(index) => match domain.argument(index)? {
            0 => return Err(domain.error("the setting of a text domain is not kept")),
            chosen => chosen,
        },
        Hook::LocaleText => {
            let item = domain.parameter(0, 32)?;
            let item = domain.resolve(&item)?;
            if item != CODESET || domain.image().format != Format::Elf {
                return Err(domain.error(&format!("unsupported item {item} of the locale")));
            }
            let name = b"ANSI_X3.4-1968\0".map(|byte| domain.constant(byte.into()));
            let place = domain.allocate(name.len() as u64)?;
            domain.write(place, &name)?;
            place
        }
        Hook::SignalMask => signal_mask(domain)?,
        Hook::SignalAction => signal_action(domain)?,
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

/// The set at `place`, without the signals that are always delivered.
fn load_signals<D: Domain>(domain: &mut D, place: u64) -> Result<u64, D::Error> {
    let width = word_bytes(domain)?;
    let mut signals = 0;
    for offset in (0..8).step_by(width.into()) {
        signals |= domain.word(place.wrapping_add(offset))? << (offset * 8);
    }
    Ok(signals & !(1 << (SIGKILL - 1) | 1 << (SIGSTOP - 1)))
}

fn signal_mask<D: Domain>(domain: &mut D) -> Result<u64, D::Error> {
    let how = domain.parameter(0, 32)?;
    let (set, old) = (domain.argument(1)?, domain.argument(2)?);
    let held = domain.process().signal_mask;
    if set != 0 {
        let first = u64::from(matches!(domain.image().isa, Isa::Mips32 | Isa::Mips64));
        let signals = load_signals(domain, set)?;
        domain.process().signal_mask = match domain.resolve(&how)?.wrapping_sub(first) {
            0 => held | signals,
            1 => held & !signals,
            2 => signals,
            _ => return Err(domain.error("unsupported change of the signal mask")),
        };
    }
    if old != 0 {
        store_signals(domain, old, held)?;
    }
    Ok(0)
}

/// Keeps what the program does on a signal: the handler, then the signals held back while it
/// runs and the flags.
fn signal_action<D: Domain>(domain: &mut D) -> Result<u64, D::Error> {
    let width = word_bytes(domain)?;
    if matches!(domain.image().isa, Isa::Mips32 | Isa::Mips64) {
        return Err(domain.error("sigaction on MIPS is unsupported"));
    }
    let (new, old) = (domain.argument(1)?, domain.argument(2)?);
    let (mask, flags) = (u64::from(width), u64::from(width) + SET_BYTES);
    let number = super::process::signal_number(domain)?;
    let held = domain.process().signal_actions.get(&number).cloned();
    if new != 0 {
        let action = Action {
            handler: domain.load(new, width)?,
            mask: load_signals(domain, new.wrapping_add(mask))?,
            flags: domain.load(new.wrapping_add(flags), 4)?,
        };
        domain.process().signal_actions.insert(number, action);
    }
    if old != 0 {
        let zero = domain.constant(0);
        let (handler, signals, held_flags) = match held {
            Some(action) => (action.handler, action.mask, action.flags),
            None => (zero.clone(), 0, zero.clone()),
        };
        // The set, the flags and the address after them.
        let rest = vec![zero; (flags + u64::from(width)) as usize];
        domain.write(old.wrapping_add(mask), &rest)?;
        domain.store(old, &handler, width)?;
        store_signals(domain, old.wrapping_add(mask), signals)?;
        domain.store(old.wrapping_add(flags), &held_flags, 4)?;
    }
    Ok(0)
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
