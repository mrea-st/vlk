//! Wide characters in the C locale, whose characters are those of ASCII.

use super::{Hook, strings};
use crate::eval::domain::Domain;
use vlk_base::target::{Format, Isa};

/// A function on wide characters.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Wide {
    Length,
    Copy,
    Compare,
    Character,
    /// `mbstowcs`, whose last argument is the room in characters.
    FromBytes,
    /// `mbrtowc`, from the bytes at the second argument.
    Decode,
    /// `wcrtomb`.
    Encode,
    /// `mbsinit`, as no character takes more than one byte.
    Initial,
    /// `btowc` and `wctob`, which give a character of ASCII back.
    Same,
    /// The number of columns of a character.
    Columns,
}

const FAILED: u64 = u64::MAX;

fn width<D: Domain>(domain: &D) -> u8 {
    if domain.image().format == Format::Pe {
        2
    } else {
        4
    }
}

/// The characters at `start` up to the terminator.
fn text<D: Domain>(domain: &mut D, start: u64) -> Result<Vec<D::Value>, D::Error> {
    let width = width(domain);
    let mut text = Vec::new();
    for index in 0..domain.bound() as u64 {
        let character = domain.load(start.wrapping_add(index * u64::from(width)), width)?;
        if domain.equal(&character, 0)? {
            return Ok(text);
        }
        text.push(character);
    }
    Err(domain.error("string exceeds the model bound"))
}

/// Fails as for a character outside ASCII, which other systems give a meaning.
fn unencodable<D: Domain>(domain: &mut D) -> Result<u64, D::Error> {
    let image = domain.image();
    if image.format != Format::Elf {
        return Err(domain.error("characters outside ASCII require Linux ELF"));
    }
    let number = match image.isa {
        Isa::Mips32 | Isa::Mips64 => 88,
        _ => 84,
    };
    let errno = domain.errno_address()?;
    domain.store(errno, &domain.constant(number), 4)?;
    Ok(FAILED)
}

fn ascii<D: Domain>(domain: &mut D, character: &D::Value) -> Result<bool, D::Error> {
    let inside = domain.within(character, 0, 0x7f)?;
    domain.equal(&inside, 1)
}

pub(super) fn call<D: Domain>(domain: &mut D, hook: Hook) -> Result<Option<D::Value>, D::Error> {
    let Hook::Wide(function) = hook else {
        return Ok(None);
    };
    let width = width(domain);
    let bytes = u64::from(width);
    let result = match function {
        Wide::Length => {
            let start = domain.argument(0)?;
            text(domain, start)?.len() as u64
        }
        Wide::Copy => {
            let (to, from) = (domain.argument(0)?, domain.argument(1)?);
            let mut characters = text(domain, from)?;
            characters.push(domain.constant(0));
            for (index, character) in (0..).zip(&characters) {
                domain.store(to.wrapping_add(index * bytes), character, width)?;
            }
            to
        }
        Wide::Compare => {
            let (left, right) = (domain.argument(0)?, domain.argument(1)?);
            let mut order = 0;
            for index in 0.. {
                if index == domain.bound() as u64 {
                    return Err(domain.error("string exceeds the model bound"));
                }
                let a = domain.load(left.wrapping_add(index * bytes), width)?;
                let b = domain.load(right.wrapping_add(index * bytes), width)?;
                if !domain.same(&a, &b)? {
                    let (a, b) = (domain.resolve(&a)?, domain.resolve(&b)?);
                    // Only the sign is defined.
                    order = if a < b { FAILED } else { 1 };
                    break;
                }
                if domain.equal(&a, 0)? {
                    break;
                }
            }
            order
        }
        Wide::Character => {
            let start = domain.argument(0)?;
            let wanted = domain.parameter(1, u32::from(width) * 8)?;
            let mut characters = text(domain, start)?;
            characters.push(domain.constant(0));
            let mut found = 0;
            for (index, character) in (0..).zip(&characters) {
                if domain.same(character, &wanted)? {
                    found = start.wrapping_add(index * bytes);
                    break;
                }
            }
            found
        }
        Wide::FromBytes => {
            let (to, from) = (domain.argument(0)?, domain.argument(1)?);
            let room = (to != 0).then(|| domain.argument(2)).transpose()?;
            let mut text = strings::string(domain, from, room)?;
            let length = text.len() as u64;
            if room.is_some_and(|room| length < room) {
                text.push(domain.constant(0));
            }
            for (index, character) in (0..).zip(&text) {
                if !ascii(domain, character)? {
                    let failed = unencodable(domain)?;
                    return Ok(Some(domain.constant(failed)));
                }
                if to != 0 {
                    domain.store(to.wrapping_add(index * bytes), character, width)?;
                }
            }
            length
        }
        Wide::Decode => {
            let (to, from) = (domain.argument(0)?, domain.argument(1)?);
            if from == 0 {
                0
            } else if domain.argument(2)? == 0 {
                // An incomplete character.
                FAILED - 1
            } else {
                let character = domain.load(from, 1)?;
                if !ascii(domain, &character)? {
                    unencodable(domain)?
                } else {
                    if to != 0 {
                        domain.store(to, &character, width)?;
                    }
                    u64::from(!domain.equal(&character, 0)?)
                }
            }
        }
        Wide::Encode => {
            let to = domain.argument(0)?;
            let character = domain.parameter(1, u32::from(width) * 8)?;
            if to == 0 {
                1
            } else if ascii(domain, &character)? {
                domain.store(to, &character, 1)?;
                1
            } else {
                unencodable(domain)?
            }
        }
        Wide::Initial => 1,
        Wide::Same => {
            let character = domain.parameter(0, 32)?;
            if ascii(domain, &character)? {
                return Ok(Some(character));
            }
            0xffff_ffff
        }
        Wide::Columns => {
            let character = domain.parameter(0, 32)?;
            if domain.equal(&character, 0)? {
                0
            } else {
                let printed = domain.within(&character, 0x20, 0x7e)?;
                if domain.equal(&printed, 1)? {
                    1
                } else {
                    FAILED
                }
            }
        }
    };
    Ok(Some(domain.constant(result)))
}
