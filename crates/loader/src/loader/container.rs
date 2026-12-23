//! Takes one executable or object out of a static library or a ZIP file
//! (an Android or iOS package) before ordinary loading. A dyld shared
//! cache, whose members are images, is taken apart in `dyld_cache`.

use std::io::Read;

use serde::Serialize;

use vlk_base::error::{Error, Result};

/// A member is unpacked into memory, so a larger one is refused.
const MAX_MEMBER: u64 = 512 << 20;

/// The archive an input was taken from.
#[derive(Debug, Clone, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct Container {
    /// `ar` for a static library, `zip` for a ZIP file.
    pub format: &'static str,
    /// The member being analyzed.
    pub member: String,
    /// The members that are executables or objects, in archive order.
    pub members: Vec<String>,
    /// What the summary should say about how the member was taken out.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub notes: Vec<String>,
}

/// The member of `input` to analyze, when `input` is an archive: the one
/// `member` names, or the only executable or object in it.
pub(super) fn select(input: &[u8], member: Option<&str>) -> Result<Option<(Vec<u8>, Container)>> {
    let (format, entries) = if input.starts_with(b"!<arch>\n") || input.starts_with(b"!<thin>\n") {
        ("ar", ar_entries(input)?)
    } else if input.starts_with(b"PK\x03\x04") {
        ("zip", zip_entries(input)?)
    } else {
        return match member {
            Some(_) => Err(Error::Member(
                "the input is not a static library or a ZIP file".to_owned(),
            )),
            None => Ok(None),
        };
    };
    let members: Vec<&Entry> = entries.iter().filter(|entry| entry.object).collect();
    let names: Vec<String> = members.iter().map(|entry| entry.name.clone()).collect();
    let chosen = match member {
        Some(name) => {
            let mut found = entries.iter().filter(|entry| entry.name == name);
            let Some(entry) = found.next() else {
                return Err(Error::Member(format!(
                    "no member \"{name}\"; {}",
                    listing(&names)
                )));
            };
            if found.next().is_some() {
                return Err(Error::Member(format!(
                    "several members are named \"{name}\""
                )));
            }
            entry
        }
        None => match members.as_slice() {
            [only] => only,
            _ => {
                return Err(Error::Member(format!(
                    "{format} archive; pick a member with --member: {}",
                    listing(&names)
                )));
            }
        },
    };
    let bytes = (chosen.read)()?;
    Ok(Some((
        bytes,
        Container {
            format,
            member: chosen.name.clone(),
            members: names,
            notes: Vec::new(),
        },
    )))
}

fn listing(names: &[String]) -> String {
    if names.is_empty() {
        "it holds no executable or object".to_owned()
    } else {
        format!("executables and objects: {}", names.join(", "))
    }
}

struct Entry<'a> {
    name: String,
    object: bool,
    read: Box<dyn Fn() -> Result<Vec<u8>> + 'a>,
}

fn object_kind(bytes: &[u8]) -> bool {
    matches!(
        object::FileKind::parse(bytes),
        Ok(object::FileKind::Elf32
            | object::FileKind::Elf64
            | object::FileKind::MachO32
            | object::FileKind::MachO64
            | object::FileKind::MachOFat32
            | object::FileKind::MachOFat64
            | object::FileKind::Pe32
            | object::FileKind::Pe64
            | object::FileKind::Coff
            | object::FileKind::CoffBig)
    )
}

fn ar_entries(input: &[u8]) -> Result<Vec<Entry<'_>>> {
    let archive = object::read::archive::ArchiveFile::parse(input)
        .map_err(|error| Error::Member(format!("static library: {error}")))?;
    if archive.is_thin() {
        return Err(Error::Member(
            "static library: a thin one, which keeps its members in other files".to_owned(),
        ));
    }
    let mut entries = Vec::new();
    for member in archive.members() {
        let member = member.map_err(|error| Error::Member(format!("static library: {error}")))?;
        let name = String::from_utf8_lossy(member.name()).into_owned();
        match member.data(input) {
            Ok(data) => entries.push(Entry {
                name,
                object: object_kind(data),
                read: Box::new(move || Ok(data.to_vec())),
            }),
            // What it holds is unknown, so it stays in the list.
            Err(error) => entries.push(Entry {
                object: true,
                read: Box::new({
                    let name = name.clone();
                    move || Err(Error::Member(format!("member \"{name}\": {error}")))
                }),
                name,
            }),
        }
    }
    Ok(entries)
}

fn zip_entries(input: &[u8]) -> Result<Vec<Entry<'_>>> {
    let invalid = |what: &str| Error::Member(format!("ZIP file: {what}"));
    let u16_at = |at: usize| {
        input
            .get(at..at + 2)
            .map(|bytes| u16::from_le_bytes([bytes[0], bytes[1]]))
    };
    let u32_at = |at: usize| {
        input
            .get(at..at + 4)
            .map(|bytes| u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]))
    };
    // The end record is the last thing in the file, before a comment of up to 64 KiB.
    let end = (0..input.len().saturating_sub(21))
        .rev()
        .take(65_536 + 22)
        .find(|&at| u32_at(at) == Some(0x0605_4b50))
        .ok_or_else(|| invalid("no end of central directory"))?;
    let count = usize::from(u16_at(end + 10).ok_or_else(|| invalid("truncated"))?);
    let mut at = u32_at(end + 16).ok_or_else(|| invalid("truncated"))? as usize;
    if count == 0xffff || at == 0xffff_ffff_usize {
        return Err(invalid("ZIP64 archives are not supported"));
    }
    let mut entries = Vec::new();
    for _ in 0..count {
        if u32_at(at) != Some(0x0201_4b50) {
            return Err(invalid("damaged central directory"));
        }
        let field = |offset| u16_at(at + offset).ok_or_else(|| invalid("truncated"));
        let word = |offset| u32_at(at + offset).ok_or_else(|| invalid("truncated"));
        let flags = field(8)?;
        let method = field(10)?;
        let packed = u64::from(word(20)?);
        let size = u64::from(word(24)?);
        let name_length = usize::from(field(28)?);
        let extra_length = usize::from(field(30)?);
        let comment_length = usize::from(field(32)?);
        let local = word(42)? as usize;
        let name = input
            .get(at + 46..at + 46 + name_length)
            .ok_or_else(|| invalid("truncated"))?;
        let name = String::from_utf8_lossy(name).into_owned();
        at += 46 + name_length + extra_length + comment_length;
        if name.ends_with('/') {
            continue;
        }
        if u32_at(local) != Some(0x0403_4b50) {
            return Err(invalid("damaged local header"));
        }
        let start = local
            + 30
            + usize::from(u16_at(local + 26).ok_or_else(|| invalid("truncated"))?)
            + usize::from(u16_at(local + 28).ok_or_else(|| invalid("truncated"))?);
        let data = input
            .get(start..)
            .and_then(|rest| rest.get(..usize::try_from(packed).ok()?))
            .ok_or_else(|| invalid("truncated member"))?;
        let unpack = move |limit: u64| -> Result<Vec<u8>> {
            if flags & 1 != 0 {
                return Err(invalid("encrypted members are not supported"));
            }
            match method {
                0 => Ok(data[..data.len().min(limit as usize)].to_vec()),
                8 => {
                    let mut bytes = Vec::new();
                    flate2::read::DeflateDecoder::new(data)
                        .take(limit)
                        .read_to_end(&mut bytes)
                        .map_err(|error| invalid(&format!("bad compressed data: {error}")))?;
                    Ok(bytes)
                }
                _ => Err(invalid(&format!(
                    "compression method {method} is not supported"
                ))),
            }
        };
        let object = unpack(4096).is_ok_and(|head| object_kind(&head));
        entries.push(Entry {
            name,
            object,
            read: Box::new(move || {
                if size > MAX_MEMBER {
                    return Err(invalid("member larger than 512 MiB"));
                }
                let bytes = unpack(size)?;
                if bytes.len() as u64 != size {
                    return Err(invalid("member shorter than its recorded size"));
                }
                Ok(bytes)
            }),
        });
    }
    Ok(entries)
}

#[cfg(test)]
mod tests;
