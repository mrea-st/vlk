use super::format::{Checksum, number_in, slice};
use super::{DecodeError, MAX_FILE_SIZE, decompress, filter};

const LOAD: usize = 1;
const DYNAMIC: usize = 2;
const EXECUTE: usize = 1;
const WRITE: usize = 2;
/// The tag of the function that the system runs when it loads a library.
const INIT: usize = 12;
const TRAILER: usize = 36;
/// The version of the packing format that is known.
const VERSION: u8 = 14;
/// The most bytes that the headers of a file take.
const HEADERS: usize = 64 + 128 * 56;

struct Segment {
    offset: usize,
    address: usize,
    size: usize,
    flags: usize,
}

struct Header {
    end: usize,
    machine: usize,
    little: bool,
    /// The size of an address.
    word: usize,
    /// The number that the packer has for this kind of file.
    format: u8,
    entry: usize,
    loads: Vec<Segment>,
    dynamic: Option<Segment>,
    /// How many section headers there are. A packed file has none.
    sections: usize,
}

fn header(bytes: &[u8]) -> Result<Header, DecodeError> {
    let identity = slice(bytes, 0, 6)?;
    if &identity[..4] != b"\x7fELF"
        || !matches!(identity[4], 1 | 2)
        || !matches!(identity[5], 1 | 2)
    {
        return Err(DecodeError::Unsupported(
            "ELF class or byte order".to_owned(),
        ));
    }
    let (wide, little) = (identity[4] == 2, identity[5] == 1);
    let number = |offset, length| number_in(bytes, offset, length, little);
    let machine = number(18, 2)?;
    let format = match (wide, little, machine) {
        (false, true, 3) => 12,
        (true, true, 62) => 22,
        (false, true, 40) => 23,
        (false, false, 40) => 133,
        (true, true, 183) => 42,
        (false, true, 8) => 30,
        (false, false, 8) => 137,
        (false, false, 20) => 132,
        (true, false, 21) => 140,
        (true, true, 21) => 39,
        (true, true, 243) => 45,
        _ => {
            return Err(DecodeError::Unsupported(format!(
                "ELF class {} machine {machine}",
                identity[4]
            )));
        }
    };
    let (size, word, width) = if wide { (64, 8, 56) } else { (52, 4, 32) };
    let offset = number(if wide { 32 } else { 28 }, word)?;
    let count = number(size - 8, 2)?;
    if offset != size || number(size - 10, 2)? != width || count == 0 || count > 128 {
        return Err(DecodeError::Unsupported(
            "ELF program header layout".to_owned(),
        ));
    }
    let end = offset + width * count;
    slice(bytes, 0, end)?;
    let (mut loads, mut dynamic) = (Vec::new(), None);
    for start in (offset..end).step_by(width) {
        let kind = number(start, 4)?;
        if !matches!(kind, LOAD | DYNAMIC) {
            continue;
        }
        let [flags, offset, address, size, memory] = match wide {
            true => [4, 8, 16, 32, 40],
            false => [24, 4, 8, 16, 20],
        };
        let segment = Segment {
            offset: number(start + offset, word)?,
            address: number(start + address, word)?,
            size: number(start + size, word)?,
            flags: number(start + flags, 4)?,
        };
        let memory = number(start + memory, word)?;
        if memory < segment.size || segment.address.checked_add(memory).is_none() {
            return Err(DecodeError::invalid(
                start,
                "invalid ELF segment memory range",
            ));
        }
        let limit = MAX_FILE_SIZE as usize;
        if segment.offset > limit || segment.size > limit - segment.offset {
            return Err(DecodeError::invalid(start, "ELF segment exceeds 128 MiB"));
        }
        match kind {
            LOAD => loads.push(segment),
            _ => dynamic = Some(segment),
        }
    }
    Ok(Header {
        end,
        machine,
        little,
        word,
        format,
        entry: number(24, word)?,
        loads,
        dynamic,
        sections: number(size - 4, 2)?,
    })
}

/// What the packer says at the end of the packed file.
struct Trailer {
    offset: usize,
    uncompressed: usize,
    compressed: usize,
    /// The size of the original file.
    size: usize,
    /// Where the record about the original file is, after which the blocks follow.
    record: usize,
    version: u8,
}

/// Finds the last trailer, whose place and checksums are in itself. Something may follow it.
fn trailer(bytes: &[u8], header: &Header) -> Option<Trailer> {
    let last = bytes.len().checked_sub(TRAILER)?;
    (header.end..=last).rev().find_map(|offset| {
        let pack = &bytes[offset..offset + TRAILER];
        if pack[5] != header.format || pack[30] != 0 {
            return None;
        }
        let number = |at| number_in(pack, at, 4, header.little).ok();
        let [uncompressed, compressed, end] = match header.little {
            true => [number(8)?, number(12)?, number(20)?],
            false => [number(16)?, number(20)?, number(12)?],
        };
        let checksum: u32 = pack[4..31].iter().map(|byte| u32::from(*byte)).sum();
        let (size, record) = (number(24)?, number(32)?.checked_sub(12)?);
        let valid = end == offset
            && checksum % 251 == u32::from(pack[31])
            && (header.end..offset).contains(&record);
        valid.then_some(Trailer {
            offset,
            uncompressed,
            compressed,
            size,
            record,
            version: pack[4],
        })
    })
}

/// Finds the record about the original file where the trailer is damaged: its first block holds
/// the headers of a file for the same machine.
fn record(bytes: &[u8], header: &Header) -> Option<usize> {
    let loaded = header.loads.first().filter(|_| header.sections == 0)?;
    let end = (loaded.offset + loaded.size).min(bytes.len());
    (header.end..end).step_by(4).find(|&record| {
        let known = bytes.get(record + 10..record + 12);
        known == Some(&[VERSION, header.format]) && {
            let mut stream = Stream::new(bytes, record + 24, header.little);
            let first = stream.block(HEADERS).and_then(|first| {
                let original = self::header(&first)?;
                Ok(original.machine == header.machine && original.end == first.len())
            });
            first.unwrap_or(false)
        }
    })
}

/// The structure also recognizes files whose identification magic was overwritten.
pub(super) fn recognizes(bytes: &[u8]) -> bool {
    header(bytes)
        .is_ok_and(|header| trailer(bytes, &header).is_some() || record(bytes, &header).is_some())
}

struct Stream<'input> {
    input: &'input [u8],
    position: usize,
    little: bool,
    compressed: Checksum,
    uncompressed: Checksum,
}

impl<'input> Stream<'input> {
    fn new(input: &'input [u8], position: usize, little: bool) -> Self {
        Self {
            input,
            position,
            little,
            compressed: Checksum::new(),
            uncompressed: Checksum::new(),
        }
    }

    fn block(&mut self, limit: usize) -> Result<Vec<u8>, DecodeError> {
        let start = self.position;
        let info = slice(self.input, start, 12)?;
        let size = number_in(info, 0, 4, self.little)?;
        let compressed = number_in(info, 4, 4, self.little)?;
        if info[11] != 0 {
            return Err(DecodeError::Unsupported(format!(
                "UPX block reserved byte 0x{:02x}",
                info[11]
            )));
        }
        if size == 0 || size > limit || compressed == 0 || compressed > size {
            return Err(DecodeError::invalid(start, "invalid UPX block sizes"));
        }
        let data = slice(self.input, start + 12, compressed)?;
        self.position = start + 12 + compressed;
        self.compressed.update(data);
        let mut output = if compressed == size {
            data.to_vec()
        } else {
            decompress(data, size, info[8])?
        };
        filter::decode(&mut output, info[9], info[10], self.little)?;
        self.uncompressed.update(&output);
        Ok(output)
    }

    fn fill(&mut self, output: &mut [u8]) -> Result<(), DecodeError> {
        let mut offset = 0;
        while offset < output.len() {
            let block = self.block(output.len() - offset)?;
            output[offset..offset + block.len()].copy_from_slice(&block);
            offset += block.len();
        }
        Ok(())
    }
}

/// Returns the original file, and after it what was added to the packed one. The trailer and the
/// record both have the size of the original file, so that one of them may be damaged.
pub(super) fn unpack(bytes: &[u8]) -> Result<Vec<u8>, DecodeError> {
    let packed = header(bytes)?;
    let trailer = trailer(bytes, &packed);
    if let Some(trailer) = trailer.as_ref().filter(|found| found.version != VERSION) {
        let version = trailer.version;
        return Err(DecodeError::Unsupported(format!(
            "ELF UPX version {version}"
        )));
    }
    let (end, record, size) = match &trailer {
        Some(trailer) => (trailer.offset, trailer.record, trailer.size),
        None => match record(bytes, &packed) {
            Some(record) => {
                let size = number_in(bytes, record + 16, 4, packed.little)?;
                (bytes.len(), record, size)
            }
            None => {
                return Err(DecodeError::invalid(bytes.len(), "missing UPX PackHeader"));
            }
        },
    };
    if !(64..=MAX_FILE_SIZE as usize).contains(&size) {
        return Err(DecodeError::invalid(record + 16, "invalid UPX file size"));
    }
    let mut stream = Stream::new(&bytes[..end], record + 24, packed.little);
    let mut output = recover(&mut stream, bytes, &packed, record, size)?;
    let end = match trailer {
        Some(trailer)
            if trailer.uncompressed != stream.uncompressed.value()
                || trailer.compressed != stream.compressed.value() =>
        {
            return Err(DecodeError::invalid(
                end,
                "UPX PackHeader checksum mismatch",
            ));
        }
        Some(_) => end,
        // It follows a block without data, and the segments of a library.
        None => {
            let loads = packed.loads.iter().map(|load| load.offset + load.size);
            (loads.fold(stream.position + 12, usize::max)).next_multiple_of(4)
        }
    };
    output.extend_from_slice(bytes.get(end + TRAILER..).unwrap_or_default());
    Ok(output)
}

/// The original headers come first, then each load segment, then what lies between and after
/// the segments, whose blocks follow the packed file's loader segment. A library keeps what the
/// system reads before the loader runs: all before `record`, and the segments it writes to.
fn recover(
    stream: &mut Stream<'_>,
    bytes: &[u8],
    packed: &Header,
    record: usize,
    size: usize,
) -> Result<Vec<u8>, DecodeError> {
    let first = stream.block(size)?;
    let original = header(&first)?;
    if original.machine != packed.machine || first.len() != original.end {
        return Err(DecodeError::invalid(
            stream.position,
            "invalid recovered ELF program headers",
        ));
    }
    if original
        .loads
        .first()
        .is_none_or(|segment| segment.offset != 0)
    {
        return Err(DecodeError::Unsupported(
            "ELF headers outside the first load segment".to_owned(),
        ));
    }
    let library = packed.dynamic.is_some();
    let mut output = vec![0; size];
    output[..first.len()].copy_from_slice(&first);
    let mut end = 0;
    for segment in &original.loads {
        if segment.offset < end || segment.offset + segment.size > size {
            return Err(DecodeError::Unsupported(
                "overlapping or unordered ELF segments".to_owned(),
            ));
        }
        let mut start = segment.offset.max(first.len());
        end = segment.offset + segment.size;
        if start > end {
            return Err(DecodeError::invalid(
                start,
                "ELF headers exceed the first segment",
            ));
        }
        if library && segment.offset == 0 && start < record {
            let plain = end.min(record);
            output[start..plain].copy_from_slice(slice(bytes, start, plain - start)?);
            start = plain;
        } else if library && segment.flags & WRITE != 0 {
            let kept = packed
                .loads
                .iter()
                .find(|kept| kept.address == segment.address && kept.size == segment.size);
            let Some(kept) = kept else {
                return Err(DecodeError::invalid(
                    stream.position,
                    "a UPX library lacks a written segment",
                ));
            };
            output[start..end].copy_from_slice(slice(bytes, kept.offset, segment.size)?);
            continue;
        }
        stream.fill(&mut output[start..end])?;
    }
    let mut loaders = packed.loads.iter();
    let Some(loader) = loaders.find(|segment| segment.flags & EXECUTE != 0) else {
        return Err(DecodeError::invalid(0, "UPX ELF has no loader segment"));
    };
    let code = slice(bytes, loader.offset, loader.size)?;
    if stream.position > loader.offset + loader.size {
        return Err(DecodeError::invalid(
            stream.position,
            "UPX blocks exceed the loader segment",
        ));
    }
    stream.position = (loader.offset + loader.size + 3) & !3;
    end = 0;
    for segment in &original.loads {
        stream.fill(&mut output[end..segment.offset])?;
        end = segment.offset + segment.size;
    }
    stream.fill(&mut output[end..])?;
    if library {
        let entry = packed.entry.wrapping_sub(loader.address);
        restore_initializer(&mut output, &original, code, entry)?;
    }
    Ok(output)
}

/// The system starts the loader of a library as its initializer. The loader has the address of
/// the original one, and its own, before its first instruction at `entry`.
fn restore_initializer(
    output: &mut [u8],
    original: &Header,
    loader: &[u8],
    entry: usize,
) -> Result<(), DecodeError> {
    let (word, little) = (original.word, original.little);
    let missing = || DecodeError::Unsupported("the initializer of a UPX library".to_owned());
    let before = |distance: usize| match entry.checked_sub(distance) {
        Some(offset) => number_in(loader, offset, 4, little),
        None => Err(missing()),
    };
    let dynamic = original.dynamic.as_ref().ok_or_else(missing)?;
    for offset in (dynamic.offset..dynamic.offset + dynamic.size).step_by(2 * word) {
        if number_in(output, offset, word, little)? != INIT {
            continue;
        }
        let initializer = before(12)?;
        let executable = original.loads.iter().any(|segment| {
            segment.flags & EXECUTE != 0 && initializer.wrapping_sub(segment.address) < segment.size
        });
        if !executable {
            return Err(missing());
        }
        let value = (initializer as u64).to_le_bytes();
        let field = output
            .get_mut(offset + word..offset + 2 * word)
            .ok_or_else(missing)?;
        field.copy_from_slice(&value[..word]);
        if !little {
            field.reverse();
        }
        return Ok(());
    }
    Err(missing())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The checksums of a file made to do harm are right, so its headers can have anything.
    #[test]
    fn damaged_original_headers_do_not_panic() {
        let directory = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
            .join("tests/data/upx");
        for name in ["library.nrv2e.elf", "pie.nrv2e.elf", "powerpc64.nrv2e.elf"] {
            let mut bytes = std::fs::read(directory.join(name)).unwrap();
            let mut packed = header(&bytes).unwrap();
            let trailer = trailer(&bytes, &packed).unwrap();
            let size = trailer.size;
            let blocks = trailer.record + 24;
            let little = packed.little;
            let mut first = Stream::new(&bytes, blocks, little);
            let headers = first.block(size).unwrap();
            let rest = first.position;
            // The headers are put into the file as they are, which moves what follows them.
            let mut info = [0; 12];
            let length = (headers.len() as u32).to_le_bytes();
            info[..4].copy_from_slice(&length);
            info[4..8].copy_from_slice(&length);
            if !little {
                info[..4].reverse();
                info[4..8].reverse();
            }
            let moved = blocks + 12 + headers.len() - rest;
            let loader = packed
                .loads
                .iter()
                .position(|load| load.flags & EXECUTE != 0);
            let (before, after) = packed.loads.split_at_mut(loader.unwrap() + 1);
            let loader = before.last_mut().unwrap();
            let end = loader.offset + loader.size;
            let (old, new) = (end.next_multiple_of(4), (end + moved).next_multiple_of(4));
            bytes.splice(end..old, std::iter::repeat_n(0, new - moved - end));
            loader.size += moved;
            packed.entry += moved;
            for load in after {
                load.offset += new - old;
            }
            bytes.splice(blocks..rest, info.into_iter().chain(headers.clone()));
            let recover = |bytes: &[u8]| {
                let mut stream = Stream::new(bytes, blocks, little);
                recover(&mut stream, bytes, &packed, trailer.record, size)
            };
            assert!(recover(&bytes).is_ok(), "{name}");
            let mut state = 0x9e37_79b9_7f4a_7c15u64;
            let mut random = |end: usize| {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                (state >> 16) as usize % end
            };
            for _ in 0..20_000 {
                let mut damaged = bytes.clone();
                for _ in 0..1 + random(3) {
                    let value = [0, 1, 2, 7, 0xff, 0x7fff_ffff, u32::MAX, size as u32][random(8)];
                    let at = blocks + 12 + random(headers.len() / 4) * 4;
                    damaged[at..at + 4].copy_from_slice(&if little {
                        value.to_le_bytes()
                    } else {
                        value.to_be_bytes()
                    });
                }
                let _ = recover(&damaged);
            }
        }
    }
}
