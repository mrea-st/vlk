use super::records::Reader;
use crate::loader::discover::read_word;

pub(super) struct Msf<'a> {
    bytes: &'a [u8],
    block_size: usize,
    sizes: Vec<usize>,
    blocks: Vec<Vec<u32>>,
}

impl<'a> Msf<'a> {
    pub fn open(bytes: &'a [u8]) -> Option<Self> {
        if !bytes.starts_with(b"Microsoft C/C++ MSF 7.00\r\n\x1aDS\0\0\0") {
            return None;
        }
        let block_size = read_word(bytes, 32).map(|n| n as usize)?;
        if !block_size.is_power_of_two() || !(512..=32768).contains(&block_size) {
            return None;
        }
        let count = read_word(bytes, 40).map(|n| n as usize)?;
        if count > bytes.len() / block_size {
            return None;
        }
        let size = read_word(bytes, 44).map(|n| n as usize)?;
        if size > bytes.len() {
            return None;
        }
        let map = read_word(bytes, 52).and_then(|n| (n as usize).checked_mul(block_size))?;
        let directory_blocks = size.div_ceil(block_size);
        if directory_blocks > block_size / 4 {
            return None;
        }
        let mut directory = Vec::new();
        for i in 0..directory_blocks {
            let block = read_word(bytes, map.saturating_add(i * 4))?;
            let start = (block as usize).checked_mul(block_size)?;
            let block_bytes = bytes.get(start..start.saturating_add(block_size))?;
            directory.extend_from_slice(block_bytes);
        }
        directory.truncate(size);
        let mut reader = Reader(&directory);
        let streams = reader.u32().map(|n| n as usize)?;
        if streams > reader.0.len() / 4 {
            return None;
        }
        let mut sizes = Vec::new();
        for _ in 0..streams {
            let size = reader.u32()?;
            sizes.push(if size == u32::MAX { 0 } else { size as usize });
        }
        let mut blocks = Vec::new();
        for size in &sizes {
            if *size > bytes.len() {
                return None;
            }
            let count = size.div_ceil(block_size);
            if count > reader.0.len() / 4 {
                return None;
            }
            let mut stream_blocks = Vec::new();
            for _ in 0..count {
                let block = reader.u32()?;
                stream_blocks.push(block);
            }
            blocks.push(stream_blocks);
        }
        Some(Self {
            bytes,
            block_size,
            sizes,
            blocks,
        })
    }

    pub fn stream(&self, index: usize) -> Option<Vec<u8>> {
        let size = self.sizes.get(index).copied()?;
        self.prefix(index, size)
    }

    /// The stream that the information stream lists by `name`.
    pub fn named_stream(&self, name: &std::ffi::CStr) -> Option<Vec<u8>> {
        let identity = self.stream(1)?;
        let mut reader = Reader(identity.get(28..)?);
        let length = reader.u32()? as usize;
        let names = reader.take(length)?;
        let (count, _) = (reader.u32()?, reader.u32()?);
        // Which places of the table are used, and which were.
        for _ in 0..2 {
            let words = reader.u32()? as usize;
            reader.take(words.checked_mul(4)?)?;
        }
        for _ in 0..count {
            let (at, stream) = (reader.u32()? as usize, reader.u32()?);
            let names = names.get(at..).unwrap_or_default();
            if names.starts_with(name.to_bytes_with_nul()) {
                return self.stream(stream as usize);
            }
        }
        None
    }

    fn prefix(&self, index: usize, size: usize) -> Option<Vec<u8>> {
        if self.sizes.get(index).is_none_or(|length| size > *length) {
            return None;
        }
        let mut out = Vec::new();
        for block in self.blocks[index]
            .iter()
            .take(size.div_ceil(self.block_size))
        {
            let start = (*block as usize).checked_mul(self.block_size)?;
            let bytes = self
                .bytes
                .get(start..start.saturating_add(self.block_size))?;
            out.extend_from_slice(bytes);
        }
        out.truncate(size);
        Some(out)
    }

    pub fn modules(&self) -> Vec<Vec<u8>> {
        let Some(dbi) = self.stream(3) else {
            return Vec::new();
        };
        let Some(size) = read_word(&dbi, 24).map(|n| n as usize) else {
            return Vec::new();
        };
        let Some(modules) = dbi.get(64..64usize.saturating_add(size)) else {
            return Vec::new();
        };
        let mut reader = Reader(modules);
        let mut out = Vec::new();
        let mut seen = rustc_hash::FxHashSet::default();
        let mut budget = self.bytes.len();
        while reader.0.len() >= 64 {
            let Some(header) = reader.take(64) else { break };
            let stream = u16::from_le_bytes([header[34], header[35]]);
            let Some(size) = read_word(header, 36).map(|n| n as usize) else {
                break;
            };
            if reader.name().is_none() || reader.name().is_none() {
                break;
            }
            let used = modules.len() - reader.0.len();
            if reader.take((4 - used % 4) % 4).is_none() {
                break;
            }
            if size > budget || !seen.insert(stream) {
                continue;
            }
            budget -= size;
            let Some(symbols) = self.prefix(usize::from(stream), size) else {
                continue;
            };
            if read_word(&symbols, 0) != Some(4) {
                continue;
            }
            if let Some(symbol_records) = symbols.get(4..size) {
                out.push(symbol_records.to_vec());
            }
        }
        out
    }
}
