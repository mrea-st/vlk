use std::collections::BTreeMap;

use super::library::streams::Operation;
use vlk_base::target::{Format, Isa};
use vlk_loader::loader::Image;

pub(super) fn valid_buffering_mode(mode: u32, format: Format) -> bool {
    if matches!(format, Format::Pe | Format::Coff) {
        matches!(mode, 0 | 4 | 64)
    } else {
        mode <= 2
    }
}

pub(super) fn default_buffering_mode(format: Format) -> u32 {
    if matches!(format, Format::Pe | Format::Coff) {
        4
    } else {
        2
    }
}

/// The import slots and the variables of the program that hold the standard
/// stream `name`.
pub(super) fn places(image: &Image, name: &str) -> (Vec<u64>, Vec<u64>) {
    let named = |symbol: &str| symbol.trim_start_matches('_').split('@').next() == Some(name);
    let imports = image.imports.iter();
    let objects = image.data_symbols.iter();
    (
        imports
            .filter(|(_, symbol)| named(symbol))
            .map(|(&slot, _)| slot)
            .collect(),
        objects
            .filter(|(_, symbol)| named(symbol))
            .map(|(&slot, _)| slot)
            .collect(),
    )
}

pub(super) const CRT_BUFFER_SIZE: usize = 512;

pub(super) fn buffering_flush_length(mode: u32, buffered: &[u8], buffer_size: usize) -> usize {
    match mode {
        0 => buffered.len(),
        4 if buffered.len() >= buffer_size => buffer_size,
        64 => buffered
            .iter()
            .rposition(|&byte| byte == b'\n')
            .map_or(0, |index| index + 1),
        _ => 0,
    }
}

const LIMIT: usize = crate::emulation::HEAP_SIZE as usize;

/// What an opened file is used for.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct Access {
    pub readable: bool,
    pub writable: bool,
    pub append: bool,
    pub truncate: bool,
    pub create: bool,
}

impl Access {
    /// The access that a mode of `fopen` asks for.
    fn of_mode(mode: &[u8]) -> Option<Self> {
        let (&kind, options) = mode.split_first()?;
        // Closing on `exec`, a lack of cancellation and mapped memory change nothing here.
        if options.iter().any(|option| !b"b+ecm".contains(option)) {
            return None;
        }
        let update = options.contains(&b'+');
        Some(Self {
            readable: update || kind == b'r',
            writable: update || kind != b'r',
            append: kind == b'a',
            truncate: kind == b'w',
            create: match kind {
                b'r' => false,
                b'w' | b'a' => true,
                _ => return None,
            },
        })
    }

    /// The access that the flags of Linux `open` ask for, None where one has no model.
    /// `O_LARGEFILE` and `O_CLOEXEC` change nothing here.
    pub fn of_flags(isa: Isa, flags: u32) -> Option<Self> {
        let large_file = match isa {
            Isa::Arm32 | Isa::AArch64 => 1 << 17,
            Isa::PowerPc | Isa::PowerPc64 => 1 << 16,
            Isa::Mips32 | Isa::Mips64 => 1 << 13,
            _ => 1 << 15,
        };
        let (create, append) = match isa {
            Isa::Mips32 | Isa::Mips64 => (0x100, 8),
            _ => (0x40, 0x400),
        };
        let truncate = 0x200;
        let known = 3 | create | truncate | append | large_file | (1 << 19);
        let mode = flags & 3;
        (flags & !known == 0 && mode != 3).then_some(Self {
            readable: mode != 1,
            writable: mode != 0,
            append: flags & append != 0,
            truncate: flags & truncate != 0,
            create: flags & create != 0,
        })
    }
}

#[derive(Clone, Debug)]
pub(super) struct Stream {
    pub path: String,
    pub position: usize,
    pub readable: bool,
    pub writable: bool,
    pub append: bool,
    pub eof: bool,
    pub error: bool,
    pub descriptor: u32,
}

#[derive(Clone)]
pub(super) struct Files<T> {
    pub contents: BTreeMap<String, Vec<T>>,
    pub committed: BTreeMap<String, Vec<T>>,
    pub streams: BTreeMap<u64, Stream>,
    descriptors: BTreeMap<u32, u64>,
    next_descriptor: u32,
}

impl<T: Clone> Files<T> {
    pub fn new(contents: BTreeMap<String, Vec<T>>) -> Result<Self, String> {
        let total = contents
            .values()
            .fold(0usize, |n, bytes| n.saturating_add(bytes.len()));
        if total > LIMIT {
            return Err("file inputs exceed 16 MiB".into());
        }
        Ok(Self {
            committed: contents.clone(),
            contents,
            streams: BTreeMap::new(),
            descriptors: BTreeMap::new(),
            next_descriptor: 3,
        })
    }

    pub fn open(&mut self, token: u64, path: String, mode: &[u8]) -> Result<(), String> {
        let Some(access) = Access::of_mode(mode) else {
            return Err(format!(
                "unsupported fopen mode {:?} for {path}",
                String::from_utf8_lossy(mode)
            ));
        };
        self.open_as(token, path, access)
    }

    fn open_as(&mut self, token: u64, path: String, access: Access) -> Result<(), String> {
        let Access {
            readable,
            writable,
            append,
            truncate,
            create,
        } = access;
        // What an unlisted file holds is not known, unless the program empties it.
        if !self.contents.contains_key(&path) && !(create && truncate) {
            return Err(format!("unknown file path {path}"));
        }
        let bytes = self.contents.entry(path.clone()).or_default();
        if truncate {
            bytes.clear();
            self.committed.insert(path.clone(), Vec::new());
        }
        let position = if append && !readable { bytes.len() } else { 0 };
        let descriptor = self.reserve_descriptor()?;
        self.streams.insert(
            token,
            Stream {
                path,
                position,
                readable,
                writable,
                append,
                eof: false,
                error: false,
                descriptor,
            },
        );
        Ok(())
    }

    pub fn stream(&self, token: u64) -> Result<&Stream, String> {
        match self.streams.get(&token) {
            Some(stream) => Ok(stream),
            None => Err(format!("invalid FILE pointer 0x{token:x}")),
        }
    }

    pub fn descriptor(&self, descriptor: u32) -> Option<u64> {
        self.descriptors.get(&descriptor).copied()
    }

    pub(super) fn reserve_descriptor(&mut self) -> Result<u32, String> {
        let descriptor = self.next_descriptor;
        let Some(next) = descriptor.checked_add(1) else {
            return Err("file descriptors exhausted".into());
        };
        self.next_descriptor = next;
        Ok(descriptor)
    }

    pub fn open_descriptor(
        &mut self,
        token: u64,
        path: String,
        access: Access,
    ) -> Result<u64, String> {
        self.open_as(token, path, access)?;
        let descriptor = self.streams[&token].descriptor;
        self.descriptors.insert(descriptor, token);
        Ok(u64::from(descriptor))
    }

    pub fn read_descriptor(&mut self, token: u64) -> Result<Option<T>, String> {
        let Some(stream) = self.streams.get_mut(&token) else {
            return Err("invalid file descriptor".to_owned());
        };
        if !stream.readable {
            return Err("unsupported read from a descriptor opened for writing".to_owned());
        }
        let byte = self.contents[&stream.path].get(stream.position).cloned();
        if byte.is_some() {
            stream.position += 1;
        }
        Ok(byte)
    }

    /// Writes through a descriptor, which has no buffer.
    pub fn write_descriptor(&mut self, token: u64, bytes: &[T], zero: T) -> Result<(), String> {
        if !self.write(token, bytes, zero)? {
            return Err("unsupported write to a descriptor opened for reading".to_owned());
        }
        self.flush(token)
    }

    /// Moves to `offset` from the start, the position or the end of the file, as `whence`
    /// tells. Returns the new position, None where there is none.
    pub fn seek(&mut self, token: u64, offset: i64, whence: u32) -> Result<Option<u64>, String> {
        let Some(stream) = self.streams.get_mut(&token) else {
            return Err(format!("invalid FILE pointer 0x{token:x}"));
        };
        let from = match whence {
            0 => 0,
            1 => stream.position,
            2 => self.contents[&stream.path].len(),
            _ => return Ok(None),
        };
        let Some(position) = (from as u64).checked_add_signed(offset) else {
            return Ok(None);
        };
        if position > LIMIT as u64 {
            return Err(format!("file position exceeds 16 MiB: {}", stream.path));
        }
        stream.position = position as usize;
        stream.eof = false;
        Ok(Some(position))
    }

    pub fn close_descriptor(&mut self, token: u64) -> Result<u64, String> {
        let Some(stream) = self.streams.remove(&token) else {
            return Err("invalid file descriptor".to_owned());
        };
        self.descriptors.remove(&stream.descriptor);
        Ok(0)
    }

    pub fn indicator(&mut self, token: u64, operation: Operation) -> Result<u64, String> {
        let stream = self.stream(token)?;
        let result = match operation {
            Operation::Fileno => u64::from(stream.descriptor),
            Operation::Feof => u64::from(stream.eof),
            Operation::Ferror => u64::from(stream.error),
            _ => 0,
        };
        if matches!(operation, Operation::Fclose) {
            let descriptor = stream.descriptor;
            self.flush(token)?;
            self.streams.remove(&token);
            self.descriptors.remove(&descriptor);
        }
        Ok(result)
    }

    pub fn read(&mut self, token: u64) -> Result<Option<T>, String> {
        let Some(stream) = self.streams.get_mut(&token) else {
            return Err(format!("invalid FILE pointer 0x{token:x}"));
        };
        if !stream.readable {
            stream.error = true;
            return Ok(None);
        }
        if stream.eof {
            return Ok(None);
        }
        let byte = self.contents[&stream.path].get(stream.position).cloned();
        if byte.is_some() {
            stream.position += 1;
        } else {
            stream.eof = true;
        }
        Ok(byte)
    }

    pub fn write(&mut self, token: u64, bytes: &[T], zero: T) -> Result<bool, String> {
        let Some(stream) = self.streams.get_mut(&token) else {
            return Err(format!("invalid FILE pointer 0x{token:x}"));
        };
        if !stream.writable {
            stream.error = true;
            return Ok(false);
        }
        let total = self
            .contents
            .values()
            .fold(0usize, |n, bytes| n.saturating_add(bytes.len()));
        let file = self
            .contents
            .get_mut(&stream.path)
            .expect("open streams have files");
        let position = if stream.append {
            file.len()
        } else {
            stream.position
        };
        let Some(end) = position
            .checked_add(bytes.len())
            .filter(|end| total.saturating_add(end.saturating_sub(file.len())) <= LIMIT)
        else {
            return Err(format!("file output exceeds 16 MiB: {}", stream.path));
        };
        if bytes.is_empty() {
            return Ok(true);
        }
        if position > file.len() {
            file.resize(position, zero);
        }
        for (offset, byte) in bytes.iter().enumerate() {
            let at = position + offset;
            if at < file.len() {
                file[at] = byte.clone();
            } else {
                file.push(byte.clone());
            }
        }
        stream.position = end;
        Ok(true)
    }

    pub fn flush(&mut self, token: u64) -> Result<(), String> {
        if token == 0 {
            self.committed.clone_from(&self.contents);
            return Ok(());
        }
        let path = self.stream(token)?.path.clone();
        self.committed
            .insert(path.clone(), self.contents[&path].clone());
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn modes_and_indicators() {
        for mode in [b"r".as_slice(), b"rb", b"r+", b"r+b", b"rb+"] {
            let mut files =
                Files::new(BTreeMap::from([("input".into(), vec![0, 255])])).expect("file model");
            files.open(1, "input".into(), mode).expect("open");
            assert_eq!(files.read(1), Ok(Some(0)));
            assert_eq!(files.read(1), Ok(Some(255)));
            assert!(!files.stream(1).expect("stream").eof);
            assert_eq!(files.read(1), Ok(None));
            assert!(files.stream(1).expect("stream").eof);
            let writable = mode.contains(&b'+');
            assert_eq!(files.write(1, &[42], 0), Ok(writable));
            assert_eq!(files.stream(1).expect("stream").error, !writable);
            assert_eq!(files.read(1), Ok(None), "EOF remains set after appending");
        }
        for mode in [b"w".as_slice(), b"wb", b"a", b"ab"] {
            let mut files =
                Files::new(BTreeMap::from([("output".into(), vec![1])])).expect("file model");
            files.open(1, "output".into(), mode).expect("open");
            assert_eq!(files.read(1), Ok(None));
            assert!(files.stream(1).expect("stream").error);
            assert!(!files.stream(1).expect("stream").eof);
            assert_eq!(files.write(1, &[2], 0), Ok(true));
            files.flush(1).expect("flush");
            assert_eq!(
                files.committed["output"],
                if mode[0] == b'w' { vec![2] } else { vec![1, 2] }
            );
        }
    }

    #[test]
    fn a_file_that_the_program_empties_need_not_be_listed() {
        let mut files = Files::new(BTreeMap::new()).expect("file model");
        for mode in [b"r".as_slice(), b"r+", b"a", b"a+"] {
            assert!(files.open(1, "new".into(), mode).is_err());
        }
        files.open(1, "new".into(), b"w+").expect("created");
        assert_eq!(files.write(1, &[1, 2, 3], 0), Ok(true));
        assert_eq!(files.seek(1, -2, 2), Ok(Some(1)));
        assert_eq!(files.read(1), Ok(Some(2)));
        assert_eq!(files.seek(1, -3, 1), Ok(None));
        assert_eq!(files.seek(1, 0, 1), Ok(Some(2)));
        files.open(2, "new".into(), b"ab+").expect("now known");
        assert_eq!(files.read(2), Ok(Some(1)));
        assert_eq!(files.write(2, &[4], 0), Ok(true));
        assert_eq!(files.contents["new"], [1, 2, 3, 4]);
        assert_eq!(files.read(2), Ok(None));
        assert_eq!(files.seek(2, 0, 0), Ok(Some(0)));
        assert_eq!(files.read(2), Ok(Some(1)));
    }

    #[test]
    fn open_flags_are_those_of_the_target() {
        let access = |isa, flags| Access::of_flags(isa, flags);
        let read = Access {
            readable: true,
            ..Access::default()
        };
        assert_eq!(access(Isa::X86_64, 0x88000), Some(read));
        let written = Access {
            writable: true,
            truncate: true,
            create: true,
            ..Access::default()
        };
        assert_eq!(access(Isa::X86_64, 0x241), Some(written));
        assert_eq!(access(Isa::Mips32, 0x301), Some(written));
        assert_eq!(access(Isa::X86_64, 0xc1), None);
        assert_eq!(access(Isa::X86_64, 3), None);
    }

    #[test]
    fn truncation_across_handles_preserves_positions_and_zero_fills() {
        let mut files =
            Files::new(BTreeMap::from([("file".into(), vec![1, 2, 3])])).expect("file model");
        files.open(1, "file".into(), b"r+").expect("update");
        assert_eq!(files.read(1), Ok(Some(1)));
        assert_eq!(files.read(1), Ok(Some(2)));
        files.open(2, "file".into(), b"w").expect("truncate");
        assert_eq!(files.write(1, &[9], 0), Ok(true));
        assert_eq!(files.contents["file"], [0, 0, 9]);
        assert!(files.committed["file"].is_empty());
        files.flush(0).expect("flush all");
        assert_eq!(files.committed["file"], [0, 0, 9]);
        assert!(
            files
                .stream(0)
                .expect_err("invalid pointer")
                .contains("0x0")
        );
    }
    #[test]
    fn buffering_modes_follow_target_constants() {
        for format in [Format::Elf, Format::MachO] {
            assert_eq!(default_buffering_mode(format), 2);
            for mode in 0..=2 {
                assert!(valid_buffering_mode(mode, format));
            }
            assert!(!valid_buffering_mode(64, format));
        }
        for format in [Format::Pe, Format::Coff] {
            assert_eq!(default_buffering_mode(format), 4);
            for mode in [0, 4, 64] {
                assert!(valid_buffering_mode(mode, format));
            }
            assert!(!valid_buffering_mode(2, format));
        }
    }

    #[test]
    fn buffering_flushes_match_stdio_modes() {
        assert_eq!(buffering_flush_length(0, b"text", CRT_BUFFER_SIZE), 4);
        assert_eq!(buffering_flush_length(4, b"text", CRT_BUFFER_SIZE), 0);
        let full = vec![b'x'; CRT_BUFFER_SIZE + 1];
        assert_eq!(
            buffering_flush_length(4, &full, CRT_BUFFER_SIZE),
            CRT_BUFFER_SIZE
        );
        assert_eq!(buffering_flush_length(64, b"one\ntwo", CRT_BUFFER_SIZE), 4);
        assert_eq!(
            buffering_flush_length(64, b"no newline", CRT_BUFFER_SIZE),
            0
        );
    }
}
