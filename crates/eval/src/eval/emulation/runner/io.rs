mod ucrt;

use super::{HEAP_SIZE, Runner, Stop};

fn error(message: impl Into<String>) -> Stop {
    Stop::Error(message.into())
}

fn address(base: u64, offset: usize) -> Result<u64, Stop> {
    base.checked_add(offset as u64)
        .ok_or_else(|| error("I/O memory address overflows"))
}

pub(crate) fn next_input<T: Clone>(input: &[T], position: &mut usize) -> Option<T> {
    let byte = input.get(*position).cloned();
    if byte.is_some() {
        *position += 1;
    }
    byte
}

impl Runner<'_> {
    pub(super) fn initialize_io(&mut self, start: u64, stack: u64) -> Result<(), String> {
        if self.recovery.is_some() {
            return Ok(());
        }
        if let Some(argv) = &self.options.argv {
            if !self.options.arguments.is_empty() || self.program.image().go {
                return Err("argv requires a C main with no explicit arguments".into());
            }
            let pointer = vlk_arch::arch::pointer_bytes(self.program.image().isa);
            let size = argv
                .len()
                .checked_add(1)
                .and_then(|count| count.checked_mul(pointer as usize));
            let Some(size) = size.filter(|size| *size as u64 <= HEAP_SIZE) else {
                return Err("argv exceeds heap capacity".into());
            };
            let table = self.allocate(size as u64);
            if table == 0 {
                return Err("argv allocation failed".into());
            }
            for (index, text) in argv.iter().enumerate() {
                if text.contains('\0') {
                    return Err("argv contains a NUL byte".into());
                }
                let Some(size) = text.len().checked_add(1) else {
                    return Err("argv string size overflows".into());
                };
                let location = self.allocate(size as u64);
                if location == 0 {
                    return Err("argv strings exceed heap capacity".into());
                }
                let terminated_bytes = text.bytes().chain([0]).enumerate();
                for (offset, byte) in terminated_bytes {
                    self.machine
                        .store(location + offset as u64, u64::from(byte), 1);
                }
                self.machine
                    .store(table + (index * pointer as usize) as u64, location, pointer);
            }
            self.machine
                .store(table + (argv.len() * pointer as usize) as u64, 0, pointer);
            let options = crate::emulation::Options {
                arguments: vec![
                    vlk_base::addr::Word::Text(argv.len().to_string()),
                    vlk_base::addr::Word::Text(table.to_string()),
                ],
                ..Default::default()
            };
            if let Err(cause) = super::initialize_arguments(
                &mut self.machine,
                self.program,
                start,
                &options,
                stack,
                pointer,
            ) {
                return Err(cause.to_string());
            }
        }
        if let Err(stop) = self.initialize_cxx() {
            return Err(format!("C++ stream setup: {stop:?}"));
        }
        // Stream objects are opaque tokens; only the standard streams are modeled.
        let pointer = vlk_arch::arch::pointer_bytes(self.program.image().isa);
        for (index, name) in ["stdin", "stdout", "stderr"].iter().enumerate() {
            let imports: Vec<u64> = self
                .program
                .image()
                .imports
                .iter()
                .filter(|(_, symbol)| {
                    symbol.trim_start_matches('_').split('@').next() == Some(name)
                })
                .map(|(&slot, _)| slot)
                .collect();
            let objects: Vec<u64> = self
                .program
                .image()
                .data_symbols
                .iter()
                .filter(|(_, symbol)| {
                    symbol.trim_start_matches('_').split('@').next() == Some(name)
                })
                .map(|(&slot, _)| slot)
                .collect();
            if imports.is_empty() && objects.is_empty() {
                continue;
            }
            let token = self.allocate(1);
            if token == 0 {
                return Err("standard stream allocation failed".into());
            }
            if !imports.is_empty() {
                let object = self.allocate(u64::from(pointer));
                if object == 0 {
                    return Err("standard stream allocation failed".into());
                }
                self.machine.store(object, token, pointer);
                for slot in imports {
                    // Import relocation initializes read-only slots before execution.
                    if let Err(stop) =
                        self.check_memory_range(slot, u64::from(pointer), /* write */ false)
                    {
                        return Err(format!("standard stream import: {stop:?}"));
                    }
                    let bytes = self.machine.bytes_of(object, pointer);
                    for (offset, byte) in bytes.into_iter().enumerate() {
                        self.machine.memory.insert(slot + offset as u64, byte);
                    }
                }
            }
            for slot in objects {
                self.machine.store(slot, token, pointer);
            }
            if let Err(stop) = self.memory_error() {
                return Err(format!("standard stream setup: {stop:?}"));
            }
            self.streams[index] = token;
        }
        Ok(())
    }

    /// Writes to standard output (1) or standard error (2).
    pub(super) fn emit(&mut self, stream: usize, bytes: &[u8]) -> Result<(), Stop> {
        let output = if stream == 1 {
            &mut self.console.stdout
        } else {
            &mut self.console.stderr
        };
        if output.len().saturating_add(bytes.len()) > HEAP_SIZE as usize {
            return Err(error("captured output exceeds 16 MiB"));
        }
        output.extend_from_slice(bytes);
        Ok(())
    }

    pub(super) fn bytes_at(&mut self, base: u64, length: Option<usize>) -> Result<Vec<u8>, Stop> {
        if length.is_some_and(|length| length > HEAP_SIZE as usize) {
            return Err(error("memory read exceeds 16 MiB"));
        }
        let mut bytes = Vec::new();
        for offset in 0..length.unwrap_or(HEAP_SIZE as usize) {
            let location = address(base, offset)?;
            let byte = self.read_byte(location)?;
            if length.is_none() && byte == 0 {
                return Ok(bytes);
            }
            bytes.push(byte);
        }
        if length.is_none() {
            return Err(error("string has no terminating NUL within 16 MiB"));
        }
        Ok(bytes)
    }

    pub(super) fn store_bytes(&mut self, base: u64, bytes: &[u8]) -> Result<(), Stop> {
        self.check_memory_range(base, bytes.len() as u64, /* write */ true)?;
        for (offset, &byte) in bytes.iter().enumerate() {
            let field_address = address(base, offset)?;
            self.write_byte(field_address, byte)?;
        }
        Ok(())
    }
}
