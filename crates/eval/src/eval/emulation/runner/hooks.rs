mod arrays;

use super::{CallKind, Convention, HEAP_SIZE, Runner, Stop};
use crate::emulation::Access;
use crate::eval::arguments::{self, Argument};
use crate::eval::library::streams::Operation;
use crate::eval::library::{Hook, has_exit_handlers, process};
use vlk_base::target::{Format, Isa};
use vlk_ir::ir::semantics;

/// How far the data segment can grow.
const BREAK_SIZE: u64 = 4 << 20;
const ENOMEM: u64 = 12;

/// Errors whose numbers differ between systems.
#[derive(Clone, Copy)]
enum SocketError {
    Connected,
    NotConnected,
    MessageTooLong,
}

impl SocketError {
    fn number(self, isa: Isa, format: Format) -> u32 {
        let numbers = match (format, isa) {
            (Format::MachO, _) => [56, 57, 40],
            (_, Isa::Mips32 | Isa::Mips64) => [133, 134, 97],
            _ => [106, 107, 90],
        };
        numbers[self as usize]
    }
}

impl Runner<'_> {
    /// Functions that depend on the clock, the sockets or the machine itself.
    fn engine_hook(
        &mut self,
        hook: Hook,
        first: u64,
        convention: Convention,
        kind: CallKind,
        depth: usize,
    ) -> Result<u64, Stop> {
        match hook {
            Hook::Sleep => {
                let ticks = (first as u32 as u64)
                    .checked_mul(1_000_000_000)
                    .ok_or_else(|| Stop::Error("sleep duration overflows".to_owned()))?;
                if !self.advance_clock(ticks) {
                    return Err(Stop::Error("emulated clock overflows".to_owned()));
                }
                Ok(0)
            }
            Hook::MicroSleep => {
                if !self.advance_clock(u64::from(first as u32) * 1_000) {
                    return Err(Stop::Error("emulated clock overflows".to_owned()));
                }
                Ok(0)
            }
            Hook::NanoSleep => {
                let width = vlk_arch::arch::pointer_bytes(self.program.image().isa);
                let Some(nanoseconds_address) = first.checked_add(u64::from(width)) else {
                    return Err(Stop::Error(
                        "nanosleep request address overflows".to_owned(),
                    ));
                };
                let seconds = self.read_integer(first, width)?;
                let nanoseconds = self.read_integer(nanoseconds_address, width)?;
                let seconds = if width == 4 {
                    seconds as u32 as i32 as i64
                } else {
                    seconds as i64
                };
                if seconds < 0 || nanoseconds >= 1_000_000_000 {
                    return self.error_result(22);
                }
                let Some(ticks) = (seconds as u64)
                    .checked_mul(1_000_000_000)
                    .and_then(|ticks| ticks.checked_add(nanoseconds))
                else {
                    return self.error_result(22);
                };
                if !self.advance_clock(ticks) {
                    return Err(Stop::Error("emulated clock overflows".to_owned()));
                }
                Ok(0)
            }
            Hook::SetLocale => self.set_locale(first, convention, kind),
            Hook::GetResourceLimit => self.resource_limit(first, convention, kind, false),
            Hook::SetResourceLimit => self.resource_limit(first, convention, kind, true),
            Hook::Socket => {
                let descriptor = self.next_socket_descriptor()?;
                self.network.sockets.insert(
                    descriptor,
                    super::SocketState {
                        listening: false,
                        connected: false,
                        bound: false,
                    },
                );
                Ok(descriptor)
            }
            Hook::Connect | Hook::Bind => {
                let descriptor = first;
                if !self.network.sockets.contains_key(&descriptor) {
                    return self.error_result(9);
                }
                let address = self.argument(1, convention, kind)?;
                let length = self.argument(2, convention, kind)?;
                if address != 0 && length != 0 {
                    if length > 128 {
                        return self.error_result(22);
                    }
                    self.check_memory_range(address, length, false)?;
                }
                let Some(socket) = self.network.sockets.get_mut(&descriptor) else {
                    return self.error_result(9);
                };
                if matches!(hook, Hook::Connect) {
                    if socket.connected || socket.listening {
                        return self.socket_error(SocketError::Connected);
                    }
                    socket.connected = true;
                } else {
                    if socket.bound || socket.connected {
                        return self.error_result(22);
                    }
                    socket.bound = true;
                }
                Ok(0)
            }
            Hook::Listen => {
                let Some(socket) = self.network.sockets.get_mut(&first) else {
                    return self.error_result(9);
                };
                if socket.connected {
                    return self.error_result(22);
                }
                socket.bound = true;
                socket.listening = true;
                Ok(0)
            }
            Hook::Accept => self.accept_hook(first, convention, kind),
            Hook::Send | Hook::Receive => self.socket_data(hook, first, convention, kind),
            Hook::ThreadCreate => {
                let mut domain = self.domain(convention, kind);
                let (waiting, start, argument) = process::create_thread(&mut domain)?;
                let bits = vlk_arch::arch::pointer_bits(self.program.image().isa);
                let returned = self.call_callback(start, &[argument], depth, bits)?;
                self.process.end_thread(waiting, returned);
                Ok(0)
            }
            Hook::Break => {
                let (start, end) = match self.data_end {
                    Some(held) => held,
                    None => match self.allocate(BREAK_SIZE) {
                        0 => return Err(Stop::Error("no room for the data segment".to_owned())),
                        start => (start, start),
                    },
                };
                let bits = u32::from(vlk_arch::arch::pointer_bits(self.program.image().isa));
                let change = semantics::sign_extend(first, bits);
                let moved = end.wrapping_add_signed(change);
                if !(start..=start + BREAK_SIZE).contains(&moved) {
                    self.write_integer(self.errno_address, 4, ENOMEM)?;
                    return Ok(u64::MAX);
                }
                self.data_end = Some((start, moved));
                Ok(end)
            }
            Hook::Sort => self.sort(first, convention, kind, depth),
            Hook::BinarySearch => self.binary_search(first, convention, kind, depth),
            Hook::Seed => {
                let format = self.program.image().format;
                self.random = crate::eval::random::Random::seeded(format, first as u32);
                Ok(0)
            }
            Hook::ClockGettime | Hook::Gettimeofday => self.clock_hook(hook, convention, kind),
            Hook::RemoteDebugger => {
                let pointer = self.argument(1, convention, kind)?;
                let value = u32::from(self.options.anti_analysis.debugger_present);
                self.write_integer(pointer, 4, value.into())?;
                self.anti_analysis
                    .push("CheckRemoteDebuggerPresent".to_owned());
                Ok(1)
            }
            Hook::GetTickCount => {
                self.anti_analysis.push("GetTickCount".to_owned());
                Ok((self.clock_ticks() / 1_000_000) as u32 as u64)
            }
            Hook::GetTickCount64 => {
                self.anti_analysis.push("GetTickCount64".to_owned());
                Ok(self.clock_ticks() / 1_000_000)
            }
            Hook::QueryPerformanceCounter => {
                let pointer = first;
                let value = self.clock_ticks();
                self.write_integer(pointer, 8, value)?;
                self.anti_analysis
                    .push("QueryPerformanceCounter".to_owned());
                Ok(1)
            }
            Hook::GetEnv => {
                let name = self.bytes_at(first, None)?;
                if name != b"LD_PRELOAD" {
                    return Ok(0);
                }
                self.anti_analysis.push("getenv(LD_PRELOAD)".to_owned());
                let Some(value) = self.options.anti_analysis.preload.as_deref() else {
                    return Ok(0);
                };
                let pointer = self.allocate(value.len() as u64 + 1);
                if pointer == 0 {
                    return Err(Stop::Error(
                        "environment value allocation failed".to_owned(),
                    ));
                }
                let mut bytes = value.as_bytes().to_vec();
                bytes.push(0);
                self.store_bytes(pointer, &bytes)?;
                Ok(pointer)
            }
            _ => unreachable!("the shared library has a model of {hook:?}"),
        }
    }

    /// Models `accept` on a listening socket: returns a new connected
    /// descriptor and writes an IPv4 peer address of zeros when the caller asks
    /// for one.
    fn accept_hook(
        &mut self,
        first: u64,
        convention: Convention,
        kind: CallKind,
    ) -> Result<u64, Stop> {
        let Some(socket) = self.network.sockets.get(&first).copied() else {
            return self.error_result(9);
        };
        if !socket.listening {
            return self.error_result(22);
        }
        let address = self.argument(1, convention, kind)?;
        let length_pointer = self.argument(2, convention, kind)?;
        if address != 0 {
            if length_pointer == 0 {
                return self.error_result(14);
            }
            let length = self.read_integer(length_pointer, 4)?;
            let written = length.min(16);
            self.check_memory_range(address, written, true)?;
            for offset in 0..written {
                let Some(at) = address.checked_add(offset) else {
                    return Err(Stop::Error("accepted socket address overflows".to_owned()));
                };
                self.write_byte(at, 0)?;
            }
            if written >= 2 {
                self.write_integer(address, 2, 2)?;
            }
            self.write_integer(length_pointer, 4, 16)?;
        }
        let descriptor = self.next_socket_descriptor()?;
        self.network.sockets.insert(
            descriptor,
            super::SocketState {
                listening: false,
                connected: true,
                bound: false,
            },
        );
        Ok(descriptor)
    }

    fn socket_error(&mut self, error: SocketError) -> Result<u64, Stop> {
        let image = self.program.image();
        self.error_result(error.number(image.isa, image.format))
    }

    fn error_result(&mut self, error: u32) -> Result<u64, Stop> {
        self.write_integer(self.errno_address, 4, error.into())?;
        Ok(u64::MAX)
    }

    pub(super) fn read_integer(&mut self, address: u64, width: u8) -> Result<u64, Stop> {
        self.check_memory_range(address, u64::from(width), false)?;
        let value = self.machine.load(address, width);
        self.memory_error()?;
        Ok(value)
    }

    pub(super) fn write_integer(
        &mut self,
        address: u64,
        width: u8,
        value: u64,
    ) -> Result<(), Stop> {
        self.check_memory_range(address, u64::from(width), true)?;
        self.machine.store(address, value, width);
        self.memory_error()
    }

    fn set_locale(
        &mut self,
        category: u64,
        convention: Convention,
        kind: CallKind,
    ) -> Result<u64, Stop> {
        let locale = self.argument(1, convention, kind)?;
        let max_category = if self.program.image().format == Format::MachO {
            5
        } else {
            6
        };
        if category > max_category {
            return Ok(0);
        }
        if locale != 0 {
            let name = self.bytes_at(locale, None)?;
            if name != b"C" && name != b"POSIX" {
                return Ok(0);
            }
        }
        if let Some(address) = self.locale {
            return Ok(address);
        }
        let address = self.allocate(2);
        if address == 0 {
            return Err(Stop::Error("locale string allocation failed".to_owned()));
        }
        self.write_byte(address, b'C')?;
        self.write_byte(address + 1, 0)?;
        self.locale = Some(address);
        Ok(address)
    }

    fn resource_limit(
        &mut self,
        resource: u64,
        convention: Convention,
        kind: CallKind,
        update: bool,
    ) -> Result<u64, Stop> {
        let pointer = self.argument(1, convention, kind)?;
        let resource = resource as u32;
        let valid = if self.program.image().format == Format::MachO {
            matches!(resource, 0..=5 | 7..=8)
        } else {
            resource <= 15
        };
        if !valid {
            return self.error_result(22);
        }
        let width = vlk_arch::arch::pointer_bytes(self.program.image().isa);
        let Some(hard_address) = pointer.checked_add(u64::from(width)) else {
            return Err(Stop::Error("resource limit address overflows".to_owned()));
        };
        if update {
            let current = self.read_integer(pointer, width)?;
            let maximum = self.read_integer(hard_address, width)?;
            if current > maximum {
                return self.error_result(22);
            }
            let previous = self
                .resource_limits
                .get(&resource)
                .copied()
                .unwrap_or((u64::MAX, u64::MAX));
            if maximum > previous.1 {
                return self.error_result(1);
            }
            self.resource_limits.insert(resource, (current, maximum));
        } else {
            let limit = self
                .resource_limits
                .get(&resource)
                .copied()
                .unwrap_or((u64::MAX, u64::MAX));
            self.write_integer(pointer, width, limit.0)?;
            self.write_integer(hard_address, width, limit.1)?;
        }
        Ok(0)
    }

    fn next_socket_descriptor(&mut self) -> Result<u64, Stop> {
        loop {
            let descriptor = self.files.reserve_descriptor().map_err(Stop::Error)?;
            if !self.options.stdin_descriptors.contains(&descriptor) {
                return Ok(u64::from(descriptor));
            }
        }
    }

    fn socket_data(
        &mut self,
        hook: Hook,
        descriptor: u64,
        convention: Convention,
        kind: CallKind,
    ) -> Result<u64, Stop> {
        let Some(socket) = self.network.sockets.get(&descriptor).copied() else {
            return self.error_result(9);
        };
        if !socket.connected {
            return self.socket_error(SocketError::NotConnected);
        }
        let buffer = self.argument(1, convention, kind)?;
        let count = self.argument(2, convention, kind)?;
        let argument = self.argument(3, convention, kind)?;
        let flags = argument as u32;
        if count > HEAP_SIZE {
            return self.socket_error(SocketError::MessageTooLong);
        }
        if matches!(hook, Hook::Send) {
            self.check_memory_range(buffer, count, false)?;
            for offset in 0..count {
                let Some(address) = buffer.checked_add(offset) else {
                    return Err(Stop::Error("socket send address overflows".to_owned()));
                };
                let _ = self.read_byte(address)?;
            }
            return Ok(count);
        }
        let remaining = self
            .network
            .peer
            .len()
            .saturating_sub(self.network.position);
        let length = (count as usize).min(remaining);
        self.check_memory_range(buffer, length as u64, true)?;
        for offset in 0..length {
            let Some(address) = buffer.checked_add(offset as u64) else {
                return Err(Stop::Error("socket receive address overflows".to_owned()));
            };
            let byte = self.network.peer[self.network.position + offset];
            self.write_byte(address, byte)?;
        }
        if flags & 2 == 0 {
            self.network.position = self.network.position.saturating_add(length);
        }
        Ok(length as u64)
    }
}

impl Runner<'_> {
    pub(super) fn argument(
        &self,
        index: usize,
        convention: Convention,
        kind: CallKind,
    ) -> Result<u64, Stop> {
        let isa = self.program.image().isa;
        let width = vlk_arch::arch::pointer_bytes(isa);
        let register = |index| self.eval(&vlk_ir::ir::Expr::reg(index, width * 8));
        if let Some(&index) = convention.arguments().get(index) {
            return register(index);
        }
        let stack = register(vlk_arch::arch::stack_pointer(isa))?;
        let address = match arguments::at_call(isa, convention, kind, index, stack) {
            Ok(Argument::Stack(address)) => address,
            Ok(Argument::Register(index)) => return register(index),
            Err(error) => return Err(Stop::Error(error.to_owned())),
        };
        if self.recovery.is_some() {
            return self
                .recovery_load(address, width, false)?
                .singleton()
                .ok_or_else(|| Stop::Error("undefined stack argument".to_owned()));
        }
        let value = self.machine.load(address, width);
        self.memory_error()?;
        Ok(value)
    }

    pub(super) fn read_byte(&mut self, address: u64) -> Result<u8, Stop> {
        self.tick()?;
        if self.recovery.is_some() {
            return self
                .recovery_load(address, 1, false)?
                .singleton()
                .map(|v| v as u8)
                .ok_or_else(|| Stop::Error("undefined input byte".to_owned()));
        }
        let value = self.machine.load(address, 1) as u8;
        self.memory_error()?;
        Ok(value)
    }

    pub(super) fn write_byte(&mut self, address: u64, value: u8) -> Result<(), Stop> {
        self.tick()?;
        if self.recovery.is_some() {
            return self.recovery_store(
                address,
                1,
                vlk_analysis::ssa::ranges::Fact::constant(u64::from(value)),
                0,
            );
        }
        self.machine.store(address, u64::from(value), 1);
        self.memory_error()
    }

    pub(super) fn check_memory_range(
        &self,
        address: u64,
        size: u64,
        write: bool,
    ) -> Result<(), Stop> {
        if size > HEAP_SIZE {
            return Err(Stop::Error(format!(
                "hook memory operation at 0x{address:x} exceeds 16 MiB"
            )));
        }
        self.machine.space.check(address, size, write);
        self.memory_error()
    }

    pub(super) fn allocate(&mut self, size: u64) -> u64 {
        let Some(start) = self.heap.next.checked_add(15).map(|value| value & !15) else {
            return 0;
        };
        let Some(end) = start.checked_add(size.max(1)) else {
            return 0;
        };
        if end > self.heap.base + HEAP_SIZE {
            return 0;
        }
        self.heap.next = end;
        self.heap.allocations.insert(start, size.max(1));
        start
    }

    /// The model of a system call that reads or writes.
    pub(super) fn system_io(
        &mut self,
        operation: Operation,
        convention: Convention,
        kind: CallKind,
    ) -> Result<u64, Stop> {
        self.library(Hook::Io(operation), convention, kind)?
            .ok_or_else(|| Stop::Error("unsupported Linux syscall".to_owned()))
    }

    pub(super) fn hook(
        &mut self,
        hook: Hook,
        convention: Convention,
        kind: CallKind,
        depth: usize,
    ) -> Result<u64, Stop> {
        if self.recovery.is_some()
            && matches!(
                hook,
                Hook::Random
                    | Hook::Seed
                    | Hook::Time
                    | Hook::Signal
                    | Hook::Alarm
                    | Hook::Exit
                    | Hook::ExitAtOnce
                    | Hook::Break
                    | Hook::PrintError
                    | Hook::Io(_)
            )
        {
            return Err(Stop::Error(
                "runtime state requires explicit emulation".to_owned(),
            ));
        }
        match hook {
            Hook::StackCheckFail => return Err(Stop::StackCheckFail),
            Hook::Abort => return Err(Stop::Abort),
            Hook::ExitAtOnce if self.windows.is_none() => return Err(Stop::Exit),
            Hook::ErrnoLocation => return Ok(self.errno_address),
            Hook::Random => return Ok(u64::from(self.random.next())),
            Hook::Exit => {
                if has_exit_handlers(self.program.image()) {
                    return Err(Stop::Error("exit handlers are unsupported".to_owned()));
                }
                self.files.flush(0).map_err(Stop::Error)?;
                return Err(Stop::Exit);
            }
            Hook::Io(Operation::Close) => {
                let descriptor = self.argument(0, convention, kind)?;
                if self.network.sockets.remove(&descriptor).is_some() {
                    return Ok(0);
                }
            }
            _ => {}
        }
        if let Some(value) = self.library(hook, convention, kind)? {
            return Ok(value);
        }
        let first = self.argument(0, convention, kind)?;
        self.engine_hook(hook, first, convention, kind, depth)
    }

    /// Models `clock_gettime` and `gettimeofday`: writes the configured or
    /// advancing time to the result structure.
    fn clock_hook(
        &mut self,
        hook: Hook,
        convention: Convention,
        kind: CallKind,
    ) -> Result<u64, Stop> {
        let pointer_index = if matches!(hook, Hook::ClockGettime) {
            1
        } else {
            0
        };
        let pointer = self.argument(pointer_index, convention, kind)?;
        let seconds = match &self.options.time {
            Some(word) => match word.value() {
                Ok(value) => value,
                Err(error) => return Err(Stop::Error(error.to_string())),
            },
            None => 0,
        };
        let elapsed = self.clock_ticks();
        let nanos = elapsed % 1_000_000_000;
        let seconds = seconds.saturating_add(elapsed / 1_000_000_000);
        let width = vlk_arch::arch::pointer_bytes(self.program.image().isa);
        let subsecond = if matches!(hook, Hook::Gettimeofday) {
            nanos / 1_000
        } else {
            nanos
        };
        let Some(second_address) = pointer.checked_add(u64::from(width)) else {
            return Err(Stop::Error("clock output address overflows".to_owned()));
        };
        for (address, value) in [(pointer, seconds), (second_address, subsecond)] {
            self.write_integer(address, width, value)?;
        }
        self.anti_analysis
            .push(if matches!(hook, Hook::ClockGettime) {
                "clock_gettime".to_owned()
            } else {
                "gettimeofday".to_owned()
            });
        Ok(0)
    }

    /// `mprotect`, with the error number as Linux gives it. A page that may be
    /// executed may be read.
    pub(super) fn protect(&mut self, address: u64, length: u64, access: u64) -> u32 {
        const INVALID: u32 = 22;
        const UNMAPPED: u32 = 12;
        let access = match access {
            0 => Access::None,
            1 | 4 | 5 => Access::Read,
            2 | 3 | 6 | 7 => Access::ReadWrite,
            _ => return INVALID,
        };
        if address & 0xfff != 0 {
            return INVALID;
        }
        let Some(length) = length.checked_next_multiple_of(0x1000) else {
            return UNMAPPED;
        };
        let memory = &mut self.machine.space;
        if length != 0 && memory.protect_pages(address, length, access).is_err() {
            return UNMAPPED;
        }
        0
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn socket_errors_have_the_numbers_of_their_system() {
        let numbers = |isa, format| {
            [
                SocketError::Connected,
                SocketError::NotConnected,
                SocketError::MessageTooLong,
            ]
            .map(|error| error.number(isa, format))
        };
        assert_eq!(numbers(Isa::X86_64, Format::Elf), [106, 107, 90]);
        assert_eq!(numbers(Isa::Mips32, Format::Elf), [133, 134, 97]);
        assert_eq!(numbers(Isa::AArch64, Format::MachO), [56, 57, 40]);
    }
}
