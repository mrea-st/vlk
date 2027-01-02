mod unwind;

use rustc_hash::FxHashSet;
use vlk_arch::arch::RegisterIndex;

use vlk_analysis::ssa::ranges::Fact;
use vlk_base::target::Isa;
use vlk_ir::ir::RegRef;
use vlk_types::types::Convention;

use super::{Runner, Stop};
use crate::eval::written::Written;

#[derive(Debug)]
pub(in crate::eval::emulation::runner) struct Exception {
    pub(in crate::eval::emulation::runner) code: u32,
    pub(in crate::eval::emulation::runner) access: Option<(u64, bool)>,
    pub(in crate::eval::emulation::runner) message: String,
}

struct Context {
    address: u64,
    bytes: Vec<u8>,
    supported: Vec<bool>,
}

fn register_offset(index: RegisterIndex, width: u8) -> usize {
    if width == 8 {
        120 + index as usize * 8
    } else {
        [176, 172, 168, 164, 196, 180, 160, 156][index as usize]
    }
}

fn put(bytes: &mut [u8], offset: usize, value: u64, width: u8) {
    bytes[offset..offset + usize::from(width)]
        .copy_from_slice(&value.to_le_bytes()[..usize::from(width)]);
}

fn context_word(memory: &Written, address: u64, width: u8) -> u64 {
    let mut bytes = [0; 8];
    for offset in 0..width {
        bytes[usize::from(offset)] = memory
            .get(address + u64::from(offset))
            .expect("context bytes are initialized before dispatch");
    }
    u64::from_le_bytes(bytes)
}

impl Runner<'_> {
    fn restore_context_register(&mut self, index: RegisterIndex, width: u8, value: u64) {
        let before = self.register_fact(index, 64).unwrap_or(Fact::TOP);
        let known = before.zeros | before.ones;
        let fact = Fact::bits(!value & known, value & known)
            .expect("clear and set context bits are disjoint");
        self.assign_fact(RegRef { index, width }, fact);
    }

    pub(in crate::eval::emulation::runner) fn windows_divide_fault(&self) -> Stop {
        Stop::Exception(Exception {
            code: 0xc0000094,
            access: None,
            message: "division by zero".to_owned(),
        })
    }

    fn exception_context(&mut self) -> Result<Context, Stop> {
        let width = vlk_arch::arch::pointer_bytes(self.program.image().isa);
        let mut bytes = vec![0; if width == 8 { 1232 } else { 716 }];
        let mut supported = vec![false; bytes.len()];
        let flags_offset = if width == 8 { 48 } else { 0 };
        put(
            &mut bytes,
            flags_offset,
            if width == 8 { 0x10000b } else { 0x10023 },
            4,
        );
        supported[flags_offset..flags_offset + 4].fill(true);
        for index in 0..if width == 8 { 16 } else { 8 } {
            let offset = register_offset(index, width);
            let value = self.machine.register(index);
            put(&mut bytes, offset, value, width);
            supported[offset..offset + usize::from(width)].fill(true);
        }
        let ip = if width == 8 { 248 } else { 184 };
        put(&mut bytes, ip, self.address, width);
        supported[ip..ip + usize::from(width)].fill(true);
        let vectors = if width == 8 { 416 } else { 364 };
        for index in 0..if width == 8 { 32 } else { 16 } {
            let value = self.machine.register(vlk_arch::arch::x86::XMM0 + index);
            put(&mut bytes, vectors + index as usize * 8, value, 8);
        }
        supported[vectors..vectors + if width == 8 { 256 } else { 128 }].fill(true);
        let context = self.allocate(bytes.len() as u64);
        if context == 0 {
            return Err(Stop::Error("SEH context allocation failed".to_owned()));
        }
        self.store_bytes(context, &bytes)?;
        let (general, halves) = if width == 8 { (16, 32) } else { (8, 16) };
        let general = (0..general).map(|index| (index, register_offset(index, width), width));
        let halves = (0..halves).map(|half| {
            let index = vlk_arch::arch::x86::XMM0 + half;
            (index, vectors + half as usize * 8, 8)
        });
        let unknown: Vec<_> = (general.chain(halves))
            .filter(|(index, ..)| {
                let fact = self.register_fact(*index, 64);
                fact.is_ok_and(|fact| fact.singleton().is_none())
            })
            .collect();
        let memory = &mut self.machine.space;
        memory.restrict_write(context + flags_offset as u64, 4);
        for (_, offset, width) in unknown {
            memory.restrict_read(context + offset as u64, u64::from(width));
        }
        let mut start = 0;
        while start < supported.len() {
            if supported[start] {
                start += 1;
                continue;
            }
            let mut end = start + 1;
            while end < supported.len() && !supported[end] {
                end += 1;
            }
            memory.restrict_read(context + start as u64, (end - start) as u64);
            memory.restrict_write(context + start as u64, (end - start) as u64);
            start = end;
        }
        Ok(Context {
            address: context,
            bytes,
            supported,
        })
    }

    fn resume_exception(
        &mut self,
        context: u64,
        bytes: &[u8],
        supported: &[bool],
    ) -> Result<u64, Stop> {
        for (offset, &byte) in bytes.iter().enumerate() {
            if !supported[offset] && self.machine.memory.get(context + offset as u64) != Some(byte)
            {
                return Err(Stop::Error(
                    "SEH handler modified an unsupported CONTEXT field".to_owned(),
                ));
            }
        }
        let width = vlk_arch::arch::pointer_bytes(self.program.image().isa);
        for index in 0..if width == 8 { 16 } else { 8 } {
            let value = context_word(
                &self.machine.memory,
                context + register_offset(index, width) as u64,
                width,
            );
            self.restore_context_register(index, width * 8, value);
        }
        let vectors = if width == 8 { 416 } else { 364 };
        for index in 0..if width == 8 { 32 } else { 16 } {
            let value = context_word(
                &self.machine.memory,
                context + vectors + u64::from(index) * 8,
                8,
            );
            let register = vlk_arch::arch::x86::XMM0 + index;
            self.restore_context_register(register, 64, value);
        }
        let target = context_word(
            &self.machine.memory,
            context + if width == 8 { 248 } else { 184 },
            width,
        );
        self.memory_error()?;
        if !self.program.image().is_code(target) {
            return Err(Stop::Error(format!(
                "SEH continuation at 0x{target:x} is not executable"
            )));
        }
        Ok(target)
    }

    pub(in crate::eval::emulation::runner) fn windows_exception(
        &mut self,
        exception: Exception,
    ) -> Result<u64, Stop> {
        self.windows_check_teb()?;
        if self.x86_instruction().is_ok_and(|instruction| {
            instruction.has_rep_prefix()
                || instruction.has_repne_prefix()
                || (self.program.image().isa == Isa::X86_64
                    && matches!(
                        instruction.mnemonic(),
                        iced_x86::Mnemonic::Ret | iced_x86::Mnemonic::Pop
                    ))
        }) {
            return Err(Stop::Error(
                "SEH for repeated instructions and x64 epilogues is unsupported".to_owned(),
            ));
        }
        if self.windows_state().exception_active {
            return Err(Stop::Error(format!(
                "nested Windows exception 0x{:08x} is unsupported: {}",
                exception.code, exception.message
            )));
        }
        self.windows_state_mut().exception_active = true;
        let overwritten = std::mem::take(&mut self.windows_state_mut().overwritten);
        for (register, value, fact) in overwritten.into_iter().rev() {
            self.machine.registers.set(register, value);
            self.facts.set(register, fact);
        }
        let context = self.exception_context()?;
        let width = vlk_arch::arch::pointer_bytes(self.program.image().isa);
        let mut record_bytes = vec![0; if width == 8 { 152 } else { 80 }];
        put(&mut record_bytes, 0, u64::from(exception.code), 4);
        put(
            &mut record_bytes,
            if width == 8 { 16 } else { 12 },
            self.address,
            width,
        );
        if let Some((address, write)) = exception.access {
            put(&mut record_bytes, if width == 8 { 24 } else { 16 }, 2, 4);
            put(
                &mut record_bytes,
                if width == 8 { 32 } else { 20 },
                u64::from(write),
                width,
            );
            put(
                &mut record_bytes,
                if width == 8 { 40 } else { 24 },
                address,
                width,
            );
        }
        let record = self.allocate(record_bytes.len() as u64);
        if record == 0 {
            return Err(Stop::Error("SEH record allocation failed".to_owned()));
        }
        self.store_bytes(record, &record_bytes)?;
        let handled = if self.program.image().isa == Isa::I386 {
            self.windows_exception_chain(record, context.address)
        } else {
            self.windows_exception_table(record, context.address)
        };
        self.windows_state_mut().exception_active = false;
        match handled {
            Ok(true) => self.resume_exception(context.address, &context.bytes, &context.supported),
            Ok(false) => Err(Stop::Error(format!(
                "unhandled Windows exception 0x{:08x}: {}",
                exception.code, exception.message
            ))),
            Err(Stop::Exception(exception)) => Err(Stop::Error(format!(
                "SEH dispatch failed: {}",
                exception.message
            ))),
            Err(stop) => Err(stop),
        }
    }

    fn windows_exception_chain(&mut self, record: u64, context: u64) -> Result<bool, Stop> {
        let teb = self.machine.register(vlk_arch::arch::x86::FS_BASE);
        let mut frame = self.machine.load(teb, 4);
        self.memory_error()?;
        let mut visited = FxHashSet::default();
        let stack_end = self.machine.load(teb + 4, 4);
        let stack_start = self.machine.load(teb + 8, 4);
        while frame != u64::from(u32::MAX) {
            if frame < stack_start
                || frame.checked_add(8).is_none_or(|end| end > stack_end)
                || frame & 3 != 0
                || !visited.insert(frame)
                || visited.len() > 128
            {
                return Err(Stop::Error(format!(
                    "invalid SEH registration chain at 0x{frame:x}"
                )));
            }
            self.check_memory_range(frame, 8, /* write */ false)?;
            let handler = self.machine.load(frame + 4, 4);
            let result =
                self.windows_invoke(handler, &[record, frame, context, 0], Convention::Cdecl)?;
            match result as u32 {
                0 => return Ok(true),
                1 => {
                    frame = self.machine.load(frame, 4);
                    self.memory_error()?;
                }
                value => return Err(Stop::Error(format!("unsupported SEH disposition {value}"))),
            }
        }
        Ok(false)
    }
}
