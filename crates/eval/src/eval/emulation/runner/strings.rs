mod paths;
mod returns;

use rustc_hash::FxHashMap;
use serde::Serialize;
use std::cell::LazyCell;
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::time::Instant;

use crate::emulation::Options;
use vlk_analysis::ssa::ranges::Fact;
use vlk_base::error::Result;
use vlk_ir::ir::{BinOp, Expr};
use vlk_program::program::Program;
use vlk_prototypes::prototypes::Prototype;
use vlk_types::types::{CType, CallKind, Convention};

use super::{Runner, Stop};
use crate::eval::registers::RegisterFile;
use crate::eval::written::Written;

const READ: u8 = 1;
const TRANSFORMED: u8 = 2;
const LITERAL: u8 = 4;
/// Written by the function searched itself, not by one that it calls.
const INLINE: u8 = 8;
/// Copied from memory that holds a value of the code itself.
const COPIED: u8 = 16;
/// Of a register that the function searched itself wrote since its last call.
pub(super) const SET: u8 = 32;
const MAX_BUFFER_BYTES: u64 = 4096;
const MAX_MEMORY_BYTES: usize = 65536;

const MAX_STRINGS: usize = 64;
/// Ten for each byte of a buffer that is looked at.
const MAX_STATEMENTS: usize = 50_000;

#[derive(Default)]
pub(super) struct Recovery {
    pub(super) function: u64,
    pub(super) registers: RegisterFile<u8>,
    memory: Written<MemoryByte>,
    written: usize,
    writes: Vec<Write>,
    /// How many of them were looked through for texts that have their size beside them.
    counted: usize,
    results: Vec<DecodedString>,
    pub(super) depth: usize,
    returns: FxHashMap<usize, returns::ReturnAddress>,
    choices: paths::Choices,
    /// The code that earlier runs lifted, until this one takes it over.
    pub(super) lifted: super::Lifted,
}

#[derive(Clone, Copy, Default)]
struct MemoryByte {
    zeros: u8,
    ones: u8,
    origin: u8,
}

impl MemoryByte {
    fn value(self) -> Fact {
        Fact::bits(!0xff | u64::from(self.zeros), self.ones.into()).unwrap_or(Fact::TOP)
    }

    /// The origin of what is read of it.
    fn read(self) -> u8 {
        let copied = if constructed(self.origin) { COPIED } else { 0 };
        READ | self.origin & TRANSFORMED | copied
    }
}

/// Whether a byte of this origin is a value of the code itself, in its place or copied.
fn constructed(origin: u8) -> bool {
    origin & (LITERAL | READ) == LITERAL || origin & (COPIED | TRANSFORMED) == COPIED
}

/// A byte that was written, with what was there before.
struct Write {
    at: u64,
    byte: Option<MemoryByte>,
    held: Option<u8>,
}

/// A call of the function that is searched, before it runs.
pub(super) struct Candidate {
    arguments: Vec<Option<u64>>,
    first_write: usize,
}

/// For a byte that was written by the code looked at, the value before where it is known.
type Before<'a> = dyn Fn(&Recovery, u64) -> Option<Option<u64>> + 'a;

fn inline(recovery: &Recovery, at: u64) -> Option<Option<u64>> {
    let byte = recovery.memory.get(at)?;
    (byte.origin & INLINE != 0).then_some(None)
}

/// A byte that the function or one that it called wrote.
fn written(recovery: &Recovery, at: u64) -> Option<Option<u64>> {
    recovery.memory.get(at).map(|_| None)
}

/// Who wrote the bytes that are looked through for text, and where.
#[derive(Clone, Copy)]
struct Source<'a> {
    decoder: u64,
    target: Option<u64>,
    site: u64,
    arguments: &'a [Option<u64>],
}

/// Where a text begins, and how many bytes it has where something tells; else a zero ends it.
struct Place {
    start: u64,
    size: Option<u64>,
}

impl From<u64> for Place {
    fn from(start: u64) -> Self {
        Self { start, size: None }
    }
}

/// Strings `function` decodes within its step budget; an error once
/// `deadline` passes, never a shorter list.
pub fn recover_strings(
    program: &Program,
    function: u64,
    deadline: Option<Instant>,
) -> Result<Vec<DecodedString>> {
    let image = program.image();
    if image.go {
        return Ok(Vec::new());
    }
    let mut results = Vec::new();
    let mut choices = paths::Choices::default();
    let mut lifted = super::Lifted::default();
    let mut left = MAX_STATEMENTS;
    loop {
        let options = Options {
            step_limit: left,
            ..Options::default()
        };
        let recovery = Recovery {
            function,
            results,
            choices,
            lifted,
            ..Recovery::default()
        };
        let run =
            super::run_with_recovery(program, function, &options, deadline, Some(recovery), None);
        vlk_base::deadline::passed(deadline)?;
        let Ok(mut run) = run else {
            return Ok(Vec::new());
        };
        if matches!(run.stopped, Stop::Return) {
            run.runner.observe_inline();
        }
        left = left.saturating_sub(run.runner.steps);
        let recovery = run.runner.recovery.expect("automatic execution state");
        (results, choices, lifted) = (recovery.results, recovery.choices, run.runner.lifted);
        if left == 0 || results.len() >= MAX_STRINGS || !choices.again() {
            return Ok(results);
        }
    }
}

impl Runner<'_> {
    pub(super) fn recovery_load(
        &self,
        address: u64,
        width: u8,
        signed: bool,
    ) -> Result<Fact, Stop> {
        if width == 0 || width > 8 {
            return Err(Stop::Error("invalid load width".to_owned()));
        }
        let recovery = self.recovery.as_ref().expect("automatic execution state");
        let memory = &self.machine.space;
        if !memory.check(address, u64::from(width), /* write */ false) {
            return {
                self.memory_error()?;
                Err(Stop::Error("invalid memory read".to_owned()))
            };
        }
        let mut zeros = 0;
        let mut ones = 0;
        for offset in 0..u64::from(width) {
            let at = address + offset;
            let fact = if let Some(byte) = recovery.memory.get(at) {
                byte.value()
            } else if let Some(byte) = self.machine.memory.get(at) {
                Fact::constant(u64::from(byte))
            } else if self.program.image().section_at(at).is_some() {
                Fact::constant(u64::from(memory.byte(at)))
            } else {
                Fact::TOP
            };
            let place = self.machine.place(offset, width) * 8;
            zeros |= (fact.zeros & 255) << place;
            ones |= (fact.ones & 255) << place;
        }
        let fact = Fact::bits(zeros, ones)
            .unwrap_or(Fact::TOP)
            .truncate(u32::from(width) * 8);
        if signed {
            Ok(fact.sign_extend(u32::from(width) * 8))
        } else {
            Ok(fact)
        }
    }

    pub(super) fn recovery_store(
        &mut self,
        address: u64,
        width: u8,
        fact: Fact,
        origin: u8,
    ) -> Result<(), Stop> {
        if width == 0 || width > 8 {
            return Err(Stop::Error("invalid store width".to_owned()));
        }
        if !self
            .machine
            .space
            .check(address, u64::from(width), /* write */ true)
        {
            return self.memory_error();
        }
        let recovery = self.recovery.as_mut().expect("automatic execution state");
        let origin = origin | if recovery.depth == 0 { INLINE } else { 0 };
        if recovery.written.saturating_add(usize::from(width)) > MAX_MEMORY_BYTES
            || recovery.writes.len().saturating_add(usize::from(width)) > 200_000
        {
            return Err(Stop::Error("automatic decoding memory limit".to_owned()));
        }
        for offset in 0..u64::from(width) {
            let byte = stored_byte(fact, self.machine.place(offset, width));
            let previous = recovery.memory.insert(
                address + offset,
                MemoryByte {
                    zeros: byte.zeros as u8,
                    ones: byte.ones as u8,
                    origin,
                },
            );
            recovery.writes.push(Write {
                at: address + offset,
                byte: previous,
                held: self.machine.memory.get(address + offset),
            });
            recovery.written += usize::from(previous.is_none());
            if let Some(value) = byte.singleton() {
                self.machine.memory.insert(address + offset, value as u8);
            } else {
                self.machine.memory.remove(address + offset);
            }
        }
        Ok(())
    }

    /// Copies bytes with what is known of them.
    pub(super) fn recovery_copy(&mut self, from: u64, to: u64, length: u64) -> Result<(), Stop> {
        self.check_memory_range(from, length, /* write */ false)?;
        self.check_memory_range(to, length, /* write */ true)?;
        let recovery = self.recovery.as_ref().expect("automatic execution state");
        let bytes: Vec<(Fact, u8)> = (0..length)
            .map(|offset| {
                let held = recovery.memory.get(from + offset);
                let fact = self.recovery_load(from + offset, 1, false)?;
                Ok((fact, held.map_or(READ, MemoryByte::read)))
            })
            .collect::<Result<_, Stop>>()?;
        for (at, (fact, origin)) in (to..).zip(bytes) {
            self.tick()?;
            self.recovery_store(at, 1, fact, origin)?;
        }
        Ok(())
    }

    pub(super) fn origin(&self, expression: &Expr) -> u8 {
        let Some(recovery) = &self.recovery else {
            return 0;
        };
        match expression {
            Expr::Const(..) => LITERAL,
            Expr::Reg { index, .. } => recovery.registers.get(*index).unwrap_or(0) & !SET,
            Expr::Load { addr, width, .. } => {
                let Ok(address) = self.eval(addr) else {
                    return 0;
                };
                let bytes = (0..u64::from(*width)).filter_map(|offset| {
                    let stored = recovery.memory.get(address.checked_add(offset)?);
                    Some(stored.map_or(READ, MemoryByte::read))
                });
                bytes.fold(READ, |origin, byte| origin | byte)
            }
            Expr::SignExtend { value, .. } => self.origin(value),
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            } => {
                let constant = match (lhs.as_ref(), rhs.as_ref()) {
                    (other, Expr::Const(mask, _)) | (Expr::Const(mask, _), other) => {
                        Some((mask, other))
                    }
                    _ => None,
                };
                if let Some((mask, other)) = constant {
                    return if mask & 255 == 0 {
                        LITERAL
                    } else {
                        self.origin(other)
                    };
                }
                self.origin(lhs) | self.origin(rhs)
            }
            Expr::Bin {
                op: BinOp::Or,
                lhs,
                rhs,
                ..
            } => {
                let left_origin = self.origin(lhs);
                let right_origin = self.origin(rhs);
                let mut origin = left_origin | right_origin;
                if left_origin & READ != 0 && right_origin & READ != 0 {
                    origin |= TRANSFORMED;
                }
                origin
            }
            Expr::Bin {
                op: BinOp::Shl,
                lhs,
                rhs,
                ..
            } => {
                if let Expr::Const(shift, _) = rhs.as_ref()
                    && *shift >= 8
                {
                    return LITERAL;
                }
                self.origin(lhs)
            }
            Expr::Bin {
                op: BinOp::Shr | BinOp::Sar,
                lhs,
                ..
            } => self.origin(lhs),
            _ => {
                let mut origin = 0;
                for child in vlk_ir::ir::visit::children(expression) {
                    origin |= self.origin(child);
                }
                if origin & READ != 0 {
                    origin |= TRANSFORMED;
                }
                origin
            }
        }
    }

    fn is_buffer_pointer(&self, value: u64) -> bool {
        let top = crate::eval::stack_top(self.program.image().isa);
        (top.saturating_sub(65536)..top).contains(&value)
            || (self.heap.base..self.heap.base.saturating_add(crate::emulation::HEAP_SIZE))
                .contains(&value)
            || self
                .program
                .image()
                .section_at(value)
                .is_some_and(|s| s.loaded && !s.executable)
    }

    /// Whether the run wrote the byte at `address`, or may have.
    pub(super) fn is_recorded(&self, address: u64) -> bool {
        let recovery = self.recovery.as_ref();
        recovery.is_some_and(|recovery| recovery.memory.contains(address))
    }

    fn on_stack(&self, address: u64) -> bool {
        let top = crate::eval::stack_top(self.program.image().isa);
        (top.saturating_sub(65536)..top).contains(&address)
    }

    fn known_arguments(
        &self,
        count: usize,
        convention: Convention,
        kind: CallKind,
    ) -> Vec<Option<u64>> {
        (0..count)
            .map(|index| self.argument(index, convention, kind).ok())
            .collect()
    }

    pub(super) fn recovery_candidate(
        &self,
        convention: Convention,
        kind: CallKind,
    ) -> Option<Candidate> {
        let first_write = self.recovery.as_ref()?.writes.len();
        Some(Candidate {
            arguments: self.known_arguments(8, convention, kind),
            first_write,
        })
    }

    pub(super) fn finish_candidate(
        &mut self,
        candidate: Option<Candidate>,
        decoder: u64,
        site: u64,
        stack: u64,
    ) {
        let (Some(candidate), Some(recovery)) = (candidate, &self.recovery) else {
            return;
        };
        let image = self.program.image();
        let loaded = |at| {
            image.section_at(at)?;
            Some(u64::from(self.machine.space.byte(at)))
        };
        let mut written = BTreeMap::new();
        for write in &recovery.writes[candidate.first_write..] {
            if write.at >= stack || !self.on_stack(write.at) {
                let before = match write.byte {
                    Some(byte) => byte.value().singleton(),
                    None => write.held.map(u64::from).or_else(|| loaded(write.at)),
                };
                written.entry(write.at).or_insert(before);
            }
        }
        let source = Source {
            decoder,
            target: Some(decoder),
            site,
            arguments: &candidate.arguments,
        };
        self.observe(
            &source,
            &written.keys().copied().collect::<Vec<_>>(),
            &|_, at| written.get(&at).copied(),
        );
    }

    /// Looks for text that the function wrote itself and no call has used.
    fn observe_inline(&mut self) {
        let Some(recovery) = &self.recovery else {
            return;
        };
        let written = recovery.memory.sorted();
        let written: Vec<u64> = written
            .filter(|(_, byte)| byte.origin & INLINE != 0)
            .map(|(at, _)| at)
            .collect();
        let source = Source {
            decoder: recovery.function,
            target: None,
            site: self.address,
            arguments: &[],
        };
        self.observe(&source, &written, &inline);
    }

    /// Looks for text among the bytes at `written`.
    fn observe(&mut self, source: &Source, written: &[u64], before: &Before) {
        let mut runs: Vec<Range<u64>> = Vec::new();
        for &at in written {
            match runs.last_mut() {
                Some(run) if run.end == at => run.end += 1,
                _ => runs.push(at..at + 1),
            }
        }
        let mut seen: Vec<Range<u64>> = Vec::new();
        for &start in source.arguments.iter().flatten() {
            if !self.is_buffer_pointer(start) {
                continue;
            }
            self.observe_text(source, start.into(), before, &runs, &mut seen, &|| false);
        }
        for run in &runs {
            let mut start = run.start;
            while start < run.end {
                if let Some(text) = seen.iter().find(|text| text.contains(&start)) {
                    start = text.end;
                    continue;
                }
                match self.observe_text(source, start.into(), before, &runs, &mut seen, &|| false) {
                    Some(end) => start = end,
                    None => break,
                }
            }
        }
        self.observe_counted(source, written, before);
    }

    /// Looks for the texts that a pointer and the size beside it tell of, one of which is
    /// among the bytes at `written`.
    fn observe_counted(&mut self, source: &Source, written: &[u64], before: &Before) {
        let word = vlk_arch::arch::pointer_bytes(self.program.image().isa);
        let bytes = u64::from(word);
        for &at in written.iter().filter(|at| at.is_multiple_of(bytes)) {
            // The capacity of the buffer may stand between the two.
            for (back, size) in [(0, 1), (0, 2), (1, 0), (2, 0)] {
                let Some(pointer) = at.checked_sub(back * bytes) else {
                    continue;
                };
                let read = |at| self.recovery_load(at, word, false).ok()?.singleton();
                let Some(start) = read(pointer).filter(|start| self.is_buffer_pointer(*start))
                else {
                    continue;
                };
                let Some(size) =
                    read(at + size * bytes).filter(|size| (4..=MAX_BUFFER_BYTES).contains(size))
                else {
                    continue;
                };
                let place = Place {
                    start,
                    size: Some(size),
                };
                self.observe_text(source, place, before, &[], &mut Vec::new(), &|| false);
            }
        }
    }

    /// Takes the text at `start` where the bytes that `before` knows make up half of it or
    /// more, and gives the address after it where there is any.
    fn observe_text(
        &mut self,
        source: &Source,
        Place { start, size }: Place,
        before: &Before,
        runs: &[Range<u64>],
        seen: &mut Vec<Range<u64>>,
        literal: &dyn Fn() -> bool,
    ) -> Option<u64> {
        let recovery = self.recovery.as_ref()?;
        if (start..start.saturating_add(16)).all(|at| before(recovery, at).is_none()) {
            return None;
        }
        let place = Place { start, size };
        let bytes = self.text_bytes(&place, |at| {
            self.recovery_load(at, 1, false).ok()?.singleton()
        });
        let (encoding, text) = decode_text(&bytes)?;
        let counted = size;
        let (size, terminator) = if encoding == "utf16le" {
            (text.encode_utf16().count() as u64 * 2, 2)
        } else {
            (text.len() as u64, 1)
        };
        if counted.is_some_and(|counted| counted != size) {
            return None;
        }
        let terminator = if counted.is_some() { 0 } else { terminator };
        let end = start + size;
        let origins = (start..end).filter_map(|at| {
            before(recovery, at)?;
            Some(recovery.memory.get(at)?.origin)
        });
        let (mut transformed, mut built) = (0, 0);
        for origin in origins {
            transformed += u64::from(origin & TRANSFORMED != 0);
            built += u64::from(constructed(origin));
        }
        if transformed * 2 < size && !(built == size && literal()) {
            return None;
        }
        let earlier = self.text_bytes(&place, |at| match before(recovery, at) {
            Some(before) => before,
            None => self.recovery_load(at, 1, false).ok()?.singleton(),
        });
        let unchanged = decode_text(&earlier).is_some_and(|(_, earlier)| earlier == text);
        let after = end + terminator;
        let run = runs.iter().find(|run| run.contains(&(end - 1)));
        let clean = (after..run.map_or(after, |run| run.end)).all(|at| {
            let byte = self.recovery_load(at, 1, false).ok();
            byte.and_then(Fact::singleton)
                .is_some_and(|byte| byte == 0 || matches!(byte, 9 | 10 | 13 | 0x20..=0x7e))
        });
        if !clean {
            return None;
        }
        seen.push(start..after);
        let length = source.arguments.iter().position(|&a| a == Some(start));
        let key = length.and_then(|index| {
            let rest = &source.arguments[index + 1..];
            let length = rest.iter().position(|value| {
                value.is_some_and(|value| (1..=MAX_BUFFER_BYTES).contains(&value))
            })?;
            rest.get(length + 1).copied().flatten()
        });
        let string = DecodedString {
            addr: start,
            function: recovery.function,
            site: source.site,
            decoder: source.decoder,
            decoder_name: self
                .program
                .image()
                .functions
                .get(&source.decoder)
                .and_then(|f| f.name.clone()),
            key,
            stack: self.on_stack(start),
            encoding,
            text,
            evidence: Vec::new(),
            target: source.target,
        };
        let recovery = self.recovery.as_mut()?;
        if !unchanged && recovery.results.len() < MAX_STRINGS {
            let known = recovery.results.iter().any(|known| {
                // What a call showed is not told again at the end of the function.
                (known.addr, &known.text) == (string.addr, &string.text)
                    && (string.target.is_none()
                        || (known.site, known.decoder) == (string.site, string.decoder))
            });
            if !known {
                recovery.results.push(string);
            }
        }
        Some(after)
    }

    /// The bytes at `place` up to the first that `byte` does not know or that ends a text.
    fn text_bytes(&self, place: &Place, byte: impl Fn(u64) -> Option<u64>) -> Vec<u8> {
        let mut bytes: Vec<u8> = Vec::new();
        let size = place.size.unwrap_or(MAX_BUFFER_BYTES);
        let end = place.start.saturating_add(size);
        let ended = (place.size.is_some()).then_some([0; 2]);
        for at in (place.start..end)
            .map_while(byte)
            .chain(ended.into_iter().flatten())
        {
            bytes.push(at as u8);
            // UTF-16 needs two zero bytes on a code-unit boundary.
            if at == 0
                && (bytes.get(1).is_some_and(|byte| *byte != 0)
                    || (bytes.len() % 2 == 0 && bytes[bytes.len() - 2] == 0))
            {
                break;
            }
        }
        bytes
    }

    pub(super) fn recover_inline(&mut self, target: u64, convention: Convention, kind: CallKind) {
        let Some(function) = self.recovery.as_ref().map(|recovery| recovery.function) else {
            return;
        };
        let image = self.program.image();
        let reached = image.reached(target);
        let named = image.functions.get(&reached);
        let name = (image.imports.get(&reached))
            .or_else(|| named.and_then(|function| function.name.as_ref()))
            .map(|s| s.trim_start_matches('_').split('@').next().unwrap_or(s));
        let parser = match name {
            Some(name @ ("strtok" | "strtok_r" | "strsep")) => Some(name),
            Some(name @ ("strtol" | "strtoul" | "strtoll" | "strtoull")) => Some(name),
            Some(name @ ("sscanf" | "vsscanf" | "scanf")) => Some(name),
            _ => None,
        };
        if let Some(evidence) = parser {
            let mut buffers = Vec::new();
            for index in 0..4 {
                if let Ok(pointer) = self.argument(index, convention, kind) {
                    buffers.push(pointer);
                }
            }
            if let Some(recovery) = self.recovery.as_mut() {
                for string in &mut recovery.results {
                    let length = if string.encoding == "utf16le" {
                        string.text.encode_utf16().count() as u64 * 2
                    } else {
                        string.text.len() as u64
                    };
                    if buffers.iter().any(|pointer| {
                        *pointer >= string.addr && pointer.saturating_sub(string.addr) < length
                    }) && !string.evidence.iter().any(|v| v == evidence)
                    {
                        string.evidence.push(evidence.to_owned());
                    }
                }
            }
        }
        let places: Vec<u64> = self.recovery.as_mut().map_or_else(Vec::new, |recovery| {
            let from = std::mem::replace(&mut recovery.counted, recovery.writes.len());
            recovery
                .writes
                .get(from..)
                .unwrap_or_default()
                .iter()
                .map(|write| write.at)
                .collect()
        });
        let prototype = LazyCell::new(|| vlk_prototypes::prototypes::for_image(name?, image));
        let arguments = self.known_arguments(4, convention, kind);
        let source = Source {
            decoder: function,
            target: Some(target),
            site: self.address,
            arguments: &[],
        };
        // What the return of a function that was called showed is not told again.
        let called = Source {
            target: None,
            ..source
        };
        for (index, pointer) in arguments.into_iter().enumerate() {
            let Some(pointer) = pointer.filter(|pointer| self.is_buffer_pointer(*pointer)) else {
                continue;
            };
            let literal = || prototype.is_some_and(|prototype| reads_text(prototype, index));
            let mut observe = |source, before: &Before| {
                let place = pointer.into();
                self.observe_text(source, place, before, &[], &mut Vec::new(), &literal)
            };
            if observe(&source, &inline).is_none() && literal() {
                observe(&called, &written);
            }
        }
        self.observe_counted(&called, &places, &written);
    }
}

/// Whether the function takes text that it only reads as the argument `index`.
fn reads_text(prototype: &Prototype, index: usize) -> bool {
    match prototype.params.get(index) {
        Some(CType::Pointer(to)) => {
            to.is_const() && to.named_with(|word| matches!(word, "char" | "wchar_t"))
        }
        Some(_) => false,
        None => prototype.variadic && !prototype.scans,
    }
}

fn stored_byte(fact: Fact, offset: u64) -> Fact {
    Fact::bits(fact.zeros >> (offset * 8), fact.ones >> (offset * 8))
        .unwrap_or(Fact::TOP)
        .truncate(8)
}

/// A terminated string observed after a decoder returns or before a string use.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct DecodedString {
    #[serde(serialize_with = "vlk_base::addr::serialize")]
    pub addr: u64,
    /// Function containing the call or inline decoding instructions.
    #[serde(serialize_with = "vlk_base::addr::serialize")]
    pub function: u64,
    /// Instruction at the decoder call or the subsequent string use.
    #[serde(serialize_with = "vlk_base::addr::serialize")]
    pub site: u64,
    /// Function that produced the bytes; the containing function for inline code.
    #[serde(serialize_with = "vlk_base::addr::serialize")]
    pub decoder: u64,
    pub decoder_name: Option<String>,
    /// Constant argument immediately after the buffer length, when available.
    pub key: Option<u64>,
    pub stack: bool,
    /// Strictly validated encoding: UTF-8 or little-endian UTF-16.
    pub encoding: &'static str,
    /// Recovered text, excluding its terminator.
    pub text: String,
    /// Parsing operations that consumed this buffer.
    pub evidence: Vec<String>,
    #[serde(skip)]
    pub target: Option<u64>,
}

/// Whether the characters past ASCII are of one script, as those of other data read as text
/// seldom are. Punctuation and symbols go with any.
fn one_script(text: &str) -> bool {
    let scripts = text.chars().filter_map(|c| match c {
        '\0'..='\u{7f}' | '\u{2000}'..='\u{2bff}' | '\u{1f000}'.. => None,
        '\u{80}'..='\u{36f}' | '\u{1e00}'..='\u{1eff}' => Some(0),
        '\u{370}'..='\u{3ff}' | '\u{1f00}'..='\u{1fff}' => Some(1),
        '\u{2e80}'..='\u{ffff}' => Some(2),
        _ => Some(3 + (u32::from(c) >> 8)),
    });
    scripts.collect::<BTreeSet<u32>>().len() <= 1
}

/// The text `bytes` hold up to their terminator, with its encoding, when
/// it reads as text.
pub(crate) fn decode_text(bytes: &[u8]) -> Option<(&'static str, String)> {
    let printable = |text: &str| {
        text.chars().count() >= 4
            && text
                .chars()
                .all(|c| !c.is_control() || matches!(c, '\n' | '\r' | '\t'))
            && one_script(text)
    };
    if let Some(end) = bytes.iter().position(|byte| *byte == 0)
        && let Ok(text) = std::str::from_utf8(&bytes[..end])
        && printable(text)
    {
        return Some(("utf8", text.to_owned()));
    }
    // Small floats read as these ideographs, which are rare in text.
    let rare = |text: &str| text.chars().any(|c| matches!(c, '\u{3400}'..='\u{4dbf}'));
    let mut units = Vec::new();
    for pair in bytes.as_chunks::<2>().0 {
        let unit = u16::from_le_bytes([pair[0], pair[1]]);
        if unit == 0 {
            return match String::from_utf16(&units) {
                Ok(text) if printable(&text) && !rare(&text) => Some(("utf16le", text)),
                _ => None,
            };
        }
        units.push(unit);
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_smt::smt::Proofs;

    #[test]
    fn text_requires_a_terminator_and_valid_printable_characters() {
        assert_eq!(decode_text(b"hello\0").unwrap().1, "hello");
        assert!(decode_text(b"hello").is_none());
        assert!(decode_text(b"abc\0").is_none());
        assert!(decode_text(b"ab\x01cd\0").is_none());
        assert!(decode_text(&[0xff, 0xff, 0xff, 0]).is_none());
        let wide: Vec<u8> = "wide sample\0"
            .encode_utf16()
            .flat_map(u16::to_le_bytes)
            .collect();
        assert_eq!(
            decode_text(&wide).unwrap(),
            ("utf16le", "wide sample".to_owned())
        );
        assert!(decode_text(&[0, 0xd8, 0, 0]).is_none());
        for (text, one) in [
            ("caf\u{e9} \u{153}uvre\u{2026}\0", true),
            ("7\u{384}\u{141}usd\0", false),
        ] {
            assert_eq!(decode_text(text.as_bytes()).is_some(), one, "{text}");
        }
        let floats: Vec<u8> = [0.5_f32, 0.25, 0.75]
            .iter()
            .flat_map(|float| (float.to_bits() | 0x5d).to_le_bytes())
            .chain([0, 0])
            .collect();
        assert!(decode_text(&floats).is_none());
    }

    #[test]
    fn smt_stored_byte_facts_contain_every_permitted_input() {
        if !Proofs::available() {
            return;
        }
        let mut proofs = Proofs::default();
        for fact in [
            Fact::TOP,
            Fact::width(32),
            Fact::constant(0x1234_5678_90ab_cdef),
            Fact::bits(0x8040_2010_0804_0201, 0x0102_0408_1020_4080).unwrap(),
        ] {
            for offset in 0..8 {
                let byte = stored_byte(fact, offset);
                let input = format!(
                    "(and (= (bvand r0 {}) {}) (= (bvand r0 {}) {}))",
                    vlk_smt::smt::constant(fact.ones),
                    vlk_smt::smt::constant(fact.ones),
                    vlk_smt::smt::constant(fact.zeros),
                    vlk_smt::smt::constant(0)
                );
                let value = format!(
                    "(bvand (bvlshr r0 {}) {})",
                    vlk_smt::smt::constant(offset * 8),
                    vlk_smt::smt::constant(255)
                );
                let output = format!(
                    "(and (= (bvand {value} {}) {}) (= (bvand {value} {}) {}))",
                    vlk_smt::smt::constant(byte.ones),
                    vlk_smt::smt::constant(byte.ones),
                    vlk_smt::smt::constant(byte.zeros),
                    vlk_smt::smt::constant(0)
                );
                proofs.predicate(
                    format!("stored byte {offset} {fact:?}"),
                    &format!("(=> {input} {output})"),
                    "true",
                );
            }
        }
        proofs.check();
    }
}
