mod domain;
pub(crate) mod hooks;
mod imports;
pub(crate) mod io;
mod reads;
mod repeated;
mod strings;
pub use repeated::Repeated;
pub use strings::DecodedString;
pub use strings::recover_strings;
mod values;
mod windows;
pub use windows::{ENTRY, library_of};

use crate::eval::arguments::{self, Argument};
use rustc_hash::{FxHashMap, FxHashSet};
use std::cell::OnceCell;
use std::collections::BTreeMap;
use std::rc::Rc;
use std::sync::Arc;
use std::time::{Duration, Instant};
use vlk_arch::arch::RegisterIndex;

use crate::emulation::places::Places;
use crate::emulation::{HEAP_SIZE, Memory, Options, Report, invalid};
use vlk_analysis::ssa::ranges::Fact;
use vlk_base::error::Result;
use vlk_base::target::Isa;
use vlk_ir::ir::{Call, CallOutput, Expr, RegRef, ReturnInstruction, Stmt, StmtKind, Trap};
use vlk_loader::loader::Image;
use vlk_program::program::{Code, FLAGS, Program};
use vlk_prototypes::prototypes::syscalls;
use vlk_types::types::{CallKind, Convention};

use crate::eval::flat::{self, Around, End, Flat, Target};
use crate::eval::machine::Machine;
use crate::eval::registers::RegisterFile;
use crate::eval::written::Written;

/// The most code lifted at once. The step limit does not count lifting, so
/// this bounds what one step can cost.
const MAX_CODE_SIZE: u64 = 1 << 16;

/// The most steps in a function that a packed program restored and calls before it jumps to
/// the entry.
const CALLED_STEPS: usize = 1 << 16;

/// Standard input, and what the program wrote to the standard streams.
struct Console {
    input: Vec<u8>,
    position: usize,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
}

struct Heap {
    base: u64,
    next: u64,
    /// The sizes of the live blocks.
    allocations: BTreeMap<u64, u64>,
}

struct Network {
    /// What the other side sends, and how much of it the program received.
    peer: Vec<u8>,
    position: usize,
    sockets: FxHashMap<u64, SocketState>,
}

#[derive(Default)]
struct Lifted {
    /// By address and whether the caller reads the flags it leaves.
    code: FxHashMap<(u64, bool), Rc<Runnable>>,
    /// Code the program wrote, with the bytes it was lifted from.
    written: FxHashMap<(u64, bool), (Vec<u8>, Rc<Runnable>)>,
}

struct Runnable {
    code: Arc<Code>,
    /// The blocks as they run while every value is known, each made when it first does.
    flat: Vec<OnceCell<Flat>>,
}

impl Runnable {
    fn new(code: Arc<Code>) -> Rc<Self> {
        let flat = code.blocks.iter().map(|_| OnceCell::new()).collect();
        Rc::new(Self { code, flat })
    }
}

struct Runner<'a> {
    files: crate::eval::stdio::Files<u8>,
    streams: [u64; 3],
    console: Console,
    heap: Heap,
    network: Network,
    lifted: Lifted,
    machine: Machine<Memory<'a>>,
    facts: RegisterFile<Fact>,
    program: &'a Program,
    options: &'a Options,
    deadline: Option<Instant>,
    steps: usize,
    instructions: u64,
    clock_offset: u64,
    address: u64,
    /// Where the call that runs returns to; none where no instruction makes it.
    next: Option<u64>,
    ends: FxHashSet<u64>,
    trace: Vec<String>,
    process: crate::eval::library::process::Process<u64>,
    anti_analysis: Vec<String>,
    random: crate::eval::random::Random,
    cxx: Rc<crate::eval::cxx::Library>,
    return_cleanup: u64,
    /// Whether the code that makes the next call reads the flags it leaves.
    reads_returned_flags: bool,
    errno_address: u64,
    /// Where the memory that `sbrk` gives starts and ends.
    data_end: Option<(u64, u64)>,
    resource_limits: FxHashMap<u32, (u64, u64)>,
    locale: Option<u64>,
    recovery: Option<strings::Recovery>,
    windows: Option<windows::Process>,
    api_calls: Vec<crate::emulation::ApiCall>,
    unpacking: Option<UnpackEnd>,
    /// The first function called that the program wrote.
    called: Option<u64>,
    /// How many calls of such functions have not returned.
    in_called: usize,
    step_limit: usize,
    /// Where the operations of a statement put their results.
    places: Vec<u64>,
    executed: Places,
}

/// What ends a run that recovers a packed program.
#[derive(Clone, Copy, PartialEq, Eq)]
enum UnpackEnd {
    Address(u64),
    /// A jump to code the program wrote. What it calls before, such as the functions a
    /// Windows program has run before its entry, is run.
    WrittenCode,
    WrittenCodeAt(u64),
}

#[derive(Debug)]
enum Stop {
    Return,
    Exit,
    End,
    Trap,
    StackCheckFail,
    Abort,
    Steps,
    Time,
    UnpackAddress,
    WrittenCode,
    Error(String),
    Exception(windows::seh::Exception),
    Resume(u64),
    /// The function ended in a jump to this one.
    Jump(u64),
    ThreadExit(u32),
}

#[derive(Clone, Copy)]
struct SocketState {
    listening: bool,
    connected: bool,
    bound: bool,
}

pub(crate) fn physical_registers(isa: Isa) -> Vec<RegisterIndex> {
    match isa {
        Isa::X86_64 => (0..82).collect(),
        Isa::I386 => (0..8).chain(16..82).collect(),
        Isa::AArch64 => (0..97).collect(),
        Isa::Arm32 => (0..16).chain(64..96).collect(),
        Isa::RiscV32 | Isa::RiscV64 => (0..31).chain(32..64).collect(),
        Isa::Mips32 | Isa::Mips64 => (0..74).collect(),
        Isa::PowerPc | Isa::PowerPc64 => (0..vlk_arch::arch::powerpc::V0 + 64).collect(),
        Isa::Wasm32 => (0..=vlk_arch::arch::wasm::SP).collect(),
        Isa::Unsupported => Vec::new(),
    }
}

/// Runs from `start`. A `deadline` that passes is an error, so a caller's
/// time never shows up as a report; only a time limit the options ask for
/// does, as the reason "time limit".
pub(crate) fn run(
    program: &Program,
    start: u64,
    options: &Options,
    deadline: Option<Instant>,
) -> Result<Report> {
    let limit = time_limit(options.time_limit_ms, deadline)?;
    let report = run_with_recovery(program, start, options, limit, None, None).map(Run::report);
    vlk_base::deadline::passed(deadline)?;
    report
}

pub fn run_bounded(
    program: &Program,
    start: u64,
    options: &Options,
    deadline: Option<Instant>,
) -> Result<Report> {
    run_with_recovery(program, start, options, deadline, None, None).map(Run::report)
}

pub(crate) fn run_for_unpack(
    program: &Program,
    start: u64,
    options: &Options,
    unpack: &crate::unpack::Options,
) -> Result<Report> {
    let limit = time_limit(unpack.time_limit_ms, None)?;
    let run = |end| {
        let unpack = Some((end, unpack.memory_limit));
        run_with_recovery(program, start, options, limit, None, unpack)
    };
    let end = unpack.stop_address.as_deref();
    let end = end.and_then(vlk_base::addr::parse);
    let first = run(end.map_or(UnpackEnd::WrittenCode, UnpackEnd::Address))?;
    let run = match (first.ready.runner.called, &first.stopped) {
        (None, _) | (_, Stop::WrittenCode) => first,
        // Nothing but that call leads to the code the program restored.
        (Some(called), _) => run(UnpackEnd::WrittenCodeAt(called))?,
    };
    Ok(run.report())
}

/// The earlier of `deadline` and the end of a requested time limit.
fn time_limit(milliseconds: Option<u64>, deadline: Option<Instant>) -> Result<Option<Instant>> {
    let Some(milliseconds) = milliseconds else {
        return Ok(deadline);
    };
    let Some(limit) = Instant::now().checked_add(Duration::from_millis(milliseconds)) else {
        return Err(invalid("timeLimitMs overflows the clock"));
    };
    Ok(Some(deadline.map_or(limit, |end| end.min(limit))))
}

/// A run that has not started.
struct Ready<'a> {
    runner: Runner<'a>,
    before: Written,
    stack: u64,
    physical: Vec<RegisterIndex>,
}

/// A run that stopped, with what it started from.
struct Run<'a> {
    ready: Ready<'a>,
    stopped: Stop,
}

fn run_with_recovery<'a>(
    program: &'a Program,
    start: u64,
    options: &'a Options,
    deadline: Option<Instant>,
    recovery: Option<strings::Recovery>,
    unpack: Option<(UnpackEnd, usize)>,
) -> Result<Run<'a>> {
    let mut ready = ready(program, start, options, deadline, recovery, unpack)?;
    let runner = &mut ready.runner;
    let started = if runner.recovery.is_some() {
        Ok(())
    } else {
        runner.windows_callbacks(windows::TlsReason::ProcessAttach)
    };
    let stopped = match started {
        Ok(()) => runner.execute(start, 0),
        Err(stop) => stop,
    };
    Ok(Run { ready, stopped })
}

fn ready<'a>(
    program: &'a Program,
    start: u64,
    options: &'a Options,
    deadline: Option<Instant>,
    mut recovery: Option<strings::Recovery>,
    unpack: Option<(UnpackEnd, usize)>,
) -> Result<Ready<'a>> {
    let image = program.image();
    if image.isa == Isa::Unsupported {
        return Err(invalid("execution requires a supported architecture"));
    }
    let big_endian = image.byte_order() == Some(object::Endianness::Big);
    if big_endian && unpack.is_some() {
        return Err(invalid("unpacking requires a little-endian program"));
    }
    let tls_base = match &options.tls_base {
        Some(word) => Some(word.value()?),
        None => None,
    };
    let memory = match unpack {
        Some((_, memory_limit)) => Memory::for_unpack(image, tls_base, memory_limit),
        None => Memory::with_tls(image, tls_base),
    }
    .map_err(invalid)?;
    let heap_base = memory.heap_base;
    let Some(errno_address) = memory.tls_base.checked_add(crate::emulation::ERRNO) else {
        return Err(invalid("errno address overflows"));
    };
    let mut machine = Machine::new(memory, image.isa, big_endian);
    let physical = physical_registers(image.isa);
    let stack = initialize_registers(&mut machine, image, options, &physical)?;
    let width = vlk_arch::arch::pointer_bytes(image.isa);
    let arguments = options.arguments.iter().map(vlk_base::addr::Word::value);
    let arguments = arguments.collect::<Result<Vec<u64>>>()?;
    initialize_arguments(&mut machine, program, start, &arguments, stack, width)?;
    let mut ends = FxHashSet::default();
    for end in &options.end {
        ends.insert(image.code_address(end.value()?));
    }
    let input = match &options.stdin {
        Some(input) => input.bytes()?,
        None => Vec::new(),
    };
    let socket_peer = match &options.socket_peer {
        Some(peer) => peer.bytes()?,
        None => Vec::new(),
    };
    let heap_next = reserved_heap_end(&machine, options, heap_base)?;
    let files = process_files(image, options);
    let mut runner = Runner {
        files: match crate::eval::stdio::Files::new(files) {
            Ok(files) => files,
            Err(error) => return Err(invalid(error)),
        },
        streams: [0; 3],
        console: Console {
            input,
            position: 0,
            stdout: Vec::new(),
            stderr: Vec::new(),
        },
        heap: Heap {
            base: heap_base,
            next: heap_next,
            allocations: BTreeMap::new(),
        },
        network: Network {
            peer: socket_peer,
            position: 0,
            sockets: FxHashMap::default(),
        },
        lifted: recovery
            .as_mut()
            .map(|recovery| std::mem::take(&mut recovery.lifted))
            .unwrap_or_default(),
        machine,
        facts: RegisterFile::default(),
        program,
        options,
        deadline,
        steps: 0,
        instructions: 0,
        clock_offset: 0,
        address: image.code_address(start),
        ends,
        trace: Vec::new(),
        process: crate::eval::library::process::Process::new(0),
        anti_analysis: Vec::new(),
        random: crate::eval::random::Random::of(image.format),
        cxx: Rc::default(),
        return_cleanup: 0,
        reads_returned_flags: false,
        next: None,
        errno_address,
        data_end: None,
        resource_limits: FxHashMap::default(),
        locale: None,
        recovery,
        windows: None,
        api_calls: Vec::new(),
        unpacking: unpack.map(|(end, _)| end),
        called: None,
        in_called: 0,
        step_limit: options.step_limit,
        places: Vec::new(),
        executed: Places::default(),
    };
    if let Err(error) = runner.initialize_windows() {
        return Err(invalid(error));
    }
    initialize_memory(&mut runner.machine, options)?;
    if let Err(error) = runner.initialize_io(start, stack) {
        return Err(invalid(error));
    }
    let before = runner.machine.memory.clone();
    if unpack.is_some() {
        runner.machine.space.clear_writes();
    }
    if runner.recovery.is_some() {
        let sp = vlk_arch::arch::stack_pointer(image.isa);
        for &register in &physical {
            if register != sp {
                runner.facts.insert(register, Fact::TOP);
            }
        }
        if let Some(index) = vlk_arch::arch::link_register(image.isa) {
            runner.assign_fact(
                RegRef {
                    index,
                    width: width * 8,
                },
                Fact::constant(0),
            );
        } else {
            runner.machine.store(stack, 0, width);
        }
    }
    Ok(Ready {
        runner,
        before,
        stack,
        physical,
    })
}

impl Run<'_> {
    fn report(self) -> Report {
        let Run { ready, stopped } = self;
        let Ready {
            runner,
            before,
            stack,
            physical,
        } = ready;
        runner.report(stopped, &before, stack, &physical)
    }
}

fn reserved_heap_end(
    machine: &Machine<Memory<'_>>,
    options: &Options,
    heap_base: u64,
) -> Result<u64> {
    let mut heap_next = heap_base;
    for (address, _) in machine.memory.iter() {
        if (heap_base..heap_base + HEAP_SIZE).contains(&address) {
            heap_next = heap_next.max(address + 1);
        }
    }
    for write in &options.memory {
        let address = write.address.value()?;
        let size = write
            .bytes
            .as_ref()
            .map_or(u64::from(write.width.unwrap_or(0)), |bytes| {
                bytes.len() as u64
            });
        let end = address.saturating_add(size);
        if size != 0 && address < heap_base + HEAP_SIZE && end > heap_base {
            heap_next = heap_next.max(end.min(heap_base + HEAP_SIZE));
        }
    }
    Ok(heap_next)
}

/// The files of the options, with process status files for a program that
/// is not a Windows one.
fn process_files(image: &Image, options: &Options) -> BTreeMap<String, Vec<u8>> {
    let mut files = options.files.clone();
    if image.format != vlk_base::target::Format::Pe {
        let tracer_process_id = if options.anti_analysis.debugger_present {
            options.anti_analysis.tracer_process_id
        } else {
            0
        };
        let status = format!(
            "Name:\tprogram\nState:\tR (running)\nPid:\t1000\nPPid:\t{}\nTracerPid:\t{}\nUid:\t1000\t1000\t1000\t1000\nGid:\t1000\t1000\t1000\t1000\n",
            options.anti_analysis.parent_process_id, tracer_process_id
        );
        files
            .entry("/proc/self/status".to_owned())
            .or_insert_with(|| status.into_bytes());
        files.entry("/proc/self/maps".to_owned()).or_insert_with(|| {
        b"00400000-00401000 r-xp 00000000 00:00 0 [program]\n7fff0000-80000000 rw-p 00000000 00:00 0 [stack]\n".to_vec()
    });
    }
    files
}

fn initialize_registers(
    machine: &mut Machine<Memory<'_>>,
    image: &Image,
    options: &Options,
    physical: &[RegisterIndex],
) -> Result<u64> {
    for &register in physical {
        machine.registers.insert(register, 0);
    }
    if matches!(image.isa, Isa::X86_64 | Isa::I386) {
        // The C calling conventions enter with the direction flag clear.
        machine
            .registers
            .insert(vlk_analysis::lift::execution::DIRECTION, 0);
    }
    let sp = vlk_arch::arch::stack_pointer(image.isa);
    let width = vlk_arch::arch::pointer_bytes(image.isa);
    let stack = crate::eval::entry_stack(image.isa);
    machine.registers.insert(sp, stack);
    let memory = &machine.space;
    let initial = match crate::emulation::tls::initial(image, memory, options.canary.as_ref()) {
        Ok(initial) => initial,
        Err(error) => return Err(invalid(error)),
    };
    if let Some(register) = crate::emulation::tls::register(image) {
        machine.registers.insert(register, memory.tls_base);
    }
    machine.memory.extend(initial);
    for (name, word) in &options.registers {
        let found = physical
            .iter()
            .find(|&&index| vlk_ir::ir::reg_name(image.isa, index, 64) == *name);
        let Some(&index) = found else {
            return Err(invalid(format!("unknown full register name: {name}")));
        };
        let value = word.value()?;
        machine.assign(
            RegRef {
                index,
                width: if width == 4 && index < 16 { 32 } else { 64 },
            },
            value,
        );
    }
    Ok(machine.register(sp))
}

fn initialize_arguments(
    machine: &mut Machine<Memory<'_>>,
    program: &Program,
    start: u64,
    arguments: &[u64],
    stack: u64,
    width: u8,
) -> Result<()> {
    let image = program.image();
    let abi = vlk_analysis::lift::convention_of(program, start);
    if image.go && !arguments.is_empty() {
        return Err(invalid(
            "Go arguments require explicit registers and memory",
        ));
    }
    for (index, &value) in arguments.iter().enumerate() {
        match arguments::on_entry(image.isa, abi, index, stack).map_err(invalid)? {
            Argument::Register(index) => {
                let width = width * 8;
                machine.assign(RegRef { index, width }, value);
            }
            Argument::Stack(address) => machine.store(address, value, width),
        }
    }
    Ok(())
}

fn initialize_memory(machine: &mut Machine<Memory<'_>>, options: &Options) -> Result<()> {
    let mut total = 0usize;
    for write in &options.memory {
        let address = write.address.value()?;
        let bytes = match (&write.bytes, &write.value, write.width) {
            (Some(bytes), None, None) => bytes.clone(),
            (None, Some(value), Some(width @ (1 | 2 | 4 | 8))) => {
                let value = value.value()?;
                machine.bytes_of(value, width)
            }
            _ => {
                return Err(invalid(
                    "memory write needs bytes, or value and width (1, 2, 4, 8)",
                ));
            }
        };
        total = total.saturating_add(bytes.len());
        if total > HEAP_SIZE as usize {
            return Err(invalid("initial memory writes exceed 16 MiB"));
        }
        if !machine
            .space
            .check(address, bytes.len() as u64, /* write */ true)
        {
            break;
        }
        for (offset, byte) in bytes.into_iter().enumerate() {
            machine.memory.insert(address + offset as u64, byte);
        }
    }
    if let Some(fault) = machine.space.take_fault() {
        return Err(invalid(format!("initial state: {}", fault.message)));
    }
    Ok(())
}

impl Runner<'_> {
    fn unpack_stop(&mut self, address: u64) -> Option<Stop> {
        let address = self.program.image().code_address(address);
        self.address = address;
        match self.unpacking? {
            UnpackEnd::Address(end) if end == address => return Some(Stop::UnpackAddress),
            UnpackEnd::WrittenCodeAt(end) if end == address && self.written(address) => {
                return Some(Stop::WrittenCode);
            }
            UnpackEnd::WrittenCode
                if self.in_called == 0
                    && self.written(address)
                    && !self.passing_code(address)
                    && !self.patched(address) =>
            {
                return Some(Stop::WrittenCode);
            }
            _ => {}
        }
        self.executed.insert(address, 1);
        None
    }

    fn written(&self, address: u64) -> bool {
        self.machine.space.was_written(address)
    }

    /// Whether `address` is in memory the program mapped while it ran: code
    /// it wrote there runs on the way to the code it restores, which is in
    /// the image, the heap or a program it mapped.
    fn passing_code(&self, address: u64) -> bool {
        self.unpacking.is_some()
            && !crate::unpack::mapped(self.program.image())
                .iter()
                .any(|section| section.vaddr <= address && address - section.vaddr < section.size)
            && !self.machine.space.in_heap(address)
            && self.windows_mapped_program(address).is_none()
    }

    /// Whether code that ran at `address` was changed since: no code the program restored.
    fn patched(&self, address: u64) -> bool {
        self.executed.contains(address)
    }

    /// The bytes from `address` as they are now, where the program wrote them or its file
    /// has them.
    fn current_bytes(&self, address: u64, limit: u64) -> Vec<u8> {
        let image = self.program.image();
        let mut bytes = Vec::new();
        let mut file: &[u8] = &[];
        let end = address.saturating_add(limit);
        for at in address..end {
            if !self.written(at) && file.is_empty() {
                file = image.bytes_from(at, end - at).unwrap_or_default();
            }
            let of_file = file.split_off_first();
            match self.machine.memory.get(at).or(of_file.copied()) {
                Some(byte) => bytes.push(byte),
                None => break,
            }
        }
        bytes
    }

    fn lift_written(
        &mut self,
        address: u64,
        returns_flags: bool,
    ) -> std::result::Result<Rc<Runnable>, Stop> {
        let bytes = self.current_bytes(address, MAX_CODE_SIZE);
        if let Some((known, code)) = self.lifted.written.get(&(address, returns_flags))
            && *known == bytes
        {
            return Ok(Rc::clone(code));
        }
        let blocks = match vlk_analysis::lift::lift_written_for_execution(
            self.program,
            address,
            &bytes,
            returns_flags,
        ) {
            Ok(blocks) => blocks,
            Err(error) => return Err(Stop::Error(error.to_string())),
        };
        let code = Runnable::new(Arc::new(Code::new(blocks)));
        self.lifted
            .written
            .insert((address, returns_flags), (bytes, Rc::clone(&code)));
        Ok(code)
    }

    fn report(
        mut self,
        stopped: Stop,
        before: &Written,
        stack: u64,
        physical: &[RegisterIndex],
    ) -> Report {
        let observed = self.machine.space.observed_reads.borrow().clone();
        self.anti_analysis.extend(observed);
        let (mut reason, mut error) = match stopped {
            Stop::Return => ("return", None),
            Stop::Exit => ("exit", None),
            Stop::End => ("end address", None),
            Stop::StackCheckFail => ("stack check failed", None),
            Stop::Abort => ("abort", None),
            Stop::Trap => ("trap", None),
            Stop::Steps => ("step limit", None),
            Stop::Time => ("time limit", None),
            Stop::UnpackAddress => ("requested address", None),
            Stop::WrittenCode => ("written code reached", None),
            Stop::Error(error) => (
                "error",
                Some(format!("instruction 0x{:x}: {error}", self.address)),
            ),
            Stop::Exception(exception) => (
                "error",
                Some(format!(
                    "instruction 0x{:x}: unhandled Windows exception 0x{:08x}: {}",
                    self.address, exception.code, exception.message
                )),
            ),
            Stop::Resume(address) => (
                "error",
                Some(format!("unhandled Windows continuation at 0x{address:x}")),
            ),
            Stop::Jump(_) => unreachable!("a jump goes on at its target"),
            Stop::ThreadExit(code) => (
                "error",
                Some(format!("unhandled Windows thread exit {code}")),
            ),
        };
        if self.program.image().isa == Isa::Arm32 {
            let pc = if reason == "return" {
                self.register_fact(14, 32)
                    .ok()
                    .and_then(Fact::singleton)
                    .map(|value| value & !1)
            } else {
                Some(self.address)
            };
            match pc {
                Some(pc) => self.assign_fact(
                    RegRef {
                        index: 15,
                        width: 32,
                    },
                    Fact::constant(pc),
                ),
                None => self.assign_fact(
                    RegRef {
                        index: 15,
                        width: 32,
                    },
                    Fact::TOP,
                ),
            }
        }
        let mut registers = BTreeMap::new();
        for &register in physical {
            let value = self
                .register_fact(register, 64)
                .ok()
                .and_then(Fact::singleton);
            registers.insert(
                vlk_ir::ir::reg_name(self.program.image().isa, register, 64),
                value.map_or_else(|| "unknown".to_owned(), vlk_base::addr::format),
            );
        }
        let memory = self.machine.space.changes(before, &self.machine.memory);
        let written_regions = self.machine.space.written_regions();
        let reads = match self.read_results() {
            Ok(reads) => reads,
            Err(message) => {
                reason = "error";
                error = Some(match error {
                    Some(cause) => format!("{cause}; post-run read: {message}"),
                    None => format!("post-run read: {message}"),
                });
                Vec::new()
            }
        };
        let mut files = self.files.committed.clone();
        if self.program.image().format != vlk_base::target::Format::Pe {
            for path in ["/proc/self/status", "/proc/self/maps"] {
                if !self.options.files.contains_key(path) {
                    files.remove(path);
                }
            }
        }
        let windows_exports = self.windows_exports();
        let mapped_program = self.windows_mapped_program(self.address);
        Report {
            files,
            stdout: String::from_utf8_lossy(&self.console.stdout).into_owned(),
            stderr: String::from_utf8_lossy(&self.console.stderr).into_owned(),
            reads,
            registers,
            return_value: self
                .register_fact(vlk_arch::arch::RETURN, 64)
                .ok()
                .and_then(Fact::singleton)
                .map_or_else(|| "unknown".to_owned(), vlk_base::addr::format),
            memory,
            steps: self.steps,
            reason: reason.to_owned(),
            address: vlk_base::addr::format(self.address),
            error,
            trace: self.trace,
            heap_base: vlk_base::addr::format(self.heap.base),
            heap_size: HEAP_SIZE,
            stack_pointer: vlk_base::addr::format(stack),
            anti_analysis: self.anti_analysis,
            api_calls: self.api_calls,
            written_regions,
            executed: self.executed,
            windows_exports,
            mapped_program,
        }
    }

    fn check_deadline(&self) -> std::result::Result<(), Stop> {
        match self.deadline {
            Some(deadline) if Instant::now() >= deadline => Err(Stop::Time),
            _ => Ok(()),
        }
    }

    fn tick(&mut self) -> std::result::Result<(), Stop> {
        if self.steps.is_multiple_of(1024) {
            self.check_deadline()?;
        }
        if self.steps >= self.step_limit {
            return Err(Stop::Steps);
        }
        self.steps += 1;
        Ok(())
    }

    fn memory_error(&self) -> std::result::Result<(), Stop> {
        let Some(super::memory::Fault { message, access }) = self.machine.space.take_fault() else {
            return Ok(());
        };
        Err(if self.windows.is_some() && access.is_some() {
            Stop::Exception(windows::seh::Exception {
                code: 0xc0000005,
                access,
                message,
            })
        } else {
            Stop::Error(message)
        })
    }

    fn eval(&self, expression: &Expr) -> std::result::Result<u64, Stop> {
        if let Some(value) = self.known_value(expression)? {
            return Ok(value);
        }
        self.value_fact(expression)?
            .singleton()
            .ok_or_else(|| Stop::Error("read of an undefined register".to_owned()))
    }

    /// The value of an expression, where it reads no register without one.
    fn known_value(&self, expression: &Expr) -> std::result::Result<Option<u64>, Stop> {
        if !self.facts.is_empty() || self.recovery.is_some() {
            return Ok(None);
        }
        let registers = &self.machine.registers;
        let unknown = vlk_ir::ir::visit::reads_any(expression, |index| !registers.contains(index));
        if unknown {
            return Ok(None);
        }
        self.machine_value(expression).map(Some)
    }

    /// Every PowerPC comparison copies the summary overflow bit, which a call
    /// leaves unknown, into a bit of the condition register.
    fn is_condition_bit(&self, register: RegisterIndex) -> bool {
        use vlk_arch::arch::powerpc::{CR0, SLOTS};
        matches!(self.program.image().isa, Isa::PowerPc | Isa::PowerPc64)
            && (CR0..SLOTS).contains(&register)
    }

    fn machine_value(&self, expression: &Expr) -> std::result::Result<u64, Stop> {
        let result = self.machine.eval(expression);
        self.memory_error()?;
        match result {
            Ok(value) => Ok(value),
            Err("division by zero") if self.windows.is_some() => Err(self.windows_divide_fault()),
            Err(error) => Err(Stop::Error(error.to_owned())),
        }
    }

    fn lift(
        &mut self,
        address: u64,
        returns_flags: bool,
    ) -> std::result::Result<Rc<Runnable>, Stop> {
        if self.unpacking.is_some() && self.written(address) {
            return self.lift_written(address, returns_flags);
        }
        if let Some(code) = self.lifted.code.get(&(address, returns_flags)) {
            return Ok(Rc::clone(code));
        }
        let size = match code_range(self.program.image(), address, &self.ends) {
            Ok(size) => size,
            Err(message) => return Err(Stop::Error(message)),
        };
        let mut targets = self.ends.clone();
        targets.retain(|target| *target >= address && *target - address <= size);
        let code = vlk_analysis::lift::code_for_execution(
            self.program,
            address,
            size,
            &targets,
            returns_flags,
        )
        .map_err(|error| Stop::Error(error.to_string()))?;
        self.check_deadline()?;
        let code = Runnable::new(code);
        self.lifted
            .code
            .insert((address, returns_flags), Rc::clone(&code));
        Ok(code)
    }

    fn execute(&mut self, address: u64, mut depth: usize) -> Stop {
        let pointer = vlk_arch::arch::stack_pointer(self.program.image().isa);
        let mut stack = self.machine.register(pointer);
        let called = depth;
        let returns_flags = std::mem::take(&mut self.reads_returned_flags);
        let mut target = address;
        loop {
            let stopped = match self.execute_code(target, depth, returns_flags) {
                Ok(next) | Err(Stop::Jump(next)) => {
                    stack = stack.max(self.machine.register(pointer));
                    // What a function jumps to is not its own code.
                    depth = called + 1;
                    target = next;
                    continue;
                }
                Err(Stop::Exception(exception)) if self.recovery.is_some() => {
                    Stop::Error(exception.message)
                }
                Err(Stop::Exception(exception)) => match self.windows_exception(exception) {
                    Ok(target) => Stop::Resume(target),
                    Err(stop) => stop,
                },
                Err(stop) => stop,
            };
            match stopped {
                Stop::Resume(address) if self.machine.register(pointer) <= stack => {
                    target = address;
                }
                stop => return stop,
            }
        }
    }

    /// Runs the code around `address` until it jumps out of it, and returns
    /// where to.
    fn execute_code(
        &mut self,
        address: u64,
        depth: usize,
        returns_flags: bool,
    ) -> std::result::Result<u64, Stop> {
        if let Some(recovery) = &mut self.recovery {
            recovery.depth = depth;
        }
        if depth > 128 {
            return Err(Stop::Error("call depth exceeds 128".to_owned()));
        }
        if let Some(stop) = self.unpack_stop(address) {
            return Err(stop);
        }
        if self
            .ends
            .contains(&self.program.image().code_address(address))
        {
            return Err(Stop::End);
        }
        self.check_deadline()?;
        if self.steps >= self.step_limit {
            return Err(Stop::Steps);
        }
        self.recovery_entry(depth)?;
        let lifted = self.lift(self.program.image().code_address(address), returns_flags)?;
        let code = &*lifted.code;
        let of_file = self.unpacking.is_some() && !self.written(address);
        // A list of operations looks at nothing between its instructions.
        let takes_flat = self.recovery.is_none() && !self.options.trace && self.ends.is_empty();
        let mut index = 0;
        while let Some(block) = code.blocks.get(index) {
            if self.ends.contains(&block.start) {
                self.address = block.start;
                return Err(Stop::End);
            }
            let mut next = index + 1;
            let flat = takes_flat.then(|| {
                lifted.flat[index].get_or_init(|| {
                    let image = self.program.image();
                    Flat::of(block, image.isa, |target| match code.block_at(target) {
                        // On ARM, and to an imported function, a jump may lead elsewhere.
                        Some(block)
                            if image.isa != Isa::Arm32 && !image.imports.contains_key(&target) =>
                        {
                            Target::Block(block)
                        }
                        _ => Target::Address(target),
                    })
                })
            });
            let runs_flat = flat.filter(|flat| self.runs_flat(flat, of_file));
            let mut place = 0;
            while let Some(statement) = block.stmts.get(place) {
                let mut jump = None;
                if let Some(flat) = runs_flat
                    && let Some(end) = self.run_flat(flat, place, of_file)?
                {
                    match end.jump {
                        Some(Target::Block(block)) => {
                            next = block;
                            break;
                        }
                        Some(Target::Address(target)) => jump = Some(target),
                        None if end.statement != place => {
                            place = end.statement;
                            continue;
                        }
                        None => {}
                    }
                }
                place += 1;
                if jump.is_none()
                    && let Some(address) = flat::instruction(statement)
                {
                    self.instructions = self.instructions.saturating_add(1);
                    self.address = address;
                    self.next = None;
                    if let Some(stop) = self.unpack_stop(address) {
                        return Err(stop);
                    }
                    // The program changed its code since.
                    if of_file && self.written(address) {
                        return Err(Stop::Jump(address));
                    }
                    if let Some(windows) = &mut self.windows {
                        windows.overwritten.clear();
                    }
                    if self.ends.contains(&address) {
                        return Err(Stop::End);
                    }
                    if self.steps >= self.step_limit {
                        return Err(Stop::Steps);
                    }
                    if self.options.trace {
                        self.trace.push(vlk_base::addr::format(address));
                    }
                    continue;
                }
                if jump.is_none() {
                    self.tick()?;
                    if matches!(statement.kind, StmtKind::Call(_)) {
                        self.reads_returned_flags = code.reads_returned_flags;
                        for index in FLAGS.into_iter().filter(|_| code.reads_returned_flags) {
                            self.machine.registers.remove(index);
                            self.facts.remove(index);
                        }
                    }
                    jump = self.statement(statement, depth)?;
                }
                if let Some(target) = jump {
                    let target = self.program.image().code_address(target);
                    if self.ends.contains(&target) {
                        self.address = target;
                        return Err(Stop::End);
                    }
                    if let Some(result) =
                        self.windows_call(target, None, None, CallKind::Tail, depth)
                    {
                        result?;
                        let value = Expr::reg(
                            vlk_arch::arch::RETURN,
                            vlk_arch::arch::pointer_bits(self.program.image().isa),
                        );
                        self.return_statement(&value, None, depth)?;
                        unreachable!("a return statement stops execution");
                    }
                    if self.program.image().isa == Isa::Arm32 {
                        let imported = self.imported_target(target)?;
                        if imported != target || self.program.image().imports.contains_key(&target)
                        {
                            self.call(
                                imported,
                                vlk_analysis::lift::convention_of(self.program, target),
                                CallKind::Tail,
                                depth,
                            )?;
                            return Err(Stop::Return);
                        }
                    }
                    let Some(index) = code.block_at(target) else {
                        return Ok(target);
                    };
                    next = index;
                    break;
                }
                self.memory_error()?;
            }
            if place == block.stmts.len()
                && let Some(flat) = flat
            {
                flat.ran.set(true);
            }
            index = next;
        }
        Err(Stop::Error("execution ran past the lifted code".to_owned()))
    }

    /// Whether the values and the code of a block let it run as a list of operations now.
    fn runs_flat(&self, flat: &Flat, of_file: bool) -> bool {
        self.machine.undefined.is_empty()
            && self.unpacking.is_none_or(|end| {
                let stops = match end {
                    UnpackEnd::WrittenCode => false,
                    UnpackEnd::Address(end) | UnpackEnd::WrittenCodeAt(end) => {
                        flat.addresses.contains(&end)
                    }
                };
                // Code that ran once is none that the program restored.
                flat.ran.get()
                    && !stops
                    && !(of_file && self.machine.space.any_written(&flat.addresses))
            })
    }

    /// Runs the statements from `statement` as operations as far as that goes.
    fn run_flat(
        &mut self,
        flat: &Flat,
        statement: usize,
        of_file: bool,
    ) -> std::result::Result<Option<End>, Stop> {
        let Some(end) = flat.end(statement) else {
            return Ok(None);
        };
        if self.steps + flat.count(statement..end).0 >= self.step_limit {
            return Ok(None);
        }
        let around = Around {
            unknown: &mut self.facts,
            places: &mut self.places,
            overwritten: (self.windows.as_mut()).map(|windows| &mut windows.overwritten),
            watched: (self.unpacking.is_some() && of_file).then_some(&flat.addresses),
        };
        let end = self.machine.run(flat, statement, around);
        self.machine.space.take_fault();
        let (statements, instructions) = flat.count(statement..end.statement);
        if instructions != 0 {
            self.instructions += instructions as u64;
            self.address = flat.address(end.statement - 1);
            self.next = None;
        }
        let steps = self.steps + statements;
        if steps / 1024 != self.steps / 1024 {
            self.check_deadline()?;
        }
        self.steps = steps;
        Ok(Some(end))
    }

    fn x86_instruction(&self) -> std::result::Result<iced_x86::Instruction, Stop> {
        if self.unpacking.is_some() && self.written(self.address) {
            let bytes = self.current_bytes(self.address, 15);
            return decoded_x86(self.program.image().isa, &bytes, self.address)
                .map_err(Stop::Error);
        }
        x86_instruction_at(self.program.image(), self.address).map_err(Stop::Error)
    }

    fn statement(
        &mut self,
        statement: &Stmt,
        depth: usize,
    ) -> std::result::Result<Option<u64>, Stop> {
        match &statement.kind {
            // No value, as in a register the x87 stack has freed: only a read is an error.
            StmtKind::Assign {
                dest,
                value:
                    Expr::Apply {
                        op: vlk_ir::ir::Operation::Undefined,
                        ..
                    },
                ..
            } => self.assign_fact(*dest, Fact::TOP),
            StmtKind::Assign { dest, value, .. } => {
                if let Expr::Load { addr, width, .. } = value
                    && !self.machine.undefined.is_empty()
                {
                    let address = self.eval(addr)?;
                    if self.machine.is_undefined(address, *width) {
                        self.assign_fact(*dest, Fact::TOP);
                        return Ok(None);
                    }
                }
                if let Some(value) = self.known_value(value)? {
                    self.assign_register(*dest, value);
                    return Ok(None);
                }
                let origin = self.origin(value);
                let fact = match self.value_fact(value) {
                    Err(Stop::Error(_)) if self.recovery.is_some() => Fact::TOP,
                    fact => fact?,
                };
                if self.recovery.is_none()
                    && !self.is_condition_bit(dest.index)
                    && (fact.zeros | fact.ones) & vlk_ir::ir::semantics::mask(u32::from(dest.width))
                        == 0
                {
                    return Err(Stop::Error("read of an undefined register".to_owned()));
                }
                self.assign_fact(*dest, fact);
                if let Some(recovery) = &mut self.recovery {
                    let set = if recovery.depth == 0 { strings::SET } else { 0 };
                    recovery.registers.insert(dest.index, origin | set);
                }
            }
            StmtKind::Store {
                addr, value, width, ..
            } => {
                let address = match self.eval(addr) {
                    Err(Stop::Error(_)) if self.is_searched() => return Ok(None),
                    address => address?,
                };
                if let Some(value) = self.known_value(value)? {
                    self.machine.store(address, value, *width);
                    return Ok(None);
                }
                let fact = match self.value_fact(value) {
                    Err(Stop::Error(_)) if self.recovery.is_some() => Fact::TOP,
                    fact => fact?,
                };
                if self.recovery.is_some() {
                    let origin = self.origin(value);
                    self.recovery_store(address, *width, fact, origin)?;
                } else {
                    let mask = vlk_ir::ir::semantics::mask(u32::from(*width) * 8);
                    match fact.singleton() {
                        Some(value) => self.machine.store(address, value, *width),
                        None if (fact.zeros | fact.ones) & mask == 0 => {
                            self.machine.store_undefined(address, *width);
                        }
                        None => {
                            return Err(Stop::Error("read of an undefined register".to_owned()));
                        }
                    }
                }
            }
            StmtKind::Brif {
                cond,
                width,
                lhs,
                rhs,
                target,
                ..
            } => {
                let bits = u32::from(*width);
                let values = self.eval(lhs).and_then(|lhs| Ok((lhs, self.eval(rhs)?)));
                let taken = match values {
                    Ok((lhs, rhs)) => crate::eval::holds(*cond, lhs, rhs, bits),
                    Err(stop @ Stop::Error(_)) => self.choose(2).ok_or(stop)? == 1,
                    Err(stop) => return Err(stop),
                };
                if taken {
                    return Ok(Some(*target));
                }
            }
            StmtKind::Br { target, .. } => return Ok(Some(*target)),
            StmtKind::BrIndirect { target, .. } => {
                return Ok(Some(self.eval(target)?));
            }
            StmtKind::Switch {
                width,
                index,
                cases,
                default,
                ..
            } => {
                let value = match self.eval(index) {
                    Err(stop @ Stop::Error(_)) => {
                        let side = self.choose(cases.len() + 1).ok_or(stop)?;
                        let target = cases.get(side).map(|(_, target)| *target).or(*default);
                        return Ok(Some(target.unwrap_or(cases[0].1)));
                    }
                    value => value?,
                };
                match vlk_ir::ir::semantics::case_taken(value, *width, cases, *default) {
                    Some(target) => return Ok(Some(target)),
                    None => return Err(Stop::Error("switch has no matching case".to_owned())),
                }
            }
            StmtKind::Ret { value, instruction } => {
                return self.return_statement(value, instruction.as_deref(), depth);
            }
            StmtKind::Call(call) => {
                let Call {
                    kind,
                    target,
                    through,
                    convention,
                    outputs,
                    next,
                    ..
                } = &**call;
                self.next = *next;
                let before = self.before_call();
                let called = self.call_statement(
                    *kind,
                    *target,
                    through.as_ref(),
                    *convention,
                    outputs,
                    depth,
                );
                match (called, before) {
                    (Err(Stop::Error(_)), Some(before)) => self.pass_over(before, call)?,
                    (called, _) => called?,
                }
            }
            StmtKind::ExceptionReturn => {
                return Err(Stop::Error(
                    "an exception return, which a process cannot run".to_owned(),
                ));
            }
            StmtKind::Trap(trap) => {
                let breakpoint = *trap == Trap::Breakpoint;
                if self.windows.is_some() && breakpoint {
                    return Err(Stop::Exception(windows::seh::Exception {
                        code: 0x80000003,
                        access: None,
                        message: "breakpoint".to_owned(),
                    }));
                }
                let handler = self.process.handler(5).copied();
                let signals = self.program.image().format == vlk_base::target::Format::Elf
                    && self.program.image().isa == Isa::X86_64;
                if let Some(handler) = handler.filter(|_| breakpoint && signals) {
                    let convention = vlk_analysis::lift::convention_of(self.program, handler);
                    let Some(&argument) = convention.arguments().first() else {
                        return Err(Stop::Error(
                            "SIGTRAP handler has no argument register".to_owned(),
                        ));
                    };
                    self.assign_fact(
                        RegRef {
                            index: argument,
                            width: 64,
                        },
                        Fact::constant(5),
                    );
                    self.call(handler, convention, CallKind::Invoke, depth)?;
                } else {
                    return Err(Stop::Trap);
                }
            }
            StmtKind::Unsupported { text, .. } => {
                if text.starts_with("undecodable") {
                    for word in text.split_whitespace() {
                        if word.starts_with("0x")
                            && let Some(address) = vlk_base::addr::parse(word.trim_end_matches(':'))
                        {
                            self.address = address;
                            break;
                        }
                    }
                }
                return Err(Stop::Error(format!("unsupported instruction: {text}")));
            }
            StmtKind::BrifFlags { .. } => {
                return Err(Stop::Error(
                    "branch depends on unavailable flags".to_owned(),
                ));
            }
            StmtKind::Machine {
                instruction:
                    vlk_ir::ir::MachineInstruction::ArmSystem {
                        register: 0x5e82,
                        write,
                    },
                inputs,
                outputs,
                ..
            } if self.program.image().isa == Isa::AArch64 => {
                let register = vlk_arch::arch::aarch64::TPIDR_EL0;
                if *write {
                    let value = self.eval(&inputs[0])?;
                    self.assign_fact(
                        RegRef {
                            index: register,
                            width: 64,
                        },
                        Fact::constant(value),
                    );
                } else {
                    let value = self.register_fact(register, 64)?;
                    self.assign_fact(outputs[0], value);
                }
            }
            StmtKind::Machine {
                instruction:
                    vlk_ir::ir::MachineInstruction::ArmSystem {
                        register: 0xdf02,
                        write: false,
                    },
                outputs,
                ..
            } if self.program.image().isa == Isa::AArch64 => {
                let value = self.clock_ticks();
                self.assign_fact(outputs[0], Fact::constant(value));
                self.anti_analysis.push("cntvct_el0".to_owned());
            }
            StmtKind::Machine {
                instruction: vlk_ir::ir::MachineInstruction::Rdtsc,
                outputs,
                ..
            }
            | StmtKind::Machine {
                instruction: vlk_ir::ir::MachineInstruction::Rdtscp,
                outputs,
                ..
            } if self.program.image().isa == Isa::X86_64
                || self.program.image().isa == Isa::I386 =>
            {
                let value = self.clock_ticks();
                self.assign_fact(outputs[0], Fact::constant(value));
                if outputs.len() > 1 {
                    self.assign_fact(outputs[1], Fact::constant(0));
                }
                self.anti_analysis.push(if outputs.len() > 1 {
                    "rdtscp".to_owned()
                } else {
                    "rdtsc".to_owned()
                });
            }
            StmtKind::Machine {
                instruction,
                inputs,
                outputs,
            } => {
                let carried_out = match self.access(instruction, inputs, outputs) {
                    Ok(false) => Err(Stop::Error(
                        "instruction requires external machine state".to_owned(),
                    )),
                    carried_out => carried_out,
                };
                match carried_out {
                    Err(Stop::Error(_)) if self.recovery.is_some() => {
                        self.lose_results(statement, outputs)?
                    }
                    carried_out => _ = carried_out?,
                }
            }
        }
        Ok(None)
    }

    fn call_statement(
        &mut self,
        kind: CallKind,
        target: Option<u64>,
        through: Option<&Expr>,
        convention: Convention,
        outputs: &[CallOutput],
        depth: usize,
    ) -> std::result::Result<(), Stop> {
        if kind == CallKind::Syscall {
            if self.program.image().format != vlk_base::target::Format::Elf
                || self.recovery.is_some()
            {
                return Err(Stop::Error(
                    "Linux syscalls require explicit ELF emulation".into(),
                ));
            }
            let evaluated = self.eval(&Expr::reg(convention.arguments()[0], 64))?;
            let called = syscalls::called(self.program.image().isa, convention, evaluated);
            let mut error = 0;
            let value = match called.map(|call| call.name) {
                Some("read") => self.system_io(
                    crate::eval::library::streams::Operation::Read,
                    convention,
                    kind,
                )?,
                Some("write") => self.system_io(
                    crate::eval::library::streams::Operation::Write,
                    convention,
                    kind,
                )?,
                Some("exit" | "exit_group") => return Err(Stop::Exit),
                Some("mprotect") => {
                    let address = self.argument(1, convention, kind)?;
                    let length = self.argument(2, convention, kind)?;
                    let access = self.argument(3, convention, kind)?;
                    error = u64::from(self.protect(address, length, access));
                    error.wrapping_neg()
                }
                name => {
                    return Err(Stop::Error(
                        crate::eval::library::process::unsupported_system_call(name, evaluated),
                    ));
                }
            };
            for register in convention.clobbered() {
                self.assign_fact(
                    RegRef {
                        index: register,
                        width: 64,
                    },
                    Fact::TOP,
                );
            }
            // Where a register of its own says whether the call failed, the
            // error number is given as it is.
            let results = match convention.results() {
                [result, .., failed] => vec![
                    (*result, if error == 0 { value } else { error }),
                    (*failed, u64::from(error != 0)),
                ],
                _ => vec![(0, value)],
            };
            for &(index, value) in &results {
                self.assign_fact(RegRef { index, width: 64 }, Fact::constant(value));
            }
            for output in outputs {
                if let Some(&(_, value)) = results
                    .iter()
                    .find(|(register, _)| *register == output.register)
                {
                    self.assign_fact(output.dest, Fact::constant(value));
                }
            }
            return Ok(());
        }
        let original = target;
        let target = self.call_target(target, through)?;
        if depth == 0 {
            self.recover_inline(target, convention, kind);
        }
        match self.windows_call(target, original, through, kind, depth) {
            Some(result) => result?,
            None => self.call(target, convention, kind, depth)?,
        }
        let mut values = Vec::new();
        for output in outputs {
            let value = self.register_fact(output.register, 64)?;
            values.push((
                output.dest,
                value,
                self.recovery
                    .as_ref()
                    .and_then(|r| r.registers.get(output.register))
                    .unwrap_or(0),
            ));
        }
        for (dest, value, origin) in values {
            self.assign_fact(dest, value);
            if let Some(recovery) = &mut self.recovery {
                recovery.registers.insert(dest.index, origin);
            }
        }
        Ok(())
    }

    fn call_target(
        &self,
        target: Option<u64>,
        through: Option<&Expr>,
    ) -> std::result::Result<u64, Stop> {
        let target = match target {
            Some(target) => target,
            None => {
                let Some(through) = through else {
                    return Err(Stop::Error("call target is unknown".to_owned()));
                };
                if let Expr::Load { addr, .. } = through
                    && let Expr::Const(slot, _) = addr.as_ref()
                    && self.program.image().imports.contains_key(slot)
                {
                    *slot
                } else {
                    self.eval(through)?
                }
            }
        };
        self.imported_target(target)
    }

    fn return_statement(
        &mut self,
        value: &Expr,
        instruction: Option<&ReturnInstruction>,
        depth: usize,
    ) -> std::result::Result<Option<u64>, Stop> {
        self.check_recovery_return(instruction, depth)?;
        let value = self.value_fact(value)?;
        if matches!(self.program.image().isa, Isa::X86_64 | Isa::I386) {
            let width = vlk_arch::arch::pointer_bytes(self.program.image().isa);
            let sp = vlk_arch::arch::stack_pointer(self.program.image().isa);
            let address = self.eval(&Expr::reg(sp, width * 8))?;
            self.machine.load(address, width);
            self.memory_error()?;
            let cleanup = instruction.map_or(self.return_cleanup, |by| u64::from(by.released));
            self.return_cleanup = cleanup;
            let Some(stack) = address
                .checked_add(u64::from(width))
                .and_then(|stack| stack.checked_add(cleanup))
            else {
                return Err(Stop::Error("return stack address overflows".to_owned()));
            };
            self.assign_register(
                RegRef {
                    index: sp,
                    width: width * 8,
                },
                stack,
            );
        }
        self.assign_fact(
            RegRef {
                index: vlk_arch::arch::RETURN,
                width: 64,
            },
            value,
        );
        Err(Stop::Return)
    }

    /// Whether memory has a value of its own for any of the `width` bytes at `slot`.
    fn overwritten(&self, slot: u64, width: u8) -> bool {
        (0..u64::from(width)).any(|offset| {
            let address = self.machine.byte_address(slot, offset);
            self.machine.memory.contains(address) || self.is_recorded(address)
        })
    }

    fn imported_target(&self, target: u64) -> std::result::Result<u64, Stop> {
        let width = vlk_arch::arch::pointer_bytes(self.program.image().isa);
        let mut slot = self
            .program
            .image()
            .imports
            .contains_key(&target)
            .then_some(target)
            .or_else(|| imports::arm32_slot(self.program.image(), target));
        if slot.is_none()
            && let Some(name) = self.cxx.stub(self.program.image(), target)
        {
            // An import called and used as a value has a slot for each, which hold the
            // same function until the program writes one of them.
            let slots = self.program.image().slots_of_import(name);
            if slots.len() > 1 && slots.iter().any(|slot| self.overwritten(*slot, width)) {
                return Err(Stop::Error(format!("multiple import slots match {name}")));
            }
            slot = slots.first().copied();
            if slot.is_none() {
                return Err(Stop::Error(format!("no import slot for {name}")));
            }
        }
        let Some(slot) = slot else {
            return Ok(target);
        };
        if !self.overwritten(slot, width) {
            return Ok(slot);
        }
        let value = if self.recovery.is_some() {
            let Some(value) = self.recovery_load(slot, width, false)?.singleton() else {
                return Err(Stop::Error(
                    "import target depends on unknown input".to_owned(),
                ));
            };
            value
        } else {
            self.machine.load(slot, width)
        };
        self.memory_error()?;
        Ok(value)
    }

    /// Leaves the value that the library function `name` returned where
    /// `convention` puts one of its declared type.
    fn library_result(&mut self, name: &str, convention: Convention, value: u64) {
        let place = crate::eval::results::place(name, self.program.image(), convention);
        self.external_result(convention, None);
        let Some(place) = place else {
            return;
        };
        let value = place.held(value);
        let width = vlk_arch::arch::pointer_bits(self.program.image().isa);
        for (index, &register) in place.registers.iter().enumerate() {
            self.assign_fact(
                RegRef {
                    index: register,
                    width,
                },
                Fact::constant(value >> (index * usize::from(width))),
            );
        }
    }

    fn external_result(&mut self, convention: Convention, value: Option<u64>) {
        if let Some(recovery) = &mut self.recovery {
            for register in convention.clobbered() {
                recovery.registers.remove(register);
            }
            recovery.registers.remove(vlk_arch::arch::RETURN);
        }
        for index in convention.clobbered() {
            self.assign_fact(RegRef { index, width: 64 }, Fact::TOP);
        }
        if let Some(value) = value {
            self.assign_fact(
                RegRef {
                    index: vlk_arch::arch::RETURN,
                    width: 64,
                },
                Fact::constant(value),
            );
        }
    }

    pub(super) fn clock_ticks(&self) -> u64 {
        self.instructions
            .saturating_mul(self.options.anti_analysis.clock_ticks_per_instruction)
            .saturating_add(self.clock_offset)
    }

    pub(super) fn advance_clock(&mut self, ticks: u64) -> bool {
        let Some(offset) = self.clock_offset.checked_add(ticks) else {
            return false;
        };
        self.clock_offset = offset;
        true
    }

    /// Puts the arguments of a call below `stack`, past what its callers may
    /// still use there, and moves the stack pointer to them.
    pub(super) fn place_arguments(
        &mut self,
        convention: Convention,
        arguments: &[u64],
        stack: u64,
    ) -> std::result::Result<(), Stop> {
        let isa = self.program.image().isa;
        let width = vlk_arch::arch::pointer_bytes(isa);
        let size = (arguments.len() as u64)
            .checked_mul(width.into())
            .and_then(|size| size.checked_add(256));
        let Some(stack) = size.and_then(|size| stack.checked_sub(size)) else {
            return Err(Stop::Error("callback stack underflows".to_owned()));
        };
        let stack = stack & !15;
        for (index, &value) in arguments.iter().enumerate() {
            let place = arguments::at_call(isa, convention, CallKind::Invoke, index, stack)
                .map_err(|error| Stop::Error(error.to_owned()))?;
            match place {
                Argument::Register(index) => {
                    let width = width * 8;
                    self.assign_fact(RegRef { index, width }, Fact::constant(value));
                }
                Argument::Stack(address) => {
                    self.check_memory_range(address, width.into(), true)?;
                    self.machine.store(address, value, width);
                    self.memory_error()?;
                }
            }
        }
        self.assign_fact(
            RegRef {
                index: vlk_arch::arch::stack_pointer(isa),
                width: width * 8,
            },
            Fact::constant(stack),
        );
        Ok(())
    }

    pub(super) fn call_callback(
        &mut self,
        target: u64,
        arguments: &[u64],
        depth: usize,
        bits: u8,
    ) -> std::result::Result<u64, Stop> {
        if self.recovery.is_some() {
            return Err(Stop::Error(
                "callbacks are unavailable during string recovery".to_owned(),
            ));
        }
        let convention = vlk_analysis::lift::convention_of(self.program, target);
        let isa = self.program.image().isa;
        let width = vlk_arch::arch::pointer_bits(isa);
        let stack_register = RegRef {
            index: vlk_arch::arch::stack_pointer(isa),
            width,
        };
        let old_stack = self.eval(&Expr::reg(stack_register.index, width))?;
        self.place_arguments(convention, arguments, old_stack)?;
        let result = self.call(target, convention, CallKind::Invoke, depth);
        self.assign_fact(stack_register, Fact::constant(old_stack));
        result?;
        self.eval(&Expr::reg(vlk_arch::arch::RETURN, bits))
    }

    fn call(
        &mut self,
        target: u64,
        convention: Convention,
        kind: CallKind,
        depth: usize,
    ) -> std::result::Result<(), Stop> {
        self.return_cleanup = 0;
        let name = self
            .program
            .image()
            .imports
            .get(&target)
            .map(String::as_str)
            .or_else(|| self.cxx.method(target))
            .or_else(|| self.cxx.local_name(self.program.image(), target));
        let returns = &self.options.call_returns;
        if !returns.is_empty()
            && let Some(value) = name
                .and_then(|name| returns.get(name))
                .or_else(|| returns.get(&vlk_base::addr::format(target)))
        {
            return match value.value() {
                Ok(value) => {
                    self.external_result(convention, Some(value));
                    Ok(())
                }
                Err(error) => Err(Stop::Error(error.to_string())),
            };
        }
        if let Some(name) = name {
            if let Some(call) = self.cxx.find(name)
                && (!matches!(call, crate::eval::cxx::Call::Unsupported)
                    || !self.options.skip_calls)
            {
                return match self.cxx(call, convention, kind) {
                    Ok(value) => {
                        self.external_result(convention, Some(value));
                        Ok(())
                    }
                    Err(Stop::Error(message)) => Err(Stop::Error(format!("{message}: {name}"))),
                    Err(stop) => Err(stop),
                };
            }
            if let Some(hook) = crate::eval::library::find(self.program.image().format, name) {
                let value = self.hook(hook, convention, kind, depth)?;
                self.library_result(name, convention, value);
                return Ok(());
            }
            if self.options.skip_calls {
                self.external_result(convention, Some(0));
                return Ok(());
            }
            return Err(Stop::Error(format!(
                "unhandled imported call {name} at 0x{target:x}; supply callReturns or skipCalls"
            )));
        }
        if self.options.skip_calls && !self.program.image().is_code(target) {
            // Code the program wrote there is reached, not a function to
            // pass over.
            if let Some(stop) = self.unpack_stop(target) {
                return Err(stop);
            }
            if !(self.written(target) && self.passing_code(target)) {
                self.external_result(convention, Some(0));
                return Ok(());
            }
        }
        // The first call of string recovery is watched until it returns.
        if kind == CallKind::Tail && (depth != 0 || self.recovery.is_none()) {
            return Err(Stop::Jump(target));
        }
        let sp = vlk_arch::arch::stack_pointer(self.program.image().isa);
        let old_sp = self.eval(&Expr::reg(
            sp,
            vlk_arch::arch::pointer_bits(self.program.image().isa),
        ))?;
        let candidate = if depth == 0 {
            self.recovery_candidate(convention, kind)
        } else {
            None
        };
        let pushed = if kind == CallKind::Invoke {
            convention.pushed_by_call() as u64
        } else {
            0
        };
        let Some(callee_sp) = old_sp.checked_sub(pushed) else {
            return Err(Stop::Error("call stack underflows".to_owned()));
        };
        self.assign_register(
            RegRef {
                index: sp,
                width: 64,
            },
            callee_sp,
        );
        if pushed != 0 {
            let next = self.next.unwrap_or(self.address);
            self.machine.store(callee_sp, next, pushed as u8);
            self.recovery_control_store(callee_sp, pushed as u8);
        }
        self.memory_error()?;
        let temporaries = self.machine.registers.take_temporaries();
        let facts = self.facts.take_temporaries();
        let origins = self.recovery.as_mut();
        let origins = origins.map(|recovery| recovery.registers.take_temporaries());
        let (caller, next) = (self.address, self.next);
        let reads_returned_flags = self.reads_returned_flags;
        let restored = kind == CallKind::Invoke
            && self.unpacking == Some(UnpackEnd::WrittenCode)
            && (self.in_called != 0
                || self.written(target) && !self.passing_code(target) && !self.patched(target));
        if restored {
            if self.in_called == 0 {
                self.called.get_or_insert(target);
                self.step_limit = (self.options.step_limit).min(self.steps + CALLED_STEPS);
            }
            self.in_called += 1;
        }
        let stopped = self.execute(target, depth + 1);
        if restored {
            self.in_called -= 1;
            if self.in_called == 0 {
                self.step_limit = self.options.step_limit;
            }
        }
        if !matches!(stopped, Stop::Return) {
            return Err(stopped);
        }
        self.address = caller;
        self.next = next;
        if let Some(recovery) = &mut self.recovery {
            recovery.depth = depth;
        }
        self.finish_candidate(candidate, target, caller, callee_sp);
        let flags = match reads_returned_flags {
            true => FLAGS.map(|index| Some((index, self.register_fact(index, 64).ok()?))),
            false => [None, None],
        };
        self.machine.registers.restore_temporaries(temporaries);
        self.facts.restore_temporaries(facts);
        for (index, value) in flags.into_iter().flatten() {
            self.assign_fact(RegRef { index, width: 64 }, value);
        }
        if let (Some(recovery), Some(origins)) = (&mut self.recovery, origins) {
            recovery.registers.restore_temporaries(origins);
            for &register in convention.arguments() {
                if let Some(origin) = recovery.registers.get(register) {
                    recovery.registers.insert(register, origin & !strings::SET);
                }
            }
        }
        self.assign_register(
            RegRef {
                index: sp,
                width: 64,
            },
            old_sp,
        );
        Ok(())
    }
}

pub(crate) fn x86_instruction_at(
    image: &Image,
    address: u64,
) -> std::result::Result<iced_x86::Instruction, String> {
    if image.section_at(address).is_none() {
        return Err(format!("unmapped instruction at 0x{address:x}"));
    }
    let Some(bytes) = image.bytes_from(address, 15) else {
        return Err(format!("missing instruction bytes at 0x{address:x}"));
    };
    decoded_x86(image.isa, bytes, address)
}

fn decoded_x86(
    isa: Isa,
    bytes: &[u8],
    address: u64,
) -> std::result::Result<iced_x86::Instruction, String> {
    let bits = vlk_arch::arch::x86::bits(isa);
    let instruction =
        iced_x86::Decoder::with_ip(bits, bytes, address, iced_x86::DecoderOptions::NONE).decode();
    if instruction.is_invalid() {
        return Err("invalid x86 instruction".to_owned());
    }
    Ok(instruction)
}

/// How many bytes from `address` are lifted as one piece of code: up to the
/// end of the bytes of its executable section the file holds, of the function
/// around it, and of the farthest of `ends` past it.
pub(crate) fn code_range(
    image: &Image,
    address: u64,
    ends: &FxHashSet<u64>,
) -> std::result::Result<u64, String> {
    let Some(section) = image.section_at(address) else {
        return Err(format!("unmapped code at 0x{address:x}"));
    };
    if !section.executable {
        return Err(format!("non-executable code at 0x{address:x}"));
    }
    let displacement = address - section.vaddr;
    let mut available = section.size.saturating_sub(displacement);
    if section.name == "PT_LOAD" {
        available = available.min(
            image
                .section_file_size(section)
                .saturating_sub(displacement),
        );
    }
    let mut size = image
        .functions
        .range(..=address)
        .next_back()
        .and_then(|(_, function)| {
            function
                .size
                .and_then(|size| function.addr.checked_add(size))
        })
        .filter(|end| *end > address)
        .or_else(|| {
            let following = address.checked_add(1)?;
            image
                .functions
                .range(following..)
                .next()
                .map(|(start, _)| *start)
        })
        .map_or(available, |end| available.min(end - address));
    if let Some(end) = ends.iter().filter(|end| **end > address).max() {
        size = size.min(*end - address);
    }
    if size > MAX_CODE_SIZE {
        return Err(format!("code range exceeds {} KiB", MAX_CODE_SIZE >> 10));
    }
    Ok(size)
}

#[cfg(test)]
mod tests {
    use super::{Machine, Memory, time_limit};
    use crate::emulation::Options;
    use std::time::{Duration, Instant};

    /// Code is lifted no further than the bytes a segment has in the file:
    /// the rest of it is zeros the loader adds.
    #[test]
    fn a_code_range_ends_with_the_bytes_of_its_segment_in_the_file() {
        let mut image = vlk_loader::loader::Image::from_code(
            vlk_base::target::Isa::X86_64,
            0x1000,
            vec![0; 16],
        );
        image.sections[0].name = "PT_LOAD".to_owned();
        image.sections[0].size = 0x100;
        image.sections[0].file_size = 16;
        let none = rustc_hash::FxHashSet::default();
        assert_eq!(super::code_range(&image, 0x1000, &none), Ok(16));
        assert_eq!(super::code_range(&image, 0x1004, &none), Ok(12));
        assert_eq!(
            super::code_range(&image, 0x1004, &[0x1008].into_iter().collect()),
            Ok(4)
        );
        assert!(super::code_range(&image, 0x2000, &none).is_err());
        for start in [0x1000, 0x1008] {
            let source = vlk_loader::loader::NameSource::Symtab;
            vlk_loader::loader::upsert(&mut image.functions, start, None, None, source);
        }
        assert_eq!(super::code_range(&image, 0x1000, &none), Ok(8));
        assert_eq!(super::code_range(&image, 0x1008, &none), Ok(8));
    }

    #[test]
    fn only_the_step_budget_bounds_a_run_by_default() {
        let options = Options::default();
        assert_eq!(options.step_limit, 100_000);
        assert_eq!(options.time_limit_ms, None);
        assert_eq!(time_limit(options.time_limit_ms, None).unwrap(), None);
        assert_eq!(crate::unpack::Options::default().time_limit_ms, None);
    }

    #[test]
    fn a_requested_time_limit_ends_no_later_than_the_deadline() {
        let deadline = Instant::now() + Duration::from_secs(60);
        assert_eq!(time_limit(None, Some(deadline)).unwrap(), Some(deadline));
        assert_eq!(
            time_limit(Some(3_600_000), Some(deadline)).unwrap(),
            Some(deadline)
        );
        let limit = time_limit(Some(10), Some(deadline)).unwrap().unwrap();
        assert!(limit < deadline);
        assert!(limit <= Instant::now() + Duration::from_millis(10));
    }

    fn machine(image: &vlk_loader::loader::Image) -> Machine<Memory<'_>> {
        let memory = Memory::new(image).expect("free ranges for the stack and heap");
        Machine::new(memory, image.isa, false)
    }

    /// Code may save a register that a call left without a value, and
    /// restore it: only what depends on the value is an error.
    #[test]
    fn a_saved_register_without_a_value_fails_where_it_is_read() {
        let image =
            vlk_loader::loader::Image::from_code(vlk_base::target::Isa::X86_64, 0x1000, vec![0xc3]);
        let mut machine = machine(&image);
        let heap = crate::emulation::HEAP_SIZE;
        let at = machine.space.heap_base + heap - 16;
        machine.store(at, 7, 8);
        machine.store_undefined(at, 8);
        machine.store(at + 4, 9, 4);
        assert_eq!(machine.load(at + 4, 4), 9);
        assert!(machine.space.take_fault().is_none());
        machine.load(at, 8);
        assert_eq!(
            machine.space.take_fault().map(|fault| fault.message),
            Some(format!("read of undefined memory at 0x{at:x}"))
        );
    }

    /// A strict run checks a word that wraps around the end of a 32-bit
    /// address space where its bytes are, at the end and at the start.
    #[test]
    fn a_word_at_the_end_of_a_32_bit_address_space_is_checked_where_its_bytes_are() {
        let mut image = vlk_loader::loader::Image::from_code(
            vlk_base::target::Isa::I386,
            0xffff_f000,
            vec![0; 0x1000],
        );
        image.sections[0].executable = false;
        let mut start = image.sections[0].clone();
        start.vaddr = 0;
        image.sections.push(start);
        let mut machine = machine(&image);
        machine.store(0xffff_fffe, 0x1122_3344, 4);
        assert_eq!(machine.load(0, 2), 0x1122);
        assert_eq!(machine.load(0xffff_fffe, 4), 0x1122_3344);
        let fault = machine.space.take_fault();
        assert!(fault.is_none(), "{fault:?}");
    }
}
