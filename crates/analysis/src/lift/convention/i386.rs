use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

use rustc_hash::{FxHashMap, FxHashSet};

use iced_x86::{
    ConditionCode, Decoder, DecoderOptions, FlowControl, Instruction, InstructionInfoFactory,
    Mnemonic, OpAccess, OpKind, Register, RflagsBits, UsedMemory,
};

use vlk_loader::loader::{Function, Image, NameSource};
use vlk_program::program::{I386Inputs, I386Scan, Program};
use vlk_types::types::Convention;

/// The four bytes of eax, of ecx and of edx, one bit each.
const EAX: u16 = 0xf;
const ECX: u16 = 0xf0;
const EDX: u16 = 0xf00;
/// By the numbers of the registers.
const ENTRY: [u16; 3] = [EAX, ECX, EDX];
const ESP: usize = 4;
const EBP: usize = 5;

pub(super) fn properties(program: &Program, addr: u64) -> (Convention, Option<u16>) {
    let image = program.image();
    let facts = &program.facts().i386;
    let Some(function) = image.functions.get(&addr) else {
        return (Convention::Cdecl, None);
    };
    if function.is_import_stub()
        && let Some(properties) = function
            .name
            .as_deref()
            .and_then(|name| vlk_prototypes::prototypes::i386_import(image, name))
            .or_else(|| decorated(program, function))
    {
        return (properties.0, Some(properties.1));
    }
    let named = named_convention(function);
    let Some(size) = function.size else {
        return (named.unwrap_or(Convention::Cdecl), None);
    };
    let scanned = facts
        .scans
        .get_or((addr, size), || Some(flow(program, addr, size)?.scan()));
    let Some(I386Scan { inputs, cleanup }) = scanned else {
        return (named.unwrap_or(Convention::Cdecl), None);
    };
    let shown = || match declared_registers(program).get(&addr) {
        // The code may read a register that holds no parameter.
        Some(registers) => {
            let bits = |dwarf: u32, bits: u16| if registers >> dwarf & 1 != 0 { bits } else { 0 };
            (
                registers & 1 != 0,
                ((bits(1, ECX) | bits(2, EDX)) >> 4) as u8,
            )
        }
        None => all_inputs(program)
            .get(&addr)
            .map_or((false, inputs), |all| {
                (all.first_in_eax, (all.read >> 4) as u8)
            }),
    };
    let convention = named.unwrap_or_else(|| match shown() {
        (true, _) => Convention::Regparm,
        (_, mask) if mask & 0xf0 != 0 => Convention::Fastcall,
        (_, mask) if mask & 15 != 0 => Convention::Thiscall,
        _ if cleanup.is_some_and(|bytes| bytes > 0) => Convention::Stdcall,
        _ => Convention::Cdecl,
    });
    (convention, cleanup)
}

fn all_inputs(program: &Program) -> &FxHashMap<u64, I386Inputs> {
    program
        .facts()
        .i386
        .inputs
        .get_or_init(|| register_inputs(program))
}

/// The registers whose value on entry the function at `addr` stores and nothing reads.
pub(crate) fn only_stored(program: &Program, addr: u64) -> vlk_types::types::Registers {
    if program.image().isa != vlk_base::target::Isa::I386 {
        return Default::default();
    }
    let stored = all_inputs(program)
        .get(&addr)
        .map_or(0, |inputs| inputs.stored & !spread(inputs.read));
    ENTRY
        .iter()
        .zip(0..)
        .filter(|(bits, _)| stored & **bits != 0)
        .map(|(_, register)| register)
        .collect()
}

/// All bytes of the registers of which `bits` has any.
fn spread(bits: u16) -> u16 {
    ENTRY.iter().filter(|register| bits & **register != 0).sum()
}

fn declared_registers(program: &Program) -> &FxHashMap<u64, u32> {
    program
        .facts()
        .i386
        .declared_registers
        .get_or_init(|| vlk_loader::loader::dwarf::entry_registers(program.image()))
}

/// The convention a decorated name tells.
fn named_convention(function: &Function) -> Option<Convention> {
    decoration(function).map(|(convention, _)| convention)
}

/// The convention the decorated name of a function without code tells, and the bytes the
/// function removes.
fn decorated(program: &Program, function: &Function) -> Option<(Convention, u16)> {
    let (convention, bytes) = decoration(function)?;
    if convention != Convention::Fastcall {
        return Some((convention, bytes));
    }
    let removed = program.facts().i386.removed.get_or(function.addr, || {
        on_the_stack(program, function.addr, bytes)
    });
    Some((convention, removed?))
}

/// How many of the `bytes` of arguments a `__fastcall` function without code takes from the
/// stack. ecx and edx hold the first two words of those that fit in one; an argument of 64
/// bits is on the stack and may leave a register out. The calls tell: the stack is where
/// the function was entered when it returns, and else the registers written for the call.
fn on_the_stack(program: &Program, target: u64, bytes: u16) -> Option<u16> {
    let image = program.image();
    let usual = bytes.saturating_sub(8);
    // An argument of 64 bits takes no less.
    if bytes < 8 {
        return Some(usual);
    }
    for caller in crate::analysis::results::callers(program, target).iter() {
        let function = image.functions.get(caller);
        let size = function.and_then(|function| function.size);
        let hands_on = function.and_then(named_convention) == Some(Convention::Fastcall);
        let flow_with = |removed: u16| {
            flow_calling(program, *caller, size?, |called| {
                if called == target {
                    return removed_from_stack(removed);
                }
                let function = image.functions.get(&called);
                match function.and_then(decoration) {
                    Some((Convention::Fastcall, bytes)) => {
                        removed_from_stack(bytes.saturating_sub(8))
                    }
                    _ => callee(program, called),
                }
            })
        };
        let mut balanced = [usual, bytes - 4, bytes]
            .into_iter()
            .filter(|removed| flow_with(*removed).is_some_and(|flow| flow.balanced));
        match (balanced.next(), balanced.next()) {
            (None, _) => {}
            (Some(only), None) => return Some(only),
            _ => {
                let flow = flow_with(usual)?;
                let call = flow.calls.iter().find(|site| site.target == target)?;
                let written = |register: u16| call.state.unread & register != 0;
                return Some(match (written(ECX), written(EDX)) {
                    (true, false) => bytes - 4,
                    (false, false) if !hands_on => bytes,
                    _ => usual,
                });
            }
        }
    }
    Some(usual)
}

/// The convention a decorated name tells, and the bytes of its arguments.
fn decoration(function: &Function) -> Option<(Convention, u16)> {
    function
        .name
        .iter()
        .chain(&function.aliases)
        .find_map(|name| {
            let Some((prefix, bytes)) = name.rsplit_once('@') else {
                return None;
            };
            let bytes = bytes.parse::<u16>().ok()?;
            if prefix.starts_with('@') {
                Some((Convention::Fastcall, bytes))
            } else if prefix.starts_with('_') {
                Some((Convention::Stdcall, bytes))
            } else {
                None
            }
        })
}

/// What the code of a function does with the values eax, ecx and edx hold on entry, by
/// the bytes of the constants above. A push or a store in the frame moves such a value,
/// and so does the pop or the load that restores it: only what reads it then counts.
#[derive(Default)]
struct Flow {
    reads: u16,
    /// Stored in the frame, as an argument, to keep it or only to make room.
    stored: u16,
    /// Those stored where code that is not followed may read them: by the address of
    /// a slot, as the argument of a call that nothing tells of, or in the register of
    /// the result.
    passed: u16,
    /// The words of its stack arguments the function reads, one bit each.
    arguments: u64,
    cleanup: Option<u16>,
    /// Whether the stack is known to be where the function was entered at each return.
    balanced: bool,
    calls: Vec<Site>,
}

/// A direct call, or a jump out of the function.
struct Site {
    target: u64,
    state: State,
    /// What the words at the top of the stack hold, for a call.
    words: Vec<u16>,
}

/// What a call removes from the stack and which words of it are arguments, where
/// that is known.
#[derive(Clone, Copy, Default)]
struct Callee {
    removed: Option<u16>,
    words: Option<u64>,
}

#[derive(Clone, PartialEq, Eq)]
struct State {
    /// For each register the bytes of the values on entry that it may hold: byte `n`
    /// of a value is always in byte `n`.
    held: [u16; 8],
    /// For each byte of each register the values on entry it was computed from, where
    /// nothing has used the result yet.
    made: [[u16; 4]; 8],
    /// The same for the flags.
    flags: u16,
    /// The registers whose value was written for what follows: nothing has
    /// read it yet.
    unread: u16,
    /// Of those, the ones the last instruction to set the flags wrote.
    compared: u16,
    /// Where the stack and the frame pointer are, from the return address.
    stack: Option<i32>,
    frame: Option<i32>,
    /// The same as `held` for the words of the frame.
    slots: BTreeMap<i32, u16>,
    /// The places in the frame whose address the code took: a call may write there.
    pointed: BTreeSet<i32>,
}

impl State {
    fn on_entry() -> Self {
        let mut held = [0; 8];
        held[..3].copy_from_slice(&ENTRY);
        Self {
            held,
            made: [[0; 4]; 8],
            flags: 0,
            unread: 0,
            compared: 0,
            stack: Some(0),
            frame: None,
            slots: BTreeMap::new(),
            pointed: BTreeSet::new(),
        }
    }

    /// The bytes of eax, ecx and edx that may be as the function's caller left them.
    fn entry(&self) -> u16 {
        (0..3).map(|number| self.held[number] & ENTRY[number]).sum()
    }

    /// The bytes of the values on entry that a register is computed from.
    fn computed(&self, number: usize) -> u16 {
        self.made[number].iter().fold(0, |all, made| all | made)
    }

    /// The bytes of the values on entry that reading `positions` of a register uses.
    fn used(&self, number: usize, positions: u16) -> u16 {
        let made = self.made[number].iter().enumerate();
        made.filter(|(byte, _)| positions >> byte & 1 != 0)
            .fold(self.held[number] & positions, |all, (_, made)| all | made)
    }

    /// The bytes of the values on entry that eax, ecx and edx are computed from, for a
    /// place that may read them. Only what reaches the low byte tells that a value is
    /// there: one narrower than its register leaves anything in the rest.
    fn left(&self) -> u16 {
        (0..3)
            .map(|number| self.computed(number) & spread(self.made[number][0]))
            .fold(0, |all, bytes| all | bytes)
    }

    fn stored(&self) -> u16 {
        self.slots.values().fold(0, |all, held| all | held)
    }

    fn merge(&self, other: &Self) -> Self {
        let mut slots = self.slots.clone();
        for (at, held) in &other.slots {
            *slots.entry(*at).or_default() |= held;
        }
        Self {
            held: std::array::from_fn(|number| self.held[number] | other.held[number]),
            made: std::array::from_fn(|number| {
                std::array::from_fn(|byte| self.made[number][byte] | other.made[number][byte])
            }),
            flags: self.flags | other.flags,
            unread: self.unread & other.unread,
            compared: self.compared | other.compared,
            stack: self.stack.filter(|_| self.stack == other.stack),
            frame: self.frame.filter(|_| self.frame == other.frame),
            slots,
            pointed: &self.pointed | &other.pointed,
        }
    }

    /// The address of `memory` from the return address, where it is one of the stack.
    fn place(&self, memory: &UsedMemory) -> Option<Place> {
        let base = match number(memory.base()) {
            Some(ESP) => self.stack,
            Some(EBP) if self.frame.is_some() => self.frame,
            _ => return None,
        };
        Some(match base {
            Some(base) if memory.index() == Register::None => {
                Place::At(base.wrapping_add(memory.displacement() as i32))
            }
            _ => Place::Unknown,
        })
    }

    /// Moves the stack pointer: what is below it is gone.
    fn move_stack(&mut self, to: Option<i32>) {
        self.stack = to;
        if let Some(to) = to {
            self.slots.retain(|at, _| *at >= to);
            self.pointed.retain(|at| *at >= to);
        }
    }

    /// Forgets the values in the slots a call may have written through their addresses.
    fn call(&mut self) {
        let pointed = &self.pointed;
        self.slots.retain(|slot, _| {
            pointed
                .range(*slot..slot.saturating_add(4))
                .next()
                .is_none()
        });
    }
}

enum Place {
    At(i32),
    /// In the stack, where is not known.
    Unknown,
}

impl Flow {
    fn scan(&self) -> I386Scan {
        I386Scan {
            inputs: ((self.reads | self.passed) >> 4) as u8,
            cleanup: self.cleanup,
        }
    }

    /// Takes `instruction` from `state` on: moves the values on entry and notes the
    /// reads of them. `access` are the registers and the memory it uses.
    fn step(&mut self, instruction: &Instruction, access: &Access, state: &mut State) {
        let mnemonic = instruction.mnemonic();
        let register = |operand| {
            (operand < instruction.op_count() && instruction.op_kind(operand) == OpKind::Register)
                .then(|| instruction.op_register(operand))
                .filter(|register| register.is_gpr32())
                .and_then(number)
        };
        let stack = |state: &State, by: i32| state.stack.map(|at| at.wrapping_add(by));
        match (mnemonic, register(0), register(1)) {
            (Mnemonic::Push, Some(ESP), _) => {
                self.passed |= state.stored();
                state.pointed.extend(state.stack);
                state.move_stack(stack(state, -4));
                return;
            }
            (Mnemonic::Push, Some(number), _) => {
                let held = state.held[number];
                self.reads |= state.computed(number);
                state.move_stack(stack(state, -4));
                self.store(state, state.stack, held);
                return;
            }
            (Mnemonic::Pop, Some(number), _) => {
                state.held[number] = match state.stack {
                    Some(at) => state.slots.get(&at).copied().unwrap_or(0),
                    None => 0,
                };
                state.made[number] = [0; 4];
                state.unread &= !ENTRY.get(number).copied().unwrap_or(0);
                if number == EBP {
                    state.frame = None;
                }
                state.move_stack(stack(state, 4));
                return;
            }
            (Mnemonic::Mov, Some(EBP), Some(ESP)) => {
                state.frame = state.stack;
                return;
            }
            (Mnemonic::Mov, Some(ESP), Some(EBP)) => {
                self.leave_stack(state, state.frame);
                return;
            }
            (Mnemonic::Leave, ..) => {
                self.leave_stack(state, state.frame.map(|at| at.wrapping_add(4)));
                state.frame = None;
                return;
            }
            (Mnemonic::Add | Mnemonic::Sub, Some(ESP), None)
                if instruction.op1_kind() != OpKind::Memory =>
            {
                let by = instruction.immediate(1) as i32;
                let by = if mnemonic == Mnemonic::Add {
                    by
                } else {
                    by.wrapping_neg()
                };
                self.leave_stack(state, stack(state, by));
                return;
            }
            (Mnemonic::Mov, Some(to), Some(from))
                if ![to, from].iter().any(|at| [ESP, EBP].contains(at)) =>
            {
                state.held[to] = state.held[from];
                state.made[to] = state.made[from];
                return;
            }
            // `mov` of a whole register to a slot stores the value, and back into the
            // register it came from restores it.
            (Mnemonic::Mov, None, Some(number)) if number != ESP && number != EBP => {
                if let Some(Place::At(at)) = access
                    .memory
                    .first()
                    .and_then(|(memory, _)| state.place(memory))
                    && at < 0
                {
                    let held = state.held[number];
                    self.reads |= state.computed(number);
                    self.store(state, Some(at), held);
                    return;
                }
            }
            (Mnemonic::Mov, Some(number), None) if number < 3 && !access.memory.is_empty() => {
                if let Some(Place::At(at)) = state.place(&access.memory[0].0)
                    && let Some(held) = state.slots.get(&at)
                    && *held & !ENTRY[number] == 0
                {
                    state.held[number] = *held;
                    state.made[number] = [0; 4];
                    state.unread &= !ENTRY[number];
                    return;
                }
            }
            _ => {}
        }

        let result = computed(instruction, state);
        for (number, positions) in &access.reads {
            let addresses = || {
                let mut memory = access.memory.iter();
                memory.any(|(memory, _)| {
                    [memory.base(), memory.index()]
                        .into_iter()
                        .any(|register| self::number(register) == Some(*number))
                })
            };
            if result.is_none() || addresses() {
                self.reads |= state.used(*number, *positions);
            }
        }
        if instruction.rflags_read() != 0 {
            self.reads |= state.flags;
        }
        for (memory, how) in &access.memory {
            self.memory(state, memory, *how);
        }
        // The address of a slot leaves for code that may read it.
        let addresses = |operand: u32| {
            matches!(register(operand), Some(ESP | EBP))
                && (register(operand) == Some(ESP) || state.frame.is_some())
        };
        let taken = match mnemonic {
            Mnemonic::Lea => {
                !matches!(register(0), Some(ESP | EBP))
                    && (instruction.memory_base() == Register::ESP
                        || instruction.memory_base() == Register::EBP && state.frame.is_some())
            }
            Mnemonic::Cmp | Mnemonic::Test => false,
            _ => addresses(1) || addresses(0) && !access.writes(ESP) && !access.writes(EBP),
        };
        // Where the address in the stack or the frame pointer, or made from it, points.
        let address = |base, by: i32| {
            match number(base) {
                Some(ESP) => state.stack,
                Some(EBP) => state.frame,
                _ => None,
            }
            .map(|at| at.wrapping_add(by))
        };
        let effective = (instruction.memory_index() == Register::None)
            .then(|| {
                address(
                    instruction.memory_base(),
                    instruction.memory_displacement32() as i32,
                )
            })
            .flatten();
        if taken {
            self.passed |= state.stored();
            let pointed = match mnemonic {
                Mnemonic::Lea => effective,
                Mnemonic::Mov => address(instruction.op1_register(), 0),
                _ => None,
            };
            state.pointed.extend(pointed);
        }
        for (number, positions) in &access.writes {
            state.held[*number] &= !positions;
            for (byte, made) in state.made[*number].iter_mut().enumerate() {
                if positions >> byte & 1 != 0 {
                    *made = result.map_or(0, |result| result[byte]);
                }
            }
        }
        let set = instruction.rflags_modified() & STATUS;
        if set != 0 {
            let made = result.iter().flatten().fold(0, |all, made| all | made);
            state.flags = made | if set == STATUS { 0 } else { state.flags };
        }
        match mnemonic {
            Mnemonic::Lea if matches!(register(0), Some(ESP | EBP)) => {
                if register(0) == Some(ESP) {
                    self.leave_stack(state, effective);
                } else {
                    state.frame = effective;
                }
            }
            _ => {
                if access.writes(EBP) {
                    state.frame = None;
                }
                let by = instruction.stack_pointer_increment();
                if by != 0 {
                    state.move_stack(stack(state, by));
                } else if access.writes(ESP) {
                    self.leave_stack(state, None);
                }
            }
        }
    }

    /// Stores what `held` tells at `at`.
    fn store(&mut self, state: &mut State, at: Option<i32>, held: u16) {
        self.stored |= held;
        match at {
            Some(at) if held != 0 => {
                state.slots.insert(at, held);
            }
            Some(at) => {
                state.slots.remove(&at);
            }
            None => self.passed |= held,
        }
    }

    /// Moves the stack pointer to `to`; where that is not known, nor is what reads the
    /// slots.
    fn leave_stack(&mut self, state: &mut State, to: Option<i32>) {
        if to.is_none() {
            self.passed |= state.stored();
            state.slots.clear();
        }
        state.move_stack(to);
    }

    fn memory(&mut self, state: &mut State, memory: &UsedMemory, access: OpAccess) {
        let at = match state.place(memory) {
            None => return,
            Some(Place::Unknown) => {
                if access != OpAccess::Write {
                    self.passed |= state.stored();
                    self.arguments = u64::MAX;
                }
                return;
            }
            Some(Place::At(at)) => at,
        };
        let size = memory.memory_size().size().max(1) as i32;
        // The bytes of the slot that the access reaches.
        let reached = |slot: i32| {
            (0..4)
                .filter(|byte| (at..at.saturating_add(size)).contains(&(slot + byte)))
                .fold(0, |bytes, byte| bytes | 0x111 << byte)
        };
        if !matches!(access, OpAccess::Write | OpAccess::CondWrite) {
            for (slot, held) in state
                .slots
                .range(at.saturating_sub(3)..at.saturating_add(size))
            {
                self.reads |= held & reached(*slot);
            }
            for word in (at.max(4) - 4) / 4..(at.saturating_add(size) - 1).div_euclid(4) {
                if word < 64 {
                    self.arguments |= 1 << word;
                }
            }
        }
        if matches!(access, OpAccess::Write | OpAccess::ReadWrite) {
            state.slots.retain(|slot, held| {
                *held &= !reached(*slot);
                *held != 0
            });
        }
    }
}

/// The number of the general register that `register` is, or is part of.
fn number(register: Register) -> Option<usize> {
    let full = register.full_register();
    full.is_gpr64()
        .then(|| full.number())
        .filter(|number| *number < 8)
}

/// The bytes of its register that `register` is, for every value on entry.
fn positions(register: Register) -> u16 {
    match register {
        Register::AH | Register::CH | Register::DH | Register::BH => 0x222,
        register => ((1u16 << register.size().min(4)) - 1) * 0x111,
    }
}

/// The registers an instruction reads and writes, by number and bytes, and the memory.
#[derive(Default)]
struct Access {
    reads: Vec<(usize, u16)>,
    writes: Vec<(usize, u16)>,
    memory: Vec<(UsedMemory, OpAccess)>,
}

impl Access {
    fn of(instruction: &Instruction, factory: &mut InstructionInfoFactory) -> Self {
        let mut found = Self::default();
        let info = factory.info(instruction);
        for used in info.used_registers() {
            let Some(number) = number(used.register()) else {
                continue;
            };
            let place = (number, positions(used.register()));
            if matches!(
                used.access(),
                OpAccess::Read | OpAccess::CondRead | OpAccess::ReadWrite | OpAccess::ReadCondWrite
            ) && !(sets_constant(instruction)
                && number == self::number(instruction.op0_register()).unwrap_or(ESP))
            {
                found.reads.push(place);
            }
            if matches!(used.access(), OpAccess::Write | OpAccess::ReadWrite) {
                found.writes.push(place);
            }
        }
        found.memory = info
            .used_memory()
            .iter()
            .filter(|memory| memory.access() != OpAccess::NoMemAccess)
            .map(|memory| (*memory, memory.access()))
            .collect();
        found
    }

    fn writes(&self, register: usize) -> bool {
        self.writes.iter().any(|(number, _)| *number == register)
    }

    fn entry(places: &[(usize, u16)]) -> u16 {
        places
            .iter()
            .map(|(number, positions)| positions & ENTRY.get(*number).copied().unwrap_or(0))
            .fold(0, |all, bytes| all | bytes)
    }
}

/// The status flags that computing a value sets.
const STATUS: u32 = RflagsBits::OF
    | RflagsBits::SF
    | RflagsBits::ZF
    | RflagsBits::AF
    | RflagsBits::CF
    | RflagsBits::PF;

/// For each byte of the register `instruction` writes the bytes of the values on entry it
/// is computed from; None where the instruction does more with what it reads than to
/// compute that register and the flags.
fn computed(instruction: &Instruction, state: &State) -> Option<[u16; 4]> {
    /// The bytes of an operand that a byte of the result depends on.
    enum Reach {
        Same,
        /// And those below, from which it takes a carry.
        Below,
        /// Those from the first to the last so many bytes further up.
        Up(usize, usize),
        /// Its own, and past the end of the operand the sign.
        Signed,
    }
    use Mnemonic as M;
    let mnemonic = instruction.mnemonic();
    let low = |register: Register| {
        let number = number(register).filter(|_| positions(register) & 1 != 0)?;
        Some((number, register.size().min(4)))
    };
    if instruction.op0_kind() != OpKind::Register {
        return None;
    }
    low(instruction.op0_register())?;
    let count = instruction.op_count();
    let constant = |operand| match instruction.op_kind(operand) {
        OpKind::Register | OpKind::Memory => None,
        _ => Some(instruction.immediate(operand) as u32),
    };
    let reach = match mnemonic {
        M::And | M::Or | M::Xor | M::Not | M::Mov | M::Movzx => Reach::Same,
        M::Movsx => Reach::Signed,
        M::Add | M::Sub | M::Inc | M::Dec | M::Neg | M::Lea => Reach::Below,
        M::Imul if count > 1 => Reach::Below,
        M::Shl if constant(1).is_some() => Reach::Below,
        M::Shr if constant(1).is_some() => {
            let by = constant(1)? as usize & 31;
            Reach::Up(by.saturating_sub(1) / 8, by.div_ceil(8))
        }
        _ => return None,
    };
    let operands = || (0..count).filter(|at| instruction.op_kind(*at) == OpKind::Register);
    if matches!(mnemonic, M::Xor | M::Sub)
        && operands().count() == 2
        && instruction.op0_register() == instruction.op1_register()
    {
        return Some([0; 4]);
    }
    // One that only writes its first operand does not depend on it.
    let writes = matches!(mnemonic, M::Mov | M::Movzx | M::Movsx | M::Lea)
        || mnemonic == M::Imul && count == 3;
    let mut sources: Vec<Register> = operands()
        .skip(usize::from(writes))
        .map(|at| instruction.op_register(at))
        .collect();
    if mnemonic == M::Lea {
        sources.extend([instruction.memory_base(), instruction.memory_index()]);
        sources.retain(|register| *register != Register::None);
    }
    let mut result = [0; 4];
    for source in sources {
        let (number, size) = low(source)?;
        let all = state.used(number, positions(source));
        let from = |bytes: Range<usize>| {
            bytes
                .filter(|byte| *byte < size)
                .any(|byte| state.used(number, 0x111 << byte) != 0)
        };
        for (byte, made) in result.iter_mut().enumerate() {
            let reached = match reach {
                Reach::Same => from(byte..byte + 1),
                Reach::Below => from(0..byte + 1),
                Reach::Up(first, last) => from(byte + first..byte + last + 1),
                Reach::Signed => from(byte.min(size - 1)..byte.min(size - 1) + 1),
            };
            let cleared = constant(1).is_some_and(|value| {
                let value = value >> (8 * byte) & 0xff;
                mnemonic == M::And && value == 0 || mnemonic == M::Or && value == 0xff
            });
            if reached && !cleared {
                *made |= all;
            }
        }
    }
    Some(result)
}

/// Whether the instruction gives its first operand a value that does not
/// depend on what the operand held, though it reads it.
fn sets_constant(instruction: &Instruction) -> bool {
    match instruction.mnemonic() {
        Mnemonic::And => {
            matches!(
                instruction.op1_kind(),
                OpKind::Immediate8to32 | OpKind::Immediate32
            ) && instruction.immediate(1) as u32 == 0
        }
        Mnemonic::Or => {
            matches!(
                instruction.op1_kind(),
                OpKind::Immediate8to32 | OpKind::Immediate32
            ) && instruction.immediate(1) as u32 == u32::MAX
        }
        Mnemonic::Sbb => {
            instruction.op1_kind() == OpKind::Register
                && instruction.op0_register() == instruction.op1_register()
        }
        _ => false,
    }
}

fn flow(program: &Program, addr: u64, size: u64) -> Option<Flow> {
    flow_calling(program, addr, size, |target| callee(program, target))
}

fn flow_calling(
    program: &Program,
    addr: u64,
    size: u64,
    callee: impl Fn(u64) -> Callee,
) -> Option<Flow> {
    let image = program.image();
    let bytes = image.read_vaddr(addr, size)?;
    Some(flow_in(
        bytes,
        addr,
        |site| image.relocations.get(&site).copied(),
        callee,
        |instructions| cases(image, instructions, &(addr..addr + size)),
    ))
}

/// The places in `code` that the jump tables `instructions` read from hold: as addresses,
/// or as distances from the address position-independent code counts from.
fn cases(image: &Image, instructions: &[Instruction], code: &Range<u64>) -> Vec<u64> {
    let mut found = Vec::new();
    let mut read = FxHashSet::default();
    for instruction in instructions {
        if instruction.memory_index() == Register::None || instruction.memory_index_scale() != 4 {
            continue;
        }
        let counted_from = match instruction.memory_base() {
            Register::None => Some(0),
            _ => crate::lift::offset_table(image),
        };
        let Some(counted_from) = counted_from else {
            continue;
        };
        let mut at = (counted_from as u32).wrapping_add(instruction.memory_displacement32());
        // The rest of a table read before is known.
        while read.insert((counted_from, at))
            && let Some(bytes) = image.read_vaddr(u64::from(at), 4)
            && let Ok(bytes) = bytes.try_into()
            && let target = (counted_from as u32).wrapping_add(u32::from_le_bytes(bytes))
            && code.contains(&u64::from(target))
        {
            found.push(u64::from(target));
            at = at.wrapping_add(4);
        }
    }
    found
}

/// What a function shows that removes `removed` bytes of arguments.
fn removed_from_stack(removed: u16) -> Callee {
    Callee {
        removed: Some(removed),
        // One that removes nothing may take any number of words.
        words: (removed > 0).then(|| (1u64 << (removed / 4).min(63)) - 1),
    }
}

/// What the code or the prototype of the function at `target` tells of a call of it.
fn callee(program: &Program, target: u64) -> Callee {
    let image = program.image();
    let Some(function) = image.functions.get(&target) else {
        return Callee::default();
    };
    if function.is_import_stub() {
        let removed = function
            .name
            .as_deref()
            .and_then(|name| vlk_prototypes::prototypes::i386_import(image, name))
            .or_else(|| decorated(program, function))
            .map(|(_, removed)| removed);
        return removed.map_or_else(Callee::default, removed_from_stack);
    }
    let removed = program.facts().i386.removed.get_or(target, || {
        let bytes = image.read_vaddr(target, function.size?)?;
        let code = Decoder::with_ip(32, bytes, target, DecoderOptions::NONE);
        cleanup(code.into_iter())
    });
    Callee {
        removed,
        words: None,
    }
}

/// The bytes of arguments the returns among `code` remove, when they all agree.
fn cleanup(code: impl Iterator<Item = Instruction>) -> Option<u16> {
    let mut removed = code.filter_map(|instruction| crate::lift::x86_64::released(&instruction));
    let first = removed.next()?;
    removed.all(|next| next == first).then_some(first)
}

/// `relocated` gives the target a relocation tells for the branch at an
/// address, `callee` what is known of a call of a function, `cases` where the indirect
/// jumps among the instructions go.
fn flow_in(
    bytes: &[u8],
    addr: u64,
    relocated: impl Fn(u64) -> Option<u64>,
    callee: impl Fn(u64) -> Callee,
    cases: impl Fn(&[Instruction]) -> Vec<u64>,
) -> Flow {
    let instructions: Vec<_> = Decoder::with_ip(32, bytes, addr, DecoderOptions::NONE)
        .into_iter()
        .collect();
    let mut flow = Flow {
        balanced: true,
        ..Flow::default()
    };
    if instructions.is_empty() {
        return flow;
    }
    let index_of = |target: u64| {
        instructions
            .binary_search_by_key(&target, Instruction::ip)
            .ok()
    };
    let mut factory = InstructionInfoFactory::new();
    let accesses: Vec<Access> = instructions
        .iter()
        .map(|instruction| Access::of(instruction, &mut factory))
        .collect();
    flow.cleanup = cleanup(instructions.iter().copied());

    let cases: BTreeSet<usize> = cases(&instructions)
        .into_iter()
        .filter_map(index_of)
        .collect();
    let target = |instruction: &Instruction| {
        relocated(instruction.ip()).unwrap_or_else(|| instruction.near_branch_target())
    };
    // Such a call only pushes the address of what follows it.
    let calls_next = |instruction: &Instruction| {
        instruction.flow_control() == FlowControl::Call
            && target(instruction) == instruction.next_ip()
    };
    let mut states: Vec<Option<State>> = vec![None; instructions.len()];
    states[0] = Some(State::on_entry());
    let mut pending = vec![0];
    while let Some(index) = pending.pop() {
        let Some(mut state) = states[index].clone() else {
            continue;
        };
        let instruction = &instructions[index];
        let access = &accesses[index];
        match instruction.flow_control() {
            FlowControl::Call if calls_next(instruction) => {
                let to = state.stack.map(|at| at.wrapping_sub(4));
                state.move_stack(to);
                flow.store(&mut state, to, 0);
            }
            FlowControl::Call | FlowControl::IndirectCall => {
                for (number, positions) in &access.reads {
                    flow.reads |= state.used(*number, *positions);
                }
                flow.reads |= state.left();
                let called = if instruction.flow_control() == FlowControl::Call {
                    callee(target(instruction))
                } else {
                    for (memory, how) in &access.memory {
                        if number(memory.base()) != Some(ESP) || memory.displacement() as i32 >= 0 {
                            flow.memory(&mut state, memory, *how);
                        }
                    }
                    flow.passed |= top(&state).iter().fold(0, |all, held| all | held);
                    Callee::default()
                };
                state.held[..3].fill(0);
                state.made[..3].fill([0; 4]);
                state.flags = 0;
                state.unread = 0;
                state.call();
                // The caller removes them itself where nothing tells otherwise.
                let removed = i32::from(called.removed.unwrap_or(0));
                let to = state.stack.map(|at| at.wrapping_add(removed));
                state.move_stack(to);
            }
            FlowControl::Return => {
                // A pop into eax may only take the room back.
                flow.passed |= state.held[0];
                flow.reads |= state.left();
                flow.balanced &= state.stack == Some(0);
            }
            _ => {
                let used = Access::entry(&access.reads) | Access::entry(&access.writes);
                flow.step(instruction, access, &mut state);
                state.unread &= !used;
                state.compared &= !used;
                let mut written = 0;
                // Other instructions write registers they do not name.
                if instruction.op0_kind() == OpKind::Register
                    && instruction.mnemonic() != Mnemonic::Pop
                {
                    let number = number(instruction.op0_register());
                    let whole = number.and_then(|number| ENTRY.get(number));
                    written = Access::entry(&access.writes) & whole.copied().unwrap_or(0);
                    state.unread |= written;
                }
                if instruction.rflags_modified() != 0 {
                    state.compared = written;
                }
                // The value may be there for the flags alone.
                if instruction.condition_code() != ConditionCode::None {
                    state.unread &= !state.compared;
                }
            }
        }
        let branches = matches!(
            instruction.flow_control(),
            FlowControl::UnconditionalBranch | FlowControl::ConditionalBranch
        );
        let taken = branches.then(|| index_of(target(instruction))).flatten();
        if branches && taken.is_none() || instruction.flow_control() == FlowControl::IndirectBranch
        {
            flow.reads |= state.left();
        }
        let falls_through = !matches!(
            instruction.flow_control(),
            FlowControl::Return
                | FlowControl::UnconditionalBranch
                | FlowControl::IndirectBranch
                | FlowControl::Exception
        );
        let next = falls_through
            .then_some(index + 1)
            .filter(|next| *next < instructions.len());
        let chosen = (instruction.flow_control() == FlowControl::IndirectBranch)
            .then(|| cases.iter().copied())
            .into_iter()
            .flatten();
        for successor in taken.into_iter().chain(next).chain(chosen) {
            let merged = states[successor]
                .as_ref()
                .map_or_else(|| state.clone(), |known| known.merge(&state));
            if states[successor].as_ref() != Some(&merged) {
                // Paths that leave the stack at different heights.
                if merged.stack.is_none() && !merged.slots.is_empty() {
                    flow.passed |= merged.stored();
                }
                states[successor] = Some(merged);
                pending.push(successor);
            }
        }
    }
    for (instruction, state) in instructions.iter().zip(states) {
        let Some(state) = state else { continue };
        let call = instruction.flow_control() == FlowControl::Call && !calls_next(instruction);
        let leaves = call
            || matches!(
                instruction.flow_control(),
                FlowControl::UnconditionalBranch | FlowControl::ConditionalBranch
            ) && index_of(target(instruction)).is_none();
        if leaves {
            flow.calls.push(Site {
                target: target(instruction),
                words: if call { top(&state) } else { Vec::new() },
                state,
            });
        }
    }
    flow
}

/// What the words at the top of the stack hold, up to one that holds no value on entry.
fn top(state: &State) -> Vec<u16> {
    let Some(stack) = state.stack else {
        return Vec::new();
    };
    (0..)
        .map_while(|word| state.slots.get(&stack.wrapping_add(4 * word)).copied())
        .collect()
}

/// The values on entry each function reads or only stores, and those that take their
/// first argument in eax. The debug information tells the latter of a parameter in a
/// register on entry. Without it, the function reads eax as its caller left it, and
/// each caller known sets eax, or takes it from its own caller in turn.
fn register_inputs(program: &Program) -> FxHashMap<u64, I386Inputs> {
    let image = program.image();
    let flows: FxHashMap<u64, Flow> = image
        .functions
        .values()
        .filter(|function| {
            !function.is_import_stub() && !image.fragments.contains_key(&function.addr)
        })
        .filter_map(|function| Some((function.addr, flow(program, function.addr, function.size?)?)))
        .collect();
    let undecided = |addr| {
        image.entry != Some(addr)
            && image
                .functions
                .get(&addr)
                .is_some_and(|function| named_convention(function).is_none())
    };
    solve(
        &flows,
        undecided,
        |addr| {
            image.functions.get(&addr).is_some_and(|function| {
                !function
                    .sources
                    .iter()
                    .any(|source| matches!(source, NameSource::Entry | NameSource::Dynamic))
                    && !image.global_functions.contains(&addr)
            })
        },
        |target| callee(program, target).words,
        declared_registers(program),
    )
}

/// `undecided` tells whether nothing but its code says how a function is
/// called, `only_known_callers` whether all its callers are in `flows`,
/// `words` the stack arguments of a function not in `flows`,
/// `declared` the registers debug information has parameters in on entry, by
/// the DWARF numbers, of which eax's is zero.
fn solve(
    flows: &FxHashMap<u64, Flow>,
    undecided: impl Fn(u64) -> bool,
    only_known_callers: impl Fn(u64) -> bool,
    words: impl Fn(u64) -> Option<u64>,
    declared: &FxHashMap<u64, u32>,
) -> FxHashMap<u64, I386Inputs> {
    let mut callers: FxHashMap<u64, Vec<(u64, &State)>> = FxHashMap::default();
    for (caller, flow) in flows {
        for site in &flow.calls {
            callers
                .entry(site.target)
                .or_default()
                .push((*caller, &site.state));
        }
    }
    let local = |addr| undecided(addr) && only_known_callers(addr);
    // A value stored and read by nothing known is a parameter where a caller sets the
    // register and has no other use for the value. Where the callers are not known, it
    // is one if something else may read it; eax holds none without a caller that says so.
    let read = |addr: u64, flow: &Flow| {
        let (mut reads, mut passed) = (flow.reads, flow.passed);
        for site in &flow.calls {
            let arguments = match flows.get(&site.target) {
                Some(callee) => Some(callee.arguments),
                None => words(site.target),
            };
            for (word, held) in site.words.iter().enumerate() {
                match arguments {
                    Some(arguments) if word < 64 && arguments >> word & 1 != 0 => reads |= held,
                    Some(_) => {}
                    None => passed |= held,
                }
            }
        }
        let known = callers.get(&addr).filter(|_| local(addr));
        for register in ENTRY {
            if reads & register != 0 {
                continue;
            }
            let taken = match known {
                Some(callers) => callers
                    .iter()
                    .any(|(_, state)| state.unread & register != 0),
                None => register != EAX && passed & register != 0,
            };
            if taken {
                reads |= flow.stored & register;
            }
        }
        reads
    };
    let mut inputs: FxHashMap<u64, I386Inputs> = flows
        .iter()
        .map(|(addr, flow)| {
            let inputs = I386Inputs {
                first_in_eax: false,
                read: read(*addr, flow),
                stored: flow.stored,
            };
            (*addr, inputs)
        })
        .collect();
    let seeds: Vec<u64> = inputs
        .iter()
        .filter(|(addr, inputs)| match declared.get(addr) {
            Some(registers) => registers & 1 != 0,
            None => undecided(**addr) && inputs.read & EAX != 0,
        })
        .map(|(addr, _)| *addr)
        .collect();
    let mut refused = FxHashSet::default();
    loop {
        // The bytes each function takes, with those it passes on.
        let mut taken: FxHashMap<u64, u16> = seeds
            .iter()
            .filter(|addr| !refused.contains(*addr))
            .map(|addr| (*addr, inputs[addr].read))
            .collect();
        let mut pending: Vec<u64> = taken.keys().copied().collect();
        let mut unset = Vec::new();
        while let Some(addr) = pending.pop() {
            for (caller, state) in callers.get(&addr).into_iter().flatten() {
                let passed = state.entry() & taken[&addr];
                if passed == 0 {
                    continue;
                }
                let takes = match declared.get(caller) {
                    Some(registers) => registers & 1 != 0,
                    None => {
                        local(*caller) && callers.contains_key(caller) && !refused.contains(caller)
                    }
                };
                if takes {
                    let known = taken.get(caller).copied();
                    let all = known.unwrap_or(inputs[caller].read) | passed;
                    if known != Some(all) {
                        taken.insert(*caller, all);
                        pending.push(*caller);
                    }
                } else if passed & EAX != 0 && !declared.contains_key(&addr) {
                    unset.push(addr);
                }
            }
        }
        if unset.is_empty() {
            for (addr, read) in taken {
                let inputs = inputs.get_mut(&addr).expect("a function of a known flow");
                inputs.first_in_eax = true;
                inputs.read = read;
            }
            return inputs;
        }
        refused.extend(unset);
    }
}

#[cfg(test)]
mod tests;
