//! The rounding and the precision the x87 control word asks for before each
//! instruction. A conversion to an integer in C rounds toward zero: the code
//! stores the word, sets two bits in a copy, loads the copy around the one
//! instruction and then loads the word it stored.

use iced_x86::{
    FlowControl, Instruction, InstructionInfoFactory, Mnemonic, OpAccess, OpKind, Register,
};
use rustc_hash::{FxHashMap, FxHashSet};
use vlk_ir::ir::Rounding;

use crate::lift::Decoded;

const ROUNDING: u16 = 0xc00;
const PRECISION: u16 = 0x300;

/// What is known of a word: the bits `known` have the values in `value`, and
/// the bits `kept` those of the control word on entry.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
struct Word {
    known: u16,
    value: u16,
    kept: u16,
}

impl Word {
    /// The ABIs have the control word round to nearest on entry.
    const ENTRY: Self = Self {
        known: ROUNDING,
        value: 0,
        kept: 0xffff,
    };

    fn constant(value: u16) -> Self {
        Self {
            known: 0xffff,
            value,
            kept: 0,
        }
    }

    fn join(self, other: Self) -> Self {
        let known = self.known & other.known & !(self.value ^ other.value);
        Self {
            known,
            value: self.value & known,
            kept: self.kept & other.kept,
        }
    }

    /// Bits `ones` set and bits `zeros` clear.
    fn with(self, ones: u16, zeros: u16) -> Self {
        Self {
            known: self.known | ones | zeros,
            value: (self.value | ones) & !zeros,
            kept: self.kept & !(ones | zeros),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(in crate::lift) enum SignificandBits {
    /// Those of the word on entry.
    Entry,
    All,
    Double,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct Mode {
    pub(super) rounding: Option<Rounding>,
    pub(super) bits: Option<SignificandBits>,
}

impl Mode {
    pub(super) const ENTRY: Self = Self {
        rounding: Some(Rounding::NearestEven),
        bits: Some(SignificandBits::Entry),
    };
    const UNKNOWN: Self = Self {
        rounding: None,
        bits: None,
    };

    fn of(word: Word) -> Self {
        Self {
            rounding: (word.known & ROUNDING == ROUNDING).then_some(match word.value & ROUNDING {
                0 => Rounding::NearestEven,
                0x400 => Rounding::Down,
                0x800 => Rounding::Up,
                _ => Rounding::TowardZero,
            }),
            bits: if word.kept & PRECISION == PRECISION {
                Some(SignificandBits::Entry)
            } else if word.known & PRECISION != PRECISION {
                None
            } else {
                match word.value & PRECISION {
                    0x300 => Some(SignificandBits::All),
                    0x200 => Some(SignificandBits::Double),
                    _ => None,
                }
            },
        }
    }
}

/// Where the frame starts once the stack pointer is aligned, as a distance from the
/// stack pointer on entry: how far below it lies is not known, and no other place in
/// the frame comes near this.
const ALIGNED: i64 = -(1 << 40);

#[derive(Clone, PartialEq)]
struct State {
    control: Word,
    /// The low words of registers, by their number.
    registers: FxHashMap<usize, Word>,
    /// Registers that hold an address in the frame, by its distance from the
    /// stack pointer on entry.
    addresses: FxHashMap<usize, i64>,
    slots: FxHashMap<i64, Word>,
    /// The stack pointer when it was aligned: what is stored above it lies outside
    /// the aligned frame.
    aligned_at: Option<i64>,
}

impl State {
    /// Forgets the slots of the aligned frame, or those outside it.
    fn forget(&mut self, aligned: bool) {
        self.slots.retain(|slot, _| (*slot <= ALIGNED) != aligned);
    }

    fn join(&mut self, other: &Self) {
        fn common<K: std::hash::Hash + Eq + Copy>(
            here: &mut FxHashMap<K, Word>,
            there: &FxHashMap<K, Word>,
        ) {
            here.retain(|key, word| match there.get(key) {
                Some(other) => {
                    *word = word.join(*other);
                    word.known | word.kept != 0
                }
                None => false,
            });
        }
        self.control = self.control.join(other.control);
        if self.aligned_at != other.aligned_at {
            self.aligned_at = None;
            self.forget(true);
        }
        common(&mut self.registers, &other.registers);
        common(&mut self.slots, &other.slots);
        self.addresses
            .retain(|register, at| other.addresses.get(register) == Some(at));
    }
}

#[derive(Default)]
pub(super) struct Modes {
    /// Nothing where the code never sets the control word.
    before: Option<FxHashMap<u64, Mode>>,
}

impl Modes {
    pub(super) fn before(&self, address: u64) -> Mode {
        match &self.before {
            None => Mode::ENTRY,
            Some(modes) => modes.get(&address).copied().unwrap_or(Mode::UNKNOWN),
        }
    }

    /// `target` gives where a branch goes; `keeps_stack` whether a call leaves
    /// the stack pointer as it was before it.
    pub(super) fn find(
        decoded: &[Decoded<Instruction>],
        extra_targets: &FxHashSet<u64>,
        target: &dyn Fn(&Instruction) -> Option<u64>,
        keeps_stack: &dyn Fn(&Instruction) -> bool,
    ) -> Self {
        if !decoded
            .iter()
            .any(|decoded| sets_control(decoded.instruction.mnemonic()))
        {
            return Self::default();
        }
        let index: FxHashMap<u64, usize> = decoded
            .iter()
            .enumerate()
            .map(|(index, decoded)| (decoded.pc, index))
            .collect();
        let mut step = Step {
            info: InstructionInfoFactory::new(),
            taken: FxHashSet::default(),
            keeps_stack,
        };
        let mut states: Vec<Option<State>> = vec![None; decoded.len()];
        let mut work = Vec::new();
        if !decoded.is_empty() {
            states[0] = Some(State {
                control: Word::ENTRY,
                registers: FxHashMap::default(),
                addresses: std::iter::once((Register::RSP.number(), 0)).collect(),
                slots: FxHashMap::default(),
                aligned_at: None,
            });
            work.push(0);
        }
        // Jump tables and the unwinder enter the code with nothing known.
        for at in extra_targets.iter().filter_map(|target| index.get(target)) {
            if *at != 0 {
                states[*at] = Some(State {
                    control: Word::default(),
                    registers: FxHashMap::default(),
                    addresses: FxHashMap::default(),
                    slots: FxHashMap::default(),
                    aligned_at: None,
                });
                work.push(*at);
            }
        }
        while let Some(at) = work.pop() {
            let mut state = states[at].clone().expect("a state reached");
            let Decoded {
                next, instruction, ..
            } = &decoded[at];
            let taken = step.taken.len();
            step.run(instruction, &mut state);
            if step.taken.len() != taken {
                // A slot whose address is taken may change at any call or store:
                // what was found of it before this was known goes.
                for state in states.iter_mut().flatten() {
                    state.slots.retain(|slot, _| !step.taken.contains(slot));
                }
                state.slots.retain(|slot, _| !step.taken.contains(slot));
                work.extend((0..decoded.len()).filter(|at| states[*at].is_some()));
            }
            let branch = target(instruction);
            let successors: Vec<u64> = match instruction.flow_control() {
                FlowControl::Return | FlowControl::Exception => Vec::new(),
                FlowControl::IndirectBranch => Vec::new(),
                FlowControl::UnconditionalBranch => branch.into_iter().collect(),
                FlowControl::ConditionalBranch => branch.into_iter().chain([*next]).collect(),
                _ => vec![*next],
            };
            for successor in successors {
                let Some(&successor) = index.get(&successor) else {
                    continue;
                };
                let joined = match &states[successor] {
                    None => state.clone(),
                    Some(held) => {
                        let mut joined = held.clone();
                        joined.join(&state);
                        joined
                    }
                };
                if states[successor].as_ref() != Some(&joined) {
                    states[successor] = Some(joined);
                    work.push(successor);
                }
            }
        }
        Self {
            before: Some(
                decoded
                    .iter()
                    .zip(states)
                    .filter_map(|(decoded, state)| Some((decoded.pc, Mode::of(state?.control))))
                    .collect(),
            ),
        }
    }
}

fn sets_control(mnemonic: Mnemonic) -> bool {
    matches!(
        mnemonic,
        Mnemonic::Fldcw
            | Mnemonic::Fldenv
            | Mnemonic::Fninit
            | Mnemonic::Frstor
            | Mnemonic::Fxrstor
            | Mnemonic::Fxrstor64
            | Mnemonic::Xrstor
            | Mnemonic::Xrstor64
    )
}

struct Step<'a> {
    info: InstructionInfoFactory,
    /// The slots whose address the code takes.
    taken: FxHashSet<i64>,
    keeps_stack: &'a dyn Fn(&Instruction) -> bool,
}

impl Step<'_> {
    fn run(&mut self, instruction: &Instruction, state: &mut State) {
        let slot = frame_offset(instruction, state);
        let source = self.word(instruction, 1, slot, state);
        let first = self.word(instruction, 0, slot, state);
        let stack = state.addresses.get(&Register::RSP.number()).copied();
        let mnemonic = instruction.mnemonic();
        let address = match mnemonic {
            Mnemonic::Lea => slot,
            Mnemonic::Mov if instruction.op1_kind() == OpKind::Register => state
                .addresses
                .get(&instruction.op1_register().full_register().number())
                .copied()
                .filter(|_| instruction.op1_register().is_gpr()),
            Mnemonic::Add | Mnemonic::Sub => {
                let held = (instruction.op0_kind() == OpKind::Register)
                    .then(|| instruction.op0_register().full_register().number())
                    .and_then(|register| state.addresses.get(&register).copied());
                match (held, immediate(instruction, 1)) {
                    (Some(held), Some(by)) if mnemonic == Mnemonic::Add => held.checked_add(by),
                    (Some(held), Some(by)) => held.checked_sub(by),
                    _ => None,
                }
            }
            Mnemonic::And
                if instruction.op0_kind() == OpKind::Register
                    && instruction.op0_register().full_register() == Register::RSP
                    && immediate(instruction, 1).is_some_and(|mask| mask < 0) =>
            {
                stack.filter(|stack| *stack > ALIGNED).map(|stack| {
                    // Below it nothing of the frame is left.
                    state.slots.retain(|slot, _| *slot >= stack);
                    state.aligned_at = Some(stack);
                    ALIGNED
                })
            }
            _ => None,
        };
        // A bare copy of the stack pointer makes a frame pointer; an address
        // computed from one is of an object.
        if mnemonic == Mnemonic::Lea
            && let Some(slot) = slot
        {
            self.taken.insert(slot);
        }
        let result = match mnemonic {
            Mnemonic::Mov | Mnemonic::Movzx | Mnemonic::Movsx => source,
            Mnemonic::Or => masked(instruction, 1, first).map(|(word, bits)| word.with(bits, 0)),
            Mnemonic::And => masked(instruction, 1, first)
                .map(|(word, bits)| word.with(0, !bits & written_bits(instruction))),
            Mnemonic::Fnstcw => Some(state.control),
            _ => None,
        };
        // What the instruction writes is lost, then set again where known.
        let info = self.info.info(instruction);
        let written: Vec<Register> = info
            .used_registers()
            .iter()
            .filter(|used| used.register().is_gpr())
            .filter(|used| !matches!(used.access(), OpAccess::Read | OpAccess::CondRead))
            .map(|used| used.register().full_register())
            .collect();
        let stores: Vec<(i64, i64)> = info
            .used_memory()
            .iter()
            .filter(|used| !matches!(used.access(), OpAccess::Read | OpAccess::CondRead))
            .filter_map(|used| {
                (used.index() == Register::None).then_some(())?;
                let base = state.addresses.get(&used.base().full_register().number())?;
                let displacement = if used.base().size() == 4 {
                    i64::from(used.displacement() as i32)
                } else {
                    used.displacement() as i64
                };
                Some((base + displacement, used.memory_size().size() as i64))
            })
            .collect();
        let before = first;
        for register in &written {
            state.registers.remove(&register.number());
            state.addresses.remove(&register.number());
        }
        for (start, size) in stores {
            if start < ALIGNED {
                if start + size.max(1) > ALIGNED {
                    state.forget(false);
                }
            } else if state.aligned_at.is_none_or(|top| start < top) {
                state.forget(true);
            }
            state
                .slots
                .retain(|slot, _| slot + 2 <= start || start + size.max(1) <= *slot);
        }
        let calls = matches!(
            instruction.flow_control(),
            FlowControl::Call | FlowControl::IndirectCall
        );
        if calls {
            let kept = [
                Register::RBX,
                Register::RBP,
                Register::R12,
                Register::R13,
                Register::R14,
                Register::R15,
            ]
            .map(Register::number);
            state
                .registers
                .retain(|register, _| kept.contains(register));
            state
                .addresses
                .retain(|register, _| kept.contains(register));
            if (self.keeps_stack)(instruction)
                && let Some(stack) = stack
            {
                state.addresses.insert(Register::RSP.number(), stack);
            }
        } else if instruction.is_stack_instruction()
            && let Some(stack) = stack
            && instruction.stack_pointer_increment() != 0
        {
            state.addresses.insert(
                Register::RSP.number(),
                stack + i64::from(instruction.stack_pointer_increment()),
            );
        }
        if let Some(address) = address
            && instruction.op0_kind() == OpKind::Register
        {
            state
                .addresses
                .insert(instruction.op0_register().full_register().number(), address);
        }
        if let Some(word) = result {
            self.set(instruction, slot, word, before, state);
        }
        match mnemonic {
            Mnemonic::Fldcw => state.control = first.unwrap_or_default(),
            // Round to nearest with all 64 bits.
            Mnemonic::Fninit | Mnemonic::Fnsave => state.control = Word::constant(0x37f),
            _ if sets_control(mnemonic) => state.control = Word::default(),
            _ => {}
        }
    }

    /// The low word operand `at` holds before the instruction.
    fn word(
        &self,
        instruction: &Instruction,
        at: u32,
        slot: Option<i64>,
        state: &State,
    ) -> Option<Word> {
        if at >= instruction.op_count() {
            return None;
        }
        match instruction.op_kind(at) {
            OpKind::Register => {
                let register = instruction.op_register(at);
                (register.is_gpr() && !high_byte(register))
                    .then(|| state.registers.get(&register.full_register().number()))
                    .flatten()
                    .copied()
                    .or_else(|| {
                        // `or ah, 0xc` changes the high byte of a word.
                        high_byte(register)
                            .then(|| state.registers.get(&register.full_register().number()))
                            .flatten()
                            .copied()
                    })
            }
            OpKind::Memory => {
                (instruction.memory_size().size() >= 2).then(|| state.slots.get(&slot?).copied())?
            }
            _ => immediate(instruction, at).map(|value| Word::constant(value as u16)),
        }
    }

    /// Writes `word` to the first operand, whose low word was `before`.
    fn set(
        &self,
        instruction: &Instruction,
        slot: Option<i64>,
        word: Word,
        before: Option<Word>,
        state: &mut State,
    ) {
        match instruction.op0_kind() {
            OpKind::Register => {
                let register = instruction.op0_register();
                if !register.is_gpr() {
                    return;
                }
                let copies = matches!(
                    instruction.mnemonic(),
                    Mnemonic::Mov | Mnemonic::Movzx | Mnemonic::Movsx
                );
                let word = match register.size() {
                    1 if copies => {
                        // A move to a byte replaces only that byte.
                        let (Some(value), Some(before)) = (immediate(instruction, 1), before)
                        else {
                            return;
                        };
                        let shift = if high_byte(register) { 8 } else { 0 };
                        let byte = (value as u16 & 0xff) << shift;
                        before.with(byte, !byte & 0xff << shift)
                    }
                    // Widened from a byte, only the low one is told.
                    _ if copies
                        && instruction.op1_kind() == OpKind::Register
                        && instruction.op1_register().size() == 1 =>
                    {
                        return;
                    }
                    _ => word,
                };
                state
                    .registers
                    .insert(register.full_register().number(), word);
            }
            OpKind::Memory if instruction.memory_size().size() >= 2 => {
                if let Some(slot) = slot
                    && !self.taken.contains(&slot)
                {
                    state.slots.insert(slot, word);
                }
            }
            _ => {}
        }
    }
}

fn high_byte(register: Register) -> bool {
    matches!(
        register,
        Register::AH | Register::BH | Register::CH | Register::DH
    )
}

/// The bits of the low word the first operand covers.
fn written_bits(instruction: &Instruction) -> u16 {
    if instruction.op0_kind() != OpKind::Register {
        return match instruction.memory_size().size() {
            1 => 0xff,
            _ => 0xffff,
        };
    }
    match instruction.op0_register() {
        register if high_byte(register) => 0xff00,
        register if register.size() == 1 => 0xff,
        _ => 0xffff,
    }
}

/// `word`, that of the first operand, with the immediate `at` moved to the bits
/// of it that operand is.
fn masked(instruction: &Instruction, at: u32, word: Option<Word>) -> Option<(Word, u16)> {
    let value = immediate(instruction, at)? as u16;
    let shift =
        if instruction.op0_kind() == OpKind::Register && high_byte(instruction.op0_register()) {
            8
        } else {
            0
        };
    // Nothing known still lets the immediate settle its own bits.
    Some((
        word.unwrap_or_default(),
        value << shift & written_bits(instruction),
    ))
}

fn immediate(instruction: &Instruction, at: u32) -> Option<i64> {
    matches!(
        instruction.op_kind(at),
        OpKind::Immediate8
            | OpKind::Immediate16
            | OpKind::Immediate32
            | OpKind::Immediate8to16
            | OpKind::Immediate8to32
            | OpKind::Immediate8to64
            | OpKind::Immediate32to64
            | OpKind::Immediate64
    )
    .then(|| instruction.immediate(at) as i64)
}

fn frame_offset(instruction: &Instruction, state: &State) -> Option<i64> {
    let memory = (0..instruction.op_count()).any(|at| instruction.op_kind(at) == OpKind::Memory);
    if !memory || instruction.memory_index() != Register::None {
        return None;
    }
    let base = instruction.memory_base();
    let at = state.addresses.get(&base.full_register().number())?;
    let displacement = if base.size() == 4 {
        i64::from(instruction.memory_displacement64() as i32)
    } else {
        instruction.memory_displacement64() as i64
    };
    at.checked_add(displacement)
}

#[cfg(test)]
mod tests;
