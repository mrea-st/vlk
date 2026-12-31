//! What the float control register holds before each instruction of a function
//! that writes it, the rounding mode above all.
//!
//! The ABIs have it hold its defaults, which are zeros, as a function is
//! entered, and a call returns with it as it was. Code that writes it mostly
//! changes a few bits of what it read there, so what is followed is which bits
//! of a register are known.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;

use vlk_base::target::Isa;
use vlk_ir::ir::cfg::{self, Cfg};
use vlk_ir::ir::memory::{MayWrite, disjoint, may_write};
use vlk_ir::ir::visit::{for_each_write, reads_register};
use vlk_ir::ir::x86;
use vlk_ir::ir::{
    BinOp, Block, Expr, FloatStatus, MachineAccess, MachineInstruction, Rounding, Stmt, StmtKind,
};

/// The bits `known` have the values in `value`, which is zero in the others.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Word {
    known: u64,
    value: u64,
}

impl Word {
    const UNKNOWN: Self = Self { known: 0, value: 0 };

    fn constant(value: u64) -> Self {
        Self {
            known: u64::MAX,
            value,
        }
    }

    fn join(self, other: Self) -> Self {
        let known = self.known & other.known & !(self.value ^ other.value);
        Self {
            known,
            value: self.value & known,
        }
    }

    fn and(self, other: Self) -> Self {
        let zeros = (self.known & !self.value) | (other.known & !other.value);
        let value = self.value & other.value;
        Self {
            known: zeros | value,
            value,
        }
    }

    fn or(self, other: Self) -> Self {
        let value = self.value | other.value;
        Self {
            known: self.known & other.known | value,
            value,
        }
    }

    fn xor(self, other: Self) -> Self {
        let known = self.known & other.known;
        Self {
            known,
            value: (self.value ^ other.value) & known,
        }
    }

    fn not(self) -> Self {
        self.xor(Self::constant(u64::MAX))
    }

    fn shifted_left(self, count: u32) -> Self {
        Self {
            known: self.known << count | !(u64::MAX << count),
            value: self.value << count,
        }
    }

    fn shifted_right(self, count: u32) -> Self {
        Self {
            known: self.known >> count | !(u64::MAX >> count),
            value: self.value >> count,
        }
    }

    /// A sum or a difference, whose bits hang on those below them alone.
    fn carried(self, other: Self, operation: fn(u64, u64) -> u64) -> Self {
        let known = match (self.known & other.known).trailing_ones() {
            64 => u64::MAX,
            low => !(u64::MAX << low),
        };
        Self {
            known,
            value: operation(self.value, other.value) & known,
        }
    }

    /// The bits `mask` from `other`.
    fn with(self, mask: u64, other: Self) -> Self {
        Self {
            known: self.known & !mask | other.known & mask,
            value: self.value & !mask | other.value & mask,
        }
    }

    /// The mode that `mode` of these bits name.
    fn rounding(self, isa: Isa, mode: u64) -> Option<Rounding> {
        if self.known & mode != mode {
            return None;
        }
        let value = (self.value & mode) >> mode.trailing_zeros();
        match isa {
            Isa::Arm32 | Isa::AArch64 => Some(match value {
                0 => Rounding::NearestEven,
                1 => Rounding::Up,
                2 => Rounding::Down,
                _ => Rounding::TowardZero,
            }),
            Isa::RiscV32 | Isa::RiscV64 => match value {
                0 => Some(Rounding::NearestEven),
                1 => Some(Rounding::TowardZero),
                2 => Some(Rounding::Down),
                3 => Some(Rounding::Up),
                4 => Some(Rounding::NearestAway),
                _ => None,
            },
            Isa::X86_64 | Isa::I386 => Some(match value {
                0 => Rounding::NearestEven,
                1 => Rounding::Down,
                2 => Rounding::Up,
                _ => Rounding::TowardZero,
            }),
            _ => Some(match value {
                0 => Rounding::NearestEven,
                1 => Rounding::TowardZero,
                2 => Rounding::Up,
                _ => Rounding::Down,
            }),
        }
    }
}

/// What is known of the control register before an instruction. The default is
/// what it holds as a function is entered.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Control {
    word: Word,
    /// None where it is not known.
    pub(super) rounding: Option<Rounding>,
}

impl Default for Control {
    fn default() -> Self {
        Self {
            word: Word::constant(0),
            rounding: Some(Rounding::NearestEven),
        }
    }
}

impl Control {
    /// Whether each of `bits` is known to be zero.
    pub(super) fn clear(self, bits: u64) -> bool {
        self.word.known & bits == bits && self.word.value & bits == 0
    }
}

/// `AArch64`'s FPCR as `mrs` and `msr` name it.
const FPCR: u16 = 0x5a20;

/// The control register of the vector floats of x86.
const MXCSR: x86::State = x86::State::FloatControl;

/// The bits of the control register that change what the lifted operations
/// give.
fn fields(isa: Isa) -> Option<u64> {
    match isa {
        // The vector length and stride, flushing, the default NaN and the
        // format of halves as well.
        Isa::Arm32 => Some(0x07f7_0000),
        _ => mode(isa),
    }
}

/// The bits of the control register that hold the rounding mode.
fn mode(isa: Isa) -> Option<u64> {
    match isa {
        Isa::Arm32 | Isa::AArch64 => Some(3 << 22),
        Isa::Mips32 | Isa::Mips64 | Isa::PowerPc | Isa::PowerPc64 => Some(3),
        Isa::RiscV32 | Isa::RiscV64 => Some(0xe0),
        Isa::X86_64 | Isa::I386 => Some(3 << 13),
        _ => None,
    }
}

#[derive(Clone)]
struct State {
    control: Word,
    registers: FxHashMap<RegisterIndex, Word>,
    /// What was stored at an address, and in how many bytes: x86 copies the control
    /// register to and from memory alone.
    memory: FxHashMap<Expr, (u8, Word)>,
}

impl State {
    fn holding(control: Word) -> Self {
        Self {
            control,
            registers: FxHashMap::default(),
            memory: FxHashMap::default(),
        }
    }

    fn join(&mut self, other: &Self) -> bool {
        let control = self.control.join(other.control);
        let mut changed = control != self.control;
        self.control = control;
        self.registers.retain(|register, word| {
            let both = other
                .registers
                .get(register)
                .map_or(Word::UNKNOWN, |other| word.join(*other));
            changed |= both != *word;
            *word = both;
            both.known != 0
        });
        self.memory.retain(|place, stored| {
            let both = other.memory.get(place).map_or(Word::UNKNOWN, |other| {
                if other.0 == stored.0 {
                    stored.1.join(other.1)
                } else {
                    Word::UNKNOWN
                }
            });
            changed |= both != stored.1;
            stored.1 = both;
            both.known != 0
        });
        changed
    }

    fn word(&self, expr: &Expr) -> Word {
        match expr {
            Expr::Const(value, _) => Word::constant(*value),
            Expr::Reg { index, width } => {
                let whole = self.registers.get(index).copied();
                let ones = u64::MAX >> (64 - u32::from(*width));
                whole.unwrap_or(Word::UNKNOWN).and(Word::constant(ones))
            }
            Expr::Load {
                addr,
                width,
                signed: false,
            } => match self.memory.get(addr.as_ref()) {
                Some((bytes, word)) if bytes == width => {
                    let ones = u64::MAX >> (64 - 8 * u32::from(*width));
                    word.and(Word::constant(ones))
                }
                _ => Word::UNKNOWN,
            },
            Expr::SignExtend { value, width } if *width < 8 => {
                let ones = !(u64::MAX << (8 * u32::from(*width)));
                Word::UNKNOWN.with(ones, self.word(value))
            }
            Expr::Bin { op, lhs, rhs, .. } => {
                let (lhs, rhs) = (self.word(lhs), self.word(rhs));
                let count = (rhs.known == u64::MAX && rhs.value < 64).then_some(rhs.value as u32);
                match (op, count) {
                    (BinOp::And, _) => lhs.and(rhs),
                    (BinOp::Or, _) => lhs.or(rhs),
                    (BinOp::Xor, _) => lhs.xor(rhs),
                    (BinOp::Add, _) => lhs.carried(rhs, u64::wrapping_add),
                    (BinOp::Sub, _) => lhs.carried(rhs, u64::wrapping_sub),
                    (BinOp::Shl, Some(count)) => lhs.shifted_left(count),
                    (BinOp::Shr, Some(count)) => lhs.shifted_right(count),
                    _ => Word::UNKNOWN,
                }
            }
            _ => Word::UNKNOWN,
        }
    }

    /// What a machine instruction reads, having left the control register as
    /// it does. `input` is what it writes, if it does.
    fn access(&mut self, instruction: &MachineInstruction, input: Option<Word>) -> Word {
        let control = self.control;
        match *instruction {
            MachineInstruction::MipsFloatControl {
                register: 31,
                write,
            } => {
                if write {
                    self.control = input.unwrap_or(Word::UNKNOWN);
                }
                control
            }
            // The conditions and the exceptions, apart from the mode.
            MachineInstruction::MipsFloatControl {
                register: 25 | 26, ..
            }
            | MachineInstruction::MipsFloatControl { write: false, .. } => Word::UNKNOWN,
            MachineInstruction::MipsFloatControl { write: true, .. } => {
                self.control = Word::UNKNOWN;
                Word::UNKNOWN
            }
            MachineInstruction::RiscvCsr {
                register: register @ (2 | 3),
                change,
            } => {
                // `frm` is a field of `fcsr`.
                let (shift, bits) = if register == 2 { (5, 7) } else { (0, 0xff) };
                let old = control.shifted_right(shift).and(Word::constant(bits));
                if let Some(input) = input {
                    let new = match change {
                        1 => input,
                        2 => old.or(input),
                        _ => old.and(input.not()),
                    };
                    self.control = control.with(bits << shift, new.shifted_left(shift));
                }
                old
            }
            MachineInstruction::PowerPcFloatStatus(status) => {
                match status {
                    FloatStatus::Read => {}
                    FloatStatus::Fields(fields) => {
                        if fields & 1 != 0 {
                            self.control = control.with(0xf, input.unwrap_or(Word::UNKNOWN));
                        }
                    }
                    FloatStatus::Bit { bit, set } => {
                        let value = Word::constant(if set { u64::MAX } else { 0 });
                        self.control = control.with(1 << (31 - bit), value);
                    }
                }
                Word::UNKNOWN.with(0xffff_ffff, control)
            }
            MachineInstruction::ArmFloatStatus { write }
            | MachineInstruction::ArmSystem {
                register: FPCR,
                write,
            }
            | MachineInstruction::X86System(x86::System::State {
                register: MXCSR,
                write,
            }) => {
                if write {
                    self.control = input.unwrap_or(Word::UNKNOWN);
                }
                control
            }
            _ => Word::UNKNOWN,
        }
    }

    fn apply(&mut self, stmt: &Stmt) {
        let written = match &stmt.kind {
            StmtKind::Assign { dest, value, .. } => Some((*dest, self.word(value))),
            StmtKind::Machine {
                instruction,
                inputs,
                outputs,
                ..
            } => {
                let input = inputs.first().map(|input| self.word(input));
                let read = self.access(instruction, input);
                outputs.first().map(|output| (*output, read))
            }
            StmtKind::Unsupported { writes: None, .. } => {
                self.control = Word::UNKNOWN;
                None
            }
            _ => None,
        };
        for_each_write(stmt, |register| {
            self.registers.remove(&register);
            self.memory
                .retain(|addr, _| !reads_register(addr, register));
        });
        match may_write(stmt) {
            _ if keeps_memory(stmt) => {}
            MayWrite::Nothing => {}
            MayWrite::Bytes(addr, width) => self
                .memory
                .retain(|other, (bytes, _)| disjoint(other, *bytes, addr, width)),
            MayWrite::Anything => self.memory.clear(),
        }
        if let StmtKind::Store { addr, value, width } = &stmt.kind {
            self.memory.insert(addr.clone(), (*width, self.word(value)));
        }
        if let Some((dest, word)) = written {
            let ones = u64::MAX >> 64u32.saturating_sub(dest.width.into());
            let word = Word::UNKNOWN.with(ones, word);
            if word.known != 0 {
                self.registers.insert(dest.index, word);
            }
        }
    }
}

/// Whether it is an instruction that only orders the accesses of memory, if that.
fn keeps_memory(stmt: &Stmt) -> bool {
    matches!(&stmt.kind, StmtKind::Machine { instruction, .. }
        if instruction.access() == MachineAccess::None)
}

/// Whether it writes the control register.
fn writes_control(stmt: &Stmt) -> bool {
    let StmtKind::Machine {
        instruction,
        inputs,
        ..
    } = &stmt.kind
    else {
        return false;
    };
    match instruction {
        MachineInstruction::MipsFloatControl { write, .. }
        | MachineInstruction::ArmFloatStatus { write }
        | MachineInstruction::ArmSystem {
            register: FPCR,
            write,
        }
        | MachineInstruction::X86System(x86::System::State {
            register: MXCSR,
            write,
        }) => *write,
        MachineInstruction::RiscvCsr {
            register: 2 | 3, ..
        } => !inputs.is_empty(),
        MachineInstruction::PowerPcFloatStatus(status) => *status != FloatStatus::Read,
        _ => false,
    }
}

/// What is known of the control register before each instruction where it need
/// not hold its defaults. Code that nothing seen leads to, such as a landing
/// pad among `extra_targets`, may begin with any.
pub(super) fn controls(
    isa: Isa,
    blocks: &[Block],
    extra_targets: &FxHashSet<u64>,
) -> FxHashMap<u64, Control> {
    let (Some(fields), Some(mode)) = (fields(isa), mode(isa)) else {
        return FxHashMap::default();
    };
    if !blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(writes_control)
    {
        return FxHashMap::default();
    }
    let mut words: FxHashMap<u64, Word> = FxHashMap::default();
    let entry = State::holding(Word {
        known: fields,
        value: 0,
    });
    let unknown = State::holding(Word::UNKNOWN);
    let cfg = Cfg::normal(blocks);
    let mut analysis = cfg::analysis(|state: &mut State, _, stmt| state.apply(stmt), State::join);
    let mut starts = vec![(0, entry)];
    let seen = cfg::forward(&mut analysis, blocks, &cfg, starts.clone());
    starts.extend(
        blocks
            .iter()
            .enumerate()
            .zip(&seen)
            .filter(|((_, block), seen)| seen.is_none() && extra_targets.contains(&block.start))
            .map(|((index, _), _)| (index, unknown.clone())),
    );
    let entries = cfg::forward(&mut analysis, blocks, &cfg, starts);
    for (block, entry) in blocks.iter().zip(entries) {
        let mut state = entry.unwrap_or_else(|| unknown.clone());
        let mut last = None;
        for stmt in &block.stmts {
            if let Some(at) = stmt.at
                && last != Some(at)
            {
                last = Some(at);
                let word = state.control;
                words
                    .entry(at)
                    .and_modify(|before| *before = before.join(word))
                    .or_insert(word);
            }
            state.apply(stmt);
        }
    }
    words
        .into_iter()
        .map(|(at, word)| {
            let rounding = word.rounding(isa, mode);
            (at, Control { word, rounding })
        })
        .filter(|(_, control)| !control.clear(fields))
        .collect()
}

#[cfg(test)]
mod tests;
