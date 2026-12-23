//! The rounding mode before each instruction of a function that writes it.
//!
//! The mode is a field of the float control register, which the ABIs have hold
//! its default, to the nearest, as a function is entered and as a call
//! returns. Code that writes it mostly changes a few bits of what it read
//! there, so what is followed is which bits of a register are known.

use rustc_hash::{FxHashMap, FxHashSet};

use vlk_base::target::Isa;
use vlk_ir::ir::cfg::{self, Cfg};
use vlk_ir::ir::visit::for_each_write;
use vlk_ir::ir::{BinOp, Block, Expr, FloatStatus, MachineInstruction, Rounding, Stmt, StmtKind};

/// The bits `known` have the values in `value`, which is zero in the others.
#[derive(Clone, Copy, PartialEq, Eq)]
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
}

/// The bits of the control register that hold the mode.
fn mode(isa: Isa) -> Option<u64> {
    match isa {
        Isa::Mips32 | Isa::Mips64 | Isa::PowerPc | Isa::PowerPc64 => Some(3),
        Isa::RiscV32 | Isa::RiscV64 => Some(0xe0),
        _ => None,
    }
}

#[derive(Clone)]
struct State {
    control: Word,
    registers: FxHashMap<u16, Word>,
}

impl State {
    fn holding(control: Word) -> Self {
        Self {
            control,
            registers: FxHashMap::default(),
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
        });
        if let Some((dest, word)) = written
            && dest.width == 64
            && word.known != 0
        {
            self.registers.insert(dest.index, word);
        }
    }

    fn rounding(&self, isa: Isa) -> Option<Rounding> {
        let mode = mode(isa)?;
        if self.control.known & mode != mode {
            return None;
        }
        let value = (self.control.value & mode) >> mode.trailing_zeros();
        match isa {
            Isa::RiscV32 | Isa::RiscV64 => match value {
                0 => Some(Rounding::NearestEven),
                1 => Some(Rounding::TowardZero),
                2 => Some(Rounding::Down),
                3 => Some(Rounding::Up),
                4 => Some(Rounding::NearestAway),
                _ => None,
            },
            _ => Some(match value {
                0 => Rounding::NearestEven,
                1 => Rounding::TowardZero,
                2 => Rounding::Up,
                _ => Rounding::Down,
            }),
        }
    }
}

/// The mode before each instruction that does not round to the nearest, none
/// where it is not known. Code that nothing seen leads to, such as a landing
/// pad among `extra_targets`, may begin in any.
pub(super) fn modes(
    isa: Isa,
    blocks: &[Block],
    extra_targets: &FxHashSet<u64>,
) -> FxHashMap<u64, Option<Rounding>> {
    let mut modes = FxHashMap::default();
    let Some(mode) = mode(isa) else {
        return modes;
    };
    let accesses = |stmt: &Stmt| {
        matches!(&stmt.kind, StmtKind::Machine { instruction, .. }
            if instruction.uses_float_environment())
    };
    if !blocks.iter().flat_map(|block| &block.stmts).any(accesses) {
        return modes;
    }
    let entry = State::holding(Word {
        known: mode,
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
                let rounding = state.rounding(isa);
                modes
                    .entry(at)
                    .and_modify(|mode| {
                        if *mode != rounding {
                            *mode = None;
                        }
                    })
                    .or_insert(rounding);
            }
            state.apply(stmt);
        }
    }
    modes.retain(|_, rounding| *rounding != Some(Rounding::NearestEven));
    modes
}

#[cfg(test)]
mod tests;
