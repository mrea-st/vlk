//! What a function has written to the floating-point status register where each of its
//! instructions runs.

use rustc_hash::{FxHashMap, FxHashSet};

use super::decode::Step;
use super::float;
use super::instruction::{Instruction, Op, Operand};
use crate::lift::Decoded;

const PC: u8 = 15;
/// The registers a call may change, and the kernel no others.
const CLOBBERED: [usize; 6] = [0, 1, 2, 3, 12, 14];

#[derive(Clone, Copy, PartialEq)]
pub(super) enum FloatControl {
    Unwritten,
    Written(u32),
    Unknown,
}

impl FloatControl {
    fn meet(self, other: Self) -> Self {
        if self == other { self } else { Self::Unknown }
    }
}

/// The state before each instruction control was seen to reach, by its address; empty for
/// a function that never writes the register.
#[derive(Default)]
pub(super) struct FloatControls(FxHashMap<u64, FloatControl>);

impl FloatControls {
    pub(super) fn at(&self, pc: u64) -> FloatControl {
        if self.0.is_empty() {
            return FloatControl::Unwritten;
        }
        self.0.get(&pc).copied().unwrap_or(FloatControl::Unknown)
    }

    /// `jumped` are the addresses that jumps through a register or a table reach.
    pub(super) fn of(decoded: &[Decoded<Step>], jumped: &FxHashSet<u64>) -> Self {
        let writes = writes(decoded, jumped);
        if writes.is_empty() {
            return Self::default();
        }
        let places: FxHashMap<u64, usize> = decoded
            .iter()
            .enumerate()
            .map(|(index, step)| (step.pc, index))
            .collect();
        let jumped: Vec<usize> = jumped
            .iter()
            .filter_map(|target| places.get(target).copied())
            .collect();
        let mut before: Vec<Option<FloatControl>> = vec![None; decoded.len()];
        let mut through_jumps: Option<FloatControl> = None;
        let mut work = Vec::new();
        reach(&mut before[0], FloatControl::Unwritten);
        work.push(0);
        while let Some(index) = work.pop() {
            let step = &decoded[index];
            let Some(state) = before[index] else {
                continue;
            };
            let after = match (writes.get(&index), &step.instruction) {
                (
                    Some(written),
                    Step::Execute {
                        condition: Some(_),
                        guarded: false,
                        ..
                    },
                ) => state.meet(*written),
                (Some(written), _) => *written,
                (None, _) => state,
            };
            let next = Next::of(&step.instruction);
            let following = next.follows.then_some(step.next);
            for target in following.into_iter().chain(next.target) {
                if let Some(&target) = places.get(&target)
                    && reach(&mut before[target], after)
                {
                    work.push(target);
                }
            }
            if next.jumps && reach(&mut through_jumps, after) {
                let state = through_jumps.unwrap_or(after);
                for &target in &jumped {
                    if reach(&mut before[target], state) {
                        work.push(target);
                    }
                }
            }
        }
        Self(
            decoded
                .iter()
                .zip(before)
                .filter_map(|(step, state)| match &step.instruction {
                    Step::Execute { pc, .. } => Some((*pc, state?)),
                    _ => None,
                })
                .collect(),
        )
    }
}

/// Adds a way into an instruction, and tells whether that changes what is known there.
fn reach(before: &mut Option<FloatControl>, state: FloatControl) -> bool {
    let met = before.map_or(state, |before| before.meet(state));
    before.replace(met) != Some(met)
}

/// Where control goes after a step.
struct Next {
    follows: bool,
    target: Option<u64>,
    /// Whether it may go to an address in a register or a table.
    jumps: bool,
}

impl Next {
    fn of(step: &Step) -> Self {
        let passing = |target| Self {
            follows: true,
            target,
            jumps: false,
        };
        let (condition, guarded, instruction, target) = match step {
            Step::Guard { target, .. } => return passing(Some(*target)),
            Step::Undecodable => return passing(None),
            Step::Execute {
                condition,
                guarded,
                instruction,
                target,
                ..
            } => (condition, guarded, instruction, target),
        };
        let direct = matches!(instruction.op, Op::Branch { .. } | Op::BranchZero { .. });
        // Any other jump through a register may be a call, whose link register an earlier
        // instruction wrote.
        let away = matches!(
            instruction.op,
            Op::Branch { .. }
                | Op::BranchRegister { m: 14 }
                | Op::BranchTable { .. }
                | Op::TransferMultiple { .. }
        ) && instruction.written() >> PC != 0;
        Self {
            follows: !away || condition.is_some() && !guarded,
            target: target.filter(|_| direct),
            jumps: !direct && !calls(instruction) && instruction.written() >> PC != 0,
        }
    }
}

fn calls(instruction: &Instruction) -> bool {
    matches!(instruction.op, Op::Call { .. } | Op::CallRegister { .. })
}

/// The value each step that writes the status register gives it, where the straight line of
/// code before it shows one.
fn writes(decoded: &[Decoded<Step>], jumped: &FxHashSet<u64>) -> FxHashMap<usize, FloatControl> {
    let written = |step: &Step| match step {
        Step::Execute { instruction, .. } => match instruction.op {
            Op::Float(float::Instruction::WriteStatus { core }) => Some(core),
            _ => None,
        },
        _ => None,
    };
    let mut writes = FxHashMap::default();
    if !decoded
        .iter()
        .any(|step| written(&step.instruction).is_some())
    {
        return writes;
    }
    let targets: FxHashSet<u64> = decoded
        .iter()
        .filter_map(|step| Next::of(&step.instruction).target)
        .collect();
    let mut constants = [None; 16];
    let mut expected = None;
    for (index, step) in decoded.iter().enumerate() {
        if expected != Some(step.pc) || targets.contains(&step.pc) || jumped.contains(&step.pc) {
            constants = [None; 16];
        }
        expected = Some(step.next);
        let Step::Execute {
            condition,
            instruction,
            ..
        } = &step.instruction
        else {
            if matches!(step.instruction, Step::Undecodable) {
                constants = [None; 16];
            }
            continue;
        };
        if let Some(core) = written(&step.instruction) {
            let value = constants[usize::from(core)];
            writes.insert(
                index,
                value.map_or(FloatControl::Unknown, FloatControl::Written),
            );
        }
        if instruction.leaves() {
            for register in CLOBBERED {
                constants[register] = None;
            }
        }
        let result = assigned(instruction, &constants).filter(|_| condition.is_none());
        let changed = instruction.written();
        for (register, constant) in constants.iter_mut().enumerate() {
            if changed >> register & 1 != 0 {
                *constant = result;
            }
        }
    }
    writes
}

/// The constant that an instruction writing one register gives it.
fn assigned(instruction: &Instruction, constants: &[Option<u32>; 16]) -> Option<u32> {
    match instruction.op {
        Op::Move {
            inverted,
            operand: Operand::Immediate { value, .. },
            ..
        } => Some(if inverted { !value } else { value }),
        Op::MoveHalf {
            value, top: false, ..
        } => Some(value.into()),
        Op::MoveHalf {
            d,
            value,
            top: true,
        } => constants[usize::from(d)].map(|low| low & 0xffff | u32::from(value) << 16),
        _ => None,
    }
}
