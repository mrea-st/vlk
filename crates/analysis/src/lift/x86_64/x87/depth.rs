//! How many values the x87 register stack holds before each instruction. The ABIs leave
//! it empty at a function's entry and at a call, and after a call it holds only what the
//! callee returns there, which the caller always takes off again.

use iced_x86::{FlowControl, Instruction, InstructionInfoFactory, Mnemonic, OpAccess, Register};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::lift::Decoded;

/// A function returns at most two values there, the parts of a complex number.
const MOST_RESULTS: u8 = 2;

#[derive(Clone, PartialEq)]
enum State {
    Holds {
        values: u8,
        /// The calls last made on the ways here: one of them returned a value
        /// where the code takes more off the stack than it put there.
        calls: Vec<u64>,
    },
    /// The top is register 0, as an empty stack has it and as an instruction on
    /// multimedia registers makes it, and the number of values unknown.
    AtFirst,
    Unknown,
}

pub(super) struct Depths {
    /// The depth before each instruction, where every way there agrees.
    before: FxHashMap<u64, u8>,
    /// The instructions before which the top is register 0.
    at_first: FxHashSet<u64>,
}

impl Depths {
    pub(super) fn before(&self, address: u64) -> Option<u8> {
        self.before.get(&address).copied()
    }

    pub(super) fn at_first(&self, address: u64) -> bool {
        self.at_first.contains(&address)
    }

    /// `target` gives where a branch or call goes, and `returns` whether the
    /// function at an address returns.
    pub(super) fn find(
        decoded: &[Decoded<Instruction>],
        extra_targets: &FxHashSet<u64>,
        target: &dyn Fn(&Instruction) -> Option<u64>,
        returns: &dyn Fn(u64) -> bool,
    ) -> Option<Self> {
        let index: FxHashMap<u64, usize> = decoded
            .iter()
            .enumerate()
            .map(|(index, decoded)| (decoded.pc, index))
            .collect();
        let mut walk = Walk {
            decoded,
            index,
            tables: extra_targets,
            target,
            returns,
            info: InstructionInfoFactory::new(),
            results: FxHashMap::default(),
            shown: FxHashMap::default(),
        };
        // Each round knows more of the results the calls leave.
        for _ in 0..=2 * MOST_RESULTS {
            let states = walk.round();
            if !walk.shown.is_empty() {
                walk.results.extend(walk.shown.drain());
                continue;
            }
            let at_first = decoded
                .iter()
                .zip(&states)
                .filter(|(_, state)| {
                    matches!(state, Some(State::Holds { values: 0, .. } | State::AtFirst))
                })
                .map(|(decoded, _)| decoded.pc)
                .collect();
            let before = decoded
                .iter()
                .zip(states)
                .filter_map(|(decoded, state)| match state {
                    Some(State::Holds { values, .. })
                        if needed(&mut walk.info, &decoded.instruction) <= values =>
                    {
                        Some((decoded.pc, values))
                    }
                    _ => None,
                })
                .collect();
            return Some(Self { before, at_first });
        }
        None
    }
}

struct Walk<'a> {
    decoded: &'a [Decoded<Instruction>],
    index: FxHashMap<u64, usize>,
    /// Where jump tables and the unwinder enter the code.
    tables: &'a FxHashSet<u64>,
    target: &'a dyn Fn(&Instruction) -> Option<u64>,
    returns: &'a dyn Fn(u64) -> bool,
    info: InstructionInfoFactory,
    /// How many values each call leaves, as far as earlier rounds showed.
    results: FxHashMap<u64, u8>,
    /// The calls this round shows to leave more.
    shown: FxHashMap<u64, u8>,
}

impl Walk<'_> {
    /// The state before each instruction reached.
    fn round(&mut self) -> Vec<Option<State>> {
        let empty = State::Holds {
            values: 0,
            calls: Vec::new(),
        };
        let mut states: Vec<Option<State>> = vec![None; self.decoded.len()];
        let entries: Vec<usize> = std::iter::once(0)
            .chain(
                self.tables
                    .iter()
                    .filter_map(|target| self.index.get(target).copied()),
            )
            .collect();
        for entry in entries {
            // A landing pad is entered as after a call; a jump table's cases
            // are reached from the jump.
            if states.get(entry).is_some_and(Option::is_none) {
                states[entry] = Some(empty.clone());
                self.flow(entry, &mut states);
            }
        }
        states
    }

    fn flow(&mut self, entry: usize, states: &mut [Option<State>]) {
        let mut work = vec![entry];
        while let Some(at) = work.pop() {
            let state = states[at].clone().expect("a state reached");
            let Decoded {
                pc,
                next,
                instruction,
            } = &self.decoded[at];
            let after = self.step(*pc, *next, instruction, state);
            let target = (self.target)(instruction);
            let mut successors: Vec<u64> = Vec::new();
            match instruction.flow_control() {
                FlowControl::Return | FlowControl::Exception => {}
                FlowControl::UnconditionalBranch => successors.extend(target),
                FlowControl::ConditionalBranch => {
                    successors.extend(target.into_iter().chain([*next]))
                }
                FlowControl::IndirectBranch => successors.extend(self.tables),
                FlowControl::Call
                    if target.is_some_and(|target| target != *next && !(self.returns)(target)) => {}
                _ => successors.push(*next),
            }
            for successor in successors {
                let Some(&successor) = self.index.get(&successor) else {
                    continue;
                };
                let joined = match states[successor].clone() {
                    None => after.clone(),
                    Some(held) => self.join(held, after.clone()),
                };
                if states[successor].as_ref() != Some(&joined) {
                    states[successor] = Some(joined);
                    work.push(successor);
                }
            }
        }
    }

    fn step(&mut self, pc: u64, next: u64, instruction: &Instruction, state: State) -> State {
        if matches!(
            instruction.mnemonic(),
            Mnemonic::Fninit | Mnemonic::Fnsave | Mnemonic::Emms
        ) {
            return State::Holds {
                values: 0,
                calls: Vec::new(),
            };
        }
        let State::Holds { values, calls } = state else {
            let kept = state == State::AtFirst
                && !super::is_x87(instruction)
                && !super::restores_registers(instruction.mnemonic())
                && !matches!(
                    instruction.flow_control(),
                    FlowControl::Call | FlowControl::IndirectCall
                );
            return if kept { State::AtFirst } else { State::Unknown };
        };
        if matches!(
            instruction.flow_control(),
            FlowControl::Call | FlowControl::IndirectCall
        ) {
            // A call of the next instruction only pushes its address.
            if (self.target)(instruction) == Some(next) {
                return State::Holds { values, calls };
            }
            if values != 0 {
                return State::Unknown;
            }
            return State::Holds {
                values: self.results.get(&pc).copied().unwrap_or(0),
                calls: vec![pc],
            };
        }
        match instruction.mnemonic() {
            other if super::restores_registers(other) => return State::Unknown,
            Mnemonic::Fldenv | Mnemonic::Ffree | Mnemonic::Fincstp | Mnemonic::Fdecstp => {
                return State::Unknown;
            }
            _ if super::is_multimedia(instruction) => {
                return if values == 0 {
                    State::AtFirst
                } else {
                    State::Unknown
                };
            }
            _ => {}
        }
        if !super::is_x87(instruction) {
            return State::Holds { values, calls };
        }
        let needed = needed(&mut self.info, instruction);
        let State::Holds { values, calls } = self.raise(values, calls, needed) else {
            return State::Unknown;
        };
        let after = i32::from(values) - instruction.fpu_stack_increment_info().increment();
        match u8::try_from(after) {
            Ok(values @ 0..=8) => State::Holds { values, calls },
            _ => State::Unknown,
        }
    }

    /// The state once the code is known to find `needed` values where `values`
    /// were counted: the calls last made returned the others.
    fn raise(&mut self, values: u8, calls: Vec<u64>, needed: u8) -> State {
        if needed <= values {
            return State::Holds { values, calls };
        }
        if calls.is_empty() {
            return State::Unknown;
        }
        for call in &calls {
            let results = self.results.get(call).copied().unwrap_or(0) + needed - values;
            if results > MOST_RESULTS {
                return State::Unknown;
            }
            let shown = self.shown.entry(*call).or_default();
            *shown = results.max(*shown);
        }
        State::Holds {
            values: needed,
            calls,
        }
    }

    fn join(&mut self, held: State, other: State) -> State {
        let at_first =
            |state: &State| matches!(state, State::Holds { values: 0, .. } | State::AtFirst);
        if held == State::AtFirst || other == State::AtFirst {
            return if at_first(&held) && at_first(&other) {
                State::AtFirst
            } else {
                State::Unknown
            };
        }
        let (
            State::Holds { values, mut calls },
            State::Holds {
                values: other_values,
                calls: other_calls,
            },
        ) = (held, other)
        else {
            return State::Unknown;
        };
        let most = values.max(other_values);
        let raised = if values < most {
            self.raise(values, calls.clone(), most)
        } else {
            self.raise(other_values, other_calls.clone(), most)
        };
        if raised == State::Unknown {
            return State::Unknown;
        }
        calls.extend(other_calls);
        calls.sort_unstable();
        calls.dedup();
        State::Holds {
            values: most,
            calls,
        }
    }
}

/// How many values the stack holds at least where `instruction` runs: one up to
/// the last register it reads.
fn needed(info: &mut InstructionInfoFactory, instruction: &Instruction) -> u8 {
    info.info(instruction)
        .used_registers()
        .iter()
        .filter(|used| {
            used.register().is_st()
                && !matches!(used.access(), OpAccess::Write | OpAccess::CondWrite)
        })
        .map(|used| (used.register() as u32 - Register::ST0 as u32) as u8 + 1)
        .max()
        .unwrap_or(0)
}

#[cfg(test)]
mod tests;
