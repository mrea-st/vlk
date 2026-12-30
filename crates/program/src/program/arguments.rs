use serde::{Deserialize, Serialize};
use vlk_arch::arch::RegisterIndex;
use vlk_types::types::{
    AbiLocation, AbiPiece, Convention, Passing, RegisterClass, Registers, ValueAbi,
};

/// The arguments a function takes.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Arguments {
    /// Those in integer registers, then those on the stack, then those in floating-point
    /// registers. What the calls of an import show under a convention that counts both
    /// kinds together is in the order of the positions, and what the prototype of a
    /// library function declares for a target of 64-bit words is in its order.
    pub values: Vec<ValueAbi>,
    pub source: Source,
    /// The registers its body reads of them, not those it only passes on to functions that
    /// do not; a declaration tells none.
    pub read: Option<Registers>,
    /// The registers it may take arguments after `values` from, where it takes any.
    pub further: Option<Further>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Source {
    Declared,
    Code,
    /// The calls of an import nothing declares: `values` are the least it takes.
    Calls,
}

/// The kinds of registers that may hold further arguments.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct Further {
    pub integers: bool,
    pub floats: bool,
}

impl Arguments {
    /// The first `integers` integer registers, and words of the stack for those past the
    /// last register and for `stack` more.
    #[must_use]
    pub fn leading(convention: Convention, integers: usize, stack: usize) -> Self {
        let registers = convention.arguments();
        let in_registers = integers.min(registers.len());
        let word = convention.stack_slot_bytes() as u64;
        let mut arguments = Self {
            values: registers[..in_registers]
                .iter()
                .map(|register| {
                    let class = Some(RegisterClass::Integer);
                    ValueAbi::scalar(AbiLocation::Register(*register), word, class)
                })
                .collect(),
            source: Source::Code,
            read: None,
            further: None,
        };
        for slot in 0..integers - in_registers + stack {
            arguments.push_stack(convention, slot, &[0], false);
        }
        arguments
    }

    #[must_use]
    pub fn with_floats(mut self, registers: &[RegisterIndex]) -> Self {
        self.values.extend(registers.iter().map(|register| {
            let class = Some(RegisterClass::Simd);
            ValueAbi::scalar(AbiLocation::Register(*register), 8, class)
        }));
        self
    }

    /// Makes the float in `register` one of single precision.
    pub fn take_single(&mut self, register: RegisterIndex) {
        for value in &mut self.values {
            if let Passing::Direct(pieces) = &value.passing
                && let [piece] = pieces.as_slice()
                && piece.location == AbiLocation::Register(register)
                && piece.class == Some(RegisterClass::Simd)
            {
                *value = ValueAbi::scalar(piece.location, 4, piece.class);
            }
        }
    }

    /// The registers in which it takes a float of single precision.
    pub fn singles(&self) -> impl Iterator<Item = RegisterIndex> {
        self.pieces().filter_map(|piece| match piece.location {
            AbiLocation::Register(register)
                if piece.class == Some(RegisterClass::Simd) && piece.bytes == 4 =>
            {
                Some(register)
            }
            _ => None,
        })
    }

    /// Adds one value on the stack from the word `slot` on, of which `widths` are the
    /// bytes read of each word, zero for all of it.
    pub fn push_stack(
        &mut self,
        convention: Convention,
        slot: usize,
        widths: &[u8],
        aggregate: bool,
    ) {
        let word = convention.stack_slot_bytes() as u64;
        let begin = convention.stack_arguments().unwrap_or(0);
        let pieces: Vec<AbiPiece> = widths
            .iter()
            .enumerate()
            .map(|(at, width)| AbiPiece {
                location: AbiLocation::Stack(begin + ((slot + at) as u64 * word) as i64),
                low: 0,
                copy: None,
                object_offset: at as u64 * word,
                bytes: match u64::from(*width) {
                    0 => word,
                    width => width.min(word),
                },
                class: None,
            })
            .collect();
        let size = pieces
            .last()
            .map_or(0, |last| last.object_offset + last.bytes);
        self.values.push(ValueAbi {
            aggregate,
            size,
            alignment: word,
            defined_bits: pieces
                .iter()
                .map(|piece| (piece.object_offset * 8, piece.bytes * 8))
                .collect(),
            passing: Passing::Direct(pieces),
        });
    }

    pub fn pieces(&self) -> impl Iterator<Item = &AbiPiece> {
        self.values.iter().flat_map(pieces)
    }

    pub fn registers(&self) -> impl Iterator<Item = RegisterIndex> {
        self.pieces().filter_map(|piece| match piece.location {
            AbiLocation::Register(register) => Some(register),
            AbiLocation::Stack(_) => None,
        })
    }

    /// Whether `register` may hold an argument, as far as the places tell.
    #[must_use]
    pub fn may_take(&self, convention: Convention, register: RegisterIndex) -> bool {
        self.registers().any(|known| known == register)
            || self.further.is_some_and(|further| further.integers)
                && convention.arguments().contains(&register)
    }

    /// Whether it takes no argument at all, as far as is known.
    #[must_use]
    pub fn none(&self) -> bool {
        self.values.is_empty() && self.further.is_none()
    }

    /// How many of `registers` hold arguments.
    #[must_use]
    pub fn count_in(&self, registers: &[RegisterIndex]) -> usize {
        self.registers()
            .filter(|register| registers.contains(register))
            .count()
    }

    /// The positions of the arguments `registers` hold.
    #[must_use]
    pub fn positions_in(&self, registers: &[RegisterIndex]) -> Vec<usize> {
        self.pieces()
            .enumerate()
            .filter(|(_, piece)| {
                matches!(piece.location, AbiLocation::Register(register)
                    if registers.contains(&register))
            })
            .map(|(position, _)| position)
            .collect()
    }

    /// The offset of each word on the stack from the first argument there, and the bytes
    /// read of it.
    pub fn stack(&self, convention: Convention) -> impl Iterator<Item = (i64, u8)> {
        let begin = convention.stack_arguments().unwrap_or(0);
        self.pieces().filter_map(move |piece| match piece.location {
            AbiLocation::Stack(offset) => Some((offset - begin, piece.bytes as u8)),
            AbiLocation::Register(_) => None,
        })
    }

    /// Whether each call tells how many arguments it passes.
    #[must_use]
    pub fn counted_by_call(&self) -> bool {
        match self.source {
            Source::Declared => false,
            Source::Code => self.further.is_some(),
            Source::Calls => true,
        }
    }

    /// How many places of integer arguments `values` take where each call tells how many
    /// arguments it passes, and else zero.
    #[must_use]
    pub fn counted(&self, convention: Convention) -> usize {
        if !self.counted_by_call() {
            0
        } else if convention.counts_floats_with_integers() {
            self.values.len()
        } else if self.source == Source::Code {
            self.values.len() - self.count_in(convention.float_arguments())
        } else {
            // A float o32 passes takes the places of integers before the next one.
            let registers = convention.arguments();
            self.registers()
                .filter_map(|register| registers.iter().position(|known| *known == register))
                .max()
                .map_or(0, |last| last + 1)
        }
    }

    /// Keeps the general or the float register of a place both have, as `passed` tells,
    /// under the conventions that give an argument one place for either.
    pub fn choose_places(&mut self, convention: Convention, passed: Registers) {
        let integers = convention.arguments();
        let floats = convention.float_arguments();
        if self.count_in(floats) == 0 {
            return;
        }
        let place =
            |registers: &[RegisterIndex], register| registers.iter().position(|r| *r == register);
        let in_order: Vec<usize> = convention
            .float_positions(self.count_in(floats), |register| passed.contains(register))
            .collect();
        // The float register of a place that only it is read in.
        let in_float = |position: usize| {
            floats
                .get(position)
                .is_some_and(|register| passed.contains(*register))
                && !passed.contains(integers[position])
        };
        // The words the floats of o32 take, which come first, each double at an even one. A
        // function that reads a general register of these takes its arguments otherwise.
        let covered = self
            .pieces()
            .filter(|piece| {
                let mut floats = floats.iter();
                floats.any(|register| piece.location == AbiLocation::Register(*register))
            })
            .fold(0, |words: u64, piece| {
                words.next_multiple_of(piece.bytes / 4) + piece.bytes / 4
            });
        let mut before = (0u64..)
            .zip(integers)
            .take_while(|(word, _)| *word < covered);
        let conforms = !before.any(|(_, register)| passed.contains(*register));
        self.values.retain(|value| {
            let Some(AbiLocation::Register(register)) =
                pieces(value).first().map(|piece| piece.location)
            else {
                return true;
            };
            match (place(integers, register), place(floats, register)) {
                (Some(position), _) => match convention {
                    Convention::N64 | Convention::Win64 => !in_float(position),
                    // A float takes the place of general registers, which then hold none.
                    Convention::O32 => {
                        passed.contains(register) || conforms && position as u64 >= covered
                    }
                    Convention::Elfv2 => !in_order.contains(&position),
                    _ => true,
                },
                (_, Some(position)) => {
                    !matches!(convention, Convention::N64 | Convention::Win64) || in_float(position)
                }
                _ => true,
            }
        });
    }

    /// What both tell together, which is never less than either; what the body reads is
    /// what `next` found, and unknown where it found none.
    #[must_use]
    pub fn join(self, next: Self, convention: Convention) -> Self {
        let read = match (self.read, next.read) {
            (Some(a), Some(b)) => Some(a.union(b)),
            (_, read) => read,
        };
        let further = match (self.further, next.further) {
            (Some(a), Some(b)) => Some(Further {
                integers: a.integers || b.integers,
                floats: a.floats || b.floats,
            }),
            (a, b) => a.or(b),
        };
        // Where it takes further arguments, only the named ones are values.
        let (values, source) = match (self.further.is_some(), next.further.is_some()) {
            (true, false) => (self.values, self.source),
            (false, true) => (next.values, next.source),
            (true, true) if self.values.len() > next.values.len() => (self.values, self.source),
            (true, true) => (next.values, next.source),
            (false, false) => {
                let found = next.values.len();
                let values = joined(self.values, next.values, convention);
                let source = if values.len() == found {
                    next.source
                } else {
                    Source::Code
                };
                (values, source)
            }
        };
        let mut joined = Self {
            values,
            source,
            read,
            further,
        };
        if joined.source != Source::Declared
            && let Some(read) = read
        {
            joined.choose_places(convention, read);
        }
        joined
    }
}

fn pieces(value: &ValueAbi) -> &[AbiPiece] {
    match &value.passing {
        Passing::Direct(pieces) => pieces,
        Passing::Indirect { .. } => &[],
    }
}

/// The values of both, the larger one of a place: in the order of the one that has them all,
/// and otherwise the integer registers, the stack and the floating-point registers.
fn joined(one: Vec<ValueAbi>, other: Vec<ValueAbi>, convention: Convention) -> Vec<ValueAbi> {
    if other.iter().all(|value| one.contains(value)) {
        return one;
    }
    if one.iter().all(|value| other.contains(value)) {
        return other;
    }
    let place = |value: &ValueAbi| {
        let position =
            |registers: &[RegisterIndex], register| registers.iter().position(|r| *r == register);
        match pieces(value).first()?.location {
            AbiLocation::Stack(offset) => Some((1, offset)),
            AbiLocation::Register(register) => {
                if let Some(at) = position(convention.arguments(), register) {
                    Some((0, at as i64))
                } else if let Some(at) = position(convention.float_arguments(), register) {
                    Some((2, at as i64))
                } else {
                    Some((3, i64::from(register)))
                }
            }
        }
    };
    let mut values = [one, other].concat();
    values.sort_by_key(|value| (place(value), std::cmp::Reverse(value.size)));
    let mut joined: Vec<ValueAbi> = Vec::new();
    for value in values {
        let first = pieces(&value).first().map(|piece| piece.location);
        match joined.last_mut() {
            Some(last)
                if pieces(last)
                    .iter()
                    .any(|piece| Some(piece.location) == first) =>
            {
                last.aggregate |= value.aggregate;
            }
            _ => joined.push(value),
        }
    }
    joined
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn joining_keeps_the_declared_order() {
        let convention = Convention::SysV;
        let floats =
            Arguments::leading(convention, 0, 0).with_floats(&[convention.float_arguments()[0]]);
        let integers = Arguments::leading(convention, 1, 0);
        let mut declared = floats.clone();
        declared.values.extend(integers.values.clone());
        for other in [&declared, &floats, &integers] {
            assert_eq!(
                declared.clone().join(other.clone(), convention).values,
                declared.values
            );
            assert_eq!(
                other.clone().join(declared.clone(), convention).values,
                declared.values
            );
        }
    }
}
