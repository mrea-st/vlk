use rustc_hash::FxHashSet;

use super::decode::{self, Alu, Branch, FloatFormat, Instruction, Op, Variant};
use super::{Half, Step, text};
use crate::lift::{Decoded, known};

pub(super) fn written_register(instruction: &Instruction) -> Option<u8> {
    let Instruction { op, rt, rd, .. } = *instruction;
    Some(match op {
        Op::Register(_)
        | Op::Shift(_)
        | Op::DoubleRegister(_)
        | Op::DoubleShift(_)
        | Op::SwapHalves
        | Op::MultiplyLow
        | Op::MoveFromHi
        | Op::MoveFromLo
        | Op::MoveIfZero
        | Op::MoveIfNotZero
        | Op::CountLeading { .. }
        | Op::SignExtendByte
        | Op::SignExtendHalf
        | Op::SwapBytesInHalves { .. }
        | Op::SelectOnFlag { .. }
        | Op::ShiftAdd { .. }
        | Op::SelectZero { .. }
        | Op::Product { .. }
        | Op::Quotient { .. }
        | Op::Align { .. }
        | Op::BitSwap { .. } => rd,
        Op::Immediate(_)
        | Op::DoubleImmediate
        | Op::Lui
        | Op::Extract { .. }
        | Op::Insert { .. }
        | Op::Load { .. }
        | Op::LoadLeft { .. }
        | Op::LoadRight { .. }
        | Op::LoadLinked { .. }
        | Op::StoreConditional { .. }
        | Op::ReadHardware
        | Op::AddPc { .. }
        | Op::LoadPc { .. }
        | Op::AddUpper { .. }
        | Op::DoubleTransfer { to_float: false }
        | Op::FloatControl { write: false }
        | Op::FloatTransfer {
            to_float: false, ..
        } => rt,
        _ => return None,
    })
}

/// The float register an instruction writes.
pub(super) fn written_float(instruction: &Instruction) -> Option<i64> {
    let Instruction {
        op, rt, rd, imm, ..
    } = *instruction;
    Some(
        match op {
            Op::FloatArithmetic { .. }
            | Op::FloatMultiplyAdd { .. }
            | Op::FloatConvert { .. }
            | Op::FloatToWord { .. }
            | Op::FloatToLong { .. }
            | Op::FloatSelect { .. }
            | Op::FloatLoadIndexed { .. }
            | Op::FloatCompareMask { .. }
            | Op::FloatChoose { .. }
            | Op::FloatFused { .. }
            | Op::FloatExtreme { .. }
            | Op::FloatRound { .. }
            | Op::FloatClass { .. } => imm,
            Op::FloatLoad { .. } => i64::from(rt),
            Op::FloatTransfer { to_float: true, .. } | Op::DoubleTransfer { to_float: true } => {
                i64::from(rd)
            }
            _ => return None,
        } & 31,
    )
}

/// The bytes an unaligned access reaches, past the first: 3 for a word, 7
/// for a doubleword.
fn unaligned_span(op: Op) -> Option<i64> {
    match op {
        Op::LoadLeft { double }
        | Op::LoadRight { double }
        | Op::StoreLeft { double }
        | Op::StoreRight { double } => Some(if double { 7 } else { 3 }),
        _ => None,
    }
}

/// The left half holds the most significant bytes, three bytes (seven for a
/// doubleword) past the right on a little-endian processor and as many before it on a
/// big-endian one.
pub(super) fn unaligned_pair(
    first: &Instruction,
    second: &Instruction,
    big: bool,
) -> Option<Instruction> {
    let (right, left) = match (first.op, second.op) {
        (Op::LoadRight { double: a }, Op::LoadLeft { double: b })
        | (Op::StoreRight { double: a }, Op::StoreLeft { double: b })
            if a == b =>
        {
            (first, second)
        }
        (Op::LoadLeft { double: a }, Op::LoadRight { double: b })
        | (Op::StoreLeft { double: a }, Op::StoreRight { double: b })
            if a == b =>
        {
            (second, first)
        }
        _ => return None,
    };
    let span = unaligned_span(right.op)?;
    let (low, high) = if big { (left, right) } else { (right, left) };
    (right.rs == left.rs
        && right.rt == left.rt
        && high.imm == low.imm + span
        && (right.rs != right.rt || matches!(right.op, Op::StoreRight { .. })))
    .then_some(Instruction {
        imm: low.imm,
        ..*right
    })
}

/// The pairs of float registers an instruction uses for a double, or
/// whose odd register it names: a bit for each.
pub(super) fn shared_pairs(instruction: &Instruction) -> u16 {
    // Each MIPS64 float register holds a double by itself.
    if instruction.wide {
        return 0;
    }
    let Instruction {
        op,
        rs,
        rt,
        rd,
        imm,
        ..
    } = *instruction;
    let (fr, ft, fs, fd) = (i64::from(rs), i64::from(rt), i64::from(rd), imm);
    let operands: &[(i64, bool)] = match op {
        Op::FloatArithmetic { double, .. } => &[(fd, double), (fs, double), (ft, double)],
        Op::FloatMultiplyAdd { double, .. } => {
            &[(fd, double), (fr, double), (fs, double), (ft, double)]
        }
        Op::FloatConvert { from, double } => &[(fd, double), (fs, from == FloatFormat::Double)],
        Op::FloatToWord { double, .. } => &[(fd, false), (fs, double)],
        Op::FloatCompare { double, .. } => &[(fs, double), (ft, double)],
        Op::FloatSelect { double, .. } => &[(fd, double), (fs, double)],
        Op::FloatTransfer { high, .. } => &[(fs, high)],
        Op::FloatLoad { double } | Op::FloatStore { double } => &[(ft, double)],
        Op::FloatLoadIndexed { double } => &[(fd, double)],
        Op::FloatStoreIndexed { double } => &[(fs, double)],
        _ => &[],
    };
    operands
        .iter()
        .filter(|(register, double)| *double || register & 1 == 1)
        .fold(0, |pairs, (register, _)| pairs | 1 << ((register & 31) / 2))
}

/// `sll $zero, $zero, 0`
pub(super) const NOP: Instruction = Instruction {
    op: Op::Shift(Alu::ShiftLeft),
    rs: 0,
    rt: 0,
    rd: 0,
    imm: 0,
    word: 0,
    wide: false,
};

pub(super) fn bytes_reached(instruction: &Instruction, big: bool) -> Option<std::ops::Range<i64>> {
    let imm = instruction.imm;
    let first = match instruction.op {
        Op::LoadLeft { .. } | Op::StoreLeft { .. } => big,
        _ => !big,
    };
    match (instruction.op, unaligned_span(instruction.op)) {
        (Op::Load { bytes, .. } | Op::Store { bytes }, _) => Some(imm..imm + i64::from(bytes)),
        (_, Some(span)) if first => Some(imm..imm + span + 1),
        (_, Some(span)) => Some(imm - span..imm + 1),
        _ => None,
    }
}

pub(super) const PAIR_REACH: usize = 8;

/// Compilers put the loads of what a call takes between the halves of an unaligned
/// access, so a few undisturbing instructions may lie between them.
pub(super) fn separated_pair(
    instructions: &[Instruction],
    index: usize,
    big: bool,
) -> Option<(usize, Instruction)> {
    let first = &instructions[index];
    let store = match first.op {
        Op::LoadLeft { .. } | Op::LoadRight { .. } => false,
        Op::StoreLeft { .. } | Op::StoreRight { .. } => true,
        _ => return None,
    };
    for other in index + 2..=index + PAIR_REACH {
        let between = instructions.get(other - 1)?;
        let registers = [between.rs, between.rt, between.rd];
        // The instruction between must leave the value and the address
        // alone, and the memory too: a load reads nothing a store between
        // could change, and a store is seen by no load between.
        let apart = between.rs == first.rs
            && match (bytes_reached(first, big), bytes_reached(between, big)) {
                (Some(access), Some(other)) => {
                    access.end <= other.start || other.end <= access.start
                }
                _ => false,
            };
        let quiet = match between.op {
            Op::Register(_)
            | Op::Immediate(_)
            | Op::Shift(_)
            | Op::DoubleRegister(_)
            | Op::DoubleImmediate
            | Op::DoubleShift(_)
            | Op::Lui => true,
            Op::Load { .. } | Op::LoadLeft { .. } | Op::LoadRight { .. } => !store || apart,
            Op::Store { .. } | Op::StoreLeft { .. } | Op::StoreRight { .. } => apart,
            _ => false,
        };
        if !quiet
            || (!store && registers.contains(&first.rt))
            || written_register(between)
                .is_some_and(|written| written != 0 && (written == first.rt || written == first.rs))
        {
            return None;
        }
        if let Some(whole) = unaligned_pair(first, instructions.get(other)?, big) {
            return Some((other, whole));
        }
    }
    None
}

/// Where the other half of a load follows that takes the rest of its register, whatever is
/// stored between them.
fn completing_half(instructions: &[Instruction], index: usize, big: bool) -> Option<usize> {
    let first = &instructions[index];
    if !matches!(first.op, Op::LoadLeft { .. } | Op::LoadRight { .. }) {
        return None;
    }
    // Any use of the register ends the search, so all of them together pass each
    // instruction once for each register.
    for other in index + 1.. {
        let next = instructions.get(other)?;
        if unaligned_pair(first, next, big).is_some() {
            return Some(other);
        }
        let straight = matches!(
            next.op,
            Op::Register(_)
                | Op::Immediate(_)
                | Op::Shift(_)
                | Op::DoubleRegister(_)
                | Op::DoubleImmediate
                | Op::DoubleShift(_)
                | Op::Lui
                | Op::Load { .. }
                | Op::LoadLeft { .. }
                | Op::LoadRight { .. }
                | Op::Store { .. }
                | Op::StoreLeft { .. }
                | Op::StoreRight { .. }
        );
        if !straight
            || [next.rs, next.rt, next.rd].contains(&first.rt)
            || written_register(next).is_some_and(|written| written == first.rs)
        {
            return None;
        }
    }
    None
}

pub(in crate::lift) fn decode_ordered(
    bytes: &[u8],
    addr: u64,
    variant: Variant,
) -> (Vec<Decoded<Step>>, Option<String>) {
    let big = variant.big;
    let mut decoded = Vec::new();
    let mut instructions: Vec<Instruction> = bytes
        .as_chunks::<4>()
        .0
        .iter()
        .map(|bytes| {
            decode::decode(bytes, variant).unwrap_or_else(|| {
                Instruction::unknown(crate::lift::word(*bytes, big), variant.wide)
            })
        })
        .collect();
    let targets: FxHashSet<usize> = instructions
        .iter()
        .enumerate()
        .filter_map(|(index, instruction)| {
            let pc = addr.wrapping_add(index as u64 * 4);
            let target = text::target(instruction, pc)?;
            usize::try_from(target.checked_sub(addr)? / 4).ok()
        })
        .collect();
    let shared_pairs = instructions
        .iter()
        .fold(0, |pairs, instruction| pairs | shared_pairs(instruction));
    let mut index = 0;
    // The delay slots that a branch leads to as well: what runs from there is
    // the slot and the code after its transfer.
    let mut entered = Vec::new();
    // Where the delay slot of a branch that may skip it goes on to.
    let mut then = None;
    while let Some(&instruction) = instructions.get(index) {
        let pc = addr.wrapping_add(index as u64 * 4);
        let after = then.take();
        let likely = matches!(
            instruction.op,
            Op::Branch {
                likely: true,
                link: false,
                ..
            } | Op::FloatBranch { likely: true, .. }
        );
        let shared = targets.contains(&(index + 1));
        let with_slot = instruction.has_delay_slot() && (!likely || shared);
        let (step, length) = if with_slot && after.is_none() {
            match instructions.get(index + 1).copied() {
                // A transfer in a delay slot is not defined.
                Some(slot) if !slot.has_delay_slot() => {
                    if shared && let Some(next) = pc.checked_add(8) {
                        entered.push(Decoded {
                            pc: pc + 4,
                            next,
                            instruction: Step {
                                instruction: slot,
                                slot: None,
                                then: Some(next),
                                half: Half::Alone,
                                shared_pairs,
                            },
                        });
                    }
                    (
                        Step {
                            instruction,
                            slot: Some(slot),
                            then: None,
                            half: Half::Alone,
                            shared_pairs,
                        },
                        2,
                    )
                }
                Some(_) => (
                    Step {
                        instruction: Instruction::unknown(instruction.word, variant.wide),
                        slot: None,
                        then: None,
                        half: Half::Alone,
                        shared_pairs,
                    },
                    1,
                ),
                None => {
                    return (
                        decoded,
                        Some(format!("no delay slot for the transfer at 0x{pc:x}")),
                    );
                }
            }
        } else if let Some(next) = instructions.get(index + 1)
            && after.is_none()
            // A branch to the second half keeps the two apart.
            && !targets.contains(&(index + 1))
            && let Some(joined) = unaligned_pair(&instruction, next, big)
        {
            (
                Step {
                    instruction: joined,
                    slot: None,
                    then: None,
                    half: Half::Joined,
                    shared_pairs,
                },
                2,
            )
        } else if after.is_none()
            && let Some((other, whole)) = separated_pair(&instructions, index, big)
            && !(index + 1..=other).any(|at| targets.contains(&at))
        {
            instructions[other] = NOP;
            (
                Step {
                    instruction: whole,
                    slot: None,
                    then: None,
                    half: Half::Joined,
                    shared_pairs,
                },
                1,
            )
        } else {
            if likely {
                then = text::target(&instruction, pc);
            }
            (
                Step {
                    instruction,
                    slot: None,
                    then: after,
                    half: match completing_half(&instructions, index, big) {
                        Some(other) if !(index + 1..=other).any(|at| targets.contains(&at)) => {
                            Half::Completed
                        }
                        _ => Half::Alone,
                    },
                    shared_pairs,
                },
                1,
            )
        };
        let Some(next) = pc.checked_add(length * 4) else {
            return (
                decoded,
                Some(format!("instruction address overflows at 0x{pc:x}")),
            );
        };
        decoded.push(Decoded {
            pc,
            next,
            instruction: step,
        });
        index += length as usize;
    }
    decoded.extend(entered);
    known(decoded, |step| step.instruction.op == Op::Unknown)
}

/// Whether a branch is taken for no value of its registers: one on $zero being
/// less or greater than zero, or unequal to itself. `bltzal $zero` only sets $ra.
pub(super) fn never_taken(instruction: &Instruction) -> bool {
    match instruction.op {
        Op::Branch {
            test: Branch::NotEqual,
            ..
        } => instruction.rs == 0 && instruction.rt == 0,
        Op::Branch {
            test: Branch::LessZero | Branch::GreaterZero,
            ..
        } => instruction.rs == 0,
        _ => false,
    }
}

/// Whether a branch is taken whatever its registers hold: `b` and `bal`,
/// which compare $zero with itself, and `bc` and `balc`.
pub(super) fn always_taken(instruction: &Instruction) -> bool {
    match instruction.op {
        Op::CompactJump { .. } => true,
        Op::Branch {
            test: Branch::Equal,
            ..
        } => instruction.rs == 0 && instruction.rt == 0,
        Op::Branch {
            test: Branch::GreaterEqualZero,
            ..
        } => instruction.rs == 0,
        _ => false,
    }
}
