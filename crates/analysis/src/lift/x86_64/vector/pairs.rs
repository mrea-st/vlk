//! Operations that work inside 128-bit lanes, each a pair of slots.

use super::super::{BinOp, Cond, Expr, LaneOp, Lifter, Mnemonic, Operation};
use super::form::{Form, lane, low_bits, packed};
use crate::lift::lanes::{lane_shift, lanewise, looked_up, narrowed, replicate, window};
use vlk_ir::ir::AesRound;

type Pair = [Expr; 2];

/// The pair of slots an instruction makes from the pairs at its place in the sources,
/// and the width of the lanes an opmask selects.
fn pair(mnemonic: Mnemonic, a: Pair, b: Pair, immediate: u8) -> Option<(Pair, u32)> {
    use Mnemonic::*;
    let order = u64::from(immediate);
    let field = |index: usize| usize::from(immediate >> (2 * index) & 3);
    let pack = |from, unsigned| {
        let op = Operation::Pack { from, unsigned };
        [&a, &b].map(|[low, high]| Expr::apply(op, vec![low.clone(), high.clone()]))
    };
    let interleave = |bits, high| {
        let part = usize::from(high);
        [
            Operation::InterleaveLow(bits),
            Operation::InterleaveHigh(bits),
        ]
        .map(|op| Expr::apply(op, vec![a[part].clone(), b[part].clone()]))
    };
    let aes = |round| {
        [false, true].map(|high| {
            let state = a.iter().chain(&b).cloned().collect();
            Expr::apply(Operation::Aes { round, high }, state)
        })
    };
    // Neighbouring lanes combined, the first source's results in the low slot.
    let neighbours = |op, bits: u8| {
        [&a, &b].map(|[low, high]| {
            let odd =
                |slot: &Expr| lane_shift(LaneOp::ShiftRight, 2 * bits, slot.clone(), bits.into());
            lanewise(
                op,
                bits,
                narrowed((low.clone(), high.clone()), 2 * bits),
                narrowed((odd(low), odd(high)), 2 * bits),
            )
        })
    };
    let lanes = |from: [&Pair; 4], indices: [usize; 4]| {
        let lanes = std::array::from_fn::<_, 4, _>(|to| lane(from[to], indices[to], 32));
        let mut slots = packed(lanes.to_vec(), 32).into_iter();
        Some([slots.next()?, slots.next()?])
    };
    Some(match mnemonic {
        // The top bit of a byte of the control asks for zero, the low four number one.
        Pshufb | Vpshufb => {
            let chosen = |control| {
                let control = Expr::bin(BinOp::And, control, Expr::number(0x8f8f_8f8f_8f8f_8f8f));
                looked_up(control, Expr::number(0), a.iter().cloned())
            };
            (b.map(chosen), 8)
        }
        Vpermilps => {
            let chosen = |control| {
                let [low, high] = a.clone();
                let op = Operation::Permute {
                    bits: 32,
                    tables: 2,
                };
                Expr::apply(op, vec![control, low, high])
            };
            (b.map(chosen), 32)
        }
        // The second bit of each half of the control chooses.
        Vpermilpd => {
            let chosen = |control| {
                let [low, high] = a.clone();
                let second = Expr::bin(BinOp::And, control, Expr::number(2));
                Expr::select(Cond::Eq, 64, second, Expr::number(0), low, high)
            };
            (b.map(chosen), 64)
        }
        Packsswb | Vpacksswb => (pack(16, false), 8),
        Packuswb | Vpackuswb => (pack(16, true), 8),
        Packssdw | Vpackssdw => (pack(32, false), 16),
        Packusdw | Vpackusdw => (pack(32, true), 16),
        Punpcklbw | Vpunpcklbw => (interleave(8, false), 8),
        Punpcklwd | Vpunpcklwd => (interleave(16, false), 16),
        Punpckldq | Vpunpckldq | Unpcklps | Vunpcklps => (interleave(32, false), 32),
        Punpckhbw | Vpunpckhbw => (interleave(8, true), 8),
        Punpckhwd | Vpunpckhwd => (interleave(16, true), 16),
        Punpckhdq | Vpunpckhdq | Unpckhps | Vunpckhps => (interleave(32, true), 32),
        Punpcklqdq | Vpunpcklqdq | Unpcklpd | Vunpcklpd | Movlhps | Vmovlhps => {
            let ([low, _], [high, _]) = (a, b);
            ([low, high], 64)
        }
        Punpckhqdq | Vpunpckhqdq | Unpckhpd | Vunpckhpd => {
            let ([_, low], [_, high]) = (a, b);
            ([low, high], 64)
        }
        Movhlps | Vmovhlps => {
            let ([_, high], [_, low]) = (a, b);
            ([low, high], 64)
        }
        Phaddw | Vphaddw => (neighbours(LaneOp::Add, 16), 16),
        Phaddd | Vphaddd => (neighbours(LaneOp::Add, 32), 32),
        Phaddsw | Vphaddsw => (neighbours(LaneOp::AddSaturatingSigned, 16), 16),
        Phsubw | Vphsubw => (neighbours(LaneOp::Sub, 16), 16),
        Phsubd | Vphsubd => (neighbours(LaneOp::Sub, 32), 32),
        Phsubsw | Vphsubsw => (neighbours(LaneOp::SubSaturatingSigned, 16), 16),
        // An AES round reads the whole state and key for each half.
        Aesenc | Vaesenc => (aes(AesRound::Encrypt), 64),
        Aesenclast | Vaesenclast => (aes(AesRound::EncryptLast), 64),
        Aesdec | Vaesdec => (aes(AesRound::Decrypt), 64),
        Aesdeclast | Vaesdeclast => (aes(AesRound::DecryptLast), 64),
        Pclmulqdq | Vpclmulqdq => {
            let [x, y] =
                [(a, 0), (b, 4)].map(|(from, bit)| from[usize::from(immediate >> bit & 1)].clone());
            let half = |op| lanewise(op, 64, x.clone(), y.clone());
            (
                [LaneOp::MulCarryless, LaneOp::MulHighCarryless].map(half),
                64,
            )
        }
        // The bytes of both sources as one, the second's lowest, from the one the
        // immediate names on.
        Palignr | Vpalignr => {
            let ([a0, a1], [b0, b1]) = (a, b);
            let parts = [b0, b1, a0, a1];
            ([0, 64].map(|bit| window(&parts, 8 * order + bit)), 8)
        }
        // The low lanes come from the first source, the high ones from the second.
        Shufps | Vshufps => (
            lanes([&a, &a, &b, &b], [field(0), field(1), field(2), field(3)])?,
            32,
        ),
        Shufpd | Vshufpd => {
            let [low, high] =
                [(a, 0), (b, 1)].map(|(from, bit)| from[usize::from(immediate >> bit & 1)].clone());
            ([low, high], 64)
        }
        _ => return None,
    })
}

pub(super) fn aes_unkeyed(round: AesRound, [low, high]: Pair) -> Pair {
    [false, true].map(|part| {
        let key = Expr::number(0);
        let arguments = vec![low.clone(), high.clone(), key.clone(), key];
        Expr::apply(Operation::Aes { round, high: part }, arguments)
    })
}

/// The same for instructions with one source.
fn single(mnemonic: Mnemonic, source: Pair, immediate: u8) -> Option<(Pair, u32)> {
    use Mnemonic::*;
    let order = u64::from(immediate);
    let field = |index: usize| usize::from(immediate >> (2 * index) & 3);
    let chosen = |from: &[Expr], bits| {
        let lanes = (0..4).map(|to| lane(from, field(to), bits)).collect();
        packed(lanes, bits)
    };
    Some(match mnemonic {
        Pshufd | Vpshufd | Vpermilps => (chosen(&source, 32).try_into().ok()?, 32),
        Vpermilpd => (
            [0, 1].map(|bit| source[usize::from(immediate >> bit & 1)].clone()),
            64,
        ),
        Pshuflw | Vpshuflw => {
            let [low, high] = source;
            let low = chosen(&[low], 16).pop()?;
            ([low, high], 16)
        }
        Pshufhw | Vpshufhw => {
            let [low, high] = source;
            let high = chosen(&[high], 16).pop()?;
            ([low, high], 16)
        }
        Pslldq | Vpslldq | Psrldq | Vpsrldq => {
            let zero = Expr::number(0);
            let [low, high] = source;
            let bits = 8 * order.min(16);
            let (parts, start) = if matches!(mnemonic, Psrldq | Vpsrldq) {
                ([low, high, zero.clone(), zero], bits)
            } else {
                ([zero.clone(), zero, low, high], 128 - bits)
            };
            ([0, 64].map(|bit| window(&parts, start + bit)), 8)
        }
        Aesimc | Vaesimc => (aes_unkeyed(AesRound::InverseMixColumns, source), 64),
        // The last round only substitutes the bytes of a state whose columns are the same.
        Aeskeygenassist | Vaeskeygenassist => {
            let word = |from| {
                let column = replicate(lane(&source, from, 32), 32);
                let [substituted, _] = aes_unkeyed(AesRound::EncryptLast, [column.clone(), column]);
                let turned = Expr::bin(BinOp::Shr, substituted.clone(), Expr::number(8));
                let turned = Expr::bin(BinOp::Xor, turned, Expr::number(order));
                Expr::bin(
                    BinOp::Or,
                    low_bits(substituted, 32),
                    Expr::bin(BinOp::Shl, turned, Expr::number(32)),
                )
            };
            ([1, 3].map(word), 64)
        }
        Movddup | Vmovddup => {
            let [low, _] = source;
            ([low.clone(), low], 64)
        }
        Movshdup | Vmovshdup => {
            let lanes = [1, 1, 3, 3].map(|from| lane(&source, from, 32));
            (packed(lanes.to_vec(), 32).try_into().ok()?, 32)
        }
        Movsldup | Vmovsldup => {
            let lanes = [0, 0, 2, 2].map(|from| lane(&source, from, 32));
            (packed(lanes.to_vec(), 32).try_into().ok()?, 32)
        }
        _ => return None,
    })
}

fn pairs(slots: Vec<Expr>) -> Vec<Pair> {
    let mut slots = slots.into_iter();
    std::iter::from_fn(|| Some([slots.next()?, slots.next()?])).collect()
}

pub(super) fn lift(form: &Form, lifter: &mut Lifter) -> Option<()> {
    let ins = form.ins;
    let mnemonic = ins.mnemonic();
    let immediate = |lane: usize| match mnemonic {
        // One bit of the immediate for each 64-bit lane of the whole vector.
        Mnemonic::Shufpd | Mnemonic::Vshufpd | Mnemonic::Vpermilpd => {
            ins.immediate8() >> (2 * lane)
        }
        _ => ins.immediate8(),
    };
    let last = ins.op_kind(ins.op_count() - 1);
    let by_register = matches!(mnemonic, Mnemonic::Vpermilps | Mnemonic::Vpermilpd)
        && last != iced_x86::OpKind::Immediate8;
    // Byte shifts name the register they shift first, as sources of two are named.
    let source = match mnemonic {
        Mnemonic::Pslldq | Mnemonic::Psrldq => 0,
        _ => 1,
    };
    let one = |source: Vec<Expr>| {
        pairs(source)
            .into_iter()
            .enumerate()
            .map(|(lane, source)| single(mnemonic, source, immediate(lane)))
            .collect::<Option<Vec<_>>>()
    };
    let two = || {
        let (a, b) = form.sources()?;
        pairs(a)
            .into_iter()
            .zip(pairs(b))
            .enumerate()
            .map(|(lane, (a, b))| pair(mnemonic, a, b, immediate(lane)))
            .collect::<Option<Vec<_>>>()
    };
    let results = if by_register {
        two()?
    } else {
        form.read(source).and_then(one).or_else(two)?
    };
    let bits = results.first()?.1;
    let slots = results.into_iter().flat_map(|(pair, _)| pair).collect();
    form.write(lifter, slots, bits)
}
