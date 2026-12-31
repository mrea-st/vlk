//! Operations that choose lanes or bits from whole vectors, most of which only the EVEX
//! encoding has.

use super::super::{BinOp, Cond, Expr, LaneOp, Lifter, Mnemonic, OpKind, Operation};
use super::form::{Form, lane, low_bits, packed};
use super::pairs::aes_unkeyed;
use crate::lift::lanes::{complement, lanewise, looked_up, replicate, replicated};
use vlk_ir::ir::AesRound;
use vlk_ir::ir::semantics::mask;

pub(super) fn lift(form: &Form, lifter: &mut Lifter) -> Option<()> {
    use Mnemonic::*;
    let ins = form.ins;
    let mnemonic = ins.mnemonic();
    if let Some((relation, bits)) = relation(mnemonic, ins.immediate8()) {
        return compare(form, lifter, relation, bits);
    }
    match mnemonic {
        // Each bit from the bits of the destination and the two sources
        // at its place, by the table in the immediate.
        Vpternlogd | Vpternlogq => {
            let bits = if mnemonic == Vpternlogd { 32 } else { 64 };
            let old = form.old()?;
            let (b, c) = form.lane_sources(lifter, bits)?;
            let values = old
                .iter()
                .zip(&b)
                .zip(&c)
                .map(|((a, b), c)| ternary(ins.immediate8(), [a, b, c]))
                .collect();
            form.write(lifter, values, bits)
        }
        // The first source's bytes as vectors over GF(2), each
        // multiplied by the matrix in the second source's slot.
        Gf2p8affineqb | Vgf2p8affineqb => {
            let (x, matrix) = form.sources()?;
            let op = Operation::Gf2Affine(ins.immediate8());
            let values = x
                .into_iter()
                .zip(matrix)
                .map(|(x, matrix)| Expr::apply(op, vec![x, matrix]))
                .collect();
            form.write(lifter, values, 8)
        }
        // The same of the inverses in the field of AES, which its substitution holds.
        Gf2p8affineinvqb | Vgf2p8affineinvqb => {
            let (x, matrix) = form.sources()?;
            let op = Operation::Gf2Affine(ins.immediate8());
            let values = x
                .chunks(2)
                .flat_map(|pair| inverses([pair[0].clone(), pair[1].clone()]))
                .zip(matrix)
                .map(|(x, matrix)| Expr::apply(op, vec![x, matrix]))
                .collect();
            form.write(lifter, values, 8)
        }
        Gf2p8mulb | Vgf2p8mulb => {
            let (a, b) = form.lane_sources(lifter, 8)?;
            let values = a.into_iter().zip(b).map(|(a, b)| product(a, b)).collect();
            form.write(lifter, values, 8)
        }
        // Eight bits from each place of the slot that a byte of the first source names.
        Vpmultishiftqb => {
            let (places, slots) = form.sources()?;
            let values = places
                .iter()
                .zip(slots)
                .map(|(places, slot)| {
                    let slot = form.hold(lifter, slot);
                    let bytes = (0..8)
                        .map(|index| {
                            let place = low_bits(lane(std::slice::from_ref(places), index, 8), 6);
                            let around = Expr::bin(BinOp::Sub, Expr::number(64), place.clone());
                            let around = low_bits(around, 6);
                            let right = Expr::bin(BinOp::Shr, slot.clone(), place);
                            let left = Expr::bin(BinOp::Shl, slot.clone(), around);
                            low_bits(Expr::bin(BinOp::Or, right, left), 8)
                        })
                        .collect();
                    packed(bytes, 8).pop()
                })
                .collect::<Option<_>>()?;
            form.write(lifter, values, 8)
        }
        // One bit of the slot for each byte of the second source.
        Vpshufbitqmb => {
            let (slots, places) = form.lane_sources(lifter, 8)?;
            let bits: Vec<Expr> = (0..8 * form.parts)
                .map(|index| {
                    let place = low_bits(lane(&places, index, 8), 6);
                    low_bits(Expr::bin(BinOp::Shr, slots[index / 8].clone(), place), 1)
                })
                .collect();
            let lanes = bits.len() as u32;
            form.write_bits(lifter, packed(bits, 1).pop()?, lanes)
        }
        Vpconflictd => conflicts(form, lifter, 32),
        Vpconflictq => conflicts(form, lifter, 64),
        // An immediate names a slot of the same 256 bits for each.
        Vpermq | Vpermpd if ins.op_kind(ins.op_count() - 1) == OpKind::Immediate8 => {
            let source = form.read(1)?;
            let values = (0..form.parts)
                .map(|part| {
                    let field = usize::from(ins.immediate8() >> (2 * (part % 4)) & 3);
                    source[part / 4 * 4 + field].clone()
                })
                .collect();
            form.write(lifter, values, 64)
        }
        Vpermb | Vpermw | Vpermd | Vpermq | Vpermps | Vpermpd | Vpermi2b | Vpermi2w | Vpermi2d
        | Vpermi2q | Vpermi2ps | Vpermi2pd | Vpermt2b | Vpermt2w | Vpermt2d | Vpermt2q
        | Vpermt2ps | Vpermt2pd => permute(form, lifter),
        Vpcompressb => compress(form, lifter, 8),
        Vpcompressw => compress(form, lifter, 16),
        Vpcompressd | Vcompressps => compress(form, lifter, 32),
        Vpcompressq | Vcompresspd => compress(form, lifter, 64),
        Vpexpandb => expand(form, lifter, 8),
        Vpexpandw => expand(form, lifter, 16),
        Vpexpandd | Vexpandps => expand(form, lifter, 32),
        Vpexpandq | Vexpandpd => expand(form, lifter, 64),
        _ => None,
    }
}

/// In each lane a bit for every lane below it that holds the same.
fn conflicts(form: &Form, lifter: &mut Lifter, bits: u32) -> Option<()> {
    let per_slot = (64 / bits) as usize;
    let slots: Vec<Expr> = form
        .read(1)?
        .into_iter()
        .map(|slot| form.hold(lifter, slot))
        .collect();
    let lanes = (0..per_slot * form.parts)
        .map(|index| {
            let value = replicate(lane(&slots, index, bits), bits as u8);
            let equal = slots
                .iter()
                .enumerate()
                .take(index.div_ceil(per_slot))
                .map(|(part, slot)| {
                    let equal = lanewise(LaneOp::Equal, bits as u8, slot.clone(), value.clone());
                    let equal = Expr::apply(Operation::SignBits(bits as u8), vec![equal]);
                    let shift = Expr::number((part * per_slot) as u64);
                    Expr::bin(BinOp::Shl, equal, shift)
                })
                .reduce(|all, equal| Expr::bin(BinOp::Or, all, equal));
            equal.map_or(Expr::number(0), |equal| low_bits(equal, index as u32))
        })
        .collect();
    form.write(lifter, packed(lanes, bits), bits)
}

/// The products of the bytes in the field of AES: those of the polynomials, whose upper bytes
/// come back multiplied by what is left of `x^8`, twice, as the first time leaves four bits.
fn product(a: Expr, b: Expr) -> Expr {
    let half = |op, a, b| lanewise(op, 8, a, b);
    let reduced = |high| {
        half(
            LaneOp::MulCarryless,
            high,
            Expr::number(replicated(0x1b, 8)),
        )
    };
    let low = half(LaneOp::MulCarryless, a.clone(), b.clone());
    let high = half(LaneOp::MulHighCarryless, a, b);
    let left = half(
        LaneOp::MulHighCarryless,
        high.clone(),
        Expr::number(replicated(0x1b, 8)),
    );
    let sum = Expr::bin(BinOp::Xor, low, reduced(high));
    Expr::bin(BinOp::Xor, sum, reduced(left))
}

/// The inverses of the bytes in the field of AES, zero for zero.
fn inverses(state: [Expr; 2]) -> [Expr; 2] {
    // The places the last round moves the bytes from, and the affine map after its inverses,
    // undone.
    const MOVED: [u64; 2] = [0x0b0e_0104_070a_0d00, 0x0306_090c_0f02_0508];
    const UNDONE: u64 = 0xa449_9225_4a94_2952;
    let moved =
        MOVED.map(|places| looked_up(Expr::number(places), Expr::number(0), state.iter().cloned()));
    aes_unkeyed(AesRound::EncryptLast, moved)
        .map(|slot| Expr::apply(Operation::Gf2Affine(5), vec![slot, Expr::number(UNDONE)]))
}

/// The bits `table` gives for those of the sources, of which it reads only the ones it tells
/// apart: a register set to all ones is named as its own sources.
fn ternary(table: u8, sources: [&Expr; 3]) -> Expr {
    let set = |index: u8| table >> index & 1 == 1;
    let read: Vec<(&Expr, u8)> = sources
        .into_iter()
        .zip([4, 2, 1])
        .filter(|(_, bit)| (0..8).any(|index| set(index) != set(index ^ bit)))
        .collect();
    let unread = 7 - read.iter().map(|(_, bit)| bit).sum::<u8>();
    if read.is_empty() {
        return Expr::number(if set(0) { u64::MAX } else { 0 });
    }
    (0..8)
        .filter(|index| set(*index) && index & unread == 0)
        .filter_map(|index| {
            read.iter()
                .map(|(value, bit)| {
                    if index & bit != 0 {
                        (*value).clone()
                    } else {
                        complement((*value).clone())
                    }
                })
                .reduce(|x, y| Expr::bin(BinOp::And, x, y))
        })
        .reduce(|x, y| Expr::bin(BinOp::Or, x, y))
        .expect("a table that reads a source sets a bit")
}

/// `vpermb` takes the indices from the first source and the table from the second;
/// `vpermi2b` the indices from the destination and the table from both sources;
/// `vpermt2b` the indices from the first source, the table from the others.
fn permute(form: &Form, lifter: &mut Lifter) -> Option<()> {
    use Mnemonic::*;
    let mnemonic = form.ins.mnemonic();
    let bits = match mnemonic {
        Vpermb | Vpermi2b | Vpermt2b => 8,
        Vpermw | Vpermi2w | Vpermt2w => 16,
        Vpermd | Vpermps | Vpermi2d | Vpermi2ps | Vpermt2d | Vpermt2ps => 32,
        _ => 64,
    };
    let (first, second) = form.sources()?;
    let (indices, table) = match mnemonic {
        Vpermb | Vpermw | Vpermd | Vpermq | Vpermps | Vpermpd => (first, second),
        Vpermi2b | Vpermi2w | Vpermi2d | Vpermi2q | Vpermi2ps | Vpermi2pd => {
            (form.old()?, [first, second].concat())
        }
        _ => (first, [form.old()?, second].concat()),
    };
    // Each slot reads the whole table.
    let table: Vec<Expr> = table
        .into_iter()
        .map(|value| form.hold(lifter, value))
        .collect();
    let op = Operation::Permute {
        bits: bits as u8,
        tables: table.len() as u8,
    };
    let values = indices
        .into_iter()
        .map(|index| {
            let mut args = vec![index];
            args.extend(table.iter().cloned());
            Expr::apply(op, args)
        })
        .collect();
    form.write(lifter, values, bits)
}

/// The lanes the opmask selects, packed toward the lowest; the rest merged from the
/// destination or zeroed. A store of them writes only as many as are selected.
fn compress(form: &Form, lifter: &mut Lifter, bits: u32) -> Option<()> {
    let in_memory = form.ins.op0_kind() == OpKind::Memory;
    let source = form.read(1)?;
    if form.mask.is_none() {
        return if in_memory {
            form.store(lifter, source, 8)
        } else {
            form.write(lifter, source, bits)
        };
    }
    let source = source
        .into_iter()
        .map(|value| form.hold(lifter, value))
        .collect();
    let selected = form.hold(lifter, form.selected());
    let op = |position| Operation::Compress {
        bits: bits as u8,
        parts: form.parts as u8,
        position,
    };
    if in_memory {
        let lanes = form.parts * (64 / bits) as usize;
        let stored = as_many(form, lifter, selected.clone(), lanes as u32);
        let rest = vec![Expr::number(0); form.parts];
        let values = moved(op, selected, source, rest);
        return form.store_selected(lifter, stored, values, (lanes, bits));
    }
    form.write_whole(lifter, moved(op, selected, source, left(form)?))
}

/// The lowest lanes of the source in the places the opmask selects, in their order; the
/// rest merged from the destination or zeroed. Only as many as are selected are read from
/// memory.
fn expand(form: &Form, lifter: &mut Lifter, bits: u32) -> Option<()> {
    if form.mask.is_none() {
        let source = form.read(1)?;
        return form.write(lifter, source, bits);
    }
    let selected = form.hold(lifter, form.selected());
    let source = if form.ins.op1_kind() == OpKind::Memory {
        let lanes = form.parts * (64 / bits) as usize;
        let loaded = as_many(form, lifter, selected.clone(), lanes as u32);
        form.load_lanes(lifter, 1, loaded, (lanes, bits))?
    } else {
        form.read(1)?
            .into_iter()
            .map(|value| form.hold(lifter, value))
            .collect()
    };
    let op = |position| Operation::Expand {
        bits: bits as u8,
        parts: form.parts as u8,
        position,
    };
    form.write_whole(lifter, moved(op, selected, source, left(form)?))
}

/// What the lanes of the destination that receive none of the source hold.
fn left(form: &Form) -> Option<Vec<Expr>> {
    if form.zeroing {
        Some(vec![Expr::number(0); form.parts])
    } else {
        form.old()
    }
}

/// The slots `op` gives of the lanes of `source` that `selected` moves, over those of `rest`.
fn moved(
    op: impl Fn(u8) -> Operation,
    selected: Expr,
    source: Vec<Expr>,
    rest: Vec<Expr>,
) -> Vec<Expr> {
    (0..)
        .zip(rest)
        .map(|(position, rest)| {
            let mut args = vec![selected.clone()];
            args.extend(source.iter().cloned());
            args.push(rest);
            Expr::apply(op(position), args)
        })
        .collect()
}

/// As many of the lowest bits as `selected` has set among its first `lanes`.
fn as_many(form: &Form, lifter: &mut Lifter, selected: Expr, lanes: u32) -> Expr {
    let below = |count| {
        let end = Expr::bin(BinOp::Shl, Expr::number(1), count);
        Expr::bin(BinOp::Sub, end, Expr::number(1))
    };
    if lanes < 64 {
        let selected = low_bits(selected, lanes);
        return below(Expr::apply(Operation::PopCount(32), vec![selected]));
    }
    let count = Expr::apply(Operation::PopCount(64), vec![selected]);
    let count = form.hold(lifter, count);
    Expr::select(
        Cond::Eq,
        64,
        count.clone(),
        Expr::number(64),
        Expr::number(u64::MAX),
        below(count),
    )
}

/// How the lanes of two sources are compared into a mask register.
struct Relation {
    /// None for one that never holds.
    op: Option<LaneOp>,
    swapped: bool,
    inverted: bool,
    /// Whether the bits the sources share are compared with zero.
    shared: bool,
}

fn relation(mnemonic: Mnemonic, immediate: u8) -> Option<(Relation, u32)> {
    use Mnemonic::*;
    let bits = match mnemonic {
        Vpcmpb | Vpcmpub | Vpcmpeqb | Vpcmpgtb | Vptestmb | Vptestnmb => 8,
        Vpcmpw | Vpcmpuw | Vpcmpeqw | Vpcmpgtw | Vptestmw | Vptestnmw => 16,
        Vpcmpd | Vpcmpud | Vpcmpeqd | Vpcmpgtd | Vptestmd | Vptestnmd => 32,
        Vpcmpq | Vpcmpuq | Vpcmpeqq | Vpcmpgtq | Vptestmq | Vptestnmq => 64,
        _ => return None,
    };
    let (greater, greater_equal) = if matches!(mnemonic, Vpcmpub | Vpcmpuw | Vpcmpud | Vpcmpuq) {
        (LaneOp::GreaterUnsigned, LaneOp::GreaterEqualUnsigned)
    } else {
        (LaneOp::GreaterSigned, LaneOp::GreaterEqualSigned)
    };
    let shared = matches!(
        mnemonic,
        Vptestmb | Vptestmw | Vptestmd | Vptestmq | Vptestnmb | Vptestnmw | Vptestnmd | Vptestnmq
    );
    let predicate = match mnemonic {
        Vpcmpeqb | Vpcmpeqw | Vpcmpeqd | Vpcmpeqq | Vptestnmb | Vptestnmw | Vptestnmd
        | Vptestnmq => 0,
        Vptestmb | Vptestmw | Vptestmd | Vptestmq => 4,
        Vpcmpgtb | Vpcmpgtw | Vpcmpgtd | Vpcmpgtq => 6,
        _ => immediate & 7,
    };
    let (op, swapped, inverted) = match predicate {
        0 => (Some(LaneOp::Equal), false, false),
        1 => (Some(greater), true, false),
        2 => (Some(greater_equal), true, false),
        3 => (None, false, false),
        4 => (Some(LaneOp::Equal), false, true),
        5 => (Some(greater_equal), false, false),
        6 => (Some(greater), false, false),
        _ => (None, false, true),
    };
    let relation = Relation {
        op,
        swapped,
        inverted,
        shared,
    };
    Some((relation, bits))
}

/// Writes one bit for each lane to the destination mask register, cleared where the
/// opmask is.
fn compare(form: &Form, lifter: &mut Lifter, relation: Relation, bits: u32) -> Option<()> {
    let lanes = 64 / bits;
    let (a, b) = form.lane_sources(lifter, bits)?;
    let mut result = Expr::number(0);
    for (part, (x, y)) in a.into_iter().zip(b).enumerate() {
        let (x, y) = if relation.shared {
            (Expr::bin(BinOp::And, x, y), Expr::number(0))
        } else if relation.swapped {
            (y, x)
        } else {
            (x, y)
        };
        let mut holds = relation.op.map_or(Expr::number(0), |op| {
            Expr::apply(
                Operation::SignBits(bits as u8),
                vec![lanewise(op, bits as u8, x, y)],
            )
        });
        if relation.inverted {
            holds = Expr::bin(BinOp::Xor, holds, Expr::number(mask(lanes)));
        }
        let shift = Expr::number(part as u64 * u64::from(lanes));
        result = Expr::bin(BinOp::Or, result, Expr::bin(BinOp::Shl, holds, shift));
    }
    form.write_bits(lifter, result, form.parts as u32 * lanes)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Each source counts through its bit of the index, so that the result is the table.
    #[test]
    fn a_table_of_three_sources_gives_its_own_bits() {
        let sources = [0xf0, 0xcc, 0xaa].map(Expr::number);
        for table in 0..=u8::MAX {
            let value = ternary(table, sources.each_ref());
            let Expr::Const(value, _) = value else {
                panic!("{table:#x}: {value:?}");
            };
            assert_eq!(value as u8, table);
        }
    }

    #[test]
    fn a_source_the_table_does_not_tell_apart_is_not_read() {
        let sources = [1, 2, 3].map(|register| Expr::reg(register, 64));
        for (table, read) in [(0x00, 0), (0xff, 0), (0x0f, 1), (0x3c, 2), (0x96, 3)] {
            let mut found = rustc_hash::FxHashSet::default();
            vlk_ir::ir::visit::collect_reads(&ternary(table, sources.each_ref()), &mut found);
            assert_eq!(found.len(), read, "{table:#x}");
        }
    }
}
