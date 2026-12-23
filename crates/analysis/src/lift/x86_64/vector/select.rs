//! Operations that choose lanes or bits from whole vectors, most of which only the EVEX
//! encoding has.

use super::super::{BinOp, Expr, LaneOp, Lifter, Mnemonic, OpKind, Operation};
use super::form::{Form, mask_slot};
use crate::lift::lanes::{complement, lanewise};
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
        Vgf2p8affineqb => {
            let (x, matrix) = form.sources()?;
            let op = Operation::Gf2Affine(ins.immediate8());
            let values = x
                .into_iter()
                .zip(matrix)
                .map(|(x, matrix)| Expr::apply(op, vec![x, matrix]))
                .collect();
            form.write(lifter, values, 8)
        }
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
        Vpcompressd | Vcompressps => compress(form, lifter, 32),
        Vpcompressq | Vcompresspd => compress(form, lifter, 64),
        _ => None,
    }
}

fn ternary(table: u8, sources: [&Expr; 3]) -> Expr {
    (0..8)
        .filter(|index| table >> index & 1 == 1)
        .filter_map(|index| {
            sources
                .into_iter()
                .zip([4, 2, 1])
                .map(|(value, bit)| {
                    if index & bit != 0 {
                        value.clone()
                    } else {
                        complement(value.clone())
                    }
                })
                .reduce(|x, y| Expr::bin(BinOp::And, x, y))
        })
        .reduce(|x, y| Expr::bin(BinOp::Or, x, y))
        .unwrap_or(Expr::number(0))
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
    if form.ins.op0_kind() == OpKind::Memory {
        return form.store(lifter, form.read(1)?, 8);
    }
    let (number, old) = (form.destination()?, form.old()?);
    let source: Vec<Expr> = form
        .read(1)?
        .into_iter()
        .map(|value| form.hold(lifter, value))
        .collect();
    let selected = form.hold(lifter, form.selected());
    let values = old
        .into_iter()
        .enumerate()
        .map(|(position, old)| {
            let mut args = vec![selected.clone()];
            args.extend(source.iter().cloned());
            args.push(if form.zeroing { Expr::number(0) } else { old });
            let op = Operation::Compress {
                bits: bits as u8,
                parts: form.parts as u8,
                position: position as u8,
            };
            Expr::apply(op, args)
        })
        .collect();
    form.assign(lifter, number, values);
    super::form::clear_from(lifter, number, form.parts);
    Some(())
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
    let destination = mask_slot(form.ins.op0_register())?;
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
    let value = Expr::bin(BinOp::And, result, form.selected());
    let every = Expr::number(mask(form.parts as u32 * lanes));
    lifter.assign(destination, 64, Expr::bin(BinOp::And, value, every));
    Some(())
}
