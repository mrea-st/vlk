//! Moves of whole vectors, of their elements and of what is made of these.

use super::super::{
    BinOp, Expr, Flags, Instruction, Lifter, Mnemonic, OpKind, Operation, gpr, in_segment, operand,
};
use super::form::{Form, lane, low_bits, packed, store_selected};
use crate::lift::lanes::{complement, replicated};
use vlk_ir::ir::Cond;
use vlk_ir::ir::semantics::mask;

pub(super) fn lift(form: &Form, lifter: &mut Lifter) -> Option<()> {
    use Mnemonic::*;
    let ins = form.ins;
    let mnemonic = ins.mnemonic();
    if let Some(bits) = whole(mnemonic) {
        let values = form.read_each(lifter, 1, bits)?;
        return if ins.op0_kind() == OpKind::Memory {
            let lanes = values.len() * (64 / bits) as usize;
            form.store_lanes(lifter, values, (lanes, bits))
        } else {
            form.write(lifter, values, bits)
        };
    }
    if let Some((from, to, signed)) = extension(mnemonic) {
        return extend(form, lifter, from, to, signed);
    }
    if let Some((bits, slots)) = repeated(mnemonic) {
        let element = if slots == 2 {
            form.read_parts(1, 2)?
        } else {
            let lanes = form.parts * (64 / bits) as usize;
            let element = form.repeated(lifter, 1, lanes, bits)?;
            vec![form.hold(lifter, element)]
        };
        let values = element.iter().cloned().cycle().take(form.parts).collect();
        return form.write(lifter, values, bits);
    }
    match mnemonic {
        Vmovw | Vmovsh => scalar(form, lifter, 16),
        Movd | Vmovd | Movss | Vmovss => scalar(form, lifter, 32),
        Movq | Vmovq | Movsd | Vmovsd => scalar(form, lifter, 64),
        Movlps | Movlpd | Movhps | Movhpd | Vmovlps | Vmovlpd | Vmovhps | Vmovhpd => {
            let part = usize::from(matches!(mnemonic, Movhps | Movhpd | Vmovhps | Vmovhpd));
            if ins.op0_kind() == OpKind::Memory {
                return form.store(lifter, vec![form.read(1)?.swap_remove(part)], 8);
            }
            let mut values = form.read(form.first)?;
            values[part] = form.element(form.first + 1, 8)?;
            form.write(lifter, values, 64)
        }
        Pinsrb | Vpinsrb => insert(form, lifter, 8),
        Pinsrw | Vpinsrw => insert(form, lifter, 16),
        Pinsrd | Vpinsrd => insert(form, lifter, 32),
        Pinsrq | Vpinsrq => insert(form, lifter, 64),
        Pextrb | Vpextrb => extract(form, lifter, 8),
        Pextrw | Vpextrw => extract(form, lifter, 16),
        Pextrd | Vpextrd | Extractps | Vextractps => extract(form, lifter, 32),
        Pextrq | Vpextrq => extract(form, lifter, 64),
        // One single of the second source in place of one of the first, and zero in those the
        // low bits of the immediate name.
        Insertps | Vinsertps => {
            let immediate = ins.immediate8();
            let index = form.first + 1;
            let value = match ins.op_kind(index) {
                OpKind::Memory => form.element(index, 4)?,
                _ => lane(&form.read(index)?, usize::from(immediate >> 6), 32),
            };
            let first = form.read(form.first)?;
            let lanes = (0..4)
                .map(|to| {
                    if immediate >> to & 1 != 0 {
                        Expr::number(0)
                    } else if to == usize::from(immediate >> 4 & 3) {
                        value.clone()
                    } else {
                        lane(&first, to, 32)
                    }
                })
                .collect();
            form.write(lifter, packed(lanes, 32), 32)
        }
        Vinserti128 | Vinsertf128 => {
            let mut values = form.read(1)?;
            let from = 2 * usize::from(ins.immediate8() & 1);
            values.splice(from..from + 2, form.read_parts(2, 2)?);
            form.write(lifter, values, 64)
        }
        Vextracti128 | Vextractf128 => {
            let from = 2 * usize::from(ins.immediate8() & 1);
            let values = form.read(1)?.drain(from..from + 2).collect();
            if ins.op0_kind() == OpKind::Memory {
                form.store(lifter, values, 8)
            } else {
                form.write(lifter, values, 64)
            }
        }
        // Each 128-bit lane is one of the four of both sources, or zero.
        Vperm2i128 | Vperm2f128 => {
            let mut all = form.read(1)?;
            all.extend(form.read(2)?);
            let values = [0, 4].into_iter().flat_map(|shift| {
                let field = usize::from(ins.immediate8() >> shift);
                let from = 2 * (field & 3);
                if field & 8 != 0 {
                    vec![Expr::number(0); 2]
                } else {
                    all[from..from + 2].to_vec()
                }
            });
            form.write(lifter, values.collect(), 64)
        }
        Vmaskmovps | Vpmaskmovd => by_signs(form, lifter, 32),
        Vmaskmovpd | Vpmaskmovq => by_signs(form, lifter, 64),
        // The sign of each lane, lowest first.
        Pmovmskb | Vpmovmskb => signs(form, lifter, 8),
        Movmskps | Vmovmskps => signs(form, lifter, 32),
        Movmskpd | Vmovmskpd => signs(form, lifter, 64),
        Ptest | Vptest => {
            let (a, b) = (form.read(0)?, form.read(1)?);
            test_bits(lifter, &a, &b);
            Some(())
        }
        // The same on the signs of the floats.
        Vtestps | Vtestpd => {
            let bits = if mnemonic == Vtestps { 32 } else { 64 };
            let signs = Expr::number(replicated(1 << (bits - 1), bits));
            let b: Vec<Expr> = form
                .read(1)?
                .into_iter()
                .map(|slot| Expr::bin(BinOp::And, slot, signs.clone()))
                .collect();
            test_bits(lifter, &form.read(0)?, &b);
            Some(())
        }
        _ => None,
    }
}

/// The moves of a whole vector, by the lanes an opmask selects.
fn whole(mnemonic: Mnemonic) -> Option<u32> {
    use Mnemonic::*;
    Some(match mnemonic {
        Vmovdqu8 => 8,
        Vmovdqu16 => 16,
        Movups | Movaps | Movntps | Vmovups | Vmovaps | Vmovntps | Vmovdqu32 | Vmovdqa32 => 32,
        Movupd | Movapd | Movntpd | Movntq | Movdqu | Movdqa | Movntdq | Movntdqa | Lddqu
        | Vmovupd | Vmovapd | Vmovntpd | Vmovdqu | Vmovdqa | Vmovntdq | Vmovntdqa | Vlddqu
        | Vmovdqu64 | Vmovdqa64 => 64,
        _ => return None,
    })
}

/// The lanes of an element, and the slots of it, in every place of the destination.
fn repeated(mnemonic: Mnemonic) -> Option<(u32, usize)> {
    use Mnemonic::*;
    Some(match mnemonic {
        Vpbroadcastb => (8, 1),
        Vpbroadcastw => (16, 1),
        Vpbroadcastd | Vbroadcastss => (32, 1),
        Vpbroadcastq | Vbroadcastsd => (64, 1),
        Vbroadcasti128 | Vbroadcastf128 => (64, 2),
        _ => return None,
    })
}

fn extension(mnemonic: Mnemonic) -> Option<(u32, u32, bool)> {
    use Mnemonic::*;
    Some(match mnemonic {
        Pmovzxbw | Vpmovzxbw => (8, 16, false),
        Pmovzxbd | Vpmovzxbd => (8, 32, false),
        Pmovzxbq | Vpmovzxbq => (8, 64, false),
        Pmovzxwd | Vpmovzxwd => (16, 32, false),
        Pmovzxwq | Vpmovzxwq => (16, 64, false),
        Pmovzxdq | Vpmovzxdq => (32, 64, false),
        Pmovsxbw | Vpmovsxbw => (8, 16, true),
        Pmovsxbd | Vpmovsxbd => (8, 32, true),
        Pmovsxbq | Vpmovsxbq => (8, 64, true),
        Pmovsxwd | Vpmovsxwd => (16, 32, true),
        Pmovsxwq | Vpmovsxwq => (16, 64, true),
        Pmovsxdq | Vpmovsxdq => (32, 64, true),
        _ => return None,
    })
}

fn extend(form: &Form, lifter: &mut Lifter, from: u32, to: u32, signed: bool) -> Option<()> {
    let lanes = form.parts * (64 / to) as usize;
    let source = form.read_lanes(lifter, 1, lanes, from)?;
    let lanes = (0..lanes)
        .map(|index| {
            let value = lane(&source, index, from);
            if !signed {
                return value;
            }
            let value = Expr::SignExtend {
                value: Box::new(value),
                width: (from / 8) as u8,
            };
            if to == 64 { value } else { low_bits(value, to) }
        })
        .collect();
    form.write(lifter, packed(lanes, to), to)
}

/// One element of `bits` from or to memory, a general register or the low bits
/// of a vector.
fn scalar(form: &Form, lifter: &mut Lifter, bits: u32) -> Option<()> {
    use Mnemonic::*;
    let ins = form.ins;
    if form.destination().is_none() {
        let value = form.lowest(lifter, 1, bits)?;
        return if ins.op0_kind() == OpKind::Memory {
            form.store_lanes(lifter, vec![value], (1, bits))
        } else {
            let (index, width) = gpr(ins.op0_register())?;
            lifter.assign(index, width, value);
            Some(())
        };
    }
    // Between registers a move of a float keeps the first source's other bits; any
    // other clears them.
    let keeps = matches!(ins.mnemonic(), Movss | Vmovss | Movsd | Vmovsd | Vmovsh)
        && ins.op1_kind() == OpKind::Register;
    if !keeps {
        let value = form.lowest(lifter, 1, bits)?;
        return form.write_lowest(lifter, value, bits);
    }
    let value = form.lowest(lifter, form.first + 1, bits)?;
    form.write_low(lifter, value, bits)
}

fn insert(form: &Form, lifter: &mut Lifter, bits: u32) -> Option<()> {
    let index = form.first + 1;
    let value = match form.ins.op_kind(index) {
        OpKind::Memory => form.element(index, (bits / 8) as u8)?,
        _ => operand(form.ins, index)?,
    };
    let mut values = form.read(form.first)?;
    let lanes = 64 * values.len() as u32 / bits;
    let place = u64::from(form.ins.immediate8()) & u64::from(lanes - 1);
    let position = place * u64::from(bits);
    let slot = &mut values[(position / 64) as usize];
    *slot = if bits == 64 {
        value
    } else {
        let shift = position % 64;
        let kept = Expr::number(!(mask(bits) << shift));
        Expr::bin(
            BinOp::Or,
            Expr::bin(BinOp::And, slot.clone(), kept),
            Expr::bin(BinOp::Shl, low_bits(value, bits), Expr::number(shift)),
        )
    };
    form.write(lifter, values, 64)
}

fn extract(form: &Form, lifter: &mut Lifter, bits: u32) -> Option<()> {
    let source = form.read(1)?;
    let lanes = source.len() * (64 / bits) as usize;
    let value = lane(
        &source,
        usize::from(form.ins.immediate8()) & (lanes - 1),
        bits,
    );
    if form.ins.op0_kind() == OpKind::Memory {
        return form.store(lifter, vec![value], (bits / 8) as u8);
    }
    let (index, width) = gpr(form.ins.op0_register())?;
    lifter.assign(index, width, value);
    Some(())
}

fn signs(form: &Form, lifter: &mut Lifter, bits: u32) -> Option<()> {
    let value = sign_bits(form.read(1)?, bits)?;
    let (index, width) = gpr(form.ins.op0_register())?;
    lifter.assign(index, width, value);
    Some(())
}

/// The lanes of `bits` moved from or to memory where the sign of the same lane of the
/// first source is set; a load clears the others.
fn by_signs(form: &Form, lifter: &mut Lifter, bits: u32) -> Option<()> {
    let selected = sign_bits(form.read(1)?, bits)?;
    let lanes = (form.parts * (64 / bits) as usize, bits);
    if form.ins.op0_kind() == OpKind::Memory {
        return form.store_selected(lifter, selected, form.read(2)?, lanes);
    }
    let values = form.load_lanes(lifter, 2, selected, lanes)?;
    form.write(lifter, values, 64)
}

/// The bytes of the first source stored at the address in the destination index register
/// where the sign of the same byte of the second is set.
pub(super) fn masked_bytes(lifter: &mut Lifter, ins: &Instruction) -> Option<()> {
    let bits = match ins.op0_kind() {
        OpKind::MemorySegRDI => 64,
        OpKind::MemorySegEDI => 32,
        _ => return None,
    };
    let address = in_segment(ins, Lifter::read_reg(7, bits));
    let form = Form::new(ins)?;
    let (values, signs) = (form.read(1)?, form.read(2)?);
    let lanes = 8 * values.len();
    store_selected(lifter, address, sign_bits(signs, 8)?, values, (lanes, 8));
    Some(())
}

fn sign_bits(slots: Vec<Expr>, bits: u32) -> Option<Expr> {
    slots
        .into_iter()
        .enumerate()
        .map(|(part, slot)| {
            let signs = Expr::apply(Operation::SignBits(bits as u8), vec![slot]);
            let shift = part as u64 * u64::from(64 / bits);
            Expr::bin(BinOp::Shl, signs, Expr::number(shift))
        })
        .reduce(|all, signs| Expr::bin(BinOp::Or, all, signs))
}

fn test_bits(lifter: &mut Lifter, a: &[Expr], b: &[Expr]) {
    let none = |inverted| {
        let value = a
            .iter()
            .zip(b)
            .map(|(a, b)| {
                let a = if inverted {
                    complement(a.clone())
                } else {
                    a.clone()
                };
                Expr::bin(BinOp::And, a, b.clone())
            })
            .reduce(|a, b| Expr::bin(BinOp::Or, a, b))
            .unwrap_or(Expr::number(0));
        Expr::holds(Cond::Eq, 64, value, Expr::number(0))
    };
    let byte = Expr::bin(
        BinOp::Or,
        none(true),
        Expr::bin(BinOp::Shl, none(false), Expr::number(6)),
    );
    lifter.set_flags(Flags::stored(byte, Some(Expr::number(0))));
}
