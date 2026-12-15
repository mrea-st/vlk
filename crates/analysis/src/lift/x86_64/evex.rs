//! AVX-512: EVEX operations with an opmask that merges or zeroes each lane, and the
//! opmask instructions. A write of fewer than eight 64-bit slots clears the rest; an
//! unmodeled EVEX instruction is left unsupported.

use super::{
    BinOp, Cond, Expr, Flags, Instruction, LaneOp, Lifter, Mnemonic, OpKind, Operation, Register,
    Stmt, Write, gpr, load_at, memory_address,
};
use vlk_arch::arch::x86::{K0, vector_slot};
use vlk_ir::ir::RegRef;

/// The registers an instruction keeps its slots in while it computes them,
/// before writing any: up to two vector registers' worth.
const HELD: u16 = vlk_ir::ir::temporaries::X86_HELD;
const HELD_COUNT: u16 = vlk_ir::ir::temporaries::X86_HELD_COUNT;

/// The lifted instruction, or None, with nothing lifted, when it is not one
/// this file models.
pub(super) fn lift(lifter: &mut Lifter, ins: &Instruction) -> Option<()> {
    if let Some(lifted) = lift_mask(lifter, ins) {
        return lifted;
    }
    let evex = Evex::new(ins)?;
    evex.lift(lifter)
}

fn vector(register: Register) -> Option<(u16, usize)> {
    let parts = if register.is_zmm() {
        8
    } else if register.is_ymm() {
        4
    } else if register.is_xmm() {
        2
    } else {
        return None;
    };
    Some((register.number() as u16, parts))
}

fn slot(number: u16, part: usize) -> u16 {
    vector_slot(number, part as u16).expect("a vector register below 32")
}

fn mask_slot(register: Register) -> Option<u16> {
    register.is_k().then(|| K0 + register.number() as u16)
}

fn ones(bits: u32) -> u64 {
    u64::MAX >> (64 - bits)
}

/// The instructions on mask registers: moves, logic, shifts and the tests
/// that set the flags. None when `ins` is not one; Some(None) when it is
/// one whose form is not modeled.
fn lift_mask(lifter: &mut Lifter, ins: &Instruction) -> Option<Option<()>> {
    use Mnemonic::*;
    let bits = match ins.mnemonic() {
        Kmovb | Kandb | Kandnb | Korb | Kxorb | Kxnorb | Knotb | Kortestb | Ktestb | Kshiftlb
        | Kshiftrb | Kaddb => 8,
        Kmovw | Kandw | Kandnw | Korw | Kxorw | Kxnorw | Knotw | Kortestw | Ktestw | Kshiftlw
        | Kshiftrw | Kaddw => 16,
        Kmovd | Kandd | Kandnd | Kord | Kxord | Kxnord | Knotd | Kortestd | Ktestd | Kshiftld
        | Kshiftrd | Kaddd => 32,
        Kmovq | Kandq | Kandnq | Korq | Kxorq | Kxnorq | Knotq | Kortestq | Ktestq | Kshiftlq
        | Kshiftrq | Kaddq => 64,
        _ => return None,
    };
    let width = ones(bits);
    let read = |lifter: &mut Lifter, index: u32| -> Option<Expr> {
        let value = match ins.op_kind(index) {
            OpKind::Register => {
                let register = ins.op_register(index);
                match (mask_slot(register), gpr(register)) {
                    (Some(slot), _) => Expr::reg(slot, 64),
                    (None, Some((slot, register_bits))) => Lifter::read_reg(slot, register_bits),
                    _ => return None,
                }
            }
            OpKind::Memory => load_at(memory_address(ins)?, (bits / 8) as u8),
            _ => return None,
        };
        let _ = lifter;
        Some(Expr::bin(BinOp::And, value, Expr::constant(width)))
    };
    let write_mask = |lifter: &mut Lifter, value: Expr| -> Option<()> {
        let slot = mask_slot(ins.op0_register())?;
        lifter.assign(
            slot,
            64,
            Expr::bin(BinOp::And, value, Expr::constant(width)),
        );
        Some(())
    };
    let not = |value: Expr| Expr::bin(BinOp::Xor, value, Expr::constant(width));
    let lifted = (|| -> Option<()> {
        match ins.mnemonic() {
            Kmovb | Kmovw | Kmovd | Kmovq => {
                let value = read(lifter, 1)?;
                match ins.op0_kind() {
                    OpKind::Register if ins.op0_register().is_k() => write_mask(lifter, value),
                    OpKind::Register => {
                        let (slot, register_bits) = gpr(ins.op0_register())?;
                        lifter.assign(slot, register_bits, value);
                        Some(())
                    }
                    OpKind::Memory => {
                        let addr = memory_address(ins)?;
                        lifter.out.preserve(Write::Memory);
                        lifter.out.stmts.push(Stmt::Store {
                            addr,
                            value,
                            width: (bits / 8) as u8,
                            at: None,
                        });
                        Some(())
                    }
                    _ => None,
                }
            }
            Knotb | Knotw | Knotd | Knotq => {
                let value = read(lifter, 1)?;
                write_mask(lifter, not(value))
            }
            Kshiftlb | Kshiftlw | Kshiftld | Kshiftlq | Kshiftrb | Kshiftrw | Kshiftrd
            | Kshiftrq => {
                let value = read(lifter, 1)?;
                let count = u32::from(ins.immediate8());
                let shifted = if count >= bits {
                    Expr::constant(0)
                } else {
                    let op = if matches!(ins.mnemonic(), Kshiftlb | Kshiftlw | Kshiftld | Kshiftlq)
                    {
                        BinOp::Shl
                    } else {
                        BinOp::Shr
                    };
                    Expr::bin(op, value, Expr::constant(u64::from(count)))
                };
                write_mask(lifter, shifted)
            }
            Kortestb | Kortestw | Kortestd | Kortestq | Ktestb | Ktestw | Ktestd | Ktestq => {
                let a = read(lifter, 0)?;
                let b = read(lifter, 1)?;
                let (zero, carry) =
                    if matches!(ins.mnemonic(), Kortestb | Kortestw | Kortestd | Kortestq) {
                        let either = Expr::bin(BinOp::Or, a, b);
                        (
                            Expr::truth(Cond::Eq, either.clone(), Expr::constant(0)),
                            Expr::truth(Cond::Eq, either, Expr::constant(width)),
                        )
                    } else {
                        (
                            Expr::truth(
                                Cond::Eq,
                                Expr::bin(BinOp::And, a.clone(), b.clone()),
                                Expr::constant(0),
                            ),
                            Expr::truth(
                                Cond::Eq,
                                Expr::bin(BinOp::And, not(a), b),
                                Expr::constant(0),
                            ),
                        )
                    };
                // Zero in bit 6 and carry in bit 0, as `sahf` reads them;
                // the other flags clear.
                let byte = Expr::bin(
                    BinOp::Or,
                    carry,
                    Expr::bin(BinOp::Shl, zero, Expr::constant(6)),
                );
                lifter.set_flags(Flags::stored(byte, Some(Expr::constant(0))));
                Some(())
            }
            _ => {
                let a = read(lifter, 1)?;
                let b = read(lifter, 2)?;
                let value = match ins.mnemonic() {
                    Kandb | Kandw | Kandd | Kandq => Expr::bin(BinOp::And, a, b),
                    Kandnb | Kandnw | Kandnd | Kandnq => Expr::bin(BinOp::And, not(a), b),
                    Korb | Korw | Kord | Korq => Expr::bin(BinOp::Or, a, b),
                    Kxorb | Kxorw | Kxord | Kxorq => Expr::bin(BinOp::Xor, a, b),
                    Kxnorb | Kxnorw | Kxnord | Kxnorq => not(Expr::bin(BinOp::Xor, a, b)),
                    _ => Expr::bin(BinOp::Add, a, b),
                };
                write_mask(lifter, value)
            }
        }
    })();
    Some(lifted)
}

struct Evex<'a> {
    ins: &'a Instruction,
    parts: usize,
    mask: Option<u16>,
    zeroing: bool,
    held: std::cell::Cell<u16>,
}

impl<'a> Evex<'a> {
    fn new(ins: &'a Instruction) -> Option<Self> {
        if ins.encoding() != iced_x86::EncodingKind::EVEX {
            return None;
        }
        let parts = (0..ins.op_count())
            .filter(|&index| ins.op_kind(index) == OpKind::Register)
            .filter_map(|index| vector(ins.op_register(index)).map(|(_, parts)| parts))
            .max()?;
        let mask = match ins.op_mask() {
            Register::None => None,
            register => Some(mask_slot(register)?),
        };
        Some(Self {
            ins,
            parts,
            mask,
            zeroing: ins.zeroing_masking(),
            held: std::cell::Cell::new(0),
        })
    }

    fn hold(&self, lifter: &mut Lifter, value: Expr) -> Expr {
        let next = self.held.get();
        assert!(
            next < HELD_COUNT,
            "an instruction holds at most {HELD_COUNT} values"
        );
        self.held.set(next + 1);
        let index = HELD + next;
        lifter.out.preserve(Write::Register(index, None));
        lifter.out.stmts.push(Stmt::Assign {
            dest: RegRef { index, width: 64 },
            value,
            at: None,
        });
        Expr::reg(index, 64)
    }

    /// The slots of operand `index`, a vector register or memory, as many
    /// as the vector length; a broadcast repeats its one element.
    fn read(&self, index: u32) -> Option<Vec<Expr>> {
        match self.ins.op_kind(index) {
            OpKind::Register => {
                let (number, parts) = vector(self.ins.op_register(index))?;
                (parts >= self.parts).then(|| {
                    (0..self.parts)
                        .map(|part| Expr::reg(slot(number, part), 64))
                        .collect()
                })
            }
            OpKind::Memory => {
                let addr = memory_address(self.ins)?;
                if self.ins.is_broadcast() {
                    let element = match self.ins.memory_size().element_size() {
                        8 => load_at(addr, 8),
                        4 => Expr::bin(
                            BinOp::Mul,
                            load_at(addr, 4),
                            Expr::constant(0x0000_0001_0000_0001),
                        ),
                        _ => return None,
                    };
                    return Some(vec![element; self.parts]);
                }
                // A masked load reads only the lanes its mask selects and
                // does not fault on the others, which a whole read would.
                if self.mask.is_some() {
                    return None;
                }
                Some(
                    (0..self.parts)
                        .map(|part| {
                            load_at(
                                Expr::bin(
                                    BinOp::Add,
                                    addr.clone(),
                                    Expr::constant(8 * part as u64),
                                ),
                                8,
                            )
                        })
                        .collect(),
                )
            }
            _ => None,
        }
    }

    fn destination(&self) -> Option<u16> {
        (self.ins.op0_kind() == OpKind::Register)
            .then(|| vector(self.ins.op0_register()).map(|(number, _)| number))
            .flatten()
    }

    /// Writes `values` to the destination, lanes of `bits` merged or zeroed
    /// where the opmask is clear, and clears the slots past them.
    fn write(&self, lifter: &mut Lifter, values: Vec<Expr>, bits: u32) -> Option<()> {
        let number = self.destination()?;
        let values: Vec<Expr> = values
            .into_iter()
            .enumerate()
            .map(|(part, value)| {
                let Some(mask) = self.mask else {
                    return value;
                };
                let old = Expr::reg(slot(number, part), 64);
                let lanes = 64 / bits;
                let selected = Expr::bin(
                    BinOp::Shr,
                    Expr::reg(mask, 64),
                    Expr::constant(part as u64 * u64::from(lanes)),
                );
                if bits == 64 {
                    let chosen = Expr::bin(BinOp::And, selected, Expr::constant(1));
                    return Expr::Select {
                        cond: Cond::Ne,
                        lhs: Box::new(chosen),
                        rhs: Box::new(Expr::constant(0)),
                        then: Box::new(value),
                        els: Box::new(if self.zeroing { Expr::constant(0) } else { old }),
                    };
                }
                let lane_mask = Expr::apply(Operation::LaneMask(bits as u8), vec![selected]);
                let kept = Expr::bin(BinOp::And, value, lane_mask.clone());
                if self.zeroing {
                    kept
                } else {
                    let others = Expr::bin(
                        BinOp::And,
                        old,
                        Expr::bin(BinOp::Xor, lane_mask, Expr::constant(u64::MAX)),
                    );
                    Expr::bin(BinOp::Or, kept, others)
                }
            })
            .collect();
        // Every slot is computed before any is written: a source may be the
        // destination.
        let held: Vec<Expr> = values
            .into_iter()
            .map(|value| self.hold(lifter, value))
            .collect();
        for (part, value) in held.into_iter().enumerate() {
            lifter.assign(slot(number, part), 64, value);
        }
        for part in self.parts..8 {
            lifter.assign(slot(number, part), 64, Expr::constant(0));
        }
        Some(())
    }

    fn mask_bits(&self) -> Expr {
        self.mask
            .map_or(Expr::constant(u64::MAX), |mask| Expr::reg(mask, 64))
    }

    /// Writes the lane results of a compare, one bit for each lane, to the
    /// destination mask register, cleared where the opmask is.
    fn write_mask(&self, lifter: &mut Lifter, bits: Expr) -> Option<()> {
        let destination = mask_slot(self.ins.op0_register())?;
        let lanes = self.parts as u32 * 64 / self.lane_bits_of_sources();
        let value = Expr::bin(BinOp::And, bits, self.mask_bits());
        lifter.assign(
            destination,
            64,
            Expr::bin(BinOp::And, value, Expr::constant(ones(lanes))),
        );
        Some(())
    }

    fn lane_bits_of_sources(&self) -> u32 {
        use Mnemonic::*;
        match self.ins.mnemonic() {
            Vpcmpb | Vpcmpub | Vpcmpeqb | Vpcmpgtb | Vptestmb | Vptestnmb => 8,
            Vpcmpw | Vpcmpuw | Vpcmpeqw | Vpcmpgtw | Vptestmw | Vptestnmw => 16,
            Vpcmpd | Vpcmpud | Vpcmpeqd | Vpcmpgtd | Vptestmd | Vptestnmd => 32,
            _ => 64,
        }
    }

    fn lift(&self, lifter: &mut Lifter) -> Option<()> {
        use Mnemonic::*;
        let ins = self.ins;
        match ins.mnemonic() {
            Vmovdqu8 | Vmovdqu16 | Vmovdqu32 | Vmovdqu64 | Vmovdqa32 | Vmovdqa64 | Vmovups
            | Vmovaps | Vmovupd | Vmovapd | Vmovntdq | Vmovntps | Vmovntpd | Vmovntdqa => {
                let bits = match ins.mnemonic() {
                    Vmovdqu8 => 8,
                    Vmovdqu16 => 16,
                    Vmovdqu32 | Vmovdqa32 | Vmovups | Vmovaps | Vmovntps => 32,
                    _ => 64,
                };
                if ins.op0_kind() == OpKind::Memory {
                    // A masked store writes only the selected lanes.
                    if self.mask.is_some() {
                        return None;
                    }
                    let addr = memory_address(ins)?;
                    let values = self.read(1)?;
                    lifter.out.preserve(Write::Memory);
                    for (part, value) in values.into_iter().enumerate() {
                        lifter.out.stmts.push(Stmt::Store {
                            addr: Expr::bin(
                                BinOp::Add,
                                addr.clone(),
                                Expr::constant(8 * part as u64),
                            ),
                            value,
                            width: 8,
                            at: None,
                        });
                    }
                    return Some(());
                }
                let values = self.read(1)?;
                self.write(lifter, values, bits)
            }
            Vpandd | Vpandq | Vpandnd | Vpandnq | Vpord | Vporq | Vpxord | Vpxorq | Vandps
            | Vandpd | Vandnps | Vandnpd | Vorps | Vorpd | Vxorps | Vxorpd | Vpaddb | Vpaddw
            | Vpaddd | Vpaddq | Vpsubb | Vpsubw | Vpsubd | Vpsubq | Vpminub | Vpmaxub => {
                let a = self.read(1)?;
                let b = self.read(2)?;
                let mnemonic = ins.mnemonic();
                let bits = match mnemonic {
                    Vpaddb | Vpsubb | Vpminub | Vpmaxub => 8,
                    Vpaddw | Vpsubw => 16,
                    Vpandd | Vpandnd | Vpord | Vpxord | Vandps | Vandnps | Vorps | Vxorps
                    | Vpaddd | Vpsubd => 32,
                    _ => 64,
                };
                // A register combined with itself, as `vpxorq x, x, x`
                // clears it, reads nothing.
                let same = ins.op1_kind() == OpKind::Register
                    && ins.op2_kind() == OpKind::Register
                    && ins.op1_register() == ins.op2_register();
                let values = a
                    .into_iter()
                    .zip(b)
                    .map(|(x, y)| match mnemonic {
                        Vpxord | Vpxorq | Vxorps | Vxorpd | Vpsubb | Vpsubw | Vpsubd | Vpsubq
                            if same =>
                        {
                            Expr::constant(0)
                        }
                        Vpandd | Vpandq | Vandps | Vandpd => Expr::bin(BinOp::And, x, y),
                        Vpandnd | Vpandnq | Vandnps | Vandnpd => Expr::bin(
                            BinOp::And,
                            Expr::bin(BinOp::Xor, x, Expr::constant(u64::MAX)),
                            y,
                        ),
                        Vpord | Vporq | Vorps | Vorpd => Expr::bin(BinOp::Or, x, y),
                        Vpxord | Vpxorq | Vxorps | Vxorpd => Expr::bin(BinOp::Xor, x, y),
                        Vpaddq => Expr::bin(BinOp::Add, x, y),
                        Vpsubq => Expr::bin(BinOp::Sub, x, y),
                        Vpminub => {
                            Expr::apply(Operation::Lanes(LaneOp::MinUnsigned, 8), vec![x, y])
                        }
                        Vpmaxub => {
                            Expr::apply(Operation::Lanes(LaneOp::MaxUnsigned, 8), vec![x, y])
                        }
                        Vpaddb | Vpaddw | Vpaddd => {
                            Expr::apply(Operation::Lanes(LaneOp::Add, bits as u8), vec![x, y])
                        }
                        _ => Expr::apply(Operation::Lanes(LaneOp::Sub, bits as u8), vec![x, y]),
                    })
                    .collect();
                self.write(lifter, values, bits)
            }
            // Each bit from the bits of the destination and the two sources
            // at its place, by the table in the immediate.
            Vpternlogd | Vpternlogq => {
                let number = self.destination()?;
                let a: Vec<Expr> = (0..self.parts)
                    .map(|part| Expr::reg(slot(number, part), 64))
                    .collect();
                let b = self.read(1)?;
                let c = self.read(2)?;
                let table = ins.immediate8();
                let not =
                    |value: &Expr| Expr::bin(BinOp::Xor, value.clone(), Expr::constant(u64::MAX));
                let values = a
                    .iter()
                    .zip(&b)
                    .zip(&c)
                    .map(|((a, b), c)| {
                        (0..8)
                            .filter(|index| table >> index & 1 == 1)
                            .map(|index| {
                                let pick = |bit: u8, value: &Expr| {
                                    if index & bit != 0 {
                                        value.clone()
                                    } else {
                                        not(value)
                                    }
                                };
                                Expr::bin(
                                    BinOp::And,
                                    Expr::bin(BinOp::And, pick(4, a), pick(2, b)),
                                    pick(1, c),
                                )
                            })
                            .reduce(|x, y| Expr::bin(BinOp::Or, x, y))
                            .unwrap_or(Expr::constant(0))
                    })
                    .collect();
                let bits = if ins.mnemonic() == Vpternlogd { 32 } else { 64 };
                self.write(lifter, values, bits)
            }
            Vpopcntb | Vpopcntw | Vpopcntd | Vpopcntq => {
                let bits = match ins.mnemonic() {
                    Vpopcntb => 8,
                    Vpopcntw => 16,
                    Vpopcntd => 32,
                    _ => 64,
                };
                let values = self
                    .read(1)?
                    .into_iter()
                    .map(|value| {
                        Expr::apply(
                            Operation::Lanes(LaneOp::PopCount, bits as u8),
                            vec![value, Expr::constant(0)],
                        )
                    })
                    .collect();
                self.write(lifter, values, bits)
            }
            // The first source's bytes as vectors over GF(2), each
            // multiplied by the matrix in the second source's slot.
            Vgf2p8affineqb => {
                let x = self.read(1)?;
                let matrix = self.read(2)?;
                let constant = ins.immediate8();
                let values = x
                    .into_iter()
                    .zip(matrix)
                    .map(|(x, matrix)| Expr::apply(Operation::Gf2Affine(constant), vec![x, matrix]))
                    .collect();
                self.write(lifter, values, 8)
            }
            // `vpermb` takes the indices from the first source and the table from the
            // second; `vpermi2b` the indices from the destination and the table from both
            // sources; `vpermt2b` the indices from the first source, the table from the others.
            Vpermb | Vpermw | Vpermd | Vpermq | Vpermps | Vpermpd | Vpermi2b | Vpermi2w
            | Vpermi2d | Vpermi2q | Vpermi2ps | Vpermi2pd | Vpermt2b | Vpermt2w | Vpermt2d
            | Vpermt2q | Vpermt2ps | Vpermt2pd => {
                // `vpermq` and `vpermpd` with an immediate choose within
                // each 256 bits.
                if ins.op_count() != 3 || ins.op2_kind() == OpKind::Immediate8 {
                    return None;
                }
                let bits = match ins.mnemonic() {
                    Vpermb | Vpermi2b | Vpermt2b => 8,
                    Vpermw | Vpermi2w | Vpermt2w => 16,
                    Vpermd | Vpermps | Vpermi2d | Vpermi2ps | Vpermt2d | Vpermt2ps => 32,
                    _ => 64,
                };
                let number = self.destination()?;
                let destination: Vec<Expr> = (0..self.parts)
                    .map(|part| Expr::reg(slot(number, part), 64))
                    .collect();
                let (indices, table) = match ins.mnemonic() {
                    Vpermb | Vpermw | Vpermd | Vpermq | Vpermps | Vpermpd => {
                        (self.read(1)?, self.read(2)?)
                    }
                    Vpermi2b | Vpermi2w | Vpermi2d | Vpermi2q | Vpermi2ps | Vpermi2pd => {
                        let mut table = self.read(1)?;
                        table.extend(self.read(2)?);
                        (destination, table)
                    }
                    _ => {
                        let mut table = destination;
                        table.extend(self.read(2)?);
                        (self.read(1)?, table)
                    }
                };
                // A chosen lane reads the table, which may be the
                // destination, before any slot is written.
                let table: Vec<Expr> = table
                    .into_iter()
                    .map(|value| self.hold(lifter, value))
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
                self.write(lifter, values, bits)
            }
            // The lanes the opmask selects, packed toward the lowest; the
            // rest merged from the destination or zeroed. A store of them
            // writes only as many as are selected.
            Vpcompressd | Vpcompressq | Vcompressps | Vcompresspd => {
                if ins.op0_kind() != OpKind::Register {
                    return None;
                }
                let bits = if matches!(ins.mnemonic(), Vpcompressd | Vcompressps) {
                    32
                } else {
                    64
                };
                let number = self.destination()?;
                let source: Vec<Expr> = self
                    .read(1)?
                    .into_iter()
                    .map(|value| self.hold(lifter, value))
                    .collect();
                let selected = self.hold(lifter, self.mask_bits());
                let values: Vec<Expr> = (0..self.parts)
                    .map(|position| {
                        let mut args = vec![selected.clone()];
                        args.extend(source.iter().cloned());
                        args.push(if self.zeroing {
                            Expr::constant(0)
                        } else {
                            Expr::reg(slot(number, position), 64)
                        });
                        Expr::apply(
                            Operation::Compress {
                                bits: bits as u8,
                                parts: self.parts as u8,
                                position: position as u8,
                            },
                            args,
                        )
                    })
                    .collect();
                let held: Vec<Expr> = values
                    .into_iter()
                    .map(|value| self.hold(lifter, value))
                    .collect();
                for (part, value) in held.into_iter().enumerate() {
                    lifter.assign(slot(number, part), 64, value);
                }
                for part in self.parts..8 {
                    lifter.assign(slot(number, part), 64, Expr::constant(0));
                }
                Some(())
            }
            // One bit for each lane where the comparison holds, or where
            // the two sources share a set bit, or share none.
            Vpcmpb | Vpcmpub | Vpcmpw | Vpcmpuw | Vpcmpd | Vpcmpud | Vpcmpq | Vpcmpuq
            | Vpcmpeqb | Vpcmpeqw | Vpcmpeqd | Vpcmpeqq | Vpcmpgtb | Vpcmpgtw | Vpcmpgtd
            | Vpcmpgtq | Vptestmb | Vptestmw | Vptestmd | Vptestmq | Vptestnmb | Vptestnmw
            | Vptestnmd | Vptestnmq => {
                let bits = self.lane_bits_of_sources();
                let a = self.read(1)?;
                let b = self.read(2)?;
                let unsigned = matches!(ins.mnemonic(), Vpcmpub | Vpcmpuw | Vpcmpud | Vpcmpuq);
                let (greater, greater_equal) = if unsigned {
                    (LaneOp::GreaterUnsigned, LaneOp::GreaterEqualUnsigned)
                } else {
                    (LaneOp::GreaterSigned, LaneOp::GreaterEqualSigned)
                };
                let predicate = match ins.mnemonic() {
                    Vpcmpeqb | Vpcmpeqw | Vpcmpeqd | Vpcmpeqq => 0,
                    Vpcmpgtb | Vpcmpgtw | Vpcmpgtd | Vpcmpgtq => 6,
                    Vptestmb | Vptestmw | Vptestmd | Vptestmq => 8,
                    Vptestnmb | Vptestnmw | Vptestnmd | Vptestnmq => 9,
                    _ => ins.immediate8() & 7,
                };
                let lanes = 64 / bits;
                let mut result = Expr::constant(0);
                for (part, (x, y)) in a.into_iter().zip(b).enumerate() {
                    let (op, swap, invert) = match predicate {
                        0 => (Some(LaneOp::Equal), false, false),
                        1 => (Some(greater), true, false),
                        2 => (Some(greater_equal), true, false),
                        3 => (None, false, false),
                        4 => (Some(LaneOp::Equal), false, true),
                        5 => (Some(greater_equal), false, false),
                        6 => (Some(greater), false, false),
                        7 => (None, false, true),
                        // Lanes with a common set bit: not equal to zero.
                        8 => (Some(LaneOp::Equal), false, true),
                        _ => (Some(LaneOp::Equal), false, false),
                    };
                    let (x, y) = if predicate >= 8 {
                        (Expr::bin(BinOp::And, x, y), Expr::constant(0))
                    } else if swap {
                        (y, x)
                    } else {
                        (x, y)
                    };
                    let lanes_bits = match op {
                        None => Expr::constant(0),
                        Some(op) => Expr::apply(
                            Operation::SignBits(bits as u8),
                            vec![Expr::apply(Operation::Lanes(op, bits as u8), vec![x, y])],
                        ),
                    };
                    let lanes_bits = if invert {
                        Expr::bin(BinOp::Xor, lanes_bits, Expr::constant(ones(lanes)))
                    } else {
                        lanes_bits
                    };
                    result = Expr::bin(
                        BinOp::Or,
                        result,
                        Expr::bin(
                            BinOp::Shl,
                            lanes_bits,
                            Expr::constant(part as u64 * u64::from(lanes)),
                        ),
                    );
                }
                self.write_mask(lifter, result)
            }
            Vpbroadcastb | Vpbroadcastw | Vpbroadcastd | Vpbroadcastq => {
                let bits = match ins.mnemonic() {
                    Vpbroadcastb => 8,
                    Vpbroadcastw => 16,
                    Vpbroadcastd => 32,
                    _ => 64,
                };
                let element = match ins.op1_kind() {
                    OpKind::Register => {
                        let register = ins.op1_register();
                        match (vector(register), gpr(register)) {
                            (Some((number, _)), _) => Expr::reg(slot(number, 0), 64),
                            (None, Some((slot, register_bits))) => {
                                Lifter::read_reg(slot, register_bits)
                            }
                            _ => return None,
                        }
                    }
                    OpKind::Memory => load_at(memory_address(ins)?, (bits / 8) as u8),
                    _ => return None,
                };
                let spread = Expr::bin(
                    BinOp::Mul,
                    Expr::bin(BinOp::And, element, Expr::constant(ones(bits))),
                    Expr::constant(u64::MAX / ones(bits)),
                );
                let spread = self.hold(lifter, spread);
                self.write(lifter, vec![spread; self.parts], bits)
            }
            _ => None,
        }
    }
}
