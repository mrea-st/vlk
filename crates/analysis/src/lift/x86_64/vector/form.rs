use iced_x86::{EncodingKind, OpCodeOperandKind, RoundingControl};
use vlk_arch::arch::RegisterIndex;

use super::super::{
    BinOp, Cond, Expr, Instruction, Lifter, OpKind, Operation, Register, Stmt, Write, gpr, load_at,
    memory_address,
};
use crate::lift::lanes::{complement, replicate};
use vlk_arch::arch::x86::{K0, st, vector_slot};
use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::temporaries::{X86_HELD, X86_HELD_COUNT};
use vlk_ir::ir::{MachineInstruction, RegRef, Rounding};

/// How an instruction reads and writes vector registers, in whichever encoding it has.
/// Values are lists of 64-bit slots, the lowest first.
pub(in super::super) struct Form<'a> {
    pub(super) ins: &'a Instruction,
    /// The slots of the longest vector it names.
    pub(super) parts: usize,
    /// The operand its first source is: the destination in the legacy encodings,
    /// the one after it in the others.
    pub(in super::super) first: u32,
    pub(super) mask: Option<RegisterIndex>,
    pub(super) zeroing: bool,
    /// The rounding the instruction names.
    rounding: Option<Rounding>,
    held: std::cell::Cell<RegisterIndex>,
}

/// The number of multimedia register 0, past those of the vector registers.
const MULTIMEDIA: RegisterIndex = 32;

/// The number of a vector register and its slots.
pub(super) fn vector(register: Register) -> Option<(RegisterIndex, usize)> {
    let parts = if register.is_zmm() {
        8
    } else if register.is_ymm() {
        4
    } else if register.is_xmm() {
        2
    } else if register.is_mm() {
        return Some((MULTIMEDIA + register.number() as RegisterIndex, 1));
    } else {
        return None;
    };
    Some((register.number() as RegisterIndex, parts))
}

/// The slots operand `index` has, a vector register or memory in place of one.
pub(super) fn length(ins: &Instruction, index: u32) -> Option<usize> {
    match ins.op_code().op_kind(index) {
        OpCodeOperandKind::xmm_or_mem => Some(2),
        OpCodeOperandKind::ymm_or_mem => Some(4),
        OpCodeOperandKind::zmm_or_mem => Some(8),
        _ => None,
    }
}

fn slot(number: RegisterIndex, part: usize) -> RegisterIndex {
    if number >= MULTIMEDIA {
        return st((number - MULTIMEDIA) as u16, false);
    }
    vector_slot(number, part as RegisterIndex).expect("a vector register below 32")
}

pub(super) fn mask_slot(register: Register) -> Option<RegisterIndex> {
    register
        .is_k()
        .then(|| K0 + register.number() as RegisterIndex)
}

/// Clears the slots of a vector register from `part` on, as every VEX and EVEX write
/// does with those above it.
pub(super) fn clear_from(lifter: &mut Lifter, number: RegisterIndex, part: usize) {
    for part in part..8 {
        lifter.assign(slot(number, part), 64, Expr::number(0));
    }
}

impl<'a> Form<'a> {
    /// None for an instruction that takes no vector register.
    pub(in super::super) fn new(ins: &'a Instruction) -> Option<Self> {
        let parts = (0..ins.op_count())
            .filter(|&index| ins.op_kind(index) == OpKind::Register)
            .filter_map(|index| vector(ins.op_register(index)).map(|(_, parts)| parts))
            .max()
            // One that writes no vector may read its only one from memory.
            .or_else(|| (0..ins.op_count()).find_map(|index| length(ins, index)))?;
        let mask = match ins.op_mask() {
            Register::None => None,
            register => Some(mask_slot(register)?),
        };
        Some(Self {
            ins,
            parts,
            first: u32::from(ins.encoding() != EncodingKind::Legacy),
            mask,
            zeroing: ins.zeroing_masking(),
            rounding: match ins.rounding_control() {
                RoundingControl::None => None,
                RoundingControl::RoundToNearest => Some(Rounding::NearestEven),
                RoundingControl::RoundDown => Some(Rounding::Down),
                RoundingControl::RoundUp => Some(Rounding::Up),
                RoundingControl::RoundTowardZero => Some(Rounding::TowardZero),
            },
            held: std::cell::Cell::new(0),
        })
    }

    pub(in super::super) fn instruction(&self) -> &'a Instruction {
        self.ins
    }

    /// The rounding the instruction names, else that of the mode in force.
    pub(in super::super) fn rounding(&self, lifter: &Lifter) -> Rounding {
        self.rounding
            .unwrap_or_else(|| lifter.out.current_rounding())
    }

    /// `op` rounding so, if it rounds.
    pub(in super::super) fn rounded(&self, lifter: &Lifter, op: Operation) -> Operation {
        self.rounding
            .map_or_else(|| lifter.out.rounded(op), |rounding| op.rounded(rounding))
    }

    pub(super) fn legacy(&self) -> bool {
        self.first == 0
    }

    pub(super) fn hold(&self, lifter: &mut Lifter, value: Expr) -> Expr {
        let held = self.held(lifter);
        lifter.out.stmts.push(Stmt::assign(held, value));
        Expr::reg(held.index, held.width)
    }

    /// The only output of a machine instruction.
    pub(super) fn compute(
        &self,
        lifter: &mut Lifter,
        instruction: MachineInstruction,
        inputs: Vec<Expr>,
    ) -> Expr {
        let output = self.held(lifter);
        lifter
            .out
            .stmts
            .push(Stmt::machine(instruction, inputs, vec![output]));
        Expr::reg(output.index, output.width)
    }

    fn held(&self, lifter: &mut Lifter) -> RegRef {
        let next = self.held.get();
        assert!(
            next < X86_HELD_COUNT,
            "an instruction holds at most {X86_HELD_COUNT} values"
        );
        self.held.set(next + 1);
        let index = X86_HELD + next;
        lifter.out.preserve(Write::Register(index, None));
        RegRef { index, width: 64 }
    }

    pub(super) fn read(&self, index: u32) -> Option<Vec<Expr>> {
        self.read_parts(index, self.parts)
    }

    /// The first `parts` slots of operand `index`, a vector register or memory, all of
    /// which is read whatever the opmask; a broadcast repeats its one element.
    pub(super) fn read_parts(&self, index: u32, parts: usize) -> Option<Vec<Expr>> {
        if self.ins.op_kind(index) == OpKind::Register {
            let (number, length) = vector(self.ins.op_register(index))?;
            return (parts <= length).then(|| {
                (0..parts)
                    .map(|part| Expr::reg(slot(number, part), 64))
                    .collect()
            });
        }
        let address = self.memory(index)?;
        if self.ins.is_broadcast() {
            let element = match self.ins.memory_size().element_size() {
                8 => load_at(address, 8),
                4 => replicate(load_at(address, 4), 32),
                _ => return None,
            };
            return Some(vec![element; parts]);
        }
        Some(
            (0..parts)
                .map(|part| load_at(offset(&address, 8 * part), 8))
                .collect(),
        )
    }

    /// The slots that hold the first `lanes` lanes of `bits` of operand `index`. Those
    /// the opmask leaves out are not read from memory, where they may fault, and are zero.
    pub(super) fn read_lanes(
        &self,
        lifter: &mut Lifter,
        index: u32,
        lanes: usize,
        bits: u32,
    ) -> Option<Vec<Expr>> {
        let bytes = lanes * bits as usize / 8;
        let parts = bytes.div_ceil(8);
        if self.ins.op_kind(index) == OpKind::Register {
            return self.read_parts(index, parts);
        }
        if self.ins.is_broadcast() {
            return Some(vec![self.repeated(lifter, index, lanes, bits)?; parts]);
        }
        match self.mask {
            Some(mask) => self.load_lanes(lifter, index, Expr::reg(mask, 64), (lanes, bits)),
            None if bytes < 8 => Some(vec![self.element(index, bytes as u8)?]),
            None => self.read_parts(index, parts),
        }
    }

    /// The same for as many lanes as the longest vector has.
    pub(super) fn read_each(
        &self,
        lifter: &mut Lifter,
        index: u32,
        bits: u32,
    ) -> Option<Vec<Expr>> {
        self.read_lanes(lifter, index, self.parts * (64 / bits) as usize, bits)
    }

    /// A slot of the element of `bits` in operand `index` again and again, for as many
    /// `lanes`. One in memory is read only where the opmask selects any of them.
    pub(super) fn repeated(
        &self,
        lifter: &mut Lifter,
        index: u32,
        lanes: usize,
        bits: u32,
    ) -> Option<Expr> {
        let element = match self.mask {
            Some(slot) if self.ins.op_kind(index) == OpKind::Memory => {
                let selected = low_bits(Expr::reg(slot, 64), lanes as u32);
                let any = Expr::holds(Cond::Ne, 64, selected, Expr::number(0));
                self.load_lanes(lifter, index, any, (1, bits))?.pop()?
            }
            _ => self.element(index, (bits / 8) as u8)?,
        };
        Some(replicate(element, bits as u8))
    }

    /// The slots of the lanes of `bits` in memory operand `index` that `selected` has a
    /// bit for, the others zero and not read.
    pub(super) fn load_lanes(
        &self,
        lifter: &mut Lifter,
        index: u32,
        selected: Expr,
        (lanes, bits): (usize, u32),
    ) -> Option<Vec<Expr>> {
        let address = self.memory(index)?;
        let slots: Vec<RegRef> = (0..(lanes * bits as usize).div_ceil(64))
            .map(|_| self.held(lifter))
            .collect();
        let values = slots
            .iter()
            .map(|slot| Expr::reg(slot.index, slot.width))
            .collect();
        let instruction = MachineInstruction::LoadLanes {
            lanes: lanes as u8,
            bits: bits as u8,
        };
        lifter
            .out
            .stmts
            .push(Stmt::machine(instruction, vec![address, selected], slots));
        Some(values)
    }

    fn memory(&self, index: u32) -> Option<Expr> {
        (self.ins.op_kind(index) == OpKind::Memory)
            .then(|| memory_address(self.ins))
            .flatten()
    }

    /// The element of `bytes` in the lowest bits of operand `index`: of a vector or a
    /// general register, whose bits above it may be set, or in memory.
    pub(in super::super) fn element(&self, index: u32, bytes: u8) -> Option<Expr> {
        if self.ins.op_kind(index) == OpKind::Register {
            let register = self.ins.op_register(index);
            return match vector(register) {
                Some((number, _)) => Some(Expr::reg(slot(number, 0), 64)),
                None => gpr(register).map(|(slot, width)| Lifter::read_reg(slot, width)),
            };
        }
        Some(load_at(self.memory(index)?, bytes))
    }

    /// The lowest lane of `bits` of operand `index` with no bits above it. One in memory
    /// that the opmask leaves out is not read.
    pub(in super::super) fn lowest(
        &self,
        lifter: &mut Lifter,
        index: u32,
        bits: u32,
    ) -> Option<Expr> {
        let register = self.ins.op_kind(index) == OpKind::Register;
        if self.mask.is_some() && !register {
            return self.read_lanes(lifter, index, 1, bits)?.pop();
        }
        let value = self.element(index, (bits / 8) as u8)?;
        Some(if register && bits < 64 {
            low_bits(value, bits)
        } else {
            value
        })
    }

    pub(super) fn sources(&self) -> Option<(Vec<Expr>, Vec<Expr>)> {
        Some((self.read(self.first)?, self.read(self.first + 1)?))
    }

    /// The sources of an operation that takes lanes of `bits` one by one.
    pub(super) fn lane_sources(
        &self,
        lifter: &mut Lifter,
        bits: u32,
    ) -> Option<(Vec<Expr>, Vec<Expr>)> {
        Some((
            self.read_each(lifter, self.first, bits)?,
            self.read_each(lifter, self.first + 1, bits)?,
        ))
    }

    pub(super) fn destination(&self) -> Option<RegisterIndex> {
        (self.ins.op0_kind() == OpKind::Register)
            .then(|| vector(self.ins.op0_register()).map(|(number, _)| number))
            .flatten()
    }

    /// What the destination holds before the instruction.
    pub(super) fn old(&self) -> Option<Vec<Expr>> {
        let number = self.destination()?;
        Some(
            (0..self.parts)
                .map(|part| Expr::reg(slot(number, part), 64))
                .collect(),
        )
    }

    /// Stores `values` from the address of the destination on; none under an opmask.
    pub(super) fn store(&self, lifter: &mut Lifter, values: Vec<Expr>, width: u8) -> Option<()> {
        if self.mask.is_some() {
            return None;
        }
        let address = self.memory(0)?;
        for (part, value) in values.into_iter().enumerate() {
            lifter.out.store(offset(&address, 8 * part), value, width);
        }
        Some(())
    }

    /// Stores the first `lanes` lanes of `bits` in `values` that the opmask selects.
    pub(super) fn store_lanes(
        &self,
        lifter: &mut Lifter,
        values: Vec<Expr>,
        (lanes, bits): (usize, u32),
    ) -> Option<()> {
        let Some(mask) = self.mask else {
            return self.store(lifter, values, (lanes * bits as usize / 8).min(8) as u8);
        };
        self.store_selected(lifter, Expr::reg(mask, 64), values, (lanes, bits))
    }

    /// Stores the first `lanes` lanes of `bits` in `values` that `selected` has a bit for.
    pub(super) fn store_selected(
        &self,
        lifter: &mut Lifter,
        selected: Expr,
        values: Vec<Expr>,
        lanes: (usize, u32),
    ) -> Option<()> {
        store_selected(lifter, self.memory(0)?, selected, values, lanes);
        Some(())
    }

    /// Writes `values` to the lowest slots of the destination, lanes of `bits` merged or
    /// zeroed where the opmask is clear, and but in the legacy encodings clears the
    /// slots past them.
    pub(super) fn write(&self, lifter: &mut Lifter, values: Vec<Expr>, bits: u32) -> Option<()> {
        let lanes = values.len() * (64 / bits) as usize;
        self.write_lanes(lifter, values, (lanes, bits))
    }

    /// The same for the first `lanes` lanes of `bits`, which may not fill a slot.
    pub(super) fn write_lanes(
        &self,
        lifter: &mut Lifter,
        values: Vec<Expr>,
        (lanes, bits): (usize, u32),
    ) -> Option<()> {
        let number = self.destination()?;
        let mut values: Vec<Expr> = values
            .into_iter()
            .enumerate()
            .map(|(part, value)| self.masked(slot(number, part), part, value, bits))
            .collect();
        let written = lanes as u32 * bits;
        if written < 64 {
            values = vec![low_bits(values.pop()?, written)];
        }
        self.write_whole(lifter, values)
    }

    /// The same whatever the opmask.
    pub(super) fn write_whole(&self, lifter: &mut Lifter, values: Vec<Expr>) -> Option<()> {
        let number = self.destination()?;
        let length = values.len();
        self.assign(lifter, number, values);
        // The sign and the exponent of the x87 register become ones.
        if number >= MULTIMEDIA {
            lifter.assign(
                st((number - MULTIMEDIA) as u16, true),
                64,
                Expr::number(0xffff),
            );
        }
        if !self.legacy() {
            clear_from(lifter, number, length);
        }
        Some(())
    }

    /// Writes `value` to the lowest lane of `bits`, merged or zeroed where the first bit of
    /// the opmask is clear, and clears the rest of the register.
    pub(super) fn write_lowest(&self, lifter: &mut Lifter, value: Expr, bits: u32) -> Option<()> {
        let value = self.masked_lowest(value, bits)?;
        let mut values = vec![value, Expr::number(0)];
        values.truncate(self.parts);
        self.write_whole(lifter, values)
    }

    /// Writes `value`, one bit for each of `lanes`, to the destination mask register,
    /// cleared where the opmask is.
    pub(in super::super) fn write_bits(
        &self,
        lifter: &mut Lifter,
        value: Expr,
        lanes: u32,
    ) -> Option<()> {
        let destination = mask_slot(self.ins.op0_register())?;
        let value = Expr::bin(BinOp::And, value, self.selected());
        lifter.assign(destination, 64, low_bits(value, lanes));
        Some(())
    }

    /// Writes the lowest lane of `bits` as `write_lowest` does and keeps the first source's
    /// other bits of the 128.
    pub(in super::super) fn write_low(
        &self,
        lifter: &mut Lifter,
        value: Expr,
        bits: u32,
    ) -> Option<()> {
        self.write_low_of(self.first, lifter, value, bits)
    }

    /// The same, keeping the others of operand `index`.
    pub(in super::super) fn write_low_of(
        &self,
        index: u32,
        lifter: &mut Lifter,
        value: Expr,
        bits: u32,
    ) -> Option<()> {
        let value = self.masked_lowest(value, bits)?;
        let mut values = self.read_parts(index, 2)?;
        values[0] = if bits == 64 {
            value
        } else {
            let kept = Expr::number(!mask(bits));
            let kept = Expr::bin(BinOp::And, values[0].clone(), kept);
            Expr::bin(BinOp::Or, kept, value)
        };
        self.write_whole(lifter, values)
    }

    /// Assigns the slots of a register at once: a value that reads a slot written
    /// before its own is computed first.
    pub(super) fn assign(&self, lifter: &mut Lifter, number: RegisterIndex, values: Vec<Expr>) {
        let values: Vec<Expr> = values
            .into_iter()
            .enumerate()
            .map(|(part, value)| {
                let overwritten = (0..part)
                    .any(|part| vlk_ir::ir::visit::count_register(&value, slot(number, part)) != 0);
                if overwritten {
                    self.hold(lifter, value)
                } else {
                    value
                }
            })
            .collect();
        for (part, value) in values.into_iter().enumerate() {
            let slot = slot(number, part);
            if value != Expr::reg(slot, 64) {
                lifter.assign(slot, 64, value);
            }
        }
    }

    fn masked(&self, slot: RegisterIndex, part: usize, value: Expr, bits: u32) -> Expr {
        let Some(mask) = self.mask else {
            return value;
        };
        let old = Expr::reg(slot, 64);
        let selected = Expr::bin(
            BinOp::Shr,
            Expr::reg(mask, 64),
            Expr::number(part as u64 * u64::from(64 / bits)),
        );
        if bits == 64 {
            return self.chosen(selected, value, old);
        }
        let lanes = Expr::apply(Operation::LaneMask(bits as u8), vec![selected]);
        let kept = Expr::bin(BinOp::And, value, lanes.clone());
        if self.zeroing {
            return kept;
        }
        Expr::bin(
            BinOp::Or,
            kept,
            Expr::bin(BinOp::And, old, complement(lanes)),
        )
    }

    /// `value`, or where the first bit of the opmask is clear the lowest lane of `bits` of
    /// the destination, or zero.
    fn masked_lowest(&self, value: Expr, bits: u32) -> Option<Expr> {
        let Some(mask) = self.mask else {
            return Some(value);
        };
        let old = Expr::reg(slot(self.destination()?, 0), 64);
        let old = if bits == 64 { old } else { low_bits(old, bits) };
        Some(self.chosen(Expr::reg(mask, 64), value, old))
    }

    /// `value` where the lowest bit of `selected` is set, else `old` or zero.
    fn chosen(&self, selected: Expr, value: Expr, old: Expr) -> Expr {
        Expr::select(
            Cond::Ne,
            64,
            low_bits(selected, 1),
            Expr::number(0),
            value,
            if self.zeroing { Expr::number(0) } else { old },
        )
    }

    /// The opmask, or every lane where there is none.
    pub(super) fn selected(&self) -> Expr {
        self.mask
            .map_or(Expr::number(u64::MAX), |mask| Expr::reg(mask, 64))
    }
}

/// Stores the first `lanes` lanes of `bits` in `values` that `selected` has a bit for.
pub(super) fn store_selected(
    lifter: &mut Lifter,
    address: Expr,
    selected: Expr,
    values: Vec<Expr>,
    (lanes, bits): (usize, u32),
) {
    let instruction = MachineInstruction::StoreLanes {
        lanes: lanes as u8,
        bits: bits as u8,
    };
    let inputs = [address, selected].into_iter().chain(values).collect();
    lifter.out.preserve(Write::Memory);
    lifter
        .out
        .stmts
        .push(Stmt::machine(instruction, inputs, Vec::new()));
}

pub(super) fn offset(address: &Expr, bytes: usize) -> Expr {
    Expr::bin(BinOp::Add, address.clone(), Expr::number(bytes as u64))
}

pub(super) fn low_bits(value: Expr, bits: u32) -> Expr {
    Expr::bin(BinOp::And, value, Expr::number(mask(bits)))
}

/// Lane `index` of `bits` of a list of slots.
pub(super) fn lane(parts: &[Expr], index: usize, bits: u32) -> Expr {
    let per_part = (64 / bits) as usize;
    let shift = (index % per_part) as u64 * u64::from(bits);
    let value = Expr::bin(
        BinOp::Shr,
        parts[index / per_part].clone(),
        Expr::number(shift),
    );
    if bits == 64 {
        value
    } else {
        low_bits(value, bits)
    }
}

/// The slots `lanes` of `bits` make, each of which has no bits above it.
pub(super) fn packed(lanes: Vec<Expr>, bits: u32) -> Vec<Expr> {
    lanes
        .chunks((64 / bits) as usize)
        .map(|lanes| {
            lanes
                .iter()
                .enumerate()
                .map(|(index, lane)| {
                    let shift = index as u64 * u64::from(bits);
                    Expr::bin(BinOp::Shl, lane.clone(), Expr::number(shift))
                })
                .reduce(|all, lane| Expr::bin(BinOp::Or, all, lane))
                .unwrap_or(Expr::number(0))
        })
        .collect()
}
