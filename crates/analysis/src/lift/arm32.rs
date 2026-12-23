mod decode;
mod disassembly;
mod float;
mod instruction_fallback;
mod literals;
mod media;
mod simd;

pub use disassembly::{disassembly, position_independent_instruction};
pub(super) use literals::resolve_internal_pc_loads;
pub use literals::{fold_literals, literal, literal_address};

use rustc_hash::FxHashSet;

use yaxpeax_arm::armv7::{Instruction, Opcode, Operand, RegShiftStyle, ShiftStyle};

use decode::{Step, decode};
use disassembly::unsupported_declaration;

use super::flags::{Flags, Test};
use super::{Machine, Summaries, Write};
use vlk_base::error::LiftError;
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Block, Cond, Expr, RegRef, Stmt, StmtKind};
#[cfg(test)]
use vlk_loader::loader::ArmMode;
use vlk_loader::loader::Image;
use vlk_program::program::Program;
use vlk_types::types::CallKind;
#[cfg(test)]
use yaxpeax_arm::armv7;

pub(super) fn lift(
    program: &Program,
    addr: u64,
    bytes: &[u8],
    targets: &FxHashSet<u64>,
    summaries: Summaries<'_>,
) -> Result<Vec<Block>, LiftError> {
    lift_in_mode(
        program,
        addr,
        bytes,
        targets,
        summaries,
        super::execution::Mode::Analysis,
    )
}

pub(super) fn lift_in_mode(
    program: &Program,
    addr: u64,
    bytes: &[u8],
    targets: &FxHashSet<u64>,
    summaries: Summaries<'_>,
    mode: super::execution::Mode,
) -> Result<Vec<Block>, LiftError> {
    let image = program.image();
    if (image.byte_order() != Some(object::Endianness::Little) && !image.arm_be8)
        || addr > u64::from(u32::MAX)
        || addr
            .checked_add(bytes.len() as u64)
            .is_none_or(|end| end > u64::from(u32::MAX) + 1)
    {
        return Err(LiftError::UnsupportedIsa);
    }
    let mut targets = targets.clone();
    let (decoded, _) = decode(image, bytes, addr);
    let starts: FxHashSet<u64> = decoded.iter().map(|instruction| instruction.pc).collect();
    let blocks = loop {
        let blocks = super::lift_continuing(
            program,
            summaries,
            || {
                super::execution::Located::new(
                    Lifter {
                        program,
                        image,
                        out: super::Emitter::default(),
                        float_compared: false,
                        float_control: FloatControl::Unwritten,
                        guarded: false,
                        extra: Vec::new(),
                    },
                    mode,
                )
            },
            addr,
            bytes,
            &|bytes, address| decode(image, bytes, address),
            &targets,
        );
        let mut blocks = match blocks {
            Ok(blocks) => blocks,
            Err(error) => return Err(error),
        };
        let found = resolve_internal_pc_loads(program, &mut blocks, &starts);
        let split = !found.is_subset(&targets);
        targets.extend(found);
        for block in &mut blocks {
            if !matches!(block.stmts.last(), Some(Stmt { kind: StmtKind::BrIndirect { target, .. }, .. })
                if *target == Expr::reg(vlk_ir::ir::EXCHANGE, 64))
            {
                continue;
            }
            // A tail call cannot convey a changed non-argument register.
            if mode == super::execution::Mode::Analysis
                && matches!(block.stmts.iter().rev().nth(1),
                    Some(Stmt { kind: StmtKind::Assign { dest, .. }, .. })
                        if dest.index > 3 && dest.index != vlk_ir::ir::EXCHANGE)
            {
                *block.stmts.last_mut().expect("indirect branch") = Stmt::unsupported(
                    "ARM PC load with writeback requires a proven internal target",
                );
                block.stmts.push(Stmt::trap());
            }
        }
        if !split {
            break Ok(blocks);
        }
    };
    match blocks {
        Ok(mut blocks) => {
            float::status_on_entry(&mut blocks);
            if unsupported_declaration(image, addr)
                && let Some(entry) = blocks.first_mut()
            {
                entry.stmts.insert(
                    0,
                    Stmt::unsupported("AAPCS32 multiword, floating-point or aggregate declaration"),
                );
            }
            Ok(blocks)
        }
        Err(error) => Err(error),
    }
}

struct Lifter<'a> {
    program: &'a Program,
    image: &'a Image,
    out: super::Emitter,
    /// Whether the floating-point flags are those of the block's last
    /// comparison, whose operands are still at hand.
    float_compared: bool,
    float_control: FloatControl,
    /// Whether the block came here past the branch of the run of
    /// conditional instructions it is in.
    guarded: bool,
    extra: Vec<(Block, super::carry::Exit)>,
}

/// What the block has written to the floating-point status register.
#[derive(Clone, Copy, PartialEq)]
enum FloatControl {
    Unwritten,
    Written(u32),
    Unknown,
}

pub(super) fn low(value: Expr) -> Expr {
    Expr::bin(BinOp::And, value, Expr::constant(0xffff_ffff))
}

fn extend(value: Expr, width: u8, signed: bool, rotation: u8) -> Expr {
    let value = super::rotate(
        value,
        Expr::constant(u64::from(rotation)),
        32,
        /* right */ true,
    );
    if signed {
        Expr::SignExtend {
            value: Box::new(value),
            width,
        }
    } else {
        Expr::bin(BinOp::And, value, Expr::constant((1u64 << (width * 8)) - 1))
    }
}

fn bitfield(value: Expr, start: u64, width: u64) -> Expr {
    let shifted = Expr::bin(BinOp::Shr, value, Expr::constant(start));
    Expr::bin(BinOp::And, shifted, Expr::constant((1u64 << width) - 1))
}

fn divide(left: Expr, right: Expr, signed: bool) -> Expr {
    let operand = |value| {
        if signed {
            Expr::SignExtend {
                value: Box::new(value),
                width: 4,
            }
        } else {
            low(value)
        }
    };
    let right = operand(right);
    Expr::Select {
        cond: Cond::Eq,
        lhs: Box::new(right.clone()),
        rhs: Box::new(Expr::constant(0)),
        then: Box::new(Expr::constant(0)),
        els: Box::new(Expr::bin(
            if signed { BinOp::DivS } else { BinOp::DivU },
            operand(left),
            right,
        )),
    }
}

impl Lifter<'_> {
    fn read(index: u8, pc: u64, thumb: bool) -> Expr {
        if index == 15 {
            Expr::constant((pc as u32).wrapping_add(if thumb { 4 } else { 8 }) as u64)
        } else {
            Expr::reg(u16::from(index), if index == 13 { 64 } else { 32 })
        }
    }

    fn operand(&self, op: Operand, pc: u64, thumb: bool) -> Option<Expr> {
        let carry = self
            .out
            .flags
            .pending
            .as_ref()
            .map_or(Test::Unknown, |flags| flags.test(Cond::Cs, Isa::Arm32))
            .select(Expr::constant(1), Expr::constant(0));
        Self::operand_value(op, pc, thumb, carry.as_ref())
    }

    fn operand_value(op: Operand, pc: u64, thumb: bool, carry: Option<&Expr>) -> Option<Expr> {
        match op {
            Operand::Reg(reg) => Some(Self::read(reg.number(), pc, thumb)),
            Operand::Imm12(value) => Some(Expr::constant(u64::from(value))),
            Operand::Imm32(value) => Some(Expr::constant(u64::from(value))),
            Operand::RegShift(shift) => {
                let (reg, style, amount) = match shift.into_shift() {
                    RegShiftStyle::RegImm(shift) => (
                        shift.shiftee(),
                        shift.stype(),
                        Expr::constant(u64::from(shift.imm())),
                    ),
                    RegShiftStyle::RegReg(shift) => (
                        shift.shiftee(),
                        shift.stype(),
                        Expr::bin(
                            BinOp::And,
                            Self::read(shift.shifter().number(), pc, thumb),
                            Expr::constant(255),
                        ),
                    ),
                };
                let value = Self::read(reg.number(), pc, thumb);
                if style == ShiftStyle::RRX {
                    let Some(carry) = carry else { return None };
                    Some(Expr::bin(
                        BinOp::Or,
                        Expr::bin(BinOp::Shr, value, Expr::constant(1)),
                        Expr::bin(BinOp::Shl, carry.clone(), Expr::constant(31)),
                    ))
                } else {
                    shift_value(value, style, amount)
                }
            }
            _ => None,
        }
    }

    fn assign(&mut self, index: u8, value: Expr) {
        let index = u16::from(index);
        self.out.preserve(Write::Register(index, Some(&value)));
        // Stack analysis uses full-width IR registers; ARM values remain 32-bit.
        let frame = matches!(index, 7 | 11)
            && match &value {
                Expr::Reg {
                    index: 13,
                    width: 64,
                } => true,
                Expr::Bin { lhs, .. } => matches!(
                    lhs.as_ref(),
                    Expr::Reg {
                        index: 13,
                        width: 64
                    }
                ),
                _ => false,
            };
        let value = if index == 13 || frame {
            value
        } else {
            low(value)
        };
        self.out
            .stmts
            .push(Stmt::assign(RegRef { index, width: 64 }, value));
    }

    fn memory(&self, op: Operand, pc: u64, thumb: bool) -> Option<(Expr, Option<(u8, Expr)>)> {
        let (base, offset, add, pre, back) = match op {
            Operand::RegDeref(reg) => (reg, Expr::constant(0), true, true, false),
            Operand::RegDerefPreindexOffset(reg, offset, add, back) => {
                (reg, Expr::constant(u64::from(offset)), add, true, back)
            }
            Operand::RegDerefPostindexOffset(reg, offset, add, _) => {
                (reg, Expr::constant(u64::from(offset)), add, false, true)
            }
            Operand::RegDerefPreindexReg(reg, offset, add, back) => {
                (reg, Self::read(offset.number(), pc, thumb), add, true, back)
            }
            Operand::RegDerefPostindexReg(reg, offset, add, _) => (
                reg,
                Self::read(offset.number(), pc, thumb),
                add,
                false,
                true,
            ),
            Operand::RegDerefPreindexRegShift(reg, offset, add, back) => {
                let Some(offset) = self.operand(Operand::RegShift(offset), pc, thumb) else {
                    return None;
                };
                (reg, offset, add, true, back)
            }
            Operand::RegDerefPostindexRegShift(reg, offset, add, _) => {
                let Some(offset) = self.operand(Operand::RegShift(offset), pc, thumb) else {
                    return None;
                };
                (reg, offset, add, false, true)
            }
            _ => return None,
        };
        let number = base.number();
        let base = if matches!(number, 7 | 11 | 13) {
            Expr::reg(u16::from(number), 64)
        } else if number == 15 && thumb {
            Expr::constant(u64::from((pc as u32).wrapping_add(4) & !3))
        } else {
            Self::read(number, pc, thumb)
        };
        let adjusted = Expr::bin(
            if add { BinOp::Add } else { BinOp::Sub },
            base.clone(),
            offset,
        );
        let adjusted = if matches!(number, 7 | 11 | 13) {
            adjusted
        } else {
            low(adjusted)
        };
        Some((
            if pre { adjusted.clone() } else { base },
            back.then_some((number, adjusted)),
        ))
    }

    // Failure here rejects this entire instruction; step discards any partial statements.
    fn execute(
        &mut self,
        instruction: &Instruction,
        pc: u64,
        next: u64,
        target: Option<u64>,
    ) -> Option<bool> {
        // A `bl` to the next instruction where no function starts only writes
        // the link register, as a linker resolves a call to an undefined weak
        // function.
        let links_only = instruction.opcode == Opcode::BL
            && target == Some(next)
            && !self.image.functions.contains_key(&next);
        if matches!(instruction.opcode, Opcode::BL | Opcode::BLX) && !links_only {
            self.float_compared = false;
        }
        let [a, b, c, d] = instruction.operands;
        let carry = self
            .out
            .flags
            .pending
            .as_ref()
            .map_or(Test::Unknown, |flags| flags.test(Cond::Cs, Isa::Arm32))
            .select(Expr::constant(1), Expr::constant(0));
        let overflow = self
            .out
            .flags
            .pending
            .as_ref()
            .map_or(Test::Unknown, |flags| flags.test(Cond::Vs, Isa::Arm32))
            .select(Expr::constant(1), Expr::constant(0));
        let operand = |op| Self::operand_value(op, pc, instruction.thumb, carry.as_ref());
        match instruction.opcode {
            Opcode::NOP | Opcode::IT => {}
            Opcode::B => {
                self.out.stmts.push(Stmt::branch(target?));
                return Some(true);
            }
            Opcode::CBZ | Opcode::CBNZ => {
                let (Some(lhs), Some(target)) = (operand(a), target) else {
                    return None;
                };
                self.out.stmts.push(Stmt {
                    at: None,
                    kind: StmtKind::Brif {
                        cond: if instruction.opcode == Opcode::CBZ {
                            Cond::Eq
                        } else {
                            Cond::Ne
                        },
                        lhs,
                        rhs: Expr::constant(0),
                        target,
                    },
                });
                return Some(true);
            }
            // A jump through the table of byte or halfword offsets after the
            // instruction, each counting half the distance from the table.
            Opcode::TBB | Opcode::TBH => {
                let (base, index, width) = match a {
                    Operand::RegDerefPreindexReg(base, index, true, false)
                        if index.number() != 15 =>
                    {
                        (base, Self::read(index.number(), pc, instruction.thumb), 1)
                    }
                    Operand::RegDerefPreindexRegShift(base, index, true, false)
                        if matches!(index.into_shift(), RegShiftStyle::RegImm(shift)
                            if shift.stype() == ShiftStyle::LSL
                                && shift.imm() == 1
                                && shift.shiftee().number() != 15) =>
                    {
                        (base, operand(Operand::RegShift(index))?, 2)
                    }
                    _ => return None,
                };
                if base.number() != 15 {
                    return None;
                }
                let table = Expr::constant(u64::from((pc as u32).wrapping_add(4)));
                let entry = Expr::Load {
                    addr: Box::new(low(Expr::bin(BinOp::Add, table.clone(), low(index)))),
                    width,
                    signed: false,
                };
                self.out.stmts.push(Stmt::jump(low(Expr::bin(
                    BinOp::Add,
                    table,
                    Expr::bin(BinOp::Shl, entry, Expr::constant(1)),
                ))));
                return Some(true);
            }
            Opcode::BX => {
                let Some(value) = operand(a) else {
                    return None;
                };
                return Some(self.branch_to(value, next));
            }
            Opcode::BL if links_only => {
                self.assign(14, Expr::constant(next | u64::from(instruction.thumb)));
            }
            Opcode::BL | Opcode::BLX => {
                if target.is_some_and(|target| unsupported_declaration(self.image, target)) {
                    self.out
                        .stmts
                        .push(Stmt::unsupported("AAPCS32 callee declaration"));
                }
                let through = if target.is_none() {
                    let Some(value) = operand(a) else {
                        return None;
                    };
                    Some(low(value))
                } else {
                    None
                };
                if let Some(through) = through {
                    // Capture a target in lr before the call writes its link.
                    self.assign_temp(through);
                    self.assign(14, Expr::constant(next | u64::from(instruction.thumb)));
                    self.call_held();
                } else {
                    self.assign(14, Expr::constant(next | u64::from(instruction.thumb)));
                    self.out
                        .stmts
                        .push(super::calls::bare(CallKind::Invoke, self.program, target));
                    self.out.flags.pending = None;
                    self.out.flags.touched = true;
                }
            }
            Opcode::MOV | Opcode::MVN | Opcode::MOVT => {
                let Operand::Reg(reg) = a else {
                    return None;
                };
                if reg.number() == 15 && (instruction.s || instruction.opcode == Opcode::MOVT) {
                    return None;
                }
                let source = if instruction.opcode == Opcode::MVN && c != Operand::Nothing {
                    c
                } else {
                    b
                };
                let Some(mut value) = operand(source) else {
                    return None;
                };
                if instruction.opcode == Opcode::MVN {
                    value = Expr::bin(BinOp::Xor, value, Expr::constant(0xffff_ffff));
                }
                if instruction.opcode == Opcode::MOVT {
                    value = Expr::bin(
                        BinOp::Or,
                        Expr::bin(
                            BinOp::And,
                            Self::read(reg.number(), pc, instruction.thumb),
                            Expr::constant(65535),
                        ),
                        Expr::bin(BinOp::Shl, value, Expr::constant(16)),
                    );
                }
                if instruction.s {
                    let flags = match self.shifter_carry(instruction, source, pc, carry) {
                        Some(out) => shift_flags(value.clone(), out, overflow),
                        None => Flags::result(low(value.clone())),
                    };
                    self.set_flags(flags);
                }
                if reg.number() == 15 {
                    return Some(self.branch_to(value, next));
                }
                self.assign(reg.number(), value);
            }
            Opcode::ADR => {
                let (Operand::Reg(reg), Some(Expr::Const(offset))) =
                    (a, operand(if c == Operand::Nothing { b } else { c }))
                else {
                    return None;
                };
                if reg.number() == 15 {
                    return None;
                }
                let base = (pc as u32).wrapping_add(if instruction.thumb { 4 } else { 8 });
                let add = if instruction.thumb {
                    true
                } else {
                    let Some(bytes) = self.image.read_vaddr(pc, 4) else {
                        return None;
                    };
                    let [a, b, c, d] = bytes else { return None };
                    u32::from_le_bytes([*a, *b, *c, *d]) & (1 << 23) != 0
                };
                let address = if add {
                    (base & !3).wrapping_add(offset as u32)
                } else {
                    (base & !3).wrapping_sub(offset as u32)
                };
                self.assign(reg.number(), Expr::constant(u64::from(address)));
            }
            Opcode::ADD
            | Opcode::SUB
            | Opcode::RSB
            | Opcode::AND
            | Opcode::ORR
            | Opcode::ORN
            | Opcode::EOR
            | Opcode::BIC
            | Opcode::MUL
            | Opcode::CMP
            | Opcode::CMN
            | Opcode::TST
            | Opcode::TEQ
            | Opcode::LSL
            | Opcode::LSR
            | Opcode::ASR
            | Opcode::ROR => return self.arithmetic(instruction, pc, next, carry, overflow),
            Opcode::ADC | Opcode::SBC | Opcode::RSC => {
                return self.carry_arithmetic(instruction, pc, carry);
            }
            Opcode::SDIV | Opcode::UDIV => {
                let Operand::Reg(reg) = a else {
                    return None;
                };
                if reg.number() == 15 {
                    return None;
                }
                let (Some(lhs), Some(rhs)) = (operand(b), operand(c)) else {
                    return None;
                };
                let value = divide(lhs, rhs, instruction.opcode == Opcode::SDIV);
                self.assign(reg.number(), value);
            }
            Opcode::UMULL | Opcode::SMULL | Opcode::UMLAL | Opcode::SMLAL => {
                let (Operand::Reg(lo), Operand::Reg(hi), Some(left), Some(right)) =
                    (a, b, operand(c), operand(d))
                else {
                    return None;
                };
                if lo.number() == 15 || hi.number() == 15 || lo == hi || instruction.s {
                    return None;
                }
                let signed = matches!(instruction.opcode, Opcode::SMULL | Opcode::SMLAL);
                let extend = |value| {
                    if signed {
                        Expr::SignExtend {
                            value: Box::new(value),
                            width: 4,
                        }
                    } else {
                        low(value)
                    }
                };
                let mut value = Expr::bin(BinOp::Mul, extend(left), extend(right));
                if matches!(instruction.opcode, Opcode::UMLAL | Opcode::SMLAL) {
                    value = Expr::bin(
                        BinOp::Add,
                        value,
                        super::pairs32::join(
                            Self::read(lo.number(), pc, instruction.thumb),
                            Self::read(hi.number(), pc, instruction.thumb),
                        ),
                    );
                }
                self.assign_temp(value);
                self.assign(lo.number(), Expr::reg(vlk_ir::ir::EXCHANGE, 64));
                self.assign(
                    hi.number(),
                    Expr::bin(
                        BinOp::Shr,
                        Expr::reg(vlk_ir::ir::EXCHANGE, 64),
                        Expr::constant(32),
                    ),
                );
            }
            Opcode::MLA | Opcode::MLS => {
                let Operand::Reg(reg) = a else {
                    return None;
                };
                if reg.number() == 15 || instruction.s {
                    return None;
                }
                let (Some(left), Some(right), Some(addend)) = (operand(b), operand(c), operand(d))
                else {
                    return None;
                };
                let product = Expr::bin(BinOp::Mul, left, right);
                let value = Expr::bin(
                    if instruction.opcode == Opcode::MLS {
                        BinOp::Sub
                    } else {
                        BinOp::Add
                    },
                    addend,
                    product,
                );
                self.assign(reg.number(), value);
            }
            Opcode::UXTB | Opcode::UXTH | Opcode::SXTB | Opcode::SXTH => {
                let Operand::Reg(reg) = a else {
                    return None;
                };
                if reg.number() == 15 {
                    return None;
                }
                let rotation = match c {
                    Operand::Nothing => 0,
                    Operand::Ror(rotation) if rotation <= 24 && rotation % 8 == 0 => rotation,
                    _ => return None,
                };
                let width = if matches!(instruction.opcode, Opcode::UXTB | Opcode::SXTB) {
                    1
                } else {
                    2
                };
                let Some(value) = operand(b) else {
                    return None;
                };
                let value = extend(
                    value,
                    width,
                    matches!(instruction.opcode, Opcode::SXTB | Opcode::SXTH),
                    rotation,
                );
                self.assign(reg.number(), value);
            }
            Opcode::REV => {
                let Operand::Reg(destination) = a else {
                    return None;
                };
                let Some(value) = operand(b) else {
                    return None;
                };
                if destination.number() == 15 {
                    return None;
                }
                self.assign(destination.number(), super::reverse_bytes(value, 32, 4));
            }
            Opcode::UBFX => {
                let Operand::Reg(destination) = a else {
                    return None;
                };
                let (Some(value), Some(Expr::Const(start)), Some(Expr::Const(width))) =
                    (operand(b), operand(c), operand(d))
                else {
                    return None;
                };
                if destination.number() == 15 || width == 0 || width > 32 || start > 32 - width {
                    return None;
                }
                self.assign(destination.number(), bitfield(value, start, width));
            }
            Opcode::LDRD | Opcode::STRD => {
                let (Operand::Reg(first), Operand::Reg(second)) = (a, b) else {
                    return None;
                };
                let load = instruction.opcode == Opcode::LDRD;
                if first.number() == 15 || second.number() == 15 || (load && first == second) {
                    return None;
                }
                let Some((mut addr, writeback)) = self.memory(c, pc, instruction.thumb) else {
                    return None;
                };
                if load {
                    let mut reads = FxHashSet::default();
                    if let Some((base, value)) = &writeback {
                        vlk_ir::ir::visit::collect_reads(value, &mut reads);
                        if *base == first.number()
                            || *base == second.number()
                            || reads.contains(&u16::from(first.number()))
                            || reads.contains(&u16::from(second.number()))
                        {
                            return None;
                        }
                    }
                    reads.clear();
                    vlk_ir::ir::visit::collect_reads(&addr, &mut reads);
                    if reads.contains(&u16::from(first.number())) {
                        self.assign_temp(addr);
                        addr = Expr::reg(vlk_ir::ir::EXCHANGE, 64);
                    }
                }
                let registers = [first, second].into_iter().enumerate();
                for (position, register) in registers {
                    let address = Expr::bin(
                        BinOp::Add,
                        addr.clone(),
                        Expr::constant(position as u64 * 4),
                    );
                    if load {
                        let value =
                            literal(self.image, &address, 4, false).unwrap_or_else(|| Expr::Load {
                                addr: Box::new(address),
                                width: 4,
                                signed: false,
                            });
                        self.assign(register.number(), value);
                    } else {
                        self.out.preserve(Write::Memory);
                        self.out.stmts.push(Stmt::store(
                            address,
                            Self::read(register.number(), pc, instruction.thumb),
                            4,
                        ));
                    }
                }
                if let Some((base, value)) = writeback {
                    self.assign(base, value);
                }
            }
            Opcode::LDR
            | Opcode::LDRB
            | Opcode::LDRH
            | Opcode::LDRSB
            | Opcode::LDRSH
            | Opcode::STR
            | Opcode::STRB
            | Opcode::STRH => {
                let Operand::Reg(reg) = a else {
                    return None;
                };
                let Some((addr, back)) = self.memory(b, pc, instruction.thumb) else {
                    return None;
                };
                let load = matches!(
                    instruction.opcode,
                    Opcode::LDR | Opcode::LDRB | Opcode::LDRH | Opcode::LDRSB | Opcode::LDRSH
                );
                let width = match instruction.opcode {
                    Opcode::LDRB | Opcode::LDRSB | Opcode::STRB => 1,
                    Opcode::LDRH | Opcode::LDRSH | Opcode::STRH => 2,
                    _ => 4,
                };
                if load {
                    if reg.number() == 15 {
                        return self.load_program_counter(instruction, next, addr, back);
                    }
                    if let Some((_, value)) = &back {
                        let mut reads = FxHashSet::default();
                        vlk_ir::ir::visit::collect_reads(value, &mut reads);
                        if reads.contains(&u16::from(reg.number())) {
                            return None;
                        }
                    }
                    let signed = matches!(instruction.opcode, Opcode::LDRSB | Opcode::LDRSH);
                    let value =
                        literal(self.image, &addr, width, signed).unwrap_or_else(|| Expr::Load {
                            addr: Box::new(addr),
                            width,
                            signed,
                        });
                    self.assign(reg.number(), value);
                    if let Some((base, value)) = back {
                        self.assign(base, value);
                    }
                } else {
                    let Some(value) = operand(a) else {
                        return None;
                    };
                    self.out.preserve(Write::Memory);
                    self.out.stmts.push(Stmt::store(addr, value, width));
                    if let Some((base, value)) = back {
                        self.assign(base, value);
                    }
                }
            }
            Opcode::PUSH | Opcode::POP | Opcode::LDM(..) | Opcode::STM(..) => {
                return self.transfer_multiple(instruction, pc, next);
            }
            Opcode::RRX => {
                let (Operand::Reg(dest), Some(value), Some(carry)) = (a, operand(b), carry) else {
                    return None;
                };
                if dest.number() == 15 {
                    return None;
                }
                let result = Expr::bin(
                    BinOp::Or,
                    Expr::bin(BinOp::Shr, value.clone(), Expr::constant(1)),
                    Expr::bin(BinOp::Shl, carry, Expr::constant(31)),
                );
                if instruction.s {
                    self.set_flags(shift_flags(
                        result.clone(),
                        Expr::bin(BinOp::And, value, Expr::constant(1)),
                        overflow,
                    ));
                }
                self.assign(dest.number(), result);
            }
            Opcode::CLZ => {
                let (Operand::Reg(dest), Some(value)) = (a, operand(b)) else {
                    return None;
                };
                if dest.number() == 15 {
                    return None;
                }
                self.assign(
                    dest.number(),
                    Expr::Select {
                        cond: Cond::Eq,
                        lhs: Box::new(value.clone()),
                        rhs: Box::new(Expr::constant(0)),
                        then: Box::new(Expr::constant(32)),
                        els: Box::new(Expr::apply(
                            vlk_ir::ir::Operation::CountLeadingZeros(32),
                            vec![value],
                        )),
                    },
                );
            }
            Opcode::UDF | Opcode::BKPT => {
                self.out.stmts.push(Stmt::trap());
                return Some(true);
            }
            _ => return None,
        }
        Some(false)
    }

    fn arithmetic(
        &mut self,
        instruction: &Instruction,
        pc: u64,
        next: u64,
        carry: Option<Expr>,
        overflow: Option<Expr>,
    ) -> Option<bool> {
        let [a, b, c, _] = instruction.operands;
        let operand = |op| Self::operand_value(op, pc, instruction.thumb, carry.as_ref());
        let compare = matches!(
            instruction.opcode,
            Opcode::CMP | Opcode::CMN | Opcode::TST | Opcode::TEQ
        );
        let (left, right) = if compare || c == Operand::Nothing {
            (a, b)
        } else {
            (b, c)
        };
        let Some(mut lhs) = operand(left) else {
            return None;
        };
        if instruction.thumb
            && matches!(left, Operand::Reg(reg) if reg.number() == 15)
            && matches!(instruction.opcode, Opcode::ADD | Opcode::SUB)
        {
            lhs = Expr::constant(u64::from((pc as u32).wrapping_add(4) & !3));
        }
        let frame = matches!(a, Operand::Reg(reg) if matches!(reg.number(), 7 | 11 | 13))
            && matches!(left, Operand::Reg(reg) if reg.number() == 13)
            && matches!(instruction.opcode, Opcode::ADD | Opcode::SUB);
        let lhs = if frame { Expr::reg(13, 64) } else { low(lhs) };
        let Some(rhs) = operand(right) else {
            return None;
        };
        let rhs = if matches!(
            instruction.opcode,
            Opcode::LSL | Opcode::LSR | Opcode::ASR | Opcode::ROR
        ) && matches!(right, Operand::Reg(_))
        {
            Expr::bin(BinOp::And, rhs, Expr::constant(255))
        } else {
            low(rhs)
        };
        let op = match instruction.opcode {
            Opcode::ADD | Opcode::CMN => BinOp::Add,
            Opcode::SUB | Opcode::CMP | Opcode::RSB => BinOp::Sub,
            Opcode::AND | Opcode::BIC | Opcode::TST => BinOp::And,
            Opcode::ORR | Opcode::ORN => BinOp::Or,
            Opcode::EOR | Opcode::TEQ => BinOp::Xor,
            Opcode::MUL => BinOp::Mul,
            Opcode::LSL => BinOp::Shl,
            Opcode::LSR => BinOp::Shr,
            Opcode::ASR => BinOp::Sar,
            _ => BinOp::Or,
        };
        let (lhs, rhs) = if instruction.opcode == Opcode::RSB {
            (rhs, lhs)
        } else {
            (lhs, rhs)
        };
        let value = match instruction.opcode {
            Opcode::LSL | Opcode::LSR | Opcode::ASR | Opcode::ROR => {
                let Some(value) = shift_value(
                    lhs.clone(),
                    match instruction.opcode {
                        Opcode::LSL => ShiftStyle::LSL,
                        Opcode::LSR => ShiftStyle::LSR,
                        Opcode::ASR => ShiftStyle::ASR,
                        _ => ShiftStyle::ROR,
                    },
                    rhs.clone(),
                ) else {
                    return None;
                };
                value
            }
            Opcode::BIC | Opcode::ORN => Expr::bin(
                op,
                lhs.clone(),
                Expr::bin(BinOp::Xor, rhs.clone(), Expr::constant(0xffff_ffff)),
            ),
            _ => Expr::bin(op, lhs.clone(), rhs.clone()),
        };
        if instruction.s || compare {
            let flags = match op {
                BinOp::Add => Flags::sum(lhs.clone(), rhs.clone()),
                BinOp::Sub => Flags::difference(lhs.clone(), rhs.clone()),
                _ => Flags::result(low(value.clone())),
            };
            let out = match instruction.opcode {
                Opcode::LSL | Opcode::LSR | Opcode::ASR | Opcode::ROR => {
                    let style = match instruction.opcode {
                        Opcode::LSL => ShiftStyle::LSL,
                        Opcode::LSR => ShiftStyle::LSR,
                        Opcode::ASR => ShiftStyle::ASR,
                        _ => ShiftStyle::ROR,
                    };
                    shifted_carry(lhs, style, &rhs, carry.clone())
                }
                Opcode::AND
                | Opcode::BIC
                | Opcode::ORR
                | Opcode::ORN
                | Opcode::EOR
                | Opcode::TST
                | Opcode::TEQ => self.shifter_carry(instruction, right, pc, carry.clone()),
                Opcode::MUL => carry.clone(),
                _ => None,
            };
            let shifted = out.map(|out| shift_flags(value.clone(), out, overflow.clone()));
            self.set_flags(shifted.unwrap_or(flags));
        }
        if !compare {
            let Operand::Reg(reg) = a else {
                return None;
            };
            if reg.number() == 15 {
                // One that sets the flags returns from an exception.
                if instruction.s {
                    return None;
                }
                return Some(self.branch_to(value, next));
            }
            let value = if frame || (reg.number() == 13 && matches!(op, BinOp::Add | BinOp::Sub)) {
                let left = if matches!(left, Operand::Reg(reg) if reg.number() == 13) {
                    Expr::reg(13, 64)
                } else {
                    let Some(value) = operand(left) else {
                        return None;
                    };
                    value
                };
                let Some(right) = operand(right) else {
                    return None;
                };
                Expr::bin(op, left, right)
            } else {
                value
            };
            self.assign(reg.number(), value);
        }
        Some(false)
    }

    /// The carry out of the shifter that produced the second operand of a
    /// logical instruction, as `Shift_C`, `ARMExpandImm_C` and
    /// `ThumbExpandImm_C` give it: the bit shifted out last, bit 31 of a
    /// rotated immediate, and `carry` where nothing was shifted.
    fn shifter_carry(
        &self,
        instruction: &Instruction,
        op: Operand,
        pc: u64,
        carry: Option<Expr>,
    ) -> Option<Expr> {
        let thumb = instruction.thumb;
        match op {
            Operand::Reg(_) => carry,
            Operand::RegShift(shift) => match shift.into_shift() {
                RegShiftStyle::RegImm(shift) => shifted_carry(
                    Self::read(shift.shiftee().number(), pc, thumb),
                    shift.stype(),
                    &Expr::constant(u64::from(shift.imm())),
                    carry,
                ),
                RegShiftStyle::RegReg(shift) => shifted_carry(
                    Self::read(shift.shiftee().number(), pc, thumb),
                    shift.stype(),
                    &Expr::bin(
                        BinOp::And,
                        Self::read(shift.shifter().number(), pc, thumb),
                        Expr::constant(255),
                    ),
                    carry,
                ),
            },
            Operand::Imm32(value) => {
                let rotated = if thumb && !instruction.wide {
                    false
                } else {
                    let [a, b, c, d] = *self.image.read_vaddr(pc, 4)? else {
                        return None;
                    };
                    if thumb {
                        // i:imm3<2>, the top two bits of the twelve that encode it.
                        u16::from_le_bytes([a, b]) & 0x400 != 0
                            || u16::from_le_bytes([c, d]) & 0x4000 != 0
                    } else {
                        u32::from_le_bytes([a, b, c, d]) & 0xf00 != 0
                    }
                };
                if rotated {
                    Some(Expr::constant(u64::from(value >> 31)))
                } else {
                    carry
                }
            }
            _ => None,
        }
    }

    fn carry_arithmetic(
        &mut self,
        instruction: &Instruction,
        pc: u64,
        carry: Option<Expr>,
    ) -> Option<bool> {
        let [a, b, c, _] = instruction.operands;
        let operand = |op| Self::operand_value(op, pc, instruction.thumb, carry.as_ref());
        let Operand::Reg(destination) = a else {
            return None;
        };
        if destination.number() == 15 {
            return None;
        }
        let (left, right) = if c == Operand::Nothing {
            (a, b)
        } else {
            (b, c)
        };
        let (Some(left), Some(right)) = (operand(left), operand(right)) else {
            return None;
        };
        let Some(carry) = carry else {
            return None;
        };
        self.assign_temp(carry);
        let carry = Expr::reg(vlk_ir::ir::EXCHANGE, 64);
        let (left, right) = if instruction.opcode == Opcode::RSC {
            (low(right), low(left))
        } else {
            (low(left), low(right))
        };
        let subtract = instruction.opcode != Opcode::ADC;
        let value = if subtract {
            Expr::bin(
                BinOp::Sub,
                Expr::bin(BinOp::Sub, left.clone(), right.clone()),
                Expr::bin(BinOp::Xor, carry.clone(), Expr::constant(1)),
            )
        } else {
            Expr::bin(
                BinOp::Add,
                Expr::bin(BinOp::Add, left.clone(), right.clone()),
                carry.clone(),
            )
        };
        if instruction.s {
            self.set_flags(if subtract {
                Flags::subtract_with_carry(left, right, carry)
            } else {
                super::flags::add_with_carry(&left, &right, carry, &low(value.clone()), 32)
            });
        }
        self.assign(destination.number(), value);
        Some(false)
    }

    /// Writes the program counter, as `ALUWritePC` and `BXWritePC` do: a
    /// return where the value is the link register, a call where that holds
    /// the address of the next instruction, and otherwise a jump. Whether
    /// the block ends.
    fn branch_to(&mut self, value: Expr, next: u64) -> bool {
        if value == Expr::reg(14, 32) {
            self.out.stmts.push(Stmt::ret(Expr::reg(0, 32)));
            return true;
        }
        if self
            .constant_in(14)
            .is_some_and(|link| u64::from(link & !1) == next)
        {
            self.assign_temp(low(value));
            self.call_held();
            return false;
        }
        // What a load put in the temporary is a word already.
        let target = if value == Expr::reg(vlk_ir::ir::EXCHANGE, 64) {
            value
        } else {
            low(value)
        };
        self.out.stmts.push(Stmt::jump(target));
        true
    }

    /// Calls the address the temporary holds.
    fn call_held(&mut self) {
        self.out.stmts.push(super::call_through(
            CallKind::Invoke,
            self.image,
            Expr::reg(vlk_ir::ir::EXCHANGE, 64),
        ));
        self.float_compared = false;
        self.out.flags.pending = None;
        self.out.flags.touched = true;
    }

    /// The constant a general register holds, when the block's last write
    /// of it assigns one.
    fn constant_in(&self, register: u8) -> Option<u32> {
        let register = u16::from(register);
        let last = self
            .out
            .stmts
            .iter()
            .rfind(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, register));
        match last {
            Some(Stmt {
                kind:
                    StmtKind::Assign {
                        value: Expr::Const(value),
                        ..
                    },
                ..
            }) => Some(*value as u32),
            _ => None,
        }
    }

    /// A load into the program counter: a return where it pops the stack, as
    /// `ldr pc, [sp], #imm` does, and otherwise a jump through the loaded
    /// word, which `LoadWritePC` takes to Thumb code when its bit 0 is set.
    fn load_program_counter(
        &mut self,
        instruction: &Instruction,
        next: u64,
        addr: Expr,
        back: Option<(u8, Expr)>,
    ) -> Option<bool> {
        if instruction.opcode != Opcode::LDR {
            return None;
        }
        if addr == Expr::reg(13, 64)
            && let Some((13, value)) = &back
            && matches!(value, Expr::Bin { op: BinOp::Add, lhs, rhs }
                if **lhs == Expr::reg(13, 64) && matches!(**rhs, Expr::Const(4..)))
        {
            self.assign(13, value.clone());
            self.out.stmts.push(Stmt::ret(Expr::reg(0, 32)));
            return Some(true);
        }
        if matches!(back, Some((15, _))) {
            return None;
        }
        let target = literal(self.image, &addr, 4, false).unwrap_or_else(|| Expr::Load {
            addr: Box::new(addr),
            width: 4,
            signed: false,
        });
        self.assign_temp(target);
        if let Some((base, value)) = back {
            self.assign(base, value);
        }
        Some(self.branch_to(Expr::reg(vlk_ir::ir::EXCHANGE, 64), next))
    }

    fn transfer_multiple(&mut self, instruction: &Instruction, pc: u64, next: u64) -> Option<bool> {
        let [a, b, _, _] = instruction.operands;
        let (base, list, load, add, pre, back) = match instruction.opcode {
            Opcode::PUSH | Opcode::POP => {
                let Operand::RegList(list) = a else {
                    return None;
                };
                (
                    13,
                    list,
                    instruction.opcode == Opcode::POP,
                    instruction.opcode == Opcode::POP,
                    instruction.opcode == Opcode::PUSH,
                    true,
                )
            }
            Opcode::LDM(add, pre, _, user) | Opcode::STM(add, pre, _, user)
                if instruction.thumb || !user =>
            {
                let (Operand::RegWBack(reg, back), Operand::RegList(list)) = (a, b) else {
                    return None;
                };
                (
                    reg.number(),
                    list,
                    matches!(instruction.opcode, Opcode::LDM(..)),
                    add,
                    if instruction.thumb
                        && next - pc == 2
                        && matches!(instruction.opcode, Opcode::STM(..))
                    {
                        false
                    } else {
                        pre
                    },
                    back,
                )
            }
            _ => return None,
        };
        if list == 0 || base == 15 || (list & (1 << base) != 0 && back) {
            return None;
        }
        let count = i64::from(list.count_ones()) * 4;
        let first = if add {
            if pre { 4 } else { 0 }
        } else {
            -count + if pre { 0 } else { 4 }
        };
        let address = Self::read(base, pc, instruction.thumb);
        // A load that brings back the stack pointer with the program
        // counter, or pops it, returns.
        let branches = load && list & 0x8000 != 0;
        let returns = branches && (base == 13 || list & 1 << 13 != 0);
        let mut slots: Vec<(u8, i64)> = (0..16)
            .filter(|index| list & 1 << index != 0)
            .zip((0..).map(|position| first + position * 4))
            .collect();
        if load {
            // The word for the program counter goes to the temporary before
            // the registers change, and the base changes last.
            slots.sort_by_key(|(index, _)| (*index != 15, *index == base));
        }
        for (index, offset) in slots {
            let addr = Expr::bin(BinOp::Add, address.clone(), Expr::constant(offset as u64));
            if load {
                let value = Expr::Load {
                    addr: Box::new(addr),
                    width: 4,
                    signed: false,
                };
                match index {
                    15 if returns => {}
                    15 => self.assign_temp(value),
                    _ => self.assign(index, value),
                }
            } else {
                self.out.preserve(Write::Memory);
                self.out.stmts.push(Stmt::store(
                    addr,
                    Self::read(index, pc, instruction.thumb),
                    4,
                ));
            }
        }
        if back {
            self.assign(
                base,
                Expr::bin(
                    BinOp::Add,
                    address,
                    Expr::constant(if add { count } else { -count } as u64),
                ),
            );
        }
        if returns {
            self.out.stmts.push(Stmt::ret(Expr::reg(0, 32)));
        } else if branches {
            return Some(self.branch_to(Expr::reg(vlk_ir::ir::EXCHANGE, 64), next));
        }
        Some(branches)
    }

    fn assign_temp(&mut self, value: Expr) {
        self.out
            .preserve(Write::Register(vlk_ir::ir::EXCHANGE, Some(&value)));
        self.out.stmts.push(Stmt::assign(
            RegRef {
                index: vlk_ir::ir::EXCHANGE,
                width: 64,
            },
            value,
        ));
    }

    fn set_flags(&mut self, mut flags: Flags) {
        for operand in flags.operands_mut() {
            if matches!(operand, Expr::Const(_)) {
                // Carried flags must keep constant operands at the instruction's width.
                *operand = Expr::Bin {
                    op: BinOp::And,
                    lhs: Box::new(operand.clone()),
                    rhs: Box::new(Expr::constant(0xffff_ffff)),
                };
            }
        }
        flags.width = Some(32);
        self.out.set_flags(Some(flags));
    }
}

fn shifted_carry(value: Expr, style: ShiftStyle, amount: &Expr, old: Option<Expr>) -> Option<Expr> {
    if style == ShiftStyle::RRX {
        return Some(Expr::bin(BinOp::And, value, Expr::constant(1)));
    }
    let Expr::Const(amount) = amount else {
        let old = old?;
        let bit = |index: Expr| {
            Expr::bin(
                BinOp::And,
                Expr::bin(BinOp::Shr, value.clone(), index),
                Expr::constant(1),
            )
        };
        let last = Expr::bin(BinOp::Sub, amount.clone(), Expr::constant(1));
        let within = |then: Expr, beyond: Expr| Expr::Select {
            cond: Cond::Ls,
            lhs: Box::new(amount.clone()),
            rhs: Box::new(Expr::constant(32)),
            then: Box::new(then),
            els: Box::new(beyond),
        };
        let out = match style {
            ShiftStyle::LSL => within(
                bit(Expr::bin(BinOp::Sub, Expr::constant(32), amount.clone())),
                Expr::constant(0),
            ),
            ShiftStyle::LSR => within(bit(last), Expr::constant(0)),
            ShiftStyle::ASR => within(bit(last), bit(Expr::constant(31))),
            _ => bit(Expr::bin(BinOp::And, last, Expr::constant(31))),
        };
        return Some(Expr::Select {
            cond: Cond::Eq,
            lhs: Box::new(amount.clone()),
            rhs: Box::new(Expr::constant(0)),
            then: Box::new(old),
            els: Box::new(out),
        });
    };
    let shift = match (style, *amount) {
        (_, 0) => return old,
        (ShiftStyle::LSL, 1..=32) => 32 - amount,
        (ShiftStyle::LSR, 1..=32) | (ShiftStyle::ASR, 1..=31) => amount - 1,
        (ShiftStyle::ASR, _) => 31,
        (ShiftStyle::ROR, _) => (amount - 1) & 31,
        _ => return Some(Expr::constant(0)),
    };
    Some(Expr::bin(
        BinOp::And,
        Expr::bin(BinOp::Shr, value, Expr::constant(shift)),
        Expr::constant(1),
    ))
}

fn shift_flags(value: Expr, carry: Expr, overflow: Option<Expr>) -> Flags {
    Flags::shift(low(value), carry).keeping_overflow(overflow)
}

fn shift_value(value: Expr, style: ShiftStyle, amount: Expr) -> Option<Expr> {
    let value = if style == ShiftStyle::ASR {
        Expr::SignExtend {
            value: Box::new(value),
            width: 4,
        }
    } else {
        value
    };
    match style {
        ShiftStyle::LSL | ShiftStyle::LSR | ShiftStyle::ASR => {
            let op = match style {
                ShiftStyle::LSL => BinOp::Shl,
                ShiftStyle::LSR => BinOp::Shr,
                _ => BinOp::Sar,
            };
            let beyond = if style == ShiftStyle::ASR {
                Expr::bin(BinOp::Sar, value.clone(), Expr::constant(31))
            } else {
                Expr::constant(0)
            };
            if let Expr::Const(count) = amount {
                return Some(if count >= 32 {
                    beyond
                } else {
                    Expr::bin(op, value, amount)
                });
            }
            Some(Expr::Select {
                cond: Cond::Cs,
                lhs: Box::new(amount.clone()),
                rhs: Box::new(Expr::constant(32)),
                then: Box::new(beyond),
                els: Box::new(Expr::bin(op, value, amount)),
            })
        }
        ShiftStyle::ROR => Some(super::rotate(value, amount, 32, /* right */ true)),
        ShiftStyle::RRX => None,
    }
}

impl Machine for Lifter<'_> {
    type Instruction = Step;

    fn out(&mut self) -> &mut super::Emitter {
        &mut self.out
    }
    fn branch_target(&self, instruction: &Step, _: u64) -> Option<u64> {
        match instruction {
            Step::Guard { target, .. } => Some(*target),
            Step::Execute {
                target,
                instruction,
                ..
            } if matches!(instruction.opcode, Opcode::B | Opcode::CBZ | Opcode::CBNZ) => *target,
            _ => None,
        }
    }
    fn step(&mut self, instruction: &Step, _: u64) -> bool {
        self.step_instruction(instruction)
    }

    fn origin(&self, instruction: &Step, pc: u64) -> u64 {
        match instruction {
            Step::Execute { pc, .. } => *pc,
            Step::Guard { .. } | Step::Undecodable { .. } => pc,
        }
    }

    fn enter_block(&mut self) {
        self.float_compared = false;
        self.float_control = FloatControl::Unwritten;
        self.guarded = false;
    }

    fn take_extra_blocks(&mut self) -> Vec<(Block, super::carry::Exit)> {
        std::mem::take(&mut self.extra)
    }
}

impl Lifter<'_> {
    fn step_instruction(&mut self, instruction: &Step) -> bool {
        match instruction {
            Step::Guard {
                condition,
                target,
                first,
            } => {
                if self.guarded && !first {
                    return false;
                }
                let test = self
                    .out
                    .flags
                    .pending
                    .as_ref()
                    .map_or(Test::Unknown, |flags| flags.test(*condition, Isa::Arm32));
                if let Some(branch) = test.branch(*condition, *target) {
                    self.out.stmts.push(branch);
                    return true;
                }
                false
            }
            Step::Execute {
                condition,
                guarded,
                instruction,
                additional,
                pc,
                next,
                target,
            } => {
                let additional = additional.as_ref();
                let Some(condition) = condition.filter(|_| !guarded) else {
                    self.guarded = *guarded;
                    return self.run(instruction, additional, *pc, *next, *target);
                };
                match self.out.test(condition, Isa::Arm32) {
                    Test::Never => false,
                    Test::Always => self.run(instruction, additional, *pc, *next, *target),
                    _ => self.conditional(condition, instruction, additional, *pc, *next, *target),
                }
            }
            Step::Undecodable { text } => {
                self.out.stmts.push(Stmt::unsupported(text.clone()));
                self.out.stmts.push(Stmt::trap());
                true
            }
        }
    }
}

impl Lifter<'_> {
    fn run(
        &mut self,
        instruction: &Instruction,
        additional: Option<&instruction_fallback::Instruction>,
        pc: u64,
        next: u64,
        target: Option<u64>,
    ) -> bool {
        if let Some(extra) = additional {
            extra.execute(self, pc, instruction.thumb);
            return false;
        }
        let first = self.out.stmts.len();
        // Operand failures discard every partial effect of this instruction.
        match self.execute(instruction, pc, next, target) {
            Some(ended) => ended,
            None => {
                self.out.stmts.truncate(first);
                self.out
                    .stmts
                    .push(Stmt::unsupported(format!("ARM {instruction} at 0x{pc:x}")));
                self.out.flags.pending = None;
                self.float_compared = false;
                self.out.flags.touched = true;
                false
            }
        }
    }

    /// An instruction that runs only when `condition` holds under flags the
    /// block may not decide. When it only writes registers and the flags
    /// decide the condition, each write keeps the register's value unless the
    /// condition holds. Otherwise the block ends in a branch past the
    /// instruction, which runs in a block of its own.
    fn conditional(
        &mut self,
        condition: Cond,
        instruction: &Instruction,
        additional: Option<&instruction_fallback::Instruction>,
        pc: u64,
        next: u64,
        target: Option<u64>,
    ) -> bool {
        let before = self.out.flags.pending.clone();
        let float = (self.float_compared, self.float_control);
        let touched = std::mem::take(&mut self.out.flags.touched);
        let first = self.out.stmts.len();
        self.out.conditional = true;
        let ended = self.run(instruction, additional, pc, next, target);
        self.out.conditional = false;
        let changed = self.out.flags.touched || self.out.flags.written;
        self.out.flags.touched = touched;
        if !ended
            && !changed
            && float == (self.float_compared, self.float_control)
            && let Test::Compare(cond, lhs, rhs) = self.out.test(condition, Isa::Arm32)
            && select_writes(&mut self.out.stmts[first..], cond, &lhs, &rhs)
        {
            return false;
        }
        let mut body = self.out.stmts.split_off(first);
        for stmt in &mut body {
            if !matches!(&mut stmt.kind, StmtKind::Assign { dest, .. }
                if vlk_ir::ir::is_temp(dest.index) || dest.index == super::execution::ADDRESS)
            {
                stmt.set_origin(Some(pc));
            }
        }
        if !ended {
            body.push(Stmt::branch(next));
        }
        let after = std::mem::replace(&mut self.out.flags.pending, before);
        self.out.flags.written = false;
        self.extra.push((
            Block {
                start: pc + 1,
                stmts: body,
            },
            super::carry::Exit {
                flags: after.filter(|_| changed),
                touched: changed,
            },
        ));
        let test = self.out.test(condition, Isa::Arm32).invert();
        if let Some(branch) = test.branch(condition.invert(), next) {
            self.out.stmts.push(branch);
        }
        true
    }
}

/// Rewrites the statements of an instruction that runs only when `cond`
/// holds between `lhs` and `rhs` so that it writes each register's own value
/// when it does not; false, leaving them, unless they only write registers
/// without reading memory and the condition reads none of those registers.
/// The pending flags' copies of operands the instruction overwrites move
/// first, since the flags read them whether or not it runs.
fn select_writes(stmts: &mut [Stmt], cond: Cond, lhs: &Expr, rhs: &Expr) -> bool {
    let scratch = |index: u16| {
        index == vlk_ir::ir::EXCHANGE
            || index == super::execution::ADDRESS
            || vlk_ir::ir::FLAG_OPERANDS.contains(&index)
    };
    let mut read = FxHashSet::default();
    vlk_ir::ir::visit::collect_reads(lhs, &mut read);
    vlk_ir::ir::visit::collect_reads(rhs, &mut read);
    for stmt in stmts.iter() {
        let StmtKind::Assign { dest, value, .. } = &stmt.kind else {
            return false;
        };
        let copy = vlk_ir::ir::FLAG_OPERANDS.contains(&dest.index);
        if (read.contains(&dest.index) && !copy)
            || vlk_ir::ir::visit::reads_memory(value)
            || vlk_ir::ir::visit::faults(value)
            || !(scratch(dest.index) || (!vlk_ir::ir::is_temp(dest.index) && dest.index != 13))
        {
            return false;
        }
    }
    let copies = |stmt: &Stmt| matches!(&stmt.kind, StmtKind::Assign { dest, .. } if vlk_ir::ir::FLAG_OPERANDS.contains(&dest.index));
    // A stable sort by key keeps the order within copies and within the rest.
    stmts.sort_by_key(|stmt| !copies(stmt));
    for stmt in stmts.iter_mut() {
        if let StmtKind::Assign { dest, value, .. } = &mut stmt.kind
            && !scratch(dest.index)
        {
            let written = std::mem::replace(value, Expr::constant(0));
            // Core registers hold 32-bit values, except frame addresses.
            let kept = if dest.index < 16 && !matches!(dest.index, 7 | 11) {
                32
            } else {
                dest.width
            };
            *value = Expr::Select {
                cond,
                lhs: Box::new(lhs.clone()),
                rhs: Box::new(rhs.clone()),
                then: Box::new(written),
                els: Box::new(Expr::reg(dest.index, kept)),
            };
        }
    }
    true
}

/// The text of the Advanced SIMD instruction an A32 word encodes.
#[cfg(test)]
pub(super) fn simd_instruction(word: u32) -> Option<String> {
    simd::decode(word, false).map(|instruction| instruction.to_string())
}

/// The text of the integer lane, saturating or halfword multiply
/// instruction a word encodes.
#[cfg(test)]
pub(super) fn media_instruction(word: u32, thumb: bool) -> Option<String> {
    media::decode(word, thumb).map(|instruction| instruction.to_string())
}

/// The text of the floating-point instruction an A32 word encodes.
#[cfg(test)]
pub(super) fn float_instruction(word: u32) -> Option<String> {
    float::decode(word, false).map(|instruction| instruction.to_string())
}

#[cfg(test)]
mod smt_tests;

#[cfg(test)]
mod tests;
