//! The floating-point extension: scalar arithmetic on the single (S) and
//! double (D) registers, their loads and stores, and their moves to and from
//! the general registers. D0 to D15 overlap the pairs of S registers, the even
//! one in the low half; D16 to D31 have no S aliases.
//!
//! The arithmetic rounds to nearest, keeps subnormals and propagates NaNs, as
//! the floating-point status register has it by default. Of that register
//! the condition flags and the saturation flag have register slots; reads
//! and writes of the rest are kept as machine statements. After a write in
//! the function, VCVTR rounds as the written value says, and an
//! instruction whose result the written rounding, flushing or NaN handling
//! would change is unsupported unless the value keeps the defaults.

use std::fmt;
use vlk_arch::arch::RegisterIndex;

use super::Lifter;
use super::instruction::Name;
use vlk_arch::arch::arm32::{D0, FPSCR_FLAGS, QC};
use vlk_ir::ir::{BinOp, Cond, Expr, MachineInstruction, Operation, RegRef, Rounding, Stmt};
use vlk_types::types::Precision;

use vlk_ir::ir::temporaries::{
    ARM32_COMPARE_LEFT as COMPARE_LEFT, ARM32_COMPARE_RIGHT as COMPARE_RIGHT,
    ARM32_FLOAT_STATUS as STATUS,
};
/// The status register's fields that change what floating-point
/// instructions compute: the vector length and stride, which make the
/// arithmetic and moves operate on short vectors, the rounding mode, flush
/// to zero, default NaN and the half-precision format.
const LENGTH_AND_STRIDE: u64 = 0x0037_0000;
const ROUNDING: u64 = 3 << 22;
const FLUSH: u64 = 1 << 24;
const DEFAULT_NAN: u64 = 1 << 25;
pub(super) const HALF_FORMAT: u64 = 1 << 26;

/// An S register, or a D register.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(in crate::lift) struct Register {
    number: u8,
    precision: Precision,
}

impl Register {
    /// The register a 4-bit field and its extra bit name: the extra bit is
    /// the low bit of an S register's number and the high bit of a D one's.
    fn field(word: u32, field: u32, bit: u32, precision: Precision) -> Self {
        let low = ((word >> field) & 15) as u8;
        let extra = ((word >> bit) & 1) as u8;
        let number = match precision {
            Precision::Single => low << 1 | extra,
            Precision::Double => extra << 4 | low,
        };
        Self { number, precision }
    }

    pub(super) fn bytes(self) -> u8 {
        match self.precision {
            Precision::Single => 4,
            Precision::Double => 8,
        }
    }

    fn offset(self, count: u8) -> Self {
        Self {
            number: self.number + count,
            ..self
        }
    }

    pub(super) fn read(self) -> Expr {
        match self.precision {
            Precision::Double => Expr::reg(D0 + RegisterIndex::from(self.number), 64),
            Precision::Single => {
                let pair = Expr::reg(D0 + RegisterIndex::from(self.number / 2), 64);
                super::low(if self.number & 1 == 0 {
                    pair
                } else {
                    Expr::bin(BinOp::Shr, pair, Expr::number(32))
                })
            }
        }
    }

    pub(super) fn write(self, lifter: &mut Lifter<'_>, value: Expr) {
        let (index, value) = match self.precision {
            Precision::Double => (D0 + RegisterIndex::from(self.number), value),
            Precision::Single => {
                let index = D0 + RegisterIndex::from(self.number / 2);
                let shift = u64::from(self.number & 1) * 32;
                let kept = Expr::bin(
                    BinOp::And,
                    Expr::reg(index, 64),
                    Expr::number(!(0xffff_ffff << shift)),
                );
                let changed = Expr::bin(BinOp::Shl, super::low(value), Expr::number(shift));
                (index, Expr::bin(BinOp::Or, kept, changed))
            }
        };
        lifter.out.assign(index, value);
    }
}

impl fmt::Display for Register {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.precision {
            Precision::Single => write!(f, "s{}", self.number),
            Precision::Double => write!(f, "d{}", self.number),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub(in crate::lift) enum Arithmetic {
    Add,
    Subtract,
    Multiply,
    Divide,
    /// The product, negated.
    NegatedMultiply,
    /// The product, or its negation, added to the destination or to its
    /// negation, rounded after each step.
    MultiplyAccumulate {
        negate_product: bool,
        negate_destination: bool,
    },
    /// The same rounded once.
    FusedMultiplyAccumulate {
        negate_product: bool,
        negate_destination: bool,
    },
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub(in crate::lift) enum Unary {
    Move,
    Absolute,
    Negate,
    SquareRoot,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub(in crate::lift) enum Instruction {
    Arithmetic {
        op: Arithmetic,
        d: Register,
        n: Register,
        m: Register,
    },
    Unary {
        op: Unary,
        d: Register,
        m: Register,
    },
    Immediate {
        d: Register,
        bits: u64,
    },
    /// Between single and double precision.
    Convert {
        d: Register,
        m: Register,
    },
    /// A 32-bit integer in an S register to a float.
    FromInteger {
        d: Register,
        m: Register,
        signed: bool,
    },
    /// A float to a 32-bit integer in an S register, rounded toward zero or
    /// to nearest.
    ToInteger {
        d: Register,
        m: Register,
        signed: bool,
        rounding: Rounding,
    },
    /// Between a float and a fixed-point number of `bits` bits with
    /// `fraction` of them below the point, in place: toward zero to fixed
    /// point, held at its limits, and the fixed-point number extended to the
    /// register.
    Fixed {
        d: Register,
        to_fixed: bool,
        signed: bool,
        bits: u8,
        fraction: u8,
    },
    /// The operands of a compare, against zero without `m`, kept for a
    /// later move of the flags.
    Compare {
        d: Register,
        m: Option<Register>,
        /// Whether a quiet NaN raises an exception too.
        signals: bool,
    },
    /// The flags of the last compare moved to the condition flags.
    ReadFlags,
    /// VMRS: the status register to a general register.
    ReadStatus {
        core: u8,
    },
    /// VMSR: a general register to the status register.
    WriteStatus {
        core: u8,
    },
    /// VMRS and VMSR of another system register, by its number: one that identifies the
    /// unit, turns it on, or holds an instruction that failed.
    SystemRegister {
        register: u8,
        core: u8,
        write: bool,
    },
    /// Between half precision, in the bottom or the top half of an S
    /// register, and a single or a double: the other half is kept.
    Half {
        d: Register,
        m: Register,
        top: bool,
        to_half: bool,
    },
    /// A load or store at a constant offset from a base register.
    Transfer {
        register: Register,
        base: u8,
        offset: i64,
        load: bool,
    },
    /// Consecutive registers loaded or stored from a base register upward,
    /// or downward first, with the base moved past them on writeback.
    Multiple {
        first: Register,
        count: u8,
        base: u8,
        down: bool,
        writeback: bool,
        load: bool,
        /// Whether the size counts one more word, as FLDMX and FSTMX have it.
        spare: bool,
    },
    /// An S register and a general register.
    CoreSingle {
        single: Register,
        core: u8,
        to_core: bool,
    },
    /// Two general registers and a D register, or two consecutive S
    /// registers, the first general register holding the low word.
    CorePair {
        register: Register,
        low: u8,
        high: u8,
        to_core: bool,
    },
}

/// The floating-point instruction `word` encodes; `word` is an A32
/// encoding or the two halfwords of a T32 one, which share its fields.
/// None for one that is unallocated, unpredictable or not modeled.
pub(super) fn decode(word: u32, thumb: bool) -> Option<Instruction> {
    if word >> 28 == 15 || (thumb && word >> 28 != 14) || (word >> 9) & 7 != 0b101 {
        return None;
    }
    let precision = if word & (1 << 8) == 0 {
        Precision::Single
    } else {
        Precision::Double
    };
    let core = |shift: u32| {
        let number = ((word >> shift) & 15) as u8;
        (number != 15).then_some(number)
    };
    match (word >> 24) & 15 {
        0b1110 if word & (1 << 4) == 0 => data_processing(word, precision),
        0b1110 => {
            if word & 0x0fe0_0f7f == 0x0e00_0a10 {
                return Some(Instruction::CoreSingle {
                    single: Register::field(word, 16, 7, Precision::Single),
                    core: core(12)?,
                    to_core: word & (1 << 20) != 0,
                });
            }
            if word & 0x0fff_ffff == 0x0ef1_fa10 {
                return Some(Instruction::ReadFlags);
            }
            match word & 0x0fff_0fff {
                0x0ef1_0a10 => Some(Instruction::ReadStatus { core: core(12)? }),
                0x0ee1_0a10 => Some(Instruction::WriteStatus { core: core(12)? }),
                fixed => {
                    let register = (word >> 16 & 15) as u8;
                    let write = word & 1 << 20 == 0;
                    let exists =
                        matches!(register, 0 | 8..=10) || !write && matches!(register, 5..=7);
                    if fixed & 0x0fe0_0fff != 0x0ee0_0a10 || !exists {
                        return None;
                    }
                    Some(Instruction::SystemRegister {
                        register,
                        core: core(12)?,
                        write,
                    })
                }
            }
        }
        0b1100 | 0b1101 => memory(word, precision, thumb),
        _ => None,
    }
    .or_else(|| {
        if word & 0x0fe0_00d0 != 0x0c40_0010 {
            return None;
        }
        let register = match precision {
            Precision::Single => Register::field(word, 0, 5, Precision::Single),
            Precision::Double => Register::field(word, 0, 5, Precision::Double),
        };
        let to_core = word & (1 << 20) != 0;
        let (low, high) = (core(12)?, core(16)?);
        if (to_core && low == high) || (precision == Precision::Single && register.number == 31) {
            return None;
        }
        Some(Instruction::CorePair {
            register,
            low,
            high,
            to_core,
        })
    })
}

fn memory(word: u32, precision: Precision, thumb: bool) -> Option<Instruction> {
    let d = Register::field(word, 12, 22, precision);
    let base = ((word >> 16) & 15) as u8;
    let (pre, up, writeback) = (
        word & (1 << 24) != 0,
        word & (1 << 23) != 0,
        word & (1 << 21) != 0,
    );
    let load = word & (1 << 20) != 0;
    let imm8 = (word & 255) as u8;
    if pre && !writeback {
        if base == 15 && !load {
            return None;
        }
        let offset = i64::from(imm8) * 4;
        return Some(Instruction::Transfer {
            register: d,
            base,
            offset: if up { offset } else { -offset },
            load,
        });
    }
    // Pre-indexed upward and post-indexed downward forms are unallocated;
    // the transfers between two general registers use the latter's space.
    if pre == up || (base == 15 && (writeback || thumb)) {
        return None;
    }
    let (count, spare) = match precision {
        Precision::Single => (imm8, false),
        Precision::Double => (imm8 / 2, !imm8.is_multiple_of(2)),
    };
    let registers = if spare { 16 } else { 32 };
    if count == 0
        || (precision == Precision::Double && count > 16)
        || count > u8::saturating_sub(registers, d.number)
    {
        return None;
    }
    Some(Instruction::Multiple {
        first: d,
        count,
        base,
        down: pre,
        writeback,
        load,
        spare,
    })
}

fn data_processing(word: u32, precision: Precision) -> Option<Instruction> {
    let d = Register::field(word, 12, 22, precision);
    let n = Register::field(word, 16, 7, precision);
    let m = Register::field(word, 0, 5, precision);
    let op = word & (1 << 6) != 0;
    let arithmetic = |op| Some(Instruction::Arithmetic { op, d, n, m });
    let accumulate = |negate_product, negate_destination| Arithmetic::MultiplyAccumulate {
        negate_product,
        negate_destination,
    };
    let fused = |negate_product, negate_destination| Arithmetic::FusedMultiplyAccumulate {
        negate_product,
        negate_destination,
    };
    match ((word >> 21) & 4) | ((word >> 20) & 3) {
        0b000 => arithmetic(accumulate(op, false)),
        0b001 => arithmetic(accumulate(op, true)),
        0b010 if op => arithmetic(Arithmetic::NegatedMultiply),
        0b010 => arithmetic(Arithmetic::Multiply),
        0b011 if op => arithmetic(Arithmetic::Subtract),
        0b011 => arithmetic(Arithmetic::Add),
        0b100 if !op => arithmetic(Arithmetic::Divide),
        0b101 => arithmetic(fused(op, true)),
        0b110 => arithmetic(fused(op, false)),
        // Bits 7 and 5 of VMOV (immediate) must be zero.
        0b111 if !op => (word & 0xa0 == 0).then(|| Instruction::Immediate {
            d,
            bits: expand_immediate((((word >> 12) & 0xf0) | (word & 15)) as u8, precision),
        }),
        0b111 => other(word, precision, d, m),
        _ => None,
    }
}

/// The instructions with one source, told apart by the second operand
/// field and the bit that would otherwise negate.
fn other(word: u32, precision: Precision, d: Register, m: Register) -> Option<Instruction> {
    let opc2 = (word >> 16) & 15;
    let high = word & (1 << 7) != 0;
    let unary = |op| Some(Instruction::Unary { op, d, m });
    let single = |field, bit| Register::field(word, field, bit, Precision::Single);
    match opc2 {
        0b0000 => unary(if high { Unary::Absolute } else { Unary::Move }),
        0b0001 => unary(if high {
            Unary::SquareRoot
        } else {
            Unary::Negate
        }),
        0b0010 | 0b0011 => {
            let to_half = opc2 & 1 != 0;
            Some(Instruction::Half {
                d: if to_half { single(12, 22) } else { d },
                m: if to_half { m } else { single(0, 5) },
                top: high,
                to_half,
            })
        }
        0b0100 => Some(Instruction::Compare {
            d,
            m: Some(m),
            signals: high,
        }),
        0b0101 if word & 0x2f == 0 => Some(Instruction::Compare {
            d,
            m: None,
            signals: high,
        }),
        0b0111 if high => Some(Instruction::Convert {
            d: Register::field(
                word,
                12,
                22,
                match precision {
                    Precision::Single => Precision::Double,
                    Precision::Double => Precision::Single,
                },
            ),
            m,
        }),
        0b1000 => Some(Instruction::FromInteger {
            d,
            m: single(0, 5),
            signed: high,
        }),
        0b1010 | 0b1011 | 0b1110 | 0b1111 => {
            let bits: u8 = if high { 32 } else { 16 };
            let unused = (((word & 15) << 1) | ((word >> 5) & 1)) as u8;
            (unused <= bits).then(|| Instruction::Fixed {
                d,
                to_fixed: opc2 & 4 != 0,
                signed: opc2 & 1 == 0,
                bits,
                fraction: bits - unused,
            })
        }
        0b1100 | 0b1101 => Some(Instruction::ToInteger {
            d: single(12, 22),
            m,
            signed: opc2 & 1 != 0,
            rounding: if high {
                Rounding::TowardZero
            } else {
                Rounding::NearestEven
            },
        }),
        _ => None,
    }
}

/// The float an 8-bit immediate gives: its sign, three bits of exponent
/// and four of fraction, the exponent's top bit inverted and its second
/// repeated to fill the format.
pub(super) fn expand_immediate(imm8: u8, precision: Precision) -> u64 {
    let imm8 = u64::from(imm8);
    let (sign, b, rest) = (imm8 >> 7, (imm8 >> 6) & 1, imm8 & 0x3f);
    let (exponent_repeat, fraction_bits) = match precision {
        Precision::Single => (5, 19),
        Precision::Double => (8, 48),
    };
    let exponent_high = ((b ^ 1) << exponent_repeat) | (b * ((1 << exponent_repeat) - 1));
    (sign << (precision.bits() - 1))
        | (exponent_high << (6 + fraction_bits))
        | (rest << fraction_bits)
}

fn apply(op: Operation, args: Vec<Expr>) -> Expr {
    Expr::apply(op, args)
}

fn negate(precision: Precision, value: Expr) -> Expr {
    apply(Operation::FloatNegate(precision), vec![value])
}

/// The status register read into STATUS and its flags into their slots.
fn read_status() -> [Stmt; 3] {
    let flags = |index, value| Stmt::assign(RegRef { index, width: 64 }, value);
    let status = || Expr::reg(STATUS, 32);
    [
        Stmt::machine(
            MachineInstruction::ArmFloatStatus { write: false },
            Vec::new(),
            vec![RegRef {
                index: STATUS,
                width: 64,
            }],
        ),
        flags(
            FPSCR_FLAGS,
            Expr::bin(BinOp::And, status(), Expr::number(0xf000_0000)),
        ),
        flags(
            QC,
            Expr::bin(
                BinOp::And,
                Expr::bin(BinOp::Shr, status(), Expr::number(27)),
                Expr::number(1),
            ),
        ),
    ]
}

/// Gives the flag slots the status register's values on entry, read from
/// it, when the function reads a slot, so that what is read is what the
/// register held rather than an unknown entry value. An entry that is also
/// a branch target keeps the slots as they are.
pub(super) fn status_on_entry(blocks: &mut [vlk_ir::ir::Block]) {
    let observed = blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
        let (writes, reads) = vlk_ir::ir::visit::statement_registers(stmt);
        [FPSCR_FLAGS, QC]
            .iter()
            .any(|slot| reads.contains(slot) && !writes.contains(slot))
    });
    let reentered = vlk_ir::ir::cfg::Cfg::normal(blocks)
        .successors
        .iter()
        .any(|next| next.contains(&0));
    if !observed || reentered {
        return;
    }
    if let Some(entry) = blocks.first_mut() {
        entry.stmts.splice(0..0, read_status());
    }
}

/// Where a statement that writes one half of a double register takes it from.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Half {
    /// The same half of another double register.
    Of(RegisterIndex),
    Core(RegisterIndex),
}

/// Moves a double at once where two instructions move its halves, as code for a unit without
/// arithmetic on doubles does. Two singles that lie side by side move the same way, so one of
/// the registers has to be used whole elsewhere: one that calls keep, or the one that takes
/// two words from the general registers.
pub(super) fn join_moves(blocks: &mut [vlk_ir::ir::Block]) {
    let whole = used_whole(blocks);
    for stmts in blocks.iter_mut().map(|block| &mut block.stmts) {
        let mut moved = Vec::new();
        for first in 0..stmts.len() {
            let Some((to, high, from)) = half_moved(&stmts[first]) else {
                continue;
            };
            let Some(second) = (first + 1..stmts.len()).find(|position| {
                let stmt = &stmts[*position];
                let (writes, reads) = vlk_ir::ir::visit::statement_registers(stmt);
                let source = match from {
                    Half::Of(register) | Half::Core(register) => register,
                };
                writes.contains(&to)
                    || writes.contains(&source)
                    || reads.contains(&to)
                    || stmt.call().is_some()
            }) else {
                continue;
            };
            let Some((_, _, other)) = half_moved(&stmts[second])
                .filter(|(other, upper, _)| (*other, *upper) == (to, !high))
            else {
                continue;
            };
            let value = match (from, other) {
                (Half::Of(from), Half::Of(other))
                    if from == other
                        && [from, to]
                            .iter()
                            .any(|register| *register >= D0 + 8 && whole.contains(register)) =>
                {
                    Expr::reg(from, 64)
                }
                (Half::Core(from), Half::Core(other)) if whole.contains(&to) => {
                    let (low, high) = if high { (other, from) } else { (from, other) };
                    let high = Expr::bin(BinOp::Shl, Expr::reg(high, 32), Expr::number(32));
                    Expr::bin(BinOp::Or, Expr::reg(low, 32), high)
                }
                _ => continue,
            };
            stmts[second].kind = Stmt::assign(
                RegRef {
                    index: to,
                    width: 64,
                },
                value,
            )
            .kind;
            moved.push(first);
        }
        for position in moved.into_iter().rev() {
            stmts.remove(position);
        }
    }
}

/// The half of a double register that `stmt` sets to a word of another register: the register,
/// whether the upper one, and from where.
fn half_moved(stmt: &Stmt) -> Option<(RegisterIndex, bool, Half)> {
    let vlk_ir::ir::StmtKind::Assign { dest, value } = &stmt.kind else {
        return None;
    };
    let (kept, word) = super::partial_write(value, dest.index)?;
    let (upper, word) = match (kept, word) {
        (
            0xffff_ffff,
            Expr::Bin {
                op: BinOp::Shl,
                lhs,
                rhs,
                ..
            },
        ) if rhs.known_bits() == Some(32) => (true, lhs.as_ref()),
        (0xffff_ffff_0000_0000, word) => (false, word),
        _ => return None,
    };
    let from = match vlk_ir::ir::visit::low_word(word) {
        Expr::Reg { index, .. } if *index < 16 => Half::Core(*index),
        Expr::Reg { index, .. } if !upper => Half::Of(*index),
        Expr::Bin {
            op: BinOp::Shr,
            lhs,
            rhs,
            ..
        } if upper && rhs.known_bits() == Some(32) => match lhs.as_ref() {
            Expr::Reg { index, width: 64 } => Half::Of(*index),
            _ => return None,
        },
        _ => return None,
    };
    let doubles = D0..D0 + 32;
    let between = match from {
        Half::Of(from) => doubles.contains(&from) && from != dest.index,
        Half::Core(_) => true,
    };
    (doubles.contains(&dest.index) && between).then_some((dest.index, upper, from))
}

/// The double registers that an instruction reads or writes whole.
fn used_whole(blocks: &[vlk_ir::ir::Block]) -> rustc_hash::FxHashSet<RegisterIndex> {
    fn read(expr: &Expr, whole: &mut rustc_hash::FxHashSet<RegisterIndex>) {
        match expr {
            Expr::Reg { index, width: 64 } => {
                whole.insert(*index);
            }
            Expr::Bin {
                op: BinOp::And | BinOp::Shr,
                lhs,
                rhs,
                ..
            } if matches!(lhs.as_ref(), Expr::Reg { .. }) && rhs.known_bits().is_some() => {}
            _ => {
                for child in vlk_ir::ir::visit::children(expr) {
                    read(child, whole);
                }
            }
        }
    }
    let mut whole = rustc_hash::FxHashSet::default();
    for stmt in blocks.iter().flat_map(|block| &block.stmts) {
        for operand in stmt.operands() {
            read(operand, &mut whole);
        }
        if let vlk_ir::ir::StmtKind::Assign { dest, value } = &stmt.kind
            && super::partial_write(value, dest.index).is_none()
        {
            whole.insert(dest.index);
        }
    }
    // An instruction that moves a double to two general registers reads each half.
    for block in blocks {
        for pair in block.stmts.windows(2) {
            let [low, high] = [&pair[0], &pair[1]].map(|stmt| match &stmt.kind {
                vlk_ir::ir::StmtKind::Assign { dest, value } if dest.index < 16 => Some(value),
                _ => None,
            });
            if let (Some(low), Some(high)) = (low, high)
                && pair[0].at.is_some()
                && pair[0].at == pair[1].at
                && let Expr::Reg { index, .. } = vlk_ir::ir::visit::low_word(low)
                && let Expr::Bin {
                    op: BinOp::Shr,
                    lhs,
                    ..
                } = vlk_ir::ir::visit::low_word(high)
                && matches!(lhs.as_ref(), Expr::Reg { index: of, .. } if of == index)
            {
                whole.insert(*index);
            }
        }
    }
    whole
}

/// The bytes that `count` registers from `first` up take in memory, and the word that is
/// `spare`.
pub(super) fn transferred(first: Register, count: u8, spare: bool) -> i64 {
    i64::from(count) * i64::from(first.bytes()) + if spare { 4 } else { 0 }
}

impl Instruction {
    /// The general registers the instruction writes, each a bit.
    pub(super) fn written(&self) -> u16 {
        match *self {
            Self::ReadStatus { core }
            | Self::SystemRegister {
                core, write: false, ..
            }
            | Self::CoreSingle {
                core,
                to_core: true,
                ..
            } => 1 << core,
            Self::CorePair {
                low,
                high,
                to_core: true,
                ..
            } => 1 << low | 1 << high,
            Self::Multiple {
                base,
                writeback: true,
                ..
            } => 1 << base,
            _ => 0,
        }
    }

    /// The register that addresses the memory the instruction accesses.
    pub(super) fn base(&self) -> Option<u8> {
        match *self {
            Self::Transfer { base, .. } | Self::Multiple { base, .. } => Some(base),
            _ => None,
        }
    }

    /// The status register's fields whose values other than the defaults
    /// change the result, as the manual's pseudocode reads them. The lifted
    /// operations round to nearest without flushing, keep NaN operands'
    /// payloads and act on single registers, so these are lifted only with
    /// those fields at their defaults, but for VCVTR, which takes the
    /// rounding mode from the status register.
    fn mode_fields(&self) -> u64 {
        let rounds = |p: Precision, bits: u8| {
            let digits = match p {
                Precision::Single => 24,
                Precision::Double => 53,
            };
            if bits > digits { ROUNDING } else { 0 }
        };
        match *self {
            Self::Arithmetic { .. }
            | Self::Unary {
                op: Unary::SquareRoot,
                ..
            } => LENGTH_AND_STRIDE | ROUNDING | FLUSH | DEFAULT_NAN,
            Self::Unary { .. } | Self::Immediate { .. } => LENGTH_AND_STRIDE,
            Self::Convert { d, .. } => match d.precision {
                Precision::Single => ROUNDING | FLUSH | DEFAULT_NAN,
                Precision::Double => FLUSH | DEFAULT_NAN,
            },
            Self::FromInteger { d, .. } => rounds(d.precision, 32),
            Self::ToInteger {
                rounding: Rounding::TowardZero,
                ..
            } => 0,
            Self::ToInteger { .. } | Self::Compare { .. } => FLUSH,
            Self::Fixed {
                d,
                to_fixed: false,
                bits,
                ..
            } => rounds(d.precision, bits),
            Self::Half { to_half: true, .. } => HALF_FORMAT | ROUNDING | FLUSH | DEFAULT_NAN,
            Self::Half { to_half: false, .. } => HALF_FORMAT | DEFAULT_NAN,
            Self::Fixed { .. }
            | Self::ReadFlags
            | Self::ReadStatus { .. }
            | Self::WriteStatus { .. }
            | Self::SystemRegister { .. }
            | Self::Transfer { .. }
            | Self::Multiple { .. }
            | Self::CoreSingle { .. }
            | Self::CorePair { .. } => 0,
        }
    }

    pub(super) fn execute(self, lifter: &mut Lifter<'_>, pc: u64, thumb: bool) {
        let control = lifter.out.control;
        let unrounded = control.rounding.is_none()
            && matches!(
                self,
                Self::ToInteger {
                    rounding: Rounding::NearestEven,
                    ..
                }
            );
        if unrounded || !control.clear(self.mode_fields()) {
            lifter.out.stmts.push(Stmt::unsupported(format!(
                "ARM {self} after a write of the floating-point status register's vector length, rounding, flushing or NaN handling, which the lifted operations do not follow"
            )));
            return;
        }
        match self {
            Self::Arithmetic { op, d, n, m } => {
                let p = d.precision;
                let (a, b) = (n.read(), m.read());
                let value = match op {
                    Arithmetic::Add => apply(Operation::FloatAdd(p), vec![a, b]),
                    Arithmetic::Subtract => apply(Operation::FloatSub(p), vec![a, b]),
                    Arithmetic::Multiply => apply(Operation::FloatMul(p), vec![a, b]),
                    Arithmetic::Divide => apply(Operation::FloatDiv(p), vec![a, b]),
                    Arithmetic::NegatedMultiply => {
                        negate(p, apply(Operation::FloatMul(p), vec![a, b]))
                    }
                    Arithmetic::MultiplyAccumulate {
                        negate_product,
                        negate_destination,
                    } => {
                        let product = apply(Operation::FloatMul(p), vec![a, b]);
                        let product = if negate_product {
                            negate(p, product)
                        } else {
                            product
                        };
                        let addend = if negate_destination {
                            negate(p, d.read())
                        } else {
                            d.read()
                        };
                        apply(Operation::FloatAdd(p), vec![addend, product])
                    }
                    Arithmetic::FusedMultiplyAccumulate {
                        negate_product,
                        negate_destination,
                    } => {
                        let a = if negate_product { negate(p, a) } else { a };
                        let addend = if negate_destination {
                            negate(p, d.read())
                        } else {
                            d.read()
                        };
                        apply(Operation::FloatMulAdd(p), vec![a, b, addend])
                    }
                };
                d.write(lifter, value);
            }
            Self::Unary { op, d, m } => {
                let p = d.precision;
                let value = match op {
                    Unary::Move => m.read(),
                    Unary::Absolute => apply(Operation::FloatAbs(p), vec![m.read()]),
                    Unary::Negate => negate(p, m.read()),
                    Unary::SquareRoot => apply(Operation::FloatSqrt(p), vec![m.read()]),
                };
                d.write(lifter, value);
            }
            Self::Immediate { d, bits } => d.write(lifter, Expr::number(bits)),
            Self::Convert { d, m } => d.write(
                lifter,
                apply(
                    Operation::FloatConvert {
                        from: m.precision,
                        to: d.precision,
                    },
                    vec![m.read()],
                ),
            ),
            Self::FromInteger { d, m, signed } => d.write(
                lifter,
                apply(
                    Operation::IntToFloat {
                        signed,
                        bits: 32,
                        to: d.precision,
                    },
                    vec![m.read()],
                ),
            ),
            Self::ToInteger {
                d,
                m,
                signed,
                rounding,
            } => {
                let rounding = match (rounding, control.rounding) {
                    (Rounding::NearestEven, Some(current)) => current,
                    _ => rounding,
                };
                d.write(
                    lifter,
                    apply(
                        Operation::FloatToInt {
                            signed,
                            bits: 32,
                            from: m.precision,
                            invalid: vlk_ir::ir::Unrepresentable::saturating(
                                vlk_ir::ir::Limit::Zero,
                            ),
                            rounding,
                        },
                        vec![m.read()],
                    ),
                );
            }
            Self::Fixed {
                d,
                to_fixed,
                signed,
                bits,
                fraction,
            } => {
                let p = d.precision;
                // Scaling by a power of two is exact here.
                let scale = |exponent: i32| {
                    Expr::number(match p {
                        Precision::Single => u64::from(2f32.powi(exponent).to_bits()),
                        Precision::Double => 2f64.powi(exponent).to_bits(),
                    })
                };
                let width = bits / 8;
                let value = if to_fixed {
                    let integer = apply(
                        Operation::FloatToInt {
                            signed,
                            bits,
                            from: p,
                            invalid: vlk_ir::ir::Unrepresentable::saturating(
                                vlk_ir::ir::Limit::Zero,
                            ),
                            rounding: Rounding::TowardZero,
                        },
                        vec![apply(
                            Operation::FloatMul(p),
                            vec![d.read(), scale(fraction.into())],
                        )],
                    );
                    if signed {
                        Expr::SignExtend {
                            value: Box::new(integer),
                            width,
                        }
                    } else {
                        integer
                    }
                } else {
                    let low =
                        Expr::bin(BinOp::And, d.read(), Expr::number(u64::MAX >> (64 - bits)));
                    let integer = if signed {
                        Expr::SignExtend {
                            value: Box::new(low),
                            width,
                        }
                    } else {
                        low
                    };
                    apply(
                        Operation::FloatMul(p),
                        vec![
                            apply(
                                Operation::IntToFloat {
                                    signed,
                                    bits: 64,
                                    to: p,
                                },
                                vec![integer],
                            ),
                            scale(-i32::from(fraction)),
                        ],
                    )
                };
                d.write(lifter, value);
            }
            Self::Compare { d, m, .. } => {
                lifter.float_compared = true;
                let right = m.map_or(Expr::number(0), Register::read);
                for (index, value) in [(COMPARE_LEFT, d.read()), (COMPARE_RIGHT, right)] {
                    // Singles widen exactly, so every compare is of doubles.
                    let value = match d.precision {
                        Precision::Single => apply(
                            Operation::FloatConvert {
                                from: Precision::Single,
                                to: Precision::Double,
                            },
                            vec![value],
                        ),
                        Precision::Double => value,
                    };
                    lifter.out.assign(index, value);
                }
                // N, Z, C and V: 1000 for less, 0110 for equal, 0010 for
                // greater and 0011 for unordered.
                let (left, right) = (Expr::reg(COMPARE_LEFT, 64), Expr::reg(COMPARE_RIGHT, 64));
                let holds = |op: fn(Precision) -> Operation, then: u64, els: Expr| {
                    Expr::select(
                        Cond::Ne,
                        64,
                        apply(op(Precision::Double), vec![left.clone(), right.clone()]),
                        Expr::number(0),
                        Expr::number(then),
                        els,
                    )
                };
                let flags = holds(
                    Operation::FloatUnordered,
                    0x3000_0000,
                    holds(
                        Operation::FloatEqual,
                        0x6000_0000,
                        holds(Operation::FloatLess, 0x8000_0000, Expr::number(0x2000_0000)),
                    ),
                );
                lifter.out.assign(FPSCR_FLAGS, flags);
            }
            Self::ReadFlags if lifter.float_compared => {
                lifter.set_flags(super::Flags::float_compare(
                    Expr::reg(COMPARE_LEFT, 64),
                    Expr::reg(COMPARE_RIGHT, 64),
                    Precision::Double,
                ));
            }
            Self::ReadFlags => {
                let flags = Expr::bin(
                    BinOp::And,
                    Expr::reg(FPSCR_FLAGS, 32),
                    Expr::number(0xf000_0000),
                );
                lifter.set_flags(crate::lift::flags::Flags::of_status(&flags));
            }
            Self::Transfer {
                register,
                base,
                offset,
                load: true,
            } => {
                let value = lifter.load(
                    lifter.located(base, offset, pc, thumb),
                    register.bytes(),
                    false,
                );
                register.write(lifter, value);
            }
            Self::Transfer {
                register,
                base,
                offset,
                load: false,
            } => {
                let addr = lifter.located(base, offset, pc, thumb);
                lifter.out.store(addr, register.read(), register.bytes());
            }
            Self::Multiple {
                first,
                count,
                base,
                down,
                writeback,
                load: loading,
                spare,
            } => {
                let bytes = transferred(first, count, spare);
                let start = if down { -bytes } else { 0 };
                if loading {
                    for index in 0..count {
                        let addr = lifter.located(
                            base,
                            start + i64::from(index) * i64::from(first.bytes()),
                            pc,
                            thumb,
                        );
                        let value = lifter.load(addr, first.bytes(), false);
                        first.offset(index).write(lifter, value);
                    }
                } else {
                    for index in 0..count {
                        let addr = lifter.located(
                            base,
                            start + i64::from(index) * i64::from(first.bytes()),
                            pc,
                            thumb,
                        );
                        let value = first.offset(index).read();
                        lifter.out.store(addr, value, first.bytes());
                    }
                }
                if writeback {
                    let moved = lifter.located(base, if down { -bytes } else { bytes }, pc, thumb);
                    lifter.assign(base, moved);
                }
            }
            Self::ReadStatus { core } => {
                let output = RegRef {
                    index: STATUS,
                    width: 64,
                };
                lifter
                    .out
                    .preserve(super::super::Write::Register(STATUS, None));
                lifter.out.stmts.push(Stmt::machine(
                    MachineInstruction::ArmFloatStatus { write: false },
                    Vec::new(),
                    vec![output],
                ));
                let masked =
                    |index, mask| Expr::bin(BinOp::And, Expr::reg(index, 32), Expr::number(mask));
                let value = Expr::bin(
                    BinOp::Or,
                    Expr::bin(
                        BinOp::Or,
                        masked(STATUS, 0x07ff_ffff),
                        masked(FPSCR_FLAGS, 0xf000_0000),
                    ),
                    Expr::bin(BinOp::Shl, masked(QC, 1), Expr::number(27)),
                );
                lifter.assign(core, value);
            }
            Self::SystemRegister {
                register,
                core,
                write,
            } => {
                let instruction = MachineInstruction::ArmFloatSystem { register, write };
                let mut inputs = Vec::new();
                let mut outputs = Vec::new();
                if write {
                    inputs.push(Expr::reg(RegisterIndex::from(core), 32));
                } else {
                    lifter
                        .out
                        .preserve(super::super::Write::Register(STATUS, None));
                    outputs.push(RegRef {
                        index: STATUS,
                        width: 64,
                    });
                }
                lifter
                    .out
                    .stmts
                    .push(Stmt::machine(instruction, inputs, outputs));
                if !write {
                    lifter.assign(core, Expr::reg(STATUS, 32));
                }
            }
            Self::WriteStatus { core } => {
                let value = Expr::reg(RegisterIndex::from(core), 32);
                lifter.out.stmts.push(Stmt::machine(
                    MachineInstruction::ArmFloatStatus { write: true },
                    vec![value.clone()],
                    Vec::new(),
                ));
                lifter.out.assign(
                    FPSCR_FLAGS,
                    Expr::bin(BinOp::And, value.clone(), Expr::number(0xf000_0000)),
                );
                lifter.out.assign(
                    QC,
                    Expr::bin(
                        BinOp::And,
                        Expr::bin(BinOp::Shr, value, Expr::number(27)),
                        Expr::number(1),
                    ),
                );
                lifter.float_compared = false;
            }
            Self::Half {
                d,
                m,
                top,
                to_half: false,
            } => {
                let half = Expr::bin(
                    BinOp::And,
                    Expr::bin(BinOp::Shr, m.read(), Expr::number(if top { 16 } else { 0 })),
                    Expr::number(0xffff),
                );
                d.write(
                    lifter,
                    apply(
                        Operation::HalfToFloat {
                            to: d.precision,
                            quiet: true,
                        },
                        vec![half],
                    ),
                );
            }
            Self::Half {
                d,
                m,
                top,
                to_half: true,
            } => {
                let half = apply(Operation::FloatToHalf(m.precision), vec![m.read()]);
                let (kept, shift) = if top { (0xffff, 16) } else { (0xffff_0000, 0) };
                d.write(
                    lifter,
                    Expr::bin(
                        BinOp::Or,
                        Expr::bin(BinOp::And, d.read(), Expr::number(kept)),
                        Expr::bin(BinOp::Shl, half, Expr::number(shift)),
                    ),
                );
            }
            Self::CoreSingle {
                single,
                core,
                to_core: true,
            } => lifter.assign(core, single.read()),
            Self::CoreSingle {
                single,
                core,
                to_core: false,
            } => single.write(lifter, Expr::reg(RegisterIndex::from(core), 32)),
            Self::CorePair {
                register,
                low,
                high,
                to_core: true,
            } => {
                let (first, second) = match register.precision {
                    Precision::Double => (
                        super::low(register.read()),
                        Expr::bin(BinOp::Shr, register.read(), Expr::number(32)),
                    ),
                    Precision::Single => (register.read(), register.offset(1).read()),
                };
                lifter.assign(low, first);
                // The upper half needs no mask, which would make it a read of one single.
                lifter.out.assign(RegisterIndex::from(high), second);
            }
            Self::CorePair {
                register,
                low,
                high,
                to_core: false,
            } => {
                let (low, high) = (
                    Expr::reg(RegisterIndex::from(low), 32),
                    Expr::reg(RegisterIndex::from(high), 32),
                );
                match register.precision {
                    Precision::Double => register.write(
                        lifter,
                        Expr::bin(
                            BinOp::Or,
                            super::low(low),
                            Expr::bin(BinOp::Shl, high, Expr::number(32)),
                        ),
                    ),
                    Precision::Single => {
                        register.write(lifter, low);
                        register.offset(1).write(lifter, high);
                    }
                }
            }
        }
    }
}

impl fmt::Display for Instruction {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let suffix = |register: &Register| match register.precision {
            Precision::Single => "f32",
            Precision::Double => "f64",
        };
        match self {
            Self::Arithmetic { op, d, n, m } => {
                let name = match op {
                    Arithmetic::Add => "vadd",
                    Arithmetic::Subtract => "vsub",
                    Arithmetic::Multiply => "vmul",
                    Arithmetic::Divide => "vdiv",
                    Arithmetic::NegatedMultiply => "vnmul",
                    Arithmetic::MultiplyAccumulate {
                        negate_product,
                        negate_destination,
                    } => match (negate_product, negate_destination) {
                        (false, false) => "vmla",
                        (true, false) => "vmls",
                        (true, true) => "vnmla",
                        (false, true) => "vnmls",
                    },
                    Arithmetic::FusedMultiplyAccumulate {
                        negate_product,
                        negate_destination,
                    } => match (negate_product, negate_destination) {
                        (false, false) => "vfma",
                        (true, false) => "vfms",
                        (true, true) => "vfnma",
                        (false, true) => "vfnms",
                    },
                };
                write!(f, "{name}.{} {d}, {n}, {m}", suffix(d))
            }
            Self::Unary { op, d, m } => {
                let name = match op {
                    Unary::Move => "vmov",
                    Unary::Absolute => "vabs",
                    Unary::Negate => "vneg",
                    Unary::SquareRoot => "vsqrt",
                };
                write!(f, "{name}.{} {d}, {m}", suffix(d))
            }
            Self::Immediate { d, bits } => {
                let value = match d.precision {
                    Precision::Single => f64::from(f32::from_bits(*bits as u32)),
                    Precision::Double => f64::from_bits(*bits),
                };
                write!(f, "vmov.{} {d}, #{value:?}", suffix(d))
            }
            Self::Convert { d, m } => write!(f, "vcvt.{}.{} {d}, {m}", suffix(d), suffix(m)),
            Self::Fixed {
                d,
                to_fixed,
                signed,
                bits,
                fraction,
            } => {
                let fixed = format!("{}{bits}", if *signed { "s" } else { "u" });
                let (to, from) = if *to_fixed {
                    (fixed, suffix(d).to_string())
                } else {
                    (suffix(d).to_string(), fixed)
                };
                write!(f, "vcvt.{to}.{from} {d}, {d}, #{fraction}")
            }
            Self::FromInteger { d, m, signed } => write!(
                f,
                "vcvt.{}.{}32 {d}, {m}",
                suffix(d),
                if *signed { "s" } else { "u" }
            ),
            Self::ToInteger {
                d,
                m,
                signed,
                rounding,
            } => write!(
                f,
                "vcvt{}.{}32.{} {d}, {m}",
                if matches!(rounding, Rounding::TowardZero) {
                    ""
                } else {
                    "r"
                },
                if *signed { "s" } else { "u" },
                suffix(m)
            ),
            Self::Compare { d, m, signals } => {
                let name = if *signals { "vcmpe" } else { "vcmp" };
                write!(f, "{name}.{} {d}, ", suffix(d))?;
                match m {
                    Some(m) => write!(f, "{m}"),
                    None => write!(f, "#0"),
                }
            }
            Self::ReadFlags => write!(f, "vmrs APSR_nzcv, fpscr"),
            Self::ReadStatus { core } => write!(f, "vmrs {core}, fpscr", core = Name(*core)),
            Self::WriteStatus { core } => write!(f, "vmsr fpscr, {core}", core = Name(*core)),
            Self::SystemRegister {
                register,
                core,
                write,
            } => {
                let (name, core) = (vlk_ir::ir::arm32::float_register(*register), Name(*core));
                if *write {
                    write!(f, "vmsr {name}, {core}")
                } else {
                    write!(f, "vmrs {core}, {name}")
                }
            }
            Self::Half { d, m, top, to_half } => {
                let (to, from) = if *to_half {
                    ("f16".to_owned(), suffix(m))
                } else {
                    (suffix(d).to_owned(), "f16")
                };
                write!(
                    f,
                    "vcvt{}.{to}.{from} {d}, {m}",
                    if *top { 't' } else { 'b' }
                )
            }
            Self::Transfer {
                register,
                base,
                offset,
                load,
            } => {
                let name = if *load { "vldr" } else { "vstr" };
                write!(f, "{name} {register}, [{}", Name(*base))?;
                if *offset != 0 {
                    write!(f, ", #{offset}")?;
                }
                write!(f, "]")
            }
            Self::Multiple {
                first,
                count,
                base,
                down,
                writeback,
                load,
                spare,
            } => {
                let list = (0..*count)
                    .map(|index| first.offset(index).to_string())
                    .collect::<Vec<_>>()
                    .join(", ");
                if *base == 13 && *writeback && *down != *load && !*spare {
                    let name = if *load { "vpop" } else { "vpush" };
                    return write!(f, "{name} {{{list}}}");
                }
                write!(
                    f,
                    "{}{}{}{} {}{}, {{{list}}}",
                    if *spare { "f" } else { "v" },
                    if *load { "ldm" } else { "stm" },
                    if *down { "db" } else { "ia" },
                    if *spare { "x" } else { "" },
                    Name(*base),
                    if *writeback { "!" } else { "" },
                )
            }
            Self::CoreSingle {
                single,
                core,
                to_core,
            } => {
                if *to_core {
                    write!(f, "vmov {core}, {single}", core = Name(*core))
                } else {
                    write!(f, "vmov {single}, {core}", core = Name(*core))
                }
            }
            Self::CorePair {
                register,
                low,
                high,
                to_core,
            } => {
                let registers = match register.precision {
                    Precision::Double => register.to_string(),
                    Precision::Single => format!("{register}, {}", register.offset(1)),
                };
                if *to_core {
                    write!(
                        f,
                        "vmov {low}, {high}, {registers}",
                        low = Name(*low),
                        high = Name(*high)
                    )
                } else {
                    write!(
                        f,
                        "vmov {registers}, {low}, {high}",
                        low = Name(*low),
                        high = Name(*high)
                    )
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_transfer_past_the_last_register_does_not_decode() {
        // vldmia r0, {s31} and one of 241 registers from s31.
        assert!(decode(0xecd0_fa01, false).is_some());
        assert_eq!(decode(0xecd0_faf1, false), None);
    }

    #[test]
    fn immediates_expand_as_the_manual_gives() {
        // 2.0, 0.5, -1.0, 31.0, 0.125
        for (imm8, single, double) in [
            (0x00u8, 2.0f32, 2.0f64),
            (0x60, 0.5, 0.5),
            (0xf0, -1.0, -1.0),
            (0x3f, 31.0, 31.0),
            (0x40, 0.125, 0.125),
        ] {
            assert_eq!(
                expand_immediate(imm8, Precision::Single),
                u64::from(single.to_bits()),
                "{imm8:#x}"
            );
            assert_eq!(
                expand_immediate(imm8, Precision::Double),
                double.to_bits(),
                "{imm8:#x}"
            );
        }
        for imm8 in 0..=255u8 {
            let single = f32::from_bits(expand_immediate(imm8, Precision::Single) as u32);
            let double = f64::from_bits(expand_immediate(imm8, Precision::Double));
            assert_eq!(f64::from(single), double, "{imm8:#x}");
        }
    }
}
