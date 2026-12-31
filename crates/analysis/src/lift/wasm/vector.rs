//! The instructions on vectors. A vector is two registers of 64 bits, the lower lanes in the
//! first, which has the number of its local or stack slot; the other lies `UPPER` past it.

use super::super::lanes::{
    absolute, compared_floats, complement, doubling_multiply_high, floats, held_narrow, high_word,
    looked_up, negated, neighbours_added, on_lanes, permuted, replicate, selected, shifted_lanes,
    widened, words,
};
use super::super::registers::low;
use super::decode::Instruction;
use super::opcodes::{Relation, Row};
use super::{Lifter, choose};
use vlk_arch::arch::RegisterIndex;
use vlk_arch::arch::wasm::UPPER;
use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::{
    BinOp, Cond, Expr, LaneOp, Limit, Operation, RegRef, Rounding, Stmt, Unrepresentable,
};
use vlk_loader::loader::wasm::ValType;
use vlk_types::types::Precision;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Half {
    Low,
    High,
}

/// What an instruction makes of the vectors A, B and C it takes. A number is the width of a
/// lane.
#[derive(Debug, Clone, Copy)]
pub enum Vector {
    Load,
    /// Half a vector of lanes, each extended to twice its width.
    LoadExtended {
        bits: u8,
        signed: bool,
    },
    LoadSplat(u8),
    /// The lowest lane alone, the others zero.
    LoadZero(u8),
    LoadLane(u8),
    Store,
    StoreLane(u8),
    Constant,
    /// The bytes of A and then B that the instruction numbers.
    Shuffle,
    /// The bytes of A that those of B number, or zero past the last.
    Swizzle,
    Splat(u8),
    Extract {
        bits: u8,
        signed: bool,
    },
    Replace(u8),
    Lanes(LaneOp, u8),
    /// On B and A.
    Swapped(LaneOp, u8),
    Different(u8),
    CompareFloats(Relation, Precision),
    Not,
    Whole(BinOp),
    AndNot,
    /// The bits of A where C has ones and those of B where it has zeros.
    Select,
    AnyTrue,
    AllTrue(u8),
    /// The top bit of each lane.
    BitMask(u8),
    /// By a count that wraps at the width of the lane.
    Shift(LaneOp, u8),
    Absolute(u8),
    Negate(u8),
    CountOnes,
    /// The signed lanes of A and then B at half their width, held at its limits.
    Narrow {
        from: u8,
        unsigned: bool,
    },
    /// The lanes of a half at twice their width, and the whole products of two such halves.
    Extend(Half, u8, bool),
    MultiplyLong(Half, u8, bool),
    AddPairs {
        to: u8,
        signed: bool,
    },
    /// The product of two fractions of 16 bits, rounded and held.
    MultiplyHighRounded,
    /// The sums of two neighbouring products each.
    Dot,
    Float(fn(Precision) -> Operation, Precision),
    Round(Rounding, Precision),
    Extreme {
        larger: bool,
        of: Precision,
    },
    /// B where it is smaller or `larger` than A, else A.
    Chosen {
        larger: bool,
        of: Precision,
    },
    /// The integers of 32 bits; those of doubles are the lower ones, with zeros above.
    ToInteger {
        signed: bool,
        from: Precision,
    },
    ToFloat {
        signed: bool,
        to: Precision,
    },
    /// The doubles as the lower singles, with zeros above, and back.
    Demote,
    Promote,
    /// One of several results, which the engine chooses.
    Relaxed,
}

impl Vector {
    /// Whether the first operand is an address in memory.
    pub fn accesses(self) -> bool {
        matches!(
            self,
            Self::Load
                | Self::LoadExtended { .. }
                | Self::LoadSplat(_)
                | Self::LoadZero(_)
                | Self::LoadLane(_)
                | Self::Store
                | Self::StoreLane(_)
        )
    }
}

/// The registers of a value of `ty` whose first one is `index`.
pub(super) fn parts(index: RegisterIndex, ty: ValType) -> impl Iterator<Item = RegRef> {
    let upper = (ty == ValType::V128).then_some(RegRef {
        index: index + UPPER,
        width: 64,
    });
    let width = ty.bits().min(64);
    [RegRef { index, width }].into_iter().chain(upper)
}

/// The transfer registers that values of `types` take, each with the number of its value and
/// how far past the value's first register the part it carries lies.
pub(super) fn transfers(types: &[ValType]) -> impl Iterator<Item = (RegRef, u32, RegisterIndex)> {
    let parts = (0..)
        .zip(types)
        .flat_map(|(position, ty)| parts(0, *ty).map(move |part| (position, part)));
    (0..).zip(parts).map(|(index, (position, part))| {
        let width = part.width;
        (RegRef { index, width }, position, part.index)
    })
}

/// Both halves of a vector, the lower first.
type Halves = (Expr, Expr);

fn both(a: Halves, b: Halves, f: impl Fn(Expr, Expr) -> Expr) -> Halves {
    (f(a.0, b.0), f(a.1, b.1))
}

fn each(a: Halves, f: impl Fn(Expr) -> Expr) -> Halves {
    (f(a.0), f(a.1))
}

fn half_of(half: Half, a: Halves) -> Expr {
    match half {
        Half::Low => a.0,
        Half::High => a.1,
    }
}

fn zero() -> Expr {
    Expr::number(0)
}

fn load(address: Expr, width: u8) -> Expr {
    Expr::Load {
        addr: Box::new(address),
        width,
        signed: false,
    }
}

/// `half` with the lane of `bits` at bit `place` replaced by the low bits of `value`.
fn replaced(half: Expr, bits: u8, place: u64, value: Expr) -> Expr {
    if bits == 64 {
        return value;
    }
    let lane = mask(bits.into());
    let value = Expr::bin(BinOp::And, value, Expr::number(lane));
    Expr::bin(
        BinOp::Or,
        Expr::bin(BinOp::And, half, Expr::number(!(lane << place))),
        Expr::bin(BinOp::Shl, value, Expr::number(place)),
    )
}

/// The half that has lane `lane` of `bits`, and the bit the lane begins at there.
fn placed(lane: u32, bits: u8) -> (Half, u64) {
    let at = u64::from(lane) * u64::from(bits);
    let half = if at < 64 { Half::Low } else { Half::High };
    (half, at % 64)
}

fn with_lane(vector: Halves, bits: u8, lane: u32, value: Expr) -> Halves {
    let (low, high) = vector;
    match placed(lane, bits) {
        (Half::Low, place) => (replaced(low, bits, place, value), high),
        (Half::High, place) => (low, replaced(high, bits, place, value)),
    }
}

fn lane_of(vector: Halves, bits: u8, lane: u32) -> Expr {
    let (half, place) = placed(lane, bits);
    Expr::bin(BinOp::Shr, half_of(half, vector), Expr::number(place))
}

impl Lifter<'_> {
    pub(super) fn vector_at(&self, height: u32) -> Halves {
        let slot = self.slot(height);
        (Expr::reg(slot, 64), Expr::reg(slot + UPPER, 64))
    }

    /// Sets both halves of the vector at `height`, each computed from the registers as they
    /// were before. The slot at `spare` holds nothing.
    pub(super) fn set_vector(&mut self, height: u32, (low, high): Halves, spare: u32) {
        let slot = self.slot(height);
        let reads = |value: &Expr, register: RegisterIndex| {
            let mut read = rustc_hash::FxHashSet::default();
            vlk_ir::ir::visit::collect_reads(value, &mut read);
            read.contains(&register)
        };
        if !reads(&high, slot) {
            self.assign(slot, 64, low);
            self.assign(slot + UPPER, 64, high);
        } else if !reads(&low, slot + UPPER) {
            self.assign(slot + UPPER, 64, high);
            self.assign(slot, 64, low);
        } else {
            self.set(spare, 64, low);
            self.assign(slot + UPPER, 64, high);
            self.assign(slot, 64, self.read(spare, 64));
        }
    }

    pub(super) fn vector(
        &mut self,
        of: Vector,
        row: &Row,
        immediates: &[u32],
        instruction: &Instruction<'_>,
    ) {
        use Vector as V;
        let first = instruction.height - row.takes.len() as u32;
        let number =
            |position: usize| self.read(first + position as u32, row.takes[position].bits());
        let (a, b) = (self.vector_at(first), self.vector_at(first + 1));
        let address = |further: u32| {
            let offset = u64::from(immediates[0]) + u64::from(further);
            self.address(first, instruction, offset)
        };
        let result = match of {
            V::Load => (load(address(0), 8), load(address(8), 8)),
            V::LoadExtended { bits, signed } => {
                let half = load(address(0), 8);
                self.set(first, 64, half);
                widened(self.read(first, 64), bits, signed)
            }
            V::LoadSplat(bits) => {
                let value = replicate(load(address(0), bits / 8), bits);
                self.set(first, 64, value);
                self.assign(self.slot(first) + UPPER, 64, self.read(first, 64));
                return;
            }
            V::LoadZero(bits) => (load(address(0), bits / 8), zero()),
            V::LoadLane(bits) => {
                let value = load(address(0), bits / 8);
                self.set(first, 64, value);
                with_lane(b, bits, immediates[1], self.read(first, 64))
            }
            V::Store => {
                let halves = [(address(0), b.0), (address(8), b.1)];
                let stores = halves.map(|(address, half)| Stmt::store(address, half, 8));
                self.out.stmts.extend(stores);
                return;
            }
            V::StoreLane(bits) => {
                let store = Stmt::store(address(0), lane_of(b, bits, immediates[1]), bits / 8);
                self.out.stmts.push(store);
                return;
            }
            V::Extract { bits, signed } => {
                let result = row.gives.map_or(0, ValType::bits);
                let lane = lane_of(a, bits, immediates[0]);
                let value = if signed {
                    Expr::SignExtend {
                        value: Box::new(lane),
                        width: bits / 8,
                    }
                } else if bits == 64 {
                    lane
                } else {
                    Expr::bin(BinOp::And, lane, Expr::number(mask(bits.into())))
                };
                self.set(first, result, value);
                return;
            }
            V::AnyTrue => {
                let any = Expr::bin(BinOp::Or, a.0, a.1);
                self.set(first, 32, Expr::holds(Cond::Ne, 64, any, zero()));
                return;
            }
            V::AllTrue(bits) => {
                let (low, high) = each(a, |half| on_lanes(LaneOp::Equal, bits, half, zero()));
                let some = Expr::bin(BinOp::Or, low, high);
                self.set(first, 32, Expr::holds(Cond::Eq, 64, some, zero()));
                return;
            }
            V::BitMask(bits) => {
                let (low, high) =
                    each(a, |half| Expr::apply(Operation::SignBits(bits), vec![half]));
                let high = Expr::bin(BinOp::Shl, high, Expr::number(64 / u64::from(bits)));
                self.set(first, 32, Expr::bin(BinOp::Or, low, high));
                return;
            }
            V::Constant => {
                let half = |at: usize| {
                    let words = [immediates[at], immediates[at + 1]].map(u64::from);
                    Expr::number(words[0] | words[1] << 32)
                };
                (half(0), half(2))
            }
            V::Splat(bits) => {
                let value = replicate(number(0), bits);
                (value.clone(), value)
            }
            V::Replace(bits) => with_lane(a, bits, immediates[0], number(1)),
            V::Shift(op, bits) => {
                let count = Expr::number(u64::from(bits) - 1);
                let count = Expr::bin(BinOp::And, number(1), count);
                each(a, |half| shifted_lanes(op, bits, half, count.clone()))
            }
            V::Select => {
                let c = self.vector_at(first + 2);
                (selected(c.0, a.0, b.0), selected(c.1, a.1, b.1))
            }
            V::Relaxed => unreachable!("{} has no one result", row.name),
            _ => computed(of, immediates, a, b),
        };
        self.set_vector(first, result, instruction.height);
    }
}

/// What depends on A and B alone.
fn computed(of: Vector, immediates: &[u32], a: Halves, b: Halves) -> Halves {
    use Vector as V;
    let single = |p| p == Precision::Single;
    match of {
        V::Lanes(op, bits) => both(a, b, |a, b| on_lanes(op, bits, a, b)),
        V::Swapped(op, bits) => both(a, b, |a, b| on_lanes(op, bits, b, a)),
        V::Different(bits) => both(a, b, |a, b| complement(on_lanes(LaneOp::Equal, bits, a, b))),
        V::CompareFloats(relation, p) => both(a, b, |a, b| match relation {
            Relation::Equal => compared_floats(p, Operation::FloatEqual(p), a, b),
            Relation::Unequal => complement(compared_floats(p, Operation::FloatEqual(p), a, b)),
            Relation::Less => compared_floats(p, Operation::FloatLess(p), a, b),
            Relation::Greater => compared_floats(p, Operation::FloatLess(p), b, a),
            Relation::LessEqual => compared_floats(p, Operation::FloatLessEqual(p), a, b),
            Relation::GreaterEqual => compared_floats(p, Operation::FloatLessEqual(p), b, a),
        }),
        V::Not => each(a, complement),
        V::Whole(op) => both(a, b, |a, b| Expr::bin(op, a, b)),
        V::AndNot => both(a, b, |a, b| Expr::bin(BinOp::And, a, complement(b))),
        V::Shuffle => {
            let tables = [a.0, a.1, b.0, b.1];
            let half = |from: usize| {
                let bytes = std::array::from_fn(|byte| immediates[from + byte] as u8);
                permuted(&tables, Expr::number(u64::from_le_bytes(bytes)))
            };
            (half(0), half(8))
        }
        V::Swizzle => each(b, |numbers| {
            looked_up(numbers, zero(), [a.0.clone(), a.1.clone()])
        }),
        V::Absolute(bits) => each(a, |half| absolute(LaneOp::Sub, bits, half)),
        V::Negate(64) => each(a, |half| Expr::bin(BinOp::Sub, zero(), half)),
        V::Negate(bits) => each(a, |half| negated(LaneOp::Sub, bits, half)),
        V::CountOnes => each(a, |half| on_lanes(LaneOp::PopCount, 8, half, zero())),
        V::Narrow { from, unsigned } => (
            held_narrow(a, from, (true, unsigned)),
            held_narrow(b, from, (true, unsigned)),
        ),
        V::Extend(half, bits, signed) => widened(half_of(half, a), bits, signed),
        V::MultiplyLong(half, bits, signed) => {
            let wide = |vector| widened(half_of(half, vector), bits, signed);
            both(wide(a), wide(b), |a, b| {
                on_lanes(LaneOp::Mul, 2 * bits, a, b)
            })
        }
        V::AddPairs { to, signed } => each(a, |half| neighbours_added(to, half, signed)),
        V::MultiplyHighRounded => both(a, b, |a, b| doubling_multiply_high(16, a, b, true).0),
        V::Dot => both(a, b, |a, b| {
            Expr::apply(Operation::MultiplyAddPairs, vec![a, b])
        }),
        V::Float(op, p) if op(p).arity() == Some(1) => each(a, |half| {
            floats(single(p), &[half], |args| Expr::apply(op(p), args))
        }),
        V::Float(op, p) => both(a, b, |a, b| {
            floats(single(p), &[a, b], |args| Expr::apply(op(p), args))
        }),
        V::Round(rounding, p) => each(a, |half| {
            floats(single(p), &[half], |args| {
                Expr::apply(Operation::FloatRound(p, rounding), args)
            })
        }),
        V::Extreme { larger, of: p } => {
            let op = Operation::FloatExtreme {
                precision: p,
                larger,
                numbers: false,
            };
            both(a, b, |a, b| {
                floats(single(p), &[a, b], |args| Expr::apply(op, args))
            })
        }
        V::Chosen { larger, of: p } => both(a, b, |a, b| {
            floats(single(p), &[a, b], |args| {
                let (a, b) = (args[0].clone(), args[1].clone());
                let sides = if larger { [&a, &b] } else { [&b, &a] };
                let test = Expr::apply(Operation::FloatLess(p), sides.map(Expr::clone).to_vec());
                choose(test, b, a)
            })
        }),
        V::ToInteger { signed, from } => {
            let op = Operation::FloatToInt {
                signed,
                bits: 32,
                from,
                invalid: Unrepresentable::saturating(Limit::Zero),
                rounding: Rounding::TowardZero,
            };
            let convert = |args| Expr::apply(op, args);
            if single(from) {
                each(a, |half| floats(true, &[half], convert))
            } else {
                (words(convert(vec![a.1]), convert(vec![a.0])), zero())
            }
        }
        V::ToFloat { signed, to } => {
            let op = Operation::IntToFloat {
                signed,
                bits: 32,
                to,
            };
            let convert = |args| Expr::apply(op, args);
            if single(to) {
                each(a, |half| floats(true, &[half], convert))
            } else {
                (
                    convert(vec![low(a.0.clone())]),
                    convert(vec![high_word(a.0)]),
                )
            }
        }
        V::Demote => {
            let op = Operation::FloatConvert {
                from: Precision::Double,
                to: Precision::Single,
            };
            let convert = |half| Expr::apply(op, vec![half]);
            (words(convert(a.1), convert(a.0)), zero())
        }
        V::Promote => {
            let op = Operation::FloatConvert {
                from: Precision::Single,
                to: Precision::Double,
            };
            let convert = |half| Expr::apply(op, vec![half]);
            (convert(low(a.0.clone())), convert(high_word(a.0)))
        }
        _ => unreachable!("{of:?} of two vectors"),
    }
}
