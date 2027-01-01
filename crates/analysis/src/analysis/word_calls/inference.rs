use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;

use vlk_base::target::Isa;
use vlk_ir::ir::visit::reads_register;
use vlk_ir::ir::{BinOp, Call, Cond, Expr, MachineAccess, Select, Stmt, StmtKind};
use vlk_program::program::pairs32::Declaration;
use vlk_program::program::{Program, Summary};
use vlk_types::types::{CType, Convention, Precision};

use crate::analysis::lifted::lift_unpaired;

pub(super) fn types(program: &Program, address: u64) -> Option<(Vec<CType>, CType)> {
    let Declaration { params, ret, .. } = declaration(program, address, 2)?;
    ret.map(|ret| (params, ret))
}

pub(crate) fn parameters(program: &Program, address: u64) -> Option<Vec<CType>> {
    declaration(program, address, 2).map(|declaration| declaration.params)
}

pub(crate) fn declaration(program: &Program, address: u64, depth: u8) -> Option<Declaration> {
    let image = program.image();
    if !vlk_arch::arch::register_pairs(image.isa) || image.go_code(address) {
        return None;
    }
    let function = image.functions.get(&address)?;
    if function.is_import_stub() {
        let (params, ret) = crate::analysis::import_arguments::declared_by_calls(program, address)?;
        return Some(Declaration {
            params,
            ret,
            homogeneous: None,
            list: false,
        });
    }
    let size = function.size?;
    // An incomplete or unsupported declaration does not authorize a different scalar ABI.
    if vlk_loader::loader::dwarf::function_types(image, address).is_some() {
        return None;
    }
    if size > 0x20000 || !crate::lift::convention_of(program, address).splits_wide_arguments() {
        return None;
    }
    program
        .facts()
        .word_pairs
        .types
        .get_or((address, size, depth), || {
            infer(program, address, size, depth)
        })
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Value {
    inputs: u64,
    word: Option<u32>,
    wide_words: Option<u32>,
    products: u64,
    high_products: u64,
    left_shifts: u64,
    right_shifts: u64,
    count_inputs: u64,
    shift: Option<u64>,
    constant: Option<u64>,
    frame: Option<i64>,
    known: bool,
    known_bits: u64,
    boolean: bool,
    carry: bool,
    /// The parameter words a carry compares.
    carry_words: u64,
    high: bool,
    narrow: bool,
    /// The sum or product this is the low word of, one id each.
    low_of: Option<u32>,
    /// The product, or the sum of one and more, whose 64 bits this holds.
    product: Option<u32>,
    /// The sum whose carry out this is.
    carry_of: Option<u32>,
    /// The sum or product whose high word this is.
    high_of: Option<u32>,
    /// Where a word loaded from a constant address or through an argument word or a
    /// computed value was: that word or value, or zero, and the offset from it.
    place: Option<(Base, i64)>,
    /// The number of the low word this is, where it is computed from
    /// argument words and constants.
    number: Option<u32>,
    /// The word this is, the same for every copy of it.
    held: Option<Operand>,
    /// The word whose sign fills this one.
    sign_of: Option<Operand>,
    /// The word this holds moved down, and so shares the sign of.
    sign_as: Option<Operand>,
    /// The word this holds moved up by that many bits, and the one it holds moved down: the
    /// same for a word turned around.
    raised: Option<(Operand, u32)>,
    lowered: Option<(Operand, u32)>,
    /// The call whose 64-bit result this is a word of, and whether it is the
    /// high one.
    call: Option<(u32, bool)>,
    /// The bitwise operation this is the result of.
    bitwise: Option<u32>,
}

/// A word a sum is made of: a constant, an argument word, or one written
/// later.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Operand {
    Zero,
    Constant(u32),
    Word(u32),
    Written(u32),
}

impl Operand {
    fn of(expr: &Expr, state: &State) -> Option<Self> {
        match word_of(expr) {
            Expr::Const(0, _) => Some(Self::Zero),
            Expr::Const(value, _) => Some(Self::Constant(*value as u32)),
            Expr::Reg { index, .. } => state.registers.get(index)?.held,
            _ => None,
        }
    }
}

/// The sum or difference of two words, or a word's negation.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Sum {
    op: BinOp,
    lhs: Operand,
    rhs: Operand,
}

impl Sum {
    /// The sum or difference whose carry out `carry` computes from its
    /// operands alone: `a + b` carries where `a > ~b`, and `a - b` borrows
    /// where `a < b`.
    fn carried_by(carry: &Expr, state: &State) -> Option<Self> {
        let Select {
            cond,
            lhs,
            rhs,
            then,
            els,
            ..
        } = word_of(carry).as_select()?;
        if (then, els) != (&Expr::number(1), &Expr::number(0)) {
            return None;
        }
        let (op, rhs) = match (cond, rhs) {
            (
                Cond::Hi,
                Expr::Bin {
                    op: BinOp::Xor,
                    lhs: value,
                    rhs: ones,
                    ..
                },
            ) if **ones == Expr::number(0xffff_ffff) => (BinOp::Add, value.as_ref()),
            (Cond::Hi, Expr::Const(value, _)) => {
                let constant = Expr::number(!value & 0xffff_ffff);
                return Self::of(BinOp::Add, lhs, &constant, state);
            }
            // Nothing but zero is below one.
            (Cond::Eq, Expr::Const(0, _)) => {
                return Self::of(BinOp::Sub, lhs, &Expr::number(1), state);
            }
            (Cond::Cs | Cond::Cc, rhs) => (BinOp::Sub, rhs),
            _ => return None,
        };
        Self::of(op, lhs, rhs, state)
    }

    /// What `lhs op rhs` computes, unless it adds zero or takes it away.
    fn of(op: BinOp, lhs: &Expr, rhs: &Expr, state: &State) -> Option<Self> {
        let sum = Self {
            op,
            lhs: Operand::of(lhs, state)?,
            rhs: Operand::of(rhs, state)?,
        };
        (matches!(op, BinOp::Add | BinOp::Sub)
            && sum.rhs != Operand::Zero
            && (op == BinOp::Sub || sum.lhs != Operand::Zero))
            .then_some(sum)
    }

    /// The word and the constant this adds to it.
    fn added(&self) -> Option<(Operand, u32)> {
        match (self.op, self.lhs, self.rhs) {
            (BinOp::Add, word, Operand::Constant(value))
            | (BinOp::Add, Operand::Constant(value), word) => Some((word, value)),
            (BinOp::Sub, word, Operand::Constant(value)) => Some((word, value.wrapping_neg())),
            _ => None,
        }
    }

    /// Whether `other` is this, whichever way round it adds.
    fn is(&self, other: &Self) -> bool {
        self == other
            || self.added().is_some() && self.added() == other.added()
            || self.op == BinOp::Add
                && other.op == BinOp::Add
                && (self.lhs, self.rhs) == (other.rhs, other.lhs)
    }

    /// The other word of this sum of `word` and one more.
    fn without(&self, word: Operand) -> Option<Operand> {
        match self {
            Self {
                op: BinOp::Add,
                lhs,
                rhs,
            } if *lhs == word => Some(*rhs),
            Self {
                op: BinOp::Add,
                lhs,
                rhs,
            } if *rhs == word => Some(*lhs),
            _ => None,
        }
    }
}

/// What an address is an offset from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Base {
    Zero,
    Word(u32),
    Value(u32),
    Number(u32),
}

/// What a value number stands for: values computed alike from the same
/// words have the same number.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Computed {
    Word(u32),
    Constant(u64),
    /// What a statement wrote, by the id [`Evidence::name`] gave it.
    Written(u32),
    Operation(BinOp, u32, u32),
}

impl Value {
    fn constant(value: u64) -> Self {
        Self {
            constant: Some(value),
            known: true,
            boolean: value <= 1,
            ..Self::default()
        }
    }

    fn input(index: u32) -> Self {
        Self {
            inputs: 1u64 << index,
            word: Some(index),
            known: true,
            ..Self::default()
        }
    }

    fn bits(self) -> u64 {
        if self.known {
            u64::MAX
        } else {
            self.known_bits
        }
    }

    /// Whether `high` holds nothing but the sign of this word.
    fn extended_by(&self, high: &Self) -> bool {
        high.sign_of.is_some() && [self.held, self.sign_as].contains(&high.sign_of)
    }

    fn merge(self, other: Self) -> Self {
        Self {
            inputs: self.inputs | other.inputs,
            products: self.products | other.products,
            high_products: self.high_products | other.high_products,
            left_shifts: self.left_shifts | other.left_shifts,
            right_shifts: self.right_shifts | other.right_shifts,
            count_inputs: self.count_inputs | other.count_inputs,
            shift: self.shift.filter(|shift| Some(*shift) == other.shift),
            word: self.word.filter(|word| Some(*word) == other.word),
            wide_words: self
                .wide_words
                .filter(|word| Some(*word) == other.wide_words),
            constant: self.constant.filter(|value| Some(*value) == other.constant),
            frame: self.frame.filter(|value| Some(*value) == other.frame),
            known: self.known && other.known,
            known_bits: self.bits() & other.bits(),
            boolean: self.boolean && other.boolean,
            carry: self.carry && other.carry,
            carry_words: self.carry_words & other.carry_words,
            high: self.high && other.high,
            narrow: self.narrow && other.narrow,
            low_of: self.low_of.filter(|id| Some(*id) == other.low_of),
            product: self.product.filter(|id| Some(*id) == other.product),
            carry_of: self.carry_of.filter(|id| Some(*id) == other.carry_of),
            high_of: self.high_of.filter(|id| Some(*id) == other.high_of),
            place: self.place.filter(|place| Some(*place) == other.place),
            number: self.number.filter(|number| Some(*number) == other.number),
            held: self.held.filter(|held| Some(*held) == other.held),
            sign_of: self.sign_of.filter(|word| Some(*word) == other.sign_of),
            sign_as: self.sign_as.filter(|word| Some(*word) == other.sign_as),
            raised: self.raised.filter(|word| Some(*word) == other.raised),
            lowered: self.lowered.filter(|word| Some(*word) == other.lowered),
            call: self.call.filter(|call| Some(*call) == other.call),
            bitwise: self.bitwise.filter(|id| Some(*id) == other.bitwise),
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct State {
    registers: FxHashMap<RegisterIndex, Value>,
    stack: FxHashMap<i64, Value>,
    expressions: Vec<(RegisterIndex, Expr)>,
    /// The sums and differences computed since the last call, or whose carry
    /// out was, with their ids.
    sums: Vec<(Sum, u32)>,
    unknown_stack: bool,
    /// The single registers s0 to s15 written so far, one bit each.
    floats_written: u16,
    results: Results,
    /// The registers that hold on some path the argument word they brought, one bit each.
    arrived: u64,
    /// What the branches taken since the last store or call compared.
    conditions: Vec<Condition>,
}

/// What the singles s0 to s7 hold, one bit each, where a result would be.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Results {
    /// Those that the function wrote or a call it made returned since its last other call,
    /// or that hold what its caller passed.
    written: u8,
    /// Of those, the halves of double registers written whole.
    whole: u8,
    /// Of those, the ones nothing read since.
    unread: u8,
    /// Whether r0 was written after s0 and nothing read it since.
    core: bool,
    /// Those that hold on some path what the caller passed there.
    passed: u8,
    /// Those the function or a call it made gave a value on some path.
    made: u8,
    /// Whether they are what a call left that nothing tells the result of.
    unknown: bool,
}

impl Results {
    /// What a function finds: its float parameters, which it may return as they are.
    fn entered() -> Self {
        Self {
            written: u8::MAX,
            whole: u8::MAX,
            passed: u8::MAX,
            ..Self::default()
        }
    }

    /// Without what the caller passed but in the registers of parameters, `singles` alone
    /// and `doubles` as halves of a double register.
    fn of_parameters(self, singles: u8, doubles: u8) -> Self {
        Self {
            written: self.written & (!self.passed | singles | doubles),
            whole: self.whole & (!self.passed | doubles),
            ..self
        }
    }

    fn meet(self, other: Self) -> Self {
        // What is not known tells nothing beside what the other path leaves.
        if self.unknown || other.unknown {
            return if self.unknown { other } else { self };
        }
        Self {
            unknown: false,
            passed: self.passed | other.passed,
            made: self.made | other.made,
            written: self.written & other.written,
            whole: self.whole & other.whole,
            unread: self.unread | other.unread,
            core: self.core || other.core,
        }
    }

    fn read(&mut self, (singles, doubles): (u16, u16)) {
        self.unread &= !((singles | doubles) as u8);
    }

    /// After a write of the singles `written` of s0 to s15, a double
    /// register's two at once.
    fn write(&mut self, written: u16) {
        let written = written as u8;
        let pairs = written & (written >> 1) & 0x55;
        let whole = pairs | pairs << 1;
        self.written |= written;
        self.unread |= written;
        self.passed &= !written;
        self.made |= written;
        self.whole = (self.whole & !written) | whole;
        if written & 1 != 0 {
            self.core = false;
            self.unknown = false;
        }
    }

    /// After a write of r0.
    fn write_core(&mut self) {
        self.core = true;
        self.unknown = false;
    }

    /// After a call that returns `count` floats or doubles in VFP
    /// registers, or none.
    fn returned(precision: Option<Precision>, count: u8) -> Self {
        let Some(precision) = precision else {
            return Self {
                core: true,
                ..Self::default()
            };
        };
        let singles = if precision == Precision::Double {
            count * 2
        } else {
            count
        };
        let written = ((1u16 << singles.min(8)) - 1) as u8;
        Self {
            written,
            whole: if precision == Precision::Double {
                written
            } else {
                0
            },
            unread: written,
            core: false,
            passed: 0,
            made: written,
            unknown: false,
        }
    }

    /// After a call that nothing tells the result of.
    fn left_unknown() -> Self {
        Self {
            unknown: true,
            ..Self::returned(None, 0)
        }
    }
}

impl State {
    /// The state on the edge from block `index`, at whose end it is, to block
    /// `next`; none where an earlier branch on the same values excludes it.
    fn along(&self, blocks: &[vlk_ir::ir::Block], index: usize, next: usize) -> Option<Self> {
        let mut state = self.clone();
        if let Some(Stmt {
            kind:
                StmtKind::Brif {
                    cond,
                    lhs,
                    rhs,
                    target,
                    ..
                },
            ..
        }) = blocks[index].stmts.last()
            && blocks
                .get(index + 1)
                .is_none_or(|block| block.start != *target)
        {
            let taken = blocks[next].start == *target;
            let lhs = vlk_ir::ir::visit::substitute_values(lhs.clone(), &self.expressions);
            let rhs = vlk_ir::ir::visit::substitute_values(rhs.clone(), &self.expressions);
            let excluded = self.conditions.iter().any(|condition| {
                condition.lhs == lhs
                    && condition.rhs == rhs
                    && ((*cond == condition.cond && taken != condition.taken)
                        || (*cond == condition.cond.invert() && taken == condition.taken))
            });
            if excluded {
                return None;
            }
            let condition = Condition {
                cond: *cond,
                lhs,
                rhs,
                taken,
            };
            if !state.conditions.contains(&condition) {
                state.conditions.push(condition);
            }
        }
        Some(state)
    }

    /// After a store through an address that may point into the frame. The slots may still
    /// hold the argument words they got.
    fn forget_stack(&mut self) {
        self.unknown_stack = true;
        for value in self.stack.values_mut() {
            *value = Value {
                inputs: value.inputs,
                ..Value::default()
            };
        }
    }

    /// Writes the low `width` bytes of `value` to the stack at `offset`.
    fn store(&mut self, offset: i64, value: Value, width: u8) -> Option<()> {
        let end = offset.checked_add(i64::from(width))?;
        if matches!(width, 4 | 8) {
            // A word that begins inside the stored bytes or reaches into them
            // no longer holds what it did.
            for (at, held) in &mut self.stack {
                if *at < end && offset < at.saturating_add(4) {
                    *held = Value::default();
                }
            }
            for (word, at) in (0..).zip((offset..end).step_by(4)) {
                let value = match value.wide_words.filter(|_| width == 8) {
                    Some(first) => Value::input(first + word),
                    None => value,
                };
                self.stack.insert(at, value);
            }
            return Some(());
        }
        for byte in 0..width {
            let address = offset + i64::from(byte);
            let slot = address & !3;
            let stored = self.stack.get(&slot).copied().unwrap_or_default();
            let shift = (address & 3) as u32 * 8;
            let known = value
                .bits()
                .checked_shr(u32::from(byte) * 8)
                .unwrap_or_default()
                & 0xff;
            let known_bits = (stored.bits() & !(0xff << shift)) | (known << shift);
            self.stack.insert(
                slot,
                Value {
                    inputs: stored.inputs | value.inputs,
                    known: known_bits & 0xffff_ffff == 0xffff_ffff,
                    known_bits,
                    ..Value::default()
                },
            );
        }
        Some(())
    }

    /// Whether the words of the frame from `start` on hold the argument words up to `last`,
    /// each in its place.
    fn saves_to(&self, start: i64, last: u32) -> bool {
        let word = |at: i64| self.stack.get(&at).and_then(|value| value.word);
        word(start).is_some_and(|first| {
            first <= last
                && (first..=last)
                    .zip((start..).step_by(4))
                    .all(|(number, at)| word(at) == Some(number))
        })
    }

    fn invalidate_call_registers(&mut self, convention: vlk_types::types::Convention) {
        for register in convention.clobbered() {
            self.registers.remove(&register);
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Condition {
    cond: Cond,
    lhs: Expr,
    rhs: Expr,
    taken: bool,
}

/// What the calls and the returns of the function show.
#[derive(Default)]
struct Observed {
    /// Whether the result of some call is unknown.
    partial: bool,
    /// The calls whose arguments are known.
    counted: FxHashSet<u64>,
    narrow_call: bool,
    /// The low and the high result word at each return.
    returns: Vec<(Value, Value)>,
    /// Whether each return leaves in the result registers the two words of
    /// one 64-bit value.
    paired: Vec<bool>,
    /// Whether the function wrote the first and the second result register before each return.
    written: Vec<[bool; 2]>,
    /// The words from the first of these on that go as they are to a callee that declares
    /// a float there.
    handed: Vec<(u32, Precision)>,
    /// Whether the function keeps the address of the argument registers it saved, up to the
    /// last one, which is how a list of further arguments starts.
    list: bool,
    /// The argument words still in their registers at the calls of functions whose parameters
    /// are not known, one bit for each.
    kept: Vec<(u64, u64)>,
}

/// The ids of values that two paths meet as, apart from those of sums and
/// products, which count the statements.
const JOINED: u32 = 1 << 31;

struct Evidence {
    /// The address of the function.
    function: u64,
    isa: Isa,
    convention: Convention,
    float_abi: vlk_base::target::FloatAbi,
    high_first: bool,
    used: u64,
    /// The words in r0 at a return, which may be no result.
    returned: u64,
    /// The words that calls of known arguments take.
    passed: u64,
    reads: u64,
    /// The words that something is computed from, not only copied.
    computed: u64,
    pairs: u64,
    parameter_pairs: u64,
    /// The pairs a carry from one word into the next proves.
    carry_pairs: u64,
    /// The last id given to a sum or a product. Each statement counts from its
    /// own number, so that it gives the same ids each time.
    values: u32,
    /// The number of each computed value whose low 32 bits its operands'
    /// low 32 bits give.
    numbers: FxHashMap<Computed, u32>,
    /// The ids of the sums and differences of which only the carry out was
    /// computed so far.
    carried: FxHashSet<u32>,
    /// The ids of the products.
    products: FxHashSet<u32>,
    /// The products by their value numbers.
    numbered: FxHashMap<u32, u32>,
    /// The operands of the bitwise operations computed.
    bitwise: FxHashMap<u32, (BinOp, Value, Value)>,
    /// Where the VFP variant of the ARM standard passes floats in float
    /// registers.
    floats: Option<Floats>,
    /// The words where a float starts, outside that variant.
    stack_floats: std::collections::BTreeMap<u32, Precision>,
}

#[derive(Default)]
struct Floats {
    /// The single registers s0 to s15 read before written, alone and as
    /// halves of a double register.
    singles: u16,
    doubles: u16,
    /// The arguments on the stack the code loads into float registers.
    stack: std::collections::BTreeMap<i64, Precision>,
    /// What s0 to s7 hold at each return.
    returns: Vec<Results>,
    /// The argument words in r0 at a return that wrote it after s0, which are read only where
    /// no float is the result.
    beside: u64,
}

impl Floats {
    /// Whether the code takes any argument as a float.
    fn any(&self) -> bool {
        self.singles | self.doubles != 0 || !self.stack.is_empty()
    }

    fn read(&mut self, (singles, doubles): (u16, u16), state: &State) {
        self.singles |= singles & !state.floats_written;
        self.doubles |= doubles & !state.floats_written;
    }

    fn results(&self) -> Vec<Results> {
        let (singles, doubles) = (self.singles as u8, self.doubles as u8);
        let returns = self.returns.iter();
        returns
            .map(|results| results.of_parameters(singles, doubles))
            .collect()
    }
}

impl Evidence {
    /// Makes the words `found` floats, if the convention passes floats there.
    fn take_floats(
        &mut self,
        found: std::collections::BTreeMap<u32, Precision>,
        abi: vlk_base::target::FloatAbi,
    ) {
        let before = [
            self.used,
            self.reads,
            self.pairs,
            self.parameter_pairs,
            self.carry_pairs,
        ];
        for (&word, &precision) in &found {
            self.take_float(word, precision);
        }
        let in_words = self.isa == Isa::I386 || {
            let params = word_params(self, 64 - self.used.leading_zeros(), 0);
            let places =
                crate::conventions::words::locations(self.isa, self.convention, abi, &params, None);
            let floats = found.keys().map(|word| {
                (*word < crate::conventions::words::register_words(self.convention)).then(|| {
                    crate::conventions::words::argument_register(
                        self.convention,
                        *word as RegisterIndex,
                    )
                })
            });
            places.is_some_and(|places| {
                let placed = params
                    .iter()
                    .zip(places)
                    .filter(|(ty, _)| ty.precision().is_some());
                placed
                    .map(|(_, place)| place.0)
                    .zip(floats)
                    .all(|place| match place {
                        (crate::conventions::words::Location::Register(register), Some(word)) => {
                            register == word
                        }
                        (crate::conventions::words::Location::Stack(_), None) => true,
                        _ => false,
                    })
            })
        };
        if !in_words {
            [
                self.used,
                self.reads,
                self.pairs,
                self.parameter_pairs,
                self.carry_pairs,
            ] = before;
            self.stack_floats.clear();
        }
    }

    /// Makes the words from `word` on a float and no part of a pair.
    fn take_float(&mut self, word: u32, precision: Precision) {
        let words = if precision == Precision::Double { 3 } else { 1 } << word;
        self.used |= words;
        self.reads |= words;
        for pairs in [
            &mut self.pairs,
            &mut self.parameter_pairs,
            &mut self.carry_pairs,
        ] {
            *pairs &= !(words | words >> 1);
        }
        self.stack_floats.insert(word, precision);
    }

    /// The word that holds the high half of a pair whose low half is in
    /// `low`, in the order of the image.
    fn high_beside(&self, low: u32) -> Option<u32> {
        if self.high_first {
            low.checked_sub(1)
        } else {
            Some(low + 1)
        }
    }

    fn low_beside(&self, high: u32) -> Option<u32> {
        if self.high_first {
            Some(high + 1).filter(|low| *low < 32)
        } else {
            high.checked_sub(1)
        }
    }

    fn pair(&mut self, low: Value, high: Value) -> u64 {
        if low.known && high.known && (high.high || low.inputs & high.inputs == 0) {
            // The high word may be made of the low one too, as in a product, but not
            // the low word of the high one.
            let pairs = if self.high_first {
                high.inputs & (low.inputs >> 1) & !low.inputs
            } else {
                low.inputs & (high.inputs >> 1) & !(low.inputs >> 1)
            };
            let proven = pairs
                & crate::conventions::words::pair_starts(self.isa, self.convention, self.float_abi);
            self.pairs |= proven;
            return proven;
        }
        0
    }

    /// What the stack holds at `offset` where the function wrote nothing: one
    /// of its arguments, past the return address. A store that may have changed it leaves
    /// it an argument.
    fn unwritten(&self, offset: i64, state: &State) -> Value {
        let first = crate::conventions::words::stack_first(self.isa);
        if offset < first || offset - first >= 128 {
            return Value::default();
        }
        let registers = i64::from(crate::conventions::words::register_words(self.convention));
        let mut value = Value::input(((offset - first) / 4 + registers) as u32);
        if state.unknown_stack {
            return Value {
                inputs: value.inputs,
                ..Value::default()
            };
        }
        if (offset - first) % 4 != 0 {
            value.word = None;
        }
        value
    }

    /// What is known where two paths meet at block `index`. Registers that
    /// hold the halves of one value on both paths, a computed one on either,
    /// hold the halves of the value they meet as.
    fn meet(&self, index: usize, one: &State, other: &State) -> State {
        let mut registers: FxHashMap<RegisterIndex, Value> = one
            .registers
            .iter()
            .filter_map(|(register, value)| {
                Some((*register, value.merge(*other.registers.get(register)?)))
            })
            .collect();
        let halves = |low: &Value, high: &Value| {
            self.halves(low, high)
                || low.extended_by(high)
                || low.constant.is_some() && high.constant.is_some()
        };
        let computed = |low: &Value, high: &Value| {
            low.low_of.is_some()
                || low.call.is_some()
                || low.bitwise.is_some()
                || low.extended_by(high)
        };
        let mut numbers: Vec<RegisterIndex> = registers.keys().copied().collect();
        numbers.sort_unstable();
        for &low in &numbers {
            let (Some(low_one), Some(low_other)) =
                (one.registers.get(&low), other.registers.get(&low))
            else {
                continue;
            };
            if registers[&low].low_of.is_some() {
                continue;
            }
            let high = numbers.iter().copied().find(|high| {
                *high != low
                    && registers[high].high_of.is_none()
                    && halves(low_one, &one.registers[high])
                    && halves(low_other, &other.registers[high])
                    && (computed(low_one, &one.registers[high])
                        || computed(low_other, &other.registers[high]))
            });
            if let Some(high) = high {
                let id = JOINED | (index as u32) << 10 | low;
                if let Some(value) = registers.get_mut(&low) {
                    value.low_of = Some(id);
                }
                if let Some(value) = registers.get_mut(&high) {
                    value.high_of = Some(id);
                    value.high = true;
                }
            }
        }
        let held = |state: &State, offset: i64| {
            state
                .stack
                .get(&offset)
                .copied()
                .unwrap_or_else(|| self.unwritten(offset, state))
        };
        let stack = one
            .stack
            .keys()
            .chain(other.stack.keys())
            .map(|offset| (*offset, held(one, *offset).merge(held(other, *offset))))
            .collect();
        State {
            registers,
            stack,
            expressions: one
                .expressions
                .iter()
                .filter(|expression| other.expressions.contains(expression))
                .cloned()
                .collect(),
            sums: one
                .sums
                .iter()
                .filter(|sum| other.sums.contains(sum))
                .cloned()
                .collect(),
            unknown_stack: one.unknown_stack || other.unknown_stack,
            floats_written: one.floats_written & other.floats_written,
            results: one.results.meet(other.results),
            arrived: one.arrived | other.arrived,
            conditions: one
                .conditions
                .iter()
                .filter(|condition| other.conditions.contains(condition))
                .cloned()
                .collect(),
        }
    }

    fn eval(&mut self, expr: &Expr, state: &State) -> Value {
        let value = match expr {
            Expr::Const(value, _) => Value::constant(*value),
            Expr::Reg { index, .. } => {
                let mut value = state.registers.get(index).copied().unwrap_or_default();
                // A double register holds both words of one value.
                if self.isa == Isa::Arm32
                    && (vlk_arch::arch::arm32::D0..vlk_arch::arch::arm32::D0 + 32).contains(index)
                    && value.product.is_none()
                    && let Some(Operand::Written(id)) = value.held
                {
                    value.low_of = Some(id);
                    value.product = Some(id);
                    self.products.insert(id);
                }
                value
            }
            Expr::Load { addr, width: 8, .. } => {
                let load = |address| Expr::Load {
                    addr: Box::new(address),
                    width: 4,
                    signed: false,
                };
                let low = self.eval(&load(*addr.clone()), state);
                let high = self.eval(
                    &load(Expr::bin(BinOp::Add, *addr.clone(), Expr::number(4))),
                    state,
                );
                Value {
                    inputs: low.inputs | high.inputs,
                    known: low.known && high.known,
                    wide_words: low.word.filter(|word| high.word == Some(word + 1)),
                    ..Value::default()
                }
            }
            Expr::Load { addr, width, .. } if matches!(width, 1 | 2 | 4) => {
                let address = self.eval(addr, state);
                let Some(offset) = address.frame else {
                    self.used |= address.inputs;
                    let place = if *width != 4 {
                        None
                    } else if let Some(constant) = address.constant {
                        Some((Base::Zero, constant as i64))
                    } else {
                        let (base, offset) = base_and_offset(addr);
                        let base = self.eval(base, state);
                        base.word
                            .map(Base::Word)
                            .or(base.number.map(Base::Number))
                            .or(base.low_of.map(Base::Value))
                            .map(|base| (base, offset))
                    };
                    return Value {
                        known: address.constant.is_some(),
                        place,
                        ..Value::default()
                    };
                };
                if let Some(value) = state.stack.get(&offset) {
                    let mut value = *value;
                    if *width != 4 {
                        let mask = (1u64 << (u32::from(*width) * 8)) - 1;
                        value.known = value.bits() & mask == mask;
                        value.word = None;
                        value.frame = None;
                        value.held = None;
                        value.sign_of = None;
                        value.sign_as = None;
                        value.raised = None;
                        value.lowered = None;
                        value.call = None;
                        value.bitwise = None;
                        value.constant = value.constant.map(|constant| constant & mask);
                    }
                    value
                } else if let Some(value) = state.stack.get(&(offset & !3)).filter(|_| *width != 4)
                {
                    let shift = (offset & 3) as u32 * 8;
                    if shift + u32::from(*width) * 8 > 32 {
                        return Value::default();
                    }
                    let value = *value;
                    let mask = ((1u64 << (u32::from(*width) * 8)) - 1) << shift;
                    Value {
                        inputs: value.inputs,
                        known: value.bits() & mask == mask,
                        ..Value::default()
                    }
                } else {
                    let mut value = self.unwritten(offset, state);
                    if *width != 4 {
                        value.word = None;
                    }
                    value
                }
            }
            Expr::Bin { op, lhs, rhs, .. } => {
                let left = self.eval(lhs, state);
                let right = self.eval(rhs, state);
                let mut value = self.binary(op, left, right);
                if let Some(sum) = Sum::of(*op, lhs, rhs, state)
                    && let Some((_, id)) = state.sums.iter().find(|(known, _)| known.is(&sum))
                {
                    value.low_of = Some(*id);
                    self.carried.remove(id);
                }
                // The high word and the borrow may be taken away together, from the high
                // word of another value too.
                if *op == BinOp::Sub
                    && state
                        .sums
                        .iter()
                        .any(|(sum, id)| sum.op == BinOp::Sub && right.high_of == Some(*id))
                {
                    value.high_of = right.high_of;
                }
                value
            }
            Expr::Select(select) => {
                let Select {
                    cond,
                    lhs,
                    rhs,
                    then,
                    els,
                    ..
                } = &**select;
                let a = self.eval(lhs, state);
                let b = self.eval(rhs, state);
                let yes = self.eval(then, state);
                let no = self.eval(els, state);
                let mut value = yes.merge(no);
                value.inputs |= a.inputs | b.inputs;
                // A comparison of a sum, alone or as an operand, with what
                // it was made from tells its carry out.
                value.carry_of = [lhs, rhs]
                    .into_iter()
                    .flat_map(|side| match side {
                        Expr::Bin {
                            op: BinOp::Add | BinOp::Sub,
                            lhs,
                            rhs,
                            ..
                        } => vec![lhs.as_ref(), rhs.as_ref()],
                        other => vec![other],
                    })
                    .find_map(|compared| match compared {
                        // A product carries nothing out.
                        Expr::Reg { index, .. } => state
                            .registers
                            .get(index)
                            .and_then(|value| value.low_of)
                            .filter(|id| !self.products.contains(id)),
                        _ => None,
                    });

                value.known &= a.known && b.known;
                // MIPS and RISC-V have no carry flag: the carry of a sum is
                // the sum compared, unsigned, with one of its operands. The
                // PowerPC carry bit is lifted as such a comparison.
                if matches!(self.isa, Isa::Mips32 | Isa::RiscV32 | Isa::PowerPc)
                    && matches!(
                        cond,
                        vlk_ir::ir::Cond::Cc
                            | vlk_ir::ir::Cond::Cs
                            | vlk_ir::ir::Cond::Hi
                            | vlk_ir::ir::Cond::Ls
                    )
                    && matches!(
                        (then, els),
                        (Expr::Const(1, _), Expr::Const(0, _))
                            | (Expr::Const(0, _), Expr::Const(1, _))
                    )
                {
                    value.carry = true;
                    value.carry_words = [a.word, b.word]
                        .into_iter()
                        .flatten()
                        .fold(0, |words, word| words | 1 << word);
                }
                value
            }
            Expr::SignExtend { value, width } => {
                let mut value = self.eval(value, state);
                if *width < 4 {
                    value.held = None;
                    value.sign_of = None;
                    value.sign_as = None;
                    value.raised = None;
                    value.lowered = None;
                    value.call = None;
                    value.bitwise = None;
                    value.low_of = None;
                    value.number = None;
                }
                value
            }
            expr => Value {
                inputs: vlk_ir::ir::visit::children(expr)
                    .into_iter()
                    .fold(0, |inputs, child| inputs | self.eval(child, state).inputs),
                ..Value::default()
            },
        };
        self.reads |= value.inputs;
        if !copies(expr) {
            self.computed |= value.inputs;
        }
        value
    }

    /// Follows one statement of the function.
    fn step(
        &mut self,
        program: &Program,
        stmt: &Stmt,
        state: &mut State,
        observed: &mut Observed,
        depth: u8,
    ) -> Option<()> {
        if self.floats.is_some() {
            self.float_statement(stmt, state);
        }
        match &stmt.kind {
            StmtKind::Assign { dest, value, .. } => {
                let expression =
                    vlk_ir::ir::visit::substitute_values(value.clone(), &state.expressions);
                state.expressions.retain(|(register, expression)| {
                    *register != dest.index
                        && vlk_ir::ir::visit::count_register(expression, dest.index) == 0
                });
                let mut pending = vec![&expression];
                let mut count = 0;
                while let Some(expr) = pending.pop() {
                    count += 1;
                    if count > 64 {
                        break;
                    }
                    pending.extend(vlk_ir::ir::visit::children(expr));
                }
                if count <= 64 && vlk_ir::ir::visit::count_register(&expression, dest.index) == 0 {
                    state.expressions.push((dest.index, expression));
                }
                state.conditions.retain(|condition| {
                    vlk_ir::ir::visit::count_register(&condition.lhs, dest.index) == 0
                        && vlk_ir::ir::visit::count_register(&condition.rhs, dest.index) == 0
                });
                self.assigned(dest.index, value, state);
                if dest.index < 32 {
                    state.arrived &= !(1 << dest.index);
                    let word = state
                        .registers
                        .get(&dest.index)
                        .and_then(|value| value.word);
                    if word.is_some_and(|word| {
                        word < crate::conventions::words::register_words(self.convention)
                            && crate::conventions::words::argument_register(
                                self.convention,
                                word as RegisterIndex,
                            ) == dest.index
                    }) {
                        state.arrived |= 1 << dest.index;
                    }
                }
            }
            StmtKind::Store {
                addr, value, width, ..
            } => {
                state.conditions.clear();
                state.expressions.clear();
                let address = self.eval(addr, state);
                let value = self.eval(value, state);
                let last =
                    crate::conventions::words::register_words(self.convention).checked_sub(1);
                observed.list |= value
                    .frame
                    .is_some_and(|start| last.is_some_and(|last| state.saves_to(start, last)));
                match address.frame {
                    Some(offset) if matches!(width, 4 | 8) => {
                        state.store(offset, value, *width)?;
                    }
                    Some(offset) => {
                        self.used |= address.inputs | value.inputs;
                        state.store(offset, value, *width)?;
                    }
                    None => {
                        self.used |= address.inputs | value.inputs;
                        if address.constant.is_none() {
                            state.forget_stack();
                        }
                    }
                }
            }
            StmtKind::Call(_) => {
                state.conditions.clear();
                state.expressions.clear();
                state.sums.clear();
                state.arrived = 0;
                let (unknown, narrow) = self.call(program, stmt, state, observed, depth)?;
                observed.partial |= unknown;
                observed.narrow_call |= narrow;
            }
            StmtKind::Ret { .. } => {
                // r0 is no result where a float is.
                let inputs = state.registers.get(&0).copied().unwrap_or_default().inputs;
                if state.results.written & 1 == 0 {
                    self.returned |= inputs;
                } else if state.results.core
                    && let Some(floats) = &mut self.floats
                {
                    floats.beside |= inputs;
                }
                let (low, high) = crate::conventions::words::result_registers(program.image());
                let (low_value, high_value) = (
                    state.registers.get(&low).copied().unwrap_or_default(),
                    state.registers.get(&high).copied().unwrap_or_default(),
                );
                let expression = |register| {
                    state
                        .expressions
                        .iter()
                        .find(|(written, _)| *written == register)
                        .map(|(_, expression)| expression)
                };
                let (first, second) = if self.high_first {
                    (high_value, low_value)
                } else {
                    (low_value, high_value)
                };
                // Two argument words in the result registers are one
                // value loaded from the stack; words that arrived in
                // registers may only have been left where they came.
                let loaded = first.word.is_some_and(|word| {
                    word >= crate::conventions::words::register_words(self.convention)
                        && second.word == Some(word + 1)
                }) || first
                    .place
                    .zip(second.place)
                    .is_some_and(|(first, second)| {
                        first.0 == second.0 && first.1.checked_add(4) == Some(second.1)
                    })
                    || expression(low)
                        .zip(expression(high))
                        .is_some_and(|(low, high)| loaded_pair(low, high, self.high_first));
                observed.paired.push(
                    loaded
                        || low_value
                            .low_of
                            .is_some_and(|id| high_value.high_of == Some(id))
                        || low_value.extended_by(&high_value)
                        || shifted_apart(&low_value, &high_value)
                        // A call's result nothing touched.
                        || (low_value.bitwise.is_some() || low_value.call.is_some())
                            && self.halves(&low_value, &high_value),
                );
                let first = vlk_arch::arch::RETURN;
                observed
                    .written
                    .push([first, low.max(high)].map(|register| {
                        state.registers.contains_key(&register)
                            && state.arrived >> register & 1 == 0
                    }));
                observed.returns.push((low_value, high_value));
            }
            StmtKind::Brif { lhs, rhs, .. } => {
                let a = self.eval(lhs, state);
                let b = self.eval(rhs, state);
                self.used |= a.inputs | b.inputs;
            }
            StmtKind::Machine {
                instruction,
                inputs,
                outputs,
            } => {
                state.conditions.clear();
                for input in inputs {
                    self.used |= self.eval(input, state).inputs;
                }
                let writes = match instruction.access() {
                    MachineAccess::None => false,
                    MachineAccess::Known(accessed) => accessed.writes,
                    MachineAccess::Unknown => true,
                };
                if writes {
                    state.expressions.clear();
                    state.forget_stack();
                }
                for output in outputs {
                    state.expressions.retain(|(register, expression)| {
                        *register != output.index
                            && vlk_ir::ir::visit::count_register(expression, output.index) == 0
                    });
                    state.registers.insert(output.index, Value::default());
                    if output.index < 32 {
                        state.arrived &= !(1 << output.index);
                    }
                }
            }
            _ => {}
        }
        Some(())
    }

    /// The number of the low word of `left op right`.
    fn number(&mut self, op: BinOp, left: Value, right: Value) -> Option<u32> {
        if !matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Shl) {
            return None;
        }
        let mut of = |computed| {
            let next = self.numbers.len() as u32;
            *self.numbers.entry(computed).or_insert(next)
        };
        let mut operand = |value: Value| {
            value
                .number
                .or_else(|| value.word.map(|word| of(Computed::Word(word))))
                .or_else(|| value.constant.map(|value| of(Computed::Constant(value))))
                .or_else(|| match value.held {
                    Some(Operand::Written(id)) => Some(of(Computed::Written(id))),
                    _ => None,
                })
        };
        let (left, right) = (operand(left)?, operand(right)?);
        let (left, right) = if matches!(op, BinOp::Add | BinOp::Mul) {
            (left.min(right), left.max(right))
        } else {
            (left, right)
        };
        Some(of(Computed::Operation(op, left, right)))
    }

    /// The value an assignment of `value` gives `register`, held there from
    /// now on.
    fn assigned(&mut self, register: RegisterIndex, value: &Expr, state: &mut State) -> Value {
        self.hold(value, state);
        let carried = Sum::carried_by(value, state);
        let computed = match word_of(value) {
            Expr::Bin { op, lhs, rhs, .. } => {
                Sum::of(*op, lhs, rhs, state).map(|sum| (sum, self.eval(lhs, state).low_of))
            }
            _ => None,
        };
        // A sum of one more is zero where it carries, and one less borrows
        // from zero.
        let wrapped = match word_of(value) {
            Expr::Select(select)
                if let Select {
                    cond: Cond::Eq,
                    lhs,
                    ..
                } = &**select =>
            {
                carried.as_ref().and_then(|sum| {
                    let low_of = self.eval(lhs, state).low_of;
                    state.sums.iter().find(|(known, id)| {
                        known.is(sum)
                            || Some(*id) == low_of
                                && known.added().is_some_and(|(_, constant)| constant == 1)
                    })
                })
            }
            _ => None,
        }
        .map(|(_, id)| *id);
        let mut value = self.eval(value, state);
        if register == vlk_ir::ir::EXCHANGE && value.boolean {
            value.carry = true;
        }
        if wrapped.is_some() {
            value.carry = true;
            value.carry_of = wrapped;
        }
        if let Some(sum) = carried
            && value.carry
            && wrapped.is_none()
        {
            // A comparison with a word that is itself a sum may be that
            // sum's carry out, or that of the difference it computes.
            if let Some((_, id)) = state.sums.iter().find(|(known, _)| known.is(&sum)) {
                value.carry_of = Some(*id);
            } else if sum.op == BinOp::Add
                || value.carry_of.is_none_or(|id| {
                    state.sums.iter().any(|(known, other)| {
                        *other == id
                            && ![known.lhs, known.rhs]
                                .iter()
                                .any(|word| [sum.lhs, sum.rhs].contains(word))
                    })
                })
            {
                self.values += 1;
                self.carried.insert(self.values);
                value.carry_of = Some(self.values);
                state.sums.push((sum, self.values));
            }
        }
        if let Some((sum, minuend)) = computed {
            // A sum less one of its words is the other.
            if sum.op == BinOp::Sub
                && let Some(other) = state
                    .sums
                    .iter()
                    .find(|(_, id)| Some(*id) == minuend)
                    .and_then(|(known, _)| known.without(sum.rhs))
            {
                value.held = Some(other);
            }
            if let Some(id) = value.low_of
                && state.sums.iter().all(|(_, known)| *known != id)
            {
                state.sums.push((sum, id));
            }
        }
        self.name(&mut value);
        state.registers.insert(register, value);
        value
    }

    /// Gives `value` a name its copies keep.
    fn name(&mut self, value: &mut Value) {
        if value.held.is_none() {
            value.held = Some(match value.word {
                Some(word) => Operand::Word(word),
                None => {
                    self.values += 1;
                    Operand::Written(self.values)
                }
            });
        }
    }

    /// Names what each register `expr` reads holds.
    fn hold(&mut self, expr: &Expr, state: &mut State) {
        if let Expr::Reg { index, .. } = expr {
            self.name(state.registers.entry(*index).or_default());
        }
        for child in vlk_ir::ir::visit::children(expr) {
            self.hold(child, state);
        }
    }

    /// Whether `low` and `high` are the words of one 64-bit value: of an
    /// argument, a load, a call's result or a sum, or of what one bitwise
    /// operation computes from such words.
    fn halves(&self, low: &Value, high: &Value) -> bool {
        let Some(asked) = low.bitwise.zip(high.bitwise) else {
            return self.beside(low, high);
        };
        // A pair on the way to its own answer proves nothing.
        let mut answers = FxHashMap::from_iter([(asked, false)]);
        let mut open = vec![asked];
        while let Some(pair) = open.last().copied() {
            match self.computed_halves(pair, &answers) {
                Ok(answer) => {
                    answers.insert(pair, answer);
                    open.pop();
                }
                Err(operands) => {
                    answers.insert(operands, false);
                    open.push(operands);
                }
            }
        }
        answers[&asked]
    }

    /// Whether the results of two bitwise operations are the words of one value, or the
    /// operands to ask about first.
    fn computed_halves(
        &self,
        (low, high): (u32, u32),
        answers: &FxHashMap<(u32, u32), bool>,
    ) -> Result<bool, (u32, u32)> {
        let (op, a, b) = &self.bitwise[&low];
        let (other, c, d) = &self.bitwise[&high];
        if op != other {
            return Ok(false);
        }
        let constant =
            |low: &Value, high: &Value| low.constant.is_some() && high.constant.is_some();
        let halves = |low: &Value, high: &Value| match low.bitwise.zip(high.bitwise) {
            Some(pair) => answers.get(&pair).copied().ok_or(pair),
            None => Ok(self.beside(low, high)),
        };
        for (c, d) in [(c, d), (d, c)] {
            if constant(a, c) && halves(b, d)? || halves(a, c)? && (constant(b, d) || halves(b, d)?)
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether `low` and `high`, not both results of bitwise operations, are the words
    /// of one value.
    fn beside(&self, low: &Value, high: &Value) -> bool {
        let (first, second) = if self.high_first {
            (high, low)
        } else {
            (low, high)
        };
        let starts =
            crate::conventions::words::pair_starts(self.isa, self.convention, self.float_abi);
        low.low_of.is_some() && low.low_of == high.high_of
            || low
                .call
                .zip(high.call)
                .is_some_and(|((low, _), (high, second))| low == high && second)
                && low.call != high.call
            || first
                .place
                .zip(second.place)
                .is_some_and(|(first, second)| {
                    first.0 == second.0 && first.1.checked_add(4) == Some(second.1)
                })
            || first
                .word
                .is_some_and(|word| starts & (1 << word) != 0 && second.word == Some(word + 1))
    }

    /// The state after a call, whether its result is unknown, and whether it
    /// takes and returns single words alone.
    fn call(
        &mut self,
        program: &Program,
        stmt: &Stmt,
        state: &mut State,
        observed: &mut Observed,
        depth: u8,
    ) -> Option<(bool, bool)> {
        let image = program.image();
        let Call {
            kind, convention, ..
        } = stmt.call()?;
        let target = crate::lift::called(image, stmt);
        self.hand_on(
            crate::analysis::import_arguments::handed_registers(program, stmt),
            state,
        );
        let declared = target
            .and_then(|target| super::declared_types(program, target))
            .or_else(|| super::format_types(image, stmt, |place| self.eval(place, state).constant))
            .map(|(params, ret)| Declaration {
                params,
                ret: Some(ret),
                homogeneous: None,
                list: false,
            })
            .or_else(|| {
                if depth == 0 {
                    None
                } else {
                    let own = crate::analysis::import_arguments::declared_by_call(program, stmt);
                    own.map(|(params, ret)| Declaration {
                        params,
                        ret,
                        homogeneous: None,
                        list: false,
                    })
                    .or_else(|| target.and_then(|target| declaration(program, target, depth - 1)))
                }
            });
        let Some(Declaration {
            params,
            ret,
            homogeneous,
            list,
        }) = declared
        else {
            if let Some(target) = target {
                let words = 0..crate::conventions::words::register_words(self.convention);
                let kept = words.filter(|word| {
                    let register =
                        crate::conventions::words::argument_register(self.convention, *word);
                    (state.registers.get(&register)).is_some_and(|held| held.word == Some(*word))
                });
                let kept = kept.fold(0, |kept, word| kept | 1 << word);
                observed.kept.push((target, kept));
            }
            state.invalidate_call_registers(*convention);
            // Either result register may hold what the callee returned.
            if target.is_none_or(|target| super::undeclared(image, target)) {
                let (low, high) = crate::conventions::words::result_registers(image);
                // Both do where a caller reads the second word.
                let wide = target.is_some_and(|target| {
                    super::callers::reads_high_result(program, self.function, target)
                });
                self.values += 1;
                for (register, high) in [(low, false), (high, true)] {
                    let call = wide.then_some((self.values, high));
                    state.registers.insert(
                        register,
                        Value {
                            call,
                            ..Value::default()
                        },
                    );
                }
            }
            state.floats_written = u16::MAX;
            state.results = Results::left_unknown();
            return Some((true, false));
        };
        let abi = target.map_or(image.float_abi, |target| {
            crate::conventions::runtime::float_abi_at(image, target)
        });
        let locations = super::call_locations(program, target, *convention, abi, &params)?;
        observed.counted.extend(stmt.at);
        let narrow = ret
            .as_ref()
            .is_some_and(|ret| ret.integer().is_some() && !crate::conventions::words::wide(ret))
            && params.iter().all(|ty| ty.integer().is_some());
        let mut inputs = 0;
        for ((location, pair), ty) in locations.into_iter().zip(&params) {
            let (low, high) = match location {
                crate::conventions::words::Location::Register(register) => (
                    state.registers.get(&register).copied().unwrap_or_default(),
                    state
                        .registers
                        .get(&convention.register_after(register))
                        .copied()
                        .unwrap_or_default(),
                ),
                crate::conventions::words::Location::Float(first) => {
                    if let Some(floats) = &mut self.floats {
                        let halves = if pair { 3u16 } else { 1 } << first;
                        floats.read(if pair { (0, halves) } else { (halves, 0) }, state);
                    }
                    continue;
                }
                crate::conventions::words::Location::Whole(_) => continue,
                crate::conventions::words::Location::Split(register, offset) => {
                    let offset = kind.stack_offset(image.isa, *convention, offset)?;
                    (
                        state.registers.get(&register).copied().unwrap_or_default(),
                        self.eval(&super::stack_word(image.isa, offset), state),
                    )
                }
                crate::conventions::words::Location::Stack(offset) => {
                    let offset = kind.stack_offset(image.isa, *convention, offset)?;
                    let low = self.eval(&super::stack_word(image.isa, offset), state);
                    // A word argument reads no word past it.
                    let high = if pair {
                        self.eval(&super::stack_word(image.isa, offset.checked_add(4)?), state)
                    } else {
                        Value::default()
                    };
                    (low, high)
                }
            };
            inputs |= low.inputs;
            if let Some(precision) = ty.precision()
                && let Some(word) = low.word
                && (!pair || high.word == Some(word + 1))
            {
                observed.handed.push((word, precision));
            }
            if pair {
                let proven = if self.high_first {
                    self.pair(high, low)
                } else {
                    self.pair(low, high)
                };
                self.parameter_pairs |= proven;
                inputs |= high.inputs;
            }
        }
        if list {
            inputs |= self.further_on_stack(*kind, *convention, state);
        }
        self.used |= inputs;
        self.passed |= inputs;
        state.invalidate_call_registers(*convention);
        state.floats_written = u16::MAX;
        state.results = match homogeneous {
            Some((precision, count)) => Results::returned(Some(precision), count),
            None => Results::returned(
                ret.as_ref().and_then(|ret| {
                    crate::conventions::words::float_register(
                        image.isa,
                        &crate::conventions::words::passed_as(ret, abi),
                    )
                }),
                1,
            ),
        };
        let ret = ret.map(|ret| crate::conventions::words::passed_as(&ret, abi));
        let (low_result, high_result) = crate::conventions::words::result_registers(image);
        let wide_result = ret.as_ref().is_some_and(crate::conventions::words::wide);
        self.values += 1;
        let word = |high| wide_result.then_some((self.values, high));
        state.registers.insert(
            0,
            Value {
                inputs,
                known: true,
                high: wide_result && high_result == 0,
                call: word(high_result == 0),
                ..Value::default()
            },
        );
        if wide_result {
            state.registers.insert(
                if low_result == 0 {
                    high_result
                } else {
                    low_result
                },
                Value {
                    inputs,
                    known: true,
                    high: low_result == 0,
                    call: word(low_result == 0),
                    ..Value::default()
                },
            );
        }
        if ret
            .as_ref()
            .is_some_and(|ret| !crate::conventions::words::wide(ret))
            && let Some(value) = state.registers.get_mut(&0)
        {
            value.narrow = true;
        }
        let runtime = super::RuntimeDivision::of(image, target);
        if runtime == Some(super::RuntimeDivision::Word) {
            state.registers.insert(
                1,
                Value {
                    inputs,
                    known: true,
                    narrow: true,
                    ..Value::default()
                },
            );
        }
        if ret.is_none() {
            state.registers.remove(&0);
        }
        if runtime == Some(super::RuntimeDivision::Wide) {
            let (low, high) = super::remainder_registers(image);
            for register in [low, high] {
                state.registers.insert(
                    register,
                    Value {
                        inputs,
                        known: true,
                        high: register == high,
                        ..Value::default()
                    },
                );
            }
        }
        Some((ret.is_none(), narrow))
    }

    /// The argument words that the code stored from where the first argument on the stack of
    /// a call belongs, up to a word it did not store.
    fn further_on_stack(
        &mut self,
        kind: vlk_types::types::CallKind,
        convention: Convention,
        state: &State,
    ) -> u64 {
        let first = crate::conventions::words::stack_first(self.isa);
        let first = kind
            .stack_offset(self.isa, convention, first)
            .and_then(|first| {
                let sp = Expr::reg(vlk_arch::arch::stack_pointer(self.isa), 64);
                self.eval(&sp, state).frame?.checked_add(first)
            });
        first.map_or(0, |first| {
            (first..)
                .step_by(4)
                .map_while(|at| state.stack.get(&at))
                .fold(0, |inputs, value| inputs | value.inputs)
        })
    }

    /// Counts what `registers` still hold of the parameters as used.
    fn hand_on(&mut self, registers: &[RegisterIndex], state: &mut State) {
        for register in registers {
            let double = register.checked_sub(vlk_arch::arch::arm32::D0);
            match (double, &mut self.floats) {
                (Some(double), Some(floats)) => floats.read((0, 3 << (2 * double)), state),
                _ => self.used |= state.registers.get(register).map_or(0, |held| held.inputs),
            }
        }
    }

    /// What a statement tells of the floats the function takes and returns.
    fn float_statement(&mut self, stmt: &Stmt, state: &mut State) {
        let Some(floats) = &mut self.floats else {
            return;
        };
        match &stmt.kind {
            StmtKind::Assign { dest, value, .. } => {
                let (written, read) = super::vfp::written(dest.index, value);
                let reads = super::vfp::reads(read);
                floats.read(reads, state);
                state.results.read(reads);
                state.results.core &= !reads_register(value, vlk_arch::arch::RETURN);
                if dest
                    .index
                    .checked_sub(vlk_arch::arch::arm32::D0)
                    .is_some_and(|number| number < 32)
                {
                    for (address, precision) in super::vfp::loads(read) {
                        let address = self.eval(address, state);
                        if let Some(offset) = address.frame.filter(|offset| {
                            *offset >= crate::conventions::words::stack_first(self.isa)
                                && !state.stack.contains_key(offset)
                        }) && let Some(floats) = &mut self.floats
                        {
                            floats.stack.entry(offset).or_insert(precision);
                        }
                    }
                }
                state.floats_written |= written;
                state.results.write(written);
                if dest.index == 0 {
                    state.results.write_core();
                }
            }
            StmtKind::Store { addr, value, .. } => {
                for operand in [addr, value] {
                    let reads = super::vfp::reads(operand);
                    floats.read(reads, state);
                    state.results.read(reads);
                    state.results.core &= !reads_register(operand, vlk_arch::arch::RETURN);
                }
            }
            StmtKind::Brif { lhs, rhs, .. } => {
                for operand in [lhs, rhs] {
                    let reads = super::vfp::reads(operand);
                    floats.read(reads, state);
                    state.results.read(reads);
                    state.results.core &= !reads_register(operand, vlk_arch::arch::RETURN);
                }
            }
            StmtKind::Machine {
                inputs, outputs, ..
            } => {
                for operand in inputs {
                    let reads = super::vfp::reads(operand);
                    floats.read(reads, state);
                    state.results.read(reads);
                    state.results.core &= !reads_register(operand, vlk_arch::arch::RETURN);
                }
                for output in outputs {
                    let (written, _) = super::vfp::written(output.index, &Expr::number(0));
                    state.floats_written |= written;
                    state.results.write(written);
                    if output.index == 0 {
                        state.results.write_core();
                    }
                }
            }
            StmtKind::Ret { .. } => floats.returns.push(state.results),
            _ => {}
        }
    }

    fn binary(&mut self, op: &BinOp, left: Value, right: Value) -> Value {
        // A carry is added from either side.
        let (left, right) =
            if *op == BinOp::Add && left.carry && !right.carry && right.constant.is_none() {
                (right, left)
            } else {
                (left, right)
            };
        let constant = match (left.constant, right.constant) {
            (Some(a), Some(b)) => match op {
                BinOp::Add => Some(a.wrapping_add(b)),
                BinOp::Sub => Some(a.wrapping_sub(b)),
                BinOp::And => Some(a & b),
                BinOp::Or => Some(a | b),
                BinOp::Xor => Some(a ^ b),
                BinOp::Shl if b < 64 => Some(a << b),
                BinOp::Shr if b < 64 => Some(a >> b),
                _ => None,
            },
            _ => None,
        };
        let frame = match op {
            BinOp::Add => left
                .frame
                .and_then(|offset| {
                    right
                        .constant
                        .and_then(|delta| offset.checked_add(delta as i64))
                })
                .or_else(|| {
                    right.frame.and_then(|offset| {
                        left.constant
                            .and_then(|delta| offset.checked_add(delta as i64))
                    })
                }),
            BinOp::Sub => left.frame.and_then(|offset| {
                right
                    .constant
                    .and_then(|delta| offset.checked_sub(delta as i64))
            }),
            BinOp::And if right.constant == Some(0xffff_ffff) => left.frame,
            // How far rounding moves the stack pointer is not known: what is
            // below it from there on lies apart from the rest of the frame.
            BinOp::And
                if right.constant.is_some_and(|mask| {
                    let kept = !(mask as u32);
                    kept < 0x1000 && kept & (kept + 1) == 0
                }) =>
            {
                left.frame.and_then(|offset| offset.checked_sub(1 << 32))
            }
            _ => None,
        };
        let known_bits = match op {
            BinOp::And => match (left.constant, right.constant) {
                (_, Some(mask)) => left.bits() | !mask,
                (Some(mask), _) => right.bits() | !mask,
                _ => left.bits() & right.bits(),
            },
            BinOp::Or => match (left.constant, right.constant) {
                (_, Some(mask)) => left.bits() | mask,
                (Some(mask), _) => right.bits() | mask,
                _ => left.bits() & right.bits(),
            },
            _ if left.known && right.known => u64::MAX,
            _ => 0,
        };
        let carry = matches!(op, BinOp::Add | BinOp::Sub) && right.carry;
        if carry {
            let proven = self.pair(right, left);
            // Only the carry out of a sum joins the words it adds to the
            // words above them; a carry a shift or a comparison leaves may
            // join anything.
            if right.carry_of.is_some_and(|id| !self.carried.contains(&id)) {
                self.carry_pairs |= proven;
            }
        }
        // The carry out of low words joins the sum of the words above them.
        if matches!(op, BinOp::Add | BinOp::Sub) {
            let sides = [(right, left), (left, right)];
            for (carry, other) in &sides[..if *op == BinOp::Add { 2 } else { 1 }] {
                let next = if self.high_first {
                    carry.carry_words >> 1
                } else {
                    carry.carry_words << 1
                };
                let highs = next & other.inputs & !carry.carry_words;
                for word in 0..32 {
                    if highs & 1 << word != 0
                        && let Some(low) = self.low_beside(word)
                    {
                        self.pair(Value::input(low), Value::input(word));
                    }
                }
            }
        }
        let mut products = 0;
        let mut high_products = 0;
        let mut multiplication = false;
        if *op == BinOp::Mul
            && let (Some(a), Some(b)) = (left.word, right.word)
            && a < 8
            && b < 8
        {
            products = 1 << (a.min(b) * 8 + a.max(b));
        } else if matches!(op, BinOp::Add | BinOp::Or | BinOp::And | BinOp::Shr) {
            products = left.products | right.products;
            high_products = left.high_products | right.high_products;
            if *op == BinOp::Shr && right.constant == Some(32) {
                high_products |= left.products;
            }
            if *op == BinOp::Add {
                for a in 0..8u32 {
                    for b in a..8 {
                        if high_products & (1 << (a * 8 + b)) == 0 {
                            continue;
                        }
                        for (low, other) in [(a, b), (b, a)] {
                            let Some(high) = self.high_beside(low).filter(|high| *high < 8) else {
                                continue;
                            };
                            if products & (1 << (high.min(other) * 8 + high.max(other))) != 0 {
                                self.pair(Value::input(low), Value::input(high));
                                multiplication = true;
                            }
                        }
                    }
                }
            }
        }
        let shifted_word = left.word.map_or(0, |word| 1 << word);
        // A word shifted twice the same way, as in `x >> 1 >> (~n & 31)`,
        // is still that word shifted.
        let shifted = |earlier: u64| {
            if earlier == 0 {
                (shifted_word, right.inputs, right.constant)
            } else {
                (
                    earlier,
                    left.count_inputs | right.inputs,
                    left.shift
                        .zip(right.constant)
                        .and_then(|(a, b)| a.checked_add(b)),
                )
            }
        };
        let (left_shifts, right_shifts, count_inputs, shift) = match op {
            BinOp::Shl => {
                let (words, counts, shift) = shifted(left.left_shifts);
                (words, 0, counts, shift)
            }
            BinOp::Shr | BinOp::Sar => {
                let (words, counts, shift) = shifted(left.right_shifts);
                (0, words, counts, shift)
            }
            BinOp::Or => (
                left.left_shifts | right.left_shifts,
                left.right_shifts | right.right_shifts,
                left.count_inputs | right.count_inputs,
                None,
            ),
            BinOp::And if right.constant == Some(0xffff_ffff) => (
                left.left_shifts,
                left.right_shifts,
                left.count_inputs,
                left.shift,
            ),
            _ => (0, 0, 0, None),
        };
        let funnel = *op == BinOp::Or
            && ((left.count_inputs != 0 && left.count_inputs == right.count_inputs)
                || left
                    .shift
                    .zip(right.shift)
                    .is_some_and(|(a, b)| a.checked_add(b) == Some(32)));
        if funnel {
            let pairs = (left_shifts & (right_shifts >> 1)) | (right_shifts & (left_shifts >> 1));
            for word in 0..32 {
                if pairs & (1 << word) != 0 {
                    let (low, high) = if self.high_first {
                        (word + 1, word)
                    } else {
                        (word, word + 1)
                    };
                    self.pair(Value::input(low), Value::input(high));
                }
            }
        }
        let keeps_carry =
            left.carry && right.constant.is_some() && matches!(op, BinOp::And | BinOp::Xor);
        let word_mask = *op == BinOp::And && right.constant == Some(0xffff_ffff);
        let fresh = matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul).then(|| {
            self.values += 1;
            self.values
        });
        // The two words of a product may each be computed by an instruction of its own.
        let fresh = if *op == BinOp::Mul
            && let Some(number) = self.number(*op, left, right)
        {
            fresh.map(|id| *self.numbered.entry(number).or_insert(id))
        } else {
            fresh
        };
        let long = fresh
            .filter(|_| *op == BinOp::Mul || left.product.is_some() || right.product.is_some());
        self.products.extend(long);
        let bitwise =
            (matches!(op, BinOp::And | BinOp::Or | BinOp::Xor) && !word_mask && constant.is_none())
                .then(|| {
                    self.values += 1;
                    self.bitwise.insert(self.values, (*op, left, right));
                    self.values
                });
        // The high word may start as a constant, which takes the carry in its lowest bit.
        let onto_constant = [(left, right), (right, left)]
            .into_iter()
            .find_map(|(low, high)| {
                let taken = low.carry
                    && high
                        .constant
                        .is_some_and(|high| *op == BinOp::Add || *op == BinOp::Or && high & 1 == 0);
                low.carry_of.filter(|_| taken)
            });
        let (low_of, product, high_of) = match op {
            BinOp::Mul => (fresh, long, None),
            // More added to the high word leaves it that of the same low word. One that
            // two paths meet as is older than the sums since.
            BinOp::Add | BinOp::Sub => {
                let other = right
                    .high_of
                    .filter(|_| *op == BinOp::Add || left.constant.is_some())
                    .or(onto_constant);
                let kept = [left.high_of, other]
                    .into_iter()
                    .flatten()
                    .max_by_key(|id| (id & JOINED == 0, *id));
                (fresh, long, right.carry_of.filter(|_| carry).or(kept))
            }
            BinOp::And if word_mask => (left.low_of, None, left.high_of),
            BinOp::Shr if right.constant == Some(32) => (None, None, left.product),
            BinOp::Or => (None, None, onto_constant),
            _ => (None, None, None),
        };
        let by = right.constant.and_then(|by| u32::try_from(by).ok());
        let moved = left.held.zip(by.filter(|by| (1..32).contains(by)));
        let (raised, lowered) = match op {
            BinOp::And if word_mask => (left.raised, left.lowered),
            // A mask may keep one part and take the other away.
            BinOp::And => {
                let kept = |bits: u32| {
                    right
                        .constant
                        .is_some_and(|mask| mask as u32 & bits == bits)
                };
                let gone = |bits: u32| right.constant.is_some_and(|mask| mask as u32 & bits == 0);
                let above = |(_, up): &(Operand, u32)| u32::MAX << up;
                let below = |(_, down): &(Operand, u32)| u32::MAX >> down;
                let lost = |part: Option<u32>| part.is_none_or(gone);
                let [high, low] = [
                    left.raised.as_ref().map(above),
                    left.lowered.as_ref().map(below),
                ];
                (
                    left.raised.filter(|part| kept(above(part)) && lost(low)),
                    left.lowered.filter(|part| kept(below(part)) && lost(high)),
                )
            }
            BinOp::Shl => (moved, None),
            BinOp::Shr | BinOp::Sar => (None, moved),
            // The words of a value of two, shifted, or a word turned around.
            BinOp::Or | BinOp::Add | BinOp::Xor => {
                let parts = (left.raised.or(right.raised), left.lowered.or(right.lowered));
                match parts {
                    (Some((_, up)), Some((_, down))) if up + down == 32 => parts,
                    _ => (None, None),
                }
            }
            _ => (None, None),
        };
        Value {
            low_of,
            product,
            high_of,
            place: left.place.filter(|_| word_mask),
            number: if word_mask {
                left.number
            } else {
                self.number(*op, left, right)
            },
            held: left.held.filter(|_| word_mask),
            sign_of: if word_mask {
                left.sign_of
            } else {
                left.held
                    .filter(|_| *op == BinOp::Sar && right.constant == Some(31))
            },
            sign_as: if word_mask {
                left.sign_as
            } else {
                left.held
                    .filter(|_| *op == BinOp::Sar && matches!(right.constant, Some(1..31)))
            },
            raised,
            lowered,
            call: left.call.filter(|_| word_mask),
            bitwise: if word_mask { left.bitwise } else { bitwise },
            carry_of: if keeps_carry { left.carry_of } else { None },
            inputs: left.inputs | right.inputs,
            wide_words: None,
            products,
            high_products,
            left_shifts,
            right_shifts,
            count_inputs,
            shift,
            word: if *op == BinOp::And && right.constant == Some(0xffff_ffff) {
                left.word
            } else {
                None
            },
            constant,
            frame,
            known: known_bits == u64::MAX,
            known_bits,
            carry: keeps_carry,
            carry_words: if keeps_carry { left.carry_words } else { 0 },
            boolean: constant.is_some_and(|value| value <= 1)
                || (*op == BinOp::And && (left.constant == Some(1) || right.constant == Some(1)))
                || (matches!(op, BinOp::And | BinOp::Or | BinOp::Xor)
                    && left.boolean
                    && right.boolean),
            narrow: left.narrow
                && right.constant.is_some()
                && matches!(op, BinOp::And | BinOp::Xor | BinOp::Or),
            high: carry
                || (*op == BinOp::Add && (left.high || right.high))
                || multiplication
                || funnel
                || (right.constant.is_some() && left.high)
                || (left.constant.is_some() && right.high),
        }
    }
}

fn infer(program: &Program, address: u64, size: u64, depth: u8) -> Option<Declaration> {
    let image = program.image();
    let mut blocks = lift_unpaired(program, address, size, FxHashSet::default(), &|_| {
        Summary::default()
    })
    .ok()?;
    let cfg = vlk_ir::ir::cfg::Cfg::normal(&blocks);
    let mut reached = cfg.order().iter().flat_map(|at| &blocks[*at].stmts);
    if blocks.is_empty()
        || blocks.len() > 2048
        || reached.any(|stmt| {
            matches!(
                &stmt.kind,
                StmtKind::Unsupported { .. }
                    | StmtKind::BrIndirect { .. }
                    | StmtKind::BrifFlags { .. }
            )
        })
    {
        return None;
    }
    let convention = crate::lift::convention_of(program, address);
    let mut evidence = Evidence {
        function: address,
        isa: image.isa,
        convention,
        float_abi: image.float_abi,
        high_first: crate::conventions::words::high_first(image),
        used: 0,
        returned: 0,
        passed: 0,
        reads: 0,
        computed: 0,
        pairs: 0,
        parameter_pairs: 0,
        carry_pairs: 0,
        values: 0,
        numbers: FxHashMap::default(),
        carried: FxHashSet::default(),
        products: FxHashSet::default(),
        numbered: FxHashMap::default(),
        bitwise: FxHashMap::default(),
        floats: (image.isa == Isa::Arm32
            && crate::conventions::runtime::float_abi_at(image, address).in_registers(8))
        .then(Floats::default),
        stack_floats: std::collections::BTreeMap::new(),
    };
    let mut entry = State {
        results: Results::entered(),
        ..State::default()
    };
    entry.registers.insert(
        vlk_arch::arch::stack_pointer(image.isa),
        Value {
            frame: Some(0),
            known: true,
            ..Value::default()
        },
    );
    for index in 0..crate::conventions::words::register_words(convention) {
        entry.registers.insert(
            crate::conventions::words::argument_register(convention, index),
            Value::input(index),
        );
        entry.arrived |= 1 << crate::conventions::words::argument_register(convention, index);
    }
    let first_statements: Vec<usize> = blocks
        .iter()
        .scan(0, |count, block| {
            let first = *count;
            *count += block.stmts.len();
            Some(first)
        })
        .collect();
    let mut entries: Vec<Option<State>> = vec![None; blocks.len()];
    entries[0] = Some(entry);
    let padding =
        crate::analysis::call_arguments::padding(image.isa, convention, &[], &blocks, &|_| None);
    let follow = |evidence: &mut Evidence, index: usize, state: &State, observed: &mut Observed| {
        let mut state = state.clone();
        for (position, stmt) in blocks[index].stmts.iter().enumerate() {
            if padding.contains(&(index, position)) {
                continue;
            }
            evidence.values = ((first_statements[index] + position) as u32) << 12;
            evidence.step(program, stmt, &mut state, observed, depth)?;
        }
        Some(state)
    };
    let mut pending = std::collections::BTreeSet::from([0]);
    while let Some(index) = pending.pop_first() {
        let Some(state) = entries[index].clone() else {
            continue;
        };
        let left = follow(&mut evidence, index, &state, &mut Observed::default())?;
        for &next in &cfg.successors[index] {
            let Some(reached) = left.along(&blocks, index, next) else {
                continue;
            };
            let met = match &entries[next] {
                None => reached,
                Some(known) => evidence.meet(next, known, &reached),
            };
            if entries[next].as_ref() != Some(&met) {
                entries[next] = Some(met);
                pending.insert(next);
            }
        }
    }
    // What the statements show counts only from what is known in the end.
    evidence = Evidence {
        used: 0,
        returned: 0,
        passed: 0,
        reads: 0,
        computed: 0,
        pairs: 0,
        parameter_pairs: 0,
        carry_pairs: 0,
        carried: FxHashSet::default(),
        floats: evidence.floats.map(|_| Floats::default()),
        ..evidence
    };
    let mut observed = Observed::default();
    for (index, entry) in entries.iter().enumerate() {
        if let Some(entry) = entry {
            follow(&mut evidence, index, entry, &mut observed)?;
        }
    }
    let Observed {
        partial,
        counted,
        narrow_call,
        returns,
        paired,
        written,
        handed,
        list,
        kept,
    } = observed;
    let nothing = evidence.floats.is_some()
        && evidence.used & 1 == 0
        && crate::analysis::results::left_alone::passes_nothing(program, address);
    if !nothing {
        evidence.used |= evidence.returned;
    }
    if list {
        evidence.used |= (1 << crate::conventions::words::register_words(convention)) - 1;
    }
    if evidence.reads >> 16 != 0 || evidence.pairs & (evidence.pairs << 1) != 0 {
        return None;
    }
    let mut caller_evidence = super::callers::evidence(program, address, depth);
    let words_read = 64 - evidence.reads.leading_zeros();
    let candidates = if words_read == 0 {
        0
    } else {
        (1u64 << words_read) - 1
    };
    let passed_pairs = caller_evidence.pairs & 0x7fff;
    caller_evidence.pairs &= candidates & 0x7fff;
    evidence.pairs |= caller_evidence.pairs;
    evidence.parameter_pairs |= caller_evidence.pairs;
    evidence.used |= caller_evidence.pairs | (caller_evidence.pairs << 1);
    if evidence.pairs & (evidence.pairs << 1) != 0 {
        return None;
    }
    let first = crate::conventions::words::stack_first(image.isa);
    let registers = crate::conventions::words::register_words(convention);
    let handed: Vec<(i64, Precision)> = handed
        .into_iter()
        .map(|(word, precision)| {
            (
                first + 4 * (i64::from(word) - i64::from(registers)),
                precision,
            )
        })
        .collect();
    if evidence.floats.is_none() {
        let order = evidence.high_first;
        let found = super::stack_floats::arguments(image.isa, convention, &blocks, &handed, order)
            .into_iter()
            .map(|(offset, precision)| {
                let word = i64::from(registers) + (offset - first) / 4;
                (word as u32, precision)
            })
            .filter(|(word, _)| *word < 16)
            .collect();
        evidence.take_floats(
            found,
            crate::conventions::runtime::float_abi_at(image, address),
        );
    }
    // A word before a pair is no padding where a function that reads it gets it.
    let padding = (evidence.pairs | passed_pairs) >> 1 & !(evidence.reads | evidence.passed);
    for (target, kept) in kept {
        for word in (0..registers).filter(|word| (padding & kept) >> word & 1 != 0) {
            let register = crate::conventions::words::argument_register(convention, word);
            if crate::analysis::import_arguments::reads_parameter(program, target, register) {
                evidence.passed |= 1 << word;
            }
        }
    }
    // A parameter of two words still in the result registers is returned whole where
    // another return shows a value of two words.
    let paired: Vec<bool> = returns
        .iter()
        .zip(&paired)
        .map(|((low, high), pair)| {
            let (first, second) = if evidence.high_first {
                (high, low)
            } else {
                (low, high)
            };
            *pair
                || paired.contains(&true)
                    && first.word.is_some_and(|word| {
                        second.word == Some(word + 1) && evidence.pairs >> word & 1 != 0
                    })
        })
        .collect();
    let (low, high) = crate::conventions::words::result_registers(image);
    let second = low.max(high);
    // The same word in both registers is a copy that was left, not a wide value.
    let copied = |low: &Value, high: &Value| {
        low.constant.is_none()
            && (low.word.is_some() && low.word == high.word
                || low.number.is_some() && low.number == high.number)
    };
    let returning =
        crate::analysis::results::cleared::without_clearing(image, address, convention, &blocks);
    let left = written.iter().all(|[_, second]| *second)
        && !returns.iter().any(|(low, high)| copied(low, high))
        && (convention.arguments().contains(&second)
            || !crate::analysis::results::returns_entry(&blocks, second))
        && (crate::analysis::results::leaves_extension(program, &returning, second)
            || crate::analysis::results::leaves_unread(program, &returning, second, false)
                && !super::callers::tell(program, address));
    // Two words the function keeps elsewhere may only have been left beside a float.
    let float = !caller_evidence.high_result
        && (left || paired.contains(&true))
        && crate::analysis::float_result::leaves_float_alone(image, address, &blocks);
    let changes_high =
        image.isa != Isa::Arm32 || returns.iter().any(|(_, high)| high.word != Some(1));
    // What the x87 stack holds is the result, whatever the two registers have.
    let extended = blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
        matches!(&stmt.kind, StmtKind::Ret { value, .. }
            if crate::analysis::x87_result::returns_extended(value))
    });
    let ret = if !returns.is_empty()
        && !extended
        && !float
        && changes_high
        && returns
            .iter()
            .zip(&paired)
            .zip(&written)
            .all(|(((low, high), paired), written)| {
                *paired
                    || left
                    || caller_evidence.high_result
                        && (*written == [true; 2] || !partial && low.known && high.known)
            }) {
        for ((low, high), paired) in returns.iter().zip(&paired) {
            evidence.used |= low.inputs | high.inputs;
            if *paired {
                // Two argument words returned as the halves of one value
                // are that value.
                evidence.pair(*low, *high);
            }
        }
        Some(CType::U64)
    } else if !partial
        && !returns.is_empty()
        && evidence.pairs == 0
        && narrow_call
        && returns
            .iter()
            .all(|(low, high)| low.known && (!high.known || high.word.is_some() || high.narrow))
    {
        Some(CType::U32)
    } else {
        None
    };
    // Both words as a call left them may be nobody's result.
    let handed_on = !caller_evidence.high_result
        && returns
            .iter()
            .all(|(low, high)| match (low.call, high.call) {
                (Some((low, false)), Some((high, true))) => low == high,
                _ => false,
            });
    let undecided = ret.is_none() || partial;
    let ret = made_result(program, &blocks, address, depth)
        .filter(|ret| ret.precision() != Some(Precision::Single) || !caller_evidence.high_result)
        .or(ret);
    if let Some(floats) = evidence.floats.take() {
        let callers = (caller_evidence.float_singles, caller_evidence.float_doubles);
        let result = float_result(&floats.results(), callers);
        if result.is_none() {
            evidence.used |= floats.beside;
        }
        if floats.any() || result.is_some() {
            let returned = if result.is_some() {
                Some(Expr::reg(vlk_arch::arch::arm32::D0, 64))
            } else {
                nothing.then(|| Expr::number(0))
            };
            let read = without_known(&blocks, &counted, returned.as_ref());
            let ret = ret.clone();
            let declaration = float_declaration(program, &read, &evidence, &floats, result, ret);
            if declaration.is_some() {
                return declaration;
            }
        }
    }
    evidence.used |= evidence.returned;
    if undecided {
        evidence.pairs &= evidence.parameter_pairs | evidence.carry_pairs;
        // Under o32 the words that leading floats take stay unused, also before the stack's.
        let words = 64 - evidence.reads.leading_zeros();
        let after_floats = || {
            convention == Convention::O32
                && words > crate::conventions::words::register_words(convention)
                && float_params(program, &blocks, &evidence, words, address).is_some()
        };
        if ret.is_none()
            && evidence.pairs == 0
            && evidence.stack_floats.is_empty()
            && !after_floats()
        {
            return None;
        }
        // A call of a function nothing declares takes what the calls of it show.
        if partial {
            use crate::analysis::import_arguments;
            let shown = |target| {
                let named = crate::conventions::named::by_name(image, target);
                import_arguments::shown(program, target, named)
            };
            blocks = lift_unpaired(program, address, size, FxHashSet::default(), &shown).ok()?;
            let unseen = import_arguments::handed_unseen(program, &shown, &blocks);
            import_arguments::hand_on(program, unseen, &mut blocks);
        }
        let signature = crate::analysis::signature::recover_with(
            &blocks,
            &[],
            image.isa,
            convention,
            false,
            &|stmt| vlk_prototypes::prototypes::called(image, stmt),
        );
        if signature.stack_unknown {
            return None;
        }
        let stack = signature.stack.iter().max().map_or(0, |offset| {
            (offset.saturating_sub(first).max(0) / 4 + 1) as usize
        });
        // The words of the stack follow those of every register.
        let count = if stack > 0 {
            convention.arguments().len() + stack
        } else {
            let floats = convention.float_arguments();
            let words = signature.params.iter();
            words.filter(|param| !floats.contains(&param.index)).count()
        };
        if count > 16 {
            return None;
        }
        evidence.used |= if count == 0 { 0 } else { (1 << count) - 1 };
        // The callers show the pairs among the words it only hands on.
        let pairs = evidence.pairs | passed_pairs & (evidence.used >> 1);
        if partial && pairs & (pairs << 1) == 0 {
            evidence.pairs = pairs;
        }
        evidence.used |= evidence.reads;
    }
    // A word of the stack is read for nothing but its value, which a copy of a structure
    // leaves unused where it is padding. One past the named parameters is a further argument.
    if evidence.reads >> registers != 0 {
        let named = crate::analysis::variadic::further_arguments(
            image.isa,
            crate::conventions::words::high_first(image),
            None,
            convention,
            &blocks,
            &[],
        );
        if named.none() {
            evidence.used |= evidence.computed >> registers << registers;
        } else if image.isa == Isa::I386 {
            evidence.used &= (1 << named.from) - 1;
        }
    }
    let mut words = 64 - evidence.used.leading_zeros();
    // An i386 callee that removes its arguments from the stack shows how
    // many words they take, whether it reads them or not.
    if image.isa == Isa::I386
        && let Some(removed) =
            crate::lift::callee_cleanup(program, address).filter(|bytes| *bytes > 0)
    {
        let taken =
            crate::conventions::words::register_words(convention) + u32::from(removed).div_ceil(4);
        let result_address = crate::conventions::words::removes_result_address(convention, removed)
            && returns.iter().all(|(low, _)| low.word == Some(0));
        if words > taken && !result_address || taken > 16 {
            return None;
        }
        words = words.max(taken);
    }
    let float = || {
        let sizes = |target| {
            let ret = match super::declared_types(program, target) {
                Some((_, ret)) => Some(ret),
                None => depth
                    .checked_sub(1)
                    .and_then(|depth| declaration(program, target, depth)?.ret),
            };
            let precision = ret.and_then(|ret| ret.precision());
            precision.map_or(0, |precision| precision.bits() / 8)
        };
        crate::analysis::float_result::float_result_shown(&blocks, image, address, &sizes)
            .map(super::vfp::float)
    };
    let ret = if handed_on {
        float().or(ret)
    } else {
        ret.or_else(float)
    };
    Some(Declaration {
        params: float_params(program, &blocks, &evidence, words, address)
            .unwrap_or_else(|| word_params(&evidence, words, 0)),
        ret,
        homogeneous: None,
        list,
    })
}

/// The type of what the function at `address` returns, where that is the bits of a float it
/// made: the float itself where the ABI returns it so, and else an integer as wide.
fn made_result(
    program: &Program,
    blocks: &[vlk_ir::ir::Block],
    address: u64,
    depth: u8,
) -> Option<CType> {
    let image = program.image();
    // The x87 stack returns a float on i386.
    if image.isa == Isa::I386 {
        return None;
    }
    let as_bits = |address: u64, ty: &CType| {
        let abi = crate::conventions::runtime::float_abi_at(image, address);
        crate::conventions::words::passed_as(ty, abi) != *ty
    };
    let returned = |stmt: &Stmt| {
        let target = crate::lift::called(image, stmt)?;
        let ret = match super::declared_types(program, target) {
            Some((_, ret)) => ret,
            None => declaration(program, target, depth.checked_sub(1)?)?.ret?,
        };
        ret.precision().filter(|_| as_bits(target, &ret))
    };
    let convention = crate::lift::convention_of(program, address);
    let (low, high) = crate::conventions::words::result_registers(image);
    let precision = super::stack_floats::result(
        image.isa,
        convention,
        blocks,
        [low, high],
        crate::conventions::words::high_first(image),
        &returned,
    )?;
    let float = super::vfp::float(precision);
    match precision {
        _ if as_bits(address, &float) => Some(float),
        Precision::Double => Some(CType::U64),
        Precision::Single => None,
    }
}

/// Whether the value of `expr` is one that it reads as it is.
fn copies(expr: &Expr) -> bool {
    matches!(
        word_of(expr),
        Expr::Const(..) | Expr::Reg { .. } | Expr::Load { .. }
    )
}

/// `expr` without the mask that keeps it to a word.
fn word_of(expr: &Expr) -> &Expr {
    match expr {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if **rhs == Expr::number(0xffff_ffff) => lhs,
        other => other,
    }
}

/// The word an address counts from and the distance from it.
fn base_and_offset(address: &Expr) -> (&Expr, i64) {
    match word_of(address) {
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
            ..
        } if let Expr::Const(offset, _) = rhs.as_ref() => (word_of(lhs), *offset as i64),
        address => (address, 0),
    }
}

/// Whether `low` and `high` are the words of one 64-bit load: loads of a
/// word each, the high one four bytes past the low one, or before it where
/// the high word comes first.
fn loaded_pair(low: &Expr, high: &Expr, high_first: bool) -> bool {
    fn place(expr: &Expr) -> Option<(&Expr, i64)> {
        match word_of(expr) {
            Expr::Load { addr, width: 4, .. } => Some(base_and_offset(addr)),
            _ => None,
        }
    }
    let (Some((low_base, low)), Some((high_base, high))) = (place(low), place(high)) else {
        return false;
    };
    let (first, second) = if high_first { (high, low) } else { (low, high) };
    low_base == high_base && first.checked_add(4) == Some(second)
}

/// Whether the bits a shift moves out of `low`, or into it, are those `high` takes in or
/// has lost: the words of one value shifted by less than a word.
fn shifted_apart(low: &Value, high: &Value) -> bool {
    let turned = |value: &Value| {
        value
            .raised
            .zip(value.lowered)
            .is_some_and(|((word, _), (other, _))| word == other)
    };
    !turned(low)
        && !turned(high)
        && low
            .raised
            .zip(high.lowered)
            .is_some_and(|((word, up), (other, down))| word == other && up + down == 32)
}

/// The parameters of the function at `address` where it reads some in float registers.
/// Those of ARM take [`float_declaration`].
fn float_params(
    program: &Program,
    blocks: &[vlk_ir::ir::Block],
    evidence: &Evidence,
    words: u32,
    address: u64,
) -> Option<Vec<CType>> {
    let image = program.image();
    let abi = crate::conventions::runtime::float_abi_at(image, address);
    if image.isa == Isa::Arm32 || !abi.in_registers(4) {
        return None;
    }
    let convention = evidence.convention;
    let signature = crate::analysis::signature::recover_with(
        blocks,
        &[],
        image.isa,
        convention,
        false,
        &|stmt| vlk_prototypes::prototypes::called(image, stmt),
    );
    let widest = if abi.in_registers(8) {
        Precision::Double
    } else {
        Precision::Single
    };
    let registers = convention.float_arguments();
    let floats: Vec<Precision> = signature
        .params
        .iter()
        .filter(|param| registers.contains(&param.index))
        .map(|param| param.ty.precision().unwrap_or(widest))
        .collect();
    if floats.is_empty() {
        return None;
    }
    let types = floats.iter().copied().map(super::vfp::float);
    if convention != Convention::O32 {
        let words = word_params(evidence, words, 0);
        return Some(words.into_iter().chain(types).collect());
    }
    // They come first, and the words they would take stay unused.
    let taken = floats.iter().fold(0u32, |word, precision| {
        let words = u32::from(precision.bits()) / 32;
        word.next_multiple_of(words) + words
    });
    let skipped = (1 << taken) - 1;
    ((evidence.reads | evidence.pairs) & skipped == 0)
        .then(|| types.chain(word_params(evidence, words, taken)).collect())
}

/// The parameters of the first `words` argument words, from `first` on: a word, or a pair
/// where one starts, past a word that only aligns a pair.
fn word_params(evidence: &Evidence, words: u32, first: u32) -> Vec<CType> {
    let mut params = Vec::new();
    let mut index = first;
    while index < words {
        if let Some(precision) = evidence.stack_floats.get(&index) {
            params.push(super::vfp::float(*precision));
            index += u32::from(precision.bits()) / 32;
            continue;
        }
        if crate::conventions::words::pair_starts(
            evidence.isa,
            evidence.convention,
            evidence.float_abi,
        ) >> index
            & 1
            == 0
            && (evidence.reads | evidence.passed) & (1 << index) == 0
            && (evidence.pairs & (1 << (index + 1)) != 0
                || evidence.stack_floats.get(&(index + 1)) == Some(&Precision::Double))
        {
            index += 1;
            continue;
        }
        let wide = evidence.pairs & (1 << index) != 0;
        params.push(if wide { CType::U64 } else { CType::U32 });
        index += if wide { 2 } else { 1 };
    }
    params
}

/// The float result the returns and the callers show: the floats or
/// doubles in s0 to s3 or d0 to d3 that every return leaves, written by
/// the function or returned by its last call, with no r0 after them that is
/// left unread, as far as some of them are results: a return leaves one with
/// nothing reading it after it was written, or a caller reads one after the call. Where a
/// caller reads s0, an unread r0 is no result. A register the caller passed counts where
/// another path gives it a value. What a call left at a return whose result nothing tells is
/// what the other returns show. One is a float or double, two to four a homogeneous
/// aggregate of them.
fn float_result(returns: &[Results], callers: (u8, u8)) -> Option<(Precision, u8)> {
    let returns: Vec<&Results> = returns.iter().filter(|results| !results.unknown).collect();
    let first_read = (callers.0 | callers.1) & 1 != 0;
    if returns.is_empty() || !first_read && returns.iter().any(|results| results.core) {
        return None;
    }
    let written = returns
        .iter()
        .fold(u8::MAX, |all, results| all & results.written);
    let whole = returns
        .iter()
        .fold(u8::MAX, |all, results| all & results.whole);
    let unread = returns
        .iter()
        .fold(0, |any, results| any | (results.written & results.unread));
    let made = returns.iter().fold(0, |any, results| any | results.made);
    let read = (unread | callers.0 | callers.1) & made;
    // Doubles where every return writes d0 whole and no caller reads a
    // half of it alone.
    let precision = if written & whole & 3 == 3 && callers.0 & 3 == 0 {
        Precision::Double
    } else {
        Precision::Single
    };
    let (members, taken): (Vec<u8>, Vec<u8>) = (0..4u8)
        .map(|member| match precision {
            Precision::Single => (1 << member, 1 << member),
            Precision::Double => (3 << (member * 2), 3 << (member * 2)),
        })
        .unzip();
    let evident = members
        .iter()
        .rposition(|bits| read & bits != 0)
        .map_or(0, |last| last + 1);
    let left = taken
        .iter()
        .position(|bits| {
            written & bits != *bits || (precision == Precision::Double && whole & bits != *bits)
        })
        .unwrap_or(4);
    let count = evident.min(left);
    (count > 0).then_some((precision, count as u8))
}

/// `blocks` without the reads of core registers that pass nothing: by the calls at `counted`,
/// whose arguments are known, and by the returns where the function gives back `returned`
/// instead.
fn without_known(
    blocks: &[vlk_ir::ir::Block],
    counted: &FxHashSet<u64>,
    returned: Option<&Expr>,
) -> Vec<vlk_ir::ir::Block> {
    let mut read = blocks.to_vec();
    for stmt in read.iter_mut().flat_map(|block| &mut block.stmts) {
        let known = stmt.at.is_some_and(|at| counted.contains(&at));
        match &mut stmt.kind {
            StmtKind::Ret { value, .. } if let Some(returned) = returned => {
                value.clone_from(returned);
            }
            StmtKind::Call(call) if known => {
                call.args.get_or_insert_default();
            }
            _ => {}
        }
    }
    read
}

/// The declaration of a function that takes or returns floats in VFP
/// registers or loads arguments on the stack into them: the words that
/// `blocks`, the code [`without_known`] reads, takes in core registers and on
/// the stack stay words, and `result` is what [`float_result`] finds.
fn float_declaration(
    program: &Program,
    blocks: &[vlk_ir::ir::Block],
    evidence: &Evidence,
    floats: &Floats,
    result: Option<(Precision, u8)>,
    ret: Option<CType>,
) -> Option<Declaration> {
    let image = program.image();
    let signature = crate::analysis::signature::recover_with(
        blocks,
        &[],
        image.isa,
        evidence.convention,
        false,
        &|stmt| vlk_prototypes::prototypes::called(image, stmt),
    );
    let registers = crate::conventions::words::register_words(evidence.convention);
    let read = signature.params.len().min(registers as usize);
    let used = evidence.used | evidence.reads | evidence.pairs | ((1 << read) - 1);
    // A word on the stack loaded into a float register is a float where the
    // code reads every float register it could otherwise have taken and not
    // r3, which an integer there would follow; it is a float too once one
    // before it is.
    let first = crate::conventions::words::stack_first(image.isa);
    let taken = floats.singles | floats.doubles;
    let core_taken = used >> (registers - 1) & 1 != 0;
    let mut float_words = 0u64;
    let mut stack = std::collections::BTreeMap::new();
    for (offset, precision) in &floats.stack {
        let exhausted = match precision {
            Precision::Single => taken == u16::MAX,
            Precision::Double => (0..8).all(|pair| taken >> (pair * 2) & 3 != 0),
        };
        if !(stack.is_empty() && (core_taken || !exhausted)) {
            let word = u32::try_from((offset - first) / 4 + i64::from(registers))
                .ok()
                .filter(|word| *word < 32)?;
            let words = if *precision == Precision::Double {
                3
            } else {
                1
            };
            float_words |= words << word;
            stack.insert(*offset, super::vfp::float(*precision));
        }
    }
    if taken == 0 && stack.is_empty() && result.is_none() {
        return None;
    }
    let used = used & !float_words;
    let core_full = used >> registers != 0;
    let core_words = if core_full {
        registers
    } else {
        64 - used.leading_zeros()
    };
    let words = 64 - used.leading_zeros();
    let mut word = registers;
    while word < words {
        let wide = evidence.pairs >> word & 1 != 0;
        if used >> word & 1 != 0 {
            stack.insert(
                first + i64::from(word - registers) * 4,
                if wide { CType::U64 } else { CType::U32 },
            );
        }
        word += if wide { 2 } else { 1 };
    }
    let params = super::vfp::parameters(
        word_params(evidence, core_words, 0),
        core_full,
        floats.singles,
        floats.doubles,
        &stack,
    )?;
    let (ret, homogeneous) = match result {
        Some((precision, 1)) => (Some(super::vfp::float(precision)), None),
        Some(homogeneous) => (None, Some(homogeneous)),
        None => (ret, None),
    };
    Some(Declaration {
        params,
        ret,
        homogeneous,
        list: false,
    })
}

#[cfg(test)]
mod tests;
