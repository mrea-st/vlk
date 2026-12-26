//! The floats among the arguments a function takes in general registers and on the stack: a
//! word, or two in a row, that the code reads as a float and never computes with in another
//! way. And the float it returns in general registers.

use std::collections::{BTreeMap, BTreeSet};
use vlk_arch::arch::RegisterIndex;

use vlk_base::target::Isa;
use vlk_ir::ir::cfg::{Cfg, Forward, Place, analysis, forward};
use vlk_ir::ir::frame::{Frame, State};
use vlk_ir::ir::visit::{children, children_mut, for_each_write, statement_writes_register};
use vlk_ir::ir::{BinOp, Block, Call, Expr, FunctionIr, Operation, Select, Stmt, StmtKind};
use vlk_types::types::{Convention, Precision};

/// Bytes of the stack, by how far they are past the stack pointer on entry.
type Slot = (i64, u8);

/// What 32 bits of a value are.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Half {
    /// The argument word that far past the stack pointer on entry, those in registers
    /// before the ones on the stack.
    Word(i64),
    /// The low half of a float an operation made, or the high one.
    Made(Precision, bool),
    Zero,
    /// Another constant, or one of several values that nothing computed.
    Constant,
    Unknown,
}

/// The low and the high half of a value.
type Halves = [Half; 2];

/// The registers of which a half is known.
type Copies = BTreeMap<RegisterIndex, Halves>;

#[derive(Clone, Copy)]
enum Use {
    Float(Precision),
    /// Moved or stored as it is, which any type is.
    Copy,
    Other,
}

#[derive(Default)]
struct Uses {
    floats: BTreeMap<i64, BTreeSet<u8>>,
    /// The words something other than a float operation computes with.
    others: BTreeSet<i64>,
    high_first: bool,
}

/// The float at each offset from the stack pointer on entry. `handed` are those passed on
/// as they are to a callee that declares a float.
pub(super) fn arguments(
    isa: Isa,
    convention: Convention,
    blocks: &[Block],
    handed: &[(i64, Precision)],
    high_first: bool,
) -> BTreeMap<i64, Precision> {
    if handed.is_empty()
        && !blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .flat_map(|stmt| stmt.operands())
            .any(computes_with_floats)
    {
        return BTreeMap::new();
    }
    let mut ir = FunctionIr::new(isa, convention, with_float_returned(convention, blocks));
    ir.big_endian = high_first;
    let mut ir = kept_in_variables(ir);
    let mut uses = Uses {
        high_first,
        ..Uses::default()
    };
    for (offset, precision) in handed {
        let bytes = precision.bits() / 8;
        uses.floats.entry(*offset).or_default().insert(bytes);
    }
    let first = crate::conventions::words::stack_first(isa);
    let mut loaded = name_loads(&mut ir, first, high_first, &mut uses.others);
    let registers = convention.arguments().iter().rev();
    loaded.extend((1..).zip(registers).map(|(back, register)| {
        let word = Half::Word(first - 4 * back);
        (*register, [word, Half::Zero])
    }));
    let mut copies = analysis(|held: &mut Copies, _, stmt| copy(held, stmt), common);
    let entries = forward(&mut copies, &ir.code.blocks, &Cfg::of(&ir), [(0, loaded)]);
    for (block, entry) in entries.into_iter().enumerate() {
        let Some(mut held) = entry else {
            continue;
        };
        for (position, stmt) in ir.code.blocks[block].stmts.iter().enumerate() {
            match &stmt.kind {
                StmtKind::Ret {
                    value:
                        Expr::Apply {
                            op: Operation::Results,
                            args,
                        },
                    ..
                } => {
                    for value in args {
                        uses.walk(value, Use::Copy, &held);
                    }
                }
                StmtKind::Assign { value, .. } | StmtKind::Ret { value, .. } => {
                    uses.walk(value, Use::Copy, &held);
                }
                StmtKind::Store { addr, value, .. } => {
                    uses.walk(addr, Use::Other, &held);
                    uses.walk(value, Use::Copy, &held);
                }
                StmtKind::Call(call) => {
                    let Call { through, args, .. } = &**call;
                    if let Some(target) = through {
                        uses.walk(target, Use::Other, &held);
                    }
                    for argument in args.iter().flatten() {
                        uses.walk(argument, Use::Copy, &held);
                    }
                }
                _ => {
                    for operand in stmt.operands() {
                        uses.walk(operand, Use::Other, &held);
                    }
                }
            }
            copies.step(&mut held, Place { block, position }, stmt);
        }
    }
    uses.settled()
}

/// `blocks` whose returns read the float return register as well, where the code writes it:
/// what is computed for that alone is not dead.
fn with_float_returned(convention: Convention, blocks: &[Block]) -> Vec<Block> {
    let mut blocks = blocks.to_vec();
    let Some(slot) = convention.float_result() else {
        return blocks;
    };
    let mut stmts = blocks.iter().flat_map(|block| &block.stmts);
    if !stmts.any(|stmt| statement_writes_register(stmt, slot)) {
        return blocks;
    }
    for stmt in blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        if let StmtKind::Ret { value, .. } = &mut stmt.kind {
            let results = vec![value.clone(), Expr::reg(slot, 64)];
            *value = Expr::apply(Operation::Results, results);
        }
    }
    blocks
}

/// `ir` with the slots of its frame as variables.
fn kept_in_variables(mut ir: FunctionIr) -> FunctionIr {
    // A call whose arguments are not known would count as reading and writing the frame,
    // where a function may keep a double it was given. As values of two words, of which the
    // conventions pass that many in registers.
    for stmt in ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        if let Some(Call {
            args, convention, ..
        }) = stmt.call_mut()
        {
            args.get_or_insert_with(|| {
                let (pairs, _) = convention.arguments().as_chunks();
                pairs
                    .iter()
                    .map(|&[one, other]| {
                        crate::conventions::words::join(Expr::reg(one, 64), Expr::reg(other, 64))
                    })
                    .collect()
            });
        }
    }
    crate::passes::memory::promote_frame_slots(&mut ir);
    ir
}

/// The float whose bits the function returns in the general registers `low` and `high`: an
/// operation or a call made it on one path, and every other returns such a float too, a
/// constant or an argument as it came. `returned` tells the float a call returns so.
pub(super) fn result(
    isa: Isa,
    convention: Convention,
    blocks: &[Block],
    [low, high]: [RegisterIndex; 2],
    high_first: bool,
    returned: &dyn Fn(&Stmt) -> Option<Precision>,
) -> Option<Precision> {
    let mut ir = FunctionIr::new(isa, convention, blocks.to_vec());
    ir.big_endian = high_first;
    for stmt in ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        if let StmtKind::Ret { value, .. } = &mut stmt.kind {
            *value = crate::conventions::words::join(Expr::reg(low, 64), Expr::reg(high, 64));
        }
    }
    let ir = kept_in_variables(ir);
    let mut copies = analysis(
        |held: &mut Copies, _, stmt| {
            copy(held, stmt);
            if let Some(precision) = returned(stmt) {
                for output in stmt.call_outputs() {
                    if [low, high].contains(&output.register) {
                        let half = Half::Made(precision, output.register == high);
                        held.insert(output.dest.index, [half, Half::Unknown]);
                    }
                }
            }
        },
        either,
    );
    let taken = (0..)
        .zip(convention.arguments())
        .map(|(word, register)| (*register, [Half::Word(word), Half::Zero]))
        .collect();
    let entries = forward(
        &mut copies,
        &ir.code.blocks,
        &Cfg::normal(&ir.code.blocks),
        [(0, taken)],
    );
    let mut left: Option<Halves> = None;
    for (block, entry) in entries.into_iter().enumerate() {
        let Some(mut held) = entry else {
            continue;
        };
        for (position, stmt) in ir.code.blocks[block].stmts.iter().enumerate() {
            if let StmtKind::Ret { value, .. } = &stmt.kind {
                let halves = moved(value, &held)?;
                left = Some(left.map_or(halves, |left| one_of(left, halves)));
            }
            copies.step(&mut held, Place { block, position }, stmt);
        }
    }
    match left? {
        [Half::Made(Precision::Single, false), _] => Some(Precision::Single),
        [
            Half::Made(Precision::Double, false),
            Half::Made(Precision::Double, true),
        ] => Some(Precision::Double),
        _ => None,
    }
}

fn copy(held: &mut Copies, stmt: &Stmt) {
    let copied = match &stmt.kind {
        StmtKind::Assign { dest, value, .. } => {
            moved(value, held).map(|halves| (dest.index, halves))
        }
        _ => None,
    };
    for_each_write(stmt, |register| {
        held.remove(&register);
    });
    held.extend(copied);
}

fn common(known: &mut Copies, other: &Copies) -> bool {
    let before = known.len();
    known.retain(|register, halves| other.get(register) == Some(halves));
    known.len() != before
}

/// Joins what two paths leave in each register: a float made on one of them, where the
/// other moved a constant or an argument there.
fn either(known: &mut Copies, other: &Copies) -> bool {
    let before = known.clone();
    known.retain(|register, halves| {
        let Some(others) = other.get(register) else {
            return false;
        };
        *halves = one_of(*halves, *others);
        true
    });
    *known != before
}

/// What is known of a value that is `one` or `other`.
fn one_of(one: Halves, other: Halves) -> Halves {
    [0, 1].map(|half| match (one[half], other[half]) {
        (one, other) if one == other => one,
        (Half::Unknown, _) | (_, Half::Unknown) | (Half::Made(..), Half::Made(..)) => Half::Unknown,
        (made @ Half::Made(..), _) | (_, made @ Half::Made(..)) => made,
        _ => Half::Constant,
    })
}

fn computes_with_floats(expr: &Expr) -> bool {
    matches!(expr, Expr::Apply { op, .. } if op.argument_precision().is_some())
        || children(expr).into_iter().any(computes_with_floats)
}

/// Reads each argument on the stack from a variable, which holds its slot on entry, where a way
/// there leaves the slot as it was, and adds the words it reads a part of to `parts`.
fn name_loads(
    ir: &mut FunctionIr,
    first: i64,
    high_first: bool,
    parts: &mut BTreeSet<i64>,
) -> Copies {
    let frame = Frame::of(ir);
    let overwritten = overwritten(ir, &frame);
    let mut variables = ir.unused_variables();
    let mut named: BTreeMap<Slot, RegisterIndex> = BTreeMap::new();
    for (block, body) in ir.code.blocks.iter_mut().enumerate() {
        let (Some(mut state), Some(mut gone)) =
            (frame.entry(block).cloned(), overwritten[block].clone())
        else {
            continue;
        };
        for (position, stmt) in body.stmts.iter_mut().enumerate() {
            let original = stmt.clone();
            let mut name = |slot: Slot| {
                if slot.0 < first || words(slot).any(|word| gone.contains(&word)) {
                    return None;
                }
                if slot.0 % 4 != 0 || !matches!(slot.1, 4 | 8) {
                    parts.extend(words(slot));
                    return None;
                }
                if let Some(variable) = named.get(&slot) {
                    return Some(*variable);
                }
                let variable = variables.next()?;
                named.insert(slot, variable);
                Some(variable)
            };
            for operand in stmt.operands_mut() {
                name_loads_in(operand, &state, &mut name);
            }
            gone.extend(stored(&original, &state));
            state.step(Place { block, position }, &original);
        }
    }
    named
        .into_iter()
        .map(|((offset, width), variable)| {
            let [first, second] = [offset, offset + 4].map(Half::Word);
            let halves = match width {
                8 if high_first => [second, first],
                8 => [first, second],
                _ => [first, Half::Zero],
            };
            (variable, halves)
        })
        .collect()
}

/// The words of the stack that every way to each block writes.
fn overwritten(ir: &FunctionIr, frame: &Frame) -> Vec<Option<BTreeSet<i64>>> {
    let mut written: BTreeMap<(usize, usize), Vec<i64>> = BTreeMap::new();
    for (block, body) in ir.code.blocks.iter().enumerate() {
        let Some(mut state) = frame.entry(block).cloned() else {
            continue;
        };
        for (position, stmt) in body.stmts.iter().enumerate() {
            let words: Vec<i64> = stored(stmt, &state).collect();
            if !words.is_empty() {
                written.insert((block, position), words);
            }
            state.step(Place { block, position }, stmt);
        }
    }
    let mut writes = analysis(
        |gone: &mut BTreeSet<i64>, place: Place, _| {
            gone.extend(
                written
                    .get(&(place.block, place.position))
                    .into_iter()
                    .flatten(),
            );
        },
        |gone: &mut BTreeSet<i64>, other: &BTreeSet<i64>| {
            let before = gone.len();
            gone.retain(|word| other.contains(word));
            gone.len() != before
        },
    );
    let entry = [(0, BTreeSet::new())];
    forward(&mut writes, &ir.code.blocks, &Cfg::of(ir), entry)
}

/// The words of the stack `stmt` writes.
fn stored(stmt: &Stmt, state: &State) -> impl Iterator<Item = i64> + use<> {
    let slot = match &stmt.kind {
        StmtKind::Store { addr, width, .. } => state.stack(addr).map(|offset| (offset, *width)),
        _ => None,
    };
    slot.into_iter().flat_map(words)
}

fn name_loads_in(
    expr: &mut Expr,
    state: &State,
    name: &mut dyn FnMut(Slot) -> Option<RegisterIndex>,
) {
    if let Expr::Load { addr, width, .. } = expr
        && let Some(offset) = state.stack(addr)
        && let Some(variable) = name((offset, *width))
    {
        *expr = Expr::reg(variable, 64);
        return;
    }
    for child in children_mut(expr) {
        name_loads_in(child, state, name);
    }
}

fn words((offset, width): Slot) -> impl Iterator<Item = i64> {
    let last = offset + i64::from(width) - 1;
    (offset.div_euclid(4)..=last.div_euclid(4)).map(|word| word * 4)
}

/// The halves of `expr`, where it only moves argument words.
fn halves(expr: &Expr, held: &Copies) -> Option<Halves> {
    moved(expr, held).filter(|halves| halves.iter().any(|half| matches!(half, Half::Word(_))))
}

/// The halves of `expr`, where it only moves words, makes a float or is a constant. None
/// too where it mixes an argument word with something else.
fn moved(expr: &Expr, held: &Copies) -> Option<Halves> {
    match expr {
        Expr::Reg { index, width } => {
            let [low, high] = *held.get(index)?;
            match width {
                64.. => Some([low, high]),
                32 => Some([low, Half::Zero]),
                _ => None,
            }
        }
        Expr::Const(value, _) => Some([*value as u32, (*value >> 32) as u32].map(|half| {
            if half == 0 {
                Half::Zero
            } else {
                Half::Constant
            }
        })),
        Expr::Apply { op, .. } => match op.result_precision()? {
            Precision::Single => Some([Half::Made(Precision::Single, false), Half::Unknown]),
            Precision::Double => {
                Some([false, true].map(|high| Half::Made(Precision::Double, high)))
            }
        },
        Expr::Select(select) => Some(one_of(
            moved(&select.then, held)?,
            moved(&select.els, held)?,
        )),
        Expr::Bin { op, lhs, rhs, .. } => {
            let left = moved(lhs, held).unwrap_or([Half::Unknown; 2]);
            match (op, rhs.as_ref()) {
                (BinOp::And, Expr::Const(0xffff_ffff, _)) => Some([left[0], Half::Zero]),
                (BinOp::And, Expr::Const(0xffff_ffff_0000_0000, _)) => Some([Half::Zero, left[1]]),
                (BinOp::Shl, Expr::Const(32, _)) => Some([Half::Zero, left[0]]),
                (BinOp::Shr, Expr::Const(32, _)) => Some([left[1], Half::Zero]),
                (BinOp::Or, _) => {
                    let right = moved(rhs, held).unwrap_or([Half::Unknown; 2]);
                    let joined = [0, 1].map(|half| match (left[half], right[half]) {
                        (one, Half::Zero) | (Half::Zero, one) => Some(one),
                        (Half::Word(_), _) | (_, Half::Word(_)) => None,
                        _ => Some(Half::Unknown),
                    });
                    Some([joined[0]?, joined[1]?])
                }
                _ => None,
            }
        }
        _ => None,
    }
}

impl Uses {
    fn walk(&mut self, expr: &Expr, used: Use, held: &Copies) {
        if let Some(halves) = halves(expr, held) {
            let words = halves.into_iter().filter_map(|half| match half {
                Half::Word(word) => Some(word),
                _ => None,
            });
            let whole = match (used, halves) {
                (Use::Copy, _) => return,
                (Use::Float(Precision::Single), [Half::Word(word), Half::Zero | Half::Unknown]) => {
                    Some((word, 4))
                }
                (Use::Float(Precision::Double), [Half::Word(low), Half::Word(high)]) => {
                    let (first, second) = if self.high_first {
                        (high, low)
                    } else {
                        (low, high)
                    };
                    (first + 4 == second).then_some((first, 8))
                }
                _ => None,
            };
            match whole {
                Some((word, width)) => {
                    self.floats.entry(word).or_default().insert(width);
                }
                None => self.others.extend(words),
            }
            return;
        }
        let passed = match expr {
            Expr::Apply { op, .. } => op.argument_precision().map_or(Use::Other, Use::Float),
            // Halves and lanes are put together with these, and signs of floats changed.
            Expr::Bin {
                op: BinOp::And | BinOp::Or | BinOp::Xor | BinOp::Shl | BinOp::Shr,
                ..
            } => match used {
                Use::Float(_) => Use::Copy,
                used => used,
            },
            Expr::Select(select) => {
                let Select {
                    lhs,
                    rhs,
                    then,
                    els,
                    ..
                } = &**select;
                self.walk(lhs, Use::Other, held);
                self.walk(rhs, Use::Other, held);
                self.walk(then, used, held);
                self.walk(els, used, held);
                return;
            }
            _ => Use::Other,
        };
        for child in children(expr) {
            self.walk(child, passed, held);
        }
    }

    fn settled(self) -> BTreeMap<i64, Precision> {
        let reads: Vec<Slot> = self
            .floats
            .iter()
            .flat_map(|(offset, widths)| widths.iter().map(|width| (*offset, *width)))
            .collect();
        let apart = |one: &Slot, other: &Slot| {
            one == other
                || one.0 + i64::from(one.1) <= other.0
                || other.0 + i64::from(other.1) <= one.0
        };
        reads
            .iter()
            .filter(|read| {
                read.0 % 4 == 0
                    && words(**read).all(|word| !self.others.contains(&word))
                    && reads.iter().all(|other| apart(read, other))
            })
            .map(|(offset, width)| {
                let precision = if *width == 8 {
                    Precision::Double
                } else {
                    Precision::Single
                };
                (*offset, precision)
            })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_arch::arch::x86::RSP;
    use vlk_ir::ir::{Cond, RegRef};

    fn load(offset: u64, width: u8) -> Expr {
        Expr::load(
            Expr::bin(BinOp::Add, Expr::reg(RSP, 64), Expr::number(offset)),
            width,
        )
    }

    fn assign(index: RegisterIndex, value: Expr) -> Stmt {
        Stmt::assign(RegRef::new(index, 64), value)
    }

    /// A result the function leaves in memory.
    fn result(value: Expr) -> Stmt {
        Stmt::store(Expr::number(0x2000), value, 8)
    }

    fn found(stmts: Vec<Stmt>) -> Vec<(i64, Precision)> {
        let blocks = [Block { start: 0, stmts }];
        arguments(Isa::I386, Convention::Cdecl, &blocks, &[], false)
            .into_iter()
            .collect()
    }

    #[test]
    fn a_word_only_float_operations_compute_with_is_a_float() {
        let held = 40;
        let root = |precision, value| Expr::Apply {
            op: Operation::FloatSqrt(precision),
            args: Box::new([value]),
        };
        let whole = result(root(Precision::Double, Expr::reg(held, 64)));
        assert_eq!(
            found(vec![assign(held, load(4, 8)), whole.clone()]),
            [(4, Precision::Double)]
        );
        // Kept in memory as well, which any value may be.
        let kept = Stmt::store(Expr::number(0x1000), load(8, 4), 4);
        assert_eq!(
            found(vec![kept.clone(), assign(held, load(4, 8)), whole.clone()]),
            [(4, Precision::Double)]
        );
        assert_eq!(found(vec![kept.clone()]), []);
        // A callee declares it.
        let handed = |handed: &[(i64, Precision)]| {
            let blocks = [Block {
                start: 0,
                stmts: vec![kept.clone()],
            }];
            arguments(Isa::I386, Convention::Cdecl, &blocks, handed, false)
        };
        assert_eq!(
            handed(&[(4, Precision::Double)]),
            BTreeMap::from([(4, Precision::Double)])
        );
        let sum = Expr::bin(BinOp::Add, load(8, 4), Expr::number(1));
        assert_eq!(
            found(vec![assign(held, load(4, 8)), whole, result(sum)]),
            []
        );
        assert_eq!(
            found(vec![result(root(Precision::Single, load(12, 4)))]),
            [(12, Precision::Single)]
        );
    }

    /// Code compiled without optimization assigns to a parameter in its slot.
    #[test]
    fn a_word_is_an_argument_until_the_function_writes_it() {
        let root = Expr::Apply {
            op: Operation::FloatSqrt(Precision::Double),
            args: Box::new([load(4, 8)]),
        };
        let slot = Expr::bin(BinOp::Add, Expr::reg(RSP, 64), Expr::number(4));
        let written = Stmt::store(slot, Expr::reg(40, 64), 8);
        let sum = result(Expr::bin(BinOp::Add, load(4, 4), Expr::number(1)));
        let read = result(root);
        assert_eq!(
            found(vec![read.clone(), written.clone(), sum]),
            [(4, Precision::Double)]
        );
        assert_eq!(found(vec![written, read]), []);
    }

    #[test]
    fn a_word_a_loop_reads_and_writes_is_an_argument() {
        let slot = Expr::bin(BinOp::Add, Expr::reg(RSP, 64), Expr::number(4));
        let root = Expr::Apply {
            op: Operation::FloatSqrt(Precision::Double),
            args: Box::new([load(4, 8)]),
        };
        let done = Stmt::branch_if(Cond::Eq, 32, Expr::reg(1, 32), Expr::number(0), 0x30);
        let blocks = [
            (0, vec![assign(1, Expr::number(3))]),
            (0x10, vec![done]),
            (0x20, vec![Stmt::store(slot, root, 8), Stmt::branch(0x10)]),
            (0x30, vec![result(Expr::number(0))]),
        ]
        .map(|(start, stmts)| Block { start, stmts });
        assert_eq!(
            arguments(Isa::I386, Convention::Cdecl, &blocks, &[], false),
            BTreeMap::from([(4, Precision::Double)])
        );
    }

    /// `mtc1 $7, $f0; mthc1 $6, $f0` of a big-endian MIPS joins the third and fourth word.
    #[test]
    fn words_joined_from_two_registers_are_a_double() {
        let words = &Convention::O32.arguments()[2..];
        let [first, second] = [0, 1].map(|word| Expr::reg(words[word], 64));
        let float = |mask| Expr::bin(BinOp::And, Expr::reg(40, 64), Expr::number(mask));
        let word = |value| Expr::bin(BinOp::And, value, Expr::number(0xffff_ffff));
        let low = Expr::bin(BinOp::Or, float(!0xffff_ffff), word(second));
        let high = Expr::bin(BinOp::Shl, first.clone(), Expr::number(32));
        let root = Expr::Apply {
            op: Operation::FloatSqrt(Precision::Double),
            args: Box::new([Expr::reg(40, 64)]),
        };
        let mut stmts = vec![
            assign(40, low),
            assign(40, Expr::bin(BinOp::Or, float(0xffff_ffff), high)),
            result(root),
        ];
        let found = |stmts: &[Stmt]| {
            let blocks = [Block {
                start: 0,
                stmts: stmts.to_vec(),
            }];
            arguments(Isa::Mips32, Convention::O32, &blocks, &[], true)
        };
        assert_eq!(found(&stmts), BTreeMap::from([(8, Precision::Double)]));
        // One of the words is a number too.
        stmts.push(result(Expr::bin(BinOp::Add, first, Expr::number(1))));
        assert_eq!(found(&stmts), BTreeMap::new());
    }

    /// Code compiled without optimization keeps a double in its frame over a call.
    #[test]
    fn a_double_kept_in_the_frame_over_a_call_is_one() {
        let (sp, low) = (13, |value| {
            Expr::bin(BinOp::And, value, Expr::number(0xffff_ffff))
        });
        let at =
            |offset: i64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset as u64));
        let store = |offset, value, width| {
            Stmt::from(StmtKind::Store {
                addr: at(offset),
                value,
                width,
            })
        };
        let double = Expr::bin(
            BinOp::Or,
            low(Expr::reg(2, 64)),
            Expr::bin(BinOp::Shl, Expr::reg(3, 64), Expr::number(32)),
        );
        let kept = Expr::load(at(0), 8);
        let root = Expr::Apply {
            op: Operation::FloatSqrt(Precision::Double),
            args: Box::new([kept]),
        };
        let blocks = [Block {
            start: 0,
            stmts: vec![
                assign(sp, at(-16)),
                store(12, Expr::reg(0, 64), 4),
                store(0, double, 8),
                Call::new(vlk_types::types::CallKind::Invoke, Convention::Aapcs32).into(),
                result(root),
            ],
        }];
        assert_eq!(
            arguments(Isa::Arm32, Convention::Aapcs32, &blocks, &[], false),
            BTreeMap::from([(-8, Precision::Double)])
        );
    }

    /// `vmov r0, s0` after an operation returns a float, also where another path returns a
    /// constant or an argument. A word computed as a number is none.
    #[test]
    fn a_float_made_and_moved_to_the_result_register_is_returned() {
        let made = Expr::Apply {
            op: Operation::FloatSqrt(Precision::Single),
            args: Box::new([Expr::reg(40, 32)]),
        };
        let low = |value| Expr::bin(BinOp::And, value, Expr::number(0xffff_ffff));
        let float = vec![assign(41, low(made)), assign(0, low(Expr::reg(41, 64)))];
        let constant = vec![assign(0, Expr::number(0x3f80_0000))];
        let number = vec![assign(
            0,
            Expr::bin(BinOp::Add, Expr::reg(2, 64), Expr::number(1)),
        )];
        let of = |other: &[Stmt]| {
            let returning = |stmts: &[Stmt]| [stmts, &[Stmt::ret(Expr::reg(0, 32))]].concat();
            let branch = Stmt::brif(
                vlk_ir::ir::Cond::Eq,
                Expr::reg(3, 32),
                Expr::number(0),
                0x20,
            );
            let blocks = [
                (0, vec![branch]),
                (0x10, returning(&float)),
                (0x20, returning(other)),
            ]
            .map(|(start, stmts)| Block { start, stmts });
            super::result(
                Isa::Arm32,
                Convention::Aapcs32,
                &blocks,
                [0, 1],
                false,
                &|_| None,
            )
        };
        assert_eq!(of(&float), Some(Precision::Single));
        assert_eq!(of(&constant), Some(Precision::Single));
        assert_eq!(of(&[]), Some(Precision::Single));
        assert_eq!(of(&number), None);
    }
}
