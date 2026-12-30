use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Cond, Expr, FunctionIr, RegRef, Stmt, StmtKind};
use vlk_smt::smt::{self, Proofs};

const M: u64 = 0xffff_ffff;

/// The 64-bit arguments the cases join.
const A: RegisterIndex = 4;
const B: RegisterIndex = 6;

fn reg(index: RegisterIndex) -> Expr {
    Expr::reg(index, 64)
}

fn word(index: RegisterIndex) -> Expr {
    Expr::reg(index, 32)
}

fn bin(op: BinOp, lhs: Expr, rhs: Expr) -> Expr {
    Expr::inferred(op, lhs, rhs)
}

fn low(expr: Expr) -> Expr {
    bin(BinOp::And, expr, Expr::number(M))
}

fn high(expr: Expr) -> Expr {
    bin(BinOp::Shr, expr, Expr::number(32))
}

fn below(lhs: Expr, rhs: Expr) -> Expr {
    Expr::truth(Cond::Cc, lhs, rhs)
}

fn assign(index: RegisterIndex, value: Expr) -> Stmt {
    Stmt::assign(RegRef::new(index, 32), value)
}

/// `low | high << 32`, as a 32-bit target returns a 64-bit value.
fn joined(low: Expr, high: Expr) -> Stmt {
    Stmt::ret(bin(
        BinOp::Or,
        low,
        bin(BinOp::Shl, low_word(high), Expr::number(32)),
    ))
}

fn low_word(expr: Expr) -> Expr {
    bin(BinOp::And, expr, Expr::number(M))
}

/// `a + b` word by word, the carry the sum compared with an operand.
fn sum() -> Vec<Stmt> {
    vec![
        assign(10, low(reg(A))),
        assign(11, bin(BinOp::Add, word(10), low(reg(B)))),
        joined(
            word(11),
            bin(
                BinOp::Add,
                bin(BinOp::Add, high(reg(A)), high(reg(B))),
                below(word(11), word(10)),
            ),
        ),
    ]
}

/// `a + b` with the carry as a flag sets it: whether `b` exceeds `~a`,
/// with `b` as the sum less `a`.
fn flag_sum() -> Vec<Stmt> {
    vec![
        assign(11, bin(BinOp::Add, word(A), word(B))),
        joined(
            word(11),
            bin(
                BinOp::Add,
                bin(BinOp::Add, high(reg(A)), high(reg(B))),
                Expr::truth(
                    Cond::Hi,
                    bin(BinOp::Sub, word(11), word(A)),
                    bin(BinOp::Xor, word(A), Expr::number(M)),
                ),
            ),
        ),
    ]
}

/// `a - b` word by word, the borrow whether `a < b`.
fn difference() -> Vec<Stmt> {
    vec![
        assign(11, bin(BinOp::Sub, word(A), word(B))),
        joined(
            word(11),
            bin(
                BinOp::Sub,
                bin(BinOp::Sub, high(reg(A)), high(reg(B))),
                below(word(A), word(B)),
            ),
        ),
    ]
}

/// `a - b` as `a + !b` with a carry set where `a >= b`.
fn inverted_difference() -> Vec<Stmt> {
    vec![
        assign(11, bin(BinOp::Sub, word(A), word(B))),
        joined(
            word(11),
            bin(
                BinOp::Add,
                bin(
                    BinOp::Add,
                    bin(BinOp::Xor, high(reg(B)), Expr::number(M)),
                    high(reg(A)),
                ),
                Expr::truth(Cond::Cs, word(A), word(B)),
            ),
        ),
    ]
}

/// `-a`: zero less `a`, borrowing unless `a` is zero.
fn negation() -> Vec<Stmt> {
    vec![
        assign(11, bin(BinOp::Sub, Expr::number(0), word(A))),
        joined(
            word(11),
            bin(
                BinOp::Sub,
                bin(BinOp::Sub, Expr::number(0), high(reg(A))),
                below(Expr::number(0), word(A)),
            ),
        ),
    ]
}

/// `a * 3 + b`, the product as `(a << 1) + a`, and the high words added in
/// another order than the low ones.
fn scaled_sum() -> Vec<Stmt> {
    vec![
        assign(10, low(reg(A))),
        assign(12, high(reg(A))),
        assign(13, bin(BinOp::Shl, word(10), Expr::number(1))),
        assign(14, bin(BinOp::Add, word(13), word(10))),
        assign(
            15,
            bin(
                BinOp::Or,
                bin(BinOp::Shl, word(12), Expr::number(1)),
                bin(BinOp::Shr, word(10), Expr::number(31)),
            ),
        ),
        assign(16, bin(BinOp::Add, word(14), word(B))),
        assign(
            17,
            bin(
                BinOp::Add,
                bin(BinOp::Add, word(15), high(reg(B))),
                below(word(14), word(13)),
            ),
        ),
        joined(
            word(16),
            bin(
                BinOp::Add,
                bin(BinOp::Add, word(17), word(12)),
                below(word(16), word(14)),
            ),
        ),
    ]
}

/// `a + (int64_t)x` for a 32-bit `x`, whose high word is its sign.
fn signed_sum() -> Vec<Stmt> {
    vec![
        assign(11, bin(BinOp::Add, word(A), word(8))),
        joined(
            word(11),
            bin(
                BinOp::Add,
                bin(
                    BinOp::Add,
                    high(reg(A)),
                    bin(BinOp::Sar, word(8), Expr::number(31)),
                ),
                below(word(11), word(8)),
            ),
        ),
    ]
}

fn argument_word(offset: u64) -> Expr {
    Expr::load(
        bin(
            BinOp::Add,
            Expr::reg(vlk_arch::arch::stack_pointer(Isa::Mips32), 32),
            Expr::number(offset),
        ),
        4,
    )
}

/// `a + b` for an `a` passed on the stack.
fn stack_sum() -> Vec<Stmt> {
    vec![
        assign(10, argument_word(16)),
        assign(12, argument_word(20)),
        assign(11, bin(BinOp::Add, word(10), low(reg(B)))),
        joined(
            word(11),
            bin(
                BinOp::Add,
                bin(BinOp::Add, word(12), high(reg(B))),
                below(word(11), word(10)),
            ),
        ),
    ]
}

fn offset(base: Expr, offset: u64) -> Expr {
    bin(BinOp::Add, base, Expr::number(offset))
}

fn store(addr: Expr, value: Expr) -> Stmt {
    Stmt::store(addr, value, 4)
}

/// The register the low word of the stored sum is in.
const LOW: RegisterIndex = 11;

/// The words of `*r8 + b`, stored to `r9` one after the other.
fn stored_sum() -> Vec<Stmt> {
    vec![
        assign(10, Expr::load(reg(8), 4)),
        assign(12, Expr::load(offset(reg(8), 4), 4)),
        assign(LOW, bin(BinOp::Add, word(10), low(reg(B)))),
        store(reg(9), word(LOW)),
        store(offset(reg(9), 4), stored_high()),
        Stmt::ret(Expr::number(0)),
    ]
}

fn stored_high() -> Expr {
    bin(
        BinOp::Add,
        bin(BinOp::Add, word(12), high(reg(B))),
        below(word(LOW), word(10)),
    )
}

fn run(stmts: Vec<Stmt>) -> FunctionIr {
    let mut ir = FunctionIr::single_block(Isa::Mips32, stmts);
    super::join(&mut ir);
    ir
}

#[test]
fn a_loaded_word_that_stays_in_use_is_not_loaded_again() {
    let mut stmts = stored_sum();
    stmts.pop();
    stmts.push(Stmt::ret(word(12)));
    let ir = run(stmts);
    let (_, value) = joined_store(&ir).expect("one store of the sum");
    let words = bin(
        BinOp::Or,
        word(10),
        bin(BinOp::Shl, word(12), Expr::number(32)),
    );
    assert_eq!(*value, bin(BinOp::Add, words, reg(B)), "{}", ir.render());
    let ir = run(stored_sum());
    let (_, value) = joined_store(&ir).expect("one store of the sum");
    let whole = Expr::load(reg(8), 8);
    assert_eq!(*value, bin(BinOp::Add, whole, reg(B)), "{}", ir.render());
}

fn returned(ir: &FunctionIr) -> &Expr {
    ir.code.blocks[0]
        .stmts
        .iter()
        .find_map(|stmt| match &stmt.kind {
            StmtKind::Ret { value, .. } => Some(value),
            _ => None,
        })
        .expect("the case returns")
}

#[test]
fn the_words_of_a_sum_or_difference_join_into_it() {
    let add = |lhs, rhs| bin(BinOp::Add, lhs, rhs);
    let sub = |lhs, rhs| bin(BinOp::Sub, lhs, rhs);
    for (name, stmts, expected) in [
        ("sum", sum(), add(reg(A), reg(B))),
        ("flag sum", flag_sum(), add(reg(A), reg(B))),
        ("difference", difference(), sub(reg(A), reg(B))),
        (
            "inverted difference",
            inverted_difference(),
            sub(reg(A), reg(B)),
        ),
        ("negation", negation(), sub(Expr::number(0), reg(A))),
        (
            "scaled sum",
            scaled_sum(),
            add(
                add(bin(BinOp::Shl, reg(A), Expr::number(1)), reg(A)),
                reg(B),
            ),
        ),
        (
            "signed sum",
            signed_sum(),
            add(
                reg(A),
                Expr::SignExtend {
                    value: Box::new(word(8)),
                    width: 4,
                },
            ),
        ),
    ] {
        let ir = run(stmts);
        assert_eq!(returned(&ir), &expected, "{name}: {}", ir.render());
    }
}

#[test]
fn the_words_of_a_stack_argument_are_one_load_where_nothing_writes_them() {
    let ir = run(stack_sum());
    let Expr::Bin { lhs, .. } = returned(&ir) else {
        panic!("not joined: {}", ir.render());
    };
    assert!(
        matches!(lhs.as_ref(), Expr::Load { width: 8, addr, .. } if **addr == bin(
            BinOp::Add,
            Expr::reg(vlk_arch::arch::stack_pointer(Isa::Mips32), 32),
            Expr::number(16),
        )),
        "{}",
        ir.render()
    );
    let mut stored = stack_sum();
    stored.insert(
        2,
        Stmt::store(
            offset(
                Expr::reg(vlk_arch::arch::stack_pointer(Isa::Mips32), 32),
                20,
            ),
            Expr::number(0),
            4,
        ),
    );
    let before = stored.clone();
    let ir = run(stored);
    assert_eq!(ir.code.blocks[0].stmts, before, "{}", ir.render());
}

#[test]
fn words_that_are_not_one_operation_stay_as_they_are() {
    let mut cases = Vec::new();
    // The carry of another sum.
    let mut other = sum();
    other[2] = joined(
        word(11),
        bin(
            BinOp::Add,
            bin(BinOp::Add, high(reg(A)), high(reg(B))),
            below(word(10), word(11)),
        ),
    );
    cases.push(("reversed carry", other));
    // No carry at all.
    let mut carryless = sum();
    carryless[2] = joined(word(11), bin(BinOp::Add, high(reg(A)), high(reg(B))));
    cases.push(("no carry", carryless));
    // The high word of another value.
    let mut mixed = sum();
    mixed[2] = joined(
        word(11),
        bin(
            BinOp::Add,
            bin(BinOp::Add, high(reg(A)), high(reg(8))),
            below(word(11), word(10)),
        ),
    );
    cases.push(("other high word", mixed));
    // A word the register no longer holds where the value is joined.
    let mut reassigned = flag_sum();
    reassigned.insert(1, assign(A, Expr::number(5)));
    reassigned.insert(0, assign(A, reg(9)));
    cases.push(("reassigned operand", reassigned));
    for (name, stmts) in cases {
        let before = stmts.clone();
        let ir = run(stmts);
        assert_eq!(ir.code.blocks[0].stmts, before, "{name}: {}", ir.render());
    }
}

#[test]
fn the_stored_words_of_a_sum_are_one_store_of_it() {
    let ir = run(stored_sum());
    let stores: Vec<_> = ir.code.blocks[0]
        .stmts
        .iter()
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Store {
                addr, value, width, ..
            } => Some((addr, value, *width)),
            _ => None,
        })
        .collect();
    let loaded = Expr::load(reg(8), 8);
    assert_eq!(
        stores,
        [(&reg(9), &bin(BinOp::Add, loaded, reg(B)), 8)],
        "{}",
        ir.render()
    );
    // Memory changes after the loads, so the words cannot be read later.
    let mut written = stored_sum();
    written.insert(2, store(reg(7), Expr::number(0)));
    let before = written.clone();
    let ir = run(written);
    assert_eq!(ir.code.blocks[0].stmts, before, "{}", ir.render());
    // What is between the stores reads memory the second may write.
    let mut read = stored_sum();
    read.insert(4, assign(13, Expr::load(reg(7), 4)));
    let before = read.clone();
    let ir = run(read);
    assert_eq!(ir.code.blocks[0].stmts, before, "{}", ir.render());
}

/// `a + b` for an `a` passed on the stack, stored after a store through
/// another pointer.
fn stored_stack_sum() -> Vec<Stmt> {
    let mut stmts = stack_sum();
    let Some(Stmt {
        kind: StmtKind::Ret { value, .. },
        ..
    }) = stmts.pop()
    else {
        panic!("the sum is returned");
    };
    let Some((low, high)) = vlk_ir::ir::visit::halves(&value) else {
        panic!("the sum is returned as words");
    };
    let (low, high) = (low.clone(), high.clone());
    stmts.extend([
        store(offset(reg(9), 8), Expr::number(1)),
        store(reg(9), low),
        store(offset(reg(9), 4), high),
        Stmt::ret(Expr::number(0)),
    ]);
    stmts
}

#[test]
fn stores_through_other_pointers_leave_the_stack_arguments_as_they_are() {
    let ir = run(stored_stack_sum());
    let joined = ir.code.blocks[0].stmts.iter().any(|stmt| {
        matches!(&stmt.kind, StmtKind::Store { width: 8, value: Expr::Bin { lhs, .. }, .. }
            if matches!(lhs.as_ref(), Expr::Load { width: 8, .. }))
    });
    assert!(joined, "{}", ir.render());
    // Once the stack pointer is copied, another pointer may reach them.
    let mut escaped = stored_stack_sum();
    escaped.insert(
        0,
        assign(
            13,
            Expr::reg(vlk_arch::arch::stack_pointer(Isa::Mips32), 32),
        ),
    );
    let before = escaped.clone();
    let ir = run(escaped);
    assert_eq!(ir.code.blocks[0].stmts, before, "{}", ir.render());
}

#[test]
fn joined_words_compute_what_the_words_did() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for (name, stmts) in [
        ("sum", sum()),
        ("flag sum", flag_sum()),
        ("difference", difference()),
        ("inverted difference", inverted_difference()),
        ("negation", negation()),
        ("scaled sum", scaled_sum()),
        ("signed sum", signed_sum()),
        ("stack sum", stack_sum()),
    ] {
        let before = smt::returned(&stmts);
        let after = smt::returned(&run(stmts).code.blocks[0].stmts);
        proofs.predicate(format!("word arithmetic/{name}"), &before.term, &after.term);
    }
    // The stored value against the words the stores wrote.
    let mut words = stored_sum();
    words.truncate(3);
    words.push(joined(word(LOW), stored_high()));
    let before = smt::returned(&words);
    let mut joined_store: Vec<Stmt> = run(stored_sum()).code.blocks[0].stmts.clone();
    joined_store.retain(|stmt| !matches!(&stmt.kind, StmtKind::Ret { .. }));
    let Some(Stmt {
        kind: StmtKind::Store { value, .. },
        ..
    }) = joined_store.pop()
    else {
        panic!("the words are stored as one value");
    };
    joined_store.push(Stmt::ret(value));
    let after = smt::returned(&joined_store);
    proofs.predicate("word arithmetic/stored sum", &before.term, &after.term);
    proofs.check();
}

fn word_at(addr: Expr) -> Expr {
    Expr::load(addr, 4)
}

/// The stores of `r9[1] + b` to `r9[0]`, the high word first, their values
/// loading the words of `r9[1]` themselves, with `between` after the first.
fn stored_loads(between: Vec<Stmt>) -> Vec<Stmt> {
    let low = bin(BinOp::Add, word_at(offset(reg(9), 8)), low(reg(B)));
    let high = bin(
        BinOp::Add,
        bin(BinOp::Add, word_at(offset(reg(9), 12)), high(reg(B))),
        below(low.clone(), word_at(offset(reg(9), 8))),
    );
    let mut stmts = vec![store(offset(reg(9), 4), high)];
    stmts.extend(between);
    stmts.extend([store(reg(9), low), Stmt::ret(Expr::number(0))]);
    stmts
}

fn joined_store(ir: &FunctionIr) -> Option<(&Expr, &Expr)> {
    ir.code.blocks[0]
        .stmts
        .iter()
        .find_map(|stmt| match &stmt.kind {
            StmtKind::Store {
                addr,
                value,
                width: 8,
                ..
            } => Some((addr, value)),
            _ => None,
        })
}

#[test]
fn stores_join_only_where_nothing_between_touches_what_they_move() {
    let ir = run(stored_loads(Vec::new()));
    let loaded = Expr::load(offset(reg(9), 8), 8);
    assert_eq!(
        joined_store(&ir),
        Some((&reg(9), &bin(BinOp::Add, loaded, reg(B)))),
        "{}",
        ir.render()
    );
    for (name, between) in [
        // It reads the low word the joined store would write before it.
        ("read of the low word", vec![assign(13, word_at(reg(9)))]),
        // It changes a word the joined value loads.
        (
            "store to a loaded word",
            vec![store(offset(reg(9), 8), Expr::number(0))],
        ),
        // It may not go on to the second store.
        ("unknown instruction", vec![Stmt::unsupported("unknown")]),
    ] {
        let stmts = stored_loads(between);
        let before = stmts.clone();
        let ir = run(stmts);
        assert_eq!(ir.code.blocks[0].stmts, before, "{name}: {}", ir.render());
    }
}

#[test]
fn stack_words_of_two_arguments_stay_two() {
    let param = |offset, size| vlk_types::types::StackParam {
        offset,
        size,
        name: format!("a{offset}"),
        ty: if size == 8 {
            vlk_types::types::CType::U64
        } else {
            vlk_types::types::CType::U32
        },
        position: 0,
    };
    for (params, joined) in [
        (vec![param(16, 8)], true),
        (vec![param(16, 4), param(20, 4)], false),
    ] {
        let mut ir = FunctionIr::single_block(Isa::Mips32, stack_sum());
        ir.declaration.stack_params = params;
        super::join(&mut ir);
        assert_eq!(
            matches!(returned(&ir), Expr::Bin { op: BinOp::Add, .. }),
            joined,
            "{}",
            ir.render()
        );
    }
}

#[test]
fn stores_through_a_loaded_pointer_join_only_where_the_first_leaves_the_pointer() {
    // The first store may write the pointer the second address loads.
    let mut stmts = stored_sum();
    for stmt in &mut stmts {
        if let StmtKind::Store { addr, .. } = &mut stmt.kind {
            *addr = match std::mem::replace(addr, Expr::number(0)) {
                Expr::Bin { rhs, .. } => bin(BinOp::Add, word_at(reg(9)), *rhs),
                _ => word_at(reg(9)),
            };
        }
    }
    let before = stmts.clone();
    let ir = run(stmts);
    assert_eq!(ir.code.blocks[0].stmts, before, "{}", ir.render());
}

#[test]
fn long_chains_of_equal_shape_are_told_apart_at_once() {
    // Two values squared 60 times, from different registers, and a carry that
    // compares one with the other.
    let mut stmts = Vec::new();
    let chain = |first: RegisterIndex, from: Expr, stmts: &mut Vec<Stmt>| {
        stmts.push(assign(first, from));
        for index in first + 1..first + 60 {
            let half = word(index - 1);
            stmts.push(assign(index, bin(BinOp::Mul, half.clone(), half)));
        }
        word(first + 59)
    };
    let one = chain(100, low(reg(A)), &mut stmts);
    let other = chain(200, low(reg(B)), &mut stmts);
    stmts.push(assign(11, bin(BinOp::Add, one, word(8))));
    stmts.push(joined(
        word(11),
        bin(BinOp::Add, high(reg(A)), below(word(11), other)),
    ));
    let before = stmts.clone();
    assert_eq!(run(stmts).code.blocks[0].stmts, before);
}

/// What a call that lists `args` after `stmts` passes, where the pair of words at `first` may be
/// one value, and whether that leaves its list open.
fn passed(
    mut stmts: Vec<Stmt>,
    args: Vec<Expr>,
    first: usize,
    left_out: bool,
) -> (Vec<Expr>, bool) {
    let convention = vlk_types::types::Convention::Aapcs32;
    let call = vlk_ir::ir::Call {
        args: Some(args),
        ..vlk_ir::ir::Call::to(0x1000, convention)
    };
    stmts.push(Stmt::from(call).with_origin(Some(0x10)));
    stmts.push(Stmt::ret(Expr::number(0)));
    let mut ir = FunctionIr::single_block(Isa::Arm32, stmts);
    let pair = vlk_ir::ir::WordPair { first, left_out };
    ir.calls.word_pairs.insert(0x10, vec![pair]);
    super::join(&mut ir);
    let mut calls = ir.code.blocks[0].stmts.iter().filter_map(Stmt::call);
    let call = calls.next().expect("the call");
    (call.args.clone().expect("its arguments"), call.undecided)
}

#[test]
fn a_call_passes_the_words_of_one_value_as_that_value() {
    let count = || Expr::number(1);
    let halves = || vec![count(), word(9), low(reg(A)), high(reg(A))];
    // The register before them may be left out, or be an argument of its own.
    assert_eq!(
        passed(Vec::new(), halves(), 2, true),
        (vec![count(), reg(A)], true)
    );
    let kept = (vec![count(), word(9), reg(A)], false);
    assert_eq!(passed(Vec::new(), halves(), 2, false), kept);
    // One of the constants takes two words, which only the convention tells.
    let after_wide = vec![count(), count(), word(9), low(reg(A)), high(reg(A))];
    assert_eq!(
        passed(Vec::new(), after_wide, 3, true),
        (vec![count(), count(), word(9), reg(A)], true)
    );
    // The sum reads registers that the call overwrites.
    let mut stmts = flag_sum();
    let Some(StmtKind::Ret { value, .. }) = stmts.pop().map(|stmt| stmt.kind) else {
        unreachable!("the sum is returned");
    };
    let (sum, carried) = vlk_ir::ir::visit::halves(&value).expect("two words");
    let args = vec![count(), word(9), sum.clone(), carried.clone()];
    let whole = bin(BinOp::Add, reg(A), reg(B));
    assert_eq!(passed(stmts, args, 2, true), (vec![count(), whole], true));
    let signed = Expr::SignExtend {
        value: Box::new(word(2)),
        width: 4,
    };
    let sign = low(Expr::op(BinOp::Sar, 32, word(2), Expr::number(31)));
    let args = vec![count(), word(9), word(2), sign];
    assert_eq!(
        passed(Vec::new(), args, 2, true),
        (vec![count(), signed], true)
    );
    // Nothing tells of two constants or two words in memory.
    let load = |at| Expr::load(offset(word(8), at), 4);
    for (one, other) in [
        (Expr::number(2), Expr::number(0)),
        (word(9), Expr::number(0)),
        (load(0), load(4)),
        (word(9), word(10)),
        (high(reg(A)), low(reg(A))),
    ] {
        let args = vec![count(), word(9), one, other];
        assert_eq!(passed(Vec::new(), args.clone(), 2, true), (args, false));
    }
}
