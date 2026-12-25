use super::*;
use rustc_hash::FxHashMap;
use std::collections::BTreeMap;
use vlk_base::target::Isa;
use vlk_eval::eval::{self, Outcome, Setup};
use vlk_ir::ir::Block;
use vlk_ir::ir::visit::statement_reads;
use vlk_smt::smt::{self, Proofs};

const COUNT: u16 = 8;
const BASE: u16 = 9;
const LIST: u16 = 10;
const STEP: u16 = 11;
const POINTER: u16 = VARIABLE_BASE + 1;
const END: u16 = VARIABLE_BASE + 2;
const SUM: u16 = VARIABLE_BASE + 3;
const VALUE: u16 = VARIABLE_BASE + 4;

fn reg(index: u16, width: u8) -> Expr {
    Expr::reg(index, width)
}

fn add(lhs: Expr, rhs: Expr) -> Expr {
    Expr::bin(BinOp::Add, lhs, rhs)
}

fn constant(value: u64) -> Expr {
    Expr::number(value)
}

fn assign(index: u16, width: u8, value: Expr) -> Stmt {
    Stmt::assign(RegRef { index, width }, value)
}

fn brif(cond: Cond, lhs: Expr, rhs: Expr, target: u64) -> Stmt {
    Stmt::brif(cond, lhs, rhs, target)
}

fn ret(value: Expr) -> Stmt {
    Stmt::ret(value)
}

fn function(blocks: Vec<Vec<Stmt>>) -> FunctionIr {
    let mut ir = FunctionIr::single_block(Isa::X86_64, Vec::new());
    ir.code.blocks = blocks
        .into_iter()
        .enumerate()
        .map(|(start, stmts)| Block {
            start: start as u64,
            stmts,
        })
        .collect();
    ir
}

/// The shape of a 32-bit list walked with a pointer: the loop stores the
/// advanced pointer to the list, reads the word before it, and stops at the
/// start plus four times the count.
fn words32() -> FunctionIr {
    let mask32 = 0xffff_ffff;
    function(vec![
        vec![
            assign(SUM, 32, constant(0)),
            brif(Cond::Eq, reg(COUNT, 32), constant(0), 3),
        ],
        vec![
            assign(POINTER, 32, add(reg(BASE, 32), constant(4))),
            assign(
                END,
                32,
                add(
                    reg(POINTER, 32),
                    Expr::bin(
                        BinOp::And,
                        Expr::bin(BinOp::Shl, reg(COUNT, 32), constant(2)),
                        constant(mask32),
                    ),
                ),
            ),
        ],
        vec![
            Stmt::store(reg(LIST, 64), reg(POINTER, 32), 4),
            assign(
                VALUE,
                32,
                Expr::Load {
                    addr: Box::new(Expr::bin(
                        BinOp::And,
                        add(reg(POINTER, 32), constant(0xffff_ffff_ffff_fffc)),
                        constant(mask32),
                    )),
                    width: 4,
                    signed: false,
                },
            ),
            assign(POINTER, 32, add(reg(POINTER, 32), constant(4))),
            assign(SUM, 32, add(reg(VALUE, 32), reg(SUM, 32))),
            brif(Cond::Ne, reg(POINTER, 32), reg(END, 32), 2),
        ],
        vec![ret(reg(SUM, 32))],
    ])
}

/// A 64-bit walk whose end counts the steps after the first as the low
/// word of the count less one, as a sign-extending machine computes it.
fn doubles64() -> FunctionIr {
    let rest = Expr::bin(
        BinOp::Shr,
        Expr::bin(
            BinOp::Shl,
            add(reg(COUNT, 64), constant(u64::MAX)),
            constant(32),
        ),
        constant(29),
    );
    function(vec![
        vec![
            assign(SUM, 64, constant(0)),
            brif(Cond::Eq, reg(COUNT, 32), constant(0), 3),
        ],
        vec![
            assign(POINTER, 64, add(reg(BASE, 64), constant(8))),
            assign(END, 64, add(add(rest, reg(POINTER, 64)), constant(8))),
        ],
        vec![
            assign(
                VALUE,
                64,
                Expr::Load {
                    addr: Box::new(add(reg(POINTER, 64), constant(0xffff_ffff_ffff_fff8))),
                    width: 8,
                    signed: false,
                },
            ),
            assign(POINTER, 64, add(reg(POINTER, 64), constant(8))),
            assign(SUM, 64, add(reg(SUM, 64), reg(VALUE, 64))),
            brif(Cond::Ne, reg(POINTER, 64), reg(END, 64), 2),
        ],
        vec![ret(reg(SUM, 64))],
    ])
}

/// A loop that tests before it steps, by `step` bytes from the start to
/// the start plus `step` times the count.
fn tested_first(step: u64, compared: Cond) -> FunctionIr {
    let scaled = Expr::bin(BinOp::Mul, reg(COUNT, 64), constant(step));
    function(vec![
        vec![
            assign(SUM, 64, constant(0)),
            assign(POINTER, 64, reg(BASE, 64)),
            assign(END, 64, add(reg(POINTER, 64), scaled)),
        ],
        vec![brif(compared, reg(POINTER, 64), reg(END, 64), 3)],
        vec![
            assign(
                SUM,
                64,
                add(
                    reg(SUM, 64),
                    Expr::Load {
                        addr: Box::new(reg(POINTER, 64)),
                        width: 2,
                        signed: true,
                    },
                ),
            ),
            assign(POINTER, 64, add(reg(POINTER, 64), constant(step))),
            Stmt::branch(1),
        ],
        vec![ret(reg(SUM, 64))],
    ])
}

fn run(ir: &FunctionIr, registers: &[(u16, u64)]) -> Outcome {
    eval::run(
        ir,
        &Setup {
            seed: 7,
            convention: eval::Convention {
                arguments: &[],
                clobbered: &[],
            },
            registers,
            memory: &[],
            step_limit: 1 << 16,
        },
    )
}

fn rewritten(ir: &FunctionIr) -> FunctionIr {
    let mut changed = ir.clone();
    count_stepped_loops(&mut changed);
    changed
}

/// The rewrite leaves no read of the stepped value in the loop, and every
/// run returns what it did before.
fn same_runs(before: &FunctionIr, inputs: &[[(u16, u64); 3]]) -> FunctionIr {
    let after = rewritten(before);
    assert_ne!(stmts(&after), stmts(before), "{}", before.render());
    for registers in inputs {
        let expected = run(before, registers);
        assert!(
            matches!(expected, Outcome::Return { .. }),
            "{expected:?} for {registers:?}"
        );
        assert_eq!(run(&after, registers), expected, "{}", after.render());
    }
    after
}

fn loop_test(ir: &FunctionIr) -> (Expr, Expr, u16, u8) {
    ir.code
        .blocks
        .iter()
        .filter_map(|block| match block.stmts.last() {
            Some(Stmt {
                kind:
                    StmtKind::Brif {
                        lhs: lhs @ Expr::Reg { index, width },
                        rhs,
                        ..
                    },
                ..
            }) if *index > SUM => Some((lhs.clone(), rhs.clone(), *index, *width)),
            _ => None,
        })
        .next()
        .expect("a test of the counter")
}

#[test]
fn a_32_bit_walk_counts_its_words_modulo_the_words_the_pointer_holds() {
    let before = words32();
    let inputs: Vec<[(u16, u64); 3]> = [1u64, 2, 5, 9]
        .iter()
        .flat_map(|count| {
            [0x1000u64, 0xffff_fff0, 0x8000_0004]
                .map(|base| [(COUNT, *count), (BASE, base), (LIST, 0x4_0000)])
        })
        .collect();
    let after = same_runs(&before, &inputs);
    let (_, bound, counter, width) = loop_test(&after);
    assert_eq!(width, 32);
    // The pointer holds 32 bits, so the end matches every 2^30 words.
    assert_eq!(
        bound,
        add(
            Expr::bin(
                BinOp::And,
                Expr::bin(BinOp::Sub, reg(COUNT, 32), constant(1)),
                constant(0x3fff_ffff)
            ),
            constant(1)
        )
    );
    let rendered = after.render();
    let reads_end = after
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| statement_reads(stmt).contains(&END));
    assert!(!reads_end, "{rendered}");
    assert!(counter > VALUE);
}

#[test]
fn a_64_bit_walk_counts_up_to_its_widened_count() {
    let before = doubles64();
    let inputs: Vec<[(u16, u64); 3]> = [1u64, 3, 0xffff_ffff_0000_0004]
        .iter()
        .map(|count| [(COUNT, *count), (BASE, 0x7000), (LIST, 0)])
        .collect();
    let after = same_runs(&before, &inputs);
    let (_, bound, _, width) = loop_test(&after);
    assert_eq!(width, 64);
    // The widened count less one fits in 32 bits: the pointer cannot wrap
    // before it, so the bound needs no mask of its own.
    assert_eq!(
        bound,
        add(
            Expr::bin(
                BinOp::And,
                add(reg(COUNT, 64), constant(u64::MAX)),
                constant(0xffff_ffff)
            ),
            constant(1)
        )
    );
    // The start is a register and an offset: reads index from them.
    let reads_pointer = after.code.blocks[2]
        .stmts
        .iter()
        .any(|stmt| statement_reads(stmt).contains(&POINTER));
    assert!(!reads_pointer, "{}", after.render());
}

#[test]
fn a_loop_that_tests_first_starts_its_count_at_zero() {
    for step in [2u64, 6, 0xffff_ffff_ffff_fffe] {
        let before = tested_first(step, Cond::Eq);
        let inputs: Vec<[(u16, u64); 3]> = [0u64, 1, 4, 7]
            .iter()
            .map(|count| [(COUNT, *count), (BASE, 0x9000), (LIST, 0)])
            .collect();
        let after = same_runs(&before, &inputs);
        let (_, bound, _, _) = loop_test(&after);
        assert!(!statement_reads(&brif(Cond::Eq, bound, constant(0), 0)).contains(&POINTER));
    }
}

#[test]
fn loops_whose_pointer_form_carries_meaning_keep_it() {
    let mut cases = Vec::new();
    // Ordered tests of a stepped pointer change their outcome where it wraps.
    cases.push(tested_first(2, Cond::Cc));
    // The test stays in the loop when the values are equal.
    let mut stays = tested_first(2, Cond::Eq);
    if let Some(Stmt {
        kind: StmtKind::Brif { cond, target, .. },
        ..
    }) = stays.code.blocks[1].stmts.last_mut()
    {
        *cond = Cond::Ne;
        *target = 3;
    }
    cases.push(stays);
    // The end is read after the loop.
    let mut kept_end = doubles64();
    kept_end.code.blocks[3].stmts = vec![ret(add(reg(SUM, 64), reg(END, 64)))];
    cases.push(kept_end);
    // The pointer is read after the loop.
    let mut kept_pointer = doubles64();
    kept_pointer.code.blocks[3].stmts = vec![ret(reg(POINTER, 64))];
    cases.push(kept_pointer);
    // The step is not a constant.
    let mut variable = doubles64();
    variable.code.blocks[2].stmts[1] = assign(POINTER, 64, add(reg(POINTER, 64), reg(STEP, 64)));
    cases.push(variable);
    // Two steps in one pass.
    let mut twice = doubles64();
    twice.code.blocks[2]
        .stmts
        .insert(1, assign(POINTER, 64, add(reg(POINTER, 64), constant(8))));
    cases.push(twice);
    // The end does not come from the start.
    let mut elsewhere = doubles64();
    elsewhere.code.blocks[1].stmts[1] = assign(END, 64, add(reg(STEP, 64), constant(8)));
    cases.push(elsewhere);
    // The step is not a whole multiple of what the end adds.
    let mut uneven = doubles64();
    uneven.code.blocks[1].stmts[1] = assign(END, 64, add(reg(POINTER, 64), constant(12)));
    cases.push(uneven);
    // The end is read from memory each time.
    let mut loaded = doubles64();
    loaded.code.blocks[1].stmts[1] = assign(
        END,
        64,
        Expr::Load {
            addr: Box::new(reg(LIST, 64)),
            width: 8,
            signed: false,
        },
    );
    cases.push(loaded);
    // A value the loop reads changes in it.
    let mut changed = doubles64();
    changed.code.blocks[2]
        .stmts
        .insert(0, assign(COUNT, 64, add(reg(COUNT, 64), constant(1))));
    cases.push(changed);
    for case in cases {
        assert_eq!(stmts(&rewritten(&case)), stmts(&case), "{}", case.render());
    }
}

/// Symbolic registers, with the counter as r60.
fn symbolic(counter: u16) -> BTreeMap<u16, String> {
    BTreeMap::from([(counter, "r60".to_string())])
}

fn condition(
    cond: Cond,
    width: u8,
    lhs: &Expr,
    rhs: &Expr,
    registers: &BTreeMap<u16, String>,
) -> String {
    smt::condition(
        cond,
        &smt::value(lhs, registers).term,
        &smt::value(rhs, registers).term,
        u32::from(width),
    )
}

/// The rewritten test holds at a count exactly where the pointer reaches
/// the end, for every count from the first the test sees to the bound, and
/// the counter holds the bound without wrapping.
#[test]
fn smt_the_counted_test_matches_the_pointer_test() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    // (function, pointer start, step, the count the test first sees)
    let cases: Vec<(&str, FunctionIr, Expr, u64, u64, Expr)> = vec![
        (
            "words32",
            words32(),
            Expr::bin(
                BinOp::And,
                add(reg(BASE, 32), constant(4)),
                constant(0xffff_ffff),
            ),
            4,
            1,
            Expr::bin(
                BinOp::And,
                add(
                    Expr::bin(
                        BinOp::And,
                        add(reg(BASE, 32), constant(4)),
                        constant(0xffff_ffff),
                    ),
                    Expr::bin(
                        BinOp::And,
                        Expr::bin(BinOp::Shl, reg(COUNT, 32), constant(2)),
                        constant(0xffff_ffff),
                    ),
                ),
                constant(0xffff_ffff),
            ),
        ),
        (
            "doubles64",
            doubles64(),
            add(reg(BASE, 64), constant(8)),
            8,
            1,
            add(
                add(
                    Expr::bin(
                        BinOp::Shr,
                        Expr::bin(
                            BinOp::Shl,
                            add(reg(COUNT, 64), constant(u64::MAX)),
                            constant(32),
                        ),
                        constant(29),
                    ),
                    add(reg(BASE, 64), constant(8)),
                ),
                constant(8),
            ),
        ),
        (
            "halves",
            tested_first(2, Cond::Eq),
            reg(BASE, 64),
            2,
            0,
            add(
                reg(BASE, 64),
                Expr::bin(BinOp::Mul, reg(COUNT, 64), constant(2)),
            ),
        ),
        (
            "sixes",
            tested_first(6, Cond::Eq),
            reg(BASE, 64),
            6,
            0,
            add(
                reg(BASE, 64),
                Expr::bin(BinOp::Mul, reg(COUNT, 64), constant(6)),
            ),
        ),
        (
            "backwards",
            tested_first(0xffff_ffff_ffff_fffe, Cond::Eq),
            reg(BASE, 64),
            0xffff_ffff_ffff_fffe,
            0,
            add(
                reg(BASE, 64),
                Expr::bin(BinOp::Mul, reg(COUNT, 64), constant(0xffff_ffff_ffff_fffe)),
            ),
        ),
    ];
    for (name, before, start, step, first, end) in cases {
        let after = rewritten(&before);
        let (counted, bound, counter, width) = loop_test(&after);
        let registers = symbolic(counter);
        let Some((cond, compared)) =
            before
                .code
                .blocks
                .iter()
                .find_map(|block| match block.stmts.last() {
                    Some(Stmt {
                        kind:
                            StmtKind::Brif {
                                lhs: Expr::Reg { index, .. },
                                cond,
                                width,
                                ..
                            },
                        ..
                    }) if *index == POINTER => Some((*cond, *width)),
                    _ => None,
                })
        else {
            panic!("{name}: no pointer test");
        };
        // The pointer after `count` steps, as the original loop holds it.
        let count = reg(counter, width);
        let pointer = add(start, Expr::bin(BinOp::Mul, count.clone(), constant(step)));
        let old = condition(cond, compared, &pointer, &end, &registers);
        let new = condition(cond, compared, &counted, &bound, &registers);
        let count_term = smt::value(&count, &registers).term;
        let bound_term = smt::value(&bound, &registers).term;
        let range = format!(
            "(and (bvule {} {count_term}) (bvule {count_term} {bound_term}))",
            smt::constant(first)
        );
        proofs.predicate(
            format!("{name}: exit"),
            &format!("(and {range} {old})"),
            &format!("(and {range} {new})"),
        );
        proofs.predicate(
            format!("{name}: bound fits the counter"),
            &format!(
                "(bvule {bound_term} {})",
                smt::constant(mask(u32::from(width)))
            ),
            "true",
        );
        // Off by one, the test would leave a pass early.
        let early = Expr::bin(BinOp::Sub, bound, constant(1));
        proofs.counterexample(
            format!("{name}: a bound one lower differs"),
            &format!("(and {range} {old})"),
            &format!(
                "(and {range} {})",
                condition(cond, compared, &counted, &early, &registers)
            ),
        );
    }
    proofs.check();
}

/// Each read of the pointer in the loop becomes the start plus the step
/// times the counter, equal in the bits the read keeps.
#[test]
fn smt_the_indexed_reads_match_the_pointer() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    let before = words32();
    let after = rewritten(&before);
    let (_, _, counter, width) = loop_test(&after);
    let registers = symbolic(counter);
    let count = reg(counter, width);
    let start = Expr::bin(
        BinOp::And,
        add(reg(BASE, 32), constant(4)),
        constant(0xffff_ffff),
    );
    let pointer = Expr::bin(
        BinOp::And,
        add(start, Expr::bin(BinOp::Shl, count, constant(2))),
        constant(0xffff_ffff),
    );
    let mut original = BTreeMap::new();
    original.insert(POINTER, smt::value(&pointer, &registers).term);
    original.insert(counter, "r60".to_string());
    let loop_body = |ir: &FunctionIr| ir.code.blocks[2].stmts.clone();
    for (old, new) in loop_body(&before).iter().zip(loop_body(&after).iter()) {
        let (old, new, bits) = match (old, new) {
            (
                Stmt {
                    kind:
                        StmtKind::Store {
                            value: old, width, ..
                        },
                    ..
                },
                Stmt {
                    kind: StmtKind::Store { value: new, .. },
                    ..
                },
            ) => (old, new, u32::from(*width) * 8),
            (
                Stmt {
                    kind:
                        StmtKind::Assign {
                            value: Expr::Load { addr: old, .. },
                            ..
                        },
                    ..
                },
                Stmt {
                    kind:
                        StmtKind::Assign {
                            value: Expr::Load { addr: new, .. },
                            ..
                        },
                    ..
                },
            ) => (old.as_ref(), new.as_ref(), 64),
            _ => continue,
        };
        proofs.predicate(
            format!("{old:?}"),
            &smt::low(&smt::value(old, &original).term, bits),
            &smt::low(&smt::value(new, &registers).term, bits),
        );
    }
    proofs.check();
}

fn stmts(ir: &FunctionIr) -> Vec<Vec<Stmt>> {
    ir.code
        .blocks
        .iter()
        .map(|block| block.stmts.clone())
        .collect()
}

/// A walk entered only when a 32-bit count is above zero, whose end adds
/// the sign-extended count of steps: the count bounds the trip, so the
/// bound needs no mask.
fn guarded() -> FunctionIr {
    let widened = Expr::SignExtend {
        value: Box::new(reg(COUNT, 64)),
        width: 4,
    };
    function(vec![
        vec![
            assign(SUM, 64, constant(0)),
            brif(Cond::Le, reg(COUNT, 32), constant(0), 3),
        ],
        vec![
            assign(POINTER, 64, add(reg(BASE, 64), constant(8))),
            assign(
                END,
                64,
                add(
                    reg(POINTER, 64),
                    Expr::bin(BinOp::Mul, widened, constant(0x18)),
                ),
            ),
        ],
        vec![
            assign(
                SUM,
                64,
                add(
                    reg(SUM, 64),
                    Expr::Load {
                        addr: Box::new(reg(POINTER, 64)),
                        width: 8,
                        signed: false,
                    },
                ),
            ),
            assign(POINTER, 64, add(reg(POINTER, 64), constant(0x18))),
            brif(Cond::Ne, reg(POINTER, 64), reg(END, 64), 2),
        ],
        vec![ret(reg(SUM, 64))],
    ])
}

#[test]
fn a_guard_that_bounds_the_count_leaves_the_bound_unmasked() {
    let before = guarded();
    let inputs: Vec<[(u16, u64); 3]> = [1u64, 4, 0xffff_ffff_0000_0003, 0x8000_0000]
        .iter()
        .map(|count| [(COUNT, *count), (BASE, 0x5000), (LIST, 0)])
        .collect();
    let after = same_runs(&before, &inputs);
    let (_, bound, _, _) = loop_test(&after);
    assert_eq!(
        bound,
        Expr::SignExtend {
            value: Box::new(reg(COUNT, 64)),
            width: 4,
        }
    );
    // So does a guard on the low word under a mask.
    let mut masked = guarded();
    masked.code.blocks[0].stmts[1] = brif(
        Cond::Le,
        Expr::bin(BinOp::And, reg(COUNT, 64), constant(0xffff_ffff)),
        constant(0),
        3,
    );
    let (_, bound, _, _) = loop_test(&same_runs(&masked, &inputs));
    assert_eq!(
        bound,
        Expr::SignExtend {
            value: Box::new(reg(COUNT, 64)),
            width: 4,
        }
    );
    // And a guard on its sign extension, compared with a constant that
    // extends the same: the low word orders as the extension does.
    let mut extended = guarded();
    extended.code.blocks[0].stmts[1] = brif(
        Cond::Ge,
        constant(0),
        Expr::SignExtend {
            value: Box::new(reg(COUNT, 32)),
            width: 4,
        },
        3,
    );
    let (_, bound, _, _) = loop_test(&same_runs(&extended, &inputs));
    assert_eq!(
        bound,
        Expr::SignExtend {
            value: Box::new(reg(COUNT, 64)),
            width: 4,
        }
    );
    // A constant the extension never equals says nothing of the low word.
    let mut beyond = guarded();
    beyond.code.blocks[0].stmts[1] = brif(
        Cond::Le,
        Expr::SignExtend {
            value: Box::new(reg(COUNT, 32)),
            width: 4,
        },
        constant(0xffff_ffff),
        3,
    );
    let (_, bound, _, _) = loop_test(&rewritten(&beyond));
    assert!(
        matches!(bound, Expr::Bin { op: BinOp::Add, .. }),
        "{bound:?}"
    );
    // Without the guard the count may wrap the pointer: the bound keeps
    // the mask of the steps that fit.
    let mut unguarded = guarded();
    unguarded.code.blocks[0].stmts.pop();
    let (_, bound, _, _) = loop_test(&rewritten(&unguarded));
    assert!(
        matches!(bound, Expr::Bin { op: BinOp::Add, .. }),
        "{bound:?}"
    );
    assert_ne!(
        bound,
        Expr::SignExtend {
            value: Box::new(reg(COUNT, 64)),
            width: 4,
        }
    );
}

#[test]
fn a_count_the_abi_extends_needs_no_mask_past_a_guard_on_its_register() {
    let mut before = guarded();
    before.code.blocks[0].stmts[1] = brif(Cond::Le, reg(COUNT, 64), constant(0), 3);
    before.code.blocks[1].stmts[1] = assign(
        END,
        64,
        add(
            reg(POINTER, 64),
            Expr::bin(BinOp::Mul, reg(COUNT, 64), constant(0x18)),
        ),
    );
    let (_, bound, _, _) = loop_test(&rewritten(&before));
    assert_ne!(bound, reg(COUNT, 64));
    before.declaration.entry_extensions = [(
        COUNT,
        vlk_types::types::Extension {
            bits: 32,
            width: 64,
            signed: true,
        },
    )]
    .into();
    let (_, bound, _, _) = loop_test(&rewritten(&before));
    assert_eq!(bound, reg(COUNT, 64));
}

/// `first` with its returning last block dropped, so that it goes on into `second`, whose
/// blocks follow and whose variables are renamed apart.
fn chained(mut first: FunctionIr, second: FunctionIr) -> FunctionIr {
    first.code.blocks.pop();
    let offset = first.code.blocks.len() as u64;
    let renamed: FxHashMap<u16, u16> = [POINTER, END, SUM, VALUE]
        .into_iter()
        .map(|variable| (variable, variable + 0x10))
        .collect();
    for mut block in second.code.blocks {
        block.start += offset;
        for stmt in &mut block.stmts {
            crate::passes::coalesce::rename(stmt, &renamed);
            if let StmtKind::Brif { target, .. } = &mut stmt.kind {
                *target += offset;
            }
        }
        first.code.blocks.push(block);
    }
    first
}

#[test]
fn a_loop_whose_rewrite_fails_leaves_the_next_one_counted() {
    // The first walk reads its pointer whole while it steps it at 64 bits from a 32-bit
    // start, which no count rewrites.
    let mut failing = words32();
    failing.code.blocks[2].stmts[0] = Stmt::store(reg(LIST, 64), reg(POINTER, 64), 8);
    failing.code.blocks[2].stmts[2] = assign(POINTER, 64, add(reg(POINTER, 64), constant(4)));
    let ir = chained(failing, doubles64());
    let first = candidates(&ir).swap_remove(0);
    assert_eq!(first.exit.0, 2);
    let mut unchanged = ir.clone();
    assert!(!first.apply(&mut unchanged));
    let after = rewritten(&ir);
    assert_eq!(stmts(&after)[..3], stmts(&ir)[..3]);
    let Some(Stmt {
        kind: StmtKind::Brif { lhs, .. },
        ..
    }) = after.code.blocks[5].stmts.last()
    else {
        panic!("{}", after.render());
    };
    assert!(
        !matches!(lhs, Expr::Reg { index, .. } if *index == POINTER + 0x10),
        "{}",
        after.render()
    );
}
