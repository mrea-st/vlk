use super::{Changes, Fact, Ranges, decide, expression, refine, simplify};
use vlk_base::target::Isa;
use vlk_ir::ir::semantics::{evaluate, holds, mask};
use vlk_ir::ir::{BinOp, Block, Cond, Expr, FunctionIr, RegRef, Stmt};

/// A small deterministic generator, so a failure reproduces.
struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    /// Values of the kinds code holds: small counts, negatives, values
    /// near the edges of a width, masked fields and anything at all.
    fn value(&mut self, kind: u64) -> u64 {
        let raw = self.next();
        match kind % 6 {
            0 => raw % 16,
            1 => (raw % 16).wrapping_neg(),
            2 => (0x7fff_fff0 + raw % 32) & mask(32),
            3 => raw & 0xff0,
            4 => raw % 300,
            _ => raw,
        }
    }

    fn sample(&mut self) -> (Vec<u64>, Fact) {
        let kind = self.next();
        let count = 1 + self.next() % 5;
        let values: Vec<u64> = (0..count).map(|_| self.value(kind)).collect();
        let fact = values
            .iter()
            .map(|value| Fact::constant(*value))
            .reduce(Fact::join)
            .expect("at least one value");
        (values, fact)
    }
}

const OPERATIONS: [BinOp; 15] = [
    BinOp::Add,
    BinOp::Sub,
    BinOp::Mul,
    BinOp::MulHigh,
    BinOp::MulHighS,
    BinOp::And,
    BinOp::Or,
    BinOp::Xor,
    BinOp::Shl,
    BinOp::Shr,
    BinOp::Sar,
    BinOp::DivS,
    BinOp::ModS,
    BinOp::DivU,
    BinOp::ModU,
];

const WIDTHS: [u8; 4] = [8, 16, 32, 64];

#[test]
fn every_operation_keeps_the_values_it_can_produce() {
    let mut random = Random(0x9e37_79b9_7f4a_7c15);
    for round in 0..20_000 {
        let (left, left_fact) = random.sample();
        let (right, right_fact) = random.sample();
        let op = OPERATIONS[round % OPERATIONS.len()];
        let (left_width, right_width) = (
            WIDTHS[(random.next() % 4) as usize],
            WIDTHS[(random.next() % 4) as usize],
        );
        // The right operand is a constant half the time, as shifts and
        // divisors by a constant are.
        let constant = right.len() == 1 && random.next().is_multiple_of(2);
        let rhs = if constant {
            Expr::Const(right[0])
        } else {
            Expr::reg(2, right_width)
        };
        let expr = Expr::Bin {
            op,
            lhs: Box::new(Expr::reg(1, left_width)),
            rhs: Box::new(rhs),
        };
        let facts = |index: u16| if index == 1 { left_fact } else { right_fact };
        let fact =
            expression(&expr, &|index, bits| Some(facts(index).truncate(bits))).expect("defined");
        for a in &left {
            for b in &right {
                let registers = |index: u16| Some(if index == 1 { *a } else { *b });
                if let Some(value) = evaluate(&expr, &registers) {
                    assert!(
                        fact.contains(value),
                        "{op:?} of {a:#x}/{left_width} and {b:#x}/{right_width} is {value:#x}, \
                         outside {fact:x?} from {left_fact:x?} and {right_fact:x?}"
                    );
                }
            }
        }
    }
}

#[test]
fn extensions_and_truncations_keep_their_values() {
    let mut random = Random(0x2545_f491_4f6c_dd1d);
    for _ in 0..5_000 {
        let (values, fact) = random.sample();
        for bits in [1, 7, 8, 16, 31, 32, 63, 64] {
            let truncated = fact.truncate(bits);
            let extended = fact.sign_extend(bits);
            for value in &values {
                assert!(
                    truncated.contains(value & mask(bits)),
                    "{value:#x} to {bits}"
                );
                let sign = vlk_ir::ir::semantics::sign_extend(*value, bits) as u64;
                assert!(extended.contains(sign), "{value:#x} extended from {bits}");
            }
        }
    }
}

const CONDITIONS: [Cond; 14] = [
    Cond::Eq,
    Cond::Ne,
    Cond::Cs,
    Cond::Cc,
    Cond::Mi,
    Cond::Pl,
    Cond::Vs,
    Cond::Vc,
    Cond::Hi,
    Cond::Ls,
    Cond::Ge,
    Cond::Lt,
    Cond::Gt,
    Cond::Le,
];

#[test]
fn a_comparison_is_decided_and_narrowed_only_as_its_values_allow() {
    let mut random = Random(0x1234_5678_9abc_def1);
    for round in 0..20_000 {
        let (left, left_fact) = random.sample();
        let (right, right_fact) = random.sample();
        let cond = CONDITIONS[round % CONDITIONS.len()];
        let bits = u32::from(WIDTHS[(random.next() % 4) as usize]);
        let decided = decide(cond, left_fact, right_fact, bits);
        let narrowed = refine(cond, left_fact, right_fact, bits);
        for a in &left {
            for b in &right {
                let held = holds(cond, *a, *b, bits);
                if let Some(decided) = decided {
                    assert_eq!(held, decided, "{cond:?} {a:#x} {b:#x} at {bits}");
                }
                if held {
                    let narrowed = narrowed.unwrap_or_else(|| {
                        panic!("{cond:?} holds for {a:#x} {b:#x} at {bits}, narrowed to nothing")
                    });
                    assert!(
                        narrowed.contains(a & mask(bits)),
                        "{cond:?} {a:#x} {b:#x} at {bits}: {narrowed:x?}"
                    );
                }
            }
        }
    }
}

#[test]
fn a_fact_keeps_both_views_consistent() {
    // Bounds within one aligned block of 16 fix the bits above it.
    let fact = Fact::range(0x120, 0x12f).expect("not empty");
    assert_eq!(fact.zeros, !0x12f);
    assert_eq!(fact.ones, 0x120);
    // Known low bits raise the lower bound.
    let fact = Fact::new(0, 0b101, 0, 100).expect("not empty");
    assert_eq!(fact.lo, 0b101);
    assert!(Fact::new(1, 1, 0, 10).is_none());
    assert!(
        Fact::constant(4)
            .meet(Fact::range(5, 9).expect("range"))
            .is_none()
    );
}

fn assign(index: u16, value: Expr) -> Stmt {
    Stmt::Assign {
        dest: RegRef { index, width: 64 },
        value,
        at: None,
    }
}

fn function(blocks: Vec<Vec<Stmt>>) -> FunctionIr {
    let mut ir = FunctionIr::single_block(Isa::X86_64, Vec::new());
    ir.blocks = blocks
        .into_iter()
        .enumerate()
        .map(|(index, stmts)| Block {
            start: 0x10 * index as u64,
            stmts,
        })
        .collect();
    ir
}

fn brif(cond: Cond, lhs: Expr, rhs: Expr, target: u64) -> Stmt {
    Stmt::Brif {
        cond,
        lhs,
        rhs,
        target,
        at: None,
    }
}

fn ret(value: Expr) -> Stmt {
    Stmt::Ret { value, at: None }
}

const RDI: u16 = 7;

#[test]
fn the_true_edge_of_a_bounds_check_bounds_the_value() {
    // if (rdi < 8) return rdi & 0xf; return 0;
    let mut ir = function(vec![
        vec![brif(Cond::Cc, Expr::reg(RDI, 64), Expr::Const(8), 0x20)],
        vec![ret(Expr::Const(0))],
        vec![ret(Expr::bin(
            BinOp::And,
            Expr::reg(RDI, 64),
            Expr::Const(0xf),
        ))],
    ]);
    let changes = simplify(&mut ir);
    assert_eq!(changes.masks, 1, "{}", ir.render());
    assert!(
        matches!(
            &ir.blocks[2].stmts[0],
            Stmt::Ret {
                value: Expr::Reg { index: RDI, .. },
                ..
            }
        ),
        "{}",
        ir.render()
    );
    // The other side knows nothing of the low bits.
    assert!(matches!(
        &ir.blocks[1].stmts[0],
        Stmt::Ret {
            value: Expr::Const(0),
            ..
        }
    ));
}

#[test]
fn a_branch_the_bounds_decide_is_removed() {
    // if (rdi < 8) { if (rdi > 9) return 1; return 2; } return 0;
    let mut ir = function(vec![
        vec![brif(Cond::Cc, Expr::reg(RDI, 64), Expr::Const(8), 0x20)],
        vec![ret(Expr::Const(0))],
        vec![brif(Cond::Hi, Expr::reg(RDI, 64), Expr::Const(9), 0x40)],
        vec![ret(Expr::Const(2))],
        vec![ret(Expr::Const(1))],
    ]);
    let changes = simplify(&mut ir);
    assert_eq!(changes.branches, 1, "{}", ir.render());
    assert!(
        !ir.blocks[2]
            .stmts
            .iter()
            .any(|stmt| matches!(stmt, Stmt::Brif { .. })),
        "{}",
        ir.render()
    );
}

#[test]
fn a_signed_test_of_a_truth_value_is_a_test_for_zero() {
    let outcome = || Expr::Select {
        cond: Cond::Lt,
        lhs: Box::new(Expr::reg(RDI, 64)),
        rhs: Box::new(Expr::Const(8)),
        then: Box::new(Expr::Const(1)),
        els: Box::new(Expr::Const(0)),
    };
    for (cond, expected) in [(Cond::Gt, Cond::Ne), (Cond::Le, Cond::Eq)] {
        // if ((rdi < 8) > 0) return 1; return 0;
        let mut ir = function(vec![
            vec![brif(cond, outcome(), Expr::Const(0), 0x20)],
            vec![ret(Expr::Const(0))],
            vec![ret(Expr::Const(1))],
        ]);
        let changes = simplify(&mut ir);
        assert_eq!(changes.comparisons, 1, "{}", ir.render());
        assert!(
            matches!(&ir.blocks[0].stmts[0], Stmt::Brif { cond, .. } if *cond == expected),
            "{}",
            ir.render()
        );
    }
    // A value that may be two is not one.
    let mut ir = function(vec![
        vec![brif(
            Cond::Gt,
            Expr::bin(BinOp::And, Expr::reg(RDI, 64), Expr::Const(3)),
            Expr::Const(0),
            0x20,
        )],
        vec![ret(Expr::Const(0))],
        vec![ret(Expr::Const(1))],
    ]);
    assert_eq!(simplify(&mut ir).comparisons, 0, "{}", ir.render());
    // Nor is the rule for the unsigned or the strict negative test.
    for cond in [Cond::Lt, Cond::Ge, Cond::Hi] {
        let mut ir = function(vec![
            vec![brif(cond, outcome(), Expr::Const(0), 0x20)],
            vec![ret(Expr::Const(0))],
            vec![ret(Expr::Const(1))],
        ]);
        assert_eq!(simplify(&mut ir).comparisons, 0, "{}", ir.render());
    }
}

#[test]
fn a_bounds_check_through_an_offset_bounds_the_switch() {
    // v = (edi - 10) & 0xffffffff; if (v > 2) return 0; switch (edi) {10, 11, 12} default
    let index = Expr::reg(RDI, 32);
    let mut ir = function(vec![
        vec![
            assign(
                0,
                Expr::bin(
                    BinOp::And,
                    Expr::bin(BinOp::Sub, index.clone(), Expr::Const(10)),
                    Expr::Const(0xffff_ffff),
                ),
            ),
            brif(Cond::Hi, Expr::reg(0, 32), Expr::Const(2), 0x50),
        ],
        vec![Stmt::Switch {
            index,
            cases: vec![(10, 0x20), (11, 0x30), (12, 0x40), (13, 0x40)],
            default: Some(0x50),
            at: None,
        }],
        vec![ret(Expr::Const(1))],
        vec![ret(Expr::Const(2))],
        vec![ret(Expr::Const(3))],
        vec![ret(Expr::Const(0))],
    ]);
    let changes = simplify(&mut ir);
    assert_eq!((changes.cases, changes.defaults), (1, 1), "{}", ir.render());
    let Some(Stmt::Switch { cases, default, .. }) = ir.blocks[1].stmts.last() else {
        panic!("{}", ir.render());
    };
    assert_eq!(cases.len(), 3);
    assert_eq!(*default, None);
}

#[test]
fn a_counted_loop_leaves_its_bound() {
    // r0 = 0; do r0 += 1; while (r0 < 10); return r0 & 0xfff;
    let mut ir = function(vec![
        vec![assign(0, Expr::Const(0))],
        vec![
            assign(0, Expr::bin(BinOp::Add, Expr::reg(0, 64), Expr::Const(1))),
            brif(Cond::Cc, Expr::reg(0, 64), Expr::Const(10), 0x10),
        ],
        vec![ret(Expr::bin(
            BinOp::And,
            Expr::reg(0, 64),
            Expr::Const(0xfff),
        ))],
    ]);
    simplify(&mut ir);
    assert!(
        matches!(
            &ir.blocks[2].stmts[0],
            Stmt::Ret {
                value: Expr::Const(10),
                ..
            }
        ),
        "{}",
        ir.render()
    );
}

#[test]
fn a_tested_bit_is_known_past_the_test() {
    // if ((rdi & 1) == 0) return rdi & 1; return 5;
    let bit = Expr::bin(BinOp::And, Expr::reg(RDI, 64), Expr::Const(1));
    let mut ir = function(vec![
        vec![brif(Cond::Eq, bit.clone(), Expr::Const(0), 0x20)],
        vec![ret(Expr::Const(5))],
        vec![ret(bit)],
    ]);
    simplify(&mut ir);
    assert!(
        matches!(
            &ir.blocks[2].stmts[0],
            Stmt::Ret {
                value: Expr::Const(0),
                ..
            }
        ),
        "{}",
        ir.render()
    );
}

#[test]
fn a_mask_under_a_signed_comparison_keeps_its_width() {
    // if (rdi < 0x100) { if ((int8_t)(rdi & 0xff) < 0) return 1; } return 0;
    let mut ir = function(vec![
        vec![brif(Cond::Cc, Expr::reg(RDI, 64), Expr::Const(0x100), 0x20)],
        vec![ret(Expr::Const(0))],
        vec![brif(
            Cond::Lt,
            Expr::bin(BinOp::And, Expr::reg(RDI, 64), Expr::Const(0xff)),
            Expr::Const(0),
            0x40,
        )],
        vec![ret(Expr::Const(0))],
        vec![ret(Expr::Const(1))],
    ]);
    let changes = simplify(&mut ir);
    assert_eq!(changes, Changes::default(), "{}", ir.render());
}

#[test]
fn a_value_never_negative_needs_no_sign_extension() {
    // if (rdi < 100) return (int64_t)(int32_t)rdi; return 0;
    let mut ir = function(vec![
        vec![brif(Cond::Cc, Expr::reg(RDI, 64), Expr::Const(100), 0x20)],
        vec![ret(Expr::Const(0))],
        vec![ret(Expr::SignExtend {
            value: Box::new(Expr::reg(RDI, 64)),
            width: 4,
        })],
    ]);
    let changes = simplify(&mut ir);
    assert_eq!(changes.extensions, 1, "{}", ir.render());
}

#[test]
fn an_expression_alone_bounds_what_it_reads() {
    use super::of;
    let x = || Expr::reg(RDI, 64);
    assert_eq!(of(&Expr::bin(BinOp::Shr, x(), Expr::Const(60))).hi, 0xf);
    assert_eq!(of(&Expr::bin(BinOp::ModU, x(), Expr::Const(5))).hi, 4);
    assert_eq!(of(&Expr::reg(RDI, 8)).hi, 0xff);
    assert_eq!(
        of(&Expr::bin(BinOp::Shl, Expr::reg(RDI, 8), Expr::Const(4))).possible(),
        0xff0
    );
    assert_eq!(of(&x()), Fact::TOP);
}

#[test]
fn a_mask_that_gives_a_variable_its_width_stays() {
    // if (rdi < 8) { r0 = rdi & 0xff; return r0; } return 0;
    let mut ir = function(vec![
        vec![brif(Cond::Cc, Expr::reg(RDI, 64), Expr::Const(8), 0x20)],
        vec![ret(Expr::Const(0))],
        vec![
            assign(
                0,
                Expr::bin(BinOp::And, Expr::reg(RDI, 64), Expr::Const(0xff)),
            ),
            ret(Expr::reg(0, 64)),
        ],
    ]);
    let changes = simplify(&mut ir);
    assert_eq!(changes.masks, 0, "{}", ir.render());
}

#[test]
fn a_bound_on_the_low_half_of_a_register_bounds_that_half_only() {
    // if ((uint32_t)rdi > 6) return 0; return (uint32_t)rdi + rdi;
    let low = || Expr::bin(BinOp::And, Expr::reg(RDI, 64), Expr::Const(0xffff_ffff));
    let ir = function(vec![
        vec![brif(Cond::Hi, low(), Expr::Const(6), 0x20)],
        vec![ret(low())],
        vec![ret(Expr::Const(0))],
    ]);
    let ssa = crate::ssa::build(&ir).expect("ssa");
    let ranges = Ranges::solve(&ssa).expect("ranges");
    let Stmt::Ret { value, .. } = &ssa.ir.blocks[1].stmts[0] else {
        panic!("{}", ssa.ir.render());
    };
    let fact = ranges.eval(value, 1, 2).expect("a value");
    assert_eq!((fact.lo, fact.hi), (0, 6));
    let Expr::Bin { lhs: whole, .. } = value else {
        panic!("{}", ssa.ir.render());
    };
    let fact = ranges.eval(whole, 1, 2).expect("a value");
    assert_eq!(fact.hi >> 32, 0xffff_ffff, "the high half is not bounded");
    // The same read where the branch is not taken into account.
    let Stmt::Brif { lhs, .. } = &ssa.ir.blocks[0].stmts[0] else {
        panic!("{}", ssa.ir.render());
    };
    let fact = ranges.eval(lhs, 0, 2).expect("a value");
    assert_eq!((fact.lo, fact.hi), (0, 0xffff_ffff));
}

const WORD: vlk_types::types::Extension = vlk_types::types::Extension {
    bits: 32,
    width: 64,
    signed: true,
};

/// Every value a fact holds that an extension leaves as it is, the fact
/// narrowed by the extension holds too.
#[test]
fn an_extension_keeps_the_values_it_leaves_alone() {
    let mut random = Random(0x9e37_79b9_7f4a_7c15);
    for _ in 0..20_000 {
        let (values, fact) = random.sample();
        let bits = [8u8, 16, 32][(random.next() % 3) as usize];
        let width = if bits < 32 && random.next().is_multiple_of(2) {
            32
        } else {
            64
        };
        let extension = vlk_types::types::Extension {
            bits,
            width,
            signed: random.next().is_multiple_of(2),
        };
        let narrowed = fact.extended(extension);
        for value in values.iter().map(|value| extension.apply(*value)) {
            if fact.contains(value) {
                assert!(
                    narrowed.contains(value),
                    "{value:#x} {fact:?} {extension:?}"
                );
            }
        }
    }
    // A sign-extended word known not negative is below 2^31.
    let positive = Fact::range(1, i64::MAX as u64).unwrap();
    assert_eq!(
        positive.extended(WORD),
        Fact::range(1, 0x7fff_ffff).unwrap()
    );
    // A zero-extended byte is a byte.
    let byte = vlk_types::types::Extension {
        bits: 8,
        width: 64,
        signed: false,
    };
    assert_eq!(Fact::TOP.extended(byte), Fact::range(0, 0xff).unwrap());
    // Nothing is known of a sign-extended word that may have either sign.
    assert_eq!(Fact::TOP.extended(WORD), Fact::TOP);
}

/// `n - 1` for an `int` argument `n` tested positive is below 2^31, so the
/// mask that took its low word goes from a comparison with a 64-bit
/// counter; without the fact the argument's upper bits may be anything.
#[test]
fn a_guarded_extended_argument_needs_no_mask() {
    const N: u16 = 6;
    let bound = || {
        Expr::bin(
            BinOp::Add,
            Expr::bin(
                BinOp::And,
                Expr::bin(BinOp::Sub, Expr::reg(N, 64), Expr::Const(1)),
                Expr::Const(0xffff_ffff),
            ),
            Expr::Const(1),
        )
    };
    let make = || {
        function(vec![
            vec![brif(
                Cond::Le,
                Expr::SignExtend {
                    value: Box::new(Expr::reg(N, 32)),
                    width: 4,
                },
                Expr::Const(0),
                0x30,
            )],
            vec![brif(Cond::Ne, Expr::reg(RDI, 64), bound(), 0x30)],
            vec![ret(Expr::Const(1))],
            vec![ret(Expr::Const(0))],
        ])
    };
    let mut ir = make();
    ir.entry_extensions = [(N, WORD)].into();
    let changes = simplify(&mut ir);
    assert_eq!(changes.masks, 1, "{}", ir.render());
    let Stmt::Brif { rhs, .. } = &ir.blocks[1].stmts[0] else {
        panic!("{}", ir.render());
    };
    assert_eq!(
        *rhs,
        Expr::bin(
            BinOp::Add,
            Expr::bin(BinOp::Sub, Expr::reg(N, 64), Expr::Const(1)),
            Expr::Const(1),
        ),
        "{}",
        ir.render()
    );
    let mut ir = make();
    assert_eq!(simplify(&mut ir).masks, 0, "{}", ir.render());
}

/// A mask compared with a value narrower than 64 bits sets the width of
/// the comparison, and stays.
#[test]
fn a_mask_that_sets_the_width_of_a_comparison_stays() {
    // if (rdi < 8) { if (edi == (rdi & 0xffffffff) + 1) return 1; } return 0;
    let mut ir = function(vec![
        vec![brif(Cond::Cc, Expr::reg(RDI, 64), Expr::Const(8), 0x20)],
        vec![ret(Expr::Const(0))],
        vec![brif(
            Cond::Eq,
            Expr::reg(RDI, 32),
            Expr::bin(
                BinOp::Add,
                Expr::bin(BinOp::And, Expr::reg(RDI, 64), Expr::Const(0xffff_ffff)),
                Expr::Const(1),
            ),
            0x40,
        )],
        vec![ret(Expr::Const(0))],
        vec![ret(Expr::Const(1))],
    ]);
    assert_eq!(simplify(&mut ir).masks, 0, "{}", ir.render());
    // Compared with a 64-bit value, the comparison is as wide whatever the
    // mask's width.
    let Stmt::Brif { lhs, .. } = &mut ir.blocks[2].stmts[0] else {
        unreachable!()
    };
    *lhs = Expr::reg(RDI, 64);
    assert_eq!(simplify(&mut ir).masks, 1, "{}", ir.render());
}

/// A signed test of a word's sign extension bounds the word: past
/// `(int64_t)(int32_t)edi > 0`, `edi` is below 2^31.
#[test]
fn a_test_of_a_sign_extension_bounds_its_low_bits() {
    let mut ir = function(vec![
        vec![brif(
            Cond::Le,
            Expr::SignExtend {
                value: Box::new(Expr::reg(RDI, 32)),
                width: 4,
            },
            Expr::Const(0),
            0x20,
        )],
        vec![ret(Expr::bin(
            BinOp::And,
            Expr::reg(RDI, 32),
            Expr::Const(0x7fff_ffff),
        ))],
        vec![ret(Expr::Const(0))],
    ]);
    assert_eq!(simplify(&mut ir).masks, 1, "{}", ir.render());
    assert_eq!(ir.blocks[1].stmts[0], ret(Expr::reg(RDI, 32)));
}

/// A byte mask in a 64-bit sum compared with a 64-bit value goes where the
/// value masked is a byte, and stays where it may be wider, as the sum may
/// wrap: with `rsi` and `rdx` at 2^63, the mask of 256 decides the outcome.
#[test]
fn a_mask_in_a_compared_sum_goes_only_where_it_keeps_every_bit() {
    const RSI: u16 = 6;
    const RDX: u16 = 2;
    const RCX: u16 = 1;
    let sum = |operand: Expr| {
        Expr::bin(
            BinOp::Add,
            Expr::bin(BinOp::Add, Expr::reg(RSI, 64), operand),
            Expr::reg(RDX, 64),
        )
    };
    let masked = || Expr::bin(BinOp::And, Expr::reg(RCX, 64), Expr::Const(0xff));
    // if (rcx < limit) { if (rdi <= rsi + (rcx & 0xff) + rdx) return 1; } return 0;
    let make = |limit: u64| {
        function(vec![
            vec![brif(Cond::Cc, Expr::reg(RCX, 64), Expr::Const(limit), 0x20)],
            vec![ret(Expr::Const(0))],
            vec![brif(Cond::Ls, Expr::reg(RDI, 64), sum(masked()), 0x40)],
            vec![ret(Expr::Const(0))],
            vec![ret(Expr::Const(1))],
        ])
    };
    let mut ir = make(0x100);
    assert_eq!(simplify(&mut ir).masks, 1, "{}", ir.render());
    let Stmt::Brif { rhs, .. } = &ir.blocks[2].stmts[0] else {
        panic!("{}", ir.render());
    };
    assert_eq!(*rhs, sum(Expr::reg(RCX, 64)), "{}", ir.render());
    let mut ir = make(0x101);
    assert_eq!(simplify(&mut ir).masks, 0, "{}", ir.render());

    // At the wrap, the two sums differ only for a value the mask changes.
    let half = 1u64 << 63;
    let outcome = |operand: &Expr, rcx: u64| {
        let registers = |index: u16| match index {
            RSI | RDX => Some(half),
            RCX => Some(rcx),
            RDI => Some(1),
            _ => None,
        };
        let value = evaluate(&sum(operand.clone()), &registers).expect("a value");
        holds(Cond::Ls, 1, value, 64)
    };
    for rcx in [0, 1, 0xff] {
        assert_eq!(outcome(&masked(), rcx), outcome(&Expr::reg(RCX, 64), rcx));
    }
    assert_ne!(
        outcome(&masked(), 0x100),
        outcome(&Expr::reg(RCX, 64), 0x100)
    );
}
