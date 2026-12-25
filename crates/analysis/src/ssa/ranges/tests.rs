use super::{Changes, Fact, MAX_GUARD_DEPTH, Ranges, decide, expression, refine, simplify};
use crate::testing::{self, assign};
use vlk_base::target::Isa;
use vlk_ir::ir::semantics::{evaluate, holds, mask};
use vlk_ir::ir::{BinOp, Cond, Expr, FunctionIr, Origin, Stmt, StmtKind};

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
            Expr::number(right[0])
        } else {
            Expr::reg(2, right_width)
        };
        let expr = Expr::unfolded(op, Expr::reg(1, left_width), rhs);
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
fn a_fact_gives_each_value_it_allows_in_order() {
    let fact = Fact {
        zeros: !0b1_0110,
        ones: 0b10,
        lo: 3,
        hi: 0b1_0101,
        ..Fact::TOP
    };
    assert_eq!(fact.values().collect::<Vec<_>>(), [0b110, 0b1_0010]);
    // The largest value of all ends them.
    let last = Fact {
        lo: u64::MAX - 1,
        ..Fact::TOP
    };
    assert_eq!(last.values().collect::<Vec<_>>(), [u64::MAX - 1, u64::MAX]);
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

#[test]
fn join_and_meet_bound_the_values_of_both_facts() {
    let mut random = Random(0x0123_4567_89ab_cdef);
    for _ in 0..20_000 {
        let (left, left_fact) = random.sample();
        let (right, right_fact) = random.sample();
        let joined = left_fact.join(right_fact);
        assert_eq!(joined, right_fact.join(left_fact));
        let met = left_fact.meet(right_fact);
        assert_eq!(met, right_fact.meet(left_fact));
        for value in left.iter().chain(&right).copied() {
            assert!(
                joined.contains(value),
                "{value:#x} outside {joined:x?}, the join of {left_fact:x?} and {right_fact:x?}"
            );
            let in_both = left_fact.contains(value) && right_fact.contains(value);
            assert_eq!(
                met.is_some_and(|met| met.contains(value)),
                in_both,
                "{value:#x} and {met:x?}, the meet of {left_fact:x?} and {right_fact:x?}"
            );
        }
    }
}

fn function(blocks: Vec<Vec<Stmt>>) -> FunctionIr {
    testing::function(Isa::X86_64, blocks)
}

fn brif(cond: Cond, lhs: Expr, rhs: Expr, target: u64) -> Stmt {
    Stmt::brif(cond, lhs, rhs, target)
}

fn ret(value: Expr) -> Stmt {
    Stmt::ret(value)
}

const RDI: u16 = 7;

/// Boundary values for `rdi`: small numbers, the edges of each width and
/// both signs.
const INPUTS: [u64; 13] = [
    0,
    1,
    7,
    8,
    9,
    0x7f,
    0x80,
    0xff,
    0x100,
    0x7fff_ffff,
    0x8000_0000,
    1 << 63,
    u64::MAX,
];

fn run(ir: &FunctionIr, rdi: u64) -> vlk_eval::eval::Outcome {
    vlk_eval::eval::run(
        ir,
        &vlk_eval::eval::Setup {
            seed: 0,
            convention: vlk_eval::eval::Convention {
                arguments: &[],
                clobbered: &[],
            },
            registers: &[(RDI, rdi)],
            memory: &[],
            step_limit: 256,
        },
    )
}

#[test]
fn range_simplification_makes_only_the_changes_the_bounds_prove() {
    let none = Changes::default();
    let truth = || {
        Expr::choice(
            Cond::Lt,
            Expr::reg(RDI, 64),
            Expr::number(8),
            Expr::number(1),
            Expr::number(0),
        )
    };
    // if (truth cond 0) return 1; return 0;
    let tested = |cond: Cond, value: Expr| {
        function(vec![
            vec![brif(cond, value, Expr::number(0), 0x20)],
            vec![ret(Expr::number(0))],
            vec![ret(Expr::number(1))],
        ])
    };
    // if (rdi < bound) return value; return 0;
    let below = |bound: u64, value: Expr| {
        function(vec![
            vec![brif(
                Cond::Cc,
                Expr::reg(RDI, 64),
                Expr::number(bound),
                0x20,
            )],
            vec![ret(Expr::number(0))],
            vec![ret(value)],
        ])
    };
    // if (rdi < 8) { if (lhs == (rdi & 0xffffffff) + 1) return 1; } return 0;
    let compared_with_a_mask = |lhs: Expr| {
        function(vec![
            vec![brif(Cond::Cc, Expr::reg(RDI, 64), Expr::number(8), 0x20)],
            vec![ret(Expr::number(0))],
            vec![brif(
                Cond::Eq,
                lhs,
                Expr::bin(
                    BinOp::Add,
                    Expr::bin(BinOp::And, Expr::reg(RDI, 64), Expr::number(0xffff_ffff)),
                    Expr::number(1),
                ),
                0x40,
            )],
            vec![ret(Expr::number(0))],
            vec![ret(Expr::number(1))],
        ])
    };
    let index = Expr::reg(RDI, 32);
    // rdi * 4 >> by
    let shifted = |by: u64| {
        let product = Expr::bin(BinOp::Mul, Expr::reg(RDI, 64), Expr::number(4));
        Expr::bin(BinOp::Shr, product, Expr::number(by))
    };
    let rows: Vec<(&str, FunctionIr, Changes)> = vec![
        (
            "a product that cannot wrap is shifted back",
            below(8, shifted(2)),
            Changes { shifts: 1, ..none },
        ),
        (
            "a product that may wrap keeps its shift",
            below(1 << 63, shifted(2)),
            none,
        ),
        (
            "a mask the true edge of a bounds check makes redundant",
            below(
                8,
                Expr::bin(BinOp::And, Expr::reg(RDI, 64), Expr::number(0xf)),
            ),
            Changes { masks: 1, ..none },
        ),
        (
            "a branch the bounds decide",
            function(vec![
                vec![brif(Cond::Cc, Expr::reg(RDI, 64), Expr::number(8), 0x20)],
                vec![ret(Expr::number(0))],
                vec![brif(Cond::Hi, Expr::reg(RDI, 64), Expr::number(9), 0x40)],
                vec![ret(Expr::number(2))],
                vec![ret(Expr::number(1))],
            ]),
            Changes {
                branches: 1,
                ..none
            },
        ),
        (
            "a truth value tested greater than zero",
            tested(Cond::Gt, truth()),
            Changes {
                comparisons: 1,
                ..none
            },
        ),
        (
            "a truth value tested at most zero",
            tested(Cond::Le, truth()),
            Changes {
                comparisons: 1,
                ..none
            },
        ),
        (
            "a value that may be two tested greater than zero",
            tested(
                Cond::Gt,
                Expr::bin(BinOp::And, Expr::reg(RDI, 64), Expr::number(3)),
            ),
            none,
        ),
        (
            "a truth value tested below zero, which it never is",
            tested(Cond::Lt, truth()),
            Changes {
                branches: 1,
                ..none
            },
        ),
        (
            "a truth value tested at least zero, which it always is",
            tested(Cond::Ge, truth()),
            Changes {
                branches: 1,
                ..none
            },
        ),
        (
            "a truth value tested above zero unsigned, which keeps its comparison",
            tested(Cond::Hi, truth()),
            none,
        ),
        (
            "a bounds check through an offset before a switch",
            function(vec![
                vec![
                    assign(
                        0,
                        Expr::bin(
                            BinOp::And,
                            Expr::bin(BinOp::Sub, index.clone(), Expr::number(10)),
                            Expr::number(0xffff_ffff),
                        ),
                    ),
                    brif(Cond::Hi, Expr::reg(0, 32), Expr::number(2), 0x50),
                ],
                vec![Stmt {
                    at: None,
                    kind: StmtKind::Switch {
                        width: 64,
                        index,
                        cases: vec![(10, 0x20), (11, 0x30), (12, 0x40), (13, 0x40)],
                        default: Some(0x50),
                        open: false,
                    },
                }],
                vec![ret(Expr::number(1))],
                vec![ret(Expr::number(2))],
                vec![ret(Expr::number(3))],
                vec![ret(Expr::number(0))],
            ]),
            Changes {
                cases: 1,
                defaults: 1,
                ..none
            },
        ),
        (
            "the counter a counted loop leaves",
            function(vec![
                vec![assign(0, Expr::number(0))],
                vec![
                    assign(0, Expr::bin(BinOp::Add, Expr::reg(0, 64), Expr::number(1))),
                    brif(Cond::Cc, Expr::reg(0, 64), Expr::number(10), 0x10),
                ],
                vec![ret(Expr::bin(
                    BinOp::And,
                    Expr::reg(0, 64),
                    Expr::number(0xfff),
                ))],
            ]),
            Changes {
                constants: 1,
                ..none
            },
        ),
        (
            "a bit known past its test",
            {
                let bit = Expr::bin(BinOp::And, Expr::reg(RDI, 64), Expr::number(1));
                function(vec![
                    vec![brif(Cond::Eq, bit.clone(), Expr::number(0), 0x20)],
                    vec![ret(Expr::number(5))],
                    vec![ret(bit)],
                ])
            },
            Changes { masks: 1, ..none },
        ),
        (
            "a mask under a signed byte comparison",
            function(vec![
                vec![brif(
                    Cond::Cc,
                    Expr::reg(RDI, 64),
                    Expr::number(0x100),
                    0x20,
                )],
                vec![ret(Expr::number(0))],
                vec![brif(
                    Cond::Lt,
                    Expr::bin(BinOp::And, Expr::reg(RDI, 64), Expr::number(0xff)),
                    Expr::number(0),
                    0x40,
                )],
                vec![ret(Expr::number(0))],
                vec![ret(Expr::number(1))],
            ]),
            Changes { masks: 1, ..none },
        ),
        (
            "a sign extension of a value never negative",
            below(
                100,
                Expr::SignExtend {
                    value: Box::new(Expr::reg(RDI, 64)),
                    width: 4,
                },
            ),
            Changes {
                extensions: 1,
                ..none
            },
        ),
        (
            "a mask that gives a variable its width",
            function(vec![
                vec![brif(Cond::Cc, Expr::reg(RDI, 64), Expr::number(8), 0x20)],
                vec![ret(Expr::number(0))],
                vec![
                    assign(
                        0,
                        Expr::bin(BinOp::And, Expr::reg(RDI, 64), Expr::number(0xff)),
                    ),
                    ret(Expr::reg(0, 64)),
                ],
            ]),
            none,
        ),
        (
            "a mask under a comparison of its width",
            compared_with_a_mask(Expr::reg(RDI, 32)),
            Changes { masks: 1, ..none },
        ),
        (
            "a mask compared with a 64-bit value",
            compared_with_a_mask(Expr::reg(RDI, 64)),
            Changes { masks: 1, ..none },
        ),
        (
            "a mask of a word tested positive through its sign extension",
            function(vec![
                vec![brif(
                    Cond::Le,
                    Expr::SignExtend {
                        value: Box::new(Expr::reg(RDI, 32)),
                        width: 4,
                    },
                    Expr::number(0),
                    0x20,
                )],
                vec![ret(Expr::bin(
                    BinOp::And,
                    Expr::reg(RDI, 32),
                    Expr::number(0x7fff_ffff),
                ))],
                vec![ret(Expr::number(0))],
            ]),
            Changes { masks: 1, ..none },
        ),
    ];
    for (name, before, expected) in rows {
        let mut after = before.clone();
        assert_eq!(simplify(&mut after), expected, "{name}: {}", after.render());
        for rdi in INPUTS {
            assert_eq!(run(&after, rdi), run(&before, rdi), "{name}: rdi {rdi:#x}");
        }
        assert_eq!(simplify(&mut after), none, "{name}: a second run");
    }
}

#[test]
fn an_expression_alone_bounds_what_it_reads() {
    use super::of;
    let x = || Expr::reg(RDI, 64);
    assert_eq!(of(&Expr::bin(BinOp::Shr, x(), Expr::number(60))).hi, 0xf);
    assert_eq!(of(&Expr::bin(BinOp::ModU, x(), Expr::number(5))).hi, 4);
    assert_eq!(of(&Expr::reg(RDI, 8)).hi, 0xff);
    assert_eq!(
        of(&Expr::bin(BinOp::Shl, Expr::reg(RDI, 8), Expr::number(4))).possible(),
        0xff0
    );
    assert_eq!(of(&x()), Fact::TOP);
}

#[test]
fn a_bound_on_the_low_half_of_a_register_bounds_that_half_only() {
    // if ((uint32_t)rdi > 6) return 0; return (uint32_t)rdi + rdi;
    let low = || Expr::bin(BinOp::And, Expr::reg(RDI, 64), Expr::number(0xffff_ffff));
    let ir = function(vec![
        vec![brif(Cond::Hi, low(), Expr::number(6), 0x20)],
        vec![ret(low())],
        vec![ret(Expr::number(0))],
    ]);
    let ssa = crate::ssa::build(&ir).expect("ssa");
    let ranges = Ranges::solve(&ssa);
    let StmtKind::Ret { value, .. } = &ssa.ir.code.blocks[1].stmts[0].kind else {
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
    let StmtKind::Brif { lhs, .. } = &ssa.ir.code.blocks[0].stmts[0].kind else {
        panic!("{}", ssa.ir.render());
    };
    let fact = ranges.eval(lhs, 0, 2).expect("a value");
    assert_eq!((fact.lo, fact.hi), (0, 0xffff_ffff));
}

#[test]
fn a_bound_on_a_few_bits_of_a_register_holds_where_they_are_taken_again() {
    // if ((rdi & 7) >= 7) return 0; return rdi & 7;
    let low = || Expr::bin(BinOp::And, Expr::reg(RDI, 64), Expr::number(7));
    let ir = function(vec![
        vec![brif(Cond::Cs, low(), Expr::number(7), 0x20)],
        vec![ret(low())],
        vec![ret(Expr::number(0))],
    ]);
    let ssa = crate::ssa::build(&ir).expect("ssa");
    let ranges = Ranges::solve(&ssa);
    let StmtKind::Ret { value, .. } = &ssa.ir.code.blocks[1].stmts[0].kind else {
        panic!("{}", ssa.ir.render());
    };
    let fact = ranges.eval(value, 1, 2).expect("a value");
    assert_eq!((fact.lo, fact.hi), (0, 6));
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
                Expr::bin(BinOp::Sub, Expr::reg(N, 64), Expr::number(1)),
                Expr::number(0xffff_ffff),
            ),
            Expr::number(1),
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
                Expr::number(0),
                0x30,
            )],
            vec![brif(Cond::Ne, Expr::reg(RDI, 64), bound(), 0x30)],
            vec![ret(Expr::number(1))],
            vec![ret(Expr::number(0))],
        ])
    };
    let mut ir = make();
    ir.declaration.entry_extensions = [(N, WORD)].into();
    let changes = simplify(&mut ir);
    assert_eq!(changes.masks, 1, "{}", ir.render());
    let StmtKind::Brif { rhs, .. } = &ir.code.blocks[1].stmts[0].kind else {
        panic!("{}", ir.render());
    };
    assert_eq!(
        *rhs,
        Expr::bin(
            BinOp::Add,
            Expr::bin(BinOp::Sub, Expr::reg(N, 64), Expr::number(1)),
            Expr::number(1),
        ),
        "{}",
        ir.render()
    );
    let mut ir = make();
    assert_eq!(simplify(&mut ir).masks, 0, "{}", ir.render());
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
    let masked = || Expr::bin(BinOp::And, Expr::reg(RCX, 64), Expr::number(0xff));
    // if (rcx < limit) { if (rdi <= rsi + (rcx & 0xff) + rdx) return 1; } return 0;
    let make = |limit: u64| {
        function(vec![
            vec![brif(
                Cond::Cc,
                Expr::reg(RCX, 64),
                Expr::number(limit),
                0x20,
            )],
            vec![ret(Expr::number(0))],
            vec![brif(Cond::Ls, Expr::reg(RDI, 64), sum(masked()), 0x40)],
            vec![ret(Expr::number(0))],
            vec![ret(Expr::number(1))],
        ])
    };
    let mut ir = make(0x100);
    assert_eq!(simplify(&mut ir).masks, 1, "{}", ir.render());
    let StmtKind::Brif { rhs, .. } = &ir.code.blocks[2].stmts[0].kind else {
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

#[test]
fn the_extension_of_a_value_the_abi_extends_reads_as_the_value() {
    let word = |bits: u8| Expr::SignExtend {
        value: Box::new(Expr::reg(1, bits)),
        width: bits / 8,
    };
    let mut ir = FunctionIr::single_block(
        vlk_base::target::Isa::RiscV64,
        vec![
            Stmt::store(Expr::reg(2, 64), word(16), 8),
            Stmt::ret(word(32)),
        ],
    );
    let before = ir.code.blocks[0].stmts.clone();
    simplify(&mut ir);
    assert_eq!(ir.code.blocks[0].stmts, before);
    ir.declaration.entry_extensions = [(
        1,
        vlk_types::types::Extension {
            bits: 32,
            width: 64,
            signed: true,
        },
    )]
    .into();
    simplify(&mut ir);
    assert_eq!(ir.code.blocks[0].stmts[0], before[0]);
    assert_eq!(ir.code.blocks[0].stmts[1], Stmt::ret(Expr::reg(1, 64),));
}

#[test]
fn a_switch_with_unknown_cases_may_lead_to_any_block_after_it() {
    for open in [false, true] {
        let mut ir = function(vec![
            vec![
                assign(0, Expr::number(1)),
                Stmt {
                    at: None,
                    kind: StmtKind::Switch {
                        width: 64,
                        index: Expr::reg(1, 64),
                        cases: vec![(0, 0x10)],
                        default: Some(0x20),
                        open,
                    },
                },
            ],
            vec![assign(0, Expr::number(2)), Stmt::branch(0x30)],
            vec![ret(Expr::number(0))],
            vec![ret(Expr::reg(0, 64))],
        ]);
        simplify(&mut ir);
        let returned = if open {
            Expr::reg(0, 64)
        } else {
            Expr::number(2)
        };
        assert_eq!(ir.code.blocks[3].stmts, [ret(returned)], "open: {open}");
    }
}

#[test]
fn a_switch_with_one_way_is_a_jump() {
    for (index, cases, default) in [
        (Expr::number(2), vec![(2, 0x20)], None),
        (Expr::reg(RDI, 64), vec![(2, 0x20)], None),
        (Expr::reg(RDI, 64), vec![(2, 0x20), (3, 0x20)], Some(0x20)),
    ] {
        let mut ir = function(vec![
            vec![Stmt {
                at: None,
                kind: StmtKind::Switch {
                    width: 64,
                    index,
                    cases,
                    default,
                    open: false,
                },
            }],
            vec![ret(Expr::number(1))],
            vec![ret(Expr::number(2))],
        ]);
        assert!(simplify(&mut ir).any());
        let switches = |stmt: &Stmt| matches!(stmt.kind, StmtKind::Switch { .. });
        assert!(!ir.code.blocks[0].stmts.iter().any(switches), "{ir:?}");
        assert_eq!(ir.code.blocks.len(), 2, "{ir:?}");
        assert_eq!(ir.code.blocks[1].stmts, [ret(Expr::number(2))]);
    }
}

#[test]
fn a_loop_counter_keeps_the_low_bits_its_step_leaves() {
    let counter = vlk_ir::ir::VARIABLE_BASE;
    for (start, step, low) in [
        (Expr::number(0), 32, Some((31u64, 0))),
        (Expr::number(5), 8, Some((2, 5))),
        (Expr::number(0), 1, None),
        (Expr::reg(6, 64), 32, None),
    ] {
        let next = Expr::bin(BinOp::Add, Expr::reg(counter, 64), Expr::number(step));
        let ir = function(vec![
            vec![assign(counter, start)],
            vec![brif(
                Cond::Eq,
                Expr::reg(7, 64),
                Expr::reg(counter, 64),
                0x30,
            )],
            vec![assign(counter, next), Stmt::branch(0x10)],
            vec![ret(Expr::reg(counter, 64))],
        ]);
        let ssa = crate::ssa::build(&ir).expect("values");
        let ranges = Ranges::solve(&ssa);
        let phi = ssa.phis[1]
            .iter()
            .find(|phi| ssa.origin[usize::from(phi.value - vlk_ir::ir::VALUE_BASE)] == counter)
            .expect("the counter");
        let fact = ranges.fact(phi.value).expect("a fact");
        let known = fact.zeros | fact.ones;
        match low {
            Some((zeros, ones)) => {
                assert_eq!(known.trailing_ones(), (zeros | ones).trailing_ones());
                assert_eq!(fact.ones & 7, ones);
            }
            None => assert_eq!(known & 1, 0),
        }
    }
}

#[test]
fn a_bound_on_a_difference_and_its_constant_bounds_the_value() {
    let sum = |op, value: Expr, by| Expr::bin(op, value, Expr::number(by));
    let word = |value| sum(BinOp::And, value, 0xffff_ffff);
    for wide in [true, false] {
        let part = |value| if wide { value } else { word(value) };
        // d = x - 7; if (d + 7 > 7) goto last; return x;
        let ir = function(vec![
            vec![
                assign(1, part(sum(BinOp::Sub, part(Expr::reg(0, 64)), 7))),
                Stmt::brif(
                    Cond::Hi,
                    part(sum(BinOp::Add, part(Expr::reg(1, 64)), 7)),
                    Expr::number(7),
                    0x20,
                ),
            ],
            vec![ret(part(Expr::reg(0, 64)))],
            vec![ret(Expr::number(0))],
        ]);
        let ssa = crate::ssa::build(&ir).unwrap();
        let StmtKind::Ret { value, .. } = &ssa.ir.code.blocks[1].stmts[0].kind else {
            panic!();
        };
        let fact = Ranges::solve(&ssa).eval(value, 1, MAX_GUARD_DEPTH).unwrap();
        assert_eq!((fact.lo, fact.hi), (0, 7), "{wide}");
    }
}

#[test]
fn a_switch_whose_cases_are_all_known_leads_nowhere_else() {
    let mut ir = function(vec![
        vec![Stmt {
            at: None,
            kind: StmtKind::Switch {
                width: 64,
                index: Expr::bin(BinOp::And, Expr::reg(1, 64), Expr::number(1)),
                cases: vec![(0, 0x10), (1, 0x20)],
                default: None,
                open: true,
            },
        }],
        vec![ret(Expr::number(0))],
        vec![ret(Expr::number(1))],
    ]);
    assert!(simplify(&mut ir).any());
    assert!(
        matches!(
            &ir.code.blocks[0].stmts[0].kind,
            StmtKind::Switch { open: false, .. }
        ),
        "{}",
        ir.render()
    );
}

#[test]
fn a_fact_of_an_address_tells_no_bits_of_it() {
    let x = || Expr::reg(1, 64);
    let at = |op, by| Expr::bin(op, x(), Expr::number(by));
    let address = |_, _| Some(Fact::constant(0x1234).from(Origin::Address));
    let of = |expr: &Expr| expression(expr, &address).unwrap();
    assert_eq!(of(&at(BinOp::Add, 4)).singleton(), Some(0x1238));
    for part in [at(BinOp::Shr, 4), at(BinOp::And, 0xffff), at(BinOp::Mul, 3)] {
        assert_eq!(of(&part).singleton(), None, "{part:?}");
    }
    let known = of(&x()).anywhere();
    assert_eq!(known.possible(), 0xffff_ffff);
    assert_ne!(known.lo, 0);
    assert_eq!(of(&at(BinOp::And, 3)).singleton(), None);
}
