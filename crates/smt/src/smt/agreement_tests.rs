//! The SMT translation computes what the interpreter computes: every proof
//! and every rewrite check rests on the two agreeing.

use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use vlk_arch::arch::RegisterIndex;

use super::{Value, constant, memory_value, memory_value_resolved};
use vlk_ir::ir::{
    BinOp, ChosenSign, Estimated, Expr, ExtendedOp, LaneOp, Operation, Rounding,
    SignificandInterval,
};
use vlk_types::types::Precision;

struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        // xorshift64*
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    fn below(&mut self, bound: usize) -> usize {
        (self.next() % bound as u64) as usize
    }

    fn pick<T: Copy>(&mut self, items: &[T]) -> T {
        items[self.below(items.len())]
    }

    fn value(&mut self) -> u64 {
        match self.below(4) {
            0 => self.pick(&[
                0,
                1,
                2,
                7,
                63,
                64,
                0x7f,
                0x80,
                0xff,
                0x7fff,
                0x8000,
                0xffff,
                0x7fff_ffff,
                0x8000_0000,
                0xffff_ffff,
                1 << 32,
                i64::MAX as u64,
                i64::MIN as u64,
                u64::MAX,
                u64::MAX - 1,
            ]),
            1 => self.next() & 0xff,
            2 => self.next() & 0xffff_ffff,
            _ => self.next(),
        }
    }
}

const BINARY: [BinOp; 15] = [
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

const LANES: [LaneOp; 28] = [
    LaneOp::Add,
    LaneOp::Sub,
    LaneOp::Mul,
    LaneOp::Equal,
    LaneOp::GreaterSigned,
    LaneOp::GreaterUnsigned,
    LaneOp::GreaterEqualSigned,
    LaneOp::GreaterEqualUnsigned,
    LaneOp::MinSigned,
    LaneOp::MinUnsigned,
    LaneOp::MaxSigned,
    LaneOp::MaxUnsigned,
    LaneOp::ShiftLeft,
    LaneOp::ShiftRight,
    LaneOp::ShiftRightSigned,
    LaneOp::ShiftVariableUnsigned,
    LaneOp::ShiftVariableSigned,
    LaneOp::RotateLeft,
    LaneOp::AddSaturatingSigned,
    LaneOp::AddSaturatingUnsigned,
    LaneOp::SubSaturatingSigned,
    LaneOp::SubSaturatingUnsigned,
    LaneOp::Average,
    LaneOp::MulHighSigned,
    LaneOp::MulHighUnsigned,
    LaneOp::MulCarryless,
    LaneOp::MulHighCarryless,
    LaneOp::CountLeadingZeros,
];

fn operation(random: &mut Random) -> Operation {
    let precision = random.pick(&[Precision::Single, Precision::Double]);
    let rounding = random.pick(&[
        Rounding::TowardZero,
        Rounding::NearestEven,
        Rounding::NearestAway,
        Rounding::Down,
        Rounding::Up,
    ]);
    let lane = random.pick(&[8, 16, 32]);
    let bits = random.pick(&[8, 16, 32, 64]);
    match random.below(27) {
        0 => Operation::Lanes(random.pick(&LANES), lane),
        1 => Operation::Lanes(LaneOp::PopCount, 8),
        2 => Operation::InterleaveLow(random.pick(&[8, 16])),
        3 => Operation::InterleaveHigh(random.pick(&[8, 16])),
        4 => Operation::Widen {
            bits: random.pick(&[8, 16]),
            signed: random.below(2) == 0,
            high: random.below(2) == 0,
        },
        5 => Operation::Narrow(random.pick(&[16, 32])),
        6 => Operation::SignBits(lane),
        7 => Operation::SumLanes(lane),
        8 => Operation::Pack {
            from: random.pick(&[16, 32]),
            unsigned: random.below(2) == 0,
        },
        9 => Operation::SumLanesLong {
            bits: lane,
            signed: random.below(2) == 0,
        },
        10 => Operation::CountLeadingZeros(bits),
        11 => Operation::CountTrailingZeros(bits),
        12 => Operation::PopCount(bits),
        13 => Operation::ReverseBits(bits),
        14 => {
            let (larger, numbers) = (random.below(2) == 0, random.below(2) == 0);
            random.pick(&[
                Operation::FloatAdd(precision),
                Operation::FloatSub(precision),
                Operation::FloatMul(precision),
                Operation::FloatDiv(precision),
                Operation::FloatEqual(precision),
                Operation::FloatLess(precision),
                Operation::FloatLessEqual(precision),
                Operation::FloatUnordered(precision),
                Operation::FloatExtreme {
                    precision,
                    larger,
                    numbers,
                },
            ])
        }
        15 => random.pick(&[
            Operation::FloatSqrt(precision),
            Operation::FloatNegate(precision),
            Operation::FloatNegateNumber(precision),
            Operation::FloatAbs(precision),
        ]),
        16 => Operation::FloatMulAdd(precision),
        17 => Operation::FloatRound(precision, rounding),
        18 => Operation::IntToFloat {
            signed: random.below(2) == 0,
            bits: random.pick(&[32, 64]),
            to: precision,
        },
        19 => Operation::FloatToInt {
            signed: random.below(2) == 0,
            bits: random.pick(&[32, 64]),
            from: precision,
            invalid: vlk_ir::ir::Unrepresentable {
                nan: random.pick(&LIMITS),
                below: random.pick(&LIMITS),
                above: random.pick(&LIMITS),
            },
            rounding,
        },
        20 => Operation::FloatConvert {
            from: precision,
            to: random.pick(&[Precision::Single, Precision::Double]),
        },
        21 => {
            let bits = random.pick(&[8, 16, 32, 64]);
            Operation::Permute {
                bits,
                tables: random.pick(&[2, 4, 8, 16]),
            }
        }
        22 => Operation::Gf2Affine(random.value() as u8),
        23 => {
            let bits = random.pick(&[8, 16, 32, 64]);
            let parts = random.pick(&[2, 4, 8]);
            let position = random.below(usize::from(parts)) as u8;
            if random.below(2) == 0 {
                Operation::Compress {
                    bits,
                    parts,
                    position,
                }
            } else {
                Operation::Expand {
                    bits,
                    parts,
                    position,
                }
            }
        }
        24 => Operation::LaneMask(random.pick(&[8, 16, 32, 64])),
        25 => Operation::Lanes(random.pick(&LANES), 64),
        _ => Operation::Lanes(random.pick(&LANES), lane),
    }
}

const LIMITS: [vlk_ir::ir::Limit; 3] = [
    vlk_ir::ir::Limit::Zero,
    vlk_ir::ir::Limit::Least,
    vlk_ir::ir::Limit::Greatest,
];

fn expression(random: &mut Random, depth: u32) -> Expr {
    if depth == 0 || random.below(4) == 0 {
        return if random.below(2) == 0 {
            Expr::reg(
                random.below(4) as RegisterIndex,
                random.pick(&[8, 16, 32, 64]),
            )
        } else {
            Expr::number(random.value())
        };
    }
    match random.below(8) {
        0..=3 => Expr::unfolded(
            random.pick(&BINARY),
            expression(random, depth - 1),
            expression(random, depth - 1),
        ),
        4 => Expr::SignExtend {
            value: Box::new(expression(random, depth - 1)),
            width: random.pick(&[1, 2, 4]),
        },
        5 => Expr::choice(
            random.pick(&super::CONDITIONS),
            expression(random, depth - 1),
            expression(random, depth - 1),
            expression(random, depth - 1),
            expression(random, depth - 1),
        ),
        6 if random.below(2) == 0 => Expr::unfolded(
            BinOp::And,
            expression(random, depth - 1),
            Expr::number(random.pick(&[0xff, 0xffff, 0xffff_ffff])),
        ),
        _ => {
            let op = operation(random);
            let args = (0..op.arity().expect("a fixed count"))
                .map(|_| expression(random, depth - 1))
                .collect();
            Expr::Apply { op, args }
        }
    }
}

fn floats(expr: &Expr) -> bool {
    matches!(expr, Expr::Apply { op, .. } if op.argument_precision().is_some()
        || op.result_precision().is_some())
        || vlk_ir::ir::visit::children(expr).into_iter().any(floats)
}

/// One solver process that simplifies translated terms, which computes them where the
/// registers and operands are constants.
struct Solver {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
}

impl Solver {
    fn start(what: &str) -> Option<Self> {
        if !crate::smt::z3_available(what) {
            return None;
        }
        let Ok(mut child) = Command::new("z3")
            .args(["-in", "-smt2"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
        else {
            vlk_base::skip_test(format!("{what}: z3 unavailable"));
            return None;
        };
        let mut stdin = child.stdin.take().expect("piped z3 stdin");
        let stdout = BufReader::new(child.stdout.take().expect("piped z3 stdout"));
        writeln!(
            stdin,
            "(declare-const memory (Array (_ BitVec 64) (_ BitVec 8)))\n\
             {}",
            super::COUNT8
        )
        .expect("write SMT preamble");
        Some(Self {
            child,
            stdin,
            stdout,
        })
    }

    fn read(&mut self) -> String {
        let mut line = String::new();
        self.stdout.read_line(&mut line).expect("read z3 answer");
        line.trim().to_owned()
    }

    /// The value the translation gives `expr`, or `None` where it says the value is
    /// undefined.
    fn value(&mut self, expr: &Expr, registers: &BTreeMap<RegisterIndex, String>) -> Option<u64> {
        self.computed(expr, &memory_value(expr, registers, "memory"))
    }

    fn computed(&mut self, expr: &Expr, translated: &Value) -> Option<u64> {
        writeln!(
            self.stdin,
            "(simplify {})\n(simplify {})",
            translated.defined, translated.term
        )
        .expect("write SMT query");
        self.stdin.flush().expect("flush SMT query");
        let defined = self.read();
        let term = self.read();
        assert!(
            defined == "true" || defined == "false",
            "{expr:?}: definedness {defined}"
        );
        (defined == "true").then(|| {
            let hex = term
                .strip_prefix("#x")
                .unwrap_or_else(|| panic!("{expr:?}: no constant from {term}"));
            u64::from_str_radix(hex, 16).expect("hexadecimal z3 constant")
        })
    }

    fn finish(self) {
        drop(self.stdin);
        let mut child = self.child;
        child.wait().expect("wait for z3");
    }
}

#[test]
fn translation_agrees_with_the_interpreter() {
    let Some(mut solver) = Solver::start("translation agreement") else {
        return;
    };
    let mut random = Random(0x5eed_1234_abcd_ef01);
    let mut compared = 0;
    let mut undefined = 0;
    let mut failures = Vec::new();
    for _ in 0..20_000 {
        let expr = expression(&mut random, 3);
        let values: Vec<u64> = (0..4).map(|_| random.value()).collect();
        let expected =
            vlk_ir::ir::semantics::evaluate(&expr, &|index| values.get(index as usize).copied());
        // The interpreter leaves a NaN's bit pattern to the processor.
        if expected.is_none() && floats(&expr) {
            continue;
        }
        let registers: BTreeMap<RegisterIndex, String> = values
            .iter()
            .enumerate()
            .map(|(index, value)| (index as RegisterIndex, constant(*value)))
            .collect();
        let actual = solver.value(&expr, &registers);
        if expected.is_none() {
            undefined += 1;
        }
        compared += 1;
        if actual != expected && failures.len() < 20 {
            failures.push(format!(
                "{expr:?} with {values:x?}: interpreter {expected:x?}, SMT {actual:x?}"
            ));
        }
    }
    solver.finish();
    assert!(
        failures.is_empty(),
        "SMT translation disagrees with the interpreter:\n{}",
        failures.join("\n")
    );
    assert!(
        compared > 10_000 && undefined > 100,
        "{compared} {undefined}"
    );
    eprintln!("translation agrees on {compared} expressions ({undefined} undefined)");
}

/// Loads of every width, sign and byte order, some at an address loaded before, from 264
/// bytes of memory that both sides know.
#[test]
fn loads_agree_with_the_interpreter() {
    const START: u64 = 0x1000;
    let Some(mut solver) = Solver::start("load agreement") else {
        return;
    };
    let mut random = Random(0x10ad_5eed_1234_abcd);
    let words: Vec<(u64, u64)> = (0..33)
        .map(|word| (START + 8 * word, random.next()))
        .collect();
    let orders = [
        (false, "little", u64::to_le_bytes as fn(u64) -> [u8; 8]),
        (true, "big", u64::to_be_bytes),
    ];
    for (_, name, bytes) in orders {
        let mut memory = "((as const (Array (_ BitVec 64) (_ BitVec 8))) #x00)".to_owned();
        for &(address, word) in &words {
            for (at, byte) in (address..).zip(bytes(word)) {
                memory = format!("(store {memory} {} #x{byte:02x})", constant(at));
            }
        }
        writeln!(
            solver.stdin,
            "(define-fun {name} () (Array (_ BitVec 64) (_ BitVec 8)) {memory})"
        )
        .expect("write the memory");
    }
    let load = |random: &mut Random, address: Expr| Expr::Load {
        addr: Box::new(Expr::unfolded(
            BinOp::Add,
            Expr::unfolded(BinOp::And, address, Expr::number(0xff)),
            Expr::number(START),
        )),
        width: random.pick(&[1, 2, 4, 8]),
        signed: random.below(2) == 0,
    };
    for _ in 0..2_000 {
        let register = |random: &mut Random| {
            Expr::reg(
                random.below(4) as RegisterIndex,
                random.pick(&[8, 16, 32, 64]),
            )
        };
        let address = register(&mut random);
        let first = load(&mut random, address);
        let address = Expr::unfolded(BinOp::Xor, first.clone(), register(&mut random));
        let second = load(&mut random, address);
        let expr = Expr::unfolded(random.pick(&[BinOp::Add, BinOp::Xor]), first, second);
        let registers: Vec<(RegisterIndex, u64)> =
            (0..4).map(|index| (index, random.value())).collect();
        let named = registers
            .iter()
            .map(|&(index, value)| (index, constant(value)))
            .collect();
        for (big_endian, name, _) in orders {
            let mut ir = vlk_ir::ir::FunctionIr::single_block(
                vlk_base::target::Isa::X86_64,
                vec![vlk_ir::ir::Stmt::ret(expr.clone())],
            );
            ir.big_endian = big_endian;
            let setup = vlk_eval::eval::Setup {
                registers: &registers,
                memory: &words,
                ..Default::default()
            };
            let vlk_eval::eval::Outcome::Return { value, .. } = vlk_eval::eval::run(&ir, &setup)
            else {
                panic!("{expr:?} is not run");
            };
            let translated =
                memory_value_resolved(&expr, &named, name, (64, big_endian), &|_| None, &[]);
            assert_eq!(
                solver.computed(&expr, &translated),
                Some(value),
                "{expr:?} with {registers:x?}, big-endian {big_endian}"
            );
        }
    }
    solver.finish();
}

/// Values at and beside the ends of the integer types, and the inputs no
/// integer holds.
const FLOAT_TO_INT_EDGES: [f64; 34] = [
    0.0,
    -0.0,
    0.5,
    -0.5,
    -0.9,
    1.5,
    -1.5,
    2.5,
    -2.5,
    127.5,
    -128.5,
    255.5,
    32767.5,
    -32768.5,
    65535.5,
    2_147_483_647.0,
    2_147_483_647.5,
    2_147_483_648.0,
    -2_147_483_648.0,
    -2_147_483_648.5,
    -2_147_483_649.0,
    4_294_967_295.0,
    4_294_967_295.5,
    4_294_967_296.0,
    9_223_372_036_854_774_784.0,
    9_223_372_036_854_775_808.0,
    -9_223_372_036_854_775_808.0,
    -9_223_372_036_854_777_856.0,
    18_446_744_073_709_549_568.0,
    18_446_744_073_709_551_616.0,
    f64::INFINITY,
    f64::NEG_INFINITY,
    f64::NAN,
    -f64::MAX,
];

/// Each rounding, width and sign with each result an instruction set gives
/// outside the integer type.
fn float_to_int_operations(from: Precision) -> Vec<Operation> {
    use vlk_ir::ir::{Limit, Unrepresentable};
    let mut operations = Vec::new();
    for invalid in [
        Unrepresentable::saturating(Limit::Zero),
        Unrepresentable::saturating(Limit::Greatest),
        Unrepresentable::saturating(Limit::Least),
        Unrepresentable::constant(Limit::Least),
        Unrepresentable::constant(Limit::Greatest),
    ] {
        for rounding in [
            Rounding::TowardZero,
            Rounding::NearestEven,
            Rounding::NearestAway,
            Rounding::Down,
            Rounding::Up,
        ] {
            for bits in [8, 16, 32, 64] {
                for signed in [false, true] {
                    operations.push(Operation::FloatToInt {
                        signed,
                        bits,
                        from,
                        invalid,
                        rounding,
                    });
                }
            }
        }
    }
    operations
}

/// Zero, denormals, encodings of no value, NaNs, and halves between two
/// singles or two doubles with their neighbours.
const EXTENDED_SIGNIFICANDS: [u64; 14] = [
    0,
    1,
    0x4000_0000_0000_0000,
    0x7fff_ffff_ffff_ffff,
    0x8000_0000_0000_0000,
    0x8000_0000_0000_0001,
    0x8000_0080_0000_0000,
    0x8000_0080_0000_0001,
    0x8000_0180_0000_0000,
    0x8000_0000_0000_0400,
    0x8000_0000_0000_0c00,
    0xc000_0000_0000_0000,
    0xffff_ff80_0000_0000,
    0xffff_ffff_ffff_fc00,
];

/// The ends of the extended exponents and, for singles and doubles, those of
/// the subnormals, the normals and the overflowing values.
const EXTENDED_EXPONENTS: [u64; 16] = [
    0, 1, 0x3bcb, 0x3bcc, 0x3bcd, 0x3c00, 0x3c01, 0x3f69, 0x3f6a, 0x3f80, 0x3f81, 0x3fff, 0x407e,
    0x407f, 0x43fe, 0x7fff,
];

/// Powers of two: none, past every range, near the ends of singles and doubles, no integer.
const SCALE_EDGES: [f64; 11] = [
    f64::NAN,
    f64::INFINITY,
    f64::NEG_INFINITY,
    f64::MAX,
    -1e30,
    0.0,
    -0.1,
    2.9,
    -148.5,
    -1073.0,
    1023.0,
];

/// Factors whose product is no number, passes the range of singles or doubles, or is near
/// what a step subtracts it from.
const STEP_EDGES: [f64; 10] = [
    0.0,
    -0.0,
    f64::INFINITY,
    f64::NEG_INFINITY,
    f64::MAX,
    -1.5,
    2.0,
    0.999_999_9,
    1.732_050_8,
    f64::MIN_POSITIVE,
];

/// Operations on constants, at the edges of their domains: what the IR folds them to
/// is what the translation computes. The operations on tables of halves, which nested
/// random expressions reach seldom, are compared on random arguments too.
#[test]
fn constant_operations_agree_with_the_interpreter() {
    let Some(mut solver) = Solver::start("constant operation agreement") else {
        return;
    };
    let mut applications: Vec<(Operation, Vec<u64>)> = Vec::new();
    for precision in [Precision::Single, Precision::Double] {
        let encode = |number: f64| {
            if precision == Precision::Single {
                u64::from((number as f32).to_bits())
            } else {
                number.to_bits()
            }
        };
        let mut operations = vec![
            Operation::FloatAdd(precision),
            Operation::FloatSub(precision),
            Operation::FloatMul(precision),
            Operation::FloatDiv(precision),
            Operation::FloatSqrt(precision),
            Operation::FloatNegate(precision),
            Operation::FloatNegateNumber(precision),
            Operation::FloatAbs(precision),
            Operation::FloatMulAdd(precision),
            Operation::FloatEqual(precision),
            Operation::FloatLess(precision),
            Operation::FloatLessEqual(precision),
            Operation::FloatUnordered(precision),
            Operation::FloatConvert {
                from: precision,
                to: if precision == Precision::Single {
                    Precision::Double
                } else {
                    Precision::Single
                },
            },
        ];
        for mode in [
            Rounding::TowardZero,
            Rounding::NearestEven,
            Rounding::NearestAway,
            Rounding::Down,
            Rounding::Up,
        ] {
            operations.push(Operation::FloatRound(precision, mode));
        }
        for (larger, numbers) in [(false, false), (false, true), (true, false), (true, true)] {
            operations.push(Operation::FloatExtreme {
                precision,
                larger,
                numbers,
            });
        }
        for mode in [
            Rounding::TowardZero,
            Rounding::NearestAway,
            Rounding::Down,
            Rounding::Up,
        ] {
            let rounded: Vec<_> = operations
                .iter()
                .map(|op| op.rounded(mode))
                .filter(|op| matches!(op, Operation::Rounded { .. }))
                .collect();
            for op in rounded {
                for number in [0.0, 0.1, -0.1, 1.0, f64::MIN_POSITIVE, f64::MIN, f64::MAX] {
                    for other in [3.0, -0.7, 1.0, f64::EPSILON / 2.0] {
                        let mut args = vec![encode(number), encode(other), encode(-1.0)];
                        args.truncate(op.arity().expect("a fixed count"));
                        applications.push((op, args));
                    }
                }
            }
        }
        for op in operations {
            for number in [
                0.0,
                -0.0,
                1.0,
                -1.0,
                1.5,
                -2.5,
                f64::INFINITY,
                f64::NEG_INFINITY,
                f64::NAN,
                f64::MIN_POSITIVE,
                f64::MAX,
            ] {
                let mut args = vec![encode(number), encode(2.0), encode(-1.0)];
                args.truncate(op.arity().expect("a fixed count"));
                applications.push((op, args));
            }
        }
        let quiet = encode(f64::NAN);
        let classes: Vec<u64> = [
            0.0,
            -0.0,
            1.0,
            -1.0,
            1.75,
            -3.0,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::MAX,
        ]
        .into_iter()
        .map(encode)
        // The least number, one below the normal ones, and NaNs of either kind.
        .chain([1, encode(f64::INFINITY) / 0x7ff, quiet, quiet - 1])
        .collect();
        for sign in [
            ChosenSign::First,
            ChosenSign::Chosen,
            ChosenSign::Positive,
            ChosenSign::Negative,
        ] {
            for (larger, absolute) in [(false, false), (false, true), (true, false), (true, true)] {
                let op = Operation::FloatChoice {
                    precision,
                    larger,
                    absolute,
                    sign,
                };
                for &a in &classes {
                    for &b in &classes {
                        applications.push((op, vec![a, b]));
                    }
                }
            }
        }
        for &value in &classes {
            applications.push((Operation::FloatExponent(precision), vec![value]));
            for interval in [
                SignificandInterval::OneToTwo,
                SignificandInterval::HalfToTwo,
                SignificandInterval::HalfToOne,
                SignificandInterval::ThreeQuartersToThreeHalves,
            ] {
                for (positive, refused) in
                    [(false, false), (false, true), (true, false), (true, true)]
                {
                    let op = Operation::FloatSignificand {
                        precision,
                        interval,
                        positive,
                        refused,
                    };
                    applications.push((op, vec![value]));
                }
            }
            for table in [0x7654_3210, 0xfedc_ba98] {
                applications.push((Operation::FloatFixup(precision), vec![7, value, table]));
            }
        }
        for square_root in [false, true] {
            let op = Operation::ReciprocalStep {
                precision,
                square_root,
            };
            for a in STEP_EDGES {
                for b in STEP_EDGES {
                    applications.push((op, vec![encode(a), encode(b)]));
                }
            }
        }
        for mode in [
            Rounding::NearestEven,
            Rounding::TowardZero,
            Rounding::Down,
            Rounding::Up,
        ] {
            let op = Operation::FloatScale(precision).rounded(mode);
            for a in [
                0.0,
                -0.1,
                1.5,
                f64::INFINITY,
                f64::MAX,
                f64::MIN_POSITIVE,
                f64::NAN,
            ] {
                for b in SCALE_EDGES {
                    applications.push((op, vec![encode(a), encode(b)]));
                }
            }
        }
        for op in float_to_int_operations(precision) {
            for number in FLOAT_TO_INT_EDGES {
                applications.push((op, vec![encode(number)]));
            }
        }
        for bits in [8, 16, 32, 64] {
            for signed in [false, true] {
                let op = Operation::IntToFloat {
                    signed,
                    bits,
                    to: precision,
                };
                for number in [
                    0,
                    1,
                    u64::MAX,
                    1 << (bits - 1),
                    0x0100_0001,
                    0x0020_0000_0000_0001,
                ] {
                    applications.push((op, vec![number]));
                    for mode in [Rounding::TowardZero, Rounding::Down, Rounding::Up] {
                        applications.push((op.rounded(mode), vec![number]));
                    }
                }
            }
        }
    }
    let mut operations = Vec::new();
    for bits in [8, 16, 32] {
        operations.extend([
            Operation::CountLeadingZeros(bits),
            Operation::CountTrailingZeros(bits),
            Operation::ReverseBits(bits),
            Operation::SignBits(bits),
            Operation::SumLanes(bits),
            Operation::InterleaveLow(bits),
            Operation::InterleaveHigh(bits),
            Operation::Narrow(bits * 2),
            Operation::Pack {
                from: bits * 2,
                unsigned: false,
            },
            Operation::Pack {
                from: bits * 2,
                unsigned: true,
            },
        ]);
        for signed in [false, true] {
            for high in [false, true] {
                operations.push(Operation::Widen { bits, signed, high });
            }
        }
        for lane in LANES {
            operations.push(Operation::Lanes(lane, bits));
        }
    }
    operations.extend(LANES.into_iter().map(|lane| Operation::Lanes(lane, 64)));
    for op in operations {
        for a in [0, 1, u64::MAX, 0x8080_7fff_00ff_0180, 0x1234_5678_9abc_def0] {
            for b in [0, 1, 8, 31, 64, u64::MAX, 0x7fff_8000_ffff_0001] {
                let mut args = vec![a, b];
                args.truncate(op.arity().expect("a fixed count"));
                applications.push((op, args));
            }
        }
    }
    let mut random = Random(0x7ab1_e5ee_d000_0001);
    let mut operations = Vec::new();
    for bits in [8, 16, 32, 64] {
        for tables in [2, 4, 8, 16] {
            operations.push(Operation::Permute { bits, tables });
        }
        operations.push(Operation::LaneMask(bits));
    }
    operations.extend([1, 2, 3, 4, 6, 8].map(|tables| Operation::Lookup { tables }));
    for constant in [0, 1, 0x63, 0x80, 0xff] {
        operations.push(Operation::Gf2Affine(constant));
    }
    operations.push(Operation::SumAbsoluteDifferences);
    for precision in [Precision::Single, Precision::Double] {
        for quiet in [false, true] {
            operations.push(Operation::HalfToFloat {
                to: precision,
                quiet,
            });
        }
        operations.extend(
            [
                Rounding::NearestEven,
                Rounding::NearestAway,
                Rounding::TowardZero,
                Rounding::Down,
                Rounding::Up,
            ]
            .map(|rounding| Operation::FloatToHalf(precision).rounded(rounding)),
        );
        for quiet in [false, true] {
            operations.push(Operation::ExtendSignificand {
                from: precision,
                quiet,
            });
        }
        operations.push(Operation::ExtendTop(precision));
        operations.push(Operation::RoundExtended(precision));
        operations.push(Operation::FloatQuiet(precision));
    }
    for square_root in [false, true] {
        for of in [
            Estimated::Fraction,
            Estimated::Single { flushed: true },
            Estimated::Single { flushed: false },
            Estimated::Double,
        ] {
            operations.push(Operation::ReciprocalEstimate { square_root, of });
        }
    }
    for bits in [8, 16, 32, 64] {
        for parts in [2, 4, 8] {
            for position in 0..parts {
                operations.push(Operation::Compress {
                    bits,
                    parts,
                    position,
                });
                operations.push(Operation::Expand {
                    bits,
                    parts,
                    position,
                });
            }
        }
    }
    // Zeros, infinities, NaNs, subnormals and the ends of the half range, as
    // halves, singles and doubles.
    const FLOAT_EDGES: [u64; 39] = [
        0,
        1,
        0x3ff,
        0x3c00,
        0x7c00,
        0xfc00,
        0x7c01,
        0xfe00,
        0x8000_0000,
        0x0000_0001,
        0x3f80_0000,
        0x477f_e000,
        0x477f_f000,
        0x3380_0000,
        0x3300_0000,
        0x7f80_0000,
        0xff80_0001,
        0x7fc0_0001,
        0x3fff_ffff,
        0x4000_0000,
        0x001f_ffff,
        0x0020_0000,
        0x8040_0000,
        0x7e80_0000,
        0xfe7f_ffff,
        0x7f7f_ffff,
        0x7ff0_0000_0000_0001,
        0xfff0_0000_0000_0000,
        0x40ef_fc00_0000_0000,
        0x3e70_0000_0000_0000,
        0x0000_0000_0000_0001,
        0x8000_0000_0000_0001,
        0xffef_ffff_ffff_ffff,
        0xff7f_ffff,
        0x8003_ffff_ffff_ffff,
        0x0004_0000_0000_0000,
        0x7fd0_0000_0000_0000,
        0xffe1_2345_6789_abcd,
        0x4000_0000_0000_0000,
    ];
    for op in operations {
        let float = matches!(
            op,
            Operation::HalfToFloat { .. }
                | Operation::FloatToHalf(_)
                | Operation::Rounded { .. }
                | Operation::ExtendSignificand { .. }
                | Operation::ExtendTop(_)
                | Operation::FloatQuiet(_)
                | Operation::ReciprocalEstimate { .. }
        );
        for trial in 0..if float { 40 + FLOAT_EDGES.len() } else { 40 } {
            let args = (0..op.arity().expect("a fixed count"))
                .map(|_| {
                    FLOAT_EDGES
                        .get(trial.wrapping_sub(40))
                        .copied()
                        .unwrap_or_else(|| random.value())
                })
                .collect();
            applications.push((op, args));
        }
    }
    for precision in [Precision::Single, Precision::Double] {
        for significand in EXTENDED_SIGNIFICANDS {
            for exponent in EXTENDED_EXPONENTS {
                for sign in [0, 0x8000] {
                    let args = vec![significand, sign | exponent];
                    applications.push((Operation::RoundExtended(precision), args));
                }
            }
        }
    }
    let extended: Vec<[u64; 2]> = EXTENDED_SIGNIFICANDS
        .into_iter()
        .flat_map(|significand| {
            [0, 1, 0x3ffe, 0x3fff, 0x400e, 0x401e, 0x403e, 0x7fff]
                .into_iter()
                .flat_map(move |exponent| {
                    [[significand, exponent], [significand, 0x8000 | exponent]]
                })
        })
        .collect();
    for [significand, top] in &extended {
        for bits in [16, 32, 64] {
            for rounding in [
                Rounding::TowardZero,
                Rounding::NearestEven,
                Rounding::NearestAway,
                Rounding::Down,
                Rounding::Up,
            ] {
                let op = Operation::Extended(ExtendedOp::ToInteger { bits, rounding });
                applications.push((op, vec![*significand, *top]));
            }
        }
        for [other, sign] in extended.iter().step_by(5) {
            for op in [
                ExtendedOp::Equal,
                ExtendedOp::Less,
                ExtendedOp::LessEqual,
                ExtendedOp::Unordered,
                ExtendedOp::Relation,
            ] {
                let args = vec![*significand, *top, *other, *sign];
                applications.push((Operation::Extended(op), args));
            }
        }
        applications.push((
            Operation::Extended(ExtendedOp::Class),
            vec![*significand, *top],
        ));
        for op in [ExtendedOp::IntegerSignificand, ExtendedOp::IntegerTop] {
            applications.push((Operation::Extended(op), vec![*significand]));
            applications.push((Operation::Extended(op), vec![*top]));
        }
    }
    let mut failures = Vec::new();
    let mut compared = 0;
    let mut check = |expr: Expr, expected: u64| {
        compared += 1;
        let actual = solver.value(&expr, &BTreeMap::new());
        if actual.is_some_and(|actual| actual != expected) && failures.len() < 20 {
            failures.push(format!(
                "{expr:?}: interpreter {expected:#x}, SMT {actual:x?}"
            ));
        }
    };
    for (op, args) in applications {
        if let Some(expected) = vlk_ir::ir::semantics::fold(op, &args) {
            check(
                Expr::Apply {
                    op,
                    args: args.into_iter().map(Expr::number).collect(),
                },
                expected,
            );
        }
    }
    // What the constructors fold binary operations on constants to.
    for bits in [8, 16, 32, 64] {
        let mask = vlk_ir::ir::semantics::mask(bits);
        for a in [0, 1, mask / 2, mask / 2 + 1, mask, u64::MAX] {
            for b in [0, 1, 2, 63, 64, mask, u64::MAX] {
                for op in BINARY {
                    let (a, b) = (Expr::number(a), Expr::number(b));
                    if let Expr::Const(expected, _) = Expr::inferred(op, a.clone(), b.clone()) {
                        check(super::Expr::unfolded(op, a, b), expected);
                    }
                }
            }
        }
    }
    solver.finish();
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    eprintln!("constant operations agree on {compared} applications");
}
