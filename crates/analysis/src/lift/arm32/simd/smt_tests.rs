//! The lifted Advanced SIMD integer instructions against the manual's
//! pseudocode, written lane by lane in exact 128-bit arithmetic. D register
//! k is the solver's r(32 + k), and the saturation flag QC is r19.

use std::collections::BTreeMap;

use super::super::Lifter;
use super::decode;
use vlk_arch::arch::arm32::{D0, QC};
use vlk_base::target::Isa;
use vlk_ir::ir::StmtKind;
use vlk_loader::loader::Image;
use vlk_smt::smt::{self, Proofs};

/// The D registers the instruction writes, each as a term over the D
/// registers before it.
fn lifted(word: u32) -> BTreeMap<u8, String> {
    lifted_registers(word)
        .into_iter()
        .filter_map(|(index, term)| {
            let register = index.checked_sub(D0).filter(|register| *register < 32)?;
            Some((register as u8, term))
        })
        .collect()
}

/// Every register the instruction writes, as a term over the registers
/// before it.
fn lifted_registers(word: u32) -> BTreeMap<u16, String> {
    let program = vlk_program::program::Program::new(Image::from_code(Isa::Arm32, 0, vec![0; 4]));
    let image = program.image();
    let mut lifter = Lifter {
        program: &program,
        image,
        out: crate::lift::Emitter::pending(None),
        float_compared: false,
        float_control: super::super::FloatControl::Unwritten,
        guarded: false,
        extra: Vec::new(),
    };
    decode(word, false)
        .unwrap_or_else(|| panic!("{word:#010x} decodes"))
        .execute(&mut lifter, 0, false);
    let mut registers: BTreeMap<u16, String> = (0..32)
        .map(|register| (D0 + register, format!("r{}", 32 + register)))
        .collect();
    let mut written = BTreeMap::new();
    for statement in &lifter.out.stmts {
        let StmtKind::Assign { dest, value, .. } = &statement.kind else {
            panic!("{statement:?}");
        };
        let term = smt::low(&smt::value(value, &registers).term, u32::from(dest.width));
        written.insert(dest.index, term.clone());
        registers.insert(dest.index, term);
    }
    written
}

/// Lane `index` of `bits` bits of the vector whose first D register is
/// `first`, as a bit vector of that width.
fn lane(first: u8, index: u32, bits: u32) -> String {
    let start = index * bits;
    format!(
        "((_ extract {} {}) r{})",
        start % 64 + bits - 1,
        start % 64,
        32 + u32::from(first) + start / 64
    )
}

/// A lane as a 128-bit integer.
fn wide(lane: &str, bits: u32, signed: bool) -> String {
    format!(
        "((_ {}_extend {}) {lane})",
        if signed { "sign" } else { "zero" },
        128 - bits
    )
}

fn number(value: i128) -> String {
    format!("(_ bv{} 128)", value as u128)
}

fn truncated(value: &str, bits: u32) -> String {
    format!("((_ extract {} 0) {value})", bits - 1)
}

fn clamp(value: &str, signed: bool, bits: u32) -> String {
    let (low, high) = if signed {
        (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1)
    } else {
        (0, (1i128 << bits) - 1)
    };
    let (low, high) = (number(low), number(high));
    truncated(
        &format!("(ite (bvsgt {value} {high}) {high} (ite (bvslt {value} {low}) {low} {value}))"),
        bits,
    )
}

fn mask(test: &str, bits: u32) -> String {
    format!("(ite {test} (bvnot (_ bv0 {bits})) (_ bv0 {bits}))")
}

/// Lanes of `bits` bits, lowest first, as the D registers from `first`.
fn registers(first: u8, lanes: &[String], bits: u32) -> Vec<(u8, String)> {
    let per = (64 / bits) as usize;
    lanes
        .chunks(per)
        .enumerate()
        .map(|(index, chunk)| {
            let joined = chunk
                .iter()
                .rev()
                .cloned()
                .reduce(|high, low| format!("(concat {high} {low})"))
                .unwrap();
            (first + index as u8, joined)
        })
        .collect()
}

fn prove(proofs: &mut Proofs, word: u32, expected: &[(u8, String)]) {
    let name = decode(word, false).unwrap().to_string();
    let written = lifted(word);
    for (register, term) in expected {
        let actual = written
            .get(register)
            .unwrap_or_else(|| panic!("{name} writes d{register}"));
        proofs.predicate(format!("{name} d{register}"), term, actual);
    }
}

/// A constant of `width` bits.
fn constant(value: i128, width: u32) -> String {
    if value < 0 {
        format!("(bvneg (_ bv{} {width}))", -value)
    } else {
        format!("(_ bv{value} {width})")
    }
}

/// `value` held between the limits of a lane of `bits` bits, in `width`-bit
/// arithmetic, and cut to the lane.
fn saturate_to(value: &str, signed: bool, bits: u32, width: u32) -> String {
    let (low, high) = if signed {
        (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1)
    } else {
        (0, (1i128 << bits) - 1)
    };
    let (low, high) = (constant(low, width), constant(high, width));
    format!(
        "((_ extract {} 0) (ite (bvsgt {value} {high}) {high} (ite (bvslt {value} {low}) {low} {value})))",
        bits - 1
    )
}

/// VSHL, VRSHL, VQSHL and VQRSHL by register, before saturation: `value`,
/// the second source's lane extended to 2 * bits + 2 bits, shifted by the
/// signed low byte of the first's lane `a`, left when positive, plus half the
/// last place shifted out when rounding. The count is held between
/// -(bits + 1) and bits, which changes no result, so that the width holds
/// every value.
fn shift_by_register(value: &str, bits: u32, a: &str, round: bool) -> String {
    let width = 2 * bits + 2;
    let count = format!("((_ sign_extend {}) ((_ extract 7 0) {a}))", width - 8);
    let (most, least) = (
        constant(bits.into(), width),
        constant(-i128::from(bits) - 1, width),
    );
    let count = format!(
        "(ite (bvsgt {count} {most}) {most} (ite (bvslt {count} {least}) {least} {count}))"
    );
    let (zero, one) = (constant(0, width), constant(1, width));
    let right = format!("(bvneg {count})");
    let rounding = if round {
        format!("(bvshl {one} (bvsub {right} {one}))")
    } else {
        zero.clone()
    };
    format!(
        "(ite (bvslt {count} {zero}) (bvashr (bvadd {value} {rounding}) {right}) (bvshl {value} {count}))"
    )
}

/// The product of polynomials over GF(2) of the low byte of `a` and `b`, in
/// lanes of `bits` bits.
fn polynomial(a: &str, b: &str, bits: u32) -> String {
    (0..8)
        .map(|bit| {
            format!(
                "(ite (= ((_ extract {bit} {bit}) {b}) #b1) (bvshl {a} (_ bv{bit} {bits})) (_ bv0 {bits}))"
            )
        })
        .reduce(|left, right| format!("(bvxor {left} {right})"))
        .unwrap()
}

/// Three registers of the same length: d0 (or q0), d2 (q1) and d4 (q2).
fn same(u: u32, size: u32, opc: u32, o1: u32, q: u32) -> u32 {
    0xf200_0000 | u << 24 | size << 20 | 2 << 16 | opc << 8 | q << 6 | o1 << 4 | 4
}

/// A lane of a three-register-same instruction, per the manual's table,
/// from lanes `a` of the first source, `b` of the second and `d` of the
/// destination; None for those not modeled.
fn same_lane(u: u32, size: u32, opc: u32, o1: u32, a: &str, b: &str, d: &str) -> Option<String> {
    let bits = 8 << size;
    let signed = u == 0;
    let (x, y) = (wide(a, bits, signed), wide(b, bits, signed));
    let low = |value: String| truncated(&value, bits);
    let difference = format!("(bvsub {x} {y})");
    let absolute = format!(
        "(ite (bvslt {difference} {zero}) (bvneg {difference}) {difference})",
        zero = number(0)
    );
    Some(match (opc, o1) {
        (0, 0) => low(format!("(bvashr (bvadd {x} {y}) {})", number(1))),
        (0, 1) => clamp(&format!("(bvadd {x} {y})"), signed, bits),
        (1, 0) => low(format!(
            "(bvashr (bvadd (bvadd {x} {y}) {one}) {one})",
            one = number(1)
        )),
        (1, 1) => match (u, size) {
            (0, 0) => format!("(bvand {a} {b})"),
            (0, 1) => format!("(bvand {a} (bvnot {b}))"),
            (0, 2) => format!("(bvor {a} {b})"),
            (0, _) => format!("(bvor {a} (bvnot {b}))"),
            (_, 0) => format!("(bvxor {a} {b})"),
            (_, 1) => format!("(bvor (bvand {d} {a}) (bvand (bvnot {d}) {b}))"),
            (_, 2) => format!("(bvor (bvand {a} {b}) (bvand {d} (bvnot {b})))"),
            (_, _) => format!("(bvor (bvand {d} {b}) (bvand {a} (bvnot {b})))"),
        },
        (2, 0) => low(format!("(bvashr {difference} {})", number(1))),
        (2, 1) => clamp(&difference, signed, bits),
        (3, 0) => mask(&format!("(bvsgt {x} {y})"), bits),
        (3, 1) => mask(&format!("(bvsge {x} {y})"), bits),
        (4 | 5, _) => {
            let width = 2 * bits + 2;
            let value = format!(
                "((_ {}_extend {}) {b})",
                if signed { "sign" } else { "zero" },
                width - bits
            );
            let exact = shift_by_register(&value, bits, a, opc == 5);
            if o1 == 1 {
                saturate_to(&exact, signed, bits, width)
            } else {
                format!("((_ extract {} 0) {exact})", bits - 1)
            }
        }
        (6, 0) => format!("(ite (bvsge {x} {y}) {a} {b})"),
        (6, 1) => format!("(ite (bvsle {x} {y}) {a} {b})"),
        (7, 0) => low(absolute),
        (7, 1) => format!("(bvadd {d} {})", low(absolute)),
        (8, 0) if u == 0 => format!("(bvadd {a} {b})"),
        (8, 0) => format!("(bvsub {a} {b})"),
        (8, 1) if u == 0 => mask(&format!("(not (= (bvand {a} {b}) (_ bv0 {bits})))"), bits),
        (8, 1) => mask(&format!("(= {a} {b})"), bits),
        (9, 0) if u == 0 => format!("(bvadd {d} (bvmul {a} {b}))"),
        (9, 0) => format!("(bvsub {d} (bvmul {a} {b}))"),
        (9, 1) if u == 0 => format!("(bvmul {a} {b})"),
        (9, 1) => polynomial(a, b, 8),
        _ => return None,
    })
}

#[test]
fn integer_lanes_of_the_same_length_follow_the_manual() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for u in 0..2 {
        for opc in 0..10 {
            for o1 in 0..2 {
                for size in 0..4 {
                    for q in 0..2 {
                        let word = same(u, size, opc, o1, q);
                        if decode(word, false).is_none() {
                            continue;
                        }
                        let bits = 8 << size;
                        let lanes: Option<Vec<String>> = (0..64 * (q + 1) / bits)
                            .map(|index| {
                                same_lane(
                                    u,
                                    size,
                                    opc,
                                    o1,
                                    &lane(2, index, bits),
                                    &lane(4, index, bits),
                                    &lane(0, index, bits),
                                )
                            })
                            .collect();
                        let lanes = lanes.unwrap_or_else(|| {
                            panic!(
                                "{} decodes but has no model here",
                                decode(word, false).unwrap()
                            )
                        });
                        prove(&mut proofs, word, &registers(0, &lanes, bits));
                    }
                }
            }
        }
    }
    // A halving sum rounded up is not the one rounded down.
    let rounded: Vec<String> = (0..8)
        .map(|index| {
            let (a, b) = (lane(2, index, 8), lane(4, index, 8));
            same_lane(0, 0, 1, 0, &a, &b, &a).unwrap()
        })
        .collect();
    let (_, rounded) = registers(0, &rounded, 8).remove(0);
    proofs.counterexample(
        "vhadd.s8 rounded",
        &rounded,
        &lifted(same(0, 0, 0, 0, 0))[&0],
    );
    // Pairwise: the pairs of d2, then those of d4.
    for (u, opc, o1) in [(0, 10, 0), (1, 10, 0), (0, 10, 1), (1, 10, 1), (0, 11, 1)] {
        for size in 0..3 {
            let word = same(u, size, opc, o1, 0);
            let bits = 8 << size;
            let signed = u == 0;
            let per = 64 / bits;
            let lanes: Vec<String> = (0..per)
                .map(|index| {
                    let source = if index < per / 2 { 2 } else { 4 };
                    let first = 2 * (index % (per / 2));
                    let (a, b) = (lane(source, first, bits), lane(source, first + 1, bits));
                    let (x, y) = (wide(&a, bits, signed), wide(&b, bits, signed));
                    match (opc, o1) {
                        (10, 0) => format!("(ite (bvsge {x} {y}) {a} {b})"),
                        (10, _) => format!("(ite (bvsle {x} {y}) {a} {b})"),
                        _ => format!("(bvadd {a} {b})"),
                    }
                })
                .collect();
            prove(&mut proofs, word, &registers(0, &lanes, bits));
        }
    }
    proofs.check();
}

#[test]
fn doubling_multiplies_follow_the_manual() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for bits in [16u32, 32] {
        let size = bits.trailing_zeros() - 3;
        // Twice the product and the accumulation fit 2 * bits + 2 bits.
        let width = 2 * bits + 2;
        let extended = |lane: &str, bits: u32| format!("((_ sign_extend {}) {lane})", width - bits);
        let doubled = |a: &str, b: &str| {
            format!(
                "(bvmul {} (bvmul {} {}))",
                constant(2, width),
                extended(a, bits),
                extended(b, bits)
            )
        };
        let high = |a: &str, b: &str, round: bool| {
            let rounding = constant(if round { 1 << (bits - 1) } else { 0 }, width);
            saturate_to(
                &format!(
                    "(bvashr (bvadd {} {rounding}) {})",
                    doubled(a, b),
                    constant(bits.into(), width)
                ),
                true,
                bits,
                width,
            )
        };
        // The solver does not settle the 32-bit products, which the hardware
        // tests cover.
        for round in [false, true].into_iter().filter(|_| bits == 16) {
            for q in 0..2 {
                let lanes: Vec<String> = (0..64 * (q + 1) / bits)
                    .map(|index| high(&lane(2, index, bits), &lane(4, index, bits), round))
                    .collect();
                let word = same(u32::from(round), size, 11, 0, q);
                prove(&mut proofs, word, &registers(0, &lanes, bits));
            }
        }
        // VQDMULL, VQDMLAL and VQDMLSL into q0.
        for opc in [9u32, 11, 13] {
            let lanes: Vec<String> = (0..64 / bits)
                .map(|index| {
                    let product = extended(
                        &saturate_to(
                            &doubled(&lane(2, index, bits), &lane(4, index, bits)),
                            true,
                            2 * bits,
                            width,
                        ),
                        2 * bits,
                    );
                    let accumulated = extended(&lane(0, index, 2 * bits), 2 * bits);
                    let sum = |op| format!("({op} {accumulated} {product})");
                    match opc {
                        9 => saturate_to(&sum("bvadd"), true, 2 * bits, width),
                        11 => saturate_to(&sum("bvsub"), true, 2 * bits, width),
                        _ => format!("((_ extract {} 0) {product})", 2 * bits - 1),
                    }
                })
                .collect();
            let word = 0xf280_0004 | size << 20 | 2 << 16 | opc << 8;
            prove(&mut proofs, word, &registers(0, &lanes, 2 * bits));
        }
    }
    proofs.check();
}

#[test]
fn polynomial_multiplies_follow_the_manual() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    // VMULL.P8 into q0.
    let lanes: Vec<String> = (0..8)
        .map(|index| {
            let widened = |register| format!("((_ zero_extend 8) {})", lane(register, index, 8));
            polynomial(&widened(2), &widened(4), 16)
        })
        .collect();
    prove(
        &mut proofs,
        0xf280_0e04 | 2 << 16,
        &registers(0, &lanes, 16),
    );
    proofs.check();
}

#[test]
fn table_lookups_follow_the_manual() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for length in 1..=4u32 {
        let table = (0..length)
            .rev()
            .map(|register| format!("r{}", 34 + register))
            .reduce(|high, low| format!("(concat {high} {low})"))
            .unwrap();
        let width = 64 * length;
        for extend in [false, true] {
            let lanes: Vec<String> = (0..8)
                .map(|index| {
                    let selector = lane(4, index, 8);
                    let wide_index = format!("((_ zero_extend {}) {selector})", width - 8);
                    let byte = format!(
                        "((_ extract 7 0) (bvlshr {table} (bvmul {wide_index} (_ bv8 {width}))))"
                    );
                    let outside = if extend {
                        lane(0, index, 8)
                    } else {
                        "(_ bv0 8)".into()
                    };
                    format!(
                        "(ite (bvult {selector} (_ bv{} 8)) {byte} {outside})",
                        8 * length
                    )
                })
                .collect();
            let word = 0xf3b2_0804 | (length - 1) << 8 | u32::from(extend) << 6;
            prove(&mut proofs, word, &registers(0, &lanes, 8));
        }
    }
    proofs.check();
}

/// A shift by immediate of q2 (or d4) into q0 (d0), with imm6 and the L bit.
fn shifted(u: u32, opcode: u32, long: u32, imm6: u32, q: u32) -> u32 {
    0xf280_0010 | u << 24 | imm6 << 16 | opcode << 8 | long << 7 | q << 6 | 4
}

#[test]
fn shifts_by_an_immediate_follow_the_manual() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for bits in [8u32, 16, 32, 64] {
        let long = u32::from(bits == 64);
        let base = if bits == 64 { 0 } else { bits };
        for amount in [1, bits / 2, bits - 1, bits] {
            for u in 0..2 {
                let signed = u == 0;
                for opcode in 0..6 {
                    let left = opcode == 5;
                    if left && amount == bits {
                        continue;
                    }
                    // Right shifts count down from twice the width, left
                    // ones up from it.
                    let imm6 = if left {
                        base + amount
                    } else {
                        2 * bits - amount - if bits == 64 { 64 } else { 0 }
                    };
                    let word = shifted(u, opcode, long, imm6 & 63, 1);
                    if decode(word, false).is_none() {
                        assert!(opcode == 4 && u == 0, "{word:#010x}");
                        continue;
                    }
                    let count = number(i128::from(amount));
                    let lanes: Vec<String> = (0..128 / bits)
                        .map(|index| {
                            let m = lane(4, index, bits);
                            let d = lane(0, index, bits);
                            let x = wide(&m, bits, signed);
                            let round = format!(
                                "(bvashr (bvadd {x} (bvshl {one} {less})) {count})",
                                one = number(1),
                                less = number(i128::from(amount) - 1)
                            );
                            let ones = format!("(bvnot (_ bv0 {bits}))");
                            match opcode {
                                0 => truncated(&format!("(bvashr {x} {count})"), bits),
                                1 => format!(
                                    "(bvadd {d} {})",
                                    truncated(&format!("(bvashr {x} {count})"), bits)
                                ),
                                2 => truncated(&round, bits),
                                3 => format!("(bvadd {d} {})", truncated(&round, bits)),
                                // VSRI keeps the destination's top bits.
                                4 => {
                                    let kept = truncated(
                                        &format!(
                                            "(bvnot (bvlshr {} {count}))",
                                            wide(&ones, bits, false)
                                        ),
                                        bits,
                                    );
                                    format!(
                                        "(bvor (bvand {d} {kept}) {})",
                                        truncated(&format!("(bvlshr {x} {count})"), bits)
                                    )
                                }
                                // VSHL, and VSLI keeping the low bits.
                                _ if signed => truncated(&format!("(bvshl {x} {count})"), bits),
                                _ => {
                                    let kept = truncated(
                                        &format!(
                                            "(bvnot (bvshl {} {count}))",
                                            wide(&ones, bits, false)
                                        ),
                                        bits,
                                    );
                                    format!(
                                        "(bvor (bvand {d} {kept}) {})",
                                        truncated(&format!("(bvshl {x} {count})"), bits)
                                    )
                                }
                            }
                        })
                        .collect();
                    prove(&mut proofs, word, &registers(0, &lanes, bits));
                }
            }
        }
    }
    proofs.check();
}

/// A two-register miscellaneous instruction from q2 (d4) to q0 (d0).
fn miscellaneous(size: u32, group: u32, opcode: u32, q: u32) -> u32 {
    0xf3b0_0000 | size << 18 | group << 16 | opcode << 7 | q << 6 | 4
}

#[test]
fn miscellaneous_lane_operations_follow_the_manual() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for size in 0..3u32 {
        let bits = 8 << size;
        let lanes = 128 / bits;
        let absolute = move |m: &str| {
            let x = wide(m, bits, true);
            format!("(ite (bvslt {x} {zero}) (bvneg {x}) {x})", zero = number(0))
        };
        type Spec = Box<dyn Fn(&str, u32) -> String>;
        let mut cases: Vec<(u32, u32, Spec)> = vec![
            (1, 6, Box::new(move |m, _| truncated(&absolute(m), bits))),
            (1, 7, Box::new(|m, _| format!("(bvneg {m})"))),
            (0, 14, Box::new(move |m, _| clamp(&absolute(m), true, bits))),
            (
                0,
                15,
                Box::new(move |m, _| {
                    clamp(&format!("(bvneg {})", wide(m, bits, true)), true, bits)
                }),
            ),
            (
                0,
                9,
                Box::new(move |m, _| {
                    // The leading zeros: the width less the highest set bit.
                    (0..bits).fold(format!("(_ bv{bits} {bits})"), |count, bit| {
                        format!(
                            "(ite (= ((_ extract {bit} {bit}) {m}) #b1) (_ bv{} {bits}) {count})",
                            bits - 1 - bit
                        )
                    })
                }),
            ),
        ];
        for (relation, test) in [
            (0u32, "bvsgt"),
            (1, "bvsge"),
            (2, "="),
            (3, "bvsle"),
            (4, "bvslt"),
        ] {
            cases.push((
                1,
                relation,
                Box::new(move |m, _| {
                    mask(
                        &format!("({test} {} {})", wide(m, bits, true), number(0)),
                        bits,
                    )
                }),
            ));
        }
        // VREV16, VREV32, VREV64: the lanes of each region reversed.
        for (opcode, region) in [(2u32, 16u32), (1, 32), (0, 64)] {
            if bits < region {
                cases.push((
                    0,
                    opcode,
                    Box::new(move |_, index| {
                        let per = region / bits;
                        let reversed = index - index % per + (per - 1 - index % per);
                        lane(4, reversed, bits)
                    }),
                ));
            }
        }
        for (group, opcode, spec) in cases {
            let word = miscellaneous(size, group, opcode, 1);
            let values: Vec<String> = (0..lanes)
                .map(|index| spec(&lane(4, index, bits), index))
                .collect();
            prove(&mut proofs, word, &registers(0, &values, bits));
        }
        // VPADDL and VPADAL: neighbouring lanes summed into one twice as
        // wide.
        for opcode in [4u32, 5, 12, 13] {
            let signed = opcode & 1 == 0;
            let word = miscellaneous(size, 0, opcode, 1);
            let values: Vec<String> = (0..lanes / 2)
                .map(|index| {
                    let sum = format!(
                        "(bvadd {} {})",
                        wide(&lane(4, 2 * index, bits), bits, signed),
                        wide(&lane(4, 2 * index + 1, bits), bits, signed)
                    );
                    let sum = truncated(&sum, 2 * bits);
                    if opcode >= 12 {
                        format!("(bvadd {} {sum})", lane(0, index, 2 * bits))
                    } else {
                        sum
                    }
                })
                .collect();
            prove(&mut proofs, word, &registers(0, &values, 2 * bits));
        }
        // VMOVN, VQMOVUN, VQMOVN signed and unsigned: q2's lanes to half
        // their width in d0.
        for op in 0..4u32 {
            let word = miscellaneous(size, 2, 4, 0) | op << 6;
            let values: Vec<String> = (0..64 / bits)
                .map(|index| {
                    let source = lane(4, index, 2 * bits);
                    match op {
                        0 => truncated(&source, bits),
                        1 => clamp(&wide(&source, 2 * bits, true), false, bits),
                        2 => clamp(&wide(&source, 2 * bits, true), true, bits),
                        _ => clamp(&wide(&source, 2 * bits, false), false, bits),
                    }
                })
                .collect();
            prove(&mut proofs, word, &registers(0, &values, bits));
        }
    }
    // VMVN.
    let word = miscellaneous(0, 0, 11, 1);
    let values: Vec<String> = (0..16)
        .map(|index| format!("(bvnot {})", lane(4, index, 8)))
        .collect();
    prove(&mut proofs, word, &registers(0, &values, 8));
    proofs.check();
}

/// VTRN, VUZP and VZIP of q0 (d0) and q2 (d4).
#[test]
fn permutations_follow_the_manual() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for size in 0..3u32 {
        let bits = 8 << size;
        for q in 0..2u32 {
            let lanes = 64 * (q + 1) / bits;
            let d: Vec<String> = (0..lanes).map(|index| lane(0, index, bits)).collect();
            let m: Vec<String> = (0..lanes).map(|index| lane(4, index, bits)).collect();
            let both: Vec<String> = d.iter().chain(&m).cloned().collect();
            for opcode in 1..4u32 {
                let word = miscellaneous(size, 2, opcode, q);
                if decode(word, false).is_none() {
                    continue;
                }
                let (first, second): (Vec<String>, Vec<String>) = match opcode {
                    // Each pair of lanes: the destination's odd lane and the
                    // source's even lane exchanged.
                    1 => (0..lanes as usize)
                        .map(|index| {
                            if index % 2 == 0 {
                                (d[index].clone(), d[index + 1].clone())
                            } else {
                                (m[index - 1].clone(), m[index].clone())
                            }
                        })
                        .unzip(),
                    2 => (
                        both.iter().step_by(2).cloned().collect(),
                        both.iter().skip(1).step_by(2).cloned().collect(),
                    ),
                    _ => {
                        let zipped: Vec<String> = d
                            .iter()
                            .zip(&m)
                            .flat_map(|(a, b)| [a.clone(), b.clone()])
                            .collect();
                        let half = zipped.len() / 2;
                        (zipped[..half].to_vec(), zipped[half..].to_vec())
                    }
                };
                let mut expected = registers(0, &first, bits);
                expected.extend(registers(4, &second, bits));
                prove(&mut proofs, word, &expected);
            }
        }
    }
    proofs.check();
}

/// VEXT of q1 and q2 (or d2 and d4) from byte `start`.
#[test]
fn extraction_follows_the_manual() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for q in 0..2u32 {
        let bytes = 8 * (q + 1);
        for start in 0..bytes {
            let word = 0xf2b2_0004 | start << 8 | q << 6;
            let values: Vec<String> = (start..start + bytes)
                .map(|index| {
                    if index < bytes {
                        lane(2, index, 8)
                    } else {
                        lane(4, index - bytes, 8)
                    }
                })
                .collect();
            prove(&mut proofs, word, &registers(0, &values, 8));
        }
    }
    proofs.check();
}

/// Whether `exact`, of `width` bits, lies outside the limits of a lane of
/// `bits` bits.
fn saturates(exact: &str, signed: bool, bits: u32, width: u32) -> String {
    format!(
        "(not (= {exact} ((_ {}_extend {}) {})))",
        if signed { "sign" } else { "zero" },
        width - bits,
        saturate_to(exact, signed, bits, width)
    )
}

/// QC after the instruction: set where any lane saturates, kept otherwise.
fn prove_cumulative(proofs: &mut Proofs, word: u32, lanes: &[String]) {
    let name = decode(word, false).unwrap().to_string();
    let any = lanes
        .iter()
        .cloned()
        .reduce(|all, lane| format!("(or {all} {lane})"))
        .unwrap();
    let expected = format!("(bvor r19 (ite {any} (_ bv1 64) (_ bv0 64)))");
    let written = lifted_registers(word);
    let actual = written
        .get(&QC)
        .unwrap_or_else(|| panic!("{name} writes QC"));
    proofs.predicate(format!("{name} QC"), &expected, actual);
}

#[test]
fn saturating_lanes_set_the_cumulative_flag() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for size in 0..4u32 {
        let bits = 8 << size;
        let width = 2 * bits + 2;
        for u in 0..2 {
            let signed = u == 0;
            let extend = |lane: &str| {
                format!(
                    "((_ {}_extend {}) {lane})",
                    if signed { "sign" } else { "zero" },
                    width - bits
                )
            };
            for (opc, q) in [(0, 0), (2, 1), (4, 0), (5, 1)] {
                let word = same(u, size, opc, 1, q);
                let lanes: Vec<String> = (0..64 * (q + 1) / bits)
                    .map(|index| {
                        let (a, b) = (lane(2, index, bits), lane(4, index, bits));
                        let exact = match opc {
                            0 => format!("(bvadd {} {})", extend(&a), extend(&b)),
                            2 => format!("(bvsub {} {})", extend(&a), extend(&b)),
                            _ => shift_by_register(&extend(&b), bits, &a, opc == 5),
                        };
                        saturates(&exact, signed, bits, width)
                    })
                    .collect();
                prove_cumulative(&mut proofs, word, &lanes);
            }
        }
        // The rest have no 64-bit lanes.
        if size == 3 {
            continue;
        }
        // VQABS and VQNEG.
        for opcode in [14, 15] {
            let lanes: Vec<String> = (0..128 / bits)
                .map(|index| {
                    let x = wide(&lane(4, index, bits), bits, true);
                    let exact = if opcode == 14 {
                        format!("(ite (bvslt {x} {zero}) (bvneg {x}) {x})", zero = number(0))
                    } else {
                        format!("(bvneg {x})")
                    };
                    saturates(&exact, true, bits, 128)
                })
                .collect();
            prove_cumulative(&mut proofs, miscellaneous(size, 0, opcode, 1), &lanes);
        }
        // VQMOVUN, and VQMOVN signed and unsigned, from q2 to d0.
        for (opcode, q, from_signed, to_signed) in [
            (4, 1, true, false),
            (5, 0, true, true),
            (5, 1, false, false),
        ] {
            let lanes: Vec<String> = (0..64 / bits)
                .map(|index| {
                    let x = wide(&lane(4, index, 2 * bits), 2 * bits, from_signed);
                    saturates(&x, to_signed, bits, 128)
                })
                .collect();
            prove_cumulative(&mut proofs, miscellaneous(size, 2, opcode, q), &lanes);
        }
    }
    // The doubling multiplies, whose only saturation is the most negative
    // value squared; the solver settles the 16-bit lanes.
    let bits = 16;
    let width = 2 * bits + 2;
    let extended = |lane: &str, bits: u32| format!("((_ sign_extend {}) {lane})", width - bits);
    let doubled = |a: &str, b: &str| {
        format!(
            "(bvmul {} (bvmul {} {}))",
            constant(2, width),
            extended(a, bits),
            extended(b, bits)
        )
    };
    for round in [false, true] {
        let lanes: Vec<String> = (0..4)
            .map(|index| {
                let rounding = constant(if round { 1 << (bits - 1) } else { 0 }, width);
                let exact = format!(
                    "(bvashr (bvadd {} {rounding}) {})",
                    doubled(&lane(2, index, bits), &lane(4, index, bits)),
                    constant(bits.into(), width)
                );
                saturates(&exact, true, bits, width)
            })
            .collect();
        prove_cumulative(&mut proofs, same(u32::from(round), 1, 11, 0, 0), &lanes);
    }
    // VQDMULL, and VQDMLAL and VQDMLSL, whose sum or difference with the
    // accumulator saturates too.
    for bits in [16u32, 32] {
        let size = bits.trailing_zeros() - 3;
        let width = 2 * bits + 2;
        let extended = |lane: &str, bits: u32| format!("((_ sign_extend {}) {lane})", width - bits);
        for opc in [9u32, 11, 13] {
            let lanes: Vec<String> = (0..64 / bits)
                .map(|index| {
                    let exact = format!(
                        "(bvmul {} (bvmul {} {}))",
                        constant(2, width),
                        extended(&lane(2, index, bits), bits),
                        extended(&lane(4, index, bits), bits)
                    );
                    let product = saturates(&exact, true, 2 * bits, width);
                    let saturated = extended(&saturate_to(&exact, true, 2 * bits, width), 2 * bits);
                    let accumulated = extended(&lane(0, index, 2 * bits), 2 * bits);
                    let sum = match opc {
                        9 => format!("(bvadd {accumulated} {saturated})"),
                        11 => format!("(bvsub {accumulated} {saturated})"),
                        _ => return product,
                    };
                    format!("(or {product} {})", saturates(&sum, true, 2 * bits, width))
                })
                .collect();
            prove_cumulative(
                &mut proofs,
                0xf280_0004 | size << 20 | 2 << 16 | opc << 8,
                &lanes,
            );
        }
    }
    proofs.check();
}

#[test]
fn saturating_shifts_by_an_immediate_follow_the_manual() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    // VQSHL signed and unsigned, and VQSHLU: SatQ(Int(lane) << amount).
    for bits in [8u32, 16, 32, 64] {
        let long = u32::from(bits == 64);
        let base = if bits == 64 { 0 } else { bits };
        for amount in [0, 1, bits / 2, bits - 1] {
            for (u, opcode, from_signed, to_signed) in [
                (0, 7, true, true),
                (1, 7, false, false),
                (1, 6, true, false),
            ] {
                let word = shifted(u, opcode, long, (base + amount) & 63, 1);
                let exact: Vec<String> = (0..128 / bits)
                    .map(|index| {
                        let x = wide(&lane(4, index, bits), bits, from_signed);
                        format!("(bvshl {x} {})", number(amount.into()))
                    })
                    .collect();
                let lanes: Vec<String> = exact
                    .iter()
                    .map(|exact| saturate_to(exact, to_signed, bits, 128))
                    .collect();
                prove(&mut proofs, word, &registers(0, &lanes, bits));
                // An unsigned lane shifted by zero never saturates, and QC
                // is left alone.
                if !from_signed && amount == 0 {
                    assert!(!lifted_registers(word).contains_key(&QC));
                    continue;
                }
                let saturated: Vec<String> = exact
                    .iter()
                    .map(|exact| saturates(exact, to_signed, bits, 128))
                    .collect();
                prove_cumulative(&mut proofs, word, &saturated);
            }
        }
    }
    // VQSHRN signed and unsigned and VQSHRUN, and their rounding forms, from
    // q2 to d0: SatQ((Int(lane) + round_const) >> amount).
    for bits in [8u32, 16, 32] {
        for amount in [1, bits / 2, bits] {
            for (u, opcode, from_signed, to_signed) in [
                (0, 9, true, true),
                (1, 9, false, false),
                (1, 8, true, false),
            ] {
                for round in [false, true] {
                    let word = shifted(u, opcode, 0, 2 * bits - amount, u32::from(round));
                    let rounding = if round { 1i128 << (amount - 1) } else { 0 };
                    let exact: Vec<String> = (0..64 / bits)
                        .map(|index| {
                            let x = wide(&lane(4, index, 2 * bits), 2 * bits, from_signed);
                            format!(
                                "(bvashr (bvadd {x} {}) {})",
                                number(rounding),
                                number(amount.into())
                            )
                        })
                        .collect();
                    let lanes: Vec<String> = exact
                        .iter()
                        .map(|exact| saturate_to(exact, to_signed, bits, 128))
                        .collect();
                    prove(&mut proofs, word, &registers(0, &lanes, bits));
                    let saturated: Vec<String> = exact
                        .iter()
                        .map(|exact| saturates(exact, to_signed, bits, 128))
                        .collect();
                    prove_cumulative(&mut proofs, word, &saturated);
                }
            }
        }
    }
    proofs.check();
}
