//! The lifted integer lane, saturating and halfword multiply instructions
//! against the manual's pseudocode, written lane by lane in exact
//! arithmetic on 64-bit vectors.

use std::collections::BTreeMap;

use super::super::Lifter;
use super::decode;
use vlk_arch::arch::arm32::{GE, Q};
use vlk_base::target::Isa;
use vlk_ir::ir::StmtKind;
use vlk_loader::loader::Image;
use vlk_smt::smt::{self, Proofs};

/// The registers after the instruction, each as a term over r0 to r15, the
/// GE mask in r16 and the Q flag in r17.
fn lifted(word: u32) -> BTreeMap<u16, String> {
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
        .execute(&mut lifter);
    let mut registers = BTreeMap::new();
    for statement in &lifter.out.stmts {
        let StmtKind::Assign { dest, value, .. } = &statement.kind else {
            panic!("{statement:?}");
        };
        let term = smt::value(value, &registers).term;
        registers.insert(dest.index, smt::low(&term, u32::from(dest.width)));
    }
    registers.retain(|index, _| *index <= Q);
    registers
}

fn core(register: u8) -> String {
    smt::low(&format!("r{register}"), 32)
}

/// Lane `index` of `bits` bits of a 32-bit register, extended to 64 bits.
fn lane(register: u8, index: u32, bits: u32, signed: bool) -> String {
    let extract = format!(
        "((_ extract {} {}) r{register})",
        index * bits + bits - 1,
        index * bits
    );
    let extend = if signed { "sign" } else { "zero" };
    format!("((_ {extend}_extend {}) {extract})", 64 - bits)
}

fn constant(value: i64) -> String {
    smt::constant(value as u64)
}

/// `value`, a 64-bit signed integer, held between `low` and `high`.
fn clamp(value: &str, low: i64, high: i64) -> String {
    format!(
        "(ite (bvsgt {value} {high}) {high} (ite (bvslt {value} {low}) {low} {value}))",
        high = constant(high),
        low = constant(low)
    )
}

fn range(signed: bool, bits: u32) -> (i64, i64) {
    if signed {
        (-(1i64 << (bits - 1)), (1i64 << (bits - 1)) - 1)
    } else {
        (0, (1i64 << bits) - 1)
    }
}

/// Lanes of `bits` bits, lowest first, as one 32-bit value.
fn joined(lanes: &[String], bits: u32) -> String {
    lanes
        .iter()
        .enumerate()
        .fold(smt::constant(0), |value, (index, lane)| {
            format!(
                "(bvor {value} (bvshl {} {}))",
                smt::low(lane, bits),
                smt::constant(u64::from(index as u32 * bits))
            )
        })
}

#[test]
fn parallel_additions_follow_the_manual() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    // Bits 22 to 20: S, Q, SH, U, UQ, UH. Bits 7 to 5: ADD16, ASX, SAX,
    // SUB16, ADD8, SUB8.
    for prefix in [1u32, 2, 3, 5, 6, 7] {
        for op in [0u32, 1, 2, 3, 4, 7] {
            let word = 0xe600_0f10 | prefix << 20 | 1 << 16 | 3 << 12 | op << 5 | 2;
            let signed = prefix < 4;
            let bits = if op >= 4 { 8 } else { 16 };
            let mut values = Vec::new();
            let mut flags = Vec::new();
            let mut other = Vec::new();
            for index in 0..32 / bits {
                // ASX subtracts in the low halfword and adds in the high
                // one, with the other halfword of r2; SAX the reverse.
                let (subtract, other_index) = match op {
                    1 => (index == 0, 1 - index),
                    2 => (index == 1, 1 - index),
                    3 | 7 => (true, index),
                    _ => (false, index),
                };
                let exact = format!(
                    "({} {} {})",
                    if subtract { "bvsub" } else { "bvadd" },
                    lane(1, index, bits, signed),
                    lane(2, other_index, bits, signed)
                );
                let (low, high) = range(signed, bits);
                values.push(match prefix & 3 {
                    1 => exact.clone(),
                    2 => clamp(&exact, low, high),
                    _ => format!("(bvashr {exact} {})", smt::constant(1)),
                });
                let set = if signed || subtract {
                    format!("(bvsge {exact} {})", constant(0))
                } else {
                    format!("(bvsge {exact} {})", constant(1 << bits))
                };
                let flag = |set: &str| {
                    format!(
                        "(ite {set} {} {})",
                        smt::constant((1 << bits) - 1),
                        smt::constant(0)
                    )
                };
                flags.push(flag(&set));
                let swapped = format!(
                    "({} {} {})",
                    if subtract { "bvsub" } else { "bvadd" },
                    lane(1, index, bits, !signed),
                    lane(2, other_index, bits, !signed)
                );
                other.push(flag(&if !signed || subtract {
                    format!("(bvsge {swapped} {})", constant(0))
                } else {
                    format!("(bvsge {swapped} {})", constant(1 << bits))
                }));
            }
            let registers = lifted(word);
            let name = super::decode(word, false).unwrap().to_string();
            proofs.predicate(name.clone(), &joined(&values, bits), &registers[&3]);
            match registers.get(&GE) {
                Some(mask) if prefix & 3 == 1 => {
                    proofs.predicate(format!("{name} GE"), &joined(&flags, bits), mask);
                    // The flags of the other signedness differ somewhere.
                    proofs.counterexample(format!("{name} GE"), &joined(&other, bits), mask);
                }
                None if prefix & 3 != 1 => {}
                _ => panic!("{name}: the GE flags are set only by S and U"),
            }
        }
    }
    proofs.check();
}

#[test]
fn select_takes_bytes_by_the_ge_flags() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    let lanes: Vec<String> = (0..4)
        .map(|index| {
            let flag = format!("((_ extract {0} {0}) r16)", 8 * index);
            format!(
                "(ite (= {flag} #b1) {} {})",
                lane(1, index, 8, false),
                lane(2, index, 8, false)
            )
        })
        .collect();
    // A mask whose bytes are each all ones or all zeros, as the GE flags
    // are held.
    let mask = (0..4)
        .map(|index| {
            let byte = format!("((_ extract {} {}) r16)", 8 * index + 7, 8 * index);
            format!("(or (= {byte} #x00) (= {byte} #xff))")
        })
        .collect::<Vec<_>>()
        .join(" ");
    let registers = lifted(0xe681_3fb2);
    proofs.predicate(
        "sel",
        &format!("(ite (and {mask}) {} {})", joined(&lanes, 8), registers[&3]),
        &registers[&3],
    );
    proofs.check();
}

#[test]
fn saturation_follows_the_manual() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for signed in [true, false] {
        for field in [0u32, 1, 7, 14, 15, 16, 30, 31] {
            let bits = field + u32::from(signed);
            let (low, high) = range(signed, bits);
            for (arithmetic, amount) in [
                (false, 0u32),
                (false, 1),
                (false, 17),
                (false, 31),
                (true, 1),
                (true, 16),
                (true, 0),
            ] {
                let word = 0xe6a0_3010
                    | u32::from(!signed) << 22
                    | field << 16
                    | amount << 7
                    | u32::from(arithmetic) << 6
                    | 1;
                // ASR with an amount of zero shifts by 32.
                let shifted = match (arithmetic, amount) {
                    (false, amount) => format!(
                        "((_ sign_extend 32) (bvshl ((_ extract 31 0) r1) (_ bv{amount} 32)))"
                    ),
                    (true, amount) => format!(
                        "(bvashr ((_ sign_extend 32) ((_ extract 31 0) r1)) {})",
                        smt::constant(u64::from(if amount == 0 { 32 } else { amount }))
                    ),
                };
                let held = clamp(&shifted, low, high);
                let name = decode(word, false).unwrap().to_string();
                let registers = lifted(word);
                proofs.predicate(
                    format!("{name} Q"),
                    &q_after(&[(&shifted, &held)]),
                    &registers[&Q],
                );
                proofs.predicate(name, &smt::low(&held, 32), &registers[&3]);
            }
            if field < 16 {
                let bits = (field & 15) + u32::from(signed);
                let (low, high) = range(signed, bits);
                let word = 0xe6a0_3f31 | u32::from(!signed) << 22 | (field & 15) << 16;
                let exact: Vec<String> = (0..2).map(|index| lane(1, index, 16, true)).collect();
                let lanes: Vec<String> = exact.iter().map(|lane| clamp(lane, low, high)).collect();
                let name = decode(word, false).unwrap().to_string();
                let registers = lifted(word);
                let pairs = [(&exact[0], &lanes[0]), (&exact[1], &lanes[1])];
                proofs.predicate(format!("{name} Q"), &q_after(&pairs), &registers[&Q]);
                proofs.predicate(name, &joined(&lanes, 16), &registers[&3]);
            }
        }
    }
    proofs.check();
}

/// The Q flag after an instruction that sets it where an exact value
/// differs from what is kept of it, each pair being the two.
fn q_after(pairs: &[(&String, &String)]) -> String {
    let kept = pairs
        .iter()
        .map(|(exact, kept)| format!("(= {exact} {kept})"))
        .collect::<Vec<_>>()
        .join(" ");
    format!("(ite (and true {kept}) {} {})", core(17), smt::constant(1))
}

/// A 64-bit signed value and the 32 bits of it a register keeps, signed.
fn word_of(value: &str) -> (String, String) {
    (
        value.to_owned(),
        format!("((_ sign_extend 32) ((_ extract 31 0) {value}))"),
    )
}

#[test]
fn saturating_arithmetic_follows_the_manual() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    let (low, high) = range(true, 32);
    for op in 0..4u32 {
        let word = 0xe100_3050 | op << 21 | 2 << 16 | 1;
        let mut operand = lane(2, 0, 32, true);
        let mut pairs = Vec::new();
        if op >= 2 {
            let doubled = format!("(bvadd {operand} {operand})");
            operand = clamp(&doubled, low, high);
            pairs.push((doubled, operand.clone()));
        }
        let exact = format!(
            "({} {} {operand})",
            if op & 1 == 1 { "bvsub" } else { "bvadd" },
            lane(1, 0, 32, true)
        );
        let held = clamp(&exact, low, high);
        pairs.push((exact, held.clone()));
        let name = decode(word, false).unwrap().to_string();
        let registers = lifted(word);
        let pairs: Vec<(&String, &String)> = pairs.iter().map(|(a, b)| (a, b)).collect();
        proofs.predicate(format!("{name} Q"), &q_after(&pairs), &registers[&Q]);
        proofs.predicate(name, &smt::low(&held, 32), &registers[&3]);
    }
    proofs.check();
}

#[test]
fn halfword_multiplies_follow_the_manual() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for n_top in [false, true] {
        for m_top in [false, true] {
            let halves = u32::from(n_top) << 5 | u32::from(m_top) << 6;
            let product = format!(
                "(bvmul {} {})",
                lane(1, u32::from(n_top), 16, true),
                lane(2, u32::from(m_top), 16, true)
            );
            // SMLA<x><y> r3, r1, r2, r4 and SMUL<x><y> r3, r1, r2.
            for (word, addend) in [
                (0xe103_4281 | halves, Some(4)),
                (0xe163_0281 | halves, None),
            ] {
                let expected = match addend {
                    Some(a) => format!("(bvadd {product} {})", lane(a, 0, 32, true)),
                    None => product.clone(),
                };
                let name = decode(word, false).unwrap().to_string();
                let registers = lifted(word);
                if addend.is_some() {
                    let (exact, kept) = word_of(&expected);
                    proofs.predicate(
                        format!("{name} Q"),
                        &q_after(&[(&exact, &kept)]),
                        &registers[&Q],
                    );
                } else {
                    assert!(!registers.contains_key(&Q), "{name}");
                }
                proofs.predicate(name, &smt::low(&expected, 32), &registers[&3]);
            }
            // SMLAL<x><y> r4, r3, r1, r2: r3:r4 plus the product.
            let word = 0xe143_4281 | halves;
            let total =
                format!("(bvadd (concat ((_ extract 31 0) r3) ((_ extract 31 0) r4)) {product})");
            let registers = lifted(word);
            let name = decode(word, false).unwrap().to_string();
            proofs.predicate(format!("{name} low"), &smt::low(&total, 32), &registers[&4]);
            proofs.predicate(
                format!("{name} high"),
                &smt::low(&format!("(bvlshr {total} {})", smt::constant(32)), 32),
                &registers[&3],
            );
        }
        // SMLAW<y> r3, r1, r2, r4 and SMULW<y> r3, r1, r2: bits 47 to 16 of
        // r1 times a halfword of r2, plus r4 shifted to bit 16.
        let m_top = n_top;
        let product = format!(
            "(bvmul {} {})",
            lane(1, 0, 32, true),
            lane(2, u32::from(m_top), 16, true)
        );
        for (word, addend) in [
            (0xe123_4281 | u32::from(m_top) << 6, true),
            (0xe123_02a1 | u32::from(m_top) << 6, false),
        ] {
            let total = if addend {
                format!(
                    "(bvadd {product} (bvshl {} {}))",
                    lane(4, 0, 32, true),
                    smt::constant(16)
                )
            } else {
                product.clone()
            };
            let expected = format!("((_ zero_extend 32) ((_ extract 47 16) {total}))");
            let name = decode(word, false).unwrap().to_string();
            let registers = lifted(word);
            if addend {
                let exact = format!("(bvashr {total} {})", smt::constant(16));
                let kept = format!("((_ sign_extend 32) ((_ extract 47 16) {total}))");
                proofs.predicate(
                    format!("{name} Q"),
                    &q_after(&[(&exact, &kept)]),
                    &registers[&Q],
                );
            }
            proofs.predicate(name, &expected, &registers[&3]);
        }
    }
    proofs.check();
}

/// SMLAD, SMLSD, SMUAD, SMUSD and the long SMLALD and SMLSLD, with and
/// without the exchange of r2's halfwords.
#[test]
fn dual_multiplies_follow_the_manual() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for subtract in [false, true] {
        for exchange in [false, true] {
            let bits = u32::from(subtract) << 6 | u32::from(exchange) << 5;
            let (low, high) = if exchange { (1, 0) } else { (0, 1) };
            let products = format!(
                "({} (bvmul {} {}) (bvmul {} {}))",
                if subtract { "bvsub" } else { "bvadd" },
                lane(1, 0, 16, true),
                lane(2, low, 16, true),
                lane(1, 1, 16, true),
                lane(2, high, 16, true)
            );
            // r3 = r1 and r2's products plus r4, or without r4.
            for (word, addend) in [(0xe703_4211 | bits, true), (0xe703_f211 | bits, false)] {
                let exact = if addend {
                    format!("(bvadd {products} {})", lane(4, 0, 32, true))
                } else {
                    products.clone()
                };
                let name = decode(word, false).unwrap().to_string();
                let registers = lifted(word);
                if addend || !subtract {
                    let (exact, kept) = word_of(&exact);
                    proofs.predicate(
                        format!("{name} Q"),
                        &q_after(&[(&exact, &kept)]),
                        &registers[&Q],
                    );
                } else {
                    assert!(!registers.contains_key(&Q), "{name}");
                }
                proofs.predicate(name, &smt::low(&exact, 32), &registers[&3]);
            }
            // r3:r4 plus the products.
            let word = 0xe743_4211 | bits;
            let total =
                format!("(bvadd (concat ((_ extract 31 0) r3) ((_ extract 31 0) r4)) {products})");
            let registers = lifted(word);
            let name = decode(word, false).unwrap().to_string();
            proofs.predicate(format!("{name} low"), &smt::low(&total, 32), &registers[&4]);
            proofs.predicate(
                format!("{name} high"),
                &smt::low(&format!("(bvlshr {total} {})", smt::constant(32)), 32),
                &registers[&3],
            );
        }
    }
    proofs.check();
}

#[test]
fn sums_of_absolute_differences_follow_the_manual() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    let sum = (0..4)
        .map(|index| {
            let (x, y) = (lane(1, index, 8, false), lane(2, index, 8, false));
            format!("(ite (bvuge {x} {y}) (bvsub {x} {y}) (bvsub {y} {x}))")
        })
        .reduce(|sum, difference| format!("(bvadd {sum} {difference})"))
        .unwrap();
    // USADA8 r3, r1, r2, r4 and USAD8 r3, r1, r2.
    for (word, expected) in [
        (0xe783_4211, format!("(bvadd {sum} {})", core(4))),
        (0xe783_f211, sum),
    ] {
        let name = decode(word, false).unwrap().to_string();
        proofs.predicate(name, &smt::low(&expected, 32), &lifted(word)[&3]);
    }
    proofs.check();
}
