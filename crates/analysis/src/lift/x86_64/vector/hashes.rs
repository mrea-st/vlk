//! The SHA instructions. They hold the words of a hash with the first highest, where the
//! operations take it lowest.

use super::super::{BinOp, Expr, Lifter, Mnemonic};
use super::form::Form;
use crate::lift::hashes::{
    Pair, sha1_rounds, sha256_first, sha256_rounds, sha256_second, sum, xor,
};
use crate::lift::lanes::{replicated, rotated, window};
use vlk_arch::arch::x86::XMM0;
use vlk_ir::ir::{Sha1Function, semantics::mask};

/// The two words of a half exchanged.
fn exchanged(half: Expr) -> Expr {
    rotated(64, half, 32)
}

/// The four words in the opposite order.
fn reversed([low, high]: Pair) -> Pair {
    [exchanged(high), exchanged(low)]
}

pub(super) fn lift(form: &Form, lifter: &mut Lifter) -> Option<()> {
    let mnemonic = form.ins.mnemonic();
    if !matches!(
        mnemonic,
        Mnemonic::Sha1rnds4
            | Mnemonic::Sha1nexte
            | Mnemonic::Sha1msg1
            | Mnemonic::Sha1msg2
            | Mnemonic::Sha256rnds2
            | Mnemonic::Sha256msg1
            | Mnemonic::Sha256msg2
    ) {
        return None;
    }
    let (a, b) = form.sources()?;
    let (a, b): (Pair, Pair) = (a.try_into().ok()?, b.try_into().ok()?);
    let [a_low, a_high] = a.clone();
    let [b_low, b_high] = b.clone();
    let result = match mnemonic {
        // The words come with e added to the first of them.
        Mnemonic::Sha1rnds4 => {
            let (function, constant) = [
                (Sha1Function::Choose, 0x5a82_7999),
                (Sha1Function::Parity, 0x6ed9_eba1),
                (Sha1Function::Majority, 0x8f1b_bcdc),
                (Sha1Function::Parity, 0xca62_c1d6),
            ][usize::from(form.ins.immediate8() & 3)];
            let constant = Expr::number(replicated(constant, 32));
            let sums = reversed(b).map(|words| sum(words, constant.clone()));
            reversed(sha1_rounds(function, reversed(a), Expr::number(0), sums))
        }
        Mnemonic::Sha1nexte => {
            let high = Expr::number(mask(32) << 32);
            let e = Expr::bin(BinOp::And, rotated(32, a_high, 30), high);
            [b_low, sum(b_high, e)]
        }
        Mnemonic::Sha1msg1 => [xor(b_high, a_low.clone()), xor(a_low, a_high)],
        // The last word needs the first of the result.
        Mnemonic::Sha1msg2 => {
            let next = |half, before| rotated(32, xor(half, before), 1);
            let words = window(&[b_low.clone(), b_high], 32);
            let high = form.hold(lifter, next(a_high, words));
            [next(a_low, window(&[high.clone(), b_low], 32)), high]
        }
        // The first source holds c, d, g and h, the second a, b, e and f, and two of the
        // sums are in xmm0.
        Mnemonic::Sha256rnds2 => {
            let ([ab, ef], [cd, gh]) = (reversed(b), reversed(a));
            let sums = [Expr::reg(XMM0, 64)];
            reversed(sha256_rounds([[ab, cd], [ef, gh]], &sums, [0, 2]))
        }
        Mnemonic::Sha256msg1 => sha256_first(a, b_low),
        _ => sha256_second(a, &b_high, |low| form.hold(lifter, low)),
    };
    form.write(lifter, result.to_vec(), 64)
}

#[cfg(test)]
mod tests {
    use rustc_hash::FxHashSet;
    use vlk_arch::arch::x86::vector_slot;
    use vlk_base::target::Isa;
    use vlk_eval::eval::{self, Outcome};
    use vlk_ir::ir::{Expr, FunctionIr, StmtKind};
    use vlk_loader::loader::Image;

    /// What the instruction `code` leaves in xmm1 where xmm0 to xmm3 hold `registers`.
    fn step(code: &[u8], registers: [u128; 4]) -> u128 {
        let code = [code, &[0xc3]].concat();
        let length = code.len() as u64;
        let program = vlk_program::program::Program::new(Image::from_code(Isa::X86_64, 0, code));
        let mut ir = FunctionIr::single_block(Isa::X86_64, vec![]);
        *ir.code.blocks =
            crate::analysis::lifts::lift(&program, 0, length, &FxHashSet::default()).unwrap();
        let slot = |register: usize, part| vector_slot(register as _, part).unwrap();
        let held: Vec<_> = registers
            .iter()
            .enumerate()
            .flat_map(|(register, value)| {
                [
                    (slot(register, 0), *value as u64),
                    (slot(register, 1), (value >> 64) as u64),
                ]
            })
            .collect();
        let half = |part| {
            let mut ir = ir.clone();
            for stmt in ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
                if let StmtKind::Ret { value, .. } = &mut stmt.kind {
                    *value = Expr::reg(slot(1, part), 64);
                }
            }
            let setup = eval::Setup {
                seed: 1,
                registers: &held,
                step_limit: 100,
                ..Default::default()
            };
            match eval::run(&ir, &setup) {
                Outcome::Return { value, .. } => u128::from(value),
                other => panic!("{other:?}\n{}", ir.render()),
            }
        };
        half(1) << 64 | half(0)
    }

    /// The instruction `code` on xmm1 and xmm2, with xmm0 as `held`.
    fn two(code: &[u8], first: u128, second: u128, held: u128) -> u128 {
        step(code, [held, first, second, 0])
    }

    fn vector(words: [u32; 4]) -> u128 {
        words
            .into_iter()
            .fold(0, |out, word| out << 32 | u128::from(word))
    }

    fn lanes(value: u128) -> [u32; 4] {
        [96, 64, 32, 0].map(|start| (value >> start) as u32)
    }

    fn add(a: u128, b: u128) -> u128 {
        let (a, b) = (lanes(a), lanes(b));
        vector(std::array::from_fn(|index| a[index].wrapping_add(b[index])))
    }

    /// The block of the message "abc".
    const BLOCK: [u32; 16] = [0x6162_6380, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24];

    #[test]
    fn the_sha1_instructions_hash_a_message() {
        const NEXT_E: [u8; 4] = [0x0f, 0x38, 0xc8, 0xca];
        const FIRST: [u8; 4] = [0x0f, 0x38, 0xc9, 0xca];
        const SECOND: [u8; 4] = [0x0f, 0x38, 0xca, 0xca];
        let start = vector([0x6745_2301, 0xefcd_ab89, 0x98ba_dcfe, 0x1032_5476]);
        let e = 0xc3d2_e1f0u128 << 96;
        let mut words: Vec<u128> = BLOCK
            .as_chunks()
            .0
            .iter()
            .map(|words| vector(*words))
            .collect();
        let (mut state, mut before) = (start, 0);
        for group in 0..20 {
            if group >= 4 {
                let first = two(&FIRST, words[group - 4], words[group - 3], 0);
                let mixed = first ^ words[group - 2];
                words.push(two(&SECOND, mixed, words[group - 1], 0));
            }
            let sums = if group == 0 {
                add(words[0], e)
            } else {
                two(&NEXT_E, before, words[group], 0)
            };
            before = state;
            let rounds = [0x0f, 0x3a, 0xcc, 0xca, group as u8 / 5];
            state = two(&rounds, state, sums, 0);
        }
        assert_eq!(
            lanes(add(state, start)),
            [0xa999_3e36, 0x4706_816a, 0xba3e_2571, 0x7850_c26c]
        );
        assert_eq!(two(&NEXT_E, before, e, 0) >> 96, 0x9cd0_d89d);
    }

    /// The first 32 bits of the fraction of the root of each of the first `count` primes,
    /// a square root or a cube root.
    fn roots(count: usize, power: u32) -> Vec<u32> {
        let prime = |number: &u128| (2..*number).all(|factor| !number.is_multiple_of(factor));
        (2..)
            .filter(prime)
            .take(count)
            .map(|number| {
                let scaled = number << (32 * power);
                (0..36).rev().fold(0u128, |root, bit| {
                    let larger = root | 1 << bit;
                    if larger.pow(power) <= scaled {
                        larger
                    } else {
                        root
                    }
                }) as u32
            })
            .collect()
    }

    #[test]
    fn the_sha256_instructions_hash_a_message() {
        const ROUNDS: [u8; 4] = [0x0f, 0x38, 0xcb, 0xca];
        const FIRST: [u8; 4] = [0x0f, 0x38, 0xcc, 0xca];
        const SECOND: [u8; 4] = [0x0f, 0x38, 0xcd, 0xca];
        let lowest_first = |words: &[u32; 4]| {
            let [a, b, c, d] = *words;
            vector([d, c, b, a])
        };
        let vectors =
            |words: &[u32]| -> Vec<u128> { words.as_chunks().0.iter().map(lowest_first).collect() };
        let constants = vectors(&roots(64, 3));
        let mut words = vectors(&BLOCK);
        let initial = roots(8, 2);
        let of = |indices: [usize; 4]| vector(indices.map(|index| initial[index]));
        let start = (of([0, 1, 4, 5]), of([2, 3, 6, 7]));
        let (mut abef, mut cdgh) = start;
        for group in 0..16 {
            if group >= 4 {
                let first = two(&FIRST, words[group - 4], words[group - 3], 0);
                let between = words[group - 1] << 96 | words[group - 2] >> 32;
                words.push(two(&SECOND, add(first, between), words[group - 1], 0));
            }
            let sums = add(words[group], constants[group]);
            cdgh = two(&ROUNDS, cdgh, abef, sums);
            abef = two(&ROUNDS, abef, cdgh, sums >> 64);
        }
        assert_eq!(
            lanes(add(abef, start.0)),
            [0xba78_16bf, 0x8f01_cfea, 0xb003_61a3, 0x9617_7a9c]
        );
        assert_eq!(
            lanes(add(cdgh, start.1)),
            [0x4141_40de, 0x5dae_2223, 0xb410_ff61, 0xf200_15ad]
        );
    }

    #[test]
    fn the_aes_key_instructions_match_the_published_schedule() {
        // aeskeygenassist xmm1, xmm2, 1
        let assisted = |key| two(&[0x66, 0x0f, 0x3a, 0xdf, 0xca, 1], 0, key, 0);
        let bytes = |words: [u32; 4]| u128::from_le_bytes(vector(words).to_be_bytes());
        let key = bytes([0x2b7e_1516, 0x28ae_d2a6, 0xabf7_1588, 0x09cf_4f3c]);
        let spread = (assisted(key) >> 96) * 0x0000_0001_0000_0001_0000_0001_0000_0001;
        assert_eq!(
            key ^ key << 32 ^ key << 64 ^ key << 96 ^ spread,
            bytes([0xa0fa_fe17, 0x8854_2cb1, 0x23a3_3939, 0x2a6c_7605])
        );
        // aesimc xmm1, xmm2
        let mixed = 0x0101_0101_c6c6_c6c6_bca1_4d8e_9d58_dc9f;
        assert_eq!(
            two(&[0x66, 0x0f, 0x38, 0xdb, 0xca], 0, mixed, 0),
            0x0101_0101_c6c6_c6c6_4553_13db_5c22_0af2
        );
    }

    #[test]
    fn vector_rotations_turn_each_lane() {
        let words = vector([0x8000_0001, 0x1234_5678, 0xdead_beef, 1]);
        let long = |high: u64, low: u64| u128::from(high) << 64 | u128::from(low);
        let counts = vector([1, 36, 0, 31]);
        for (code, expected) in [
            // vprold xmm1, xmm2, 7
            (
                &[0x62, 0xf1, 0x75, 0x08, 0x72, 0xca, 7][..],
                vector(lanes(words).map(|word| word.rotate_left(7))),
            ),
            // vprorvd xmm1, xmm2, xmm3
            (
                &[0x62, 0xf2, 0x6d, 0x08, 0x14, 0xcb],
                vector([0xc000_0000, 0x8123_4567, 0xdead_beef, 2]),
            ),
            // vprorq xmm1, xmm2, 9
            (
                &[0x62, 0xf1, 0xf5, 0x08, 0x72, 0xc2, 9],
                long(
                    0x8000_0001_1234_5678u64.rotate_right(9),
                    0xdead_beef_0000_0001u64.rotate_right(9),
                ),
            ),
            // vprolvq xmm1, xmm2, xmm3
            (
                &[0x62, 0xf2, 0xed, 0x08, 0x15, 0xcb],
                long(
                    0x8000_0001_1234_5678u64.rotate_left(36),
                    0xdead_beef_0000_0001u64.rotate_left(31),
                ),
            ),
        ] {
            assert_eq!(step(code, [0, 0, words, counts]), expected, "{code:x?}");
        }
    }
}
