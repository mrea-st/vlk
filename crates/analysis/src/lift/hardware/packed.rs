//! Packed instructions that few processors have, against their definitions in the manual.

use iced_x86::{Code, Encoder, Instruction, MemoryOperand, Register};
use vlk_arch::arch::RegisterIndex;
use vlk_arch::arch::x86::{K0, RBX};
use vlk_base::target::Isa;
use vlk_eval::eval::{self, hash};
use vlk_ir::ir::semantics::mask;

use super::avx512::{lifted, run_lifted, slots, with_mask, zmm};

type Vector = [u64; 8];

fn lane(vector: &Vector, bits: u32, index: usize) -> u64 {
    let per_slot = (64 / bits) as usize;
    vector[index / per_slot] >> ((index % per_slot) as u32 * bits) & mask(bits)
}

fn signed(value: u64, bits: u32) -> i64 {
    (value << (64 - bits)) as i64 >> (64 - bits)
}

fn built(bits: u32, lanes: usize, f: impl Fn(usize) -> u64) -> Vector {
    let per_slot = (64 / bits) as usize;
    let mut vector = [0; 8];
    for index in 0..lanes {
        vector[index / per_slot] |= (f(index) & mask(bits)) << ((index % per_slot) as u32 * bits);
    }
    vector
}

/// The operands of a lane: the destination before the instruction, both sources and the
/// immediate.
struct Operands {
    old: Vector,
    a: Vector,
    b: Vector,
    immediate: u32,
}

type Lane = fn(&Operands, usize) -> u64;

fn in_field(a: u64, b: u64) -> u64 {
    (0..8).fold(0, |product, bit| {
        let moved = (0..bit).fold(a, |a, _| a << 1 ^ if a & 0x80 != 0 { 0x11b } else { 0 });
        product ^ if b >> bit & 1 != 0 { moved } else { 0 }
    })
}

fn affine(x: u64, matrix: u64, constant: u32) -> u64 {
    (0..8).fold(constant.into(), |out, bit| {
        let row = matrix >> (8 * (7 - bit)) & 0xff;
        out ^ u64::from((row & x).count_ones() & 1) << bit
    })
}

/// The sum of the products of the integers of `bits`, signed or not, in a lane of 32.
fn products(of: &Operands, index: usize, bits: u32, [a, b]: [bool; 2]) -> i64 {
    let count = (32 / bits) as usize;
    let number = |vector, index, sign| {
        let value = lane(vector, bits, index);
        if sign {
            signed(value, bits)
        } else {
            value as i64
        }
    };
    (count * index..count * (index + 1))
        .map(|index| number(&of.a, index, a) * number(&of.b, index, b))
        .sum()
}

fn wrapped<const BITS: u32, const A: bool, const B: bool>(of: &Operands, index: usize) -> u64 {
    lane(&of.old, 32, index).wrapping_add(products(of, index, BITS, [A, B]) as u64)
}

fn held<const BITS: u32, const A: bool, const B: bool>(of: &Operands, index: usize) -> u64 {
    let old = lane(&of.old, 32, index);
    let sum = products(of, index, BITS, [A, B]);
    if A || B {
        (signed(old, 32) + sum).clamp(i32::MIN.into(), i32::MAX.into()) as u64
    } else {
        (old as i64 + sum).min(u32::MAX.into()) as u64
    }
}

/// The upper half of `high` and `low` together shifted left, or the lower one right.
fn doubled(bits: u32, high: u64, low: u64, count: u64, left: bool) -> u64 {
    let both = u128::from(high) << bits | u128::from(low);
    let count = count as u32 % bits;
    if left {
        (both << count >> bits) as u64
    } else {
        (both >> count) as u64
    }
}

fn differences(a: &Vector, first: usize, b: &Vector, second: usize) -> u64 {
    (0..4)
        .map(|byte| lane(a, 8, first + byte).abs_diff(lane(b, 8, second + byte)))
        .sum()
}

#[test]
fn packed_instructions_give_the_documented_results() {
    let cases: &[(Code, u32, Lane)] = &[
        (Code::EVEX_Vplzcntd_zmm_k1z_zmmm512b32, 32, |of, i| {
            u64::from((lane(&of.b, 32, i) as u32).leading_zeros())
        }),
        (Code::EVEX_Vplzcntq_zmm_k1z_zmmm512b64, 64, |of, i| {
            of.b[i].leading_zeros().into()
        }),
        (Code::EVEX_Vpconflictd_zmm_k1z_zmmm512b32, 32, |of, i| {
            let same = |j: &usize| lane(&of.b, 32, *j) == lane(&of.b, 32, i);
            (0..i).filter(same).map(|j| 1 << j).sum()
        }),
        (Code::EVEX_Vpconflictq_zmm_k1z_zmmm512b64, 64, |of, i| {
            (0..i).filter(|j| of.b[*j] == of.b[i]).map(|j| 1 << j).sum()
        }),
        (
            Code::EVEX_Vpmadd52luq_zmm_k1z_zmm_zmmm512b64,
            64,
            |of, i| {
                let [a, b] = [of.a[i], of.b[i]].map(|value| u128::from(value & mask(52)));
                of.old[i].wrapping_add((a * b) as u64 & mask(52))
            },
        ),
        (
            Code::EVEX_Vpmadd52huq_zmm_k1z_zmm_zmmm512b64,
            64,
            |of, i| {
                let [a, b] = [of.a[i], of.b[i]].map(|value| u128::from(value & mask(52)));
                of.old[i].wrapping_add(((a * b) >> 52) as u64)
            },
        ),
        (
            Code::EVEX_Vpmultishiftqb_zmm_k1z_zmm_zmmm512b64,
            8,
            |of, i| of.b[i / 8].rotate_right(lane(&of.a, 8, i) as u32 & 63),
        ),
        (Code::EVEX_Vgf2p8mulb_zmm_k1z_zmm_zmmm512, 8, |of, i| {
            in_field(lane(&of.a, 8, i), lane(&of.b, 8, i))
        }),
        (
            Code::EVEX_Vgf2p8affineinvqb_zmm_k1z_zmm_zmmm512b64_imm8,
            8,
            |of, i| {
                let x = lane(&of.a, 8, i);
                let inverse = (0..256).find(|y| in_field(x, *y) == 1).unwrap_or(0);
                affine(inverse, of.b[i / 8], of.immediate)
            },
        ),
        (
            Code::EVEX_Vdbpsadbw_zmm_k1z_zmm_zmmm512_imm8,
            16,
            |of, i| {
                let chosen = built(32, 16, |to| {
                    let from = of.immediate >> (2 * (to % 4)) & 3;
                    lane(&of.b, 32, to / 4 * 4 + from as usize)
                });
                let (slot, word) = (i / 4, i % 4);
                differences(&of.a, 8 * slot + word / 2 * 4, &chosen, 8 * slot + word)
            },
        ),
        (Code::EVEX_Vpshldw_zmm_k1z_zmm_zmmm512_imm8, 16, |of, i| {
            let (a, b) = (lane(&of.a, 16, i), lane(&of.b, 16, i));
            doubled(16, a, b, of.immediate.into(), true)
        }),
        (
            Code::EVEX_Vpshldd_zmm_k1z_zmm_zmmm512b32_imm8,
            32,
            |of, i| {
                let (a, b) = (lane(&of.a, 32, i), lane(&of.b, 32, i));
                doubled(32, a, b, of.immediate.into(), true)
            },
        ),
        (
            Code::EVEX_Vpshldq_zmm_k1z_zmm_zmmm512b64_imm8,
            64,
            |of, i| doubled(64, of.a[i], of.b[i], of.immediate.into(), true),
        ),
        (Code::EVEX_Vpshrdw_zmm_k1z_zmm_zmmm512_imm8, 16, |of, i| {
            let (a, b) = (lane(&of.a, 16, i), lane(&of.b, 16, i));
            doubled(16, b, a, of.immediate.into(), false)
        }),
        (
            Code::EVEX_Vpshrdd_zmm_k1z_zmm_zmmm512b32_imm8,
            32,
            |of, i| {
                let (a, b) = (lane(&of.a, 32, i), lane(&of.b, 32, i));
                doubled(32, b, a, of.immediate.into(), false)
            },
        ),
        (
            Code::EVEX_Vpshrdq_zmm_k1z_zmm_zmmm512b64_imm8,
            64,
            |of, i| doubled(64, of.b[i], of.a[i], of.immediate.into(), false),
        ),
        (Code::EVEX_Vpshldvw_zmm_k1z_zmm_zmmm512, 16, |of, i| {
            let (old, a) = (lane(&of.old, 16, i), lane(&of.a, 16, i));
            doubled(16, old, a, lane(&of.b, 16, i), true)
        }),
        (Code::EVEX_Vpshldvd_zmm_k1z_zmm_zmmm512b32, 32, |of, i| {
            let (old, a) = (lane(&of.old, 32, i), lane(&of.a, 32, i));
            doubled(32, old, a, lane(&of.b, 32, i), true)
        }),
        (Code::EVEX_Vpshldvq_zmm_k1z_zmm_zmmm512b64, 64, |of, i| {
            doubled(64, of.old[i], of.a[i], of.b[i], true)
        }),
        (Code::EVEX_Vpshrdvw_zmm_k1z_zmm_zmmm512, 16, |of, i| {
            let (old, a) = (lane(&of.old, 16, i), lane(&of.a, 16, i));
            doubled(16, a, old, lane(&of.b, 16, i), false)
        }),
        (Code::EVEX_Vpshrdvd_zmm_k1z_zmm_zmmm512b32, 32, |of, i| {
            let (old, a) = (lane(&of.old, 32, i), lane(&of.a, 32, i));
            doubled(32, a, old, lane(&of.b, 32, i), false)
        }),
        (Code::EVEX_Vpshrdvq_zmm_k1z_zmm_zmmm512b64, 64, |of, i| {
            doubled(64, of.a[i], of.old[i], of.b[i], false)
        }),
        (
            Code::EVEX_Vpdpbusd_zmm_k1z_zmm_zmmm512b32,
            32,
            wrapped::<8, false, true>,
        ),
        (
            Code::EVEX_Vpdpbusds_zmm_k1z_zmm_zmmm512b32,
            32,
            held::<8, false, true>,
        ),
        (
            Code::EVEX_Vpdpwssd_zmm_k1z_zmm_zmmm512b32,
            32,
            wrapped::<16, true, true>,
        ),
        (
            Code::EVEX_Vpdpwssds_zmm_k1z_zmm_zmmm512b32,
            32,
            held::<16, true, true>,
        ),
        (
            Code::VEX_Vpdpbssd_ymm_ymm_ymmm256,
            32,
            wrapped::<8, true, true>,
        ),
        (
            Code::VEX_Vpdpbssds_ymm_ymm_ymmm256,
            32,
            held::<8, true, true>,
        ),
        (
            Code::VEX_Vpdpbsud_ymm_ymm_ymmm256,
            32,
            wrapped::<8, true, false>,
        ),
        (
            Code::VEX_Vpdpbsuds_ymm_ymm_ymmm256,
            32,
            held::<8, true, false>,
        ),
        (
            Code::VEX_Vpdpbuud_ymm_ymm_ymmm256,
            32,
            wrapped::<8, false, false>,
        ),
        (
            Code::VEX_Vpdpbuuds_ymm_ymm_ymmm256,
            32,
            held::<8, false, false>,
        ),
        (
            Code::VEX_Vpdpwsud_ymm_ymm_ymmm256,
            32,
            wrapped::<16, true, false>,
        ),
        (
            Code::VEX_Vpdpwsuds_ymm_ymm_ymmm256,
            32,
            held::<16, true, false>,
        ),
        (
            Code::VEX_Vpdpwusd_ymm_ymm_ymmm256,
            32,
            wrapped::<16, false, true>,
        ),
        (
            Code::VEX_Vpdpwusds_ymm_ymm_ymmm256,
            32,
            held::<16, false, true>,
        ),
        (
            Code::VEX_Vpdpwuud_ymm_ymm_ymmm256,
            32,
            wrapped::<16, false, false>,
        ),
        (
            Code::VEX_Vpdpwuuds_ymm_ymm_ymmm256,
            32,
            held::<16, false, false>,
        ),
    ];
    for (code, bits, expected) in cases {
        let info = code.op_code();
        let evex = info.can_use_op_mask_register();
        let slots_written = if evex { 8 } else { 4 };
        for seed in 0..48 {
            let operands = Operands {
                old: numbers(seed, 0),
                a: numbers(seed, 1),
                b: numbers(seed, 2),
                immediate: hash(seed, 3) as u32 & 0xff,
            };
            let named = |number: u32| {
                let first = if evex { Register::ZMM0 } else { Register::YMM0 };
                first + number
            };
            let instruction = match info.op_count() {
                2 => Instruction::with2(*code, named(0), named(2)),
                3 => Instruction::with3(*code, named(0), named(1), named(2)),
                _ => Instruction::with4(*code, named(0), named(1), named(2), operands.immediate),
            }
            .expect("a form");
            let selected = hash(seed, 4);
            let masked = evex && seed % 2 == 1;
            let instruction = if masked {
                with_mask(instruction, Register::K1, seed % 4 == 1)
            } else {
                instruction
            };
            let mut registers = zmm(0, operands.old);
            registers.extend(zmm(1, operands.a));
            registers.extend(zmm(2, operands.b));
            registers.push((K0 + 1, selected));
            let after = run_lifted(&[instruction], &registers);
            let lanes = slots_written * (64 / *bits) as usize;
            let expected = built(*bits, lanes, |index| {
                if !masked || selected >> index & 1 != 0 {
                    expected(&operands, index)
                } else if seed % 4 == 1 {
                    0
                } else {
                    lane(&operands.old, *bits, index)
                }
            });
            assert_eq!(slots(&after, 0), expected, "{instruction}, seed {seed}");
        }
    }
}

/// Slots of random bits, of repeated lanes, and of the least and greatest numbers of each
/// width.
fn numbers(seed: u64, key: u64) -> Vector {
    const ENDS: [u64; 8] = [
        0,
        u64::MAX,
        0x8000_8000_8000_8000,
        0x7fff_7fff_7fff_7fff,
        0x8080_8080_8080_8080,
        0x7f7f_7f7f_7f7f_7f7f,
        0x8000_0000_8000_0000,
        0x7fff_ffff_7fff_ffff,
    ];
    std::array::from_fn(|part| {
        let pick = hash(seed, 16 * key + part as u64);
        match pick % 4 {
            0 => ENDS[(pick >> 8) as usize % ENDS.len()],
            1 => (pick >> 8) % 4,
            _ => hash(seed, 1000 + 16 * key + part as u64),
        }
    })
}

#[test]
fn bits_of_a_slot_are_chosen_as_documented() {
    let instruction = Instruction::with3(
        Code::EVEX_Vpshufbitqmb_kr_k1_zmm_zmmm512,
        Register::K2,
        Register::ZMM1,
        Register::ZMM2,
    );
    let instruction = with_mask(instruction.expect("a form"), Register::K1, false);
    let unpacked = Instruction::with3(
        Code::VEX_Kunpckbw_kr_kr_kr,
        Register::K3,
        Register::K1,
        Register::K2,
    );
    let instructions = [instruction, unpacked.expect("a form")];
    for seed in 0..32 {
        let (a, b, selected) = (numbers(seed, 0), numbers(seed, 1), hash(seed, 9));
        let mut registers = [zmm(1, a), zmm(2, b)].concat();
        registers.push((K0 + 1, selected));
        let after = run_lifted(&instructions, &registers);
        let expected = (0..64).fold(0, |bits, index| {
            bits | (a[index / 8] >> (lane(&b, 8, index) & 63) & 1) << index
        }) & selected;
        assert_eq!(after[&(K0 + 2)], expected, "seed {seed}");
        let joined = (selected & 0xff) << 8 | expected & 0xff;
        assert_eq!(after[&(K0 + 3)], joined, "seed {seed}");
    }
}

/// Elements are read and written lowest first where the opmask selects them, which is clear
/// after them.
#[test]
fn elements_at_addresses_of_their_own_are_accessed_as_documented() {
    const BUFFER: u64 = 0x10_0000;
    let indices: [i32; 16] = [3, -2, 0, 3, 7, 1, -8, 2, 5, 5, 6, -1, 4, 9, 8, 3];
    let index = built(32, 16, |lane| indices[lane] as u32 as u64);
    let place = |lane: usize| (indices[lane] as i64 * 4 + 64) as usize;
    let before: Vec<u8> = (0..128).map(|byte| hash(5, byte) as u8).collect();
    let words: Vec<(u64, u64)> = (0..)
        .zip(before.as_chunks::<8>().0)
        .map(|(word, bytes)| (BUFFER + 8 * word, u64::from_le_bytes(*bytes)))
        .collect();
    let (selected, values) = (0xb7ed, numbers(1, 2));
    let mut registers = [zmm(0, values), zmm(1, index)].concat();
    registers.extend([(K0 + 1, selected), (RBX as RegisterIndex, BUFFER + 64)]);
    let memory = MemoryOperand::with_base_index_scale(Register::RBX, Register::ZMM1, 4);
    let gather = Code::EVEX_Vpgatherdd_zmm_k1_vm32z;
    let scatter = Code::EVEX_Vpscatterdd_vm32z_k1_zmm;
    for (instruction, stores) in [
        (Instruction::with2(gather, Register::ZMM0, memory), false),
        (Instruction::with2(scatter, memory, Register::ZMM0), true),
    ] {
        let instruction = with_mask(instruction.expect("a form"), Register::K1, false);
        let mut encoder = Encoder::new(64);
        encoder.encode(&instruction, 0).expect("an encoding");
        let code = [encoder.take_buffer(), vec![0xc3]].concat();
        let ir = lifted(Isa::X86_64, code).expect("lifted");
        assert!(super::unsupported(&ir).is_none(), "{}", ir.render());
        let setup = eval::Setup {
            memory: &words,
            ..super::setup(&registers)
        };
        let (after, written) = eval::state_after(&ir, &setup).expect("runs");
        assert_eq!(after[&(K0 + 1)], 0);
        let mut expected = before.clone();
        let mut loaded = values;
        for lane in (0..16).filter(|lane| selected >> lane & 1 != 0) {
            let bytes = place(lane)..place(lane) + 4;
            let shift = lane % 2 * 32;
            if stores {
                let value = (values[lane / 2] >> shift) as u32;
                expected[bytes].copy_from_slice(&value.to_le_bytes());
            } else {
                let value = u32::from_le_bytes(before[bytes].try_into().expect("four bytes"));
                let slot = &mut loaded[lane / 2];
                *slot = *slot & !(0xffff_ffff << shift) | u64::from(value) << shift;
            }
        }
        for (address, byte) in (BUFFER..).zip(&expected) {
            let initial = before[(address - BUFFER) as usize];
            assert_eq!(
                written.get(&address).unwrap_or(&initial),
                byte,
                "{address:#x}"
            );
        }
        if !stores {
            assert_eq!(slots(&after, 0), loaded);
        }
    }
}
