use crate::common;
use crate::support::arm_instructions::{self, Case};

use rustc_hash::FxHashSet;
use std::process::Command;

use vlk::ir::StmtKind;
use vlk::loader::ArmMode;
use vlk::service::Binary;
use vlk::target::Isa;

#[test]
fn thumb_function_lookup_accepts_the_mode_bit() {
    let mut binary =
        Binary::open(&common::fixtures_dir().join("arm32/l0_arith.thumb.O2.elf")).unwrap();
    let address = binary.find("add3").unwrap().addr;
    assert_eq!(
        binary.find(&format!("0x{:x}", address | 1)).unwrap().addr,
        address
    );
    assert_eq!(
        binary.decompile(address, None).unwrap(),
        binary.decompile(address | 1, None).unwrap()
    );
    assert_eq!(
        binary.disasm(address, 8).unwrap(),
        binary.disasm(address | 1, 8).unwrap()
    );
}

#[test]
fn indirect_tail_calls_keep_the_argument_before_exchange() {
    for mode in ["arm", "thumb"] {
        for opt in ["O0", "O2"] {
            let mut binary = Binary::open(
                &common::fixtures_dir().join(format!("arm32/l6_abi.{mode}.{opt}.elf")),
            )
            .unwrap();
            let address = binary.find("tail_indirect").unwrap().addr;
            let code = binary.decompile(address, None).unwrap();
            assert!(!code.contains("vlk_jump_target"), "{code}");
            assert!(!code.contains("0xfffffffe"), "{code}");
            assert!(
                code.contains("f((uint32_t)x + 1)") || code.contains("f(x + 1)"),
                "{code}"
            );
        }
    }
}

#[test]
fn thumb_entry_presence_uses_the_tagged_address() {
    let mut bytes =
        std::fs::read(common::fixtures_dir().join("arm32/l0_arith.thumb.O2.elf")).unwrap();
    assert_eq!(bytes[4], 1);
    bytes[24..28].copy_from_slice(&1u32.to_le_bytes());
    let directory = common::scratch("arm32-entry");
    let path = directory.join("entry.elf");
    std::fs::write(&path, bytes).unwrap();
    let image = vlk::lift::load(&path).unwrap();
    assert_eq!(image.entry, Some(0));
    assert_eq!(image.arm_mode(0), ArmMode::Thumb);
}

/// The product of the low signed halfwords plus, or minus, that of the
/// high ones.
fn dual(left: u32, right: u32, subtract: bool) -> i64 {
    let halves = |value: u32| [i64::from(value as i16), i64::from((value >> 16) as i16)];
    let ([a, b], [c, d]) = (halves(left), halves(right));
    if subtract {
        a * c - b * d
    } else {
        a * c + b * d
    }
}

/// Each lane of `bits` bits of `vector` through `f`.
fn lanes(vector: u64, bits: u32, f: impl Fn(u64) -> u64) -> u64 {
    let mask = u64::MAX >> (64 - bits);
    (0..64 / bits).fold(0, |result, lane| {
        result | (f(vector >> (bits * lane) & mask) & mask) << (bits * lane)
    })
}

/// The lane `value` shifted by the signed low byte of `count` as VSHL and
/// VRSHL do, in exact arithmetic.
fn shifted(value: i128, count: u64, bits: u32, round: bool) -> i128 {
    let count = i32::from(count as u8 as i8).clamp(-(bits as i32) - 1, bits as i32);
    if count >= 0 {
        value << count
    } else {
        let rounding = if round { 1i128 << (-count - 1) } else { 0 };
        (value + rounding) >> -count
    }
}

fn signed_lane(value: u64, bits: u32) -> i128 {
    i128::from((value << (64 - bits)) as i64 >> (64 - bits))
}

/// A value held at the limits of a lane of `bits` bits.
fn saturated(value: i128, bits: u32, signed: bool) -> u64 {
    let (low, high) = if signed {
        (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1)
    } else {
        (0, (1i128 << bits) - 1)
    };
    value.clamp(low, high) as u64
}

fn absolute_differences(left: u32, right: u32) -> u32 {
    left.to_le_bytes()
        .iter()
        .zip(right.to_le_bytes())
        .map(|(a, b)| u32::from(a.abs_diff(b)))
        .sum()
}

fn single(bits: u32) -> f32 {
    f32::from_bits(bits)
}

/// The D register of two words.
fn vector(x: &[u32]) -> u64 {
    u64::from(x[1]) << 32 | u64::from(x[0])
}

fn folded(value: u64) -> u32 {
    (value ^ value >> 32) as u32
}

/// LT tests N != V: unordered also satisfies it.
fn less_or_unordered(x: &[u32]) -> u32 {
    let (a, b) = (single(x[0]), single(x[1]));
    u32::from(a < b || a.is_nan() || b.is_nan())
}

const CASES: &[Case] = &[
    Case::new("sxtb r0, r0", 1, |x| x[0] as i8 as u32),
    Case::new("sxth r0, r0", 1, |x| x[0] as i16 as u32),
    Case::new("uxtb r0, r0", 1, |x| x[0] & 255),
    Case::new("uxth r0, r0", 1, |x| x[0] & 65535),
    Case::new("sxtb r0, r0, ror #8", 1, |x| {
        x[0].rotate_right(8) as i8 as u32
    }),
    Case::new("sxth r0, r0, ror #16", 1, |x| {
        x[0].rotate_right(16) as i16 as u32
    }),
    Case::new("uxtb r0, r0, ror #24", 1, |x| x[0].rotate_right(24) & 255),
    Case::new("uxth r0, r0, ror #8", 1, |x| x[0].rotate_right(8) & 65535),
    Case::new("sdiv r0, r0, r1", 2, |x| {
        if x[1] == 0 {
            0
        } else {
            (x[0] as i32).wrapping_div(x[1] as i32) as u32
        }
    }),
    Case::new("udiv r0, r0, r1", 2, |x| {
        x[0].checked_div(x[1]).unwrap_or(0)
    }),
    Case::new("ubfx r0, r0, #4, #4", 1, |x| (x[0] >> 4) & 15),
    Case::float(
        "vmov s0, r0\nvmov s1, r1\nvadd.f32 s0, s0, s1\nvmov r0, s0",
        2,
        |x| (single(x[0]) + single(x[1])).to_bits(),
    ),
    Case::float(
        "vmov s0, r0\nvmov s1, r1\nvsub.f32 s0, s0, s1\nvmov r0, s0",
        2,
        |x| (single(x[0]) - single(x[1])).to_bits(),
    ),
    Case::float(
        "vmov s0, r0\nvmov s1, r1\nvmla.f32 s0, s0, s1\nvmov r0, s0",
        2,
        |x| (single(x[0]) + single(x[0]) * single(x[1])).to_bits(),
    ),
    Case::float(
        "vmov s0, r0\nvcvt.f64.f32 d16, s0\nvmov s0, r1\nvcvt.f64.f32 d17, s0\nvadd.f64 d0, d16, d17\nvcvt.f32.f64 s0, d0\nvmov r0, s0",
        2,
        |x| ((f64::from(single(x[0])) + f64::from(single(x[1]))) as f32).to_bits(),
    ),
    Case::new(
        "vmov s0, r0\nvcvt.f64.f32 d0, s0\nvcvt.s32.f64 s0, d0\nvmov r0, s0",
        1,
        |x| single(x[0]) as i32 as u32,
    ),
    Case::new(
        "vmov s0, r0\nvmov s1, r1\nvcmp.f32 s0, s1\nvmrs APSR_nzcv, fpscr\nmov r0, #0\nit lt\nmovlt r0, #1",
        2,
        less_or_unordered,
    ),
    Case::new(
        "vmov s0, r0\nvcvt.f64.f32 d0, s0\nvmov s2, r1\nvcvt.f64.f32 d1, s2\nvcmp.f64 d0, d1\nvmrs APSR_nzcv, fpscr\nmov r0, #0\nit lt\nmovlt r0, #1",
        2,
        less_or_unordered,
    ),
    Case::new("rev r0, r0", 1, |x| x[0].swap_bytes()),
    Case::new("smlad r0, r0, r1, r0", 2, |x| {
        (dual(x[0], x[1], false) as u32).wrapping_add(x[0])
    }),
    Case::new("smuad r0, r0, r1", 2, |x| dual(x[0], x[1], false) as u32),
    Case::new("smusdx r0, r0, r1", 2, |x| {
        dual(x[0], x[1].rotate_right(16), true) as u32
    }),
    Case::new("usad8 r0, r0, r1", 2, |x| absolute_differences(x[0], x[1])),
    Case::new("usada8 r0, r0, r1, r1", 2, |x| {
        absolute_differences(x[0], x[1]).wrapping_add(x[1])
    }),
    Case::new(
        "mov r2, r0\nmov r3, r1\nsmlald r2, r3, r0, r1\neor r0, r2, r3",
        2,
        |x| folded(vector(x).wrapping_add(dual(x[0], x[1], false) as u64)),
    ),
    Case::new(
        "msr APSR_nzcvqg, r0\nmrs r0, APSR\nmovw r1, #0\nmovt r1, #0xf80f\nand r0, r0, r1",
        1,
        |x| x[0] & 0xf80f_0000,
    ),
    Case::new(
        "cmp r0, r1\nmrs r0, APSR\nand r0, r0, #0xf0000000",
        2,
        |x| {
            let (difference, overflow) = (x[0] as i32).overflowing_sub(x[1] as i32);
            u32::from(difference < 0) << 31
                | u32::from(x[0] == x[1]) << 30
                | u32::from(x[0] >= x[1]) << 29
                | u32::from(overflow) << 28
        },
    ),
    Case::new(
        "mov r2, #0\nmsr APSR_nzcvqg, r2\nqadd r0, r0, r1\nmrs r0, APSR\nmovw r1, #0\nmovt r1, #0xf80f\nand r0, r0, r1",
        2,
        |x| u32::from((x[0] as i32).checked_add(x[1] as i32).is_none()) << 27,
    ),
    Case::new(
        "mov r2, #0\nmsr APSR_nzcvqg, r2\nsmlad r2, r0, r1, r1\nmrs r0, APSR\nmovw r1, #0\nmovt r1, #0xf80f\nand r0, r0, r1",
        2,
        |x| {
            let total = dual(x[0], x[1], false) + i64::from(x[1] as i32);
            u32::from(total != i64::from(total as i32)) << 27
        },
    ),
    Case::new(
        "mov r2, #0\nmsr APSR_nzcvqg, r2\nssat r2, #9, r0\nmrs r0, APSR\nmovw r1, #0\nmovt r1, #0xf80f\nand r0, r0, r1",
        1,
        |x| u32::from(!(-256..=255).contains(&(x[0] as i32))) << 27,
    ),
    Case::new(
        "vmov d0, r0, r1\nvqrshl.s8 d1, d0, d0\nvmov r0, r1, d1\neor r0, r0, r1",
        2,
        |x| {
            folded(lanes(vector(x), 8, |x| {
                saturated(shifted(signed_lane(x, 8), x, 8, true), 8, true)
            }))
        },
    ),
    Case::new(
        "vmov d0, r0, r1\nvshl.s16 d1, d0, d0\nvmov r0, r1, d1\neor r0, r0, r1",
        2,
        |x| {
            folded(lanes(vector(x), 16, |x| {
                shifted(signed_lane(x, 16), x, 16, false) as u64
            }))
        },
    ),
    Case::new(
        "vmov d0, r0, r1\nvqshl.u32 d1, d0, d0\nvmov r0, r1, d1\neor r0, r0, r1",
        2,
        |x| {
            folded(lanes(vector(x), 32, |x| {
                saturated(shifted(i128::from(x), x, 32, false), 32, false)
            }))
        },
    ),
    Case::new(
        "vmov d0, r0, r1\nvqrdmulh.s16 d1, d0, d0\nvmov r0, r1, d1\neor r0, r0, r1",
        2,
        |x| {
            folded(lanes(vector(x), 16, |x| {
                let x = i64::from(x as i16);
                ((2 * x * x + (1 << 15)) >> 16).min(0x7fff) as u64
            }))
        },
    ),
    Case::new(
        "vmov d0, r0, r1\nvtbx.8 d0, {d0}, d0\nvmov r0, r1, d0\neor r0, r0, r1",
        2,
        |x| {
            let table = vector(x);
            folded(lanes(table, 8, |x| {
                if x < 8 { table >> (8 * x) & 255 } else { x }
            }))
        },
    ),
    Case::new(
        "vmov d0, r0, r1\nvmull.p8 q1, d0, d0\nvmov r0, r1, d2\neor r0, r0, r1",
        2,
        |x| {
            let vector = vector(x);
            folded((0..4).fold(0, |result, lane| {
                let x = vector >> (8 * lane) & 255;
                let product = (0..8)
                    .filter(|bit| x >> bit & 1 == 1)
                    .fold(0, |product, bit| product ^ x << bit);
                result | product << (16 * lane)
            }))
        },
    ),
    Case::new(
        "vmov s0, r0\nvcvt.s32.f32 s0, s0, #16\nvmov r0, s0",
        1,
        |x| (single(x[0]) * 65536.0) as i32 as u32,
    ),
    Case::new(
        "vmov s0, r0\nvcvt.f32.u16 s0, s0, #4\nvmov r0, s0",
        1,
        |x| ((x[0] & 0xffff) as f32 / 16.0).to_bits(),
    ),
    Case::new(
        "vmov s0, r0\nvcvt.f64.f32 d1, s0\nvcvt.s16.f64 d1, d1, #8\nvmov r0, r1, d1\neor r0, r0, r1",
        1,
        |x| folded((f64::from(single(x[0])) * 256.0) as i16 as i64 as u64),
    ),
];

const EDGES: [u32; 14] = [
    0u32,
    1,
    255,
    256,
    0x1234_5678,
    0x3f80_0000,
    0x3f80_0001,
    0xbf7f_fffe,
    0xbfc0_0000,
    0x7f80_0000,
    0xff80_0000,
    0x7fff_ffff,
    0x8000_0000,
    u32::MAX,
];

#[test]
fn extend_divide_bitfield_and_vfp_match_printed_c() {
    let inputs = |arity| match arity {
        1 => EDGES.map(|a| vec![a]).into(),
        _ => EDGES
            .iter()
            .flat_map(|a| EDGES.map(|b| vec![*a, b]))
            .collect::<Vec<_>>(),
    };
    for (label, thumb) in [("integer-arm", false), ("integer-thumb", true)] {
        let codes = CASES.iter().map(|case| case.code);
        let mut binary = arm_instructions::linked(
            label,
            thumb,
            arm_instructions::ByteOrder::Little,
            codes,
            &[],
        );
        arm_instructions::interpret(&mut binary, label, CASES, inputs);
        arm_instructions::run_printed(&mut binary, label, "", CASES, inputs);
    }
}

/// A 64-bit division of two 32-bit values never overflows, and needs no type a 32-bit target
/// lacks.
#[test]
fn divisions_of_words_divide_in_64_bits() {
    let source = "int over(int a, int b) { return a / b; }\n";
    let flags = ["--target=thumbv7em-none-eabihf", "-mcpu=cortex-m4", "-O2"];
    let Some(mut binary) = common::compiler::object("word-division", &flags, source) else {
        return;
    };
    let code = common::printed(&mut binary, "over");
    assert!(code.contains("(int64_t)a0 / "), "{code}");
    assert!(!code.contains("__int128"), "{code}");
    common::compiler::run_c(
        "word-division",
        &format!(
            "{code}int main(void) {{ return over(INT32_MIN, -1) != INT32_MIN || over(-7, 2) != -3 \
             || over(5, 0) != 0; }}\n"
        ),
    );
}

#[test]
fn windows_and_ios_thumb_code_decompiles_like_the_elf_build() {
    for (fixture, prefix) in [
        ("arm32/calls.windows.O0.dll", ""),
        ("arm32/calls.windows.O2.dll", ""),
        ("arm32/calls.ios.O2.macho", "_"),
    ] {
        let mut binary = Binary::open(&common::fixtures_dir().join(fixture)).unwrap();
        assert_eq!(binary.image().isa, Isa::Arm32);
        for name in [
            "twice",
            "square",
            "pick_op",
            "apply_table",
            "is_odd",
            "call_sum9",
        ] {
            let address = binary.find(&format!("{prefix}{name}")).unwrap().addr;
            assert_eq!(address & 1, 0, "{fixture} {name}");
            let code = binary.decompile(address, None).unwrap();
            assert!(
                !code.contains("unsupported") && !code.contains("vlk_jump_target"),
                "{fixture} {name}:\n{code}"
            );
        }
        if fixture.contains(".O0.") {
            continue;
        }
        let address = binary.find(&format!("{prefix}apply_table")).unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        assert!(
            code.contains("square(") && code.contains("twice("),
            "{fixture}:\n{code}"
        );
        // The vectorized loop's constants lie after the code.
        let address = binary.find(&format!("{prefix}factorial")).unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        assert!(!code.contains(")0x"), "{fixture}:\n{code}");
    }
}

#[test]
fn stripped_code_is_found_from_the_exception_index_in_its_mode() {
    for (stripped, original) in [
        ("calls.arm.O2.stripped.elf", "arm32/calls.arm.O2.elf"),
        ("calls.thumb.O2.stripped.elf", "arm32/calls.thumb.O2.elf"),
        ("calls.arm.O2.be.stripped.elf", "arm32be/calls.arm.O2.elf"),
        (
            "calls.thumb.O2.be.stripped.elf",
            "arm32be/calls.thumb.O2.elf",
        ),
    ] {
        let stripped =
            vlk::lift::load(&common::root().join("tests/raw_fixtures").join(stripped)).unwrap();
        let original = vlk::lift::load(&common::fixtures_dir().join(original)).unwrap();
        let starts: Vec<u64> = original.functions.keys().copied().collect();
        assert!(!starts.is_empty());
        assert_eq!(
            stripped.functions.keys().copied().collect::<Vec<_>>(),
            starts
        );
        for start in starts {
            assert_eq!(
                stripped.arm_mode(start),
                original.arm_mode(start),
                "{start:#x}"
            );
        }
    }
}

#[test]
fn windows_functions_are_found_from_the_exception_directory() {
    let raw = common::root().join("tests/raw_fixtures");
    let load = |path: std::path::PathBuf| vlk::lift::load(&path).unwrap();
    let spans = |image: &vlk::loader::Image| {
        image
            .functions
            .values()
            .map(|function| (function.addr, function.size))
            .collect::<Vec<_>>()
    };
    let unwound = |image: &vlk::loader::Image| {
        image
            .functions
            .values()
            .filter(|function| function.sources.contains(&vlk::loader::NameSource::Unwind))
            .map(|function| (function.addr, function.size))
            .collect::<Vec<_>>()
    };
    // Every 32-bit ARM function has an entry, so the bare image finds them all, in Thumb.
    let bare = load(raw.join("calls.windows.O2.bare.dll"));
    let exported = load(raw.join("calls.windows.O2.dll"));
    assert!(!spans(&exported).is_empty());
    assert_eq!(unwound(&bare), spans(&exported));
    for start in bare.functions.keys() {
        assert_eq!(bare.arm_mode(*start), ArmMode::Thumb, "{start:#x}");
    }
    // AArch64 leaf functions that keep no frame have no entry.
    let bare = load(raw.join("calls.windows.arm64.O2.bare.dll"));
    let exported = spans(&load(raw.join("calls.windows.arm64.O2.dll")));
    let found = unwound(&bare);
    assert!(!found.is_empty());
    for span in found {
        assert!(exported.contains(&span), "{span:x?}");
    }
}

#[test]
fn stripped_code_without_an_exception_index_is_scanned_for_functions_in_their_mode() {
    for (bare, original) in [
        ("vectors.arm.O2.bare.elf", "arm32/vectors.arm.O2.elf"),
        ("vectors.thumb.O2.bare.elf", "arm32/vectors.thumb.O2.elf"),
        ("vectors.arm.O2.be.bare.elf", "arm32be/vectors.arm.O2.elf"),
        (
            "vectors.thumb.O2.be.bare.elf",
            "arm32be/vectors.thumb.O2.elf",
        ),
    ] {
        let bare = vlk::lift::load(&common::root().join("tests/raw_fixtures").join(bare)).unwrap();
        let original = vlk::lift::load(&common::fixtures_dir().join(original)).unwrap();
        let starts: Vec<u64> = original.functions.keys().copied().collect();
        assert!(starts.len() > 30);
        assert_eq!(bare.functions.keys().copied().collect::<Vec<_>>(), starts);
        for start in starts {
            assert_eq!(bare.arm_mode(start), original.arm_mode(start), "{start:#x}");
        }
    }
}

#[test]
fn a_stripped_m_profile_image_finds_its_handlers_and_tail_called_functions() {
    let raw = common::root().join("tests/raw_fixtures");
    let stripped = vlk::lift::load(&raw.join("firmware.cortex-m.O2.stripped.elf")).unwrap();
    let original = vlk::lift::load(&raw.join("firmware.cortex-m.O2.elf")).unwrap();
    let starts: Vec<u64> = original.functions.keys().copied().collect();
    // Among them a function only the tail call just before it reaches, one
    // only a call to the next instruction reaches, and one only a table of
    // pointers names, after a call that does not return; the constant
    // tables among the code start none.
    assert_eq!(starts.len(), 22);
    assert_eq!(
        stripped.functions.keys().copied().collect::<Vec<_>>(),
        starts
    );
    for start in starts {
        assert_eq!(stripped.arm_mode(start), ArmMode::Thumb, "{start:#x}");
    }
}

#[test]
fn a_halfword_table_branch_prints_as_a_switch() {
    let path = common::root().join("tests/raw_fixtures/firmware.cortex-m.O2.elf");
    let mut binary = Binary::open(&path).unwrap();
    let report = binary.find_address("report").unwrap();
    let size = binary.image().functions[&report].size.unwrap();
    let blocks =
        vlk::analysis::lifts::lift(binary.program(), report, size, &FxHashSet::default()).unwrap();
    assert!(
        blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .all(|stmt| !matches!(&stmt.kind, StmtKind::Unsupported { .. })),
    );
    let rendered = binary.decompile(report, None).unwrap();
    assert!(rendered.contains("switch ("), "{rendered}");
    assert_eq!(rendered.matches("case ").count(), 16, "{rendered}");
    assert!(!rendered.contains("sub_"), "{rendered}");
}

/// Code in a shared object reads the constants beside it, but for a word the
/// dynamic loader relocates. Skipped without the compiler or the linker.
#[test]
fn constants_in_the_code_of_a_shared_object_are_read() {
    let scratch = common::scratch("arm32-shared-constants");
    let source = scratch.join("constants.s");
    std::fs::write(
        &source,
        ".text\n.arm\n\
         .global fixed\n.type fixed, %function\nfixed:\n ldr r0, 1f\n bx lr\n1: .word 0x12345678\n.size fixed, .-fixed\n\
         .global moved\n.type moved, %function\nmoved:\n ldr r0, 1f\n bx lr\n1: .word fixed\n.size moved, .-moved\n",
    )
    .unwrap();
    let object = scratch.join("constants.so");
    let built = Command::new("clang")
        .args([
            "--target=armv7a-linux-gnueabihf",
            "-shared",
            "-nostdlib",
            "-fuse-ld=lld",
            "-Wl,-z,notext",
        ])
        .arg(&source)
        .arg("-o")
        .arg(&object)
        .output();
    if !built.is_ok_and(|output| output.status.success()) {
        vlk_base::skip_test("the shared constants check: no compiler for the target on PATH");
        return;
    }
    let mut binary = Binary::open(&object).unwrap();
    for (name, read) in [("fixed", false), ("moved", true)] {
        let address = binary.find(name).unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        assert_eq!(code.contains("*("), read, "{code}");
        assert_eq!(code.contains("0x12345678"), !read, "{code}");
    }
}

/// A callee keeps r9 under the standard convention and need not under Apple's.
#[test]
fn a_value_left_in_r9_over_a_call_is_the_callers_own_except_on_apple() {
    for (target, name, kept) in [
        ("armv7-linux-gnueabihf", "outer", true),
        ("armv7-apple-ios7", "_outer", false),
    ] {
        let assembly = format!(
            ".syntax unified\n.text\n.p2align 2\n.globl {name}\n.code 16\n.thumb_func\n\
             {name}:\n push {{r7, lr}}\n mov r9, r0\n blx r1\n mov r0, r9\n pop {{r7, pc}}\n"
        );
        let mut binary = common::compiler::assembled("arm32-r9", target, &assembly);
        let address = binary.find(name).unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        assert_eq!(code.contains("undefined"), !kept, "{target}:\n{code}");
    }
}

/// iOS starts a 64-bit value at any register and passes floats in general registers;
/// the watch does neither.
#[test]
fn values_declared_in_apples_code_are_read_where_they_are_passed() {
    let source = "
        long long second(int a, long long b) { return b + a; }
        double scaled(int a, double b) { return b * a; }
        long long split(int a, int b, int c, long long d) { return d - c; }
        long long stacked(int a, int b, int c, int d, int e, long long f) { return f + e; }
        float sum(float a, float b) { return a + b; }
    ";
    for target in ["armv7-apple-ios7", "armv7k-apple-watchos4"] {
        let target_flag = format!("--target={target}");
        let Some(object) = common::compiler::object_file(
            &format!("arm32-{target}"),
            &[target_flag.as_str(), "-O2", "-g"],
            source,
        ) else {
            continue;
        };
        let mut binary = Binary::open(&object).unwrap();
        for name in ["second", "scaled", "split", "stacked", "sum"] {
            let address = binary.find(&format!("_{name}")).unwrap().addr;
            let code = binary.decompile(address, None).unwrap();
            assert!(
                !code.contains("on entry") && !code.contains("vlk_entry_stack_pointer"),
                "{target}:\n{code}"
            );
        }
    }
}
