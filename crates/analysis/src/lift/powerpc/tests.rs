use rustc_hash::FxHashSet;

use super::{decode, function_starts, text};
use vlk_base::target::Isa;
use vlk_eval::eval;
use vlk_ir::ir::{FunctionIr, StmtKind};
use vlk_loader::loader::Image;

const RETURN: u32 = 0x4e80_0020;
const BIG: super::Variant = super::Variant {
    wide: false,
    big: true,
};

fn code(words: &[u32]) -> Vec<u8> {
    words.iter().flat_map(|word| word.to_be_bytes()).collect()
}

fn lifted(words: &[u32]) -> FunctionIr {
    let bytes = code(words);
    let size = bytes.len() as u64;
    let program = vlk_program::program::Program::new(Image::from_code(Isa::PowerPc, 0x1000, bytes));
    let mut ir = FunctionIr::single_block(Isa::PowerPc, Vec::new());
    ir.big_endian = true;
    ir.blocks = crate::lift::lift(&program, 0x1000, size, &FxHashSet::default()).unwrap();
    ir
}

/// What the code returns given r3 and r4.
fn run(ir: &FunctionIr, r3: u32, r4: u32) -> u64 {
    let registers = [
        (0, u64::from(r3)),
        (1, u64::from(r4)),
        (vlk_arch::arch::powerpc::SP, 0x7f00_0000),
    ];
    let setup = eval::Setup {
        seed: 0,
        convention: eval::Convention {
            arguments: &[],
            clobbered: &[],
        },
        registers: &registers,
        memory: &[],
        step_limit: 100,
    };
    match eval::run(ir, &setup) {
        eval::Outcome::Return { value, .. } => value,
        outcome => panic!("{outcome:?}\n{}", ir.render()),
    }
}

#[test]
fn instructions_decode_to_their_usual_text() {
    for (word, wide, expected) in [
        (0x7c63_2214u32, false, "add 3, 3, 4"),
        (0x9421_fff0, false, "stwu 1, -16(1)"),
        (0x7c08_02a6, false, "mflr 0"),
        (0x9001_0014, false, "stw 0, 20(1)"),
        (0x4e80_0020, false, "blr"),
        (0x4d80_0020, false, "bclr 12, 0"),
        (0x4e80_0420, false, "bctr"),
        (0x4800_0011, false, "bl 0x1010"),
        (0x4182_0008, false, "bt 2, 0x1008"),
        (0x4200_fff8, false, "bdnz 0xff8"),
        (0x5463_103a, false, "slwi 3, 3, 2"),
        (0x7c83_2378, false, "mr 3, 4"),
        (0x3860_ffff, false, "li 3, -1"),
        (0x3c60_1234, false, "lis 3, 4660"),
        (0x7c03_2000, false, "cmpw 3, 4"),
        (0x7c63_21d6, false, "mullw 3, 3, 4"),
        (0xfc21_102a, false, "fadd 1, 1, 2"),
        (0x4400_0002, false, "sc"),
        (0xe861_0008, true, "ld 3, 8(1)"),
        (0xfbe1_fff8, true, "std 31, -8(1)"),
        (0xf821_ffe1, true, "stdu 1, -32(1)"),
        (0xe885_0011, true, "ldu 4, 16(5)"),
        (0xe865_0006, true, "lwa 3, 4(5)"),
        (0x7863_0020, true, "clrldi 3, 3, 32"),
        (0x7883_1f24, true, "sldi 3, 4, 3"),
        (0x7883_1724, true, "rldicr 3, 4, 2, 60"),
        (0x7883_4408, true, "rldic 3, 4, 8, 16"),
        (0x7883_000e, true, "rldimi 3, 4, 32, 0"),
        (0x7c63_fe76, true, "sradi 3, 3, 63"),
        (0x7c83_07b4, true, "extsw 3, 4"),
        (0x7c23_2000, true, "cmpd 3, 4"),
        (0x7c63_21d2, true, "mulld 3, 3, 4"),
        (0x7c63_23d2, true, "divd 3, 3, 4"),
        (0x7c63_2392, true, "divdu 3, 3, 4"),
        (0x7c40_1e99, true, "lxvd2x 34, 0, 3"),
        (0xf001_0a50, true, "xxswapd 0, 1"),
        (0xf082_1f1f, true, "xvcmpeqdp. 36, 34, 35"),
    ] {
        let instruction = decode::decode(word, wide).unwrap();
        assert_eq!(
            text::text(&instruction, 0x1000, wide),
            expected,
            "{word:#x}"
        );
    }
    // The word zero is the illegal instruction, as a function's padding.
    let illegal = decode::decode(0, false).unwrap();
    assert_eq!(text::text(&illegal, 0x1000, false), ".long 0x0");
    // The doubleword instructions are not 32-bit code.
    assert_eq!(decode::decode(0xe861_0008, false), None);
}

#[test]
fn update_forms_that_name_their_base_as_target_or_zero_do_not_decode() {
    // lwzu 3, 4(4) and lwzu 3, 4(0) against lwzu 3, 4(3).
    assert!(decode::decode(0x8464_0004, false).is_some());
    assert_eq!(decode::decode(0x8463_0004, false), None);
    assert_eq!(decode::decode(0x8460_0004, false), None);
    // stwu 3, 4(0)
    assert_eq!(decode::decode(0x9460_0004, false), None);
    // lmw 3, 0(4), which would load its own base.
    assert_eq!(decode::decode(0xb864_0000, false), None);
    assert!(decode::decode(0xbbc1_0000, false).is_some());
}

#[test]
fn a_load_into_its_index_updates_the_base_with_the_address_it_read() {
    // lwzux 4, 3, 4; blr: r3 becomes the address, not r3 plus the word.
    let ir = lifted(&[0x7c83_206e, 0x4e80_0020]);
    let registers = [
        (0, 0x5000),
        (1, 0x10),
        (vlk_arch::arch::powerpc::SP, 0x7f00_0000),
    ];
    let setup = eval::Setup {
        seed: 0,
        convention: eval::Convention {
            arguments: &[],
            clobbered: &[],
        },
        registers: &registers,
        memory: &[],
        step_limit: 100,
    };
    match eval::run(&ir, &setup) {
        eval::Outcome::Return { value, .. } => assert_eq!(value & 0xffff_ffff, 0x5010),
        outcome => panic!("{outcome:?}\n{}", ir.render()),
    }
}

#[test]
fn a_division_that_records_overflow_sets_it_for_a_zero_or_negated_least_divisor() {
    let lifted_as = |isa: Isa, words: &[u32]| {
        if isa == Isa::PowerPc {
            return lifted(words);
        }
        let bytes: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
        let size = bytes.len() as u64;
        let program = vlk_program::program::Program::new(Image::from_code(isa, 0x1000, bytes));
        let mut ir = FunctionIr::single_block(isa, Vec::new());
        ir.blocks = crate::lift::lift(&program, 0x1000, size, &FxHashSet::default()).unwrap();
        ir
    };
    let run = |ir: &FunctionIr, r3: u64, r4: u64| {
        let registers = [(0, r3), (1, r4), (vlk_arch::arch::powerpc::SP, 0x7f00_0000)];
        let setup = eval::Setup {
            seed: 0,
            convention: eval::Convention {
                arguments: &[],
                clobbered: &[],
            },
            registers: &registers,
            memory: &[],
            step_limit: 100,
        };
        match eval::run(ir, &setup) {
            eval::Outcome::Return { value, .. } => value,
            outcome => panic!("{outcome:?}\n{}", ir.render()),
        }
    };
    // The big-endian word and the little-endian doubleword forms of
    // divwo. 3, 3, 4; divwuo. 3, 3, 4; divdo. 3, 3, 4; divduo. 3, 3, 4,
    // with a dividend whose quotient by 2 is known, and the least value.
    for (name, isa, divide, signed, (dividend, quotient), least) in [
        (
            "divwo.",
            Isa::PowerPc,
            0x7c63_27d7,
            true,
            (7, 3),
            0x8000_0000,
        ),
        (
            "divwuo.",
            Isa::PowerPc,
            0x7c63_2797,
            false,
            (7, 3),
            0x8000_0000,
        ),
        (
            "divdo.",
            Isa::PowerPc64,
            0x7c63_27d3,
            true,
            (1 << 40, 1 << 39),
            1 << 63,
        ),
        (
            "divduo.",
            Isa::PowerPc64,
            0x7c63_2793,
            false,
            (1 << 40, 1 << 39),
            1 << 63,
        ),
    ] {
        let divided = lifted_as(isa, &[divide, RETURN]);
        // li 5, 0; mtxer 5; the division; mfcr 3; rlwinm 3, 3, 4, 31, 31:
        // the summary overflow bit of cr0.
        let overflow = lifted_as(
            isa,
            &[
                0x38a0_0000,
                0x7ca1_03a6,
                divide,
                0x7c60_0026,
                0x5463_27fe,
                RETURN,
            ],
        );
        let mask = if isa == Isa::PowerPc {
            0xffff_ffff
        } else {
            u64::MAX
        };
        assert_eq!(run(&divided, dividend, 2) & mask, quotient, "{name}");
        assert_eq!(run(&overflow, 7, 2), 0, "{name}");
        assert_eq!(run(&overflow, least, mask), u64::from(signed), "{name}");
        assert_eq!(run(&overflow, least + 1, mask), 0, "{name}");
        // A zero divisor leaves the quotient undefined, which the evaluator
        // does not run past; the overflow bit tests for it.
        assert!(
            overflow.render().contains("eq r4, #0x0"),
            "{name}\n{}",
            overflow.render()
        );
    }
}

#[test]
fn the_frame_link_and_the_saved_return_address_are_not_stores() {
    // mflr 0; stwu 1, -16(1); stw 0, 20(1); addi 1, 1, 16; mtlr 0; blr
    let ir = lifted(&[
        0x7c08_02a6,
        0x9421_fff0,
        0x9001_0014,
        0x3821_0010,
        0x7c08_03a6,
        RETURN,
    ]);
    let stores = ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter(|stmt| matches!(&stmt.kind, StmtKind::Store { .. }))
        .count();
    assert_eq!(stores, 0, "{}", ir.render());
}

#[test]
fn a_call_to_a_local_entry_starts_the_function_at_its_global_entry() {
    let little = super::Variant {
        wide: true,
        big: false,
    };
    // f: blr; g: addis 2, 12, 2; addi 2, 2, -32680; blr; h: bl g+8
    let bytes: Vec<u8> = [RETURN, 0x3c4c_0002, 0x3842_8058, RETURN, 0x4bff_fff9]
        .iter()
        .flat_map(|word| word.to_le_bytes())
        .collect();
    let starts = function_starts(&bytes, 0x1000, little);
    assert!(starts.contains(&0x1004), "{starts:x?}");
    assert!(!starts.contains(&0x100c), "{starts:x?}");
}

#[test]
fn functions_start_after_returns_and_at_frames_opened_after_calls() {
    // f: blr; g: stwu 1, -16(1); addi 1, 1, 16; blr
    let starts = function_starts(
        &code(&[RETURN, 0x9421_fff0, 0x3821_0010, RETURN]),
        0x1000,
        BIG,
    );
    assert!(starts.contains(&0x1004), "{starts:x?}");
    // A conditional return does not end a function.
    let starts = function_starts(&code(&[0x4d80_0020, 0x3860_0001, RETURN]), 0x1000, BIG);
    assert!(!starts.contains(&0x1004), "{starts:x?}");
}

#[test]
fn an_unsupported_conditional_call_names_its_whole_64_bit_target() {
    // bcl 4, 2, +0x10 above 4 GiB; blr
    let bytes: Vec<u8> = [0x4082_0011, RETURN]
        .iter()
        .flat_map(|word| word.to_le_bytes())
        .collect();
    let size = bytes.len() as u64;
    let base = 0x1_0000_1000;
    let program = vlk_program::program::Program::new(Image::from_code(Isa::PowerPc64, base, bytes));
    let blocks = crate::lift::lift(&program, base, size, &FxHashSet::default()).unwrap();
    let texts: Vec<&str> = blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Unsupported { text, .. } => Some(text.as_str()),
            _ => None,
        })
        .collect();
    assert!(
        texts.iter().any(|text| text.contains("0x100001010")),
        "{texts:?}"
    );
}

#[test]
fn a_counter_in_r30_keeps_counting() {
    // li r30, 0; loop: addi r30, r30, 1; cmpwi r30, 10; bne loop; mr r3, r30; blr
    let ir = lifted(&[
        0x3bc0_0000,
        0x3bde_0001,
        0x2c1e_000a,
        0x4082_fff8,
        0x7fc3_f378,
        RETURN,
    ]);
    assert_eq!(run(&ir, 0, 0), 10, "{}", ir.render());
}
