use rustc_hash::FxHashSet;

use super::{decode, function_starts, mask, text};
use vlk_base::target::Isa;
use vlk_eval::eval;
use vlk_ir::ir::{FunctionIr, Stmt};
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
    for (word, expected) in [
        (0x7c63_2214u32, "add 3, 3, 4"),
        (0x9421_fff0, "stwu 1, -16(1)"),
        (0x7c08_02a6, "mflr 0"),
        (0x9001_0014, "stw 0, 20(1)"),
        (0x4e80_0020, "blr"),
        (0x4d80_0020, "bclr 12, 0"),
        (0x4e80_0420, "bctr"),
        (0x4800_0011, "bl 0x1010"),
        (0x4182_0008, "bt 2, 0x1008"),
        (0x4200_fff8, "bdnz 0xff8"),
        (0x5463_103a, "slwi 3, 3, 2"),
        (0x7c83_2378, "mr 3, 4"),
        (0x3860_ffff, "li 3, -1"),
        (0x3c60_1234, "lis 3, 4660"),
        (0x7c03_2000, "cmpw 3, 4"),
        (0x7c63_21d6, "mullw 3, 3, 4"),
        (0xfc21_102a, "fadd 1, 1, 2"),
        (0x4400_0002, "sc"),
    ] {
        let instruction = decode::decode(word, false).unwrap();
        assert_eq!(
            text::text(&instruction, 0x1000, false),
            expected,
            "{word:#x}"
        );
    }
    // The word zero is the illegal instruction, as a function's padding.
    let illegal = decode::decode(0, false).unwrap();
    assert_eq!(text::text(&illegal, 0x1000, false), ".long 0x0");
}

#[test]
fn doubleword_and_vector_instructions_decode_to_their_usual_text() {
    for (word, expected) in [
        (0xe861_0008u32, "ld 3, 8(1)"),
        (0xfbe1_fff8, "std 31, -8(1)"),
        (0xf821_ffe1, "stdu 1, -32(1)"),
        (0xe885_0011, "ldu 4, 16(5)"),
        (0xe865_0006, "lwa 3, 4(5)"),
        (0x7863_0020, "clrldi 3, 3, 32"),
        (0x7883_1f24, "sldi 3, 4, 3"),
        (0x7883_1724, "rldicr 3, 4, 2, 60"),
        (0x7883_4408, "rldic 3, 4, 8, 16"),
        (0x7883_000e, "rldimi 3, 4, 32, 0"),
        (0x7c63_fe76, "sradi 3, 3, 63"),
        (0x7c83_07b4, "extsw 3, 4"),
        (0x7c23_2000, "cmpd 3, 4"),
        (0x7c63_21d2, "mulld 3, 3, 4"),
        (0x7c63_23d2, "divd 3, 3, 4"),
        (0x7c63_2392, "divdu 3, 3, 4"),
        (0x7c40_1e99, "lxvd2x 34, 0, 3"),
        (0xf001_0a50, "xxswapd 0, 1"),
        (0xf082_1f1f, "xvcmpeqdp. 36, 34, 35"),
    ] {
        let instruction = decode::decode(word, true).unwrap();
        assert_eq!(
            text::text(&instruction, 0x1000, true),
            expected,
            "{word:#x}"
        );
    }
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
fn masks_wrap_round_the_word() {
    assert_eq!(mask(0, 31), 0xffff_ffff);
    assert_eq!(mask(0, 0), 0x8000_0000);
    assert_eq!(mask(31, 31), 1);
    assert_eq!(mask(24, 7), 0xff00_00ff);
}

#[test]
fn a_conditional_return_returns_only_when_its_bit_is_set() {
    // cmpw 3, 4; mr 3, 4; bltlr; li 3, 9; blr
    let ir = lifted(&[0x7c03_2000, 0x7c83_2378, 0x4d80_0020, 0x3860_0009, RETURN]);
    assert_eq!(run(&ir, 1, 5), 5);
    assert_eq!(run(&ir, 5, 1), 9);
    assert_eq!(run(&ir, 0xffff_ffff, 0), 0);
}

#[test]
fn a_condition_bit_moved_out_of_the_condition_register_is_that_bit() {
    // cmpw 3, 4; mfcr 3; rlwinm 3, 3, 1, 31, 31: the bit of 3 < 4.
    let ir = lifted(&[0x7c03_2000, 0x7c60_0026, 0x5463_0ffe, RETURN]);
    assert_eq!(run(&ir, 1, 2), 1);
    assert_eq!(run(&ir, 2, 1), 0);
    assert_eq!(run(&ir, 0x8000_0000, 0), 1);
    // The whole register, cleared first, gives the four bits of cr0 at
    // the top: li 5, 0; mtcrf 255, 5; mtxer 5; cmpw 3, 4; mfcr 3.
    let ir = lifted(&[
        0x38a0_0000,
        0x7caf_f120,
        0x7ca1_03a6,
        0x7c03_2000,
        0x7c60_0026,
        RETURN,
    ]);
    assert_eq!(run(&ir, 1, 2), 0x8000_0000);
    assert_eq!(run(&ir, 2, 1), 0x4000_0000);
    assert_eq!(run(&ir, 2, 2), 0x2000_0000);
}

#[test]
fn a_carry_goes_from_one_addition_to_the_next() {
    // addc 3, 3, 4; li 5, 0; adde 3, 5, 5: the carry out of r3 + r4.
    let ir = lifted(&[0x7c63_2014, 0x38a0_0000, 0x7c65_2914, RETURN]);
    assert_eq!(run(&ir, 0xffff_ffff, 1), 1);
    assert_eq!(run(&ir, 0xffff_fffe, 1), 0);
}

#[test]
fn a_division_that_records_overflow_sets_it_for_a_zero_or_negated_least_divisor() {
    for (divide, signed) in [(0x7c6327d7, true), (0x7c632797, false)] {
        let quotient = lifted(&[divide, RETURN]);
        // li 5, 0; mtxer 5; then the division; mfcr 3; rlwinm 3, 3, 4, 31, 31:
        // the summary overflow bit of cr0.
        let overflow = lifted(&[
            0x38a0_0000,
            0x7ca1_03a6,
            divide,
            0x7c60_0026,
            0x546327fe,
            RETURN,
        ]);
        assert_eq!(run(&quotient, 7, 2) & 0xffff_ffff, 3);
        assert_eq!(run(&overflow, 7, 2), 0);
        // A zero divisor leaves the quotient undefined, which the evaluator
        // does not run past.
        assert!(
            overflow.render().contains("eq r4, #0x0"),
            "{}",
            overflow.render()
        );
        assert_eq!(run(&overflow, 0x8000_0000, 0xffff_ffff), u64::from(signed));
        assert_eq!(run(&overflow, 0x8000_0001, 0xffff_ffff), 0);
    }
}

#[test]
fn a_doubleword_division_that_records_overflow_sets_it_for_a_negated_least_divisor() {
    let lifted = |words: &[u32]| {
        let bytes: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
        let size = bytes.len() as u64;
        let program =
            vlk_program::program::Program::new(Image::from_code(Isa::PowerPc64, 0x1000, bytes));
        let mut ir = FunctionIr::single_block(Isa::PowerPc64, Vec::new());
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
    for (divide, signed) in [(0x7c6327d3, true), (0x7c632793, false)] {
        let quotient = lifted(&[divide, RETURN]);
        // li 5, 0; mtxer 5; the division; mfcr 3; rlwinm 3, 3, 4, 31, 31.
        let overflow = lifted(&[
            0x38a0_0000,
            0x7ca1_03a6,
            divide,
            0x7c60_0026,
            0x546327fe,
            RETURN,
        ]);
        assert_eq!(run(&quotient, 1 << 40, 2), 1 << 39);
        assert_eq!(run(&overflow, 7, 2), 0);
        assert_eq!(run(&overflow, 1 << 63, u64::MAX), u64::from(signed));
        assert_eq!(run(&overflow, 0x8000_0000, 0xffff_ffff), 0);
        assert!(
            overflow.render().contains("eq r4, #0x0"),
            "{}",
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
        .filter(|stmt| matches!(stmt, Stmt::Store { .. }))
        .count();
    assert_eq!(stores, 0, "{}", ir.render());
}

#[test]
fn a_single_rounded_once_is_read_back_as_that_single() {
    // fadds 1, 1, 2; fmuls 1, 1, 1; blr: the second reads the first's
    // single, not the single of its double.
    let ir = lifted(&[0xec21_102a, 0xec21_0072, RETURN]);
    let rendered = ir.render();
    assert_eq!(rendered.matches("f.dtof.s(f1)").count(), 1, "{rendered}");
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
        .filter_map(|stmt| match stmt {
            Stmt::Unsupported { text, .. } => Some(text.as_str()),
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
