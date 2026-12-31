use rustc_hash::FxHashSet;
use vlk_arch::arch::RegisterIndex;

use super::{Machine, decode, text};
use crate::lift::testing;
use vlk_base::target::Isa;
use vlk_eval::eval;
use vlk_ir::ir::{Call, FunctionIr, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_program::program::Program;

const RETURN: u32 = 0x4e80_0020;
const BIG: super::Variant = super::Variant {
    wide: false,
    big: true,
};

fn code(words: &[u32]) -> Vec<u8> {
    words.iter().flat_map(|word| word.to_be_bytes()).collect()
}

fn lifted(words: &[u32]) -> FunctionIr {
    testing::lifted(Isa::PowerPc, code(words))
}

fn function_starts(bytes: &[u8], base: u64, variant: super::Variant) -> Vec<u64> {
    crate::lift::scan::starts::function_starts(
        &super::units(bytes, base, variant),
        base,
        bytes.len() as u64,
        &FxHashSet::default(),
    )
}

fn outcome(ir: &FunctionIr, r3: u32, r4: u32) -> eval::Outcome {
    let registers = [
        (0, u64::from(r3)),
        (1, u64::from(r4)),
        (vlk_arch::arch::powerpc::SP, 0x7f00_0000),
    ];
    eval::run(ir, &testing::setup(&registers))
}

/// What the code returns given r3 and r4.
fn run(ir: &FunctionIr, r3: u32, r4: u32) -> u64 {
    match outcome(ir, r3, r4) {
        eval::Outcome::Return { value, .. } => value,
        outcome => panic!("{outcome:?}\n{}", ir.render()),
    }
}

#[test]
fn instructions_decode_to_their_usual_text() {
    for (word, wide, expected) in [
        (0x7c63_2214u32, false, "add 3, 3, 4"),
        (0xfc82_1808, true, "xsaddqp 4, 2, 3"),
        (0xfc00_0810, false, "fcpsgn 0, 0, 1"),
        (0x1082_1f44, true, "vslv 4, 2, 3"),
        (0x1082_1f04, true, "vsrv 4, 2, 3"),
        (0x1082_1885, true, "vrlwmi 4, 2, 3"),
        (0x1082_18c5, true, "vrldmi 4, 2, 3"),
        (0x1082_1985, true, "vrlwnm 4, 2, 3"),
        (0x1082_19c5, true, "vrldnm 4, 2, 3"),
        (0xf082_1b0f, true, "xvmaddadp 36, 34, 35"),
        (0xf082_1b4f, true, "xvmaddmdp 36, 34, 35"),
        (0xf082_1fcf, true, "xvnmsubmdp 36, 34, 35"),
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
    match eval::run(&ir, &testing::setup(&registers)) {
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
        let bytes = words.iter().flat_map(|word| word.to_le_bytes()).collect();
        testing::lifted(isa, bytes)
    };
    let run = |ir: &FunctionIr, r3: u64, r4: u64| {
        let registers = [(0, r3), (1, r4), (vlk_arch::arch::powerpc::SP, 0x7f00_0000)];
        match eval::run(ir, &testing::setup(&registers)) {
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
fn a_condition_bit_the_caller_left_reaches_no_other_bit_of_the_word() {
    // mfcr 3; rotlwi 3, 3, 28; blr
    let ir = lifted(&[0x7c60_0026, 0x5463_e03e, RETURN]);
    let left: Vec<_> = (0..32)
        .map(|bit| (vlk_arch::arch::powerpc::condition(bit), u64::MAX << 1))
        .collect();
    match eval::run(&ir, &testing::setup(&left)) {
        eval::Outcome::Return { value, .. } => assert_eq!(value, 0, "{}", ir.render()),
        outcome => panic!("{outcome:?}\n{}", ir.render()),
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
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter(|stmt| matches!(&stmt.kind, StmtKind::Store { .. }))
        .count();
    assert_eq!(stores, 0, "{}", ir.render());
}

#[test]
fn a_call_of_the_word_before_the_table_leaves_the_address_of_the_table() {
    // At 0x1000: mflr 0; bl 0x10fc; mflr 3; mtlr 0; blr
    let words = [0x7c08_02a6, 0x4800_00f9, 0x7c68_02a6, 0x7c08_03a6, RETURN];
    let mut image = Image::from_code(Isa::PowerPc, 0x1000, code(&words));
    image.global_pointer = Some(0x1100);
    let ir = testing::lifted_image(image);
    assert_eq!(run(&ir, 0, 0), 0x1100);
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
fn a_conditional_call_goes_to_its_whole_64_bit_target() {
    // bcl 4, 2, +0x10 above 4 GiB; blr
    let bytes: Vec<u8> = [0x4082_0011, RETURN]
        .iter()
        .flat_map(|word| word.to_le_bytes())
        .collect();
    let size = bytes.len() as u64;
    let base = 0x1_0000_1000;
    let program = vlk_program::program::Program::new(Image::from_code(Isa::PowerPc64, base, bytes));
    let blocks = crate::analysis::lifts::lift(&program, base, size, &FxHashSet::default()).unwrap();
    assert!(
        blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
            matches!(stmt.call(), Some(Call { target, .. }) if *target == Some(0x1_0000_1010))
        }),
        "{blocks:?}"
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

#[test]
fn a_trap_happens_always_only_where_its_conditions_leave_no_order_out() {
    // twi TO, 3, 5; li 3, 1; blr
    let trapping = |to: u32| lifted(&[0x0c03_0005 | to << 21, 0x3860_0001, RETURN]);
    for (to, traps) in [
        // Below or above is any value but five, as signed less or greater is.
        (0x03, [true, false, true, true]),
        (0x0b, [true, false, true, true]),
        (0x13, [true, false, true, true]),
        (0x18, [true, false, true, true]),
        (0x1b, [true, false, true, true]),
        (0x01, [false, false, true, true]),
        (0x02, [true, false, false, false]),
        (0x07, [true; 4]),
        (0x1c, [true; 4]),
        (0x1f, [true; 4]),
    ] {
        let ir = trapping(to);
        for (value, traps) in [4, 5, 6, u32::MAX].into_iter().zip(traps) {
            let outcome = outcome(&ir, value, 0);
            if traps {
                assert!(
                    matches!(outcome, eval::Outcome::Trap { .. }),
                    "{to:#x} {value:#x}"
                );
            } else {
                assert!(
                    matches!(outcome, eval::Outcome::Return { value: 1, .. }),
                    "{to:#x} {value:#x} {outcome:?}"
                );
            }
        }
        let starts = function_starts(
            &code(&[0x0c03_0005 | to << 21, 0x3860_0001, RETURN]),
            0x1000,
            BIG,
        );
        assert_eq!(starts.contains(&0x1004), traps == [true; 4], "{to:#x}");
    }
}

#[test]
fn a_link_to_the_next_instruction_only_sets_the_link_register() {
    // bl to the next instruction; mflr 3; blr
    let ir = lifted(&[0x4800_0005, 0x7c68_02a6, RETURN]);
    assert_eq!(run(&ir, 0, 0), 0x1004);
    // stwu 1, -16(1); bl to the next instruction; mflr 0; addi 1, 1, 16; blr
    let starts = function_starts(
        &code(&[0x9421_fff0, 0x4800_0005, 0x7c08_02a6, 0x3821_0010, RETURN]),
        0x1000,
        BIG,
    );
    assert_eq!(starts, [0u64; 0], "{starts:x?}");
}

#[test]
fn a_conditional_link_calls_only_when_its_condition_holds() {
    const MTLR: u32 = 0x7c88_03a6; // mtlr 4
    const MTCTR: u32 = 0x7c88_03a6 | 1 << 16; // mtctr 4
    for (name, set, call) in [
        ("bltl", MTLR, 0x4180_0011),
        ("bltlrl", MTLR, 0x4d80_0021),
        ("bltctrl", MTCTR, 0x4d80_0421),
    ] {
        // cmpwi 3, 0; the call; li 3, 6; blr
        let ir = lifted(&[set, 0x2c03_0000, call, 0x3860_0006, RETURN]);
        for (r3, called) in [(5, 0), (u32::MAX, 1)] {
            let outcome = outcome(&ir, r3, 0x2000);
            let eval::Outcome::Return {
                value: 6, calls, ..
            } = &outcome
            else {
                panic!("{name}: {outcome:?}\n{}", ir.render());
            };
            assert_eq!(calls.len(), called, "{name}\n{}", ir.render());
        }
    }
    // mtctr 3; bdnzl +16; li 3, 6; blr
    let ir = lifted(&[0x7c69_03a6, 0x4200_0011, 0x3860_0006, RETURN]);
    for (r3, called) in [(1, 0), (2, 1)] {
        let eval::Outcome::Return { calls, .. } = outcome(&ir, r3, 0) else {
            panic!("{}", ir.render());
        };
        assert_eq!(calls.len(), called, "{}", ir.render());
    }
}

#[test]
fn code_goes_on_past_a_word_that_does_not_decode() {
    // addi 3, 3, 1; a word of no instruction; li 3, 6; blr
    let words = [0x3863_0001, 0x1400_0000, 0x3860_0006, RETURN];
    let ir = lifted(&words);
    let stmts: Vec<&Stmt> = ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .collect();
    assert!(
        stmts.iter().any(
            |stmt| matches!(&stmt.kind, StmtKind::Unsupported { text, .. } if text.starts_with("undecodable"))
        ) && matches!(stmts.last(), Some(Stmt { kind: StmtKind::Ret { .. }, .. })),
        "{}",
        ir.render()
    );
    assert_eq!(function_starts(&code(&words), 0x1000, BIG), [0u64; 0]);
}

#[test]
fn zero_words_after_a_function_are_padding() {
    // blr; three zero words; li 3, 6; blr
    let words = [RETURN, 0, 0, 0, 0x3860_0006, RETURN];
    assert_eq!(function_starts(&code(&words), 0x1000, BIG), [0x1010]);
}

#[test]
fn traps_after_a_function_fill_space_unless_something_leads_to_them() {
    const TRAP: u32 = 0x7fe0_0008;
    for (name, words, expected) in [
        (
            // blr; zero; trap; trap; li 3, 6; blr
            "filling",
            &[RETURN, 0, TRAP, TRAP, 0x3860_0006, RETURN][..],
            &[0x1010][..],
        ),
        (
            // bl g; blr; g: trap
            "a function that is called",
            &[0x4800_0009, RETURN, TRAP],
            &[0x1008],
        ),
        (
            // b h; g: li 3, 6; blr; h: trap
            "a function that another jumps to",
            &[0x4800_000c, 0x3860_0006, RETURN, TRAP],
            &[0x1004, 0x100c],
        ),
    ] {
        assert_eq!(
            function_starts(&code(words), 0x1000, BIG),
            expected,
            "{name}"
        );
    }
}

#[test]
fn the_traceback_table_after_a_function_is_no_code() {
    // blr; the table; li 3, 6; blr
    for table in [
        // No optional field.
        &[0u8, 0, 0, 0, 0, 0, 0, 1, 0x80, 0, 0, 0][..],
        // The parameters, the offset of the table, the name `f` and padding.
        &[
            0, 0, 0, 0, 0, 0, 0x20, 0x41, 0x80, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, b'f', 0,
        ],
    ] {
        let mut bytes = code(&[RETURN]);
        bytes.extend_from_slice(table);
        let next = 0x1000 + bytes.len() as u64;
        bytes.extend(code(&[0x3860_0006, RETURN]));
        let wide = super::Variant {
            wide: true,
            big: true,
        };
        assert_eq!(function_starts(&bytes, 0x1000, wide), [next]);
    }
}

#[test]
fn the_return_address_stored_in_the_frame_is_a_value_like_any_other() {
    // mflr 0; stwu 1, -32(1); stw 0, 8(1); lwz 3, 8(1); stw 0, 36(1); addi 1, 1, 32; blr
    let ir = lifted(&[
        0x7c08_02a6,
        0x9421_ffe0,
        0x9001_0008,
        0x8061_0008,
        0x9001_0024,
        0x3821_0020,
        RETURN,
    ]);
    // mflr 3; blr
    let link = lifted(&[0x7c68_02a6, RETURN]);
    assert_eq!(run(&ir, 0, 0), run(&link, 0, 0), "{}", ir.render());
}

#[test]
fn a_jump_to_the_test_of_a_rotated_loop_starts_no_function() {
    // li 5, 0; b test; body: addi 5, 5, 1; test: cmpw 5, 3; blt body;
    // mr 3, 5; blr
    let words = [
        0x38a0_0000,
        0x4800_0008,
        0x38a5_0001,
        0x7c05_1800,
        0x4180_fff8,
        0x7ca3_2b78,
        RETURN,
    ];
    assert_eq!(function_starts(&code(&words), 0x1000, BIG), [0u64; 0]);
}

#[test]
fn a_double_moves_to_the_single_in_the_first_word_and_back() {
    // mtvsrd 1, 3; xscvdpspn or xscvspdpn 2, 1; mfvsrd 3, 2; blr
    for (convert, from, to) in [
        (0xf040_0c2c, 1.5_f64.to_bits(), 0x3fc0_0000_3fc0_0000),
        (0xf040_0d2c, 0x3fc0_0000_0000_0000, 1.5_f64.to_bits()),
    ] {
        let words: [u32; 4] = [0x7c23_0166, convert, 0x7c43_0066, RETURN];
        let bytes = words.iter().flat_map(|word| word.to_le_bytes()).collect();
        let ir = testing::lifted(Isa::PowerPc64, bytes);
        let outcome = eval::run(&ir, &testing::setup(&[(0, from)]));
        assert!(
            matches!(outcome, eval::Outcome::Return { value, .. } if value == to),
            "{outcome:?}\n{}",
            ir.render()
        );
    }
}

#[test]
fn a_magnitude_takes_the_sign_of_another_float() {
    // mtfprd 1, 3; mtfprd 2, 4; fcpsgn 1, 1, 2; mffprd 3, 1; blr
    let words: [u32; 5] = [0x7c23_0166, 0x7c44_0166, 0xfc21_1010, 0x7c23_0066, RETURN];
    let bytes = words.iter().flat_map(|word| word.to_le_bytes()).collect();
    let ir = testing::lifted(Isa::PowerPc64, bytes);
    let arguments = [(0, (-0.0_f64).to_bits()), (1, 2.5_f64.to_bits())];
    let outcome = eval::run(&ir, &testing::setup(&arguments));
    assert!(
        matches!(outcome, eval::Outcome::Return { value, .. } if value == (-2.5_f64).to_bits()),
        "{outcome:?}\n{}",
        ir.render()
    );
}

#[test]
fn vectors_shift_by_element_and_as_a_whole() {
    // mtvsrd 34, 3; mtvsrd 35, 4; xxmrghd 36, 34, 35; xxmrghd 35, 35, 34; vmr 2, 4;
    // the shift of v2 by v3 into v4; mfvsrd 3, 36, after xxswapd 36, 36 for the second half
    let (a, b) = (0x8123_4567_89ab_cdef_u64, 0x0102_030c_3f07_4204_u64);
    let elements = |bits: u32, value: u64, count: u64, op: &dyn Fn(u64, u32) -> u64| {
        let ones = u64::MAX >> (64 - bits);
        (0..64 / bits).fold(0, |out, index| {
            let at = index * bits;
            let by = (count >> at) as u32 & (bits - 1);
            out | (op(value >> at & ones, by) & ones) << at
        })
    };
    let mut cases = Vec::new();
    for (index, bits) in [8u32, 16, 32, 64].into_iter().enumerate() {
        let left = |value: u64, by: u32| value << by;
        let right = |value: u64, by: u32| value >> by;
        let signed =
            |value: u64, by: u32| ((value << (64 - bits)) as i64 >> (64 - bits) >> by) as u64;
        let rotated = |value: u64, by: u32| value << by | (value >> 1) >> (bits - 1 - by);
        let long = |xo: [u32; 4]| xo[index];
        for (xo, op) in [
            (
                long([260, 324, 388, 1476]),
                &left as &dyn Fn(u64, u32) -> u64,
            ),
            (long([516, 580, 644, 1732]), &right),
            (long([772, 836, 900, 964]), &signed),
            (long([4, 68, 132, 196]), &rotated),
        ] {
            cases.push((xo, elements(bits, a, b, op), elements(bits, b, a, op)));
        }
    }
    // The last byte of v3, 0xef: seven bits, or thirteen bytes.
    let whole = u128::from(a) << 64 | u128::from(b);
    let halves = |value: u128| ((value >> 64) as u64, value as u64);
    for (xo, value) in [
        (452, whole << 7),
        (708, whole >> 7),
        (1036, whole << 104),
        (1100, whole >> 104),
        (44, whole),
        (44 | 3 << 6, whole << 24 | u128::from(b) >> 40),
        (
            44 | 11 << 6,
            whole << 88 | (u128::from(b) << 64 | u128::from(a)) >> 40,
        ),
    ] {
        let (high, low) = halves(value);
        cases.push((xo, high, low));
    }
    for (xo, high, low) in cases {
        for (second, expected) in [(false, high), (true, low)] {
            let mut words = vec![
                0x7c43_0167,
                0x7c64_0167,
                0xf082_1857,
                0xf063_1057,
                0x1044_2484,
                4 << 26 | 4 << 21 | 2 << 16 | 3 << 11 | xo,
            ];
            if second {
                words.push(0xf084_2257);
            }
            words.extend([0x7c83_0067, RETURN]);
            let bytes = words.iter().flat_map(|word| word.to_le_bytes()).collect();
            let ir = testing::lifted(Isa::PowerPc64, bytes);
            let outcome = eval::run(&ir, &testing::setup(&[(0, a), (1, b)]));
            assert!(
                matches!(outcome, eval::Outcome::Return { value, .. } if value == expected),
                "{xo} {second}: {expected:x} {outcome:x?}\n{}",
                ir.render()
            );
        }
    }
}

#[test]
fn every_word_that_decodes_can_be_lifted() {
    for isa in [Isa::PowerPc, Isa::PowerPc64] {
        let wide = isa == Isa::PowerPc64;
        let program = Program::new(Image::from_code(isa, 0x1000, Vec::new()));
        // rt, ra and rb, of which some instructions want zero or no zero.
        for fields in [0x0064_2800, 0x0060_2800, 0x0064_0000, 0x0000_0000] {
            for operation in 0..64 << 11 {
                let word = (operation >> 11) << 26 | fields | operation & 0x7ff;
                let Some(instruction) = decode::decode(word, wide) else {
                    continue;
                };
                let _ = text::text(&instruction, 0x1000, wide);
                super::Lifter::new(&program, 0x1000).step(&instruction, 0x1000);
            }
        }
    }
}

/// What an instruction on v2 and v3 leaves in v4, given the three.
fn on_vectors(word: u32, [a, b, old]: [u128; 3]) -> u128 {
    let bytes = [word, RETURN]
        .into_iter()
        .flat_map(|word| word.to_le_bytes());
    let ir = testing::lifted(Isa::PowerPc64, bytes.collect());
    let slots = |register| vlk_arch::arch::powerpc::doublewords(register);
    let registers: Vec<(RegisterIndex, u64)> = [(34, a), (35, b), (36, old)]
        .into_iter()
        .flat_map(|(register, value)| {
            let (high, low) = slots(register);
            [(high, (value >> 64) as u64), (low, value as u64)]
        })
        .collect();
    let after = eval::registers_after(&ir, &testing::setup(&registers))
        .unwrap_or_else(|error| panic!("{word:#x}: {error}\n{}", ir.render()));
    let (high, low) = slots(36);
    u128::from(after[&high]) << 64 | u128::from(after[&low])
}

#[test]
fn elements_are_combined_as_the_architecture_says() {
    // What v2 and v3 give, or with a third register v2 again.
    const STATE: u128 = 0x193d_e3be_a0f4_e22b_9ac6_8d2a_e9f8_4808;
    const KEY: u128 = 0xa0fa_fe17_8854_2cb1_23a3_3939_2a6c_7605;
    const SHIFTED: u128 = 0xd4bf_5d30_e0b4_52ae_b841_11f1_1e27_98e5;
    const NEXT: u128 = 0x49db_873b_4539_5389_7f02_d2f1_77de_961a;
    const MIXED: u128 = 0x0466_81e5_e0cb_199a_48f8_d37a_2806_264c;
    const LIMITS: u128 = 0x8000_8000_7fff_ffff_8000_0000_7fff_7fff;
    const COUNTED: u128 = 0x0001_0203_0405_0607_0809_0a0b_0c0d_0e0f;
    const UPWARDS: u128 = 0x1011_1213_1415_1617_1819_1a1b_1c1d_1e1f;
    for (opcode, a, b, expected) in [
        // The first and second round of the example in the AES standard.
        (1288, STATE, KEY, MIXED ^ KEY),
        (1289, STATE, KEY, SHIFTED ^ KEY),
        (1352, NEXT, KEY, SHIFTED),
        (1353, NEXT, KEY, MIXED),
        (1480, STATE, 0, 0xd427_11ae_e0bf_98f1_b8b4_5de5_1e41_5230),
        // vmsumshs and vmhaddshs, whose products alone can pass the limits by one.
        (
            41,
            LIMITS,
            LIMITS,
            0x0000_8000_7fff_ffff_c000_0000_7fff_ffff,
        ),
        (
            32,
            LIMITS,
            LIMITS,
            0x0000_0000_7fff_ffff_0000_0000_7fff_7fff,
        ),
        // vpermr, vmrghb, vmrglh, vpkswss, vsumsws and vbpermq.
        (
            59,
            COUNTED,
            UPWARDS,
            0x1f1e_1d1c_1b1a_1918_1716_1514_1312_1110,
        ),
        (
            12,
            COUNTED,
            UPWARDS,
            0x0010_0111_0212_0313_0414_0515_0616_0717,
        ),
        (
            332,
            COUNTED,
            UPWARDS,
            0x0809_1819_0a0b_1a1b_0c0d_1c1d_0e0f_1e1f,
        ),
        (462, LIMITS, 5, 0x8000_7fff_8000_7fff_0000_0000_0000_0005),
        (1928, LIMITS, 5, 0x0000_0000_0000_0000_0000_0000_0000_0003),
        (1356, 1 << 127 | 1, 0x007f_80ff << 96, 0xcfff << 64),
        // vpmsumd, vadduqm, vsubuqm and vcmpgtsw.
        (1224, 1 << 127 | 3, 3, 5),
        (256, u128::MAX, 2, 1),
        (1280, 1 << 64, 1, u128::from(u64::MAX)),
        (
            902,
            LIMITS,
            0,
            u128::from(u32::MAX) << 64 | u128::from(u32::MAX),
        ),
    ] {
        let third = if opcode & 0x3f >= 32 { 2 << 6 } else { 0 };
        // vsbox has one operand, and zeros in place of the second.
        let second = if opcode == 1480 { 0 } else { 3 << 11 };
        let word = 4 << 26 | 4 << 21 | 2 << 16 | second | third | opcode;
        let result = on_vectors(word, [a, b, 0]);
        assert_eq!(result, expected, "{opcode}: {result:#034x}");
    }
}

/// The architecture's fused products give the NaN of an operand as it is, made quiet, and the
/// default one for an invalid operation, whatever they negate.
#[test]
fn negated_fused_products_keep_the_sign_of_a_nan() {
    const NAN: u64 = 0xfff8_0000_0000_0001;
    const SIGNALING: u64 = 0x7ff0_0000_0000_0002;
    let [one, two, three] = [1.0f64, 2.0, 3.0].map(f64::to_bits);
    let (infinity, zero) = (f64::INFINITY.to_bits(), 0);
    for (word, number) in FUSED {
        for (a, b, old, expected) in [
            (NAN, two, SIGNALING, NAN),
            // The addend goes before the second factor.
            (two, NAN, SIGNALING, SIGNALING | 1 << 51),
            (two, NAN, one, NAN),
            (infinity, zero, one, 0x7ff8_0000_0000_0000),
            (two, three, one, f64::to_bits(number)),
        ] {
            let wide = |value: u64| u128::from(value) << 64;
            let result = on_vectors(word, [a, b, old].map(wide));
            assert_eq!((result >> 64) as u64, expected, "{word:#x} {a:#x} {b:#x}");
        }
    }
}

/// The scalar products of vs34 and vs35 and the addend in vs36, and what they give for 2, 3
/// and 1: xsmaddadp, xsmsubadp, xsnmaddadp and xsnmsubadp.
const FUSED: [(u32, f64); 4] = [
    (0xf082_190f, 7.0),
    (0xf082_198f, 5.0),
    (0xf082_1d0f, -7.0),
    (0xf082_1d8f, -5.0),
];

#[test]
fn doubles_of_a_vector_are_multiplied_and_added_at_once() {
    let pair = |[high, low]: [f64; 2]| u128::from(high.to_bits()) << 64 | u128::from(low.to_bits());
    // The square of 1 + 2^-30 less its rounded value is exact only in one operation.
    let near = 1.0 + 2f64.powi(-30);
    let rounded = 1.0 + 2f64.powi(-29);
    let (a, b) = ([2.0, near], [3.0, near]);
    let rest = 2f64.powi(-60);
    for (word, old, expected) in [
        // xvmaddadp, xvmsubadp, xvnmaddadp, xvnmsubadp: a * b and the target.
        (0xf082_1b0f, [1.0, -rounded], [7.0, rest]),
        (0xf082_1b8f, [1.0, rounded], [5.0, rest]),
        (0xf082_1f0f, [1.0, -rounded], [-7.0, -rest]),
        (0xf082_1f8f, [1.0, rounded], [-5.0, -rest]),
        // xvmaddmdp, xvmsubmdp, xvnmaddmdp, xvnmsubmdp: a * the target and b.
        (0xf082_1b4f, [4.0, 1.0], [11.0, near + near]),
        (0xf082_1bcf, [4.0, 1.0], [5.0, 0.0]),
        (0xf082_1f4f, [4.0, 1.0], [-11.0, -near - near]),
        (0xf082_1fcf, [4.0, 1.0], [-5.0, -0.0]),
    ] {
        let result = on_vectors(word, [a, b, old].map(pair));
        assert_eq!(result, pair(expected), "{word:#x}: {result:#x}");
    }
}

/// Against the operation of the manual, which numbers bits and bytes from the most
/// significant one.
#[test]
fn vectors_shift_by_bytes_with_their_neighbours_and_rotate_under_a_mask() {
    let values: [u128; 4] = [
        0x8123_4567_89ab_cdef_fedc_ba98_7654_3210,
        0x0102_0304_0506_0708_ff0f_1f3f_7e07_0600,
        // The masks from bit 4 to 11, from 28 to 3 and of one bit, and counts of 8, 0 and 31.
        0x0004_0b08_001c_0300_0011_111f_001f_1f01,
        0xffff_ffff_ffff_ffff_0000_0000_0000_0000,
    ];
    let bytes_shifted = |value: u128, counts: u128, right: bool| {
        let mut source = [0; 17];
        let start = usize::from(right);
        source[start..start + 16].copy_from_slice(&value.to_be_bytes());
        let counts = counts.to_be_bytes();
        u128::from_be_bytes(std::array::from_fn(|index| {
            let pair = u16::from_be_bytes([source[index], source[index + 1]]);
            let by = counts[index] & 7;
            if right {
                (pair >> by) as u8
            } else {
                (pair << by >> 8) as u8
            }
        }))
    };
    let rotated = |bits: u32, value: u128, control: u128, old: Option<u128>| {
        let ones = u128::MAX >> (128 - bits);
        (0..128 / bits).fold(0, |out, element| {
            let of = |whole: u128| whole >> (element * bits) & ones;
            let field = |byte: u32| (of(control) >> (8 * byte)) as u32 & (bits - 1);
            let (count, end, start) = (field(0), field(1), field(2));
            let turned = of(value) << count | of(value) >> (bits - count);
            let mut bit = start;
            let mut mask = 0;
            loop {
                mask |= 1 << (bits - 1 - bit);
                if bit == end {
                    break;
                }
                bit = (bit + 1) % bits;
            }
            let under = old.map_or(0, of) & !mask & ones;
            out | (turned & mask | under) << (element * bits)
        })
    };
    let old = 0x5555_aaaa_1234_5678_0f0f_f0f0_9abc_def0;
    for a in values {
        for b in values {
            for (name, word, expected) in [
                ("vslv", 0x1082_1f44, bytes_shifted(a, b, false)),
                ("vsrv", 0x1082_1f04, bytes_shifted(a, b, true)),
                ("vrlwnm", 0x1082_1985, rotated(32, a, b, None)),
                ("vrldnm", 0x1082_19c5, rotated(64, a, b, None)),
                ("vrlwmi", 0x1082_1885, rotated(32, a, b, Some(old))),
                ("vrldmi", 0x1082_18c5, rotated(64, a, b, Some(old))),
            ] {
                let result = on_vectors(word, [a, b, old]);
                assert_eq!(result, expected, "{name} {a:#x} {b:#x}: {result:#x}");
            }
        }
    }
}

#[test]
fn quadruple_floats_are_added_where_the_mode_is_to_nearest() {
    // xsaddqp 4, 2, 3: one and the number after it, and halfway to the next.
    const ADD: u32 = 0xfc82_1808;
    let (one, half) = (0x3fff << 112, 0x3f8e << 112);
    assert_eq!(on_vectors(ADD, [one | 1, half, 0]), one | 2);
    assert_eq!(on_vectors(ADD, [one, half, 0]), one);
    // mtfsb1 31 has what follows round toward zero.
    let bytes = [0xffe0_004c, ADD, RETURN]
        .iter()
        .flat_map(|word: &u32| word.to_le_bytes());
    let text = testing::lifted(Isa::PowerPc64, bytes.collect()).render();
    assert!(text.contains("xsaddqp 4, 2, 3 at"), "{text}");
}
