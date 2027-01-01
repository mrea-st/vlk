use super::decode::decode;
use super::instruction::decode as decode_one;
use super::*;
use vlk_arch::arch::RegisterIndex;
use vlk_eval::eval;
use vlk_ir::ir::{Call, FunctionIr};

fn lifted(code: Vec<u8>, thumb: bool) -> FunctionIr {
    lifted_in(
        code,
        [(0, if thumb { ArmMode::Thumb } else { ArmMode::Arm })],
    )
}

fn lift_all(program: &vlk_program::program::Program, size: u64) -> Vec<Block> {
    crate::lift::lift_unpaired(program, 0, size, &FxHashSet::default(), &|_| {
        Default::default()
    })
    .unwrap()
}

fn lifted_in(code: Vec<u8>, modes: impl IntoIterator<Item = (u64, ArmMode)>) -> FunctionIr {
    let size = code.len() as u64;
    let mut program = vlk_program::program::Program::new(Image::from_code(Isa::Arm32, 0, code));
    program.image_mut().arm_modes.extend(modes);
    let mut ir = FunctionIr::single_block(Isa::Arm32, Vec::new());
    *ir.code.blocks = lift_all(&program, size);
    ir
}

fn run(
    code: Vec<u8>,
    thumb: bool,
    registers: &[(RegisterIndex, u64)],
    memory: &[(u64, u64)],
) -> u64 {
    let ir = lifted(code, thumb);
    let setup = eval::Setup {
        convention: eval::Convention {
            arguments: &[0, 1, 2, 3],
            clobbered: vlk_types::types::Registers::of(&[0, 1, 2, 3, 12, 14]),
        },
        registers,
        memory,
        step_limit: 200,
        ..Default::default()
    };
    match eval::run(&ir, &setup) {
        eval::Outcome::Return { value, .. } => value,
        other => panic!("{other:?}\n{}", ir.render()),
    }
}

fn branches(ir: &FunctionIr) -> usize {
    ir.code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter(|stmt| {
            matches!(
                &stmt.kind,
                StmtKind::Brif { .. } | StmtKind::BrifFlags { .. }
            )
        })
        .count()
}

fn words(words: &[u32]) -> Vec<u8> {
    words.iter().flat_map(|word| word.to_le_bytes()).collect()
}
fn halves(words: &[u16]) -> Vec<u8> {
    words.iter().flat_map(|word| word.to_le_bytes()).collect()
}

#[test]
fn adr_uses_the_aligned_pc_and_encoded_direction() {
    for (code, thumb, expected) in [
        (words(&[0xe28f0010, 0xe12fff1e]), false, 24),
        (words(&[0xe24f0010, 0xe12fff1e]), false, 0xffff_fff8),
        (halves(&[0xbf00, 0xa000, 0x4770]), true, 4),
    ] {
        assert_eq!(run(code.clone(), thumb, &[], &[]), expected);
        let mut program =
            vlk_program::program::Program::new(Image::from_code(Isa::Arm32, 0, code.clone()));
        program
            .image_mut()
            .arm_modes
            .insert(0, if thumb { ArmMode::Thumb } else { ArmMode::Arm });
        let mut ir = FunctionIr::single_block(Isa::Arm32, Vec::new());
        *ir.code.blocks = lift_all(&program, code.len() as u64);
        crate::passes::simplify::simplify(&mut ir);
        ir.name = Some("address_value".into());
        let printed =
            vlk_render::render::render(&ir, &[], &vlk_render::render::Symbols::default(), &[]);
        crate::lift::atomic_tests::compile_run(
            &format!(
                "#include <stdint.h>\n{printed}\nint main(void) {{ return address_value() != {expected}ULL; }}"
            ),
            &format!("arm32_adr_{expected}"),
        );
    }
}

#[test]
fn carry_arithmetic_sets_all_condition_flags() {
    use std::fmt::Write as _;

    let symbols = vlk_render::render::Symbols::default();
    let symbols = vlk_render::render::FunctionSymbols::new(&symbols);
    let mut units = Vec::new();
    let mut checks = String::new();
    for subtract in [false, true] {
        for condition in 0..14u32 {
            let name = format!("carry_flags_{}_{}", u8::from(subtract), condition);
            let code = words(&[
                0xe3530001,
                if subtract { 0xe0d02001 } else { 0xe0b02001 },
                0xe3a00000,
                condition << 28 | 0x03a00001,
                0xe12fff1e,
            ]);
            let program =
                vlk_program::program::Program::new(Image::from_code(Isa::Arm32, 0, code.clone()));
            let mut ir = FunctionIr::single_block(Isa::Arm32, Vec::new());
            *ir.code.blocks = lift_all(&program, code.len() as u64);
            ir.name = Some(name.clone());
            ir.declaration.params = [(0, "a"), (1, "b"), (3, "carry")]
                .iter()
                .map(|(index, name)| {
                    vlk_types::types::Param::new(*index, *name, vlk_types::types::CType::U32)
                })
                .collect();
            crate::passes::simplify::simplify(&mut ir);
            units.push(
                vlk_render::render::render_with_symbols(&ir, &[], &symbols, &[], None).unwrap(),
            );
            for a in [0u32, 1, 0x7fff_ffff, 0x8000_0000, u32::MAX] {
                for b in [0u32, 1, 0x7fff_ffff, 0x8000_0000, u32::MAX] {
                    for carry in [0u64, 1] {
                        let exact = if subtract {
                            i64::from(a as i32) - i64::from(b as i32) - (1 - carry as i64)
                        } else {
                            i64::from(a as i32) + i64::from(b as i32) + carry as i64
                        };
                        let result = exact as u32;
                        let negative = result >> 31 != 0;
                        let zero = result == 0;
                        let carried = if subtract {
                            u64::from(a) >= u64::from(b) + 1 - carry
                        } else {
                            u64::from(a) + u64::from(b) + carry > u64::from(u32::MAX)
                        };
                        let overflow = exact < i64::from(i32::MIN) || exact > i64::from(i32::MAX);
                        let expected = match condition {
                            0 => zero,
                            1 => !zero,
                            2 => carried,
                            3 => !carried,
                            4 => negative,
                            5 => !negative,
                            6 => overflow,
                            7 => !overflow,
                            8 => carried && !zero,
                            9 => !carried || zero,
                            10 => negative == overflow,
                            11 => negative != overflow,
                            12 => !zero && negative == overflow,
                            _ => zero || negative != overflow,
                        };
                        assert_eq!(
                            run(
                                code.clone(),
                                false,
                                &[(0, u64::from(a)), (1, u64::from(b)), (3, carry)],
                                &[]
                            ),
                            u64::from(expected),
                            "{name}({a}, {b}, {carry})"
                        );
                        writeln!(
                            checks,
                            "if ({name}({a}u, {b}u, {carry}u) != {}) return 1;",
                            u8::from(expected)
                        )
                        .unwrap();
                    }
                }
            }
        }
    }
    crate::lift::atomic_tests::compile_run(
        &format!(
            "#include <stdint.h>\n#include <stdbool.h>\n{}int main(void) {{ {checks} return 0; }}\n",
            vlk_render::render::join(&units)
        ),
        "arm32_carry_flags",
    );
}

#[test]
fn a_conditional_return_returns_only_when_its_condition_holds() {
    // cmp r0, #0; bxeq lr; add r0, r0, #1; bx lr, and the same in Thumb.
    let rows = [
        (
            "arm bxeq",
            words(&[0xe350_0000, 0x012f_ff1e, 0xe280_0001, 0xe12f_ff1e]),
            false,
        ),
        // cmp r0, #0; it eq; bxeq lr; adds r0, #1; bx lr
        (
            "thumb bxeq in an it block",
            halves(&[0x2800, 0xbf08, 0x4770, 0x3001, 0x4770]),
            true,
        ),
        // push {r4, lr}; cmp r0, #0; it eq; popeq {r4, pc}; adds r0, #1;
        // pop {r4, pc}
        (
            "thumb popeq of the pc in an it block",
            halves(&[0xb510, 0x2800, 0xbf08, 0xbd10, 0x3001, 0xbd10]),
            true,
        ),
    ];
    for (name, code, thumb) in rows {
        for a in [0u32, 1, 0xffff_ffff] {
            assert_eq!(
                run(code.clone(), thumb, &[(0, u64::from(a))], &[]),
                u64::from(if a == 0 { 0 } else { a.wrapping_add(1) }),
                "{name}({a:#x})"
            );
        }
    }
}

#[test]
fn flag_setting_logical_instructions_take_the_carry_from_the_shifter() {
    // mov r1, #0; cmp r1, #1 (C clear) or cmp r1, #0 (C set); then the
    // instruction; movcs r0, #1; movcc r0, #0; bx lr
    for (name, instruction, carry_before, registers, expected) in [
        (
            "movs #0x80000000 sets C from bit 31",
            0xe3b0_0102u32,
            false,
            &[][..],
            1,
        ),
        ("movs #0x40000000 clears C", 0xe3b0_0101, true, &[][..], 0),
        ("movs #0x7f keeps a clear C", 0xe3b0_007f, false, &[][..], 0),
        ("movs #0x7f keeps a set C", 0xe3b0_007f, true, &[][..], 1),
        (
            "ands #0x80000000 sets C",
            0xe212_0102,
            false,
            &[(2, 0)][..],
            1,
        ),
        (
            "tst lsl #1 takes bit 31",
            0xe112_0083,
            false,
            &[(2, 1), (3, 0x8000_0000)][..],
            1,
        ),
        (
            "tst lsl #1 takes a clear bit 31",
            0xe112_0083,
            true,
            &[(2, 1), (3, 0x4000_0000)][..],
            0,
        ),
        (
            "tst lsr r4 takes the last bit out",
            0xe112_0433,
            false,
            &[(2, 1), (3, 2), (4, 2)][..],
            1,
        ),
        (
            "tst lsr r4 by 0 keeps C",
            0xe112_0433,
            true,
            &[(2, 1), (3, 2), (4, 0x100)][..],
            1,
        ),
        ("movs r0, r3 keeps C", 0xe1b0_0003, true, &[(3, 5)][..], 1),
    ] {
        let code = words(&[
            0xe3a0_1000,
            if carry_before {
                0xe351_0000
            } else {
                0xe351_0001
            },
            instruction,
            0x23a0_0001,
            0x33a0_0000,
            0xe12f_ff1e,
        ]);
        assert_eq!(run(code, false, registers, &[]), expected, "{name}");
    }
}

#[test]
fn multiple_transfers_write_the_base_back_unless_it_is_loaded() {
    // r1 = 0x100 or 0x108, r2 = 5, r3 = 7, and the words 5 and 7 at 0x100.
    for (name, code, thumb, base, expected) in [
        // ldmia r1!, {r2, r3}; add r0, r2, r3; add r0, r0, r1; bx lr
        (
            "arm ldmia with writeback",
            words(&[0xe8b1_000c, 0xe082_0003, 0xe080_0001, 0xe12f_ff1e]),
            false,
            0x100,
            12 + 0x108,
        ),
        // stmdb r1!, {r2, r3}; ldr r0, [r1, #4]; add r0, r0, r1; bx lr
        (
            "arm stmdb with writeback",
            words(&[0xe921_000c, 0xe591_0004, 0xe080_0001, 0xe12f_ff1e]),
            false,
            0x108,
            7 + 0x100,
        ),
        // ldmia r1!, {r2, r3}; adds r0, r2, r3; add r0, r1; bx lr
        (
            "thumb ldmia with writeback",
            halves(&[0xc90c, 0x18d0, 0x4408, 0x4770]),
            true,
            0x100,
            12 + 0x108,
        ),
        // ldmia r1, {r1, r2}; adds r0, r1, r2; bx lr: the loaded r1 stays.
        (
            "thumb ldmia that loads its base",
            halves(&[0xc906, 0x1888, 0x4770]),
            true,
            0x100,
            12,
        ),
    ] {
        assert_eq!(
            run(
                code,
                thumb,
                &[(1, base), (2, 5), (3, 7)],
                &[(0x100, 0x0000_0007_0000_0005)]
            ),
            expected,
            "{name}"
        );
    }
}

#[test]
fn immediate_flag_results_test_bit_31() {
    for (instruction, expected) in [(0xe3b00102, 1), (0xe3b0007f, 0), (0xe3b00000, 0)] {
        let code = words(&[instruction, 0x43a00001, 0x53a00000, 0xe12fff1e]);
        assert_eq!(run(code.clone(), /* thumb */ false, &[], &[]), expected);
        let program = vlk_program::program::Program::new(Image::from_code(Isa::Arm32, 0, code));
        let mut ir = FunctionIr::single_block(Isa::Arm32, Vec::new());
        *ir.code.blocks = lift_all(&program, 16);
        ir.name = Some("flag_sign".into());
        let printed =
            vlk_render::render::render(&ir, &[], &vlk_render::render::Symbols::default(), &[]);
        crate::lift::atomic_tests::compile_run(
            &format!(
                "#include <stdint.h>\n{printed}\nint main(void) {{ return flag_sign() != {expected}; }}"
            ),
            &format!("arm32_flag_sign_{instruction:x}"),
        );
    }
}

#[test]
fn thumb_register_shifts_use_eight_bit_counts_and_saturate() {
    for amount in [0u32, 1, 31, 32, 33, 63, 64, 255, 256] {
        let count = amount & 255;
        let registers = [(0, 0x8000_0001), (1, u64::from(amount))];
        let left = if count >= 32 {
            0
        } else {
            0x8000_0001u32 << count
        };
        let right = (0x8000_0001u32 as i32 >> count.min(31)) as u32;
        assert_eq!(
            run(
                halves(&[0x4088, 0x4770]),
                /* thumb */ true,
                &registers,
                &[]
            ),
            u64::from(left)
        );
        assert_eq!(
            run(
                halves(&[0x4108, 0x4770]),
                /* thumb */ true,
                &registers,
                &[]
            ),
            u64::from(right)
        );
    }
}

#[test]
fn a_post_indexed_load_of_the_pc_from_the_stack_returns() {
    // str lr, [sp, #-8]!; movs r0, #5; ldr pc, [sp], #8
    assert_eq!(
        run(
            halves(&[0xf84d, 0xed08, 0x2005, 0xf85d, 0xfb08]),
            /* thumb */ true,
            &[(13, 0x1000), (14, 0x2001)],
            &[]
        ),
        5
    );
    // str lr, [sp, #-8]!; mov r0, #5; ldr pc, [sp], #8
    assert_eq!(
        run(
            words(&[0xe52d_e008, 0xe3a0_0005, 0xe49d_f008]),
            /* thumb */ false,
            &[(13, 0x1000), (14, 0x2001)],
            &[]
        ),
        5
    );
}

#[test]
fn a_load_into_its_index_register_writes_the_base_back_from_the_old_index() {
    for (instruction, base, index, loaded, moved) in [
        // ldrb r0, [r1, r0]!
        (0xe7f1_0000, 0x1000, 8, 5, 0x1008),
        // ldrb r0, [r1, -r0]!
        (0xe771_0000, 0x1010, 8, 5, 0x1008),
        // ldrb r0, [r1], r0
        (0xe6d1_0000, 0x1000, 8, 9, 0x1008),
        // ldr r0, [r1, r0, lsl #2]!
        (0xe7b1_0100, 0x1000, 2, 5, 0x1008),
        // ldrsh r0, [r1, r0]!
        (0xe1b1_00f0, 0x1000, 8, 5, 0x1008),
    ] {
        // add r0, r0, r1; bx lr
        assert_eq!(
            run(
                words(&[instruction, 0xe080_0001, 0xe12f_ff1e]),
                /* thumb */ false,
                &[(0, index), (1, base)],
                &[(0x1000, 9), (0x1008, 5)]
            ),
            loaded + moved,
            "{instruction:#x}"
        );
    }
}

#[test]
fn halfword_post_indexed_transfers_update_the_base() {
    for instruction in [0xe0d100b2, 0xe0c100b2] {
        assert_eq!(
            run(
                words(&[instruction, 0xe1a00001, 0xe12fff1e]),
                /* thumb */ false,
                &[(0, 7), (1, 0x1000)],
                &[(0x1000, 0x1234)]
            ),
            0x1002
        );
    }
    assert_eq!(
        run(
            words(&[0xe09100b2, 0xe1a00001, 0xe12fff1e]),
            /* thumb */ false,
            &[(1, 0x1000), (2, 4)],
            &[(0x1000, 0x1234)]
        ),
        0x1004
    );
    for (instruction, expected) in [
        (0xe0d100b2, 0x2236),
        (0xe09100b2, 0x2238),
        (0xe5b10004, 0x667c),
    ] {
        assert_eq!(
            run(
                words(&[instruction, 0xe0800001, 0xe12fff1e]),
                /* thumb */ false,
                &[(1, 0x1000), (2, 4)],
                &[(0x1000, 0x0000_5678_0000_1234)]
            ),
            expected
        );
    }
}

#[test]
fn calls_pass_the_old_link_target_and_the_stack_words_and_set_the_link() {
    // A direct callee takes four registers and two stack words; a callee
    // through a register, the four registers. Either may change lr, so the
    // link is checked where the code sets it.
    for (name, code, thumb, target, link, stack) in [
        // bl 0x100; bx lr
        (
            "arm bl",
            words(&[0xeb00_003e, 0xe12f_ff1e]),
            false,
            0x100,
            4,
            &[5, 7][..],
        ),
        // bl 0x100; bx lr
        (
            "thumb bl",
            halves(&[0xf000, 0xf87e, 0x4770]),
            true,
            0x100,
            5,
            &[5, 7],
        ),
        // blx lr; bx lr: the call goes to the old lr.
        (
            "arm blx lr",
            words(&[0xe12f_ff3e, 0xe12f_ff1e]),
            false,
            0x2000,
            4,
            &[],
        ),
        // blx lr; bx lr
        (
            "thumb blx lr",
            halves(&[0x47f0, 0x4770]),
            true,
            0x2000,
            3,
            &[],
        ),
    ] {
        let size = code.len() as u64;
        let mut program = vlk_program::program::Program::new(Image::from_code(Isa::Arm32, 0, code));
        program
            .image_mut()
            .arm_modes
            .insert(0, if thumb { ArmMode::Thumb } else { ArmMode::Arm });
        let summary = |_| vlk_program::program::Summary {
            arguments: Some(
                vlk_program::program::Arguments::leading(
                    vlk_types::types::Convention::Aapcs32,
                    4,
                    2,
                )
                .into(),
            ),
            ..Default::default()
        };
        let mut ir = FunctionIr::single_block(Isa::Arm32, Vec::new());
        *ir.code.blocks =
            crate::lift::lift_unpaired(&program, 0, size, &FxHashSet::default(), &summary).unwrap();
        let sets_link = ir
            .code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| {
                matches!(&stmt.kind, StmtKind::Assign { dest, value: Expr::Const(value, _), .. }
                if dest.index == 14 && *value == link)
            });
        assert!(sets_link, "{name}\n{}", ir.render());
        let setup = eval::Setup {
            registers: &[(14, 0x2001)],
            memory: &[(eval::stack_top(Isa::Arm32), 0x0000_0007_0000_0005)],
            step_limit: 20,
            ..Default::default()
        };
        let outcome = eval::run(&ir, &setup);
        let (eval::Outcome::Return { calls, .. } | eval::Outcome::Trap { calls, .. }) = &outcome
        else {
            panic!("{name}: {outcome:?}\n{}", ir.render());
        };
        let [call] = calls.as_slice() else {
            panic!("{name}: {calls:?}");
        };
        assert_eq!(call.target, Some(target), "{name}");
        assert_eq!(call.arguments.len(), 4 + stack.len(), "{name}");
        assert_eq!(call.arguments[4..], *stack, "{name}");
        assert!(
            call.arguments
                .iter()
                .all(|value| *value <= u64::from(u32::MAX)),
            "{name}: {:?}",
            call.arguments
        );
    }
}

#[test]
fn register_exchange_reaches_thumb_code_in_the_same_function() {
    let mut program = vlk_program::program::Program::new(Image::from_code(
        Isa::Arm32,
        0,
        words(&[0xe3a03009, 0xe12fff13, 0x47702007]),
    ));
    program
        .image_mut()
        .arm_modes
        .extend([(0, ArmMode::Arm), (8, ArmMode::Thumb)]);
    let mut ir = FunctionIr::single_block(Isa::Arm32, Vec::new());
    *ir.code.blocks = lift_all(&program, 12);
    let setup = eval::Setup {
        step_limit: 20,
        ..Default::default()
    };
    assert!(matches!(
        eval::run(&ir, &setup),
        eval::Outcome::Return { value: 7, .. }
    ));
    crate::passes::simplify::simplify(&mut ir);
    assert!(
        !ir.code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| matches!(&stmt.kind, StmtKind::BrIndirect { .. }))
    );
    ir.name = Some("exchange".into());
    let code = vlk_render::render::render(&ir, &[], &vlk_render::render::Symbols::default(), &[]);
    assert!(code.contains("return 7;"), "{code}");
    crate::lift::atomic_tests::compile_run(
        &format!("#include <stdint.h>\n{code}\nint main(void) {{ return exchange() != 7; }}"),
        "arm32_exchange",
    );
}

#[test]
fn a_literal_load_into_the_pc_changes_mode_by_bit_zero() {
    // A literal word at 4, then `movs r0, #7; bx lr` in Thumb or
    // `mov r0, #7; bx lr` in ARM at 8.
    let thumb_target = [0x4770_2007u32];
    let arm_target = [0xe3a0_0007, 0xe12f_ff1e];
    for (name, source, literal, target_thumb) in [
        // ldr pc, [pc, #-4]
        ("arm to thumb", words(&[0xe51f_f004]), 9u32, true),
        ("arm to arm", words(&[0xe51f_f004]), 8, false),
        // ldr.w pc, [pc, #0]
        ("thumb to thumb", halves(&[0xf8df, 0xf000]), 9, true),
        ("thumb to arm", halves(&[0xf8df, 0xf000]), 8, false),
    ] {
        let mut code = source;
        code.extend(literal.to_le_bytes());
        code.extend(words(if target_thumb {
            &thumb_target
        } else {
            &arm_target
        }));
        let size = code.len() as u64;
        let mut program = vlk_program::program::Program::new(Image::from_code(Isa::Arm32, 0, code));
        let source_thumb = name.starts_with("thumb");
        program.image_mut().arm_modes.extend([
            (
                0,
                if source_thumb {
                    ArmMode::Thumb
                } else {
                    ArmMode::Arm
                },
            ),
            (4, ArmMode::Data),
            (
                8,
                if target_thumb {
                    ArmMode::Thumb
                } else {
                    ArmMode::Arm
                },
            ),
        ]);
        program.image_mut().literal_sections.push(4..8);
        let mut ir = FunctionIr::single_block(Isa::Arm32, Vec::new());
        *ir.code.blocks = lift_all(&program, size);
        let statements = || ir.code.blocks.iter().flat_map(|block| &block.stmts);
        assert!(
            !statements().any(|stmt| matches!(
                &stmt.kind,
                StmtKind::Unsupported { .. } | StmtKind::BrIndirect { .. }
            )),
            "{name}: {}",
            ir.render()
        );
        let setup = eval::Setup {
            step_limit: 20,
            ..Default::default()
        };
        assert!(
            matches!(
                eval::run(&ir, &setup),
                eval::Outcome::Return { value: 7, .. }
            ),
            "{name}: {}",
            ir.render()
        );
    }
}

#[test]
fn a_load_into_the_pc_jumps_through_the_loaded_word() {
    // ldr pc, [r1, #8]; ldr pc, [r1], #4; ldr pc, [pc, #-4] with a word
    // naming Thumb code outside the function.
    for (name, code, literal) in [
        ("offset", words(&[0xe591_f008]), None),
        ("post-indexed", words(&[0xe491_f004]), None),
        ("literal", words(&[0xe51f_f004, 0x0000_1001]), Some(4..8)),
    ] {
        let size = code.len() as u64;
        let mut program = vlk_program::program::Program::new(Image::from_code(Isa::Arm32, 0, code));
        program.image_mut().arm_modes.insert(0, ArmMode::Arm);
        program.image_mut().literal_sections.extend(literal.clone());
        let blocks = lift_all(&program, size.min(4));
        let statements: Vec<&Stmt> = blocks.iter().flat_map(|block| &block.stmts).collect();
        assert!(
            !statements
                .iter()
                .any(|stmt| matches!(&stmt.kind, StmtKind::Unsupported { .. })),
            "{name}: {statements:?}"
        );
        let Some(Stmt {
            kind: StmtKind::BrIndirect { target, .. },
            ..
        }) = statements.last()
        else {
            panic!("{name}: {statements:?}");
        };
        assert_eq!(*target, Expr::reg(vlk_ir::ir::EXCHANGE, 64), "{name}");
        if literal.is_some() {
            assert!(
                statements.iter().any(|stmt| matches!(&stmt.kind,
                    StmtKind::Assign { dest, value: Expr::Const(0x1001, _), .. }
                        if dest.index == vlk_ir::ir::EXCHANGE)),
                "{name}: {statements:?}"
            );
        }
    }
}

#[test]
fn a_link_to_the_next_instruction_only_sets_the_link_register() {
    // bl to the next instruction; mov r0, lr; bx lr.
    for (code, thumb, link) in [
        (words(&[0xebff_ffff, 0xe1a0_000e, 0xe12f_ff1e]), false, 4),
        (halves(&[0xf000, 0xf800, 0x4670, 0x4770]), true, 5),
    ] {
        let ir = lifted(code.clone(), thumb);
        assert!(
            !ir.code
                .blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .any(|stmt| matches!(&stmt.kind, StmtKind::Call(_))),
            "{}",
            ir.render()
        );
        assert_eq!(run(code, thumb, &[], &[]), link);
    }
    // Where a function starts at the next instruction, the `bl` calls it.
    let code = words(&[0xebff_ffff, 0xe12f_ff1e]);
    let mut program = vlk_program::program::Program::new(Image::from_code(Isa::Arm32, 0, code));
    program.image_mut().arm_modes.insert(0, ArmMode::Arm);
    vlk_loader::loader::upsert(
        &mut program.image_mut().functions,
        4,
        Some("next".to_owned()),
        Some(4),
        vlk_loader::loader::NameSource::Symtab,
    );
    let blocks = lift_all(&program, 4);
    assert!(
        blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| matches!(
                stmt.call(),
                Some(Call {
                    target: Some(4),
                    ..
                })
            )),
        "{blocks:?}"
    );
}

#[test]
fn mapping_symbols_skip_data_and_switch_instruction_sets() {
    let mut image = Image::from_code(Isa::Arm32, 0, words(&[0xea000000, 0xffff_ffff, 0x47702007]));
    image
        .arm_modes
        .extend([(0, ArmMode::Arm), (4, ArmMode::Data), (8, ArmMode::Thumb)]);
    let bytes = image.read_vaddr(0, 12).unwrap();
    let (decoded, stop) = decode(&image, bytes, 0);
    assert!(stop.is_none());
    assert_eq!(decoded.iter().map(|d| d.pc).collect::<Vec<_>>(), [0, 8, 10]);
    assert_eq!(image.arm_mode(1), ArmMode::Thumb);
}

#[test]
fn decoding_goes_on_past_an_undecodable_instruction() {
    // cmp r0, #2; bge 8; movs r0, #1; bx lr; an undefined signed VQSHLU;
    // movs r0, #2; bx lr
    let halves = [
        0x2802u16, 0xda01, 0x2001, 0x4770, 0xef8f, 0x0612, 0x2002, 0x4770,
    ];
    let code: Vec<u8> = halves.iter().flat_map(|half| half.to_le_bytes()).collect();
    let mut image = Image::from_code(Isa::Arm32, 0, code);
    image.arm_modes.insert(0, ArmMode::Thumb);
    let bytes = image.read_vaddr(0, 16).unwrap();
    let (decoded, stop) = decode(&image, bytes, 0);
    assert!(stop.is_none());
    assert!(matches!(
        decoded.iter().find(|d| d.pc == 8).map(|d| &d.instruction),
        Some(Step::Undecodable)
    ));
    assert!(decoded.iter().any(|d| d.pc == 12 && d.next == 14));
}

/// A call before it does not return, and what goes on elsewhere may still follow the word.
#[test]
fn code_does_not_run_into_a_word_it_loads() {
    let pcs = |halves: &[u16]| -> Vec<u64> {
        let code: Vec<u8> = halves.iter().flat_map(|half| half.to_le_bytes()).collect();
        let mut image = Image::from_code(Isa::Arm32, 0, code.clone());
        image.arm_modes.insert(0, ArmMode::Thumb);
        let (decoded, stop) = decode(&image, &code, 0);
        assert!(stop.is_none(), "{stop:?}");
        decoded.iter().map(|step| step.pc).collect()
    };
    // ldr r3, [pc, #4]; str r3, [r3]; isb; the word 0xe000ed08, which decodes as stc
    let word = [0x4b01, 0x601b, 0xf3bf, 0x8f6f, 0xed08, 0xe000];
    assert_eq!(pcs(&word), [0, 2, 4]);
    // cbz r0, 12; ldr r3, [pc, #4]; bl 0x100; the word; bx lr
    let past = [0xb120, 0x4b01, 0xf000, 0xf87c, 0xed08, 0xe000, 0x4770];
    assert_eq!(pcs(&past), [0, 2, 4, 12]);
    // ldr r3, [pc, #0]; b 4; movs r0, #1; bx lr: a branch enters the word.
    let entered = [0x4b00, 0xe7ff, 0x2001, 0x4770];
    assert_eq!(pcs(&entered), [0, 2, 4, 6]);
}

/// The words after the code are none of it, whichever registers they are loaded into: 0x3c8efa35
/// is no instruction.
#[test]
fn words_loaded_into_float_registers_are_no_code() {
    for code in [
        // vldr s15, [pc, #8]; vmul.f32 s0, s0, s15; bx lr; nop
        &[
            0xeddf, 0x7a02, 0xee20, 0x0a27, 0x4770, 0xbf00, 0xfa35, 0x3c8e,
        ][..],
        // vldr d7, [pc, #8]; vmul.f64 d0, d0, d7; bx lr; nop
        &[
            0xed9f, 0x7b02, 0xee20, 0x0b07, 0x4770, 0xbf00, 0xfa35, 0x3c8e, 0xfa35, 0x3c8e,
        ],
    ] {
        let ir = lifted(halves(code), true);
        let statements = ir.code.blocks.iter().flat_map(|block| &block.stmts);
        let unknown = |stmt: &&Stmt| matches!(stmt.kind, StmtKind::Unsupported { .. });
        assert_eq!(statements.filter(unknown).count(), 0, "{}", ir.render());
    }
}

#[test]
fn vector_and_fixed_point_encodings_print_as_the_assembler() {
    for (word, text) in [
        (0xeebe_0ac8u32, "vcvt.s32.f32 s0, s0, #16"),
        (0xeebb_1b66, "vcvt.f64.u16 d1, d1, #3"),
        (0xeeff_1b40, "vcvt.u16.f64 d17, d17, #16"),
        (0xeefa_1a67, "vcvt.f32.s16 s3, s3, #1"),
        (0xeebe_2bc0, "vcvt.s32.f64 d2, d2, #32"),
        (0xf203_1512, "vqrshl.s8 d1, d2, d3"),
        (0xf336_2454, "vqshl.u64 q1, q2, q3"),
        (0xf213_1502, "vrshl.s16 d1, d2, d3"),
        (0xf302_0954, "vmul.p8 q0, q1, q2"),
        (0xf211_0b02, "vqdmulh.s16 d0, d1, d2"),
        (0xf3a2_0d62, "vqrdmulh.s32 q0, q1, d2[1]"),
        (0xf291_0d02, "vqdmull.s16 q0, d1, d2"),
        (0xf2a1_0362, "vqdmlal.s32 q0, d1, d2[1]"),
        (0xf291_0b02, "vqdmlsl.s16 q0, d1, d2"),
        (0xf281_0e02, "vmull.p8 q0, d1, d2"),
        (0xf3b1_0a04, "vtbl.8 d0, {d1, d2, d3}, d4"),
        (0xf3b1_0844, "vtbx.8 d0, {d1}, d4"),
        (0xf28b_2710, "vqshl.s8 d2, d0, #3"),
        (0xf395_2650, "vqshlu.s16 q1, q0, #5"),
        (0xf3bf_27d4, "vqshl.u64 q1, q2, #63"),
        (0xf29b_4910, "vqshrn.s32 d4, q0, #5"),
        (0xf3af_4950, "vqrshrn.u64 d4, q0, #17"),
        (0xf38d_4810, "vqshrun.s16 d4, q0, #3"),
        (0xf390_4850, "vqrshrun.s32 d4, q0, #16"),
        (0xf3b6_6240, "vqmovun.s32 d6, q0"),
    ] {
        let decoded = decode_one(&word.to_le_bytes(), ArmMode::Arm, false)
            .unwrap_or_else(|| panic!("{word:#010x} decodes"));
        assert_eq!(decoded.text(0), text, "{word:#010x}");
    }
    // A table past d31 and a fixed-point number of more bits than its size
    // are unpredictable, a signed VQSHLU is undefined, and so is a
    // saturating narrow from an odd register.
    for word in [0xf3bf_0b84u32, 0xeeba_0a68, 0xf28b_2610, 0xf29b_4911] {
        assert!(
            decode_one(&word.to_le_bytes(), ArmMode::Arm, false).is_none(),
            "{word:#010x}"
        );
    }
}

#[test]
fn conditional_compares_and_unknown_conditions_branch_past_the_instruction() {
    // cmp r0, r1; cmpeq r2, r3; moveq r0, #1; movne r0, #0; bx lr
    let code = words(&[
        0xe150_0001,
        0x0152_0003,
        0x03a0_0001,
        0x13a0_0000,
        0xe12f_ff1e,
    ]);
    for (a, b, c, d) in [(1, 1, 2, 2), (1, 1, 2, 3), (1, 2, 2, 2), (1, 2, 3, 4)] {
        assert_eq!(
            run(code.clone(), false, &[(0, a), (1, b), (2, c), (3, d)], &[]),
            u64::from(a == b && c == d)
        );
    }
    // moveq r0, #1; bx lr, under flags the function does not know: some
    // runs take the instruction and some skip it, and both go on to bx lr.
    let ir = lifted(words(&[0x03a0_0001, 0xe12f_ff1e]), false);
    let returned: FxHashSet<u64> = (0..16)
        .map(|seed| {
            let setup = eval::Setup {
                seed,
                registers: &[(0, 0)],
                step_limit: 20,
                ..Default::default()
            };
            match eval::run(&ir, &setup) {
                eval::Outcome::Return { value, .. } => value,
                other => panic!("{other:?}\n{}", ir.render()),
            }
        })
        .collect();
    assert_eq!(returned, FxHashSet::from_iter([0, 1]), "{}", ir.render());
}

#[test]
fn one_branch_skips_a_run_of_an_it_block_that_reads_memory() {
    // cmp r0, #3; itee hi; movhi r0, #0; addls r1, r1, r0; ldrbls r0, [r1]; bx lr
    let code = halves(&[0x2803, 0xbf8e, 0x2000, 0x1809, 0x7808, 0x4770]);
    let ir = lifted(code.clone(), /* thumb */ true);
    assert_eq!(branches(&ir), 1, "{}", ir.render());
    for a in [0, 2, 3, 4, 0xffff_ffff] {
        assert_eq!(
            run(
                code.clone(),
                /* thumb */ true,
                &[(0, a), (1, 0x1000)],
                &[(0x1000, 0x0807_0605_0403_0201)]
            ),
            if a > 3 { 0 } else { a + 1 }
        );
    }
}

#[test]
fn a_halfword_table_branch_jumps_twice_its_entry_past_the_table() {
    // tbh [pc, r0, lsl #1]; the entries 4 and 6; two nops; movs r0, #7; bx lr;
    // movs r0, #9; bx lr
    let code = halves(&[
        0xe8df, 0xf010, 0x0004, 0x0006, 0xbf00, 0xbf00, 0x2007, 0x4770, 0x2009, 0x4770,
    ]);
    let size = code.len() as u64;
    let mut program = vlk_program::program::Program::new(Image::from_code(Isa::Arm32, 0, code));
    program.image_mut().arm_modes.insert(0, ArmMode::Thumb);
    let mut ir = FunctionIr::single_block(Isa::Arm32, Vec::new());
    *ir.code.blocks = crate::lift::lift_unpaired(
        &program,
        0,
        size,
        &[0xc, 0x10].into_iter().collect(),
        &|_| Default::default(),
    )
    .unwrap();
    for (index, expected) in [(0, 7), (1, 9)] {
        let setup = eval::Setup {
            convention: eval::Convention {
                arguments: &[0],
                clobbered: vlk_types::types::Registers::of(&[0]),
            },
            registers: &[(0, index)],
            memory: &[(4, 0xbf00_bf00_0006_0004)],
            step_limit: 20,
            ..Default::default()
        };
        assert!(
            matches!(eval::run(&ir, &setup), eval::Outcome::Return { value, .. } if value == expected),
            "{}",
            ir.render()
        );
    }
}

#[test]
fn high_multiplies_decode_in_both_modes() {
    for (word, thumb, text) in [
        (0xe753_f514u32, false, "smmul r3, r4, r5"),
        (0xe753_6534, false, "smmlar r3, r4, r5, r6"),
        (0xe753_65d4, false, "smmls r3, r4, r5, r6"),
        (0xfb54_f315, true, "smmulr r3, r4, r5"),
        (0xfb54_6305, true, "smmla r3, r4, r5, r6"),
        (0xfb64_6315, true, "smmlsr r3, r4, r5, r6"),
    ] {
        let decoded = high_multiply(word, thumb).unwrap_or_else(|| panic!("{word:#010x} decodes"));
        assert_eq!(decoded.text(0), text, "{word:#010x}");
    }
    // Bits 7:6 of 01 or 10 in ARM and smmls from r15 in either mode are
    // unpredictable.
    for (word, thumb) in [
        (0xe753_6554u32, false),
        (0xe753_f5d4, false),
        (0xfb64_f305, true),
    ] {
        assert!(high_multiply(word, thumb).is_none(), "{word:#010x}");
    }
}

fn high_multiply(word: u32, thumb: bool) -> Option<Instruction> {
    if thumb {
        decode_one(
            &halves(&[(word >> 16) as u16, word as u16]),
            ArmMode::Thumb,
            false,
        )
    } else {
        decode_one(&word.to_le_bytes(), ArmMode::Arm, false)
    }
}

#[test]
fn high_multiplies_give_the_top_word_of_the_accumulated_product() {
    let expected = |a: u32, b: u32, c: u32, subtract: bool, round: bool| {
        let product = i64::from(a as i32).wrapping_mul(i64::from(b as i32));
        let high = i64::from(c) << 32;
        let result = if subtract {
            high.wrapping_sub(product)
        } else {
            high.wrapping_add(product)
        };
        (result.wrapping_add(if round { 0x8000_0000 } else { 0 }) >> 32) as u32
    };
    for subtract in [false, true] {
        for round in [false, true] {
            // smmla or smmls r0, r0, r1, r2, rounding or not, then bx lr.
            let arm = 0xe750_2110 | (u32::from(subtract) * 0xc0) | (u32::from(round) << 5);
            let thumb = 0x2001 | (u16::from(round) << 4);
            let first = if subtract { 0xfb60 } else { 0xfb50 };
            for (code, thumb) in [
                (words(&[arm, 0xe12f_ff1e]), false),
                (halves(&[first, thumb, 0x4770]), true),
            ] {
                for (a, b, c) in [
                    (0x7fff_ffffu32, 0x7fff_ffffu32, 0u32),
                    (0x8000_0000, 0x7fff_ffff, 5),
                    (0xffff_fffe, 3, 0x8000_0000),
                    (0x1234_5678, 0x9abc_def0, 0xffff_ffff),
                    (0x4000_0000, 2, 1),
                ] {
                    let registers = [(0, u64::from(a)), (1, u64::from(b)), (2, u64::from(c))];
                    assert_eq!(
                        run(code.clone(), thumb, &registers, &[]) as u32,
                        expected(a, b, c, subtract, round),
                        "{a:#x} {b:#x} {c:#x} subtract {subtract} round {round} thumb {thumb}"
                    );
                }
            }
        }
    }
}

#[test]
fn floating_point_after_a_status_write_lifts_where_its_modes_do_not_change_the_result() {
    const RETURN: u32 = 0xe12f_ff1e;
    // mov r1, #0x00c00000 (round toward zero); mov r1, #0x00010000 (a
    // vector length of two); vmsr fpscr, r1; vmsr fpscr, r0
    let (toward_zero, length, write, unknown) =
        (0xe3a0_1503u32, 0xe3a0_1801, 0xeee1_1a10, 0xeee1_0a10);
    for (code, lifts) in [
        // vcmp.f32 s0, s1; vmrs APSR_nzcv, fpscr
        (vec![toward_zero, write, 0xeeb4_0a60, 0xeef1_fa10], true),
        // vcvt.f64.s32 d0, s0, which is exact
        (vec![toward_zero, write, 0xeeb8_0bc0], true),
        // vcvt.f32.s32 s0, s0, which rounds
        (vec![toward_zero, write, 0xeeb8_0ac0], false),
        // vadd.f32 s0, s0, s1
        (vec![toward_zero, write, 0xee30_0a20], false),
        // vmov.f32 s0, s1 on vectors of two
        (vec![length, write, 0xeeb0_0a60], false),
        // vmov.f32 s0, s1, and vmov r0, s0, after a value not known
        (vec![unknown, 0xeeb0_0a60], false),
        (vec![unknown, 0xee10_0a10], true),
        // mov r0, #0, or r4; bl; vmsr fpscr, r0, or r4; vadd.f32 s0, s0, s1
        (vec![0xe3a0_0000, 0xeb00_0100, unknown, 0xee30_0a20], false),
        (
            vec![0xe3a0_4000, 0xeb00_0100, 0xeee1_4a10, 0xee30_0a20],
            true,
        ),
    ] {
        let ir = lifted(words(&[code.as_slice(), &[RETURN]].concat()), false);
        assert_eq!(
            !ir.render().contains("unsupported"),
            lifts,
            "{code:x?}\n{}",
            ir.render()
        );
    }
}

#[test]
fn a_status_write_holds_in_the_blocks_after_it() {
    const RETURN: u32 = 0xe12f_ff1e;
    // cmp r1, #0; beq past the next instruction; mov r2, #0
    const FORK: [u32; 3] = [0xe351_0000, 0x0a00_0000, 0xe3a0_2000];
    // vadd.f32 s0, s0, s1; vcvtr.s32.f32 s0, s0
    const ADD: u32 = 0xee30_0a20;
    const CONVERT: u32 = 0xeebd_0a40;
    let after_fork = |before: &[u32], last: u32| [before, &FORK, &[last]].concat();
    for (code, lifts) in [
        // mov r3, #0x30000 (vectors of four); vmsr fpscr, r3; 1: vadd; subs r0, r0, #1;
        // bne 1b
        (
            vec![0xe3a0_3803, 0xeee1_3a10, ADD, 0xe250_0001, 0x1aff_fffc],
            false,
        ),
        // vmsr fpscr, r0
        (after_fork(&[0xeee1_0a10], CONVERT), false),
        // mov r1, #0x00c00000 (toward zero), or mov r1, #0; vmsr fpscr, r1
        (after_fork(&[0xe3a0_1503, 0xeee1_1a10], CONVERT), true),
        (after_fork(&[0xe3a0_1503, 0xeee1_1a10], ADD), false),
        (after_fork(&[0xe3a0_1000, 0xeee1_1a10], ADD), true),
        // cmp r1, #0; beq past the next instruction; vmsr fpscr, r0; vadd
        (vec![FORK[0], FORK[1], 0xeee1_0a10, ADD], false),
        // cmp r1, #0; beq 1f; vmsr fpscr, r0; bx lr; 1: vadd
        (vec![FORK[0], 0x0a00_0001, 0xeee1_0a10, RETURN, ADD], true),
    ] {
        let ir = lifted(words(&[code.as_slice(), &[RETURN]].concat()), false);
        assert_eq!(
            !ir.render().contains("unsupported"),
            lifts,
            "{code:x?}\n{}",
            ir.render()
        );
    }
}

#[test]
fn a_call_of_the_host_goes_on_with_its_result() {
    use vlk_ir::ir::MachineInstruction;
    // movs r0, #5; bkpt 0xab; adds r0, r0, r1; bx lr
    let ir = lifted(halves(&[0x2005, 0xbeab, 0x1840, 0x4770]), true);
    let source = |instruction: MachineInstruction, inputs: &[u64]| {
        assert_eq!(instruction, MachineInstruction::ArmSemihost { wide: false });
        assert_eq!(inputs, [5, 0x1000]);
        Ok(vec![7, 0x2000])
    };
    let setup = eval::Setup {
        registers: &[(1, 0x1000)],
        step_limit: 20,
        ..Default::default()
    };
    match eval::run_with_machine(&ir, &setup, &source) {
        eval::Outcome::Return { value, .. } => assert_eq!(value, 0x2007),
        other => panic!("{other:?}\n{}", ir.render()),
    }
    // bkpt 0; bx lr
    let ir = lifted(halves(&[0xbe00, 0x4770]), true);
    assert!(
        ir.code.blocks[0]
            .stmts
            .iter()
            .any(|stmt| matches!(stmt.kind, StmtKind::Trap(_)))
    );
}

#[test]
fn jumps_out_of_a_large_function_are_looked_up_once_each() {
    let count = 150_000;
    let program = Program::new(Image::from_code(Isa::Arm32, 0, vec![0; 4]));
    let mut blocks: Vec<Block> = (0..count)
        .map(|index| Block {
            start: 4 * index,
            stmts: vec![Stmt::jump(Expr::address(0x8000_0000))],
        })
        .collect();
    let decoded: Vec<_> = (0..count)
        .map(|index| Decoded {
            pc: 4 * index,
            next: 4 * index + 4,
            instruction: Step::Undecodable,
        })
        .collect();
    let started = std::time::Instant::now();
    assert!(super::literals::resolve_jumps(&program, &mut blocks, &decoded).is_empty());
    assert!(started.elapsed() < std::time::Duration::from_secs(30));
}

#[test]
fn the_vector_extensions_are_no_coprocessor_instructions() {
    // vsdot.s8 q0, q1, q2; vadd.f16 s0, s0, s2; vcmla.f32 q0, q1, q2, #0, then
    // mcr p15, 0, r0, c7, c10, 5
    for (word, decodes) in [
        (0xfc22_0d44u32, false),
        (0xee30_0901, false),
        (0xfc32_0844, false),
        (0xee07_0fba, true),
    ] {
        let decoded = decode_one(&word.to_le_bytes(), ArmMode::Arm, false);
        assert_eq!(decoded.is_some(), decodes, "{word:#010x}");
    }
}

#[test]
fn code_goes_on_past_an_instruction_that_does_not_decode() {
    let undecodable = |ir: &FunctionIr| {
        ir.code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .filter(|stmt| {
                matches!(&stmt.kind, StmtKind::Unsupported { text, writes: None, .. }
                    if text.starts_with("undecodable"))
            })
            .count()
    };
    let returns = |ir: &FunctionIr| {
        ir.code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| matches!(stmt.kind, StmtKind::Ret { .. }))
    };
    // vsdot.s8 q0, q1, q2; mov r0, #1; bx lr
    let arm = lifted(words(&[0xfc22_0d44, 0xe3a0_0001, 0xe12f_ff1e]), false);
    // cmp r0, #0; itt ne; vsdot.s8 q0, q1, q2; movne r0, #1; bx lr
    let block = lifted(
        halves(&[0x2800, 0xbf1c, 0xfc22, 0x0d44, 0x2001, 0x4770]),
        true,
    );
    // cmp r0, #0; it ne, or itt ne; beq, cbz or it eq in the block; movs r0, #1; bx lr
    let branch = lifted(halves(&[0x2800, 0xbf18, 0xd000, 0x2001, 0x4770]), true);
    let zero = lifted(halves(&[0x2800, 0xbf18, 0xb100, 0x2001, 0x4770]), true);
    let nested = lifted(
        halves(&[0x2800, 0xbf1c, 0xbf08, 0x2001, 0x2001, 0x4770]),
        true,
    );
    for ir in [arm, block, branch, zero, nested] {
        assert_eq!(undecodable(&ir), 1, "{}", ir.render());
        assert!(returns(&ir), "{}", ir.render());
    }
    // Nothing of the function decodes.
    let mut program = Program::new(Image::from_code(
        Isa::Arm32,
        0,
        words(&[0xfc22_0d44, 0xfc22_0d44]),
    ));
    program.image_mut().arm_modes.insert(0, ArmMode::Arm);
    let empty = crate::lift::lift_unpaired(&program, 0, 8, &FxHashSet::default(), &|_| {
        Default::default()
    });
    assert!(empty.is_err());
}

#[test]
fn the_registers_that_control_the_float_unit_are_read_and_written() {
    use vlk_ir::ir::MachineInstruction::{self, ArmFloatSystem};
    // vmrs r0, fpexc; orr r0, r0, #0x40000000; vmsr fpexc, r0; bx lr
    let ir = lifted(
        words(&[0xeef8_0a10, 0xe380_0101, 0xeee8_0a10, 0xe12f_ff1e]),
        false,
    );
    let source = |instruction: MachineInstruction, inputs: &[u64]| {
        if instruction
            == (ArmFloatSystem {
                register: 8,
                write: false,
            })
        {
            return Ok(vec![0x700]);
        }
        assert_eq!(
            instruction,
            ArmFloatSystem {
                register: 8,
                write: true
            }
        );
        assert_eq!(inputs, [0x4000_0700]);
        Ok(Vec::new())
    };
    match eval::run_with_machine(
        &ir,
        &eval::Setup {
            step_limit: 20,
            ..Default::default()
        },
        &source,
    ) {
        eval::Outcome::Return { value, .. } => assert_eq!(value, 0x4000_0700),
        other => panic!("{other:?}\n{}", ir.render()),
    }
    for (word, text) in [
        (0xeef0_0a10u32, Some("vmrs r0, fpsid")),
        (0xeef7_1a10, Some("vmrs r1, mvfr0")),
        (0xeee0_0a10, Some("vmsr fpsid, r0")),
        // A write of an identification register.
        (0xeee7_0a10, None),
    ] {
        let decoded = decode_one(&word.to_le_bytes(), ArmMode::Arm, false);
        assert_eq!(
            decoded.map(|decoded| decoded.text(0)).as_deref(),
            text,
            "{word:#010x}"
        );
    }
}

#[test]
fn the_older_saves_of_doubles_leave_a_spare_word() {
    // fstmdbx r1!, {d8, d9}; mov r0, r1; fldmiax r1!, {d8, d9}; sub r0, r1, r0; bx lr
    let code = words(&[
        0xed21_8b05,
        0xe1a0_0001,
        0xecb1_8b05,
        0xe041_0000,
        0xe12f_ff1e,
    ]);
    assert_eq!(run(code, false, &[(1, 0x2000)], &[]), 20);
    // fldmiax r1!, {d8, d9}; vmov r0, r2, d9; bx lr
    let code = words(&[0xecb1_8b05, 0xec52_0b19, 0xe12f_ff1e]);
    let memory = [(0x2000, 1), (0x2008, 7), (0x2010, 9)];
    assert_eq!(run(code, false, &[(1, 0x2000)], &memory), 7);
    for (word, text) in [
        (0xed21_8b05u32, Some("fstmdbx r1!, {d8, d9}")),
        (0xecb1_8b05, Some("fldmiax r1!, {d8, d9}")),
        // No register, and one past d15.
        (0xecb1_8b01, None),
        (0xecb1_fb05, None),
    ] {
        let decoded = decode_one(&word.to_le_bytes(), ArmMode::Arm, false);
        assert_eq!(
            decoded.map(|decoded| decoded.text(0)).as_deref(),
            text,
            "{word:#010x}"
        );
    }
}

#[test]
fn hints_that_wait_or_signal_stay_and_others_leave_nothing() {
    use vlk_ir::ir::MachineInstruction;
    // yield; wfe; wfi; sev, then nop and dbg #1, in both modes; bx lr
    for (arm, thumb, number) in [
        (0xe320_f001u32, vec![0xbf10u16], Some(1)),
        (0xe320_f002, vec![0xbf20], Some(2)),
        (0xe320_f003, vec![0xbf30], Some(3)),
        (0xe320_f004, vec![0xbf40], Some(4)),
        (0xe320_f000, vec![0xbf00], None),
        (0xe320_f0f1, vec![0xf3af, 0x80f1], None),
    ] {
        for ir in [
            lifted(words(&[arm, 0xe12f_ff1e]), false),
            lifted(halves(&[thumb.as_slice(), &[0x4770]].concat()), true),
        ] {
            let found: Vec<_> = ir
                .code
                .blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .filter_map(|stmt| match &stmt.kind {
                    StmtKind::Machine { instruction, .. } => Some(*instruction),
                    _ => None,
                })
                .collect();
            let expected: Vec<_> = number
                .map(|number| MachineInstruction::ArmHint { number })
                .into_iter()
                .collect();
            assert_eq!(found, expected, "{}", ir.render());
        }
    }
}

#[test]
fn a_load_from_beside_the_code_names_its_word() {
    let address = |mode, code: &[u8]| {
        let mut image = Image::from_code(vlk_base::target::Isa::Arm32, 0x100, code.to_vec());
        image.arm_modes.insert(0x100, mode);
        super::literal_address(&image, 0x100)
    };
    use vlk_loader::loader::ArmMode::{Arm, Thumb};
    // ldr r0, [pc, #4]; ldr r0, [pc, #-4]; mov r1, #60
    assert_eq!(address(Arm, &[0x04, 0, 0x9f, 0xe5]), Some(0x10c));
    assert_eq!(address(Arm, &[0x04, 0, 0x1f, 0xe5]), Some(0x104));
    assert_eq!(address(Arm, &[0x3c, 0x10, 0xa0, 0xe3]), None);
    // ldr r0, [pc, #8]; ldr.w r0, [pc, #8]; movs r1, #60
    assert_eq!(address(Thumb, &[0x02, 0x48]), Some(0x10c));
    assert_eq!(address(Thumb, &[0xdf, 0xf8, 0x08, 0]), Some(0x10c));
    assert_eq!(address(Thumb, &[0x3c, 0x21]), None);
}

#[test]
fn a_multiply_that_sets_flags_keeps_the_carry_and_the_overflow() {
    // cmp r0, r1; muls r2, r0, r1; movcs or movvs r0, #1; movcc or movvc
    // r0, #2; bx lr
    for (set, clear, a, b, expected) in [
        (0x23a0_0001, 0x33a0_0002, 5, 3, 1),
        (0x23a0_0001, 0x33a0_0002, 3, 5, 2),
        (0x63a0_0001, 0x73a0_0002, 0x8000_0000, 1, 1),
        (0x63a0_0001, 0x73a0_0002, 5, 3, 2),
    ] {
        let code = words(&[0xe150_0001, 0xe012_0190, set, clear, 0xe12f_ff1e]);
        assert_eq!(run(code, false, &[(0, a), (1, b)], &[]), expected);
    }
}

/// The flags a comparison sets do not outlive a call, whether or not a
/// block ends between the call and their read.
#[test]
fn floating_point_flags_read_after_a_call_are_what_it_left() {
    use vlk_arch::arch::arm32::FPSCR_FLAGS;
    // vcmp.f64 d0, d1; bl; b to the next instruction; vmrs APSR_nzcv,
    // fpscr; movne r0, #1; bx lr
    for between in [&[][..], &[0xeaff_ffff]] {
        let code = [
            &[0xeeb4_0b41, 0xeb00_0100],
            between,
            &[0xeef1_fa10, 0x13a0_0001, 0xe12f_ff1e],
        ]
        .concat();
        let ir = lifted(words(&code), false);
        assert!(!ir.render().contains("unsupported"), "{}", ir.render());
        let after: Vec<&Stmt> = ir
            .code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .skip_while(|stmt| !matches!(&stmt.kind, StmtKind::Call(_)))
            .collect();
        assert!(vlk_ir::ir::visit::statement_writes_register(
            after[0],
            FPSCR_FLAGS
        ));
        let mut reads = FxHashSet::default();
        for stmt in &after[1..] {
            vlk_ir::ir::visit::collect_statement_reads(stmt, &mut reads);
        }
        assert!(reads.contains(&FPSCR_FLAGS), "{}", ir.render());
    }
}

#[test]
fn a_second_comparison_leaves_the_flags_of_the_first_at_their_width() {
    use vlk_arch::arch::arm32::D0;
    let code = words(&[
        0xe3a0_0000, // mov r0, #0
        0xeeb4_1b40, // vcmp.f64 d1, d0
        0xeef1_fa10, // vmrs APSR_nzcv, fpscr
        0xeeb4_0b41, // vcmp.f64 d0, d1
        0xc300_0001, // movwgt r0, #1
        0xa380_0002, // orrge r0, r0, #2
        0xeef1_fa10, // vmrs APSR_nzcv, fpscr
        0xc380_0004, // orrgt r0, r0, #4
        0xe12f_ff1e, // bx lr
    ]);
    // The low words of the three doubles are all zero.
    for (left, right, expected) in [(1.5f64, 2.5f64, 3), (2.5, 1.5, 4), (1.5, 1.5, 2)] {
        let registers = [(D0, left.to_bits()), (D0 + 1, right.to_bits())];
        assert_eq!(run(code.clone(), false, &registers, &[]), expected);
    }
}

#[test]
fn a_listing_names_the_address_a_program_counter_sum_gives() {
    use vlk_loader::loader::ArmMode::{Arm, Thumb};
    for (mode, code, address) in [
        // add r0, pc, #4; sub r0, pc, #4
        (Arm, [0x04, 0, 0x8f, 0xe2], 0x10c),
        (Arm, [0x04, 0, 0x4f, 0xe2], 0x104),
        // add.w r0, pc, #4; sub.w r0, pc, #4
        (Thumb, [0x0f, 0xf2, 0x04, 0], 0x108),
        (Thumb, [0xaf, 0xf2, 0x04, 0], 0x100),
    ] {
        let mut image = Image::from_code(Isa::Arm32, 0x100, code.to_vec());
        image.arm_modes.insert(0x100, mode);
        let line = &super::disassembly(&image, &code, 0x100, 1, false)[0];
        let reference = line.reference.expect("a reference");
        assert_eq!(reference.address, address, "{}", line.text);
    }
}

#[test]
fn a_write_of_the_program_counter_jumps_calls_or_returns() {
    let kinds = |code: &[u8], thumb: bool| -> Vec<&'static str> {
        lifted(code.to_vec(), thumb)
            .code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .filter_map(|stmt| match &stmt.kind {
                StmtKind::BrIndirect { .. } => Some("jump"),
                StmtKind::Call(_) => Some("call"),
                StmtKind::Ret { .. } => Some("return"),
                StmtKind::Unsupported { .. } => Some("unsupported"),
                _ => None,
            })
            .collect()
    };
    let bx_lr = 0xe12f_ff1e;
    for (code, expected) in [
        // mov pc, r3; mov pc, lr; add pc, r1, r0
        (vec![0xe1a0_f003], vec!["jump"]),
        (vec![0xe1a0_f00e], vec!["return"]),
        (vec![0xe081_f000], vec!["jump"]),
        // ldm r1, {r0, pc}; ldmdb fp, {fp, sp, pc}
        (vec![0xe891_8001], vec!["jump"]),
        (vec![0xe91b_a800], vec!["return"]),
        // mov lr, pc before bx r3, mov pc, r3, and ldr pc, [r3]
        (
            vec![0xe1a0_e00f, 0xe12f_ff13, bx_lr],
            vec!["call", "return"],
        ),
        (
            vec![0xe1a0_e00f, 0xe1a0_f003, bx_lr],
            vec!["call", "return"],
        ),
        (
            vec![0xe1a0_e00f, 0xe593_f000, bx_lr],
            vec!["call", "return"],
        ),
    ] {
        assert_eq!(kinds(&words(&code), false), expected, "{code:x?}");
    }
    for (code, expected) in [
        // mov pc, r3; add pc, r0; mov pc, lr
        (vec![0x469f], vec!["jump"]),
        (vec![0x4487], vec!["jump"]),
        (vec![0x46f7], vec!["return"]),
    ] {
        assert_eq!(kinds(&halves(&code), true), expected, "{code:x?}");
    }
}

#[test]
fn a_stored_program_counter_is_the_instructions_address_plus_eight() {
    // stmdb sp!, {r4, pc}; ldr r0, [sp, #4]; add sp, sp, #8; bx lr
    let code = words(&[0xe92d_8010, 0xe59d_0004, 0xe28d_d008, 0xe12f_ff1e]);
    assert_eq!(run(code, false, &[(13, 0x1000)], &[]), 8);
}

/// The branch tests the new count, from which the old one follows, and no copy of the old.
#[test]
fn a_loop_that_counts_down_keeps_no_copy_of_its_count() {
    // 1: subs r3, r3, #1; bne 1b; bx lr
    let arm = words(&[0xe253_3001, 0x1aff_fffd, 0xe12f_ff1e]);
    let thumb = halves(&[0x3b01, 0xd1fd, 0x4770]);
    for (code, thumb) in [(arm, false), (thumb, true)] {
        let ir = lifted(code, thumb);
        let mut statements = ir.code.blocks.iter().flat_map(|block| &block.stmts);
        assert!(
            statements.all(|stmt| !matches!(&stmt.kind,
                StmtKind::Assign { dest, .. } if dest.index != 3)),
            "{}",
            ir.render()
        );
    }
}

/// Conditional instructions in a row take one branch, so that none after a
/// branch out runs with what the other condition wrote.
#[test]
fn a_run_under_one_condition_takes_one_branch() {
    // cmp r0, #0; moveq r0, #0; bxeq lr; add r0, r0, #1; bx lr
    let code = words(&[
        0xe350_0000,
        0x03a0_0000,
        0x012f_ff1e,
        0xe280_0001,
        0xe12f_ff1e,
    ]);
    let ir = lifted(code.clone(), false);
    assert_eq!(branches(&ir), 1, "{}", ir.render());
    assert!(!ir.render().contains("select"), "{}", ir.render());
    assert_eq!(run(code.clone(), false, &[(0, 0)], &[]), 0);
    assert_eq!(run(code, false, &[(0, 4)], &[]), 5);

    // A branch into the run finds the condition tested again:
    // cmp r0, #0; bhi 1f; moveq r1, #7; 1: moveq r0, #3; bxeq lr; mov r0, r1; bx lr
    let code = words(&[
        0xe350_0000,
        0x8a00_0000,
        0x03a0_1007,
        0x03a0_0003,
        0x012f_ff1e,
        0xe1a0_0001,
        0xe12f_ff1e,
    ]);
    assert_eq!(run(code.clone(), false, &[(0, 0), (1, 9)], &[]), 3);
    assert_eq!(run(code, false, &[(0, 1), (1, 9)], &[]), 9);
}

/// A comparison inside a run decides the instructions after it.
#[test]
fn a_comparison_under_a_condition_ends_the_run() {
    // cmp r0, #1; cmpeq r1, #2; moveq r0, #5; bxeq lr; mov r0, #6; bx lr
    let arm = words(&[
        0xe350_0001,
        0x0351_0002,
        0x03a0_0005,
        0x012f_ff1e,
        0xe3a0_0006,
        0xe12f_ff1e,
    ]);
    // cmp r0, #1; ittt eq; cmpeq r1, #2; moveq r0, #5; bxeq lr; movs r0, #6; bx lr
    let thumb = halves(&[0x2801, 0xbf02, 0x2902, 0x2005, 0x4770, 0x2006, 0x4770]);
    for (code, mode) in [(arm, false), (thumb, true)] {
        for (r0, r1, expected) in [(1, 2, 5), (1, 3, 6), (4, 2, 6)] {
            assert_eq!(
                run(code.clone(), mode, &[(0, r0), (1, r1)], &[]),
                expected,
                "thumb {mode}, {r0}, {r1}"
            );
        }
    }
}

#[test]
fn a_carry_passes_between_the_blocks_that_add_with_it() {
    let code = |words: &[u32]| words.iter().flat_map(|word| word.to_le_bytes()).collect();
    // adds r2, r2, #0; 1: ldr r3, [r1], #4; adcs r2, r2, r3; sub r0, r0, #1;
    // teq r0, #0; bne 1b; adc r0, r2, #0; bx lr
    let checksum = [
        0xe292_2000,
        0xe491_3004,
        0xe0b2_2003,
        0xe240_0001,
        0xe330_0000,
        0x1aff_fffa,
        0xe2a2_0000,
        0xe12f_ff1e,
    ];
    let memory = [(0x2000, 0xffff_fffe_0000_0003)];
    let registers = [(0, 2), (1, 0x2000), (2, 0)];
    assert_eq!(run(code(&checksum), false, &registers, &memory), 2);
    // adds r0, r0, r1; b 1f; 1: adc r0, r2, #0; bx lr
    let high = [0xe090_0001, 0xeaff_ffff, 0xe2a2_0000, 0xe12f_ff1e];
    for (right, sum) in [(1, 8), (0, 7)] {
        let registers = [(0, 0xffff_ffff), (1, right), (2, 7)];
        assert_eq!(run(code(&high), false, &registers, &[]), sum);
    }
}

#[test]
fn flags_set_before_a_loop_reach_the_code_after_it() {
    // cmp r0, #5; 1: ldr r3, [r1], #4; cbz r3, 2f; b 1b;
    // 2: ite hi; movhi r0, #1; movls r0, #0; bx lr
    let code = [
        0x2805u16, 0xf851, 0x3b04, 0xb103, 0xe7fb, 0xbf8c, 0x2001, 0x2000, 0x4770,
    ];
    let code: Vec<u8> = code.iter().flat_map(|half| half.to_le_bytes()).collect();
    for (value, above) in [(5, 0), (6, 1)] {
        let registers = [(0, value), (1, 0x2000)];
        let memory = [(0x2000, 0x0000_0001_0000_0001), (0x2008, 0)];
        assert_eq!(run(code.clone(), true, &registers, &memory), above);
    }
}

/// A Thumb function's `bx pc; nop` goes on in A32 with the code after it.
#[test]
fn a_change_of_the_instruction_set_goes_on_in_the_function() {
    let mut code = Vec::new();
    code.extend([0x78, 0x47, 0xc0, 0x46]);
    for word in [0xe3a0_0007u32, 0xe12f_ff1e] {
        code.extend(word.to_le_bytes());
    }
    let ir = lifted_in(code, [(0, ArmMode::Thumb), (4, ArmMode::Arm)]);
    assert!(
        matches!(
            ir.code.blocks[0].stmts.last(),
            Some(Stmt {
                kind: StmtKind::Br { target: 4 },
                ..
            })
        ),
        "{}",
        ir.render()
    );
}

/// `ldr pc, [r4, #4]!` hands its target an r4 that no tail call in C can; a scratch
/// register such as ip, which linkage stubs use, says nothing to it.
#[test]
fn a_jump_that_changes_a_kept_register_is_not_lifted() {
    for (word, refused) in [(0xe5b4_f004u32, true), (0xe5bc_f004, false)] {
        let ir = lifted(word.to_le_bytes().to_vec(), false);
        let unsupported = |stmt: &Stmt| matches!(stmt.kind, StmtKind::Unsupported { .. });
        assert_eq!(
            ir.code
                .blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .any(unsupported),
            refused,
            "{}",
            ir.render()
        );
    }
}

/// r7 and r11 point into the frame only in a function that makes them do so; else they
/// hold any 32-bit number, whose sum with another wraps.
#[test]
fn r7_that_is_no_frame_pointer_takes_a_negative_index() {
    let memory = [(0x1000, 0x1234_5678)];
    let minus_four = 0xffff_fffc;
    // ldr r0, [r7, r1]; bx lr
    let code = halves(&[0x5878, 0x4770]);
    let registers = [(7, 0x1004), (1, minus_four)];
    assert_eq!(run(code, true, &registers, &memory) as u32, 0x1234_5678);
    // mvn r7, #3; ldr r0, [r7, r0]; bx lr
    let code = words(&[0xe3e0_7003, 0xe797_0000, 0xe12f_ff1e]);
    assert_eq!(
        run(code, false, &[(0, 0x1004)], &memory) as u32,
        0x1234_5678
    );
}

/// Each way goes over two consecutive words, the lowest register at the lowest.
#[test]
fn a_multiple_store_starts_above_or_below_its_base() {
    // stmXX r0, {r1, r2}; ldr r0, [r3]; bx lr
    for (store, lowest) in [
        (0xe880_0006u32, 0x1010),
        (0xe980_0006, 0x1014),
        (0xe900_0006, 0x1008),
        (0xe800_0006, 0x100c),
    ] {
        for (word, value) in [(0, 11), (4, 22)] {
            let code = words(&[store, 0xe593_0000, 0xe12f_ff1e]);
            let registers = [(0, 0x1010), (1, 11), (2, 22), (3, lowest + word)];
            assert_eq!(run(code, false, &registers, &[]), value, "{store:x}");
        }
    }
}

#[test]
fn an_instruction_of_an_it_block_is_listed_with_its_condition() {
    // cmp r0, #3; ite lt; bxlt lr; movge r0, #1; bx lr
    let code = halves(&[0x2803, 0xbfb4, 0x4770, 0x2001, 0x4770]);
    let mut image = Image::from_code(Isa::Arm32, 0, code.clone());
    image.arm_modes.insert(0, ArmMode::Thumb);
    let listed = disassembly(&image, &code, 0, 16, false);
    let text: Vec<&str> = listed.iter().map(|line| line.text.as_str()).collect();
    assert_eq!(text[2..], ["bxlt lr", "movge r0, 0x1", "bx lr"]);
}

#[test]
fn a_vector_load_reads_each_place_once() {
    for (word, reads) in [
        // vld1.32 {d0, d1}, [r0]; vld1.8 {d0[], d1[]}, [r0]
        (0xf420_0a8f, 2),
        (0xf4a0_0c2f, 1),
    ] {
        for order in [object::Endianness::Little, object::Endianness::Big] {
            let mut image = Image::from_code(Isa::Arm32, 0, words(&[word, 0xe12f_ff1e]));
            image.set_byte_order(order);
            image.arm_be8 = order == object::Endianness::Big;
            image.arm_modes.extend([(0, ArmMode::Arm)]);
            let program = vlk_program::program::Program::new(image);
            let mut ir = FunctionIr::single_block(Isa::Arm32, Vec::new());
            *ir.code.blocks = lift_all(&program, 8);
            let text = ir.render();
            assert_eq!(text.matches("load").count(), reads, "{order:?}\n{text}");
        }
    }
}

/// Two singles side by side move as the halves of a double do: what else the registers are
/// used for tells them apart.
#[test]
fn a_double_moved_by_its_halves_is_moved_at_once() {
    // vmov.f32 s16, s0; vmov.f32 s17, s1; then one of the last; bx lr
    let moves = |last| lifted(words(&[0xeeb0_8a40, 0xeef0_8a60, last, 0xe12f_ff1e]), false);
    // vmov r0, r1, d8
    let double = moves(0xec51_0b18);
    assert!(double.render().contains("d8 = d0\n"), "{}", double.render());
    // vadd.f32 s0, s16, s17
    let singles = moves(0xee38_0a28);
    assert!(
        !singles.render().contains("d8 = d0\n"),
        "{}",
        singles.render()
    );
    // vmov s0, r4; vmov s1, r3; then vmov r0, r1, d0 or vadd.f32 s0, s0, s1
    let words_moved = |last| lifted(words(&[0xee00_4a10, 0xee00_3a90, last, 0xe12f_ff1e]), false);
    let joined = |ir: &FunctionIr| ir.render().contains("d0 = (r4 | (r3 << #0x20))\n");
    let (double, singles) = (words_moved(0xec51_0b10), words_moved(0xee30_0a20));
    assert!(joined(&double), "{}", double.render());
    assert!(!joined(&singles), "{}", singles.render());
}
