use rustc_hash::FxHashSet;

#[test]
fn vectors_of_one_64_bit_lane_decode_only_where_the_manual_allows_them() {
    // add, sqadd, cmeq and fadd on .1d vectors are reserved.
    for word in [0x0ee2_8420u32, 0x0ee2_0c20, 0x2ee2_8c20, 0x0e62_d420] {
        let (decoded, stop) = super::decode(&word.to_le_bytes(), 0x1000);
        assert!(decoded.is_empty(), "{word:#010x}");
        assert!(stop.is_some(), "{word:#010x}");
    }
    // add d0, d1, d2; sqadd d0, d1, d2; uaddlp v0.1d, v1.2s; movi d0, #0;
    // pmull v0.1q, v1.1d, v2.1d
    for word in [
        0x5ee2_8420u32,
        0x5ee2_0c20,
        0x2ea0_2820,
        0x2f00_e400,
        0x0ee2_e020,
    ] {
        let (decoded, stop) = super::decode(&word.to_le_bytes(), 0x1000);
        assert!(stop.is_none(), "{word:#010x}: {stop:?}");
        assert_eq!(decoded.len(), 1, "{word:#010x}");
    }
}

#[test]
fn the_undefined_word_of_go_decodes_as_a_trap_and_other_unknown_words_do_not() {
    let (decoded, stop) = super::decode(&0xbea7_1700u32.to_le_bytes(), 0x1000);
    assert!(stop.is_none(), "{stop:?}");
    let [instruction] = decoded.as_slice() else {
        panic!("expected one instruction");
    };
    assert_eq!((instruction.pc, instruction.next), (0x1000, 0x1004));
    assert_eq!(instruction.instruction.opcode, super::a64::Opcode::UDF);
    let (decoded, stop) = super::decode(&0xbea7_1701u32.to_le_bytes(), 0x1000);
    assert!(decoded.is_empty());
    assert!(stop.is_some());
}

use vlk_arch::arch::aarch64::V0;
use vlk_base::target::Isa;
use vlk_eval::eval::{self, Convention, Outcome, Setup};
use vlk_ir::ir::{Call, FunctionIr, Stmt, StmtKind};
use vlk_loader::loader::Image;

const RET: u32 = 0xd65f_03c0;

fn lifted(words: &[u32]) -> FunctionIr {
    let code: Vec<_> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
    let size = code.len() as u64;
    let program = vlk_program::program::Program::new(Image::from_code(Isa::AArch64, 0, code));
    let mut ir = FunctionIr::single_block(Isa::AArch64, Vec::new());
    ir.blocks = crate::lift::lift(&program, 0, size, &FxHashSet::default()).expect("decoded lift");
    ir
}

/// A caller of the sequence at 12, lifted alone: `bl 12; csinc x0, x9,
/// xzr, ne; ret`, then the sequence `words` under `name`.
fn calling_a_sequence(name: Option<&str>, words: &[u32]) -> FunctionIr {
    calling_from([0x9400_0003, 0x9a9f_1520, RET], name, words)
}

fn calling_from(caller: [u32; 3], name: Option<&str>, words: &[u32]) -> FunctionIr {
    let code: Vec<_> = caller
        .iter()
        .chain(words)
        .flat_map(|word| word.to_le_bytes())
        .collect();
    let mut program = vlk_program::program::Program::new(Image::from_code(Isa::AArch64, 0, code));
    program.image_mut().functions.insert(
        12,
        vlk_loader::loader::Function {
            addr: 12,
            size: Some(words.len() as u64 * 4),
            size_estimated: false,
            name: name.map(str::to_owned),
            aliases: Vec::new(),
            library: None,
            sources: Vec::new(),
        },
    );
    let mut ir = FunctionIr::single_block(Isa::AArch64, Vec::new());
    ir.blocks = crate::lift::lift(&program, 0, 12, &FxHashSet::default()).expect("decoded lift");
    ir
}

fn calls(ir: &FunctionIr) -> usize {
    ir.blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter(|stmt| matches!(&stmt.kind, StmtKind::Call(_)))
        .count()
}

/// cmp x0, #0; csel x9, xzr, x1, eq; ret
const TESTED: [u32; 3] = [0xf100_001f, 0x9a81_03e9, RET];

#[test]
fn a_sequence_whose_flags_its_caller_reads_runs_in_the_caller() {
    for name in [Some("_OUTLINED_FUNCTION_0"), Some("compare"), None] {
        let ir = calling_a_sequence(name, &TESTED);
        assert_eq!(calls(&ir), 0, "{}", ir.render());
        assert!(!ir.render().contains("unsupported"), "{}", ir.render());
        for (x0, x1, expected) in [(0u64, 7u64, 1u64), (5, 7, 7), (u64::MAX, 0, 0)] {
            let registers = [(0, x0), (1, x1)];
            match eval::run(&ir, &setup(&registers)) {
                Outcome::Return { value, .. } => assert_eq!(value, expected, "{x0} {x1}"),
                other => panic!("{other:?}\n{}", ir.render()),
            }
        }
    }
}

#[test]
fn a_sequence_that_leaves_a_value_in_a_preserved_register_runs_in_the_caller() {
    // bl 12; mov x0, x21; ret, with fmov x8, d0; and w21, w8, #0xff; ret
    let caller = [0x9400_0003, 0xaa15_03e0, RET];
    let ir = calling_from(caller, None, &[0x9e66_0008, 0x1200_1d15, RET]);
    assert_eq!(calls(&ir), 0, "{}", ir.render());
    match eval::run(&ir, &setup(&[(21, 5), (V0, 0x1234)])) {
        Outcome::Return { value, .. } => assert_eq!(value, 0x34),
        other => panic!("{other:?}\n{}", ir.render()),
    }
    // str x21, [sp, #-16]!; mov x21, x0; ldr x21, [sp], #16; ret
    let saved = [0xf81f_0ff5, 0xaa00_03f5, 0xf841_07f5, RET];
    assert_eq!(calls(&calling_from(caller, None, &saved)), 1);
}

#[test]
fn a_sequence_that_moves_the_stack_pointer_moves_its_callers() {
    // sub sp, sp, #16; cmp x0, #0; ret
    let ir = calling_a_sequence(None, &[0xd100_43ff, 0xf100_001f, RET]);
    assert_eq!(calls(&ir), 0, "{}", ir.render());
    let sp = vlk_arch::arch::stack_pointer(Isa::AArch64);
    assert!(
        ir.blocks[0]
            .stmts
            .iter()
            .any(|stmt| matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index == sp)),
        "{}",
        ir.render()
    );
}

#[test]
fn other_callees_stay_calls() {
    let unnamed = |caller, words: &[u32]| calls(&calling_from(caller, None, words));
    // cmp x9, #0 sets the flags again before `csinc` could read them, and
    // add x0, x9, #1 reads none.
    assert_eq!(unnamed([0x9400_0003, 0xf100_013f, 0x9a9f_1520], &TESTED), 1);
    assert_eq!(unnamed([0x9400_0003, 0x9100_0520, RET], &TESTED), 1);
    // add x9, x1, #0; ret leaves the flags alone.
    assert_eq!(calls(&calling_a_sequence(None, &[0x9100_0029, RET])), 1);
    for name in [None, Some("_OUTLINED_FUNCTION_0")] {
        for words in [
            // A branch inside, `b .+8`, or an end that is no return.
            &[0xf100_001f, 0x1400_0002, 0x9a81_03e9, RET][..],
            &[0xf100_001f, 0x9a81_03e9],
            // mov x30, x9, and ret x9: a return to somewhere else.
            &[0xf100_001f, 0xaa09_03fe, RET],
            &[0xf100_001f, 0xd65f_0120],
        ] {
            assert_eq!(calls(&calling_a_sequence(name, words)), 1, "{words:x?}");
        }
    }
    // A long one.
    let mut long = vec![0xf100_001f; 40];
    long.push(RET);
    assert_eq!(calls(&calling_a_sequence(None, &long)), 1);
}

#[test]
fn arm64_literal_loads_use_the_instruction_address_and_load_width() {
    const REGION: u64 = 0x3000_0000_0000;
    for (word, expected) in [
        (0x18000040u32, 0x80000001u64),
        (0x58000040, 0x1234567880000001),
        (0x98000040, 0xffffffff80000001),
    ] {
        let bytes = [word.to_le_bytes(), 0xd65f03c0u32.to_le_bytes()].concat();
        let program =
            vlk_program::program::Program::new(Image::from_code(Isa::AArch64, REGION, bytes));
        let mut ir = FunctionIr::single_block(Isa::AArch64, vec![]);
        ir.name = Some("literal_load".into());
        ir.blocks = crate::lift::lift(&program, REGION, 8, &Default::default()).unwrap();
        let code = vlk_render::render::render(&ir, &[], &Default::default(), &[]);
        assert!(!code.contains("unsupported"), "{code}");
        assert!(code.contains("0x300000000008"), "{code}");
        crate::lift::atomic_tests::compile_run(
            &format!(
                "#define _GNU_SOURCE\n#include <stdint.h>\n#include <sys/mman.h>\n{code}\nint main(void) {{ void *p = mmap((void *)0x{REGION:x}ULL, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON | MAP_FIXED, -1, 0); if (p == MAP_FAILED) return 2; *(uint64_t *)((char *)p + 8) = 0x1234567880000001ULL; return literal_load() != 0x{expected:x}ULL; }}"
            ),
            &format!("literal_{word:x}"),
        );
    }
}

fn setup(registers: &[(u16, u64)]) -> Setup<'_> {
    Setup {
        seed: 0,
        convention: Convention {
            arguments: &[],
            clobbered: &[],
        },
        registers,
        memory: &[],
        step_limit: 100,
    }
}

fn edge(bits: u8, index: usize) -> u64 {
    let limit = 1i64 << (bits - 1);
    let values = [
        -limit,
        -limit + 1,
        -limit / 2,
        -1,
        0,
        1,
        limit / 2,
        limit - 2,
        limit - 1,
    ];
    values[index % values.len()] as u64 & ((1u64 << bits) - 1)
}

#[derive(Clone, Copy)]
enum TestOperand {
    Second,
    First,
}

fn fill(
    registers: &mut [(u16, u64)],
    number: u16,
    bits: u8,
    full: bool,
    row: usize,
    second: TestOperand,
) {
    let second = matches!(second, TestOperand::Second);
    for half in 0..if full { 2 } else { 1 } {
        let mut value = 0;
        for lane in 0..64 / usize::from(bits) {
            let position = half * (64 / usize::from(bits)) + lane;
            let index = if second {
                row / 9 + position * 3
            } else {
                row % 9 + position
            };
            value |= edge(bits, index) << (lane * usize::from(bits));
        }
        let slot = V0 + 2 * number + half as u16;
        registers
            .iter_mut()
            .find(|(index, _)| *index == slot)
            .expect("vector slot")
            .1 = value;
    }
}

fn product_reference(a: u64, b: u64, bits: u8) -> u64 {
    let mask = (1u64 << bits) - 1;
    let limit = 1i128 << (bits - 1);
    let signed = |value: u64| {
        let value = i128::from(value & mask);
        if value >= limit {
            value - 2 * limit
        } else {
            value
        }
    };
    (0..64 / u32::from(bits)).fold(0, |out, lane| {
        let shift = lane * u32::from(bits);
        let product = 2 * signed(a >> shift) * signed(b >> shift);
        let result = product.div_euclid(1i128 << bits).clamp(-limit, limit - 1);
        out | (result as u64 & mask) << shift
    })
}

#[test]
fn sqdmulh_vectors_match_signed_saturating_products() {
    let mut checked = 0;
    for (bits, full, base) in [
        (16, false, 0x0e60_b400),
        (16, true, 0x4e60_b400),
        (32, false, 0x0ea0_b400),
        (32, true, 0x4ea0_b400),
    ] {
        for (d, n, m) in [
            (0u16, 1u16, 2u16),
            (1, 1, 2),
            (2, 1, 2),
            (0, 1, 1),
            (1, 1, 1),
        ] {
            let word = base | u32::from(m) << 16 | u32::from(n) << 5 | u32::from(d);
            let decoded = super::decode(&word.to_le_bytes(), 0);
            assert!(decoded.1.is_none() && decoded.0.len() == 1, "{word:#010x}");
            assert_eq!(
                decoded.0[0].instruction.opcode,
                yaxpeax_arm::armv8::a64::Opcode::SQDMULH
            );
            let ir = lifted(&[word, RET]);
            assert!(
                !ir.blocks
                    .iter()
                    .flat_map(|block| &block.stmts)
                    .any(|stmt| matches!(&stmt.kind, StmtKind::Unsupported { .. })),
                "{}",
                ir.render()
            );
            for row in 0..if n == m { 9 } else { 81 } {
                let mut registers: Vec<_> = (0..8u16)
                    .chain(V0..V0 + 64)
                    .map(|index| (index, 0x8877_6655_4433_2211 ^ (u64::from(index) << 32)))
                    .collect();
                fill(&mut registers, n, bits, full, row, TestOperand::First);
                if n != m {
                    fill(&mut registers, m, bits, full, row, TestOperand::Second);
                }
                let before = |index| {
                    registers
                        .iter()
                        .find(|(slot, _)| *slot == index)
                        .expect("initial slot")
                        .1
                };
                let low = product_reference(before(V0 + 2 * n), before(V0 + 2 * m), bits);
                let high = if full {
                    product_reference(before(V0 + 2 * n + 1), before(V0 + 2 * m + 1), bits)
                } else {
                    0
                };
                let (after, memory) =
                    eval::state_after(&ir, &setup(&registers)).expect("modeled vector result");
                assert!(memory.is_empty());
                for &(index, initial) in &registers {
                    let expected = if index == V0 + 2 * d {
                        low
                    } else if index == V0 + 2 * d + 1 {
                        high
                    } else {
                        initial
                    };
                    assert_eq!(
                        after.get(&index).copied().unwrap_or(initial),
                        expected,
                        "word {word:#010x}, row {row}, register {index}"
                    );
                }
                checked += 1;
            }
        }
    }
    assert_eq!(checked, 1044);
}

#[test]
fn a_system_register_write_reads_the_register_its_word_names() {
    // msr dit, xzr; msr dit, x16; msr dit, x3
    for (word, expected) in [
        (0xd51b_42bfu32, vlk_ir::ir::Expr::number(0)),
        (0xd51b_42b0, vlk_ir::ir::Expr::reg(16, 64)),
        (0xd51b_42a3, vlk_ir::ir::Expr::reg(3, 64)),
    ] {
        let ir = lifted(&[word, RET]);
        let written: Vec<_> = ir
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .filter_map(|stmt| match &stmt.kind {
                StmtKind::Machine {
                    instruction: vlk_ir::ir::MachineInstruction::ArmSystem { write: true, .. },
                    inputs,
                    ..
                } => Some(inputs.clone()),
                _ => None,
            })
            .collect();
        assert_eq!(written, [vec![expected]], "word {word:#010x}");
    }
}

#[test]
fn sqdmulh_status_accesses_stay_unsupported_after_optimization() {
    const SQDMULH: u32 = 0x4ea2_b420;
    const MRS: u32 = 0xd53b_4420;
    const MSR: u32 = 0xd51b_4420;
    for words in [
        vec![0xd280_0aa0, SQDMULH, MRS, RET],
        vec![MSR, SQDMULH, MRS, RET],
        vec![SQDMULH, 0x1400_0002, 0xd503_201f, MRS, RET],
    ] {
        let mut ir = lifted(&words);
        for optimized in [false, true] {
            if optimized {
                crate::passes::optimize(&mut ir);
            }
            let statements: Vec<_> = ir.blocks.iter().flat_map(|block| &block.stmts).collect();
            assert!(
                statements.iter().any(|stmt| matches!(&stmt.kind,
                StmtKind::Unsupported { text, writes: Some(writes) , .. }
                if text.starts_with("MRS") && writes.contains(&0))),
                "{}",
                ir.render()
            );
            if words.contains(&MSR) {
                assert!(statements.iter().any(|stmt| matches!(&stmt.kind,
                    StmtKind::Unsupported { text, .. } if text.starts_with("MSR"))));
            }
            assert!(statements.iter().any(|stmt| matches!(&stmt.kind,
                StmtKind::Assign { dest, .. } if dest.index == V0)));
            assert_eq!(
                eval::run(&ir, &setup(&[(0, 0x55)])),
                Outcome::Unknown("unsupported instruction")
            );
            assert!(crate::ssa::entry_demands(&ir, &[]).is_none());
            let rendered =
                vlk_render::render::render(&ir, &[], &vlk_render::render::Symbols::default(), &[]);
            assert!(rendered.contains("unsupported: MRS"), "{rendered}");
        }
    }
}

#[test]
fn forms_the_lifter_does_not_model_stay_unsupported() {
    for (name, word, unsupported) in [
        // sqdmulh scalar
        ("sqdmulh h0, h1, h2", 0x5e62_b420, Some("SQDMULH")),
        ("sqdmulh s0, s1, s2", 0x5ea2_b420, Some("SQDMULH")),
        ("sqdmulh v0.4h, v1.4h, v2.h[0]", 0x0f42_c020, None),
        ("sqdmulh v0.4s, v1.4s, v2.s[3]", 0x4fa2_c820, None),
        // urhadd, uhadd, mul and smax on .2d lanes, which have no 64-bit
        // form, and on .4s lanes, which do.
        ("urhadd .2d", 0x6ee2_1420, Some("URHADD")),
        ("uhadd .2d", 0x6ee2_0420, Some("UHADD")),
        ("mul .2d", 0x4ee2_9c20, Some("MUL")),
        ("smax .2d", 0x4ee2_6420, Some("SMAX")),
        ("urhadd .4s", 0x6ea2_1420, None),
        ("uhadd .4s", 0x6ea2_0420, None),
        ("mul .4s", 0x4ea2_9c20, None),
        ("smax .4s", 0x4ea2_6420, None),
    ] {
        let ir = lifted(&[word, RET]);
        let texts: Vec<_> = ir
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .filter_map(|stmt| match &stmt.kind {
                StmtKind::Unsupported { text, .. } => Some(text.as_str()),
                _ => None,
            })
            .collect();
        match unsupported {
            Some(prefix) => {
                assert!(
                    texts.iter().any(|text| text.starts_with(prefix)),
                    "{name}\n{}",
                    ir.render()
                );
                assert_eq!(
                    eval::run(&ir, &setup(&[])),
                    Outcome::Unknown("unsupported instruction"),
                    "{name}"
                );
            }
            None => assert!(texts.is_empty(), "{name}\n{}", ir.render()),
        }
    }
}

#[test]
fn sqdmulh_preserves_a_retained_integer_comparison() {
    for value in [0, 1, u64::MAX] {
        // cmp x0, #0; sqdmulh v0.4s, v1.4s, v2.4s; b.eq true; return 0/1.
        let ir = lifted(&[
            0xf100_001f,
            0x4ea2_b420,
            0x5400_0060,
            0xd280_0000,
            RET,
            0xd280_0020,
            RET,
        ]);
        assert!(
            !ir.blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .any(|stmt| matches!(
                    &stmt.kind,
                    StmtKind::Unsupported { .. } | StmtKind::BrifFlags { .. }
                ))
        );
        let Outcome::Return {
            value: returned, ..
        } = eval::run(&ir, &setup(&[(0, value)]))
        else {
            panic!("modeled comparison");
        };
        assert_eq!(returned, u64::from(value == 0));
    }
}
#[test]
fn scalar_half_immediates_preserve_exact_bits_and_other_registers() {
    let registers: Vec<_> = (0u16..96)
        .map(|index| {
            let value = if index == vlk_arch::arch::stack_pointer(Isa::AArch64) {
                eval::STACK_TOP
            } else {
                eval::hash(0x5eed, u64::from(index))
            };
            (index, value)
        })
        .collect();
    let mut checked = 0;
    for immediate in 0u32..256 {
        let bit = u64::from(immediate >> 6 & 1);
        let expected = u64::from(immediate >> 7) << 15
            | (bit ^ 1) << 14
            | (bit * 3) << 12
            | u64::from(immediate & 63) << 6;
        for destination in [0u16, 1, 31] {
            let word = 0x1ee0_1000 | immediate << 13 | u32::from(destination);
            let ir = lifted(&[word, RET]);
            assert!(
                !ir.blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
                    matches!(
                        &stmt.kind,
                        StmtKind::Unsupported { .. } | StmtKind::Call(_) | StmtKind::Store { .. }
                    )
                }),
                "{word:#010x}: {}",
                ir.render()
            );
            let (after, memory) = eval::state_after(&ir, &setup(&registers))
                .expect("a scalar immediate move has complete integer semantics");
            assert!(memory.is_empty());
            let slot = V0 + 2 * destination;
            for &(index, initial) in &registers {
                let wanted = if index == slot {
                    expected
                } else if index == slot + 1 {
                    0
                } else {
                    initial
                };
                assert_eq!(
                    after.get(&index).copied().unwrap_or(initial),
                    wanted,
                    "{word:#010x}, register {index}"
                );
            }
            checked += 1;
        }
    }
    assert_eq!(checked, 768);
}

#[test]
fn scalar_half_immediate_does_not_enable_other_half_operations() {
    use yaxpeax_arm::armv8::a64::Opcode;

    for (word, opcode) in [
        (0x1ee2_2820u32, Opcode::FADD),
        (0x1ee2_4020, Opcode::FCVT),
        (0x0f03_fe00, Opcode::FMOV),
    ] {
        let (decoded, issue) = super::decode(&word.to_le_bytes(), 0);
        assert!(issue.is_none(), "{word:#010x}: {issue:?}");
        assert_eq!(decoded.len(), 1);
        assert_eq!(decoded[0].instruction.opcode, opcode, "{word:#010x}");
        let mut ir = lifted(&[word, RET]);
        for optimized in [false, true] {
            if optimized {
                crate::passes::optimize(&mut ir);
            }
            assert!(
                ir.blocks
                    .iter()
                    .flat_map(|block| &block.stmts)
                    .any(|stmt| matches!(&stmt.kind, StmtKind::Unsupported { .. })),
                "{word:#010x}, optimized={optimized}: {}",
                ir.render()
            );
            assert!(matches!(eval::run(&ir, &setup(&[])), Outcome::Unknown(_)));
        }
    }
}

fn precise_calls(ir: &mut FunctionIr, changed: &[u16]) {
    let mut registers = vlk_types::types::Registers::default();
    for register in changed {
        registers.insert(*register);
    }
    for stmt in ir.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        if let StmtKind::Call(Call { clobbers, .. }) = &mut stmt.kind {
            *clobbers = Some(registers);
        }
    }
}

#[test]
fn calls_set_the_link_after_reading_their_target() {
    // The call; mov x0, x30; ret
    for (name, call, changed, registers, link, target) in [
        ("bl", 0x9400_0008, Some(&[][..]), &[(30, 0x9876)][..], 4, 32),
        (
            "blr x30",
            0xd63f_03c0,
            Some(&[]),
            &[(30, 0x8765)],
            4,
            0x8765,
        ),
        (
            "blr x0",
            0xd63f_0000,
            Some(&[]),
            &[(0, 0x7654), (30, 0x9999)],
            4,
            0x7654,
        ),
        // A callee that may change x30 leaves it unknown on return.
        (
            "bl, callee changes x30",
            0x9400_0008,
            Some(&[30]),
            &[(30, 0x9876)],
            0,
            32,
        ),
        (
            "bl, callee unknown",
            0x9400_0008,
            None,
            &[(30, 0x9876)],
            0,
            32,
        ),
    ] {
        let mut ir = lifted(&[call, 0xaa1e_03e0, RET]);
        if let Some(changed) = changed {
            precise_calls(&mut ir, changed);
        }
        let clobbers = ir
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .find(|stmt| matches!(&stmt.kind, StmtKind::Call(_)))
            .unwrap()
            .call_clobbers()
            .contains(&30);
        assert_eq!(clobbers, link == 0, "{name}");
        let outcome = eval::run(&ir, &setup(registers));
        let Outcome::Return { value, calls, .. } = &outcome else {
            panic!("{name}: {outcome:?}\n{}", ir.render());
        };
        assert_eq!(*value, link, "{name}");
        let targets: Vec<_> = calls.iter().map(|call| call.target).collect();
        assert_eq!(targets, [Some(target)], "{name}");
    }
}

#[test]
fn branches_and_system_calls_write_no_link_value() {
    for words in [&[0xd61f_03c0][..], &[0xd400_0001, RET][..]] {
        let ir = lifted(words);
        assert!(
            !ir.blocks.iter().flat_map(|block| &block.stmts).any(
                |stmt| matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index == 30)
            )
        );
    }
}

#[test]
fn roundings_and_conversions_round_as_their_names_say() {
    let inputs = [2.5, -2.5, 3.5, -1.2];
    let doubles = |values: [f64; 4]| values.map(f64::to_bits);
    let signed = |values: [i64; 4]| values.map(|value| value as u64);
    // Each reads d1; a rounding is moved to x0 with fmov x0, d0.
    for (name, words, expected) in [
        (
            "frintn",
            &[0x1e64_4020, 0x9e66_0000][..],
            doubles([2.0, -2.0, 4.0, -1.0]),
        ),
        (
            "frinta",
            &[0x1e66_4020, 0x9e66_0000],
            doubles([3.0, -3.0, 4.0, -1.0]),
        ),
        (
            "frintm",
            &[0x1e65_4020, 0x9e66_0000],
            doubles([2.0, -3.0, 3.0, -2.0]),
        ),
        (
            "frintp",
            &[0x1e64_c020, 0x9e66_0000],
            doubles([3.0, -2.0, 4.0, -1.0]),
        ),
        (
            "frintz",
            &[0x1e65_c020, 0x9e66_0000],
            doubles([2.0, -2.0, 3.0, -1.0]),
        ),
        ("fcvtns", &[0x9e60_0020], signed([2, -2, 4, -1])),
        ("fcvtas", &[0x9e64_0020], signed([3, -3, 4, -1])),
        ("fcvtms", &[0x9e70_0020], signed([2, -3, 3, -2])),
        ("fcvtps", &[0x9e68_0020], signed([3, -2, 4, -1])),
        ("fcvtzs", &[0x9e78_0020], signed([2, -2, 3, -1])),
        ("fcvtnu", &[0x9e61_0020], [2, 0, 4, 0]),
        ("fcvtau", &[0x9e65_0020], [3, 0, 4, 0]),
        ("fcvtmu", &[0x9e71_0020], [2, 0, 3, 0]),
        ("fcvtpu", &[0x9e69_0020], [3, 0, 4, 0]),
        ("fcvtzu", &[0x9e79_0020], [2, 0, 3, 0]),
    ] {
        let ir = lifted(&[words, &[RET]].concat());
        for (input, expected) in inputs.into_iter().zip(expected) {
            let outcome = eval::run(&ir, &setup(&[(V0 + 2, f64::to_bits(input))]));
            assert!(
                matches!(outcome, Outcome::Return { value, .. } if value == expected),
                "{name}({input}): {outcome:?}"
            );
        }
    }
    // frintm s0, s1; fmov w0, s0; ret
    let ir = lifted(&[0x1e25_4020, 0x1e26_0000, RET]);
    let outcome = eval::run(&ir, &setup(&[(V0 + 2, u64::from((-1.5f32).to_bits()))]));
    assert!(
        matches!(outcome, Outcome::Return { value, .. } if value == u64::from((-2.0f32).to_bits())),
        "{outcome:?}"
    );
}

#[test]
fn carry_chains_and_conditional_compares_decide_as_the_architecture_does() {
    // adds x2, x0, x1; adcs x3, xzr, xzr; mov x0, x3: the carry out of x0 + x1.
    let carry = [0xab01_0002, 0xba1f_03e3, 0xaa03_03e0, RET];
    // cmp x0, x1; ccmp x2, x3, #0, eq; cset w0, eq: both pairs equal.
    let both = [0xeb01_001f, 0xfa43_0040, 0x1a9f_17e0, RET];
    // cmp x0, x1; ccmn x2, #1, #4, ne; cset w0, eq: x0 == x1 (Z given) or x2 == -1.
    let either = [0xeb01_001f, 0xba41_1844, 0x1a9f_17e0, RET];
    // cmp x0, x1; ccmp x2, x3, #2, eq; cset w0, hs: x0 != x1 (C given) or x2 >= x3.
    let carried = [0xeb01_001f, 0xfa43_0042, 0x1a9f_37e0, RET];
    let max = u64::MAX;
    for (name, words, registers, expected) in [
        ("carry out", &carry[..], [max, 1, 0, 0], 1),
        ("no carry out", &carry[..], [max - 1, 1, 0, 0], 0),
        ("both pairs equal", &both[..], [1, 1, 2, 2], 1),
        ("first pair differs", &both[..], [1, 0, 2, 2], 0),
        ("second pair differs", &both[..], [1, 1, 2, 3], 0),
        ("first pair equal gives Z", &either[..], [3, 3, 5, 0], 1),
        ("x2 + 1 is zero", &either[..], [3, 4, max, 0], 1),
        ("x2 + 1 is not zero", &either[..], [3, 4, 5, 0], 0),
        ("first pair differs gives C", &carried[..], [3, 4, 0, 1], 1),
        ("x2 below x3", &carried[..], [3, 3, 0, 1], 0),
        ("x2 not below x3", &carried[..], [3, 3, 1, 1], 1),
    ] {
        let ir = lifted(words);
        let registers: Vec<(u16, u64)> = (0..4).zip(registers).collect();
        let outcome = eval::run(&ir, &setup(&registers));
        assert!(
            matches!(outcome, Outcome::Return { value, .. } if value == expected),
            "{name}: {outcome:?}\n{}",
            ir.render()
        );
    }
}

#[test]
fn a_subtract_with_carry_after_a_compare_compares_the_whole_pair() {
    use vlk_ir::ir::Cond;
    // cmp x0, x2; sbcs xzr, x1, x3; cset w0, <cond>; ret.
    let conditions = [
        ("lt", 0x1a9f_a7e0, Cond::Lt),
        ("lo", 0x1a9f_27e0, Cond::Cc),
        ("hi", 0x1a9f_97e0, Cond::Hi),
        ("gt", 0x1a9f_d7e0, Cond::Gt),
        ("eq", 0x1a9f_17e0, Cond::Eq),
        ("vs", 0x1a9f_77e0, Cond::Vs),
    ];
    let words: Vec<u64> = [0, 1, 2, i64::MAX as u64, 1 << 63, u64::MAX - 1, u64::MAX].into();
    for (name, cset, cond) in conditions {
        let ir = lifted(&[0xeb02_001f, 0xfa03_003f, cset, RET]);
        for &x0 in &words {
            for &x1 in &words {
                for &x2 in &words {
                    for &x3 in &words {
                        // AddWithCarry(x1, NOT(x3), carry of the compare).
                        let carry = u64::from(x0 >= x2);
                        let wide = u128::from(x1) + u128::from(!x3) + u128::from(carry);
                        let result = wide as u64;
                        let n = (result as i64) < 0;
                        let z = result == 0;
                        let c = wide >> 64 != 0;
                        let v = i128::from(x1 as i64) + i128::from(!x3 as i64) + i128::from(carry)
                            != i128::from(result as i64);
                        let expected = match cond {
                            Cond::Lt => n != v,
                            Cond::Cc => !c,
                            Cond::Hi => c && !z,
                            Cond::Gt => !z && n == v,
                            Cond::Eq => z,
                            _ => v,
                        };
                        if cond == Cond::Lt {
                            let pair = |low: u64, high: u64| {
                                (i128::from(high as i64) << 64) | i128::from(low)
                            };
                            assert_eq!(expected, pair(x0, x1) < pair(x2, x3));
                        }
                        let registers = [(0, x0), (1, x1), (2, x2), (3, x3)];
                        let outcome = eval::run(&ir, &setup(&registers));
                        assert!(
                            matches!(outcome, Outcome::Return { value, .. } if value == u64::from(expected)),
                            "{name} {x0:#x} {x1:#x} {x2:#x} {x3:#x}: {outcome:?}\n{}",
                            ir.render()
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn an_exception_return_ends_its_block_with_nothing_after_it() {
    // eret, eretaa, eretab
    for word in [0xd69f_03e0, 0xd69f_0bff, 0xd69f_0fff] {
        let ir = lifted(&[word, RET]);
        let first = &ir.blocks[0];
        assert!(
            matches!(
                first.stmts.as_slice(),
                [Stmt {
                    kind: StmtKind::ExceptionReturn,
                    ..
                }]
            ),
            "{word:#x}: {:?}",
            first.stmts
        );
        assert!(
            vlk_ir::ir::cfg::Cfg::of(&ir).successors[0].is_empty(),
            "{word:#x}"
        );
    }
}

#[test]
fn a_float_conditional_compare_keeps_the_earlier_condition() {
    // cmp w0, w1; mov w0, w5; fccmp s0, s1, #0, ne; fmov s0, s2;
    // cset w0, gt; ret: gt holds where w0 != w1 and s0 > s1.
    let ir = lifted(&[
        0x6b01_001f,
        0x2a05_03e0,
        0x1e21_1400,
        0x1e20_4040,
        0x1a9f_d7e0,
        RET,
    ]);
    let single = |value: f32| u64::from(value.to_bits());
    for (w0, w1, s0, s1, expected) in [
        (1, 2, 3.0, 2.0, 1),
        (1, 2, 2.0, 3.0, 0),
        // The immediate gives n == v and z clear, so gt holds.
        (2, 2, 2.0, 3.0, 1),
    ] {
        let registers = [
            (0, w0),
            (1, w1),
            (5, 9),
            (V0, single(s0)),
            (V0 + 2, single(s1)),
            (V0 + 4, single(1.0)),
        ];
        let outcome = eval::run(&ir, &setup(&registers));
        assert!(
            matches!(outcome, Outcome::Return { value, .. } if value == expected),
            "{w0} {w1} {s0} {s1}: {outcome:?}\n{}",
            ir.render()
        );
    }
}
