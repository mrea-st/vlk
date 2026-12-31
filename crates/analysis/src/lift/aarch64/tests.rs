use rustc_hash::FxHashSet;
use vlk_arch::arch::RegisterIndex;

#[test]
fn vectors_of_one_64_bit_lane_decode_only_where_the_manual_allows_them() {
    // add, sqadd, cmeq and fadd on .1d vectors are reserved.
    for word in [0x0ee2_8420u32, 0x0ee2_0c20, 0x2ee2_8c20, 0x0e62_d420] {
        let (decoded, _) = super::decode(&word.to_le_bytes(), 0x1000);
        assert!(decoded.is_empty(), "{word:#010x}");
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
    let (decoded, _) = super::decode(&0xbea7_1701u32.to_le_bytes(), 0x1000);
    assert!(decoded.is_empty());
}

use vlk_arch::arch::aarch64::V0;
use vlk_base::target::Isa;
use vlk_eval::eval::{self, Outcome, Setup};
use vlk_ir::ir::{Call, FunctionIr, Stmt, StmtKind};
use vlk_loader::loader::Image;

const RET: u32 = 0xd65f_03c0;

fn lifted(words: &[u32]) -> FunctionIr {
    let code: Vec<_> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
    let size = code.len() as u64;
    let program = vlk_program::program::Program::new(Image::from_code(Isa::AArch64, 0, code));
    let mut ir = FunctionIr::single_block(Isa::AArch64, Vec::new());
    *ir.code.blocks = crate::analysis::lifts::lift(&program, 0, size, &FxHashSet::default())
        .expect("decoded lift");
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
    *ir.code.blocks =
        crate::analysis::lifts::lift(&program, 0, 12, &FxHashSet::default()).expect("decoded lift");
    ir
}

fn calls(ir: &FunctionIr) -> usize {
    ir.code
        .blocks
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
fn the_code_go_zeroes_a_block_with_runs_in_the_caller_from_where_it_enters() {
    // mov x20, x0; bl to the second `stp xzr, xzr, [x20], #16` of three; ret
    let clear = 0xa881_7e9f;
    let code: Vec<u8> = [0xaa00_03f4, 0x9400_0003, RET, clear, clear, clear, RET]
        .iter()
        .flat_map(|word: &u32| word.to_le_bytes())
        .collect();
    for (name, called) in [("runtime.duffzero", 0), ("runtime.other", 1)] {
        let mut image = Image::from_code(Isa::AArch64, 0x1000, code.clone());
        image.go = true;
        for (addr, size, name) in [(0x1000, 12, "main.clear"), (0x100c, 16, name)] {
            vlk_loader::loader::upsert(
                &mut image.functions,
                addr,
                Some(name.into()),
                Some(size),
                vlk_loader::loader::NameSource::Pclntab,
            );
        }
        let program = vlk_program::program::Program::new(image);
        let mut ir = FunctionIr::single_block(Isa::AArch64, Vec::new());
        *ir.code.blocks = crate::analysis::lifts::lift(&program, 0x1000, 12, &FxHashSet::default())
            .expect("decoded lift");
        assert_eq!(calls(&ir), called, "{}", ir.render());
        let stores = ir.code.blocks.iter().flat_map(|block| &block.stmts);
        let bytes: u64 = stores
            .filter_map(|stmt| match &stmt.kind {
                StmtKind::Store { width, .. } => Some(u64::from(*width)),
                _ => None,
            })
            .sum();
        assert_eq!(bytes, if called == 0 { 32 } else { 0 }, "{}", ir.render());
    }
}

#[test]
fn a_sequence_that_moves_the_stack_pointer_moves_its_callers() {
    // sub sp, sp, #16; cmp x0, #0; ret
    let ir = calling_a_sequence(None, &[0xd100_43ff, 0xf100_001f, RET]);
    assert_eq!(calls(&ir), 0, "{}", ir.render());
    let sp = vlk_arch::arch::stack_pointer(Isa::AArch64);
    assert!(
        ir.code.blocks[0]
            .stmts
            .iter()
            .any(|stmt| matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index == sp)),
        "{}",
        ir.render()
    );
}

#[test]
fn the_lists_of_opcodes_cover_what_lifting_does() {
    let image = Image::from_code(Isa::AArch64, 0, RET.to_le_bytes().to_vec());
    let program = vlk_program::program::Program::new(image);
    let mut lifter = super::Lifter::new(&program, 0);
    let mut missing = std::collections::BTreeSet::new();
    // A prime, so that every field of the encodings varies.
    for word in (0..=u32::MAX).step_by(16_411) {
        let instruction = super::decode_word(word.to_le_bytes());
        let opcode = instruction.opcode;
        lifter.out = Default::default();
        let Some(ended) = super::lift_instruction(&mut lifter, &instruction, 0) else {
            continue;
        };
        let flags = &lifter.out.flags;
        let called = lifter
            .out
            .stmts
            .iter()
            .any(|stmt| matches!(&stmt.kind, StmtKind::Call(_)));
        let leaves = super::leaves(opcode);
        if flags.written && !leaves && !super::sets_flags(&instruction) {
            missing.insert(format!("{opcode:?} sets flags"));
        }
        if flags.wanted.get() != 0 && !super::uses_flags(&instruction) {
            missing.insert(format!("{opcode:?} reads flags"));
        }
        if (ended || called) && !leaves {
            missing.insert(format!("{opcode:?} leaves"));
        }
    }
    assert!(missing.is_empty(), "{missing:?}");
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
        *ir.code.blocks =
            crate::analysis::lifts::lift(&program, REGION, 8, &Default::default()).unwrap();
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

fn setup(registers: &[(RegisterIndex, u64)]) -> Setup<'_> {
    Setup {
        registers,
        step_limit: 100,
        ..Default::default()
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
    registers: &mut [(RegisterIndex, u64)],
    number: RegisterIndex,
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
        let slot = V0 + 2 * number + half as RegisterIndex;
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
        for (d, n, m) in [(0, 1, 2), (1, 1, 2), (2, 1, 2), (0, 1, 1), (1, 1, 1)] {
            let word: u32 = base | m << 16 | n << 5 | d;
            let decoded = super::decode(&word.to_le_bytes(), 0);
            assert!(decoded.1.is_none() && decoded.0.len() == 1, "{word:#010x}");
            assert_eq!(
                decoded.0[0].instruction.opcode,
                yaxpeax_arm::armv8::a64::Opcode::SQDMULH
            );
            let ir = lifted(&[word, RET]);
            assert!(
                !ir.code
                    .blocks
                    .iter()
                    .flat_map(|block| &block.stmts)
                    .any(|stmt| matches!(&stmt.kind, StmtKind::Unsupported { .. })),
                "{}",
                ir.render()
            );
            for row in 0..if n == m { 9 } else { 81 } {
                let mut registers: Vec<_> = (0..8)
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
            .code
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
fn a_write_of_a_state_field_is_named_and_keeps_the_flags() {
    // cmp w0, #0; msr pan, #1 or msr daifset, #2; cset w0, eq; ret
    for (word, name) in [(0xd500_419fu32, "pan"), (0xd503_42df, "daifset")] {
        let ir = lifted(&[0x7100_001f, word, 0x1a9f_17e0, RET]);
        let fields: Vec<_> = ir.code.blocks[0]
            .stmts
            .iter()
            .filter_map(|stmt| match stmt.kind {
                StmtKind::Machine {
                    instruction: vlk_ir::ir::MachineInstruction::ArmState { field, .. },
                    ..
                } => vlk_ir::ir::arm_state_field(field),
                _ => None,
            })
            .collect();
        assert_eq!(fields, [name]);
        for (input, expected) in [(0, 1), (7, 0)] {
            let nothing = |_: vlk_ir::ir::MachineInstruction, _: &[u64]| Ok(Vec::new());
            match eval::run_with_machine(&ir, &setup(&[(0, input)]), &nothing) {
                Outcome::Return { value, .. } => assert_eq!(value, expected),
                other => panic!("{other:?}\n{}", ir.render()),
            }
        }
    }
}

#[test]
fn a_read_of_a_random_number_sets_the_flags() {
    use vlk_ir::ir::MachineInstruction;
    // cmp w1, #0; mrs x8, rndr or rndrrs; cset w0, ne, cs, mi or vs; ret
    for (read, register) in [(0xd53b_2408u32, 0x5920), (0xd53b_2428, 0x5921)] {
        for (set, succeeds, fails) in [
            (0x1a9f_07e0u32, 1, 0),
            (0x1a9f_37e0, 0, 0),
            (0x1a9f_57e0, 0, 0),
            (0x1a9f_77e0, 0, 0),
        ] {
            let ir = lifted(&[0x7100_003f, read, set, RET]);
            for (outputs, expected) in [([5, 0], succeeds), ([0, 1], fails)] {
                let source = |instruction: MachineInstruction, _: &[u64]| {
                    let write = false;
                    assert_eq!(
                        instruction,
                        MachineInstruction::ArmSystem { register, write }
                    );
                    Ok(outputs.to_vec())
                };
                match eval::run_with_machine(&ir, &setup(&[(1, 0)]), &source) {
                    Outcome::Return { value, .. } => assert_eq!(value, expected, "{set:#x}"),
                    other => panic!("{other:?}\n{}", ir.render()),
                }
            }
        }
    }
}

/// The code decides the flags, the register the rest.
#[test]
fn the_flags_register_reads_as_what_set_the_flags() {
    use vlk_ir::ir::MachineInstruction;
    let read = MachineInstruction::ArmSystem {
        register: 0x5a10,
        write: false,
    };
    let write = MachineInstruction::ArmSystem {
        register: 0x5a10,
        write: true,
    };
    for (words, expected) in [
        // cmp x1, #0; mrs x0, nzcv; ret
        (vec![0xf100_003fu32, 0xd53b_4200, RET], 0x6000_0000),
        // msr nzcv, x1; mrs x0, nzcv; ret
        (vec![0xd51b_4201, 0xd53b_4200, RET], 0),
        // msr nzcv, x2; mrs x0, nzcv; ret
        (vec![0xd51b_4202, 0xd53b_4200, RET], 0x9000_0000),
        // msr nzcv, x2; cset x0, vs; ret
        (vec![0xd51b_4202, 0x9a9f_77e0, RET], 1),
        // msr nzcv, x2; cset x0, hs; ret
        (vec![0xd51b_4202, 0x9a9f_37e0, RET], 0),
        // mrs x0, nzcv; ret
        (vec![0xd53b_4200, RET], 0xa000_0000),
    ] {
        let ir = lifted(&words);
        let source = |instruction: MachineInstruction, _: &[u64]| {
            if instruction == read {
                Ok(vec![0xa000_0000])
            } else {
                assert_eq!(instruction, write);
                Ok(Vec::new())
            }
        };
        let registers = [(1, 0), (2, 0x9000_0000)];
        match eval::run_with_machine(&ir, &setup(&registers), &source) {
            Outcome::Return { value, .. } => assert_eq!(value, expected, "{words:x?}"),
            other => panic!("{other:?}\n{}", ir.render()),
        }
    }
}

#[test]
fn a_read_of_the_float_status_is_lifted_before_computations_that_set_it() {
    for (words, lifted_whole) in [
        // mrs x0, fpsr; msr fpsr, xzr; ret
        (vec![0xd53b_4420u32, 0xd51b_443f, RET], true),
        // mrs x0, fpsr; fadd d0, d0, d1; ret
        (vec![0xd53b_4420, 0x1e61_2800, RET], true),
        // ldr d0, [x1]; mrs x0, fpsr; ret
        (vec![0xfd40_0020, 0xd53b_4420, RET], true),
        // fadd d0, d0, d1; mrs x0, fpsr; ret
        (vec![0x1e61_2800, 0xd53b_4420, RET], false),
        // fadd d0, d0, d1; msr fpsr, xzr; mrs x0, fpsr; ret
        (vec![0x1e61_2800, 0xd51b_443f, 0xd53b_4420, RET], true),
        // sqadd v0.8b, v0.8b, v1.8b; mrs x0, fpsr; ret
        (vec![0x0e21_0c00, 0xd53b_4420, RET], false),
    ] {
        let ir = lifted(&words);
        let noted = ir
            .code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| matches!(&stmt.kind, StmtKind::Unsupported { .. }));
        assert_eq!(!noted, lifted_whole, "{words:x?}\n{}", ir.render());
    }
}

#[test]
fn a_check_of_features_changes_the_register_it_names() {
    use vlk_ir::ir::MachineInstruction;
    // mov x16, #1; chkfeat x16; mov x0, x16; ret
    let mut ir = lifted(&[0xd280_0030, 0xd503_251f, 0xaa10_03e0, RET]);
    crate::passes::optimize(&mut ir);
    for left in [0, 1] {
        let source = |instruction: MachineInstruction, inputs: &[u64]| {
            assert_eq!(instruction, MachineInstruction::ArmHint { number: 40 });
            assert_eq!(inputs, [1]);
            Ok(vec![left])
        };
        match eval::run_with_machine(&ir, &setup(&[]), &source) {
            Outcome::Return { value, .. } => assert_eq!(value, left),
            other => panic!("{other:?}\n{}", ir.render()),
        }
    }
}

#[test]
fn hints_that_wait_or_signal_stay_and_others_leave_nothing() {
    // yield; wfe; wfi; sev; sevl; esb; csdb, then nop; bti c; dgh
    for (word, text) in [
        (0xd503_203fu32, Some("\"yield\"")),
        (0xd503_205f, Some("\"wfe\"")),
        (0xd503_207f, Some("\"wfi\"")),
        (0xd503_209f, Some("\"sev\"")),
        (0xd503_20bf, Some("\"sevl\"")),
        (0xd503_221f, Some("\"hint #16\"")),
        (0xd503_229f, Some("\"hint #20\"")),
        (0xd503_201f, None),
        (0xd503_245f, None),
        (0xd503_20df, None),
    ] {
        let ir = lifted(&[word, RET]);
        let rendered =
            vlk_render::render::render(&ir, &[], &vlk_render::render::Symbols::default(), &[]);
        match text {
            Some(text) => assert!(rendered.contains(text), "{word:#010x}\n{rendered}"),
            None => assert!(!rendered.contains("__asm__"), "{word:#010x}\n{rendered}"),
        }
    }
}

#[test]
fn a_call_of_the_host_gives_its_result() {
    use vlk_ir::ir::MachineInstruction;
    // mov x0, #5; hlt #0xf000; add x0, x0, x1; ret
    let ir = lifted(&[0xd280_00a0, 0xd45e_0000, 0x8b01_0000, RET]);
    let source = |instruction: MachineInstruction, inputs: &[u64]| {
        assert_eq!(instruction, MachineInstruction::ArmSemihost { wide: true });
        assert_eq!(inputs, [5, 0x1000]);
        Ok(vec![7, 0x2000])
    };
    match eval::run_with_machine(&ir, &setup(&[(1, 0x1000)]), &source) {
        Outcome::Return { value, .. } => assert_eq!(value, 0x2007),
        other => panic!("{other:?}\n{}", ir.render()),
    }
}

/// What `words` leave in x0 in an image of the byte order, given two doublewords at
/// 0x1000 and room at 0x2000.
fn over_memory(words: &[u32], order: object::Endianness) -> u64 {
    let code: Vec<_> = words
        .iter()
        .chain(&[RET])
        .flat_map(|word| word.to_le_bytes())
        .collect();
    let size = code.len() as u64;
    let mut image = Image::from_code(Isa::AArch64, 0, code);
    image.set_byte_order(order);
    let program = vlk_program::program::Program::new(image);
    let mut ir = FunctionIr::single_block(Isa::AArch64, Vec::new());
    ir.big_endian = order == object::Endianness::Big;
    *ir.code.blocks = crate::analysis::lifts::lift(&program, 0, size, &FxHashSet::default())
        .expect("decoded lift");
    let registers = [(0, 0x1000), (1, 0x2000)];
    let setup = Setup {
        memory: &[(0x1000, FIRST), (0x1008, SECOND)],
        ..setup(&registers)
    };
    match eval::run(&ir, &setup) {
        Outcome::Return { value, .. } => value,
        other => panic!("{other:?}\n{}", ir.render()),
    }
}

const FIRST: u64 = 0x0011_2233_4455_6677;
const SECOND: u64 = 0x8899_aabb_ccdd_eeff;

#[test]
fn vectors_in_memory_follow_the_byte_order() {
    use object::Endianness::{Big, Little};
    const LOAD: u32 = 0x3dc0_0000;
    const STORE: u32 = 0x3d80_0020;
    const RELOAD: u32 = 0xf940_0020;
    let (low_word, high_word) = (|value: u64| value & 0xffff_ffff, |value: u64| value >> 32);
    for (words, little, big) in [
        // ldr q0, [x0]; umov x0, v0.d[0]
        (vec![LOAD, 0x4e08_3c00], FIRST, SECOND),
        // ldp q1, q0, [x0, #-16]; umov x0, v0.d[1]
        (vec![0xad7f_8001, 0x4e18_3c00], SECOND, FIRST),
        // ld1 {v0.4s}, [x0]; umov w0, v0.s[0], or v0.s[3]
        (
            vec![0x4c40_7800, 0x0e04_3c00],
            low_word(FIRST),
            high_word(FIRST),
        ),
        (
            vec![0x4c40_7800, 0x0e1c_3c00],
            high_word(SECOND),
            low_word(SECOND),
        ),
        // ld1 {v0.2d}, [x0]; umov x0, v0.d[0]
        (vec![0x4c40_7c00, 0x4e08_3c00], FIRST, FIRST),
        // ldr q0, [x0], then str q0, st1 {v0.2d} or st1 {v0.4s}, [x1]; ldr x0, [x1]
        (vec![LOAD, STORE, RELOAD], FIRST, FIRST),
        (vec![LOAD, 0x4c00_7c20, RELOAD], FIRST, SECOND),
        (
            vec![LOAD, 0x4c00_7820, RELOAD],
            FIRST,
            SECOND.rotate_left(32),
        ),
        // casp x2, x3, x4, x5, [x0]; mov x0, x2
        (vec![0x4822_7c04, 0xaa02_03e0], FIRST, FIRST),
    ] {
        assert_eq!(over_memory(&words, Little), little, "{words:x?}");
        assert_eq!(over_memory(&words, Big), big, "{words:x?}");
    }
}

#[test]
fn a_wide_comparison_joins_its_halves_in_the_byte_order() {
    use vlk_ir::ir::{AtomicOp, Expr, MachineInstruction, Ordering, RegRef};
    for big_endian in [false, true] {
        let mut ir = FunctionIr::single_block(
            Isa::AArch64,
            vec![
                Stmt::machine(
                    MachineInstruction::Atomic {
                        op: AtomicOp::CompareExchange,
                        width: 16,
                        ordering: Ordering::SeqCst,
                    },
                    [0x10_0000, 0x1111, 0x2222, 0x3333, 0x4444]
                        .map(Expr::number)
                        .to_vec(),
                    [2, 3].map(|index| RegRef::new(index, 64)).to_vec(),
                ),
                Stmt::ret(Expr::reg(2, 64)),
            ],
        );
        ir.big_endian = big_endian;
        let rendered =
            vlk_render::render::render(&ir, &[], &vlk_render::render::Symbols::default(), &[]);
        let place = |number: u64| {
            rendered
                .find(&format!("{number:#x}"))
                .or_else(|| rendered.find(&number.to_string()))
                .expect("the operand")
        };
        // The low half is written first.
        assert_eq!(place(0x4444) < place(0x2222), big_endian, "{rendered}");
        assert_eq!(place(0x3333) < place(0x1111), big_endian, "{rendered}");
    }
}

#[test]
fn code_goes_on_past_a_word_that_does_not_decode() {
    // cmp w0, #0; usdot v0.4s, v1.16b, v2.16b; cset w0, eq; ret
    let ir = lifted(&[0x7100_001f, 0x4e82_9c20, 0x1a9f_17e0, RET]);
    let stmts: Vec<_> = ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .collect();
    let unknown = stmts.iter().position(|stmt| {
        matches!(&stmt.kind, StmtKind::Unsupported { text, writes: None, .. }
            if text == "undecodable instruction at 0x4")
    });
    let returned = stmts
        .iter()
        .position(|stmt| matches!(&stmt.kind, StmtKind::Ret { .. }));
    assert!(unknown.is_some() && unknown < returned, "{}", ir.render());
    // The word may have changed the flags.
    assert!(
        stmts.iter().any(|stmt| matches!(&stmt.kind,
            StmtKind::Unsupported { text, .. } if text.starts_with("conditional select"))),
        "{}",
        ir.render()
    );
}

#[test]
fn reserved_encodings_beside_those_of_instructions_do_not_decode() {
    for (word, neighbour) in [
        // and w0, w1, w2, lsl #40, or #8
        (0x0a02_a020u32, 0x0a02_2020u32),
        // add x0, x1, w2, uxtw #5, or #4
        (0x8b22_5420, 0x8b22_5020),
        // movz w0, #1, lsl #32, or #16
        (0x52c0_0020, 0x52a0_0020),
        // ldr q0, [x1, w2, uxtb], or uxtw
        (0x3ce2_0820, 0x3ce2_4820),
        // mla v0.2d, v1.2d, v2.2d, or .4s
        (0x4ee2_9420, 0x4ea2_9420),
        // sabd v0.2d, v1.2d, v2.2d, or .4s
        (0x4ee2_7420, 0x4ea2_7420),
        // ld2 {v0.1d, v1.1d}, [x0], or .2d
        (0x0c40_8c00, 0x4c40_8c00),
        // sshll v0.2d from 64-bit lanes, or v0.2d, v1.2s, #0
        (0x0f40_a420, 0x0f20_a420),
        // scvtf s0, w1, #33, or #32
        (0x1e02_7c20, 0x1e02_8020),
    ] {
        assert!(
            super::decode(&word.to_le_bytes(), 0).0.is_empty(),
            "{word:#010x}"
        );
        assert_eq!(
            super::decode(&neighbour.to_le_bytes(), 0).0.len(),
            1,
            "{neighbour:#010x}"
        );
    }
}

#[test]
fn a_consistent_conditional_branch_goes_where_a_plain_one_does() {
    // cmp x0, #0; bc.eq 1f; mov x0, #1; ret; 1: mov x0, #2; ret
    let ir = lifted(&[0xf100_001f, 0x5400_0070, 0xd280_0020, RET, 0xd280_0040, RET]);
    for (value, expected) in [(0, 2), (5, 1)] {
        match eval::run(&ir, &setup(&[(0, value)])) {
            Outcome::Return { value, .. } => assert_eq!(value, expected),
            other => panic!("{other:?}\n{}", ir.render()),
        }
    }
}

#[test]
fn a_status_read_after_sqdmulh_stays_unsupported_after_optimization() {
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
            let statements: Vec<_> = ir
                .code
                .blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .collect();
            assert!(
                statements.iter().any(|stmt| matches!(&stmt.kind,
                StmtKind::Unsupported { text, writes: Some(writes) , .. }
                if text.starts_with("MRS") && writes.contains(&0))),
                "{}",
                ir.render()
            );
            if words.contains(&MSR) {
                assert!(
                    statements
                        .iter()
                        .any(|stmt| matches!(&stmt.kind, StmtKind::Machine { .. }))
                );
            }
            assert!(statements.iter().any(|stmt| matches!(&stmt.kind,
                StmtKind::Assign { dest, .. } if dest.index == V0)));
            assert_eq!(
                eval::run_with_machine(&ir, &setup(&[(0, 0x55)]), &|_, _| Ok(Vec::new())),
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
fn arrangements_the_manual_reserves_stay_unsupported() {
    for (name, word, reserved) in [
        // pmul has no form of 16-bit lanes.
        ("pmul .4h", 0x2e62_9c20, true),
        ("sqdmulh h0, h1, h2", 0x5e62_b420, false),
        ("sqdmulh s0, s1, s2", 0x5ea2_b420, false),
        ("sqdmulh v0.4h, v1.4h, v2.h[0]", 0x0f42_c020, false),
        ("sqdmulh v0.4s, v1.4s, v2.s[3]", 0x4fa2_c820, false),
        // urhadd, uhadd, mul and smax on .2d lanes, which have no 64-bit
        // form, and on .4s lanes, which do.
        ("urhadd .2d", 0x6ee2_1420, true),
        ("uhadd .2d", 0x6ee2_0420, true),
        ("mul .2d", 0x4ee2_9c20, true),
        ("smax .2d", 0x4ee2_6420, true),
        ("urhadd .4s", 0x6ea2_1420, false),
        ("uhadd .4s", 0x6ea2_0420, false),
        ("mul .4s", 0x4ea2_9c20, false),
        ("smax .4s", 0x4ea2_6420, false),
    ] {
        let ir = lifted(&[word, RET]);
        let texts: Vec<_> = ir
            .code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .filter_map(|stmt| match &stmt.kind {
                StmtKind::Unsupported { text, .. } => Some(text.as_str()),
                _ => None,
            })
            .collect();
        if reserved {
            assert!(
                texts
                    .iter()
                    .any(|text| text.starts_with("undecodable instruction")),
                "{name}\n{}",
                ir.render()
            );
            assert_eq!(
                eval::run(&ir, &setup(&[])),
                Outcome::Unknown("unsupported instruction"),
                "{name}"
            );
        } else {
            assert!(texts.is_empty(), "{name}\n{}", ir.render());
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
            !ir.code
                .blocks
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
    let registers: Vec<_> = (0..96)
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
        for destination in [0, 1, 31] {
            let word = 0x1ee0_1000 | immediate << 13 | destination;
            let ir = lifted(&[word, RET]);
            assert!(
                !ir.code
                    .blocks
                    .iter()
                    .flat_map(|block| &block.stmts)
                    .any(|stmt| {
                        matches!(
                            &stmt.kind,
                            StmtKind::Unsupported { .. }
                                | StmtKind::Call(_)
                                | StmtKind::Store { .. }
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

fn precise_calls(ir: &mut FunctionIr, changed: &[RegisterIndex]) {
    let mut registers = vlk_types::types::Registers::default();
    for register in changed {
        registers.insert(*register);
    }
    for stmt in ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        if let Some(Call { clobbers, .. }) = stmt.call_mut() {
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
            .code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .find(|stmt| matches!(&stmt.kind, StmtKind::Call(_)))
            .unwrap()
            .call_clobbers()
            .contains(30);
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
            !ir.code.blocks.iter().flat_map(|block| &block.stmts).any(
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
        let registers: Vec<(RegisterIndex, u64)> = (0..4).zip(registers).collect();
        let outcome = eval::run(&ir, &setup(&registers));
        assert!(
            matches!(outcome, Outcome::Return { value, .. } if value == expected),
            "{name}: {outcome:?}\n{}",
            ir.render()
        );
    }
}

#[test]
fn a_compared_operand_kept_past_a_write_keeps_the_bits_its_shift_moved_up() {
    // cmp x0, w1, uxth #3; mov w1, #0; cset w0, lt
    let ir = lifted(&[0xeb21_2c1f, 0x5280_0001, 0x1a9f_a7e0, RET]);
    let outcome = eval::run(&ir, &setup(&[(0, 5), (1, 0x2000)]));
    assert!(
        matches!(outcome, Outcome::Return { value: 1, .. }),
        "{outcome:?}\n{}",
        ir.render()
    );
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
        let first = &ir.code.blocks[0];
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

#[test]
fn a_branch_to_itself_in_an_object_leaves_only_where_the_linker_fills_it() {
    for (filled, target, leaves) in [
        (false, None, false),
        (true, None, true),
        // A function whose jump to its own start has a relocation.
        (true, Some(0), false),
    ] {
        let mut image = Image::from_code(Isa::AArch64, 0, 0x1400_0000u32.to_le_bytes().to_vec());
        image.relocatable = true;
        if filled {
            image.relocated.fields.insert(0);
        }
        image.relocations.extend(target.map(|target| (0, target)));
        let program = vlk_program::program::Program::new(image);
        let blocks =
            crate::analysis::lifts::lift(&program, 0, 4, &FxHashSet::default()).expect("a lift");
        let last = blocks[0].stmts.last().map(|stmt| &stmt.kind);
        if leaves {
            assert!(matches!(last, Some(StmtKind::Ret { .. })), "{last:?}");
        } else {
            assert_eq!(last, Some(&StmtKind::Br { target: 0 }));
        }
    }
}

#[test]
fn a_vector_load_reads_each_doubleword_once() {
    use object::Endianness::{Big, Little};
    for order in [Little, Big] {
        // ld1 {v0.4s}, [x0]; ret
        let code = [0x4c40_7800, RET].map(u32::to_le_bytes).concat();
        let mut image = Image::from_code(Isa::AArch64, 0, code);
        image.set_byte_order(order);
        let program = vlk_program::program::Program::new(image);
        let mut ir = FunctionIr::single_block(Isa::AArch64, Vec::new());
        *ir.code.blocks =
            crate::analysis::lifts::lift(&program, 0, 8, &FxHashSet::default()).expect("lift");
        let text = ir.render();
        assert_eq!(text.matches("load").count(), 2, "{order:?}\n{text}");
    }
}

#[test]
fn only_a_whole_authentication_check_loses_its_trap() {
    const AUTIBSP: u32 = 0xd503_23ff;
    const DOUBLED: u32 = 0xca1e_07d0; // eor x16, x30, x30, lsl #1
    const TEST: u32 = 0xb6f0_0050; // tbz x16, #62, #8
    const EQUAL: u32 = 0x5400_0040; // b.eq #8
    const AUTIA: u32 = 0xdac1_1030; // autia x16, x1
    const AUTDA: u32 = 0xdac1_1830; // autda x16, x1
    const COPY: u32 = 0xaa10_03f1; // mov x17, x16
    const XPACI: u32 = 0xdac1_43f1; // xpaci x17
    const XPACD: u32 = 0xdac1_47f1; // xpacd x17
    const COMPARE: u32 = 0xeb11_021f; // cmp x16, x17
    let trap = |immediate: u32| 0xd420_0000 | immediate << 5;
    let traps = |code: &[u32]| {
        let blocks = lifted(&[code, &[RET]].concat()).code.blocks;
        let cfg = vlk_ir::ir::cfg::Cfg::normal(&blocks);
        blocks
            .iter()
            .filter(|block| cfg.reaches(block.start))
            .flat_map(|block| &block.stmts)
            .any(|stmt| matches!(stmt.kind, StmtKind::Trap { .. }))
    };
    for check in [
        &[AUTIBSP, DOUBLED, TEST, trap(0xc471)][..],
        &[DOUBLED, TEST, trap(0xc471)],
        &[AUTIBSP, 0xb6f0_005e, trap(0xc471)], // tbz x30, #62, #8
        &[AUTIA, COPY, XPACI, COMPARE, EQUAL, trap(0xc470)],
        &[AUTDA, COPY, XPACD, COMPARE, EQUAL, trap(0xc472)],
        // autdza x16
        &[0xdac1_3bf0, COPY, XPACD, COMPARE, EQUAL, trap(0xc472)],
    ] {
        assert!(!traps(check), "{check:x?}");
    }
    for other in [
        &[AUTIBSP, DOUBLED, TEST, trap(1)][..],
        &[AUTIBSP, DOUBLED, 0xb6e8_0050, trap(0xc471)], // tbz x16, #61, #8
        &[AUTIBSP, 0xca1d_07b0, TEST, trap(0xc471)],    // eor x16, x29, x29, lsl #1
        &[COPY, XPACI, COMPARE, EQUAL, trap(0xc470)],
        &[AUTIA, COPY, XPACI, COMPARE, EQUAL, trap(0xc472)],
        &[AUTDA, COPY, XPACI, COMPARE, EQUAL, trap(0xc472)],
        &[AUTIA, COPY, XPACI, COMPARE, 0x5400_0041, trap(0xc470)], // b.ne #8
    ] {
        assert!(traps(other), "{other:x?}");
    }
}

#[test]
fn maintenance_and_unprivileged_accesses_keep_their_instructions() {
    use vlk_ir::ir::MachineInstruction::{ArmBarrier, ArmMaintenance, ArmUnprivileged};
    let maintained = |op1, crn, crm, op2| ArmMaintenance { op1, crn, crm, op2 };
    let access = |width, write| ArmUnprivileged { width, write };
    for (word, expected, inputs) in [
        (0xd50b_7b20, maintained(3, 7, 11, 1), 1), // dc cvau, x0
        (0xd508_711f, maintained(0, 7, 1, 0), 0),  // ic ialluis
        (0xd508_8363, maintained(0, 8, 3, 3), 1),  // tlbi vaae1is, x3
        (0xd503_30ff, ArmBarrier { kind: 3, option: 0 }, 0), // sb
        (0xf840_8820, access(8, false), 1),        // ldtr x0, [x1, #8]
        (0x789f_e820, access(2, false), 1),        // ldtrsh x0, [x1, #-2]
        (0x7800_0820, access(2, true), 2),         // sttrh w0, [x1]
    ] {
        let ir = lifted(&[word, RET]);
        let found = ir.code.blocks[0]
            .stmts
            .iter()
            .find_map(|stmt| match &stmt.kind {
                StmtKind::Machine {
                    instruction,
                    inputs,
                    ..
                } => Some((*instruction, inputs.len())),
                _ => None,
            });
        assert_eq!(found, Some((expected, inputs)), "{}", ir.render());
    }
    // dc gva, x0 writes tags.
    let ir = lifted(&[0xd50b_7460, RET]);
    assert!(ir.render().contains("unsupported"), "{}", ir.render());
    let ir = lifted(&[0x789f_e820, RET]);
    let loaded = eval::run(
        &ir,
        &Setup {
            memory: &[(0x5000, 0x8001)],
            ..setup(&[(1, 0x5002)])
        },
    );
    assert!(
        matches!(
            loaded,
            Outcome::Return {
                value: 0xffff_ffff_ffff_8001,
                ..
            }
        ),
        "{loaded:?}"
    );
}
