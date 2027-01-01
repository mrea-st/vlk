use rustc_hash::FxHashSet;
use vlk_arch::arch::RegisterIndex;

use crate::analysis::lifts::lift;
use vlk_base::target::Isa;
use vlk_eval::eval;
use vlk_ir::ir::{Block, FunctionIr, StmtKind};
use vlk_loader::loader::{Function, Image};

fn image(isa: Isa, code: Vec<u8>, functions: &[(u64, u64)]) -> Image {
    let mut image = Image::from_code(isa, 0, code);
    for (addr, size) in functions {
        image.functions.insert(
            *addr,
            Function {
                addr: *addr,
                size: Some(*size),
                size_estimated: false,
                name: None,
                aliases: Vec::new(),
                library: None,
                sources: Vec::new(),
            },
        );
    }
    image
}

fn lifted(program: &vlk_program::program::Program) -> Vec<Block> {
    let size = program.image().functions[&0].size.expect("sized");
    lift(program, 0, size, &FxHashSet::default()).expect("lifts")
}

fn calls(blocks: &[Block]) -> Vec<Option<u64>> {
    blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Call(call) => Some(call.target),
            _ => None,
        })
        .collect()
}

fn returns(isa: Isa, blocks: Vec<Block>, registers: &[(RegisterIndex, u64)]) -> u64 {
    let mut ir = FunctionIr::single_block(isa, Vec::new());
    *ir.code.blocks = blocks;
    let setup = eval::Setup {
        registers,
        step_limit: 100,
        ..Default::default()
    };
    match eval::run(&ir, &setup) {
        eval::Outcome::Return { value, .. } => value,
        other => panic!("{other:?}\n{}", ir.render()),
    }
}

/// The code, followed at 0x10 by `mov eax, 7; ret`.
fn returning_seven(mut code: Vec<u8>) -> Vec<u8> {
    code.resize(0x10, 0xcc);
    code.extend([0xb8, 7, 0, 0, 0, 0xc3]);
    code
}

#[test]
fn a_jump_to_a_function_with_the_stack_as_on_entry_is_a_tail_call() {
    // jmp 0x10
    let program = vlk_program::program::Program::new(image(
        Isa::X86_64,
        returning_seven(vec![0xeb, 0x0e]),
        &[(0, 2), (0x10, 6)],
    ));
    let blocks = lifted(&program);
    assert_eq!(calls(&blocks), [Some(0x10)]);
    assert_eq!(blocks.len(), 1, "{blocks:?}");
}

#[test]
fn a_jump_after_the_frame_pointer_restores_the_stack_is_a_tail_call() {
    // push rbp; mov rbp, rsp; sub rsp, 16; mov rsp, rbp; pop rbp; jmp 0x10
    let code = vec![
        0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec, 0x10, 0x48, 0x89, 0xec, 0x5d, 0xeb, 0x02,
    ];
    let program = vlk_program::program::Program::new(image(
        Isa::X86_64,
        returning_seven(code),
        &[(0, 14), (0x10, 6)],
    ));
    assert_eq!(calls(&lifted(&program)), [Some(0x10)]);
}

#[test]
fn a_jump_to_a_function_with_a_value_still_pushed_continues_in_it() {
    // push rbx; jmp 0x10; 0x10: pop rbx; mov eax, 7; ret
    let mut code = vec![0x53, 0xeb, 0x0d];
    code.resize(0x10, 0xcc);
    code.extend([0x5b, 0xb8, 7, 0, 0, 0, 0xc3]);
    let program =
        vlk_program::program::Program::new(image(Isa::X86_64, code, &[(0, 3), (0x10, 7)]));
    let blocks = lifted(&program);
    assert_eq!(calls(&blocks), []);
    assert_eq!(returns(Isa::X86_64, blocks, &[]), 7);
}

#[test]
fn a_conditional_branch_with_a_value_still_pushed_continues_in_its_target() {
    // push rbx; test edi, edi; jne 0x10; pop rbx; xor eax, eax; ret;
    // 0x10: pop rbx; mov eax, 7; ret
    let mut code = vec![0x53, 0x85, 0xff, 0x75, 0x0b, 0x5b, 0x31, 0xc0, 0xc3];
    code.resize(0x10, 0xcc);
    code.extend([0x5b, 0xb8, 7, 0, 0, 0, 0xc3]);
    let program =
        vlk_program::program::Program::new(image(Isa::X86_64, code, &[(0, 9), (0x10, 7)]));
    let blocks = lifted(&program);
    assert_eq!(calls(&blocks), []);
    assert_eq!(returns(Isa::X86_64, blocks.clone(), &[(7, 1)]), 7);
    assert_eq!(returns(Isa::X86_64, blocks, &[(7, 0)]), 0);
}

#[test]
fn a_jump_into_another_function_s_body_continues_there() {
    // jmp 0x12; 0x10: xor eax, eax; mov eax, 7; ret, with the extents the
    // symbols give, and with the scan's estimate of how far each reaches.
    for (name, extents, estimated) in [
        ("exact extents", [(0, 2), (0x10, 8)], false),
        ("estimated extents", [(0, 0x10), (0x10, 8)], true),
    ] {
        let mut code = vec![0xeb, 0x10];
        code.resize(0x10, 0xcc);
        code.extend([0x31, 0xc0, 0xb8, 7, 0, 0, 0, 0xc3]);
        let mut image = image(Isa::X86_64, code, &extents);
        for function in image.functions.values_mut() {
            function.size_estimated = estimated;
        }
        let program = vlk_program::program::Program::new(image);
        let blocks = lifted(&program);
        assert_eq!(calls(&blocks), [], "{name}");
        assert_eq!(returns(Isa::X86_64, blocks, &[]), 7, "{name}");
    }
}

#[test]
fn a_loop_on_two_conditions_into_another_function_s_body_continues_there() {
    // mov eax, 0; test edi, edi; loopne 0x12; ret; 0x10: xor eax, eax; mov eax, 7; ret
    let mut code = vec![0xb8, 0, 0, 0, 0, 0x85, 0xff, 0xe0, 0x09, 0xc3];
    code.resize(0x10, 0xcc);
    code.extend([0x31, 0xc0, 0xb8, 7, 0, 0, 0, 0xc3]);
    let program =
        vlk_program::program::Program::new(image(Isa::X86_64, code, &[(0, 10), (0x10, 8)]));
    let blocks = lifted(&program);
    assert_eq!(calls(&blocks), []);
    for (edi, rcx, expected) in [(1, 2, 7), (1, 1, 0), (0, 2, 0)] {
        let registers = [(7, edi), (1, rcx)];
        assert_eq!(returns(Isa::X86_64, blocks.clone(), &registers), expected);
    }
}

#[test]
fn branches_into_one_body_take_its_code_in_once() {
    // test edi, edi; je 0x11; js 0x12; ret;
    // 0x10: mov eax, 0xc031; 0x15: nop; mov al, 7; ret, with 0x11 and 0x12 in the middle
    // of the first instruction and the code from there meeting at 0x15.
    let mut code = vec![0x85, 0xff, 0x74, 0x0d, 0x78, 0x0c, 0xc3];
    code.resize(0x10, 0xcc);
    code.extend([0xb8, 0x31, 0xc0, 0, 0, 0x90, 0xb0, 7, 0xc3]);
    let program =
        vlk_program::program::Program::new(image(Isa::X86_64, code, &[(0, 7), (0x10, 9)]));
    let blocks = lifted(&program);
    let mut starts: Vec<u64> = blocks.iter().map(|block| block.start).collect();
    let count = starts.len();
    starts.sort_unstable();
    starts.dedup();
    assert_eq!(starts.len(), count, "{blocks:?}");
    assert!(starts.contains(&0x15), "{blocks:?}");
    assert_eq!(calls(&blocks), []);
}

#[test]
fn a_branch_before_code_listed_earlier_goes_on_there() {
    // test edi, edi; je 0x11; js 0x14; jp 0x17; ret;
    // 0x10: nop; 0x11: mov eax, 0x5740000; 0x16: mov eax, 0xc309b0; 0x1b: ret,
    // with 0x14: je 0x1b and 0x17: mov al, 9; ret in the middle of these.
    let ways: [&[u8]; 2] = [&[0x7a, 0x0f, 0xc3], &[0xc3]];
    for last in ways {
        let mut code = vec![0x85, 0xff, 0x74, 0x0d, 0x78, 0x0e];
        code.extend(last);
        let size = code.len() as u64;
        code.resize(0x10, 0xcc);
        code.extend([0x90, 0xb8, 0, 0, 0x74, 5, 0xb8, 0xb0, 9, 0xc3, 0, 0xc3]);
        let functions = [(0, size), (0x10, 12)];
        let program = vlk_program::program::Program::new(image(Isa::X86_64, code, &functions));
        let blocks = lifted(&program);
        let registers = [(7, 0x8000_0000)];
        assert_eq!(returns(Isa::X86_64, blocks, &registers), 0xc3_09b0);
    }
}

#[test]
fn a_branch_to_padding_goes_on_to_the_code_after_it() {
    // test edi, edi; jne 7; jmp 6; 6: nop; 7: mov eax, 2; ret
    let code = vec![
        0x85, 0xff, 0x75, 0x03, 0xeb, 0x00, 0x90, 0xb8, 2, 0, 0, 0, 0xc3,
    ];
    let program = vlk_program::program::Program::new(image(Isa::X86_64, code, &[(0, 13)]));
    let blocks = lifted(&program);
    assert_eq!(calls(&blocks), []);
    assert_eq!(returns(Isa::X86_64, blocks, &[(7, 0)]), 2);
}

fn words(words: &[u32]) -> Vec<u8> {
    words.iter().flat_map(|word| word.to_le_bytes()).collect()
}

#[test]
fn an_aarch64_branch_is_a_tail_call_only_once_the_frame_is_gone() {
    const NOP: u32 = 0xd503_201f;
    // stp x29, x30, [sp, #-16]!; b 0x10;
    // 0x10: ldp x29, x30, [sp], #16; mov w0, #7; ret
    let framed = words(&[
        0xa9bf_7bfd,
        0x1400_0003,
        NOP,
        NOP,
        0xa8c1_7bfd,
        0x5280_00e0,
        0xd65f_03c0,
    ]);
    let framed_image =
        vlk_program::program::Program::new(image(Isa::AArch64, framed, &[(0, 8), (0x10, 12)]));
    let blocks = lifted(&framed_image);
    assert_eq!(calls(&blocks), []);
    assert_eq!(returns(Isa::AArch64, blocks, &[]), 7);
    // b 0x10; 0x10: mov w0, #7; ret
    let bare = words(&[0x1400_0004, NOP, NOP, NOP, 0x5280_00e0, 0xd65f_03c0]);
    let bare_image =
        vlk_program::program::Program::new(image(Isa::AArch64, bare, &[(0, 4), (0x10, 8)]));
    assert_eq!(calls(&lifted(&bare_image)), [Some(0x10)]);
}

#[test]
fn a_jump_through_a_register_to_a_function_is_a_tail_call() {
    // adrp x16, 0; add x16, x16, #0x10; br x16
    let aarch64 = words(&[0x9000_0010, 0x9100_4210, 0xd61f_0200, 0xd503_201f]);
    // movw r12, #0x11; movt r12, #0; bx r12
    let arm = words(&[0xe300_c011, 0xe340_c000, 0xe12f_ff1c, 0xe320_f000]);
    for (isa, mut code) in [(Isa::AArch64, aarch64), (Isa::Arm32, arm)] {
        code.extend([0; 8]);
        let program = vlk_program::program::Program::new(image(isa, code, &[(0, 0xc), (0x10, 8)]));
        assert_eq!(calls(&lifted(&program)), [Some(0x10)], "{isa:?}");
    }
}

#[test]
fn a_branch_that_ends_the_function_goes_on_past_its_end_when_not_taken() {
    // 0: xor eax, eax; test edi, edi; jne 0x10; test esi, esi; jne 0
    let code = vec![0x31, 0xc0, 0x85, 0xff, 0x75, 0x0a, 0x85, 0xf6, 0x75, 0xf6];
    for next in [0x0a, 0x10] {
        // The function at 0x0a: mov eax, 9; ret
        let mut code = code.clone();
        code.extend([0xb8, 9, 0, 0, 0, 0xc3]);
        let program = vlk_program::program::Program::new(image(
            Isa::X86_64,
            returning_seven(code),
            &[(0, 10), (next, 6), (0x10, 6)],
        ));
        let blocks = lifted(&program);
        for block in &blocks {
            let (_, within) = block.stmts.split_last().expect("statements");
            assert!(within.iter().all(|stmt| stmt.targets().next().is_none()));
        }
        let after = blocks.iter().find(|block| block.start == 0x0a);
        let expected = if next == 0x0a { &[Some(0x0a)][..] } else { &[] };
        assert_eq!(
            calls(after.map(std::slice::from_ref).expect("a block")),
            expected
        );
        assert_eq!(calls(&blocks).len(), expected.len() + 1);
    }
}

#[test]
fn a_loop_whose_branch_ends_the_function_is_left_for_the_code_after_it() {
    // 0: dec edi; jne 0; the function at 4: mov eax, 9; ret
    let code = vec![0xff, 0xcf, 0x75, 0xfc, 0xb8, 9, 0, 0, 0, 0xc3];
    let program = vlk_program::program::Program::new(image(Isa::X86_64, code, &[(0, 4), (4, 6)]));
    assert_eq!(calls(&lifted(&program)), [Some(4)]);
}
