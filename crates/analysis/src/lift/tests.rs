use rustc_hash::FxHashSet;
use vlk_arch::arch::RegisterIndex;

use crate::analysis::lifts::lift;
use vlk_base::target::Isa;
use vlk_eval::eval;
use vlk_ir::ir::{Call, Expr, FunctionIr, Stmt, StmtKind};
use vlk_loader::loader::{Function, Image};

#[test]
fn normal_predecessors_keep_repeated_edges_and_entry_backedges() {
    use rustc_hash::FxHashMap;
    use vlk_ir::ir::Block;
    let blocks = vec![
        Block {
            start: 0,
            stmts: vec![Stmt::from(StmtKind::Switch {
                width: 64,
                index: Expr::reg(0, 64),
                cases: vec![(0, 8), (1, 8), (2, 99)],
                default: Some(16),
                open: false,
            })],
        },
        Block {
            start: 8,
            stmts: vec![Stmt::branch_on_flags(vlk_ir::ir::Cond::Eq, 0)],
        },
        Block {
            start: 16,
            stmts: vec![Stmt::branch_on_flags(vlk_ir::ir::Cond::Eq, 0)],
        },
    ];
    let predecessors = vlk_ir::ir::cfg::Cfg::normal(&blocks).predecessors;
    assert!(predecessors.iter().eq([[1, 2], [0, 0], [0, 1]]));
    let flags = super::flags::Flags::logic(64, Expr::reg(7, 64));
    let exits: FxHashMap<_, _> = blocks
        .iter()
        .map(|block| {
            (
                block.start,
                super::Exit {
                    flags: Some(flags.clone()),
                    touched: true,
                    wanted: super::flags::ZERO,
                },
            )
        })
        .collect();
    for extra in [FxHashSet::default(), FxHashSet::from_iter([8, 16])] {
        let carried = super::carry::flags(
            Isa::X86_64,
            &blocks,
            &exits,
            &extra,
            &super::Carried::default(),
        );
        assert!(!carried.entry.contains_key(&0));
        assert_eq!(carried.entry.contains_key(&8), !extra.contains(&8));
        assert_eq!(carried.entry.contains_key(&16), !extra.contains(&16));
    }
}

#[test]
fn a_carry_passes_around_a_loop_that_also_sets_the_other_flags() {
    // clc; 1: mov rax, [rsi]; adc [rdi], rax; lea rsi, [rsi+8];
    // lea rdi, [rdi+8]; dec ecx; jnz 1b; setc al; movzx eax, al; ret
    let code = vec![
        0xf8, 0x48, 0x8b, 0x06, 0x48, 0x11, 0x07, 0x48, 0x8d, 0x76, 0x08, 0x48, 0x8d, 0x7f, 0x08,
        0xff, 0xc9, 0x75, 0xee, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3,
    ];
    let registers = [(1, 2), (6, 0x2000), (7, 0x3000)];
    for (low, carry) in [(1, 1), (0, 0)] {
        let memory = [
            (0x2000, u64::MAX),
            (0x2008, 0),
            (0x3000, low),
            (0x3008, u64::MAX),
        ];
        assert_eq!(
            returns_with(Isa::X86_64, code.clone(), &registers, &memory),
            carry
        );
    }
}

fn returns(isa: Isa, code: Vec<u8>, registers: &[(RegisterIndex, u64)]) -> u64 {
    returns_with(isa, code, registers, &[])
}

fn returns_with(
    isa: Isa,
    code: Vec<u8>,
    registers: &[(RegisterIndex, u64)],
    memory: &[(u64, u64)],
) -> u64 {
    let len = code.len() as u64;
    let program = vlk_program::program::Program::new(Image::from_code(isa, 0, code));
    let mut ir = FunctionIr::single_block(isa, Vec::new());
    *ir.code.blocks = lift(&program, 0, len, &FxHashSet::default()).expect("lifts");
    let setup = eval::Setup {
        registers,
        memory,
        step_limit: 100,
        ..Default::default()
    };
    match eval::run(&ir, &setup) {
        eval::Outcome::Return { value, .. } => value,
        other => panic!("{other:?}\n{}", ir.render()),
    }
}

fn words(words: &[u32]) -> Vec<u8> {
    words.iter().flat_map(|word| word.to_le_bytes()).collect()
}

#[test]
fn a_write_of_half_a_register_leaves_the_flags_the_whole_one_they_compare() {
    // seta al; movzx eax, al; ret
    let above = [0x0f, 0x97, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3];
    // cmp rdi, 1000; lea edi, [rdi - 7]
    let borrowing = [0x48, 0x81, 0xff, 0xe8, 0x03, 0, 0, 0x8d, 0x7f, 0xf9];
    // cmp rax, 5; lea eax, [rax]
    let copying = [0x48, 0x83, 0xf8, 0x05, 0x8d, 0x00];
    for (code, register, value, expected) in [
        (&borrowing[..], 7, 3, 0),
        (&borrowing, 7, 1001, 1),
        (&copying, 0, 1 << 32, 1),
        (&copying, 0, 5, 0),
    ] {
        assert_eq!(
            returns(Isa::X86_64, [code, &above].concat(), &[(register, value)]),
            expected,
            "{value:#x}"
        );
    }
}

#[test]
fn x86_extensions_from_a_high_byte_read_that_byte() {
    let originals = [
        (0, 0xfedc_ba98_7654_3210),
        (1, 0x0123_4567_89ab_cdef),
        (2, 0x8000_0000_7fff_ffff),
        (3, 0x7fff_ffff_8000_0000),
    ];
    // movzx or movsx eax or ax from ah, ch, dh or bh; ret
    for source in 0..4u8 {
        for byte in [0u64, 0x7f, 0x80, 0xff] {
            let mut registers = originals;
            let slot = &mut registers[usize::from(source)].1;
            *slot = *slot & !0xff00 | byte << 8;
            let rax = registers[0].1;
            let signed = byte as u8 as i8 as i64 as u64;
            for (name, prefix, opcode, expected) in [
                ("movzx eax", None, 0xb6, byte),
                ("movzx ax", Some(0x66), 0xb6, rax & !0xffff | byte),
                ("movsx eax", None, 0xbe, signed & 0xffff_ffff),
                (
                    "movsx ax",
                    Some(0x66),
                    0xbe,
                    rax & !0xffff | signed & 0xffff,
                ),
            ] {
                let mut code: Vec<u8> = prefix.into_iter().collect();
                code.extend([0x0f, opcode, 0xc4 + source, 0xc3]);
                assert_eq!(
                    returns(Isa::X86_64, code, &registers),
                    expected,
                    "{name}, source {source}, byte {byte:#x}"
                );
            }
        }
    }
}

#[test]
fn x86_extensions_read_the_width_their_operand_names() {
    fn byte(value: u64) -> u64 {
        u64::from(value as u8)
    }
    fn word(value: u64) -> u64 {
        u64::from(value as u16)
    }
    fn signed_byte(value: u64) -> u64 {
        value as u8 as i8 as i64 as u64
    }
    fn signed_word(value: u64) -> u64 {
        value as u16 as i16 as i64 as u64
    }
    fn signed_dword(value: u64) -> u64 {
        value as u32 as i32 as i64 as u64
    }
    // rcx, r8 and the word at rdi hold the input; each ends in ret.
    let rows = [
        (
            "movzx eax, cl",
            &[0x0f, 0xb6, 0xc1][..],
            byte as fn(u64) -> u64,
        ),
        ("movzx eax, cx", &[0x0f, 0xb7, 0xc1], word),
        ("movzx eax, r8b", &[0x41, 0x0f, 0xb6, 0xc0], byte),
        ("movzx rax, cx", &[0x48, 0x0f, 0xb7, 0xc1], word),
        ("movsx eax, cl", &[0x0f, 0xbe, 0xc1], |value| {
            signed_byte(value) & 0xffff_ffff
        }),
        ("movsx eax, cx", &[0x0f, 0xbf, 0xc1], |value| {
            signed_word(value) & 0xffff_ffff
        }),
        ("movsx rax, cl", &[0x48, 0x0f, 0xbe, 0xc1], signed_byte),
        ("movsx rax, cx", &[0x48, 0x0f, 0xbf, 0xc1], signed_word),
        ("movsxd rax, ecx", &[0x48, 0x63, 0xc1], signed_dword),
        ("movsx eax, r8b", &[0x41, 0x0f, 0xbe, 0xc0], |value| {
            signed_byte(value) & 0xffff_ffff
        }),
        ("movsx rax, r8b", &[0x49, 0x0f, 0xbe, 0xc0], signed_byte),
        ("movsx eax, byte [rdi]", &[0x0f, 0xbe, 0x07], |value| {
            signed_byte(value) & 0xffff_ffff
        }),
        (
            "movsx rax, byte [rdi]",
            &[0x48, 0x0f, 0xbe, 0x07],
            signed_byte,
        ),
        (
            "movsx rax, word [rdi]",
            &[0x48, 0x0f, 0xbf, 0x07],
            signed_word,
        ),
        ("movsxd rax, dword [rdi]", &[0x48, 0x63, 0x07], signed_dword),
        // With a REX prefix, encoding 4 is spl, not ah: mov spl, 0x5a first.
        (
            "movzx eax, spl",
            &[0x40, 0xb4, 0x5a, 0x40, 0x0f, 0xb6, 0xc4],
            |_| 0x5a,
        ),
        (
            "movsx eax, spl",
            &[0x40, 0xb4, 0x80, 0x40, 0x0f, 0xbe, 0xc4],
            |_| 0xffff_ff80,
        ),
    ];
    for input in [
        0,
        0x7f,
        0x80,
        0xff,
        0x7fff,
        0x8000,
        0xffff,
        0x7fff_ffff,
        0x8000_0000,
        u64::MAX,
    ] {
        let registers = [
            (0, 0xfedc_ba98_7654_3210),
            (1, input),
            (7, 0x100),
            (8, input),
        ];
        for (name, code, expected) in rows {
            assert_eq!(
                returns_with(
                    Isa::X86_64,
                    [code, &[0xc3]].concat(),
                    &registers,
                    &[(0x100, input)]
                ),
                expected(input),
                "{name}, input {input:#x}"
            );
        }
    }
}

#[test]
fn a_condition_tests_what_the_last_flag_writer_computed() {
    // ...; mov w0, #0; ret; mov w0, #1; ret, after a branch to the second
    // return when the condition holds.
    let aarch64 = |first: &[u32]| {
        words(&[first, &[0x5280_0000, 0xd65f_03c0, 0x5280_0020, 0xd65f_03c0]].concat())
    };
    // ...; mov eax, 0; ret; mov eax, 1; ret, the same for x86.
    let x86 = |first: &[u8]| [first, &[0xb8, 0, 0, 0, 0, 0xc3, 0xb8, 1, 0, 0, 0, 0xc3]].concat();
    // cmp edi, esi; jne +5; mov eax, 5; setl al; movzx eax, al; ret
    let x86_join = vec![
        0x39, 0xf7, 0x75, 0x05, 0xb8, 5, 0, 0, 0, 0x0f, 0x9c, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3,
    ];
    // cmp w0, w1; b.ne +8; mov w2, #1; cset w0, lt; ret
    let aarch64_join = words(&[
        0x6b01_001f,
        0x5400_0041,
        0x5280_0022,
        0x1a9f_a7e0,
        0xd65f_03c0,
    ]);
    let mut rows = vec![
        (
            // subs w8, w8, w9; b.gt
            "subs then b.gt",
            Isa::AArch64,
            aarch64(&[0x6b09_0108, 0x5400_006c]),
            vec![(8, 5), (9, 3)],
            vec![],
            1,
        ),
        (
            // dec ecx; jne
            "dec then jne",
            Isa::X86_64,
            x86(&[0xff, 0xc9, 0x75, 0x06]),
            vec![(1, 1)],
            vec![],
            0,
        ),
        (
            // tst w0, w1; b.eq: 6 & 9 is zero although 6 != 9.
            "tst then b.eq",
            Isa::AArch64,
            aarch64(&[0x6a01_001f, 0x5400_0060]),
            vec![(0, 6), (1, 9)],
            vec![],
            1,
        ),
        (
            // cmn w0, #8; b.le: -8 + 8 <= 0.
            "cmn then b.le",
            Isa::AArch64,
            aarch64(&[0x3100_201f, 0x5400_006d]),
            vec![(0, 0xffff_fff8)],
            vec![],
            1,
        ),
        (
            // cbz w0, +12: only the low half of x0 is tested.
            "cbz on a w register",
            Isa::AArch64,
            words(&[
                0x3400_0060,
                0xd280_0000,
                0xd65f_03c0,
                0xd280_0020,
                0xd65f_03c0,
            ]),
            vec![(0, 1 << 32)],
            vec![],
            1,
        ),
        (
            // cmp qword [rdi], 1; mov qword [rdi], 5; je: the compare read
            // the word the store then replaced.
            "cmp of memory, a store to it, then je",
            Isa::X86_64,
            x86(&[
                0x48, 0x83, 0x3f, 0x01, 0x48, 0xc7, 0x07, 5, 0, 0, 0, 0x74, 0x06,
            ]),
            vec![(7, 0x100)],
            vec![(0x100, 1)],
            1,
        ),
        (
            // cmp qword [rdi], 1; je
            "cmp of a memory qword then je",
            Isa::X86_64,
            x86(&[0x48, 0x83, 0x3f, 0x01, 0x74, 0x06]),
            vec![(7, 0x100), (6, 1)],
            vec![(0x100, 0x1)],
            1,
        ),
        (
            // cmp qword [rdi], 1; je
            "cmp of a memory qword then je",
            Isa::X86_64,
            x86(&[0x48, 0x83, 0x3f, 0x01, 0x74, 0x06]),
            vec![(7, 0x100), (6, 1)],
            vec![(0x100, 0x2)],
            0,
        ),
        (
            // add [rdi], esi; jb
            "add to memory then jb",
            Isa::X86_64,
            x86(&[0x01, 0x37, 0x72, 0x06]),
            vec![(7, 0x100), (6, 1)],
            vec![(0x100, 0xffffffff)],
            1,
        ),
        (
            // add [rdi], esi; jb
            "add to memory then jb",
            Isa::X86_64,
            x86(&[0x01, 0x37, 0x72, 0x06]),
            vec![(7, 0x100), (6, 1)],
            vec![(0x100, 0x5)],
            0,
        ),
        (
            // sub dword [rdi], 1; js
            "sub from memory then js",
            Isa::X86_64,
            x86(&[0x83, 0x2f, 0x01, 0x78, 0x06]),
            vec![(7, 0x100), (6, 1)],
            vec![(0x100, 0x0)],
            1,
        ),
        (
            // sub dword [rdi], 1; js
            "sub from memory then js",
            Isa::X86_64,
            x86(&[0x83, 0x2f, 0x01, 0x78, 0x06]),
            vec![(7, 0x100), (6, 1)],
            vec![(0x100, 0x5)],
            0,
        ),
        (
            // test byte [rdi], 0x80; jne
            "test of a memory byte then jne",
            Isa::X86_64,
            x86(&[0xf6, 0x07, 0x80, 0x75, 0x06]),
            vec![(7, 0x100), (6, 1)],
            vec![(0x100, 0x80)],
            1,
        ),
        (
            // test byte [rdi], 0x80; jne
            "test of a memory byte then jne",
            Isa::X86_64,
            x86(&[0xf6, 0x07, 0x80, 0x75, 0x06]),
            vec![(7, 0x100), (6, 1)],
            vec![(0x100, 0x7f)],
            0,
        ),
        (
            // cmp [rdi], esi; jl
            "cmp of memory with a register then jl",
            Isa::X86_64,
            x86(&[0x39, 0x37, 0x7c, 0x06]),
            vec![(7, 0x100), (6, 1)],
            vec![(0x100, 0xffffffff)],
            1,
        ),
        (
            // cmp [rdi], esi; jl
            "cmp of memory with a register then jl",
            Isa::X86_64,
            x86(&[0x39, 0x37, 0x7c, 0x06]),
            vec![(7, 0x100), (6, 1)],
            vec![(0x100, 0x2)],
            0,
        ),
        (
            // inc dword [rdi]; jo
            "inc of memory then jo",
            Isa::X86_64,
            x86(&[0xff, 0x07, 0x70, 0x06]),
            vec![(7, 0x100), (6, 1)],
            vec![(0x100, 0x7fffffff)],
            1,
        ),
        (
            // inc dword [rdi]; jo
            "inc of memory then jo",
            Isa::X86_64,
            x86(&[0xff, 0x07, 0x70, 0x06]),
            vec![(7, 0x100), (6, 1)],
            vec![(0x100, 0x0)],
            0,
        ),
        (
            // stc; adc dword [rdi], 0; jbe
            "adc to memory then jbe",
            Isa::X86_64,
            x86(&[0xf9, 0x83, 0x17, 0x00, 0x76, 0x06]),
            vec![(7, 0x100), (6, 1)],
            vec![(0x100, 0xffffffff)],
            1,
        ),
        (
            // stc; adc dword [rdi], 0; jbe
            "adc to memory then jbe",
            Isa::X86_64,
            x86(&[0xf9, 0x83, 0x17, 0x00, 0x76, 0x06]),
            vec![(7, 0x100), (6, 1)],
            vec![(0x100, 0x5)],
            0,
        ),
        (
            // mov ecx, 9; cmp edi, esi; cmovl eax, ecx; cmovl eax, edx; ret:
            // both moves test the one compare.
            "two cmovl after one cmp",
            Isa::X86_64,
            vec![
                0xb9, 0x09, 0x00, 0x00, 0x00, 0x39, 0xf7, 0x0f, 0x4c, 0xc1, 0x0f, 0x4c, 0xc2, 0xc3,
            ],
            vec![(7, 1), (6, 2), (2, 4)],
            vec![],
            4,
        ),
    ];
    // Flags carried into a block that every path reaches with them.
    for (a, b) in [(1u64, 2u64), (2, 1), (0xffff_ffff, 1), (3, 3)] {
        let less = u64::from((a as u32 as i32) < (b as u32 as i32));
        rows.push((
            "x86 setl at a join",
            Isa::X86_64,
            x86_join.clone(),
            vec![(7, a), (6, b)],
            vec![],
            less,
        ));
        rows.push((
            "aarch64 cset lt at a join",
            Isa::AArch64,
            aarch64_join.clone(),
            vec![(0, a), (1, b)],
            vec![],
            less,
        ));
    }
    for (name, isa, code, registers, memory, expected) in rows {
        assert_eq!(
            returns_with(isa, code, &registers, &memory),
            expected,
            "{name} {registers:x?} {memory:x?}"
        );
    }
}

fn memory_after(
    code: Vec<u8>,
    registers: &[(RegisterIndex, u64)],
    memory: &[(u64, u64)],
) -> std::collections::BTreeMap<u64, u8> {
    let len = code.len() as u64;
    let program = vlk_program::program::Program::new(Image::from_code(Isa::X86_64, 0, code));
    let mut ir = FunctionIr::single_block(Isa::X86_64, Vec::new());
    *ir.code.blocks = lift(&program, 0, len, &FxHashSet::default()).expect("lifts");
    let setup = eval::Setup {
        registers,
        memory,
        step_limit: 1000,
        ..Default::default()
    };
    match eval::run(&ir, &setup) {
        eval::Outcome::Return { memory, .. } => memory,
        other => panic!("{other:?}\n{}", ir.render()),
    }
}

#[test]
fn repeated_comparisons_of_equal_data_stop_as_their_prefix_says() {
    // The prefixed cmpsb over three equal bytes at rsi and rdi; sete al;
    // movzx eax, al; shl rcx, 8; or rax, rcx; ret: the count left and ZF.
    let tail = [
        0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0xc1, 0xe1, 0x08, 0x48, 0x09, 0xc8, 0xc3,
    ];
    let bytes = 0x0807_0605_0403_0201;
    for (name, prefix, expected) in [
        // repe runs out the count; repne stops at the first equal byte.
        ("repe cmpsb", 0xf3, 1),
        ("repne cmpsb", 0xf2, 0x201),
    ] {
        let code = [&[prefix, 0xa6][..], &tail].concat();
        assert_eq!(
            returns_with(
                Isa::X86_64,
                code,
                &[(0, 0), (1, 3), (6, 0x1000), (7, 0x2000)],
                &[(0x1000, bytes), (0x2000, bytes)]
            ),
            expected,
            "{name}"
        );
    }
}

#[test]
fn string_sources_add_segment_bases_without_changing_pointer_offsets() {
    for segment in [0x64, 0x65] {
        let base = if segment == 0x64 {
            vlk_arch::arch::x86::FS_BASE
        } else {
            vlk_arch::arch::x86::GS_BASE
        };
        let moved = memory_after(
            vec![segment, 0xf3, 0xa4, 0x48, 0x89, 0x37, 0xc3],
            &[(base, 0x1000), (6, 0x10), (7, 0x2000), (1, 1)],
            &[(0x1010, 0x55)],
        );
        assert_eq!(moved.get(&0x2000), Some(&0x55));
        assert_eq!(moved.get(&0x2001), Some(&0x11));
        assert_eq!(moved.get(&0x2002), Some(&0));
    }
}

#[test]
fn address_override_uses_ecx_and_preserves_registers_for_zero_count() {
    for count in [0u64, 1, 3] {
        let code = vec![0xfc, 0x67, 0xf3, 0xaa, 0x48, 0x89, 0xc8, 0xc3];
        let initial = 0xffff_ffff_0000_0000 | count;
        assert_eq!(
            returns(Isa::X86_64, code, &[(0, 0), (1, initial), (7, 0x2000)]),
            if count == 0 { initial } else { 0 }
        );
    }
}

#[test]
fn flags_of_different_kinds_do_not_carry_into_a_join() {
    // test edi, edi; je +2; cmp edi, esi; setl al; ret: setl reads the flags
    // of test on one path and of cmp on the other.
    let code = vec![0x85, 0xff, 0x74, 0x02, 0x39, 0xf7, 0x0f, 0x9c, 0xc0, 0xc3];
    let len = code.len() as u64;
    let program = vlk_program::program::Program::new(Image::from_code(Isa::X86_64, 0, code));
    let mut ir = FunctionIr::single_block(Isa::X86_64, Vec::new());
    *ir.code.blocks = lift(&program, 0, len, &FxHashSet::default()).expect("lifts");
    for (edi, esi) in [
        (0u64, 5u64),
        (0, 0xffff_fffb),
        (1, 2),
        (2, 1),
        (0xffff_ffff, 1),
    ] {
        let less = edi != 0 && (edi as u32 as i32) < (esi as u32 as i32);
        let registers = [(0, 0), (7, edi), (6, esi)];
        let setup = eval::Setup {
            registers: &registers,
            step_limit: 100,
            ..Default::default()
        };
        // A lift that cannot tell which flags reach setl gives up on it.
        match eval::run(&ir, &setup) {
            eval::Outcome::Unknown(_) => {}
            eval::Outcome::Return { value, .. } => {
                assert_eq!(value & 0xff, u64::from(less), "{edi:#x}, {esi:#x}");
            }
            other => panic!("{other:?}\n{}", ir.render()),
        }
    }
}

/// Every SBFM, BFM and UBFM encoding at both sizes, against the Arm
/// definition of the instructions written from `DecodeBitMasks`.
#[test]
fn every_bitfield_move_matches_the_architecture() {
    fn ones(count: u64) -> u64 {
        if count >= 64 {
            u64::MAX
        } else {
            (1 << count) - 1
        }
    }
    fn rotate_right(value: u64, amount: u64, size: u64) -> u64 {
        if amount == 0 {
            return value;
        }
        ((value >> amount) | (value << (size - amount))) & ones(size)
    }
    fn reference(opc: u32, size: u64, immr: u64, imms: u64, old: u64, source: u64) -> u64 {
        let (old, source) = (old & ones(size), source & ones(size));
        let wmask = rotate_right(ones(imms + 1), immr, size);
        let tmask = ones((imms.wrapping_sub(immr) & (size - 1)) + 1);
        let rotated = rotate_right(source, immr, size);
        let (top, bottom) = match opc {
            0 => (
                if (source >> imms) & 1 == 1 {
                    ones(size)
                } else {
                    0
                },
                rotated & wmask,
            ),
            1 => (old, (old & !wmask) | (rotated & wmask)),
            _ => (0, rotated & wmask),
        };
        ((top & !tmask) | (bottom & tmask)) & ones(size)
    }
    let ret = 0xd65f_03c0;
    let values = [
        (0xa5a5_5a5a_c3c3_3c3c, 0x0123_4567_89ab_cdef),
        (0x5a5a_a5a5_3c3c_c3c3, 0xfedc_ba98_7654_3210),
        (0, 0x8000_0000_8000_0001),
        (u64::MAX, 0x7fff_ffff_7fff_fffe),
    ];
    for sf in [0u32, 1] {
        let size = if sf == 1 { 64 } else { 32 };
        for opc in 0..3u32 {
            for immr in 0..size {
                for imms in 0..size {
                    // sf opc 100110 N immr imms Rn=x1 Rd=x0
                    let word = sf << 31
                        | opc << 29
                        | 0b100110 << 23
                        | sf << 22
                        | (immr as u32) << 16
                        | (imms as u32) << 10
                        | 1 << 5;
                    for (old, source) in values {
                        let actual =
                            returns(Isa::AArch64, words(&[word, ret]), &[(0, old), (1, source)]);
                        let expected = reference(opc, size, immr, imms, old, source);
                        assert_eq!(
                            actual, expected,
                            "{word:08x} opc={opc} sf={sf} immr={immr} imms={imms} old={old:x} source={source:x}"
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn divisions_take_the_dividend_and_write_the_results_their_width_names() {
    for (name, isa, code, registers, expected) in [
        (
            // sdiv w0, w0, w1; ret: -7 / 2 is -3.
            "sdiv",
            Isa::AArch64,
            words(&[0x1ac1_0c00, 0xd65f_03c0]),
            &[(0, (-7i32) as u32 as u64), (1, 2)][..],
            (-3i32) as u32 as u64,
        ),
        (
            // mov eax, edi; cdq; idiv edx; ret: -5 / -1, by the value of edx
            // before the remainder replaces it.
            "idiv edx",
            Isa::X86_64,
            vec![0x89, 0xf8, 0x99, 0xf7, 0xfa, 0xc3],
            &[(7, (-5i64) as u64)],
            5,
        ),
        (
            // mov ax, 0x0107; mov bh, 3; div bh; ret: al and ah.
            "div bh",
            Isa::X86_64,
            vec![0x66, 0xb8, 0x07, 0x01, 0xb7, 0x03, 0xf6, 0xf7, 0xc3],
            &[(0, 0x1234_5678_9abc_0000)],
            0x1234_5678_9abc_0257,
        ),
        (
            // mov ax, -263; mov bh, -3; idiv bh; ret
            "idiv bh",
            Isa::X86_64,
            vec![0x66, 0xb8, 0xf9, 0xfe, 0xb7, 0xfd, 0xf6, 0xff, 0xc3],
            &[(0, 0x1234_5678_9abc_0000)],
            0x1234_5678_9abc_fe57,
        ),
        (
            // mov ax, -263; mov bh, 3; idiv bh; ret: -87 below -2.
            "idiv bh with a negative quotient",
            Isa::X86_64,
            vec![0x66, 0xb8, 0xf9, 0xfe, 0xb7, 0x03, 0xf6, 0xff, 0xc3],
            &[(0, 0x1234_5678_9abc_0000)],
            0x1234_5678_9abc_fea9,
        ),
        (
            // cdq; idiv rcx; ret: edx becomes 0xffffffff, leaving a positive
            // 128-bit dividend.
            "cdq before idiv rcx, quotient",
            Isa::X86_64,
            vec![0x99, 0x48, 0xf7, 0xf9, 0xc3],
            &[(0, 0x8000_0000), (1, 0x2_0000_0000)],
            0x7fff_ffff_8000_0000,
        ),
        (
            // cdq; idiv rcx; mov rax, rdx; ret
            "cdq before idiv rcx, remainder",
            Isa::X86_64,
            vec![0x99, 0x48, 0xf7, 0xf9, 0x48, 0x89, 0xd0, 0xc3],
            &[(0, 0x8000_0000), (1, 0x2_0000_0000)],
            0x8000_0000,
        ),
        (
            // cqo; idiv ecx; ret: rax is positive, so edx:eax holds 0x80000000.
            "cqo before idiv ecx, quotient",
            Isa::X86_64,
            vec![0x48, 0x99, 0xf7, 0xf9, 0xc3],
            &[(0, 0x8000_0000), (1, 3)],
            715_827_882,
        ),
        (
            // cqo; idiv ecx; mov eax, edx; ret
            "cqo before idiv ecx, remainder",
            Isa::X86_64,
            vec![0x48, 0x99, 0xf7, 0xf9, 0x89, 0xd0, 0xc3],
            &[(0, 0x8000_0000), (1, 3)],
            2,
        ),
        (
            // cwd; idiv bl; ret: byte division uses ax, whatever dx holds.
            "cwd before idiv bl",
            Isa::X86_64,
            vec![0x66, 0x99, 0xf6, 0xfb, 0xc3],
            &[(0, 0x0107), (3, 3)],
            0x0257,
        ),
        (
            // xor dx, dx; div ecx; ret: the high half of edx stays.
            "xor dx before div ecx, quotient",
            Isa::X86_64,
            vec![0x66, 0x31, 0xd2, 0xf7, 0xf1, 0xc3],
            &[(0, 7), (1, 0x2_0000), (2, 0x1_00ff)],
            0x8000_0000,
        ),
        (
            // xor dx, dx; div ecx; mov eax, edx; ret
            "xor dx before div ecx, remainder",
            Isa::X86_64,
            vec![0x66, 0x31, 0xd2, 0xf7, 0xf1, 0x89, 0xd0, 0xc3],
            &[(0, 7), (1, 0x2_0000), (2, 0x1_00ff)],
            7,
        ),
        (
            // xor dl, dl; div ecx; ret
            "xor dl before div ecx, quotient",
            Isa::X86_64,
            vec![0x30, 0xd2, 0xf7, 0xf1, 0xc3],
            &[(0, 7), (1, 0x2_0000), (2, 0x1_00ff)],
            0x8000_0000,
        ),
        (
            // xor dl, dl; div ecx; mov eax, edx; ret
            "xor dl before div ecx, remainder",
            Isa::X86_64,
            vec![0x30, 0xd2, 0xf7, 0xf1, 0x89, 0xd0, 0xc3],
            &[(0, 7), (1, 0x2_0000), (2, 0x1_00ff)],
            7,
        ),
    ] {
        assert_eq!(returns(isa, code, registers), expected, "{name}");
    }
}

#[test]
fn rotations_and_byte_reversals_lift() {
    let x = 0x1122_3344_5566_7788;
    // mov rax, rdi; shrd rax, rsi, 8; ret
    let shrd = vec![0x48, 0x89, 0xf8, 0x48, 0x0f, 0xac, 0xf0, 0x08, 0xc3];
    assert_eq!(
        returns(Isa::X86_64, shrd, &[(7, x), (6, 0xaabb)]),
        0xbb11_2233_4455_6677
    );
    let ret = 0xd65f_03c0;
    let run_aarch64 = |word: u32, registers: &[(RegisterIndex, u64)]| {
        returns(Isa::AArch64, words(&[word, ret]), registers)
    };
    // ror x0, x1, #8
    assert_eq!(run_aarch64(0x93c1_2020, &[(1, x)]), 0x8811_2233_4455_6677);
    // orr x0, xzr, x1, ror #8
    assert_eq!(run_aarch64(0xaac1_23e0, &[(1, x)]), 0x8811_2233_4455_6677);
    // rorv w0, w1, w2
    assert_eq!(
        run_aarch64(0x1ac2_2c20, &[(1, 0x1234_5678), (2, 36)]),
        0x8123_4567
    );
    // rev x0, x1; rev16 w0, w1
    assert_eq!(run_aarch64(0xdac0_0c20, &[(1, x)]), 0x8877_6655_4433_2211);
    assert_eq!(run_aarch64(0x5ac0_0420, &[(1, 0x1122_3344)]), 0x2211_4433);
    // orn x0, x1, x2
    assert_eq!(run_aarch64(0xaa22_0020, &[(1, 0xf0), (2, !0x0f)]), 0xff);
}

#[test]
fn a_32_bit_cmpxchg_loads_the_accumulator_only_on_a_mismatch() {
    // mov rax, 0xfeed00000000000a; [lock] cmpxchg [rdi], esi; ret
    let registers = [(7, 0x100), (6, 42)];
    for lock in [false, true] {
        let mut code = vec![0x48, 0xb8, 0x0a, 0, 0, 0, 0, 0, 0xed, 0xfe];
        if lock {
            code.push(0xf0);
        }
        code.extend([0x0f, 0xb1, 0x37, 0xc3]);
        assert_eq!(
            returns_with(Isa::X86_64, code.clone(), &registers, &[(0x100, 10)]),
            0xfeed_0000_0000_000a,
            "lock {lock}"
        );
        assert_eq!(
            returns_with(Isa::X86_64, code, &registers, &[(0x100, 7)]),
            7,
            "lock {lock}"
        );
    }
}

#[test]
fn a_store_of_the_zero_register_is_kept() {
    // str wzr, [sp, #8]; ret
    let code = words(&[0xb900_0bff, 0xd65f_03c0]);
    let program = vlk_program::program::Program::new(Image::from_code(Isa::AArch64, 0, code));
    let mut ir = FunctionIr::single_block(Isa::AArch64, Vec::new());
    *ir.code.blocks = lift(&program, 0, 8, &FxHashSet::default()).expect("lifts");
    let slot = eval::stack_top(Isa::AArch64) + 8;
    let setup = eval::Setup {
        memory: &[(slot, u64::MAX)],
        step_limit: 100,
        ..Default::default()
    };
    let (_, memory) = eval::state_after(&ir, &setup).expect("runs");
    let bytes: Vec<u8> = (slot..slot + 8).map(|addr| memory[&addr]).collect();
    assert_eq!(
        bytes,
        [0, 0, 0, 0, 0xff, 0xff, 0xff, 0xff],
        "{}",
        ir.render()
    );
}

#[test]
fn shared_lifts_use_the_normalized_extra_target_set() {
    let program = vlk_program::program::Program::new(Image::from_code(
        Isa::X86_64,
        0,
        vec![0x89, 0xf8, 0x01, 0xf0, 0xc3],
    ));
    let summaries = |_| vlk_program::program::Summary::default();
    let plain =
        crate::analysis::lifts::lift_shared(&program, 0, 5, &summaries).expect("plain lift");
    let empty = crate::analysis::lifts::lift_shared_with_targets(
        &program,
        0,
        5,
        &FxHashSet::default(),
        &summaries,
    )
    .expect("empty targets");
    assert!(std::sync::Arc::ptr_eq(&plain, &empty));
    let first = crate::analysis::lifts::lift_shared_with_targets(
        &program,
        0,
        5,
        &FxHashSet::from_iter([2, 4]),
        &summaries,
    )
    .expect("first targets");
    let reordered = crate::analysis::lifts::lift_shared_with_targets(
        &program,
        0,
        5,
        &FxHashSet::from_iter([4, 2]),
        &summaries,
    )
    .expect("reordered targets");
    let different = crate::analysis::lifts::lift_shared_with_targets(
        &program,
        0,
        5,
        &FxHashSet::from_iter([4]),
        &summaries,
    )
    .expect("different targets");
    assert!(std::sync::Arc::ptr_eq(&first, &reordered));
    assert!(!std::sync::Arc::ptr_eq(&plain, &first));
    assert!(!std::sync::Arc::ptr_eq(&first, &different));
    assert!(first.iter().any(|block| block.start == 2));
    assert!(!different.iter().any(|block| block.start == 2));
    let again =
        crate::analysis::lifts::lift_shared(&program, 0, 5, &summaries).expect("plain cached lift");
    assert!(std::sync::Arc::ptr_eq(&plain, &again));
}

#[test]
fn shared_target_lifts_recheck_callees_outside_the_cache_lock() {
    let program = vlk_program::program::Program::new(Image::from_code(
        Isa::X86_64,
        0,
        vec![0xe8, 0x1b, 0, 0, 0, 0xc3],
    ));
    let summaries = |_| {
        // Would never return if the store were locked here.
        program.facts().lifts.forget_function(0x1000);
        vlk_program::program::Summary::default()
    };
    let targets = FxHashSet::from_iter([5]);
    let first =
        crate::analysis::lifts::lift_shared_with_targets(&program, 0, 6, &targets, &summaries)
            .expect("returning callee");
    let changed =
        crate::analysis::lifts::lift_shared_with_targets(&program, 0, 6, &targets, &|_| {
            vlk_program::program::Summary {
                noreturn: true,
                ..Default::default()
            }
        })
        .expect("changed callee");
    assert!(!std::sync::Arc::ptr_eq(&first, &changed));
    assert!(
        changed
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| matches!(&stmt.kind, StmtKind::Trap(_)))
    );
    let again =
        crate::analysis::lifts::lift_shared_with_targets(&program, 0, 6, &targets, &summaries)
            .expect("retained previous version");
    assert!(std::sync::Arc::ptr_eq(&first, &again));
}

#[test]
fn forgetting_a_function_drops_the_lift_without_summaries_too() {
    let code = vec![0xe8, 0x1b, 0, 0, 0, 0xc3];
    let size = code.len() as u64;
    let program = vlk_program::program::Program::new(Image::from_code(Isa::X86_64, 0, code));
    let unknown = |_| vlk_program::program::Summary::default();
    let plain = crate::analysis::lifts::lift_shared(&program, 0, size, &unknown).unwrap();
    program
        .facts()
        .lifts
        .forget(0, size + 1, &FxHashSet::default());
    let kept = crate::analysis::lifts::lift_shared(&program, 0, size, &unknown).unwrap();
    assert!(std::sync::Arc::ptr_eq(&plain, &kept));
    program.facts().lifts.forget(0, size, &FxHashSet::default());
    let anew = crate::analysis::lifts::lift_shared(&program, 0, size, &unknown).unwrap();
    assert!(!std::sync::Arc::ptr_eq(&plain, &anew));
    assert_eq!(format!("{plain:?}"), format!("{anew:?}"));
}

#[test]
fn caller_analysis_retains_the_lift_without_callee_summaries() {
    for (isa, code) in [
        (Isa::X86_64, vec![0xe8, 0x1b, 0, 0, 0, 0xc3]),
        (Isa::I386, vec![0xe8, 0x1b, 0, 0, 0, 0xc3]),
        (Isa::AArch64, vec![0x08, 0, 0, 0x94, 0xc0, 0x03, 0x5f, 0xd6]),
        (Isa::Arm32, vec![0x06, 0, 0, 0xeb, 0x1e, 0xff, 0x2f, 0xe1]),
        (Isa::RiscV64, vec![0xef, 0x00, 0xc0, 0x01, 0x67, 0x80, 0, 0]),
        // bal +28; nop; jr $ra; nop
        (
            Isa::Mips32,
            vec![6, 0, 0x11, 0x04, 0, 0, 0, 0, 8, 0, 0xe0, 0x03, 0, 0, 0, 0],
        ),
    ] {
        let size = code.len() as u64;
        let program = vlk_program::program::Program::new(Image::from_code(isa, 0, code));
        let unknown = |_| vlk_program::program::Summary::default();
        let first = crate::analysis::lifts::lift_shared(&program, 0, size, &unknown).unwrap();
        let convention = super::language_convention(program.image(), 0);
        for arity in 0..5 {
            let summaries = |_| vlk_program::program::Summary {
                arguments: Some(
                    vlk_program::program::Arguments::leading(convention, arity, 0).into(),
                ),
                ..Default::default()
            };
            let cached =
                crate::analysis::lifts::lift_shared(&program, 0, size, &summaries).unwrap();
            assert!(!std::sync::Arc::ptr_eq(&first, &cached), "{isa}");
            let uncached = crate::analysis::lifts::lift_with(
                &program,
                0,
                size,
                &FxHashSet::default(),
                &summaries,
            )
            .unwrap();
            assert_eq!(format!("{cached:?}"), format!("{uncached:?}"));
        }
        let again = crate::analysis::lifts::lift_shared(&program, 0, size, &unknown).unwrap();
        assert!(std::sync::Arc::ptr_eq(&first, &again), "{isa}");
    }
}

fn first_call(
    bytes: Vec<u8>,
    format: vlk_base::target::Format,
    summary: vlk_program::program::Summary,
) -> (vlk_types::types::CallKind, Option<Vec<Expr>>) {
    let len = bytes.len() as u64;
    let mut program = vlk_program::program::Program::new(Image::from_code(Isa::X86_64, 0, bytes));
    program.image_mut().format = format;
    program.image_mut().functions.insert(
        32,
        Function {
            addr: 32,
            size: None,
            size_estimated: false,
            name: None,
            aliases: Vec::new(),
            library: None,
            sources: Vec::new(),
        },
    );
    let blocks =
        crate::analysis::lifts::lift_shared(&program, 0, len, &|_| summary.clone()).unwrap();
    let Some(Call { kind, args, .. }) = blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .find(|stmt| matches!(&stmt.kind, StmtKind::Call(_)))
        .and_then(Stmt::call)
    else {
        panic!("a call");
    };
    (*kind, args.clone())
}

#[test]
fn unused_integer_positions_do_not_clear_floating_inputs() {
    let convention = vlk_types::types::Convention::SysV;
    let floats = &convention.float_arguments()[..2];
    let summary = vlk_program::program::Summary {
        arguments: Some(
            vlk_program::program::Arguments {
                read: Some(floats.iter().copied().collect()),
                ..vlk_program::program::Arguments::leading(convention, 1, 0).with_floats(floats)
            }
            .into(),
        ),
        ..Default::default()
    };
    let (_, args) = first_call(
        vec![0xe8, 0x1b, 0, 0, 0, 0xc3],
        vlk_base::target::Format::Elf,
        summary,
    );
    assert_eq!(
        args,
        Some(vec![Expr::number(0), Expr::reg(18, 64), Expr::reg(20, 64)])
    );
}

#[test]
fn tail_call_stack_arguments_are_read_past_the_return_address() {
    // A jump pushes nothing: the callee's first stack argument lies
    // where it lay on this function's entry.
    for (format, count, invoke_offset, tail_offset) in [
        (vlk_base::target::Format::Elf, 6, 0, 8),
        (vlk_base::target::Format::Pe, 4, 32, 40),
    ] {
        for (opcode, expected) in [(0xe8, invoke_offset), (0xe9, tail_offset)] {
            let convention = vlk_types::types::Convention::of(Isa::X86_64, format, false);
            let summary = vlk_program::program::Summary {
                arguments: Some(
                    vlk_program::program::Arguments::leading(convention, count, 1).into(),
                ),
                ..Default::default()
            };
            let (_, args) = first_call(vec![opcode, 0x1b, 0, 0, 0, 0xc3], format, summary);
            let args = args.expect("known arguments");
            assert_eq!(args.len(), count + 1);
            let wanted = Expr::load(
                Expr::bin(
                    vlk_ir::ir::BinOp::Add,
                    Expr::reg(4, 64),
                    Expr::number(expected),
                ),
                8,
            );
            assert_eq!(args.last(), Some(&wanted), "{opcode:#x}");
        }
    }
}

#[test]
fn a_string_compare_on_unknown_flags_reads_no_output_of_an_earlier_instruction() {
    // cpuid; repe cmpsb; ret, the compare saving flags nothing set before it.
    for isa in [Isa::X86_64, Isa::I386] {
        let code = vec![0x0f, 0xa2, 0xf3, 0xa6, 0xc3];
        let program = vlk_program::program::Program::new(Image::from_code(isa, 0, code));
        let blocks = lift(&program, 0, 5, &FxHashSet::default()).expect("lifts");
        let mut outputs = FxHashSet::default();
        let mut reads = 0;
        for stmt in blocks.iter().flat_map(|block| &block.stmts) {
            if let StmtKind::Machine {
                outputs: written, ..
            } = &stmt.kind
            {
                outputs.extend(written.iter().map(|output| output.index));
                continue;
            }
            reads += vlk_ir::ir::visit::statement_reads(stmt)
                .iter()
                .filter(|register| outputs.contains(register))
                .count();
        }
        // Each of the four outputs is read once, by the register it goes to.
        assert_eq!(reads, 4, "{isa:?}");
    }
}

fn blocks(code: Vec<u8>) -> Vec<vlk_ir::ir::Block> {
    let len = code.len() as u64;
    let program = vlk_program::program::Program::new(Image::from_code(Isa::X86_64, 0, code));
    lift(&program, 0, len, &FxHashSet::default()).expect("lifts")
}

#[test]
fn x87_widens_and_rounds_the_floats_it_moves() {
    let moved = |load: [u8; 2], store: [u8; 2], bits: u64, width: usize| {
        let code = [load.as_slice(), &store, &[0xc3]].concat();
        let memory = memory_after(code, &[(7, 0x1000), (6, 0x2000)], &[(0x1000, bits)]);
        let mut value = [0; 8];
        for (at, byte) in value.iter_mut().enumerate() {
            *byte = memory.get(&(0x2000 + at as u64)).copied().unwrap_or(0);
        }
        assert!(value[width..].iter().all(|byte| *byte == 0));
        u64::from_le_bytes(value)
    };
    let (fld32, fld64) = ([0xd9, 0x07], [0xdd, 0x07]);
    let (fstp32, fstp64) = ([0xd9, 0x1e], [0xdd, 0x1e]);
    for (bits, expected) in [
        (0x3ff8_0000_0000_0000, 0x3ff8_0000_0000_0000),
        (0x8000_0000_0000_0001, 0x8000_0000_0000_0001),
        // A signalling NaN becomes quiet.
        (0x7ff0_0000_0000_0001, 0x7ff8_0000_0000_0001),
    ] {
        assert_eq!(moved(fld64, fstp64, bits, 8), expected);
    }
    assert_eq!(moved(fld32, fstp32, 0xff80_0001, 4), 0xffc0_0001);
    assert_eq!(moved(fld32, fstp64, 0x3fc0_0000, 8), 0x3ff8_0000_0000_0000);
    // Halfway between two singles, to the even one, and just past halfway.
    assert_eq!(moved(fld64, fstp32, 0x3ff0_0000_1000_0000, 4), 0x3f80_0000);
    assert_eq!(moved(fld64, fstp32, 0x3ff0_0000_1000_0001, 4), 0x3f80_0001);
    assert_eq!(moved(fld64, fstp32, 0x47ef_ffff_f000_0000, 4), 0x7f80_0000);
}

#[test]
fn frndint_rounds_as_the_control_word_says() {
    // mov word [rsp - 8], control; fldcw [rsp - 8]; fld qword [rdi]; frndint;
    // fstp tbyte [rsi], which does not round; ret
    let two = (1 << 63, 0x4000);
    let three = (3 << 62, 0x4000);
    for (control, expected) in [
        (0x037fu16, two),
        (0x077f, two),
        (0x0b7f, three),
        (0x0f7f, two),
    ] {
        let [low, high] = control.to_le_bytes();
        let code = vec![
            0x66, 0xc7, 0x44, 0x24, 0xf8, low, high, 0xd9, 0x6c, 0x24, 0xf8, 0xdd, 0x07, 0xd9,
            0xfc, 0xdb, 0x3e, 0xc3,
        ];
        let memory = memory_after(
            code,
            &[(4, 0x8000), (7, 0x1000), (6, 0x2000)],
            &[(0x1000, 2.5f64.to_bits())],
        );
        let byte = |at: usize| memory.get(&(0x2000 + at as u64)).copied().unwrap_or(0);
        let stored = (
            u64::from_le_bytes(std::array::from_fn(byte)),
            u16::from_le_bytes([byte(8), byte(9)]),
        );
        assert_eq!(stored, expected, "{control:x}");
    }
}

#[test]
fn an_x87_store_is_left_unmodeled_where_the_rounding_may_be_another() {
    let unmodeled = |code: &[u8]| {
        blocks(code.to_vec())
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| matches!(&stmt.kind, StmtKind::Unsupported { text, .. } if text.starts_with("Fstp")))
    };
    // fld qword [rdi]; fstp dword [rsi]; ret
    assert!(!unmodeled(&[0xdd, 0x07, 0xd9, 0x1e, 0xc3]));
    // fldcw [rdx]; fld qword [rdi]; fstp dword [rsi]; ret
    assert!(unmodeled(&[0xd9, 0x2a, 0xdd, 0x07, 0xd9, 0x1e, 0xc3]));
    // The same with fstp tbyte [rsi], which does not round.
    assert!(!unmodeled(&[0xd9, 0x2a, 0xdd, 0x07, 0xdb, 0x3e, 0xc3]));
}

#[test]
fn an_unmodeled_x87_instruction_changes_the_registers_in_use() {
    use vlk_arch::arch::x86::{X87_STATUS, st};
    let written = |code: &[u8]| -> Vec<RegisterIndex> {
        blocks(code.to_vec())
            .iter()
            .flat_map(|block| &block.stmts)
            .filter_map(|stmt| match &stmt.kind {
                StmtKind::Unsupported { writes, .. } => writes.clone(),
                _ => None,
            })
            .next_back()
            .expect("an unmodeled instruction")
    };
    // How it rounds is not known after fldcw [rdx].
    let written = |code: &[u8]| written(&[&[0xd9, 0x2a], code].concat());
    let slots = |positions: std::ops::Range<u16>| -> Vec<RegisterIndex> {
        std::iter::once(X87_STATUS)
            .chain(positions.flat_map(|position| [st(position, false), st(position, true)]))
            .collect()
    };
    // fld1; fldz; fsin; ret
    assert_eq!(
        written(&[0xd9, 0xe8, 0xd9, 0xee, 0xd9, 0xfe, 0xc3]),
        slots(0..1)
    );
    // fld1; fldz; fyl2x; ret
    assert_eq!(
        written(&[0xd9, 0xe8, 0xd9, 0xee, 0xd9, 0xf1, 0xc3]),
        slots(0..2)
    );
    // fldpi; ret
    assert_eq!(written(&[0xd9, 0xeb, 0xc3]), slots(0..1));
    // fld1; fbstp tbyte [rdi]; ret: the pop empties the register.
    assert_eq!(written(&[0xd9, 0xe8, 0xdf, 0x37, 0xc3]), slots(0..1));
    // fsin; ret: of a value the function was not called with, by the ABI.
    assert_eq!(written(&[0xd9, 0xfe, 0xc3]), slots(0..1));
}

/// What each instruction leaves on the stack, the top first, as the operations named, and
/// what is noted of it.
#[test]
fn functions_the_x87_unit_approximates_are_named_as_such() {
    let sine = "approximate_sine";
    for (code, expected) in [
        (&[0xd9, 0xfe][..], &[sine][..]),
        (&[0xd9, 0xff], &["approximate_cosine"]),
        (&[0xd9, 0xfb], &["approximate_cosine", sine]),
        (&[0xd9, 0xf2], &["approximate_tangent"]),
        (&[0xd9, 0xf3], &["approximate_arc_tangent"]),
        (&[0xd9, 0xf1], &["approximate_times_logarithm"]),
        (&[0xd9, 0xf9], &["approximate_times_logarithm_of_next"]),
        (&[0xd9, 0xf0], &["approximate_power_less_one"]),
    ] {
        // fld1; fld tbyte [rdi]; the instruction; ret
        let code = [&[0xd9, 0xe8, 0xdb, 0x2f][..], code, &[0xc3]].concat();
        let blocks = blocks(code);
        let stmts: Vec<&Stmt> = blocks.iter().flat_map(|block| &block.stmts).collect();
        let unmodeled = |stmt: &&Stmt| matches!(&stmt.kind, StmtKind::Unsupported { .. });
        assert!(!stmts.iter().any(unmodeled), "{stmts:?}");
        let mut applied = std::collections::BTreeSet::new();
        for stmt in &stmts {
            let mut rest: Vec<&Expr> = stmt.operands().into_iter().collect();
            while let Some(expr) = rest.pop() {
                if let Expr::Apply { op, .. } = expr
                    && op.is_approximate()
                {
                    applied.insert(vlk_ir::ir::operation_name(*op));
                }
                rest.extend(vlk_ir::ir::visit::children(expr));
            }
        }
        let halves = expected
            .iter()
            .flat_map(|name| ["significand", "top"].map(|half| format!("extended_{name}_{half}")));
        assert_eq!(applied, halves.collect());
    }
}

/// `fninit` runs, and leaves the stack empty and arithmetic with all bits.
#[test]
fn a_reset_of_the_x87_unit_is_kept_and_followed() {
    use vlk_ir::ir::MachineInstruction;
    use vlk_ir::ir::x86::{Plain, System};
    // fldcw [rdx]; fninit; fnclex; fldpi; fstp dword [rdi]; ret
    let code = vec![
        0xd9, 0x2a, 0xdb, 0xe3, 0xdb, 0xe2, 0xd9, 0xeb, 0xd9, 0x1f, 0xc3,
    ];
    let blocks = blocks(code);
    let stmts: Vec<&Stmt> = blocks.iter().flat_map(|block| &block.stmts).collect();
    let machine: Vec<MachineInstruction> = stmts
        .iter()
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Machine { instruction, .. } => Some(*instruction),
            _ => None,
        })
        .collect();
    let plain = |of| MachineInstruction::X86System(System::Plain(of));
    assert_eq!(
        machine,
        [
            plain(Plain::ResetFloats),
            plain(Plain::ClearFloatExceptions)
        ]
    );
    let notes = stmts
        .iter()
        .filter(|stmt| matches!(&stmt.kind, StmtKind::Unsupported { .. }));
    assert_eq!(notes.count(), 1, "only that of fldcw");
}

#[test]
fn the_x87_status_word_holds_what_set_it_last_wherever_it_is_stored() {
    use vlk_arch::arch::x86::X87_STATUS;
    // fldz; fld1; fcompp or fxam; then fnstsw ax or fnstsw [rdi]; ret
    let compared = [0xd9, 0xee, 0xd9, 0xe8, 0xde, 0xd9];
    let examined = [0xd9, 0xee, 0xd9, 0xe8, 0xd9, 0xe5];
    for (set, store) in [
        (compared, &[0xdf, 0xe0][..]),
        (compared, &[0xdd, 0x3f]),
        (examined, &[0xdf, 0xe0]),
    ] {
        let code = [&set[..], store, &[0xc3]].concat();
        let blocks = blocks(code);
        let stmts: Vec<&Stmt> = blocks.iter().flat_map(|block| &block.stmts).collect();
        let unmodeled = |stmt: &&Stmt| matches!(&stmt.kind, StmtKind::Unsupported { .. });
        assert!(!stmts.iter().any(unmodeled), "{stmts:?}");
        let reads = |expr: &Expr| vlk_ir::ir::visit::count_register(expr, X87_STATUS) == 1;
        let stored = stmts
            .iter()
            .any(|stmt| stmt.operands().into_iter().any(reads));
        assert!(stored, "{stmts:?}");
    }
}

/// The low bit of the quotient stands in C1 until the next x87 instruction.
#[test]
fn the_x87_status_word_holds_the_quotient_of_a_remainder_just_taken() {
    use vlk_arch::arch::x86::X87_STATUS;
    // fldpi; fld1; fprem; then a wait, fxch or a jump to it before fnstsw ax; ret
    for (between, others) in [
        (&[][..], 0xb8ff_u64),
        (&[0x9b], 0xb8ff),
        (&[0xd9, 0xc9], 0xbaff),
        (&[0x74, 0x00], 0xbaff),
    ] {
        let code = [
            &[0xd9, 0xeb, 0xd9, 0xe8, 0xd9, 0xf8][..],
            between,
            &[0xdf, 0xe0, 0xc3],
        ]
        .concat();
        let blocks = blocks(code);
        let stored = blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .find_map(|stmt| match &stmt.kind {
                StmtKind::Assign { value, .. }
                    if vlk_ir::ir::visit::count_register(value, X87_STATUS) == 1 =>
                {
                    Some(format!("{value:?}"))
                }
                _ => None,
            })
            .expect("a stored status word");
        assert!(stored.contains(&others.to_string()), "{stored}");
    }
}

#[test]
fn what_only_an_unmodeled_x87_instruction_reads_is_dropped() {
    use vlk_arch::arch::x86::{ST0, X87_FLOATS};
    let kept = |code: &[u8]| -> Vec<bool> {
        let mut blocks = blocks(code.to_vec());
        crate::passes::x87::drop_unread(&mut blocks);
        blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .filter_map(|stmt| match &stmt.kind {
                StmtKind::Assign { dest, .. } if (ST0..X87_FLOATS).contains(&dest.index) => {
                    Some(true)
                }
                StmtKind::Assign { value, .. } => {
                    assert!(matches!(value, Expr::Load { .. }));
                    Some(false)
                }
                _ => None,
            })
            .collect()
    };
    // fldcw [rdx]; fld qword [rdi]; fsin; ret: the load is all that stays.
    assert_eq!(kept(&[0xd9, 0x2a, 0xdd, 0x07, 0xd9, 0xfe, 0xc3]), [false]);
    // fld qword [rdi]; fstp qword [rsi]; ret
    assert_eq!(kept(&[0xdd, 0x07, 0xdd, 0x1e, 0xc3]), [false, true, true]);
    // fld qword [rdi]; test eax, eax; je +2; fstp qword [rsi]; ret: read on
    // one way only.
    assert_eq!(
        kept(&[0xdd, 0x07, 0x85, 0xc0, 0x74, 0x02, 0xdd, 0x1e, 0xc3]),
        [false, true, true]
    );
}

#[test]
fn x87_moves_keep_the_extended_values_they_move() {
    let bytes = |memory: &std::collections::BTreeMap<u64, u8>, at: u64| -> Vec<u8> {
        (at..at + 10)
            .map(|address| memory.get(&address).copied().unwrap_or(0))
            .collect()
    };
    // fld tbyte [rdi]; fstp tbyte [rsi]; ret: the ten bytes are copied.
    let moved = memory_after(
        vec![0xdb, 0x2f, 0xdb, 0x3e, 0xc3],
        &[(7, 0x1000), (6, 0x2000)],
        &[
            (0x1000, 0x0123_4567_89ab_cdef),
            (0x1008, 0xffff_ffff_ffff_4004),
        ],
    );
    assert_eq!(
        bytes(&moved, 0x2000),
        [0xef, 0xcd, 0xab, 0x89, 0x67, 0x45, 0x23, 0x01, 0x04, 0x40]
    );
    // fld1; fldz; fxch st(1); fstp tbyte [rsi]; fstp tbyte [rsi+16]; ret:
    // the exchange puts the one on top.
    let exchanged = memory_after(
        vec![
            0xd9, 0xe8, 0xd9, 0xee, 0xd9, 0xc9, 0xdb, 0x3e, 0xdb, 0x7e, 0x10, 0xc3,
        ],
        &[(6, 0x2000)],
        &[],
    );
    assert_eq!(
        bytes(&exchanged, 0x2000),
        [0, 0, 0, 0, 0, 0, 0, 0x80, 0xff, 0x3f]
    );
    assert_eq!(bytes(&exchanged, 0x2010), [0; 10]);
    // fld1; fldz; fld st(1); fstp st(2); fstp tbyte [rsi]; fstp tbyte
    // [rsi+16]; ret: a copy of the one replaces the one, the zero stays.
    let copied = memory_after(
        vec![
            0xd9, 0xe8, 0xd9, 0xee, 0xd9, 0xc1, 0xdd, 0xda, 0xdb, 0x3e, 0xdb, 0x7e, 0x10, 0xc3,
        ],
        &[(6, 0x2000)],
        &[],
    );
    assert_eq!(bytes(&copied, 0x2000), [0; 10]);
    assert_eq!(
        bytes(&copied, 0x2010),
        [0, 0, 0, 0, 0, 0, 0, 0x80, 0xff, 0x3f]
    );
}

#[test]
fn a_counted_branch_counts_rcx_down_and_tests_it() {
    // mov rcx, rdi; xor eax, eax, before the rows' code.
    let counted = |code: &[u8]| [&[0x48, 0x89, 0xf9, 0x31, 0xc0], code].concat();
    // jcc +5; mov eax, 7; ret
    let skips = |branch: &[u8]| counted(&[branch, &[0x05, 0xb8, 7, 0, 0, 0, 0xc3]].concat());
    // add rax, rsi; loop
    let sum = counted(&[0x48, 0x01, 0xf0, 0xe2, 0xfb, 0xc3]);
    // add rax, rsi; loop with ecx as the counter
    let sum32 = counted(&[0x48, 0x01, 0xf0, 0x67, 0xe2, 0xfa, 0xc3]);
    // inc eax; cmp eax, 3; loopne
    let until = counted(&[0xff, 0xc0, 0x83, 0xf8, 3, 0xe0, 0xf9, 0xc3]);
    // inc eax; cmp eax, 3; loope
    let once = counted(&[0xff, 0xc0, 0x83, 0xf8, 3, 0xe1, 0xf9, 0xc3]);
    // inc eax; cmp eax, eax; loope
    let while_equal = counted(&[0xff, 0xc0, 0x39, 0xc0, 0xe1, 0xfa, 0xc3]);
    for (name, code, rdi, expected) in [
        ("loop", &sum, 3, 15),
        ("loop with ecx", &sum32, 1 << 32 | 2, 10),
        ("loopne ends on equality", &until, 10, 3),
        ("loopne ends on the count", &until, 2, 2),
        ("loope ends on inequality", &once, 10, 1),
        ("loope ends on the count", &while_equal, 4, 4),
        ("jrcxz of zero", &skips(&[0xe3]), 0, 0),
        ("jrcxz of a high bit", &skips(&[0xe3]), 1 << 32, 7),
        ("jecxz of a high bit", &skips(&[0x67, 0xe3]), 1 << 32, 0),
        ("jecxz of a low bit", &skips(&[0x67, 0xe3]), 1, 7),
    ] {
        assert_eq!(
            returns(Isa::X86_64, code.clone(), &[(7, rdi), (6, 5)]),
            expected,
            "{name}"
        );
    }
}

#[test]
fn a_counted_branch_on_unknown_flags_names_its_own_condition() {
    use vlk_ir::ir::Cond;
    // loope and loopne to themselves; ret: the branch out is taken where the
    // flags end the loop.
    for (opcode, ends) in [(0xe1, Cond::Ne), (0xe0, Cond::Eq)] {
        let found: Vec<_> = blocks(vec![opcode, 0xfe, 0xc3])
            .into_iter()
            .flat_map(|block| block.stmts)
            .filter_map(|stmt| match stmt.kind {
                StmtKind::BrifFlags { cond, target, .. } => Some((cond, target)),
                _ => None,
            })
            .collect();
        assert_eq!(found, [(ends, 2)], "{opcode:#x}");
    }
}

#[test]
fn a_parity_branch_on_unknown_flags_reads_the_flags() {
    use vlk_ir::ir::{BinOp, Cond, MachineInstruction};
    // jp +1; ret; ret, and jnp.
    for (opcode, expected) in [(0x7a, Cond::Ne), (0x7b, Cond::Eq)] {
        let blocks = blocks(vec![opcode, 0x01, 0xc3, 0xc3]);
        let [
            Stmt {
                kind:
                    StmtKind::Machine {
                        instruction: MachineInstruction::ReadFlags,
                        outputs,
                        ..
                    },
                ..
            },
            Stmt {
                kind: StmtKind::Brif { cond, lhs, .. },
                ..
            },
        ] = blocks[0].stmts.as_slice()
        else {
            panic!("{:?}", blocks[0].stmts);
        };
        assert_eq!(*cond, expected);
        assert_eq!(
            *lhs,
            Expr::bin(BinOp::And, Expr::reg(outputs[0].index, 64), Expr::number(4))
        );
    }
}

#[test]
fn a_division_at_a_join_reads_the_high_half_each_path_left() {
    // mov rax, rdi; test rsi, rsi; je +5; mov rdx, rcx; jmp +2;
    // xor edx, edx; div r8; ret
    let code = [
        0x48, 0x89, 0xf8, 0x48, 0x85, 0xf6, 0x74, 0x05, 0x48, 0x89, 0xca, 0xeb, 0x02, 0x31, 0xd2,
        0x49, 0xf7, 0xf0, 0xc3,
    ];
    for (rsi, expected) in [(0, 0), (1, 2)] {
        let registers = [(7, 4), (6, rsi), (1, 1), (8, 1 << 63)];
        assert_eq!(
            returns(Isa::X86_64, code.to_vec(), &registers),
            expected,
            "{rsi}"
        );
    }
}

#[test]
fn a_fence_stays_a_statement() {
    use vlk_ir::ir::{MachineInstruction, Ordering};
    // mfence, lfence, sfence; ret
    for (code, expected) in [
        (
            [0x0f, 0xae, 0xf0, 0xc3],
            MachineInstruction::Fence(Ordering::SeqCst),
        ),
        (
            [0x0f, 0xae, 0xe8, 0xc3],
            MachineInstruction::X86Fence { stores: false },
        ),
        (
            [0x0f, 0xae, 0xf8, 0xc3],
            MachineInstruction::X86Fence { stores: true },
        ),
    ] {
        let blocks = blocks(code.to_vec());
        assert!(
            matches!(&blocks[0].stmts[..],
                [Stmt { kind: StmtKind::Machine { instruction, .. }, .. }, Stmt { kind: StmtKind::Ret { .. }, .. }] if *instruction == expected),
            "{:?}",
            blocks[0].stmts
        );
        assert!(vlk_ir::ir::memory::memory_ordering_barrier(
            &blocks[0].stmts[0]
        ));
    }
}

#[test]
fn an_instruction_that_leaves_the_function_ends_its_block() {
    use vlk_base::target::Format;
    use vlk_ir::ir::MachineInstruction;
    use vlk_ir::ir::x86::{Call, Plain, System};
    let ends = |code: &[u8], format: Format| -> Vec<Stmt> {
        let mut image = Image::from_code(Isa::X86_64, 0, code.to_vec());
        image.format = format;
        let program = vlk_program::program::Program::new(image);
        let blocks =
            crate::analysis::lifts::lift(&program, 0, code.len() as u64, &FxHashSet::default())
                .expect("lifts");
        blocks[0].stmts.clone()
    };
    // iret, iretd, iretq, sysretd, sysretq, sysexit, sysexitq; ret
    for code in [
        &[0x66, 0xcf, 0xc3][..],
        &[0xcf, 0xc3],
        &[0x48, 0xcf, 0xc3],
        &[0x0f, 0x07, 0xc3],
        &[0x48, 0x0f, 0x07, 0xc3],
        &[0x0f, 0x35, 0xc3],
        &[0x48, 0x0f, 0x35, 0xc3],
    ] {
        let stmts = ends(code, Format::Elf);
        assert!(
            matches!(
                stmts[..],
                [Stmt {
                    kind: StmtKind::ExceptionReturn,
                    ..
                }]
            ),
            "{code:x?}: {stmts:?}"
        );
    }
    // retf; ret
    let stmts = ends(&[0xcb, 0xc3], Format::Elf);
    assert!(
        matches!(
            stmts[..],
            [Stmt {
                kind: StmtKind::Ret { .. },
                ..
            }]
        ),
        "{stmts:?}"
    );
    // int 0x29; ret
    let stmts = ends(&[0xcd, 0x29, 0xc3], Format::Pe);
    assert!(
        matches!(
            stmts[..],
            [Stmt {
                kind: StmtKind::Trap(_),
                ..
            }]
        ),
        "{stmts:?}"
    );
    let stmts = ends(&[0xcd, 0x29, 0xc3], Format::Elf);
    assert!(
        matches!(
            stmts[..],
            [
                Stmt {
                    kind: StmtKind::Machine {
                        instruction: MachineInstruction::X86System(System::Call(Call::Interrupt(
                            0x29
                        ))),
                        ..
                    },
                    ..
                },
                Stmt {
                    kind: StmtKind::Unsupported { .. },
                    ..
                },
                Stmt {
                    kind: StmtKind::Ret { .. },
                    ..
                }
            ]
        ),
        "{stmts:?}"
    );
    // hlt; ret, then sti; hlt; ret
    let stmts = ends(&[0xf4, 0xc3], Format::Elf);
    assert!(
        matches!(
            stmts[..],
            [Stmt {
                kind: StmtKind::Trap(_),
                ..
            }]
        ),
        "{stmts:?}"
    );
    let stmts = ends(&[0xfb, 0xf4, 0xc3], Format::Elf);
    assert!(
        matches!(
            stmts[..],
            [
                Stmt {
                    kind: StmtKind::Machine {
                        instruction: MachineInstruction::X86System(System::Plain(
                            Plain::EnableInterrupts
                        )),
                        ..
                    },
                    ..
                },
                Stmt {
                    kind: StmtKind::Machine {
                        instruction: MachineInstruction::X86System(System::Plain(Plain::Wait)),
                        ..
                    },
                    ..
                },
                Stmt {
                    kind: StmtKind::Ret { .. },
                    ..
                }
            ]
        ),
        "{stmts:?}"
    );
}

#[test]
fn an_x87_comparison_into_the_flags_keeps_the_status_word() {
    // fldz; fld1; fcom st1; fcomi st0, st0; fnstsw ax; ret: 1 is above 0, so
    // C0, C2 and C3 are clear, where the equal operands of fcomi would set C3.
    let code = vec![
        0xd9, 0xee, 0xd9, 0xe8, 0xd8, 0xd1, 0xdb, 0xf0, 0xdf, 0xe0, 0xc3,
    ];
    let mut stored = Vec::new();
    let mut status = Vec::new();
    for stmt in blocks(code).into_iter().flat_map(|block| block.stmts) {
        if let StmtKind::Assign { dest, value, .. } = stmt.kind {
            if dest.index == vlk_arch::arch::x86::X87_STATUS {
                status.push(value);
            } else if vlk_ir::ir::visit::count_register(&value, vlk_arch::arch::x86::X87_STATUS) > 0
            {
                stored.push(status.len());
            }
        }
    }
    assert_eq!((status.len(), stored), (1, vec![1]));
}

#[test]
fn constants_among_carried_flags_keep_the_width_of_the_operation() {
    // cmp rdi, 1 and or rdi, -1, whose result is a constant, at each width; both leave a
    // negative result without carry or overflow.
    let operations: [(u32, [&[u8]; 2]); 4] = [
        (8, [&[0x40, 0x80, 0xff, 1], &[0x40, 0x80, 0xcf, 0xff]]),
        (16, [&[0x66, 0x83, 0xff, 1], &[0x66, 0x83, 0xcf, 0xff]]),
        (32, [&[0x83, 0xff, 1], &[0x83, 0xcf, 0xff]]),
        (64, [&[0x48, 0x83, 0xff, 1], &[0x48, 0x83, 0xcf, 0xff]]),
    ];
    for (width, operations) in operations {
        for operation in operations {
            for (condition, expected) in [(0x78, 1), (0x7c, 1), (0x7f, 0), (0x72, 0)] {
                // jmp +0; j<cc> +6; mov eax, 0; ret; mov eax, 1; ret
                let rest = [
                    0xeb, 0, condition, 6, 0xb8, 0, 0, 0, 0, 0xc3, 0xb8, 1, 0, 0, 0, 0xc3,
                ];
                let registers = [(7, 1 << (width - 1) | 2)];
                assert_eq!(
                    returns(Isa::X86_64, [operation, &rest].concat(), &registers),
                    expected,
                    "{width} {operation:02x?} {condition:#x}"
                );
            }
        }
    }
}

#[test]
fn a_join_passes_the_flags_that_each_way_knows() {
    // test esi, esi; je +3; stc; jmp +2; cmp edi, ecx; setc al; movzx eax, al; ret:
    // one way knows only the carry of stc and what test defines, which leaves the adjust
    // flag undefined.
    let code = [
        0x85, 0xf6, 0x74, 0x03, 0xf9, 0xeb, 0x02, 0x39, 0xcf, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0,
        0xc3,
    ];
    for (rsi, rdi, expected) in [(1, 5, 1), (0, 5, 0), (0, 1, 1)] {
        let registers = [(6, rsi), (7, rdi), (1, 3)];
        assert_eq!(
            returns(Isa::X86_64, code.to_vec(), &registers),
            expected,
            "{rsi} {rdi}"
        );
    }
}

/// `eax` and the flags as the manual changes them, one bit of a count at a time.
struct Flagged {
    eax: u32,
    flags: u16,
    /// The flags the manual defines whatever the count in `cl` is.
    defined: u16,
}

impl Flagged {
    fn set(&mut self, flag: u16, on: bool) {
        self.flags = self.flags & !flag | if on { flag } else { 0 };
    }

    fn result(&mut self) {
        use super::flags::{PARITY, SIGN, ZERO};
        self.set(ZERO, self.eax == 0);
        self.set(SIGN, self.eax >> 31 == 1);
        self.set(PARITY, (self.eax as u8).count_ones().is_multiple_of(2));
    }

    fn compare(&mut self, with: u32) {
        use super::flags::{ADJUST, ALL, CARRY, OVERFLOW};
        let (a, result) = (self.eax, self.eax.wrapping_sub(with));
        self.eax = result;
        self.result();
        self.eax = a;
        self.set(CARRY, a < with);
        self.set(ADJUST, a & 0xf < with & 0xf);
        self.set(OVERFLOW, (a as i32).checked_sub(with as i32).is_none());
        self.defined = ALL;
    }

    fn add(&mut self, value: u32) {
        use super::flags::{ADJUST, ALL, CARRY, OVERFLOW};
        let before = self.eax;
        self.eax = before.wrapping_add(value);
        self.result();
        // Only `inc` and `dec` use this, and both keep the carry.
        self.set(ADJUST, (before ^ value ^ self.eax) & 0x10 != 0);
        self.set(
            OVERFLOW,
            (before as i32).checked_add(value as i32).is_none(),
        );
        self.defined |= ALL & !CARRY;
    }

    /// The shift or rotate that the `reg` field of its operand byte names.
    fn shift(&mut self, reg: u8, count: u32, variable: bool) {
        use super::flags::{ADJUST, CARRY, OVERFLOW, PARITY, SIGN, ZERO};
        let count = count & 31;
        let (rotate, before) = (reg < 4, self.defined);
        for _ in 0..count {
            let (low, high) = (self.eax & 1, self.eax >> 31);
            let carry = u32::from(self.flags & CARRY != 0);
            let (value, out) = match reg {
                0 => (self.eax << 1 | high, high),
                1 => (self.eax >> 1 | low << 31, low),
                2 => (self.eax << 1 | carry, high),
                3 => (self.eax >> 1 | carry << 31, low),
                4 => (self.eax << 1, high),
                5 => (self.eax >> 1, low),
                _ => (self.eax >> 1 | high << 31, low),
            };
            let changed = (value ^ self.eax) >> 31 == 1;
            self.eax = value;
            self.set(CARRY, out == 1);
            self.set(OVERFLOW, changed);
        }
        if !rotate && count != 0 {
            self.result();
        }
        if count == 0 && !variable {
            return;
        }
        self.defined |= CARRY;
        if !rotate {
            self.defined = self.defined & !ADJUST | ZERO | SIGN | PARITY;
        }
        if variable {
            self.defined &= before & !OVERFLOW;
        } else if count == 1 {
            self.defined |= OVERFLOW;
        } else {
            self.defined &= !OVERFLOW;
        }
    }

    fn holds(&self, code: u8) -> (u16, bool) {
        use super::flags::{CARRY, OVERFLOW, PARITY, SIGN, ZERO};
        let is = |flag| self.flags & flag != 0;
        let less = is(SIGN) != is(OVERFLOW);
        let (read, holds) = match code >> 1 {
            0 => (OVERFLOW, is(OVERFLOW)),
            1 => (CARRY, is(CARRY)),
            2 => (ZERO, is(ZERO)),
            3 => (CARRY | ZERO, is(CARRY) || is(ZERO)),
            4 => (SIGN, is(SIGN)),
            5 => (PARITY, is(PARITY)),
            6 => (SIGN | OVERFLOW, less),
            _ => (ZERO | SIGN | OVERFLOW, is(ZERO) || less),
        };
        (read, holds != (code & 1 == 1))
    }
}

/// Instructions that set some flags leave the others as those before them did, in one
/// block and across two.
#[test]
fn flags_an_instruction_leaves_alone_stay_known() {
    use super::flags::{ALL, CARRY, ZERO};
    use vlk_eval::eval::hash;
    const EDGES: [u32; 6] = [0, 1, 0x7fff_ffff, 0x8000_0000, 0xffff_ffff, 0x10];
    for seed in 0..2_000 {
        let pick = |key: u64| {
            let random = hash(seed, key);
            match random % 3 {
                0 => EDGES[(random >> 8) as usize % EDGES.len()],
                _ => (random >> 8) as u32,
            }
        };
        let (ebx, ecx) = (pick(1), (hash(seed, 2) % 40) as u32);
        let mut state = Flagged {
            eax: pick(3),
            flags: 0,
            defined: 0,
        };
        let registers = [
            (0, u64::from(state.eax)),
            (1, u64::from(ecx)),
            (3, u64::from(ebx)),
        ];
        let mut code = vec![0x39, 0xd8]; // cmp eax, ebx
        state.compare(ebx);
        for step in 0..1 + hash(seed, 4) % 6 {
            let choice = hash(seed, 0x10 + step);
            let (kind, reg) = (
                choice % 8,
                [0, 1, 2, 3, 4, 5, 7][(choice >> 8) as usize % 7],
            );
            match kind {
                0 => {
                    let (opcode, carry) = [
                        (0xf8, false),
                        (0xf9, true),
                        (0xf5, state.flags & CARRY == 0),
                    ][(choice >> 16) as usize % 3];
                    code.push(opcode);
                    state.set(CARRY, carry);
                    state.defined |= CARRY;
                }
                1 => {
                    code.extend([0xff, 0xc0]); // inc eax
                    state.add(1);
                }
                2 => {
                    code.extend([0xff, 0xc8]); // dec eax
                    state.add(u32::MAX);
                }
                3 => {
                    let bit = (choice >> 16) as u8 & 31;
                    code.extend([0x0f, 0xba, 0xe0, bit]); // bt eax, bit
                    state.set(CARRY, state.eax >> bit & 1 == 1);
                    state.defined = state.defined & ZERO | CARRY;
                }
                4 => {
                    code.extend([0xd1, 0xc0 | reg << 3]);
                    state.shift(reg, 1, false);
                }
                5 => {
                    let count = (choice >> 16) as u8 & 31;
                    code.extend([0xc1, 0xc0 | reg << 3, count]);
                    state.shift(reg, count.into(), false);
                }
                _ => {
                    code.extend([0xd3, 0xc0 | reg << 3]);
                    state.shift(reg, ecx, true);
                }
            }
        }
        if hash(seed, 5) & 1 == 1 {
            code.extend([0xeb, 0]); // jmp to the next instruction
        }
        assert_eq!(state.defined & !ALL, 0);
        for condition in 0..16 {
            let (read, expected) = state.holds(condition);
            if read & !state.defined != 0 {
                continue;
            }
            // j<cc> +6; mov eax, 0; ret; mov eax, 1; ret
            let tail = [
                0x70 | condition,
                6,
                0xb8,
                0,
                0,
                0,
                0,
                0xc3,
                0xb8,
                1,
                0,
                0,
                0,
                0xc3,
            ];
            let code = [code.as_slice(), &tail].concat();
            assert_eq!(
                returns(Isa::X86_64, code.clone(), &registers),
                u64::from(expected),
                "condition {condition} after {code:02x?} of {registers:x?}"
            );
        }
    }
}

/// The number, which later passes know, says how many registers a system call reads.
#[test]
fn a_system_call_leaves_its_arguments_to_its_number() {
    // syscall; ret, and int 0x80; ret
    for (isa, code) in [
        (Isa::X86_64, [0x0f, 0x05, 0xc3]),
        (Isa::I386, [0xcd, 0x80, 0xc3]),
    ] {
        let program = vlk_program::program::Program::new(Image::from_code(isa, 0, code.to_vec()));
        let blocks = lift(&program, 0, 3, &FxHashSet::default()).expect("lifts");
        let calls: Vec<_> = blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .filter_map(|stmt| match &stmt.kind {
                StmtKind::Call(call) => Some(&call.args),
                _ => None,
            })
            .collect();
        assert_eq!(calls, [&None], "{isa:?}");
    }
}

#[test]
fn only_the_lift_for_a_run_notes_where_calls_and_returns_go() {
    let notes = |code: &[u8], run: bool| {
        let len = code.len() as u64;
        let program =
            vlk_program::program::Program::new(Image::from_code(Isa::X86_64, 0, code.to_vec()));
        let blocks = if run {
            super::lift_for_execution(&program, 0, len, &FxHashSet::default())
        } else {
            lift(&program, 0, len, &FxHashSet::default())
        };
        let mut notes = Vec::new();
        for stmt in blocks.expect("lifts").iter().flat_map(|b| &b.stmts) {
            match &stmt.kind {
                StmtKind::Call(call) => notes.push(call.next),
                StmtKind::Ret { instruction, .. } => {
                    notes.push(instruction.as_ref().map(|by| u64::from(by.released)));
                }
                StmtKind::Trap(trap) => {
                    notes.push((*trap == vlk_ir::ir::Trap::Breakpoint).then_some(3));
                }
                _ => {}
            }
        }
        notes
    };
    // call 0; ret
    let call = [0xe8, 0xfb, 0xff, 0xff, 0xff, 0xc3];
    assert_eq!(notes(&call, true), [Some(5), Some(0)]);
    assert_eq!(notes(&call, false), [None, None]);
    // ret 8
    assert_eq!(notes(&[0xc2, 8, 0], true), [Some(8)]);
    // int3; ud2
    assert_eq!(notes(&[0xcc], true), [Some(3)]);
    assert_eq!(notes(&[0x0f, 0x0b], true), [None]);
}

#[test]
fn the_lift_for_a_run_notes_where_a_return_finds_its_target() {
    let targets = |isa, code: Vec<u8>| {
        let len = code.len() as u64;
        let program = vlk_program::program::Program::new(Image::from_code(isa, 0, code));
        super::lift_for_execution(&program, 0, len, &FxHashSet::default())
            .expect("lifts")
            .into_iter()
            .flat_map(|block| block.stmts)
            .filter_map(|stmt| match stmt.kind {
                StmtKind::Ret { instruction, .. } => Some(instruction.expect("noted").target),
                _ => None,
            })
            .collect::<Vec<_>>()
    };
    let word = |code: u32| code.to_le_bytes().to_vec();
    // ret; ret x5; retaa
    for (code, target) in [
        (0xd65f_03c0, Some(Expr::reg(30, 64))),
        (0xd65f_00a0, Some(Expr::reg(5, 64))),
        (0xd65f_0bff, None),
    ] {
        assert_eq!(targets(Isa::AArch64, word(code)), [target], "{code:#x}");
    }
    let from = |offset: i64| {
        let address = Expr::bin(
            vlk_ir::ir::BinOp::Add,
            Expr::reg(13, 32),
            Expr::number(offset as u64),
        );
        Some(Expr::load(super::arm32::low(address), 4))
    };
    for (code, target) in [
        // bx lr
        (0xe12f_ff1e, Some(Expr::reg(14, 32))),
        // ldr pc, [sp], #8
        (0xe49d_f008, from(-8)),
        // pop {r4, pc}
        (0xe8bd_8010, from(-4)),
        // ldmib sp!, {r4, pc}
        (0xe9bd_8010, from(0)),
        // ldm sp, {r4, pc}
        (0xe89d_8010, from(4)),
        // ldm sp, {r4, sp, pc}
        (0xe89d_a010, None),
    ] {
        assert_eq!(targets(Isa::Arm32, word(code)), [target], "{code:#x}");
    }
}

#[test]
fn an_address_beside_the_instruction_lies_in_the_segment_too() {
    // mov rax, fs:[rip + 0x100]; ret, and lea with the same operand, which takes the
    // offset alone.
    for (opcode, expected) in [(0x8b, 0x55), (0x8d, 0x108)] {
        let code = vec![0x64, 0x48, opcode, 0x05, 0, 1, 0, 0, 0xc3];
        let registers = [(vlk_arch::arch::x86::FS_BASE, 0x1000)];
        assert_eq!(
            returns_with(Isa::X86_64, code, &registers, &[(0x1108, 0x55)]),
            expected
        );
    }
}

#[test]
fn landing_marks_of_either_width_change_nothing() {
    for mark in [0xfa, 0xfb] {
        // endbr64 or endbr32; mov eax, 1; ret
        let code = vec![0xf3, 0x0f, 0x1e, mark, 0xb8, 1, 0, 0, 0, 0xc3];
        assert_eq!(returns(Isa::X86_64, code.clone(), &[]), 1);
        assert_eq!(returns(Isa::I386, code, &[]), 1);
    }
}

#[test]
fn an_exchange_of_a_register_with_itself_writes_it() {
    let junk = 0xfeed_0000_0000_0000;
    // xchg eax, eax; ret
    let exchanged = vec![0x87, 0xc0, 0xc3];
    assert_eq!(returns(Isa::X86_64, exchanged, &[(0, junk | 10)]), 10);
    // cmpxchg eax, ecx; sete dl; movzx edx, dl; shl rdx, 32; or rax, rdx; ret
    let compared = vec![
        0x0f, 0xb1, 0xc8, 0x0f, 0x94, 0xc2, 0x0f, 0xb6, 0xd2, 0x48, 0xc1, 0xe2, 0x20, 0x48, 0x09,
        0xd0, 0xc3,
    ];
    assert_eq!(
        returns(Isa::X86_64, compared, &[(0, junk | 5), (1, 9)]),
        1 << 32 | 9
    );
}

#[test]
fn a_system_call_keeps_the_wide_registers() {
    // vmovdqa64 zmm16, zmm0; syscall or call rax; vmovdqa64 zmm0, zmm16; ret
    let lost = |call: [u8; 2]| {
        let code = [
            &[0x62, 0xe1, 0xfd, 0x48, 0x6f, 0xc0][..],
            &call,
            &[0x62, 0xb1, 0xfd, 0x48, 0x6f, 0xc0, 0xc3],
        ]
        .concat();
        let undefined = Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new());
        blocks(code)
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| matches!(&stmt.kind, StmtKind::Assign { value, .. } if *value == undefined))
    };
    assert!(!lost([0x0f, 0x05]));
    assert!(lost([0xff, 0xd0]));
}

#[test]
fn an_i386_offset_in_a_segment_may_lie_below_its_base() {
    let base = (vlk_arch::arch::x86::GS_BASE, 0x1000);
    // mov eax, gs:[0xfffffffc]; ret, and mov eax, gs:[eax]; ret
    for (code, offset) in [
        (vec![0x65, 0xa1, 0xfc, 0xff, 0xff, 0xff, 0xc3], 0),
        (vec![0x65, 0x8b, 0x00, 0xc3], 0xffff_fffc),
    ] {
        let read = returns_with(Isa::I386, code, &[base, (0, offset)], &[(0xffc, 0x55)]);
        assert_eq!(read as u32, 0x55);
    }
}

/// An instruction reads its operand in memory once, whatever it uses it for, and so do
/// those that ask about the flags a comparison of it leaves.
#[test]
fn an_x86_instruction_reads_its_operand_in_memory_once() {
    let loads = |code: &[u8]| -> usize {
        let blocks = blocks(code.to_vec());
        let stmts = blocks.iter().flat_map(|block| &block.stmts);
        stmts
            .map(|stmt| vlk_ir::ir::visit::statement_loads(stmt).len())
            .sum()
    };
    for (name, code) in [
        ("inc dword [rdi]", &[0xff, 0x07, 0xc3][..]),
        ("neg dword [rdi]", &[0xf7, 0x1f, 0xc3]),
        ("add dword [rdi], eax; jo", &[0x01, 0x07, 0x70, 0x00, 0xc3]),
        ("add eax, [rdi]; jz", &[0x03, 0x07, 0x74, 0x00, 0xc3]),
        ("shl dword [rdi], cl", &[0xd3, 0x27, 0xc3]),
        ("div dword [rdi]", &[0xf7, 0x37, 0xc3]),
        (
            "cmp dword [rdi], 5; setl al; setg cl",
            &[0x83, 0x3f, 0x05, 0x0f, 0x9c, 0xc0, 0x0f, 0x9f, 0xc1, 0xc3],
        ),
        (
            "cmp dword [rdi], 5; jl; jg",
            &[0x83, 0x3f, 0x05, 0x7c, 0x03, 0x7f, 0x01, 0x90, 0xc3],
        ),
    ] {
        assert_eq!(loads(code), 1, "{name}");
    }
    // Two instructions read twice, and one whose flags nothing asks about reads nothing.
    assert_eq!(loads(&[0x8b, 0x07, 0x03, 0x07, 0xc3]), 2);
    assert_eq!(loads(&[0x83, 0x3f, 0x05, 0xc3]), 0);
}
