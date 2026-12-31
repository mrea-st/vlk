use vlk_base::target::Isa;
use vlk_ir::ir::visit::children;
use vlk_ir::ir::{Expr, FunctionIr, Operation, RoundedOperation, Rounding, StmtKind};
use vlk_types::types::Precision;

use crate::lift::testing;

/// The additions of the code, in order, each by how it rounds: none where the
/// instruction is left as it is.
fn additions(isa: Isa, words: &[u32]) -> (Vec<Option<Rounding>>, FunctionIr) {
    fn collect(expr: &Expr, found: &mut Vec<Option<Rounding>>) {
        match expr {
            Expr::Apply {
                op: Operation::FloatAdd(Precision::Double),
                ..
            } => found.push(Some(Rounding::NearestEven)),
            Expr::Apply {
                op:
                    Operation::Rounded {
                        operation: RoundedOperation::Add(Precision::Double),
                        rounding,
                    },
                ..
            } => found.push(Some(*rounding)),
            _ => {}
        }
        for child in children(expr) {
            collect(child, found);
        }
    }
    let bytes = words
        .iter()
        .flat_map(|word| match isa {
            Isa::PowerPc => word.to_be_bytes(),
            _ => word.to_le_bytes(),
        })
        .collect();
    let ir = testing::lifted(isa, bytes);
    let mut found = Vec::new();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        if matches!(&stmt.kind, StmtKind::Unsupported { text, .. } if text.to_lowercase().contains("add"))
        {
            found.push(None);
        }
        for operand in stmt.operands() {
            collect(operand, &mut found);
        }
    }
    (found, ir)
}

const ZERO_THEN_NEAREST: [Option<Rounding>; 2] =
    [Some(Rounding::TowardZero), Some(Rounding::NearestEven)];

#[test]
fn arithmetic_rounds_as_the_control_register_says_until_it_is_restored() {
    for (isa, words) in [
        // cfc1 $v0, $31; ori $at, $v0, 3; xori $at, $at, 2; ctc1 $at, $31;
        // add.d $f0, $f12, $f14; ctc1 $v0, $31; add.d $f0, $f12, $f14; jr $ra; nop
        (
            Isa::Mips32,
            &[
                0x4442_f800,
                0x3441_0003,
                0x3821_0002,
                0x44c1_f800,
                0x462e_6000,
                0x44c2_f800,
                0x462e_6000,
                0x03e0_0008,
                0,
            ][..],
        ),
        // csrrwi a0, frm, 1; beqz a1, +8; addi a2, a2, 1; fadd.d fa0, fa0, fa1;
        // csrw frm, a0; fadd.d fa0, fa0, fa1; ret
        (
            Isa::RiscV64,
            &[
                0x0020_d573,
                0x0005_8463,
                0x0016_0613,
                0x02b5_7553,
                0x0025_1073,
                0x02b5_7553,
                0x0000_8067,
            ],
        ),
        // mffs 0; mtfsb1 31; mtfsb0 30; fadd 1, 1, 2; mtfsf 255, 0; fadd 1, 1, 2; blr
        (
            Isa::PowerPc,
            &[
                0xfc00_048e,
                0xffe0_004c,
                0xffc0_008c,
                0xfc21_102a,
                0xfdfe_058e,
                0xfc21_102a,
                0x4e80_0020,
            ],
        ),
        // mrs x8, fpcr; orr x9, x8, #0xc00000; msr fpcr, x9; fadd d0, d0, d1;
        // msr fpcr, x8; fadd d0, d0, d1; ret
        (
            Isa::AArch64,
            &[
                0xd53b_4408,
                0xb26a_0509,
                0xd51b_4409,
                0x1e61_2800,
                0xd51b_4408,
                0x1e61_2800,
                0xd65f_03c0,
            ],
        ),
    ] {
        let (found, ir) = additions(isa, words);
        assert_eq!(found, ZERO_THEN_NEAREST, "{isa:?}: {}", ir.render());
    }
}

/// The words of x86 code, filled up behind its return.
fn padded(code: &[&[u8]]) -> Vec<u32> {
    let mut bytes = code.concat();
    bytes.resize(bytes.len().next_multiple_of(4), 0x90);
    let words = bytes.as_chunks::<4>().0;
    words.iter().copied().map(u32::from_le_bytes).collect()
}

const ADDSD: &[u8] = &[0xf2, 0x0f, 0x58, 0xc1];

#[test]
fn the_mode_of_sse_arithmetic_passes_through_memory() {
    let changed = padded(&[
        &[0x0f, 0xae, 0x5c, 0x24, 0xfc], // stmxcsr [rsp - 4]
        &[0x8b, 0x44, 0x24, 0xfc],       // mov eax, [rsp - 4]
        &[0x0d, 0x00, 0x60, 0x00, 0x00], // or eax, 0x6000
        &[0x89, 0x44, 0x24, 0xf8],       // mov [rsp - 8], eax
        &[0x0f, 0xae, 0x54, 0x24, 0xf8], // ldmxcsr [rsp - 8]
        ADDSD,
        &[0x0f, 0xae, 0x54, 0x24, 0xfc], // ldmxcsr [rsp - 4]
        ADDSD,
        &[0xc3],
    ]);
    let constant = padded(&[
        &[0xc7, 0x44, 0x24, 0xfc, 0x80, 0x7f, 0x00, 0x00], // mov dword [rsp - 4], 0x7f80
        &[0x0f, 0xae, 0x54, 0x24, 0xfc],                   // ldmxcsr [rsp - 4]
        ADDSD,
        &[0xc3],
    ]);
    let argument = padded(&[
        &[0x0f, 0xae, 0x17], // ldmxcsr [rdi]
        ADDSD,
        &[0xc3],
    ]);
    for (words, expected) in [
        (changed, &ZERO_THEN_NEAREST[..]),
        (constant, &ZERO_THEN_NEAREST[..1]),
        (argument, &[None]),
    ] {
        let (found, ir) = additions(Isa::X86_64, &words);
        assert_eq!(found, expected, "{}", ir.render());
    }
}

#[test]
fn arithmetic_is_left_as_it_is_where_the_mode_is_not_known() {
    for (name, isa, words) in [
        // ctc1 $a0, $31; add.d $f0, $f12, $f14; jr $ra; nop
        (
            "written from an argument",
            Isa::Mips32,
            &[0x44c4_f800, 0x462e_6000, 0x03e0_0008, 0][..],
        ),
        // beqz a1, +8; csrwi frm, 2; fadd.d fa0, fa0, fa1; ret
        (
            "written on one of two ways",
            Isa::RiscV64,
            &[0x0005_8463, 0x0021_5073, 0x02b5_7553, 0x0000_8067],
        ),
        // mtfsf 1, 2; fadd 1, 1, 2; blr
        (
            "written from a float argument",
            Isa::PowerPc,
            &[0xfc02_158e, 0xfc21_102a, 0x4e80_0020],
        ),
        // msr fpcr, x0; fadd d0, d0, d1; ret
        (
            "written from an argument on aarch64",
            Isa::AArch64,
            &[0xd51b_4400, 0x1e61_2800, 0xd65f_03c0],
        ),
    ] {
        let (found, ir) = additions(isa, words);
        assert_eq!(found, [None], "{name}: {}", ir.render());
    }
}

#[test]
fn the_float_status_of_powerpc_prints_as_its_instructions() {
    // mffs 0; mtfsb1 31; mtfsfi 7, 2; mtfsf 255, 0; blr
    let (_, ir) = additions(
        Isa::PowerPc,
        &[
            0xfc00_048e,
            0xffe0_004c,
            0xff80_210c,
            0xfdfe_058e,
            0x4e80_0020,
        ],
    );
    let printed = vlk_render::render::render(&ir, &[], &Default::default(), &[]);
    for expected in ["mffs %0", "mtfsb1 31", "mtfsf 1, %0", "mtfsf 255, %0"] {
        assert!(printed.contains(expected), "{expected}: {printed}");
    }
}

#[test]
fn rounding_to_an_integral_float_takes_the_mode_where_the_instruction_names_none() {
    // mrs x8, fpcr; orr x9, x8, #0xc00000; msr fpcr, x9; frintx or frintn d0, d0; ret
    for (word, rounding) in [
        (0x1e67_4000, Rounding::TowardZero),
        (0x1e64_4000, Rounding::NearestEven),
    ] {
        let words = [0xd53b_4408, 0xb26a_0509, 0xd51b_4409, word, 0xd65f_03c0];
        let (_, ir) = additions(Isa::AArch64, &words);
        let expected = Operation::FloatRound(Precision::Double, rounding);
        let rounds = |operand: &Expr| matches!(operand, Expr::Apply { op, .. } if *op == expected);
        assert!(
            ir.code
                .blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .flat_map(vlk_ir::ir::Stmt::operands)
                .any(rounds),
            "{word:#x}: {}",
            ir.render()
        );
    }
}
