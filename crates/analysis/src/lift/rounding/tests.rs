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
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        if matches!(&stmt.kind, StmtKind::Unsupported { text, .. } if text.contains("add")) {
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
    ] {
        let (found, ir) = additions(isa, words);
        assert_eq!(found, ZERO_THEN_NEAREST, "{isa:?}: {}", ir.render());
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
