use super::{BinOp, Expr};

#[test]
fn fallback_outputs_use_precise_clobbers_and_primary_provenance() {
    use super::{Call, Convention, Registers, Stmt, StmtKind, fallback_call_outputs};
    let mut call = Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            target: Some(0x1000),
            args: Some(Vec::new()),
            floats_named: true,
            outputs: fallback_call_outputs(
                Convention::SysV,
                vlk_base::target::Isa::X86_64,
                Some([2].into_iter().collect()),
            ),
            clobbers: Some([2].into_iter().collect()),
            ..Call::new(vlk_types::types::CallKind::Invoke, Convention::SysV)
        }),
    };
    assert_eq!(
        call.call_outputs()
            .iter()
            .map(|output| output.register)
            .collect::<Vec<_>>(),
        [2]
    );
    assert!(call.primary_call_output().is_none());
    assert!(
        fallback_call_outputs(
            Convention::SysV,
            vlk_base::target::Isa::X86_64,
            Some(Registers::default())
        )
        .is_empty()
    );
    let outputs = fallback_call_outputs(Convention::Aapcs64, vlk_base::target::Isa::AArch64, None);
    assert_eq!(
        outputs
            .iter()
            .map(|output| output.register)
            .collect::<Vec<_>>(),
        [0, 1, 32, 34, 36, 38]
    );
    assert!(
        outputs
            .iter()
            .all(|output| output.dest.index == output.register && output.dest.width == 64)
    );
    for dest in super::visit::statement_destinations_mut(&mut call) {
        dest.index = super::VARIABLE_BASE;
    }
    assert_eq!(call.call_outputs()[0].register, 2);
    let written = super::visit::statement_writes(&call);
    assert_eq!(written, [super::VARIABLE_BASE]);
}

#[test]
fn call_outputs_are_as_wide_as_the_registers_of_the_instruction_set() {
    use super::{Convention, fallback_call_outputs};
    use vlk_base::target::Isa;
    let widths = |convention, isa| {
        fallback_call_outputs(convention, isa, None)
            .iter()
            .map(|output| (output.register, output.dest.width))
            .collect::<Vec<_>>()
    };
    assert_eq!(widths(Convention::SyscallI386, Isa::I386), [(0, 32)]);
    assert_eq!(widths(Convention::Cdecl, Isa::I386), [(0, 32), (2, 32)]);
    assert_eq!(widths(Convention::SyscallX86, Isa::X86_64), [(0, 64)]);
    assert_eq!(widths(Convention::SyscallArm, Isa::AArch64), [(0, 64)]);
    assert_eq!(widths(Convention::Aapcs32, Isa::Arm32), [(0, 32), (1, 32)]);
    assert_eq!(
        widths(Convention::SyscallMips, Isa::Mips32),
        [(0, 32), (1, 32), (5, 32)]
    );
    assert_eq!(
        widths(Convention::SyscallMips64, Isa::Mips64),
        [(0, 64), (1, 64), (5, 64)]
    );
    // RISC-V's system calls take one convention at either width.
    assert_eq!(widths(Convention::SyscallRiscv, Isa::RiscV32), [(0, 32)]);
    assert_eq!(widths(Convention::SyscallRiscv, Isa::RiscV64), [(0, 64)]);
    // A float register holds a double on a 32-bit target too.
    assert_eq!(
        widths(Convention::O32, Isa::Mips32),
        [(0, 32), (1, 32), (34, 64), (35, 64)]
    );
    assert_eq!(
        widths(Convention::Ilp32, Isa::RiscV32),
        [(0, 32), (1, 32), (42, 64), (43, 64)]
    );
}

#[test]
fn constant_folding_wraps_like_the_hardware() {
    let fold = |op, a: u64, b: u64| Expr::op(op, 64, Expr::number(a), Expr::number(b));
    let min = i64::MIN as u64;
    assert_eq!(fold(BinOp::DivS, min, u64::MAX), Expr::number(min));
    assert_eq!(fold(BinOp::ModS, min, u64::MAX), Expr::number(0));
    assert_eq!(fold(BinOp::Sar, min, 64), Expr::number(min));
    assert_eq!(fold(BinOp::MulHighS, u64::MAX, 1), Expr::number(u64::MAX));
    assert_eq!(
        fold(BinOp::MulHigh, u64::MAX, u64::MAX),
        Expr::number(u64::MAX - 1)
    );
}

#[test]
fn a_value_combined_with_itself_is_the_value() {
    let reg = Expr::Reg {
        index: 1,
        width: 64,
    };
    assert_eq!(Expr::bin(BinOp::And, reg.clone(), reg.clone()), reg);
    assert_eq!(Expr::bin(BinOp::Or, reg.clone(), reg.clone()), reg);
}

#[test]
fn a_product_with_zero_is_zero_unless_the_other_factor_may_fault() {
    let reg = Expr::reg(1, 32);
    assert_eq!(
        Expr::bin(BinOp::Mul, Expr::number(0), reg.clone()),
        Expr::number(0)
    );
    assert_eq!(
        Expr::bin(BinOp::Mul, reg.clone(), Expr::number(0)),
        Expr::number(0)
    );
    let divided = Expr::bin(BinOp::DivU, reg.clone(), Expr::reg(2, 32));
    assert!(matches!(
        Expr::bin(BinOp::Mul, divided, Expr::number(0)),
        Expr::Bin { .. }
    ));
    let loaded = Expr::Load {
        addr: Box::new(reg),
        width: 4,
        signed: false,
    };
    assert!(matches!(
        Expr::bin(BinOp::Mul, Expr::number(0), loaded),
        Expr::Bin { .. }
    ));
}

/// A list is open from where it starts to its `va_end`, on every way that leads there.
#[test]
fn a_list_open_at_only_one_return_is_not_open_at_all() {
    use super::va_list::{Layout, expansion, open_at_returns};
    use super::{Block, Cond, FunctionIr, MachineInstruction, Stmt};
    use vlk_base::target::Isa;
    let list = |at: u64| Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::number(at));
    let copy = |to| {
        let inputs = vec![list(to), list(0)];
        Stmt::machine(MachineInstruction::VaCopy(Layout::SysV), inputs, Vec::new())
    };
    let end = Stmt::machine(
        MachineInstruction::VaEnd(Layout::SysV),
        vec![list(32)],
        Vec::new(),
    );
    let ret = || Stmt::ret(Expr::number(0));
    let left = |second: Vec<Stmt>| {
        let first = vec![
            copy(32),
            copy(64),
            Stmt::brif(Cond::Eq, Expr::reg(0, 64), Expr::number(0), 2),
        ];
        let blocks = [first, second, vec![ret()]].into_iter().enumerate();
        let mut ir = FunctionIr::single_block(Isa::X86_64, Vec::new());
        ir.code.blocks = blocks
            .map(|(start, stmts)| Block {
                start: start as u64,
                stmts,
            })
            .collect();
        open_at_returns(&ir)
    };
    assert_eq!(
        left(vec![ret()]),
        [list(32), list(64)].into_iter().collect()
    );
    assert_eq!(
        left(vec![end.clone(), copy(96), ret()]),
        [list(64)].into_iter().collect()
    );
    assert_eq!(expansion(&end, false), Some(Vec::new()));
    // Every word of the list, whichever fields share one.
    let words = expansion(&copy(32), false).expect("a copy");
    assert_eq!(words.len(), 3);
}
