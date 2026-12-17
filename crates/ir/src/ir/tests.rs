use super::{BinOp, Expr};

#[test]
fn an_atomic_operation_leaves_its_result_in_memory() {
    use super::AtomicOp;
    assert_eq!(AtomicOp::Add.stored(0xff, 1, None, 8), 0);
    assert_eq!(AtomicOp::Sub.stored(0, 1, None, 16), 0xffff);
    assert_eq!(AtomicOp::Exchange.stored(5, 9, None, 32), 9);
    assert_eq!(AtomicOp::Load.stored(5, 9, None, 32), 5);
    // A signed minimum of 8 bits: 0x80 is the least value.
    assert_eq!(AtomicOp::Min.stored(0x80, 1, None, 8), 0x80);
    assert_eq!(AtomicOp::MinUnsigned.stored(0x80, 1, None, 8), 1);
    // The exchange happens where memory holds what is expected, as far
    // as the width reaches.
    assert_eq!(AtomicOp::CompareExchange.stored(5, 9, Some(5), 32), 9);
    assert_eq!(
        AtomicOp::CompareExchange.stored(5, 9, Some(0x1_0000_0005), 32),
        9
    );
    assert_eq!(AtomicOp::CompareExchange.stored(5, 9, Some(6), 32), 5);
    assert_eq!(AtomicOp::CompareExchange.stored(5, 9, None, 32), 5);
    // Only an exchange that happens writes, even one storing the value
    // memory held.
    assert!(AtomicOp::CompareExchange.writes(5, Some(0x1_0000_0005), 32));
    assert!(!AtomicOp::CompareExchange.writes(5, Some(6), 32));
    assert!(!AtomicOp::CompareExchange.writes(5, None, 32));
    assert!(!AtomicOp::Load.writes(5, None, 32));
    assert!(AtomicOp::Add.writes(5, None, 32));
}

#[test]
fn fallback_outputs_use_precise_clobbers_and_primary_provenance() {
    use super::{Convention, Registers, Stmt, fallback_call_outputs};
    let mut call = Stmt::Call {
        kind: vlk_types::types::CallKind::Invoke,
        target: Some(0x1000),
        through: None,
        convention: Convention::SysV,
        args: Some(Vec::new()),
        floats_named: true,
        outputs: fallback_call_outputs(
            Convention::SysV,
            vlk_base::target::Isa::X86_64,
            Some([2].into_iter().collect()),
        ),
        clobbers: Some([2].into_iter().collect()),
        via: None,
        pushed_args: 0,
        stack_depth: 0,
        argument_bytes: None,
        at: None,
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
        [0, 1, 32, 34]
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
    let fold = |op, a: u64, b: u64| Expr::bin(op, Expr::Const(a), Expr::Const(b));
    let min = i64::MIN as u64;
    assert_eq!(fold(BinOp::DivS, min, u64::MAX), Expr::Const(min));
    assert_eq!(fold(BinOp::ModS, min, u64::MAX), Expr::Const(0));
    assert_eq!(fold(BinOp::Sar, min, 64), Expr::Const(min));
    assert_eq!(fold(BinOp::MulHighS, u64::MAX, 1), Expr::Const(u64::MAX));
    assert_eq!(
        fold(BinOp::MulHigh, u64::MAX, u64::MAX),
        Expr::Const(u64::MAX - 1)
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
        Expr::bin(BinOp::Mul, Expr::Const(0), reg.clone()),
        Expr::Const(0)
    );
    assert_eq!(
        Expr::bin(BinOp::Mul, reg.clone(), Expr::Const(0)),
        Expr::Const(0)
    );
    let divided = Expr::bin(BinOp::DivU, reg.clone(), Expr::reg(2, 32));
    assert!(matches!(
        Expr::bin(BinOp::Mul, divided, Expr::Const(0)),
        Expr::Bin { .. }
    ));
    let loaded = Expr::Load {
        addr: Box::new(reg),
        width: 4,
        signed: false,
    };
    assert!(matches!(
        Expr::bin(BinOp::Mul, Expr::Const(0), loaded),
        Expr::Bin { .. }
    ));
}

#[test]
fn registers_without_32_bit_names_read_as_casts() {
    use vlk_base::target::Isa;
    assert_eq!(super::reg_name(Isa::X86_64, 9, 32), "r9d");
    assert_eq!(super::reg_name(Isa::X86_64, 20, 32), "(uint32_t)xmm1");
}

#[test]
fn a_frame_of_32_bit_addresses_is_kept_where_they_are_followed_at_32_bits() {
    use super::memory::frame_kept;
    use super::{Block, RegRef, Stmt};
    const SP: u16 = 4;
    let esp = || Expr::reg(SP, 32);
    let slot = || Expr::bin(BinOp::Add, esp(), Expr::Const(4));
    let blocks = [Block {
        start: 0,
        stmts: vec![
            Stmt::Assign {
                at: None,
                dest: RegRef {
                    index: SP,
                    width: 32,
                },
                value: Expr::bin(BinOp::Sub, esp(), Expr::Const(8)),
            },
            Stmt::Store {
                at: None,
                addr: slot(),
                value: Expr::reg(0, 32),
                width: 4,
            },
            Stmt::Ret {
                at: None,
                value: Expr::Load {
                    addr: Box::new(slot()),
                    width: 4,
                    signed: false,
                },
            },
        ],
    }];
    assert!(frame_kept(&blocks, SP, true));
    // Read as 64-bit addresses, the stack pointer set at 32 bits is no longer followed.
    assert!(!frame_kept(&blocks, SP, false));
    let mut handed_on = blocks;
    handed_on[0].stmts[1] = Stmt::Store {
        at: None,
        addr: Expr::Const(0x1000),
        value: slot(),
        width: 4,
    };
    assert!(!frame_kept(&handed_on, SP, true));
}
