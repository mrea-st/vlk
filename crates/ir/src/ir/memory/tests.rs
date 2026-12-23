use super::*;
use crate::ir::fallback_call_outputs;
use vlk_types::types::{CallKind, Convention};

/// The x86-64 stack pointer and rax.
const SP: u16 = 4;
const RAX: u16 = 0;

fn call(convention: Convention, args: Option<Vec<Expr>>) -> Stmt {
    Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            target: Some(0x9000),
            args,
            outputs: fallback_call_outputs(convention, vlk_base::target::Isa::X86_64, None),
            ..Call::new(CallKind::Invoke, convention)
        }),
    }
}

/// Arguments of unknown type, none of them read from the stack.
fn values(count: usize) -> Option<Vec<Expr>> {
    Some(vec![Expr::number(0); count])
}

fn sp_plus(offset: i64) -> Expr {
    Expr::bin(BinOp::Add, Expr::reg(SP, 64), Expr::number(offset as u64))
}

fn load(addr: Expr, width: u8) -> Expr {
    Expr::Load {
        addr: Box::new(addr),
        width,
        signed: false,
    }
}

fn ret() -> Stmt {
    Stmt::ret(Expr::number(0))
}

/// The end of what a callee may write above the stack pointer at the call,
/// from each ABI's stack layout. Where argument types are unknown, an
/// argument may be 64 bits wide, which takes a register pair or eight bytes
/// of stack on a 32-bit ABI.
#[test]
fn call_reach_ends_past_the_stack_arguments_and_save_areas_of_each_abi() {
    use Convention::*;
    for (row, caller, callee, args, expected) in [
        // System V x86-64: six integer registers; the seventh argument is at
        // the stack pointer when the call pushes the return address.
        ("sysv, six arguments", SysV, SysV, values(6), Some(0)),
        ("sysv, eight arguments", SysV, SysV, values(8), Some(16)),
        // Windows x64: the caller always reserves 32 bytes of home space for
        // rcx, rdx, r8 and r9, and the fifth argument follows it.
        ("win64, no arguments", Win64, Win64, values(0), Some(32)),
        ("win64, four arguments", Win64, Win64, values(4), Some(32)),
        ("win64, six arguments", Win64, Win64, values(6), Some(48)),
        // AAPCS64: x0 to x7, then eight-byte stack slots from the stack pointer.
        (
            "aapcs64, eight arguments",
            Aapcs64,
            Aapcs64,
            values(8),
            Some(0),
        ),
        (
            "aapcs64, nine arguments",
            Aapcs64,
            Aapcs64,
            values(9),
            Some(8),
        ),
        // AAPCS32: r0 to r3 hold two 64-bit arguments; the rest are on the stack.
        (
            "aapcs32, two arguments",
            Aapcs32,
            Aapcs32,
            values(2),
            Some(0),
        ),
        (
            "aapcs32, three arguments",
            Aapcs32,
            Aapcs32,
            values(3),
            Some(8),
        ),
        // MIPS o32: the caller reserves 16 bytes for a0 to a3 even when it
        // passes fewer; stack arguments follow them.
        ("o32, no arguments", O32, O32, values(0), Some(16)),
        ("o32, two arguments", O32, O32, values(2), Some(16)),
        ("o32, three arguments", O32, O32, values(3), Some(24)),
        ("o32, four arguments", O32, O32, values(4), Some(32)),
        // MIPS n64: a0 to a7, then the stack from the stack pointer.
        ("n64, nine arguments", N64, N64, values(9), Some(8)),
        // 32-bit PowerPC: the callee saves the link register in the word at
        // 4(r1) of its caller's frame; the parameter area starts at 8(r1).
        (
            "powerpc, no arguments",
            PowerPc,
            PowerPc,
            values(0),
            Some(8),
        ),
        (
            "powerpc, four arguments",
            PowerPc,
            PowerPc,
            values(4),
            Some(8),
        ),
        (
            "powerpc, five arguments",
            PowerPc,
            PowerPc,
            values(5),
            Some(16),
        ),
        // 64-bit PowerPC ELF v2: a 32-byte header (back chain, CR, LR and TOC
        // save doublewords) and a parameter save area of eight doublewords
        // that the callee may store its register arguments to.
        ("elfv2, no arguments", Elfv2, Elfv2, values(0), Some(96)),
        ("elfv2, nine arguments", Elfv2, Elfv2, values(9), Some(104)),
        // RISC-V: a0 to a7; on ILP32 they hold four 64-bit arguments.
        ("lp64, ten arguments", Lp64, Lp64, values(10), Some(16)),
        ("ilp32, four arguments", Ilp32, Ilp32, values(4), Some(0)),
        ("ilp32, five arguments", Ilp32, Ilp32, values(5), Some(8)),
        // i386: every cdecl and stdcall argument is on the stack from the
        // stack pointer; thiscall passes `this` in ecx, fastcall two in ecx
        // and edx, which the IR lists first.
        ("cdecl, no arguments", Cdecl, Cdecl, values(0), Some(0)),
        ("cdecl, three arguments", Cdecl, Cdecl, values(3), Some(24)),
        (
            "stdcall, two arguments",
            Stdcall,
            Stdcall,
            values(2),
            Some(16),
        ),
        (
            "thiscall, three arguments",
            Cdecl,
            Thiscall,
            values(3),
            Some(16),
        ),
        (
            "fastcall, three arguments",
            Cdecl,
            Fastcall,
            values(3),
            Some(8),
        ),
        // Go's register ABI: the caller reserves a spill slot for every
        // register argument above the stack arguments, which a caller of
        // another convention may still be using.
        ("go amd64 from sysv", SysV, GoAmd64, values(2), Some(16)),
        ("go amd64 from go", GoAmd64, GoAmd64, values(2), Some(0)),
        (
            "go amd64, eleven arguments",
            GoAmd64,
            GoAmd64,
            values(11),
            Some(16),
        ),
        // Go's write barrier takes its operands in registers and keeps to its own frame.
        (
            "go write barrier",
            GoAmd64,
            GoWriteBarrier,
            values(0),
            Some(0),
        ),
        (
            "go arm64 write barrier",
            GoArm64,
            GoWriteBarrierArm64,
            values(0),
            Some(0),
        ),
    ] {
        assert_eq!(
            call_reach(&call(callee, args), caller, |_| None),
            expected.map(|past| CallReach::Stack { past, kept: (0, 0) }),
            "{row}"
        );
    }
}

#[test]
fn call_reach_counts_a_slot_for_each_argument_known_to_fit_one() {
    use Convention::*;
    let words = |count: usize| Some(vec![Expr::reg(RAX, 32); count]);
    for (row, caller, callee, args, expected) in [
        ("cdecl, three words", Cdecl, Cdecl, words(3), 12),
        ("stdcall, two words", Stdcall, Stdcall, words(2), 8),
        ("fastcall, three words", Cdecl, Fastcall, words(3), 4),
        // The first two take at most the four registers.
        ("o32, five words", O32, O32, words(5), 28),
        ("sysv, seven words", SysV, SysV, words(7), 8),
    ] {
        assert_eq!(
            call_reach(&call(callee, args), caller, |_| None),
            Some(CallReach::Stack {
                past: expected,
                kept: (0, 0)
            }),
            "{row}"
        );
    }
}

#[test]
fn a_go_arm64_callee_keeps_the_saved_frame_pointer_and_return_address_around_the_call() {
    // The stack arguments start past the caller's saved return address at the stack
    // pointer, and the caller's frame pointer is saved in the word below it, at the top
    // of the callee's frame, which the callee keeps clear.
    for (args, past) in [(values(0), 8), (values(17), 16)] {
        assert_eq!(
            call_reach(
                &call(Convention::GoArm64, args),
                Convention::GoArm64,
                |_| None
            ),
            Some(CallReach::Stack {
                past,
                kept: (-8, 8)
            })
        );
    }
    let reach = CallReach::Stack {
        past: 8,
        kept: (-8, 8),
    };
    assert_eq!(reach.keeps(-8, 0), Some(true));
    assert_eq!(reach.keeps(0, 8), Some(true));
    assert_eq!(reach.keeps(-16, -8), Some(false));
    assert_eq!(reach.keeps(-12, -4), Some(false));
    assert_eq!(reach.keeps(8, 16), Some(true));
    assert_eq!(CallReach::Entry.keeps(8, 16), None);
}

#[test]
fn a_go_assembly_callee_writes_the_arguments_and_results_its_function_table_gives() {
    for (convention, bytes, past) in [
        (Convention::GoAbi0, 20, 20),
        (Convention::GoAbi0Arm64, 20, 28),
        (Convention::GoAbi0, 0, 8),
    ] {
        let mut assembly = call(convention, values(1));
        if let StmtKind::Call(Call { argument_bytes, .. }) = &mut assembly.kind {
            *argument_bytes = Some(bytes);
        }
        assert_eq!(
            call_reach(&assembly, Convention::GoAmd64, |_| None),
            Some(CallReach::Stack { past, kept: (0, 0) }),
            "{convention:?} {bytes}"
        );
    }
    // The caller passes on what it keeps 72 bytes past the stack pointer of the call.
    let kept = Expr::Load {
        addr: Box::new(Expr::bin(BinOp::Add, Expr::reg(SP, 64), Expr::number(72))),
        width: 8,
        signed: false,
    };
    let mut assembly = call(Convention::GoAbi0, Some(vec![kept]));
    if let StmtKind::Call(Call { argument_bytes, .. }) = &mut assembly.kind {
        *argument_bytes = Some(8);
    }
    let reach = call_reach(&assembly, Convention::GoAmd64, |addr| sp_offset(addr, SP))
        .expect("a reach of the stack");
    assert_eq!(reach.keeps(72, 80), Some(true));
    assert_eq!(reach.keeps(0, 8), Some(false));
}

#[test]
fn call_reach_is_unbounded_where_the_convention_gives_no_stack_layout() {
    use Convention::*;
    for (row, caller, callee, args, expected) in [
        // Unknown arguments: an AAPCS64 caller passes no stack arguments past
        // its own entry stack pointer to an AAPCS64 callee.
        (
            "aapcs64, unknown arguments",
            Aapcs64,
            Aapcs64,
            None,
            Some(CallReach::Entry),
        ),
        ("sysv, unknown arguments", SysV, SysV, None, None),
        (
            "aapcs64 callee of sysv, unknown arguments",
            SysV,
            Aapcs64,
            None,
            None,
        ),
        // Go assembly without the bytes its function table gives.
        ("go assembly", GoAmd64, GoAbi0, values(1), None),
        ("go arm64 assembly", GoArm64, GoAbi0Arm64, values(1), None),
        (
            "linux x86-64 system call",
            SysV,
            SyscallX86,
            values(1),
            None,
        ),
        (
            "linux i386 system call",
            Cdecl,
            SyscallI386,
            values(1),
            None,
        ),
        ("webassembly", Wasm, Wasm, values(1), None),
    ] {
        assert_eq!(
            call_reach(&call(callee, args), caller, |_| None),
            expected,
            "{row}"
        );
    }
    assert_eq!(call_reach(&ret(), Convention::SysV, |_| None), None);
}

#[test]
fn call_reach_covers_the_slot_of_each_stack_argument_read_where_it_lies() {
    let past_sp = |addr: &Expr| sp_offset(addr, SP);
    let pair = Expr::bin(
        BinOp::Or,
        Expr::bin(BinOp::And, load(sp_plus(8), 4), Expr::number(0xffff_ffff)),
        Expr::bin(BinOp::Shl, load(sp_plus(12), 4), Expr::number(32)),
    );
    for (row, convention, args, expected) in [
        (
            "cdecl word past the counted slot",
            Convention::Cdecl,
            vec![load(sp_plus(16), 4)],
            20,
        ),
        ("cdecl 64-bit pair", Convention::Cdecl, vec![pair], 16),
        (
            "sysv seventh argument",
            Convention::SysV,
            [vec![Expr::number(0); 6], vec![load(sp_plus(24), 8)]].concat(),
            32,
        ),
        (
            "sysv register argument loaded from the stack",
            Convention::SysV,
            vec![load(sp_plus(100), 8)],
            0,
        ),
    ] {
        assert_eq!(
            call_reach(&call(convention, Some(args)), convention, past_sp),
            Some(CallReach::Stack {
                past: expected,
                kept: (0, 0)
            }),
            "{row}"
        );
    }
}

#[test]
fn call_reach_is_from_where_the_stack_pointer_stands_when_the_call_was_made_lower() {
    // A cdecl word argument 20 bytes below where the stack pointer stands, for a call
    // made 24 bytes lower: 4 bytes past the call's stack pointer, so the callee writes
    // to the end of its slot there, 16 bytes below where the stack pointer stands;
    // with no argument, only below the call's stack pointer.
    let past_sp = |addr: &Expr| sp_offset(addr, SP);
    let mut settled = call(Convention::Cdecl, Some(vec![load(sp_plus(-20), 4)]));
    if let StmtKind::Call(Call { stack_depth, .. }) = &mut settled.kind {
        *stack_depth = 24;
    }
    assert_eq!(
        call_reach(&settled, Convention::Cdecl, past_sp),
        Some(CallReach::Stack {
            past: -16,
            kept: (-24, -24)
        })
    );
    if let StmtKind::Call(Call { args, .. }) = &mut settled.kind {
        *args = values(0);
    }
    assert_eq!(
        call_reach(&settled, Convention::Cdecl, past_sp),
        Some(CallReach::Stack {
            past: -24,
            kept: (-24, -24)
        })
    );
}

#[test]
fn addresses_wrapped_to_32_bits_from_one_base_are_disjoint_modulo_the_wrap() {
    let wrapped = |offset: u64| {
        Expr::bin(
            BinOp::And,
            Expr::bin(BinOp::Add, Expr::reg(1, 32), Expr::number(offset)),
            Expr::number(0xffff_ffff),
        )
    };
    assert!(disjoint(&wrapped(0x10), 4, &wrapped(0x58), 2));
    assert!(disjoint(&wrapped(0xffff_fffc), 4, &wrapped(0), 4));
    assert!(!disjoint(&wrapped(0xffff_fffe), 4, &wrapped(0), 4));
    assert!(!disjoint(&wrapped(0x10), 4, &wrapped(0x12), 2));
    let base = Expr::reg(1, 32);
    assert!(disjoint(&base, 4, &wrapped(4), 4));
    assert!(!disjoint(&base, 4, &wrapped(0xffff_fffe), 4));
    assert!(!disjoint(&base, 4, &base, 4));
}
