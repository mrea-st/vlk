use super::{Fate, Followed, fate};
use crate::testing::assign;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::{Block, Call, Expr, RegRef, Stmt, StmtKind};
use vlk_types::types::Registers;

/// The low half of a vector register, which returns a float.
const FLOAT: RegisterIndex = 32;

fn after_call(rest: Vec<Stmt>) -> Fate {
    let blocks = vec![Block {
        start: 0,
        stmts: rest,
    }];
    let successors = vlk_ir::ir::cfg::Cfg::normal(&blocks).successors;
    fate(
        &blocks,
        &successors,
        (0, 0),
        Followed {
            register: vlk_arch::arch::RETURN,
            instead: Some(FLOAT),
        },
        &mut |_| Fate::Read,
    )
}

fn target_of(call: &Stmt) -> u64 {
    match &call.kind {
        StmtKind::Call(call) if let Some(target) = &call.target => *target,
        _ => 0,
    }
}

#[test]
fn a_go_function_returns_as_many_values_as_its_callers_read() {
    for file in ["go_probe", "go_probe_arm64", "go_probe_arm64_1_27"] {
        let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
            .join("tests/fixtures")
            .join(file);
        let program = vlk_program::program::Program::new(crate::lift::load(&path).unwrap());
        let further = |name: &str| {
            let address = program
                .image()
                .functions
                .values()
                .find(|function| function.name.as_deref() == Some(name))
                .expect("named function")
                .addr;
            super::further_results(&program, address)
        };
        assert_eq!(further("main.divmod"), 1, "{file}");
        assert_eq!(further("main.add"), 0, "{file}");
        assert_eq!(further("main.sumSlice"), 0, "{file}");
        // A slice: pointer, length and capacity.
        assert_eq!(further("runtime.growslice"), 2, "{file}");
        // The write barrier keeps every register but its own.
        assert_eq!(further("runtime.gcWriteBarrier2"), 0, "{file}");
    }
}

/// Its code runs on into bytes that are no function, which may read anything.
#[test]
fn a_result_handed_to_a_function_of_padding_is_read() {
    let program = crate::testing::program(&[
        // ldr w0, [x0]; ret
        &[0xb940_0000, 0xd65f_03c0],
        // stp x29, x30, [sp, #-16]!; bl 0; bl 0x1c; ldp x29, x30, [sp], #16; ret
        &[
            0xa9bf_7bfd,
            0x97ff_fffd,
            0x9400_0003,
            0xa8c1_7bfd,
            0xd65f_03c0,
        ],
        // nop; nop
        &[0xd503_201f, 0xd503_201f],
    ]);
    let result = Followed::integer(program.image());
    assert!(super::reads(&program, 0, result, &mut Default::default()).0);
}

/// A saved analysis may hold any number.
#[test]
fn a_known_count_of_results_ends_with_the_registers() {
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures/tail_calls.o");
    let program = vlk_program::program::Program::new(crate::lift::load(&path).unwrap());
    let addr = *program.image().functions.keys().next().unwrap();
    program.facts().further_results.insert(addr, usize::MAX);
    let convention = crate::lift::language_convention(program.image(), addr);
    assert_eq!(
        super::further_results(&program, addr),
        convention.integer_results().len() - 1
    );
}

/// It returns a root, the rest of the buffer and an index, of which only its own calls of
/// itself read the last two.
#[test]
fn the_results_a_function_reads_after_calling_itself_count() {
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures/compilers/go_probe.go1.24");
    let program = vlk_program::program::Program::new(crate::lift::load(&path).unwrap());
    let mut functions = program.image().functions.values();
    let function = functions
        .find(|function| function.name.as_deref() == Some("runtime.binarySearchTree"))
        .unwrap();
    assert_eq!(super::further_results(&program, function.addr), 2);
}

/// `AppendInt` returns the slice of another function, and only the third caller up reads
/// its length; `Syscall6` is written for the assembly ABI and returns three values.
#[test]
fn results_count_however_many_callers_return_them() {
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures/go_probe_arm64_1_27");
    let program = vlk_program::program::Program::new(crate::lift::load(&path).unwrap());
    for name in [
        "internal/strconv.AppendInt",
        "internal/runtime/syscall/linux.Syscall6",
    ] {
        let mut functions = program.image().functions.values();
        let function = functions
            .find(|function| function.name.as_deref() == Some(name))
            .expect(name);
        let results = super::result_registers(&program, function.addr);
        assert_eq!(results.len(), 3, "{name}");
    }
}

/// The second word of a trait object is its table, which the call of a method loads from.
#[test]
fn a_call_through_the_second_result_reads_it() {
    use vlk_arch::arch::x86::{RCX, RDX};
    use vlk_ir::ir::BinOp;
    use vlk_types::types::{CallKind, Convention};
    let image =
        vlk_loader::loader::Image::from_code(vlk_base::target::Isa::X86_64, 0x1000, Vec::new());
    let call = |target, through| {
        Stmt::from(StmtKind::Call(Box::new(Call {
            target,
            through,
            ..Call::new(CallKind::Invoke, Convention::SysV)
        })))
    };
    for (table, read) in [(RDX, 1), (RCX, 0)] {
        let method = Expr::load(
            Expr::bin(BinOp::Add, Expr::reg(table, 64), Expr::number(0x18)),
            8,
        );
        let blocks = [Block {
            start: 0x1000,
            stmts: vec![call(Some(0x2000), None), call(None, Some(method))],
        }];
        let uses = super::further_uses(&image, &blocks);
        assert_eq!(uses.get(&0x2000).map_or(0, |uses| uses.read), read);
    }
}

#[test]
fn a_register_compared_with_itself_is_not_read() {
    let reads = |expr: &Expr| {
        let mut found = rustc_hash::FxHashSet::default();
        super::value_reads(expr, &mut found);
        let mut found: Vec<RegisterIndex> = found.into_iter().collect();
        found.sort_unstable();
        found
    };
    // carry ? 1 : 0 as `sbb` of a register and itself spreads it.
    let spread = Expr::choice(
        vlk_ir::ir::Cond::Cc,
        Expr::reg(10, 64),
        Expr::reg(10, 64),
        Expr::reg(3, 64),
        Expr::number(0),
    );
    assert_eq!(reads(&spread), [3]);
    let cleared = Expr::bin(vlk_ir::ir::BinOp::Xor, Expr::reg(9, 64), Expr::reg(9, 64));
    assert_eq!(reads(&cleared), [0; 0]);
    let sum = Expr::bin(vlk_ir::ir::BinOp::Add, Expr::reg(9, 64), Expr::reg(8, 64));
    assert_eq!(reads(&sum), [8, 9]);
}

#[test]
fn results_count_while_every_path_to_a_return_sets_them() {
    let returns = || Stmt::ret(Expr::reg(0, 64));
    let branch = |target| {
        Stmt::brif(
            vlk_ir::ir::Cond::Eq,
            Expr::reg(0, 64),
            Expr::number(0),
            target,
        )
    };
    let blocks = vec![
        Block {
            start: 0,
            stmts: vec![assign(1, Expr::number(7)), branch(0x20)],
        },
        Block {
            start: 0x10,
            stmts: vec![assign(2, Expr::number(8)), returns()],
        },
        Block {
            start: 0x20,
            stmts: vec![returns()],
        },
    ];
    assert_eq!(
        super::returned::set_on_every_path(
            &blocks,
            &[1, 2, 3],
            Registers::default(),
            &mut |_| None,
            &mut |_| false,
            None
        ),
        1
    );
    assert_eq!(
        super::returned::set_on_every_path(
            &blocks,
            &[2, 1, 3],
            Registers::of(&[2]),
            &mut |_| None,
            &mut |_| false,
            None
        ),
        2
    );
    assert_eq!(
        super::returned::set_on_every_path(
            &blocks,
            &[2, 1, 3],
            Registers::default(),
            &mut |_| None,
            &mut |_| false,
            None
        ),
        0
    );
    let blocks = vec![Block {
        start: 0,
        stmts: vec![returns(), assign(1, Expr::number(7))],
    }];
    assert_eq!(
        super::returned::set_on_every_path(
            &blocks,
            &[1],
            Registers::default(),
            &mut |_| None,
            &mut |_| false,
            None
        ),
        0
    );
}

#[test]
fn explicit_return_assignment_is_not_an_incidental_result() {
    use vlk_base::target::Isa::{AArch64, Arm32};
    let ret = Stmt::ret(Expr::reg(vlk_arch::arch::RETURN, 64));
    let result = assign(vlk_arch::arch::RETURN, Expr::reg(8, 64));
    let store = Stmt::store(
        Expr::number(0x2000),
        Expr::reg(vlk_arch::arch::RETURN, 64),
        8,
    );
    let block = |stmts| [Block { start: 0, stmts }];
    assert!(super::returns_value(
        AArch64,
        &block(vec![result.clone(), ret.clone()])
    ));
    assert!(!super::returns_value(
        AArch64,
        &block(vec![result.clone(), store.clone(), ret.clone()])
    ));
    assert!(!super::returns_value(AArch64, &block(vec![ret.clone()])));
    // What a jump through a table or a check of the guard left.
    let nothing = Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new());
    let left = assign(vlk_arch::arch::RETURN, nothing);
    assert!(!super::returns_value(
        AArch64,
        &block(vec![left, ret.clone()])
    ));
    // AArch64 stores zero from its zero register, and 32-bit ARM has none.
    for (isa, constant, explicit) in [(AArch64, 0, true), (AArch64, 1, false), (Arm32, 0, false)] {
        let stored = block(vec![
            assign(vlk_arch::arch::RETURN, Expr::number(constant)),
            store.clone(),
            ret.clone(),
        ]);
        assert_eq!(
            super::returns_value(isa, &stored),
            explicit,
            "{isa:?} {constant}"
        );
    }
    // A flag of the value that nothing reads, though the function reads the flag before.
    let flag = vlk_ir::ir::TEMP_BASE;
    let sets = assign(flag, Expr::reg(vlk_arch::arch::RETURN, 64));
    let reads = assign(9, Expr::reg(flag, 64));
    let mut stmts = vec![sets.clone(), reads.clone(), result.clone(), sets];
    assert!(super::returns_value(
        AArch64,
        &block([&stmts[..], std::slice::from_ref(&ret)].concat())
    ));
    stmts.extend([reads, ret.clone()]);
    assert!(!super::returns_value(AArch64, &block(stmts)));
    let call = Stmt::from(Call {
        target: Some(0x1000),
        args: Some(Vec::new()),
        floats_named: true,
        outputs: vlk_ir::ir::fallback_call_outputs(
            vlk_types::types::Convention::Aapcs64,
            vlk_base::target::Isa::AArch64,
            None,
        ),
        ..Call::new(
            vlk_types::types::CallKind::Invoke,
            vlk_types::types::Convention::Aapcs64,
        )
    });
    assert!(!super::returns_value(
        AArch64,
        &block(vec![result.clone(), call.clone(), ret.clone()])
    ));
    assert!(super::returns_value(
        AArch64,
        &block(vec![call, result, ret])
    ));
}

#[test]
fn a_result_is_read_only_before_the_register_is_written() {
    let ret = Stmt::ret(Expr::reg(0, 64));
    assert_eq!(
        after_call(vec![assign(3, Expr::reg(0, 64)), ret.clone()]),
        Fate::Read
    );
    assert_eq!(
        after_call(vec![assign(0, Expr::number(1)), ret.clone()]),
        Fate::Unused
    );
    assert_eq!(after_call(vec![ret]), Fate::Returned);
}

#[test]
fn result_liveness_distinguishes_preserving_calls_and_named_destinations() {
    let mut call = Stmt::from(Call {
        target: Some(0x1000),
        args: Some(Vec::new()),
        floats_named: true,
        outputs: vlk_ir::ir::fallback_call_outputs(
            vlk_types::types::Convention::SysV,
            vlk_base::target::Isa::X86_64,
            Some(Default::default()),
        ),
        clobbers: Some(Default::default()),
        ..Call::new(
            vlk_types::types::CallKind::Invoke,
            vlk_types::types::Convention::SysV,
        )
    });
    assert_eq!(super::event(&call, 0, &mut |_| Fate::Read), None);
    let Some(Call {
        outputs, clobbers, ..
    }) = call.call_mut()
    else {
        unreachable!()
    };
    *clobbers = Some([2].into_iter().collect());
    *outputs = vec![vlk_ir::ir::CallOutput {
        register: 2,
        dest: RegRef::new(0, 64),
    }];
    assert_eq!(
        super::event(&call, 0, &mut |_| Fate::Read),
        Some(Fate::Unused)
    );
    let Some(Call {
        outputs, clobbers, ..
    }) = call.call_mut()
    else {
        unreachable!()
    };
    *clobbers = Some(Default::default());
    *outputs = vec![vlk_ir::ir::CallOutput {
        register: 0,
        dest: RegRef::new(vlk_ir::ir::VARIABLE_BASE, 64),
    }];
    assert_eq!(
        super::event(&call, 0, &mut |_| Fate::Read),
        Some(Fate::Read)
    );
}

#[test]
fn a_path_that_returns_without_setting_the_return_register_returns_nothing() {
    use vlk_types::types::Convention;
    let returns = || Stmt::ret(Expr::reg(vlk_arch::arch::RETURN, 64));
    let sets = || assign(vlk_arch::arch::RETURN, Expr::number(1));
    let call = |target| {
        Stmt::from(Call {
            floats_named: true,
            outputs: vlk_ir::ir::fallback_call_outputs(
                Convention::SysV,
                vlk_base::target::Isa::X86_64,
                None,
            ),
            ..Call::to(target, Convention::SysV).with_args(Vec::new())
        })
    };
    let undefined = || {
        assign(
            vlk_arch::arch::RETURN,
            Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new()),
        )
    };
    let branching = |first: Vec<Stmt>, second: Vec<Stmt>| {
        let mut first = first;
        first.push(returns());
        let mut second = second;
        second.push(returns());
        vec![
            Block {
                start: 0,
                stmts: vec![Stmt::brif(
                    vlk_ir::ir::Cond::Eq,
                    Expr::reg(7, 64),
                    Expr::number(0),
                    0x20,
                )],
            },
            Block {
                start: 0x10,
                stmts: first,
            },
            Block {
                start: 0x20,
                stmts: second,
            },
        ]
    };
    let block = |stmts| vec![Block { start: 0, stmts }];
    // 0x1000 returns a value, 0x2000 returns nothing, of 0x3000 nothing is
    // known, and 0x4000 never returns.
    let mut callee = |call: &Stmt| match target_of(call) {
        0x1000 => Some(1),
        0x2000 => Some(0),
        _ => None,
    };
    for (name, blocks, convention, unset) in [
        (
            "a bare return",
            block(vec![returns()]),
            Convention::SysV,
            true,
        ),
        (
            "an assignment before the return",
            block(vec![sets(), returns()]),
            Convention::SysV,
            false,
        ),
        (
            "a return of a value of its own",
            block(vec![Stmt::ret(Expr::load(Expr::reg(7, 64), 4))]),
            Convention::SysV,
            false,
        ),
        (
            "a return of what a call that returns nothing left",
            block(vec![
                call(0x2000),
                Stmt::ret(Expr::bin(
                    vlk_ir::ir::BinOp::And,
                    Expr::reg(vlk_arch::arch::RETURN, 64),
                    Expr::number(0xff),
                )),
            ]),
            Convention::SysV,
            true,
        ),
        (
            "an undefined value before the return",
            block(vec![sets(), undefined(), returns()]),
            Convention::SysV,
            true,
        ),
        (
            "a call that returns a value before the return",
            block(vec![call(0x1000), returns()]),
            Convention::SysV,
            false,
        ),
        (
            "a call that returns nothing before the return",
            block(vec![sets(), call(0x2000), returns()]),
            Convention::SysV,
            true,
        ),
        (
            "a call of an unknown callee before the return",
            block(vec![call(0x3000), returns()]),
            Convention::SysV,
            false,
        ),
        (
            "one of two paths sets it",
            branching(vec![sets()], Vec::new()),
            Convention::SysV,
            true,
        ),
        (
            "both paths set it",
            branching(vec![sets()], vec![sets()]),
            Convention::SysV,
            false,
        ),
        (
            "one of two paths returns what a callee that returns nothing left",
            branching(vec![sets()], vec![call(0x2000)]),
            Convention::SysV,
            true,
        ),
        // x0 carries the first argument, which the function may return.
        (
            "a return only past a call that never returns",
            block(vec![call(0x4000), call(0x2000), returns()]),
            Convention::SysV,
            false,
        ),
        (
            "a branch to a call that never returns",
            branching(vec![sets()], vec![call(0x4000), call(0x2000)]),
            Convention::SysV,
            false,
        ),
        (
            "a bare return where the first argument is in the register",
            block(vec![returns()]),
            Convention::Aapcs64,
            false,
        ),
    ] {
        let taken = usize::from(convention.arguments().contains(&vlk_arch::arch::RETURN));
        let set = super::returned::set_on_every_path(
            &blocks,
            &[vlk_arch::arch::RETURN],
            Registers::of(&[vlk_arch::arch::RETURN][..taken]),
            &mut callee,
            &mut |call| target_of(call) == 0x4000,
            None,
        );
        assert_eq!(set == 0, unset, "{name}");
    }
}

/// `fill_bytes` of the MIPS fixtures returns nothing: on one path the return
/// register holds what the prologue left there on the way to its table.
#[test]
fn the_distance_to_the_table_is_no_result() {
    let root = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."));
    for isa in ["mips32", "mips32be", "mips32r6"] {
        let path = root.join("tests/fixtures").join(isa).join("memory.O2.o");
        let program = vlk_program::program::Program::new(crate::lift::load(&path).unwrap());
        let function = |name: &str| {
            let mut functions = program.image().functions.values();
            functions
                .find(|function| function.name.as_deref() == Some(name))
                .expect("named function")
        };
        for (name, void) in [("fill_bytes", true), ("string_length", false)] {
            let analysis = crate::analysis::analyze(&program, function(name), None).unwrap();
            let returned = analysis.ir.declaration.ret_type;
            assert_eq!(
                returned == vlk_types::types::CType::Void,
                void,
                "{isa} {name}"
            );
        }
    }
}

#[test]
fn a_go_result_holds_only_what_a_callee_returns_there() {
    // Go passes results in the argument registers: two arguments are two
    // registers set on entry, and a call leaves its callee's results.
    let registers = [0, 3, 1];
    let call = |target| {
        Stmt::from(Call {
            target: Some(target),
            args: Some(Vec::new()),
            floats_named: true,
            outputs: vlk_ir::ir::fallback_call_outputs(
                vlk_types::types::Convention::GoAmd64,
                vlk_base::target::Isa::X86_64,
                None,
            ),
            ..Call::new(
                vlk_types::types::CallKind::Invoke,
                vlk_types::types::Convention::GoAmd64,
            )
        })
    };
    let returns = Stmt::ret(Expr::reg(0, 64));
    let mut callee = |call: &Stmt| match target_of(call) {
        0x1000 => Some(0),
        0x2000 => Some(2),
        _ => None,
    };
    let mut count = |stmts: Vec<Stmt>, taken: usize| {
        super::returned::set_on_every_path(
            &[Block { start: 0, stmts }],
            &registers,
            Registers::of(&registers[..taken]),
            &mut callee,
            &mut |_| false,
            None,
        )
    };
    assert_eq!(count(vec![returns.clone()], 2), 2);
    assert_eq!(count(vec![call(0x1000), returns.clone()], 2), 0);
    assert_eq!(count(vec![call(0x2000), returns.clone()], 0), 2);
    assert_eq!(count(vec![call(0x3000), returns.clone()], 0), 3);
    assert_eq!(
        count(vec![call(0x2000), assign(1, Expr::number(4)), returns], 0),
        3
    );
}

/// The second result register holds nothing where a function ends in a call
/// of an import that returns one value, though a caller hands it on.
#[test]
fn a_function_that_ends_in_an_import_returns_what_the_import_does() {
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures/rust_probe_stripped");
    let program = vlk_program::program::Program::new(crate::lift::load(&path).unwrap());
    for allocates in [0x15000, 0x15020, 0x2aba0] {
        assert_eq!(
            super::further_results(&program, allocates),
            0,
            "{allocates:#x}"
        );
    }
}

#[test]
fn a_go_method_returns_the_results_its_type_lists() {
    let fixture = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures/go_probe");
    let binary = vlk::service::Binary::open(&fixture).expect("fixture");
    let program = binary.program();
    let function = |name: &str| {
        program
            .image()
            .functions
            .values()
            .find(|function| function.name.as_deref() == Some(name))
            .map(|function| function.addr)
            .expect(name)
    };
    // Error() returns a string, in two registers: one past the first.
    for name in ["runtime.errorString.Error", "runtime.(*errorString).Error"] {
        let addr = function(name);
        assert_eq!(
            super::stated_results(program.image(), addr),
            Some(2),
            "{name}"
        );
        assert_eq!(super::further_results(program, addr), 1, "{name}");
    }
    assert_eq!(
        super::stated_results(program.image(), function("main.main")),
        None
    );
}

#[test]
fn a_result_a_caller_passes_to_another_call_is_read() {
    let root = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."));
    for (file, name, further) in [
        // It returns a pair in x0 and x1, which its callers pass on to the
        // error handler.
        (
            "rust_probe_arm64",
            "<alloc::raw_vec::RawVecInner>::grow_amortized",
            1,
        ),
        // A function its callers call again with the register as it left it
        // shows nothing by that: whether it reads the register is inferred
        // as much as what it returns there.
        (
            "compilers/rust_probe.rust1.66",
            "gimli::read::rnglists::RngListIter<R>::next",
            0,
        ),
        (
            "compilers/rust_probe.rust1.66",
            "addr2line::ResDwarf<R>::parse",
            0,
        ),
    ] {
        let path = root.join("tests/fixtures").join(file);
        let program = vlk_program::program::Program::new(crate::lift::load(&path).unwrap());
        let mut functions = program.image().functions.values();
        let function = functions
            .find(|function| function.name.as_deref() == Some(name))
            .expect(name);
        let found = super::further_results(&program, function.addr);
        assert_eq!(found, further, "{name}");
    }
}

/// A function that writes the register of a float last returns that float, not what a call
/// left in the other one, unless it has used the float for something else.
#[test]
fn a_float_written_last_is_returned_instead() {
    let loaded = || Stmt::assign(RegRef::new(FLOAT, 64), Expr::load(Expr::number(0x1000), 8));
    let ret = || Stmt::ret(Expr::reg(vlk_arch::arch::RETURN, 64));
    assert_eq!(after_call(vec![ret()]), Fate::Returned);
    assert_eq!(after_call(vec![loaded(), ret()]), Fate::Unused);
    let kept = Stmt::store(Expr::number(0x2000), Expr::reg(FLOAT, 64), 8);
    assert_eq!(after_call(vec![loaded(), kept, ret()]), Fate::Returned);
}

#[test]
fn a_result_in_memory_has_no_second_register() {
    use vlk_arch::arch::x86::{RAX, RBX, RDX};
    use vlk_ir::ir::BinOp;
    use vlk_types::types::Convention;

    const RSI: RegisterIndex = 6;
    const RDI: RegisterIndex = 7;
    let low = |register, value| {
        let kept = Expr::bin(BinOp::And, Expr::reg(register, 64), Expr::number(!0xff));
        assign(register, Expr::bin(BinOp::Or, kept, value))
    };
    let store = Stmt::store(Expr::reg(RBX, 64), Expr::number(1), 1);
    let in_memory = |stmts: Vec<Stmt>, taken: &[RegisterIndex]| {
        let body = std::iter::once(assign(RBX, Expr::reg(RDI, 64)))
            .chain(stmts)
            .chain([
                assign(RAX, Expr::reg(RBX, 64)),
                Stmt::ret(Expr::reg(RAX, 64)),
            ])
            .collect();
        let blocks = [Block {
            start: 0,
            stmts: body,
        }];
        super::returned::in_memory(
            vlk_base::target::Isa::X86_64,
            Convention::SysV,
            &blocks,
            RDX,
            taken,
        )
    };
    let byte = low(RDX, Expr::number(1));
    assert!(in_memory(vec![byte.clone(), store.clone()], &[RDI, RSI]));
    // As `or %sil, %dl`, which reads the byte it writes.
    let joined = low(
        RDX,
        Expr::bin(BinOp::Or, Expr::reg(RDX, 8), Expr::reg(RSI, 8)),
    );
    assert!(in_memory(
        vec![byte.clone(), joined, store.clone()],
        &[RDI, RSI]
    ));
    // A slice of what it filled: the length is a value of its own.
    let length = assign(RDX, Expr::reg(RSI, 64));
    assert!(!in_memory(vec![length, store.clone()], &[RDI, RSI]));
    assert!(!in_memory(vec![store.clone()], &[RDI, RSI, RDX]));
    let cleared = assign(RDX, Expr::number(0));
    assert!(!in_memory(vec![cleared, byte.clone(), store], &[RDI, RSI]));
    assert!(!in_memory(vec![byte], &[RDI, RSI]), "nothing is stored");
}

/// `next_back` leaves an `Option` in memory and part of a register its callers keep
/// only where they put another value in it.
#[test]
fn a_function_that_returns_in_memory_returns_no_pair() {
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures/rust_probe_stripped");
    let program = vlk_program::program::Program::new(crate::lift::load(&path).unwrap());
    assert_eq!(super::further_results(&program, 0x40b90), 0);
}

/// `jmp rax` through a table: a case that only returns leaves the address of itself in the
/// register, which is no result, but one that reads it needs it.
#[test]
fn a_register_a_table_jump_went_through_holds_no_result() {
    use vlk_base::target::Isa;
    use vlk_ir::ir::Operation;
    let rax = vlk_arch::arch::RETURN;
    let returns = || Stmt::ret(Expr::reg(rax, 64));
    let reads = Stmt::store(Expr::reg(7, 64), Expr::reg(rax, 64), 8);
    let index = 1;
    for (name, first, index, forgotten) in [
        ("a case returns", vec![returns()], index, true),
        ("a case reads it", vec![reads, returns()], index, false),
        ("the switch reads it", vec![returns()], rax, false),
    ] {
        let switch = Stmt::from(StmtKind::Switch {
            width: 64,
            index: Expr::reg(index, 64),
            cases: vec![(0, 0x10), (1, 0x20)],
            default: None,
            open: false,
        });
        let second = vec![assign(rax, Expr::number(1)), returns()];
        let mut blocks = crate::testing::function(
            Isa::X86_64,
            vec![vec![assign(rax, Expr::number(0x10)), switch], first, second],
        )
        .code
        .blocks;
        super::forget_jump_targets(
            &vlk_loader::loader::Image::from_code(Isa::X86_64, 0, vec![0xc3]),
            &mut blocks,
            &[(0, rax)],
        );
        let left = blocks[0].stmts.iter().rev().nth(1).unwrap();
        let found = matches!(
            &left.kind,
            StmtKind::Assign {
                value: Expr::Apply {
                    op: Operation::Undefined,
                    ..
                },
                ..
            }
        );
        assert_eq!(found, forgotten, "{name}");
        let set = super::returned::set_on_every_path(
            &blocks,
            &[rax],
            Registers::default(),
            &mut |_| None,
            &mut |_| false,
            None,
        );
        assert_eq!(set == 0, forgotten, "{name}");
    }
}

#[test]
fn only_a_variadic_import_reads_the_count_of_floats() {
    const SLOT: u64 = 0x1000;
    let handed = |name: &str| {
        let mut image =
            vlk_loader::loader::Image::from_code(vlk_base::target::Isa::X86_64, 0, vec![0xc3]);
        image.imports.insert(SLOT, name.to_owned());
        let call = Stmt::from(Call {
            through: Some(Expr::load(Expr::address(SLOT), 8)),
            ..Call::new(
                vlk_types::types::CallKind::Invoke,
                vlk_types::types::Convention::SysV,
            )
        });
        let result = Followed {
            register: vlk_arch::arch::RETURN,
            instead: None,
        };
        let program = vlk_program::program::Program::new(image);
        super::handed(&program, &call, result, &mut Default::default())
    };
    assert_eq!(handed("free"), Fate::Unused);
    assert_eq!(handed("printf"), Fate::Read);
}

/// Closures and methods called only through a pointer; the last leaves the old value an
/// exchange gives in the second register.
#[test]
fn a_go_function_no_call_names_returns_what_it_leaves_unread() {
    for (file, name, further) in [
        (
            "compilers/go_probe.go1.19",
            "runtime.(*pageAlloc).sysGrow.func1",
            1,
        ),
        (
            "compilers/go_probe.go1.19",
            "runtime.(*scavengerState).init.func2",
            1,
        ),
        ("go_probe_arm64_1_27", "runtime.traceback2.func1", 1),
        ("go_probe_arm64_1_27", "runtime.finalizercommit", 0),
        (
            "compilers/go_probe.go1.25",
            "internal/runtime/atomic.(*Int32).Store",
            0,
        ),
        (
            "compilers/go_probe.go1.25",
            "runtime.sigprofNonGoWrapper",
            0,
        ),
    ] {
        let path =
            std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../../tests/fixtures"));
        let program =
            vlk_program::program::Program::new(crate::lift::load(&path.join(file)).unwrap());
        let mut functions = program.image().functions.values();
        let named =
            |function: &&vlk_loader::loader::Function| function.name.as_deref() == Some(name);
        let addr = functions
            .find(named)
            .unwrap_or_else(|| panic!("{name}"))
            .addr;
        assert_eq!(
            super::further_results(&program, addr),
            further,
            "{file} {name}"
        );
    }
}

/// What an instruction leaves in the second register is a result where it is there for
/// nothing else.
#[test]
fn a_value_left_unread_is_a_result_where_nothing_else_needs_its_instruction() {
    use vlk_base::target::Isa;
    use vlk_ir::ir::{BinOp, Cond, Operation, TEMP_BASE};
    let image = vlk_loader::loader::Image::from_code(Isa::X86_64, 0, Vec::new());
    let program = vlk_program::program::Program::new(image);
    let (rax, rdx, rsi) = (vlk_arch::arch::RETURN, 2, 6);
    let sum = || Expr::bin(BinOp::Add, Expr::reg(rdx, 64), Expr::reg(rsi, 64));
    let at = |address: u64, mut stmt: Stmt| {
        stmt.at = Some(address);
        stmt
    };
    let load = |offset: i64| {
        let address = Expr::bin(BinOp::Add, Expr::reg(rsi, 64), Expr::number(offset as u64));
        Expr::load(address, 8)
    };
    let returns = || Stmt::ret(Expr::reg(rax, 64));
    let branch = || Stmt {
        at: Some(2),
        kind: StmtKind::Brif {
            cond: Cond::Eq,
            width: 64,
            lhs: Expr::reg(TEMP_BASE, 64),
            rhs: Expr::number(0),
            target: 0x20,
        },
    };
    let again = |register: RegisterIndex| Stmt {
        at: Some(2),
        kind: StmtKind::Brif {
            cond: Cond::Ne,
            width: 64,
            lhs: Expr::reg(register, 64),
            rhs: Expr::number(0),
            target: 0,
        },
    };
    let undefined = Expr::apply(Operation::Undefined, Vec::new());
    let moved = Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::number(8));
    let of = |op| Expr::bin(op, Expr::reg(rax, 64), Expr::reg(TEMP_BASE, 64));
    let product = [
        at(1, assign(TEMP_BASE, Expr::reg(rsi, 64))),
        at(1, assign(rdx, of(BinOp::MulHigh))),
        at(1, assign(rax, of(BinOp::Mul))),
    ];
    let too_wide = Stmt {
        at: Some(2),
        kind: StmtKind::Brif {
            cond: Cond::Ne,
            width: 64,
            lhs: Expr::reg(rdx, 64),
            rhs: Expr::number(0),
            target: 0x20,
        },
    };
    for (name, first, second, expected) in [
        ("a sum", vec![at(1, assign(rdx, sum()))], vec![], true),
        (
            "a sum a loop adds to",
            vec![at(1, assign(rdx, sum())), again(rax)],
            vec![],
            true,
        ),
        (
            "a sum a loop goes on by",
            vec![at(1, assign(rdx, sum())), again(rdx)],
            vec![],
            false,
        ),
        (
            "its flags are read",
            vec![
                assign(TEMP_BASE, sum()),
                at(1, assign(rdx, sum())),
                branch(),
            ],
            vec![],
            false,
        ),
        (
            "both words of a pair are loaded",
            vec![at(1, assign(rax, load(0))), at(1, assign(rdx, load(8)))],
            vec![],
            true,
        ),
        (
            "the first register held their address",
            vec![
                at(1, assign(TEMP_BASE, load(0))),
                at(1, assign(rdx, load(8))),
                at(1, assign(rax, Expr::reg(TEMP_BASE, 64))),
            ],
            vec![],
            true,
        ),
        (
            "a remainder beside its quotient",
            vec![
                assign(TEMP_BASE, sum()),
                at(1, assign(rdx, load(0))),
                at(1, assign(rax, Expr::reg(TEMP_BASE, 64))),
            ],
            vec![],
            false,
        ),
        ("the high word of a product", product.to_vec(), vec![], true),
        (
            "the high word of a product that may be too wide",
            product.into_iter().chain([too_wide]).collect(),
            vec![],
            false,
        ),
        (
            "a pop moves the stack",
            vec![at(1, assign(rdx, load(0))), at(1, assign(4, moved))],
            vec![],
            false,
        ),
        (
            "a constant",
            vec![at(1, assign(rdx, Expr::number(3)))],
            vec![at(4, assign(rax, Expr::reg(rsi, 64)))],
            true,
        ),
        (
            "a constant that a later one may be made of",
            vec![at(1, assign(rdx, Expr::number(3)))],
            vec![at(4, assign(rax, Expr::number(15)))],
            false,
        ),
        (
            "the address of a case",
            vec![at(1, assign(rdx, undefined))],
            vec![],
            false,
        ),
    ] {
        let second = second.into_iter().chain([returns()]).collect();
        let function = crate::testing::function(Isa::X86_64, vec![first, second, vec![returns()]]);
        assert_eq!(
            super::returned::leaves_unread(&program, &function.code.blocks, rdx, true),
            expected,
            "{name}"
        );
    }
}

/// The code of a function that returns what a call through a pointer left shows one register or
/// two alike. Another value on some path to a return tells that the second is none.
#[test]
fn a_function_that_returns_what_an_unknown_call_left_may_return_two_registers() {
    use vlk_base::target::Isa;
    use vlk_ir::ir::Cond;
    use vlk_types::types::Convention;
    let image = vlk_loader::loader::Image::from_code(Isa::I386, 0, Vec::new());
    let (eax, edx, esi) = (vlk_arch::arch::RETURN, 2, 6);
    let call = || {
        let call = Call::through(Expr::reg(esi, 32), Convention::Cdecl);
        Stmt::from(call.with_results(Isa::I386))
    };
    let returns = || Stmt::ret(Expr::reg(eax, 32));
    let skips = || Stmt {
        at: Some(2),
        kind: StmtKind::Brif {
            cond: Cond::Eq,
            width: 32,
            lhs: Expr::reg(esi, 32),
            rhs: Expr::number(0),
            target: 0x20,
        },
    };
    for (name, first, second, expected) in [
        ("both left", vec![call()], vec![], true),
        (
            "an argument of a later call",
            vec![call(), assign(edx, Expr::number(1))],
            vec![call()],
            true,
        ),
        (
            "a path without the call",
            vec![skips()],
            vec![call()],
            false,
        ),
        (
            "another first result",
            vec![call()],
            vec![assign(eax, Expr::number(1))],
            false,
        ),
        ("no call", vec![], vec![], false),
    ] {
        let blocks = vec![first, second, vec![returns()]];
        let function = crate::testing::function(Isa::I386, blocks);
        assert_eq!(
            super::left_by_call(&image, &function.code.blocks, edx),
            expected,
            "{name}"
        );
    }
}

#[test]
fn a_value_a_call_takes_on_another_path_is_not_set_for_the_return() {
    use vlk_arch::arch::RETURN;
    use vlk_types::types::{CallKind, Convention};
    let isa = vlk_base::target::Isa::AArch64;
    let call = || {
        Stmt::from(Call {
            target: Some(0x1000),
            outputs: vlk_ir::ir::fallback_call_outputs(Convention::Aapcs64, isa, None),
            ..Call::new(CallKind::Invoke, Convention::Aapcs64)
        })
    };
    let blocks = |taken: Vec<Stmt>| {
        let zero = Expr::number(0);
        let branch = Stmt::branch_if(vlk_ir::ir::Cond::Eq, 64, Expr::reg(9, 64), zero, 2);
        let sets = assign(RETURN, Expr::reg(8, 64));
        [
            vec![sets, branch],
            taken,
            vec![Stmt::ret(Expr::reg(RETURN, 64))],
        ]
        .into_iter()
        .enumerate()
        .map(|(index, stmts)| Block {
            start: index as u64,
            stmts,
        })
        .collect::<Vec<_>>()
    };
    assert!(!super::returns_value(isa, &blocks(vec![call()])));
    let cleared = assign(RETURN, Expr::number(0));
    assert!(super::returns_value(isa, &blocks(vec![cleared, call()])));
}

#[test]
fn a_register_handed_to_an_unknown_function_is_no_argument_where_no_caller_sets_it() {
    let nothing = |before: u32| {
        // cbz x9, 0x14; stp x29, x30, [sp, #-16]!; blr x9; ldp x29, x30, [sp], #16; ret; ret
        // stp x29, x30, [sp, #-16]!; `before`; bl 0; mov x0, #1; ldp x29, x30, [sp], #16; ret
        // nop; ret
        let code = [
            0xb400_00a9_u32,
            0xa9bf_7bfd,
            0xd63f_0120,
            0xa8c1_7bfd,
            0xd65f_03c0,
            0xd65f_03c0,
            0xa9bf_7bfd,
            before,
            0x97ff_fff8,
            0xd280_0020,
            0xa8c1_7bfd,
            0xd65f_03c0,
            0xd503_201f,
            0xd65f_03c0,
        ];
        let bytes: Vec<u8> = code.iter().flat_map(|word| word.to_le_bytes()).collect();
        let end = bytes.len() as u64;
        let isa = vlk_base::target::Isa::AArch64;
        let mut image = vlk_loader::loader::Image::from_code(isa, 0, bytes);
        for (addr, end) in [(0, 0x18), (0x18, 0x34), (0x34, end)] {
            let function = vlk_loader::loader::Function {
                addr,
                size: Some(end - addr),
                size_estimated: false,
                name: None,
                aliases: Vec::new(),
                library: None,
                sources: Vec::new(),
            };
            image.functions.insert(addr, function);
        }
        let program = vlk_program::program::Program::new(image);
        super::left_alone::passes_nothing(&program, 0)
    };
    // bl 0x34
    assert!(nothing(0x9400_0006));
    // mov x0, #5
    assert!(!nothing(0xd280_00a0));
}
