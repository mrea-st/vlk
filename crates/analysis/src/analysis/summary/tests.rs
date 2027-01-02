use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use vlk_base::target::Isa;
use vlk_loader::loader::{Function, Image, Section};
use vlk_program::program::{Further, Summary};

#[test]
fn dependent_parts_run_once_after_all_their_callees() {
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(4)
        .build()
        .unwrap();
    let callees = [vec![], vec![], vec![0, 1], vec![0], vec![2, 3], vec![4]];
    let finished: Vec<AtomicUsize> = (0..callees.len()).map(|_| AtomicUsize::new(0)).collect();
    let pending = super::PendingParts {
        waiting: callees
            .iter()
            .map(|calls| AtomicUsize::new(calls.len()))
            .collect(),
        dependents: vec![vec![2, 3], vec![2], vec![4], vec![4], vec![5], vec![]],
        work: |index: usize| {
            for &callee in &callees[index] {
                assert_eq!(finished[callee].load(Ordering::Acquire), 1);
            }
            assert_eq!(finished[index].fetch_add(1, Ordering::Release), 0);
        },
    };
    pool.scope(|scope| {
        scope.spawn(|scope| pending.run(scope, 0));
        scope.spawn(|scope| pending.run(scope, 1));
    });
    for count in finished {
        assert_eq!(count.into_inner(), 1);
    }
}

fn image(words: &[u32]) -> Image {
    let code: Vec<_> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
    let size = code.len() as u64;
    let mut image = Image::from_code(Isa::AArch64, 0, code);
    image.functions.insert(
        0,
        Function {
            addr: 0,
            size: Some(size),
            size_estimated: false,
            name: Some("exception_test".to_owned()),
            aliases: Vec::new(),
            library: None,
            sources: Vec::new(),
        },
    );
    image
}

#[test]
fn an_argument_passed_on_to_a_function_that_does_not_read_it_is_not_read() {
    // sub x1, x1, #1; b 8; 8: add x0, x1, x1; ret
    let mut image = image(&[0xd100_0421, 0x1400_0001, 0x8b01_0020, 0xd65f_03c0]);
    let mut callee = image.functions[&0].clone();
    callee.addr = 8;
    for function in [image.functions.get_mut(&0).unwrap(), &mut callee] {
        function.size = Some(8);
    }
    image.functions.insert(8, callee);
    let program = vlk_program::program::Program::new(image);
    let registers = vlk_types::types::Convention::Aapcs64.arguments();
    for function in [8, 0] {
        let arguments = super::summary(&program, function).arguments.unwrap();
        assert!(arguments.registers().eq(registers[..2].iter().copied()));
        assert_eq!(arguments.read, Some([registers[1]].into_iter().collect()));
    }
}

/// Nothing settles the stub before the function that calls through it.
#[test]
fn a_call_through_a_stub_of_the_image_asks_the_function_it_reaches() {
    // b 0; the stub, 4: ret; 8: bl 4; ret; 0x10: b 4
    let words = [
        0x1400_0000,
        0xd65f_03c0,
        0x97ff_ffff,
        0xd65f_03c0,
        0x17ff_fffd,
    ];
    let mut image = image(&words);
    for (addr, size) in [(0, 4), (4, 4), (8, 8), (0x10, 4)] {
        let function = Function {
            addr,
            size: Some(size),
            ..image.functions[&0].clone()
        };
        image.functions.insert(addr, function);
    }
    image.local_stubs.insert(4, 0);
    let program = vlk_program::program::Program::new(image);
    for caller in [8, 0x10] {
        assert!(super::summary(&program, caller).noreturn, "{caller:#x}");
    }
}

/// A body that is changed after the lift, here by the call the jump of `ldr x1, [x0]; br x1`
/// becomes, is the same body in the next round.
#[test]
fn a_signature_is_kept_where_the_lift_is_the_same() {
    let program = vlk_program::program::Program::new(image(&[0xf940_0001, 0xd61f_0020]));
    let again = |seen: Option<&super::CachedSignature>| {
        super::compute(&program, 0, &|_| Summary::default(), seen, false)
            .2
            .expect("recovered signature")
    };
    let first = again(None);
    assert!(!Arc::ptr_eq(&first.lifted, &first.blocks));
    assert!(Arc::ptr_eq(
        &first.signature,
        &again(Some(&first)).signature
    ));
}

#[test]
fn summary_body_splits_exception_boundaries_and_agrees_with_main_stack_recovery() {
    let mut program = vlk_program::program::Program::new(image(&[
        0x94000010, 0xf90003ff, 0x14000002, 0xd503201f, 0xf94003e0, 0xd65f03c0,
    ]));
    program.image_mut().set_landing_pad(12, vec![(0, 4)]);
    let summaries = |_| Summary::default();
    let blocks = super::body(&program, 0, &summaries).expect("summary body");
    for start in [4, 12, 16] {
        assert!(
            blocks.iter().any(|block| block.start == start),
            "{blocks:?}"
        );
    }
    let first = &blocks[0];
    assert!(matches!(
        first.stmts.last(),
        Some(vlk_ir::ir::Stmt {
            kind: vlk_ir::ir::StmtKind::Call(_),
            ..
        })
    ));
    let (summary, _, seen) = super::compute(&program, 0, &summaries, None, false);
    let seen = seen.expect("recovered summary");
    let signature = &seen.signature;
    let repeated = super::body(&program, 0, &summaries).expect("cached exception body");
    assert!(Arc::ptr_eq(&blocks, &repeated));
    let (_, _, repeated_seen) = super::compute(&program, 0, &summaries, Some(&seen), false);
    assert!(Arc::ptr_eq(
        signature,
        &repeated_seen.expect("cached signature").signature
    ));
    assert_eq!(signature.stack, vec![0]);
    let arguments = summary.arguments.expect("known arguments");
    let convention = crate::lift::convention_of(&program, 0);
    assert!(arguments.stack(convention).eq([(0, 8)]));
    // Nothing tells what the callee takes, so the registers may pass on arguments.
    assert!(
        arguments
            .registers()
            .eq(convention.arguments().iter().copied())
    );
    let main =
        super::super::lift_function(&program, &program.image().functions[&0]).expect("main lift");
    assert_eq!(
        main.ir
            .declaration
            .stack_params
            .iter()
            .map(|param| param.offset)
            .collect::<Vec<_>>(),
        signature.stack
    );
    program.image_mut().set_landing_pad(12, vec![(0, 8)]);
    let changed = super::body(&program, 0, &summaries).expect("different exception boundaries");
    assert!(!Arc::ptr_eq(&blocks, &changed));
    assert!(changed.iter().any(|block| block.start == 8));
}

#[test]
fn summary_bodies_with_jump_tables_are_kept_while_their_lifts_are() {
    let fixture = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures/switch_jumptable_x64.o");
    let program = vlk_program::program::Program::new(crate::lift::load(&fixture).expect("fixture"));
    let summaries = |_| Summary::default();
    let (addr, first) = program
        .image()
        .functions
        .keys()
        .find_map(|&addr| {
            let blocks = super::body(&program, addr, &summaries)?;
            blocks
                .iter()
                .any(|block| {
                    matches!(
                        block.stmts.last(),
                        Some(vlk_ir::ir::Stmt {
                            kind: vlk_ir::ir::StmtKind::Switch { .. },
                            ..
                        })
                    )
                })
                .then_some((addr, blocks))
        })
        .expect("a function with a jump table");
    let again = super::body(&program, addr, &summaries).expect("kept body");
    assert!(Arc::ptr_eq(&first, &again));
    program.facts().lifts.clear();
    let relifted = super::body(&program, addr, &summaries).expect("body lifted again");
    assert!(!Arc::ptr_eq(&first, &relifted));
    assert_eq!(format!("{first:?}"), format!("{relifted:?}"));
}

/// Parameter kinds left until asked are those settled with the summaries.
#[test]
fn summaries_prepared_together_are_those_asked_for_one_by_one() {
    for fixture in ["cpp_virtual_x64.elf", "calls_a64.elf", "go_probe"] {
        let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
            .join("tests/fixtures")
            .join(fixture);
        let one_by_one = vlk::service::Binary::open(&path).expect("fixture");
        for &addr in one_by_one.image().functions.keys() {
            super::summary(one_by_one.program(), addr);
        }
        let summaries =
            |binary: &vlk::service::Binary| binary.program().facts().summaries.entries();
        let kinds = |binary: &vlk::service::Binary| {
            let program = binary.program();
            summaries(binary)
                .into_iter()
                .map(|(addr, _)| (addr, super::parameter_kinds(program, addr)))
                .collect::<Vec<_>>()
        };
        let together = vlk::service::Binary::open(&path).expect("fixture");
        super::prepare(together.program(), None).expect("no deadline");
        assert!(!summaries(&together).is_empty(), "{fixture}");
        assert_eq!(summaries(&together), summaries(&one_by_one), "{fixture}");
        assert_eq!(kinds(&together), kinds(&one_by_one), "{fixture}");
    }
}

/// Nothing settles the function a variable holds before the one that calls through it.
#[test]
fn a_call_through_a_variable_asks_the_function_it_holds_first() {
    // 0: mov x8, #0x1000; ldr x8, [x8]; blr x8; ret; 0x10: the same with br x8
    // 0x20: add x0, x0, #1; ret; the variable at 0x1000 holds 0x20
    let words = [
        0xd282_0008,
        0xf940_0108,
        0xd63f_0100,
        0xd65f_03c0,
        0xd282_0008,
        0xf940_0108,
        0xd61f_0100,
        0,
        0x9100_0400,
        0xd65f_03c0,
        0x20,
        0,
    ];
    let mut image = image(&words);
    for (addr, size) in [(0, 0x10), (0x10, 0xc), (0x20, 8)] {
        let function = Function {
            addr,
            size: Some(size),
            ..image.functions[&0].clone()
        };
        image.functions.insert(addr, function);
    }
    image.sections[0].size = 0x28;
    let data = Section {
        name: ".data".to_owned(),
        vaddr: 0x1000,
        size: 8,
        file_offset: Some(0x28),
        file_size: 8,
        executable: false,
        read_only: false,
        ..image.sections[0].clone()
    };
    image.sections.push(data);
    let program = vlk_program::program::Program::new(image);
    let first = vlk_types::types::Convention::Aapcs64.arguments()[0];
    for caller in [0, 0x10] {
        let arguments = super::summary(&program, caller).arguments.unwrap();
        assert!(arguments.registers().eq([first]), "{caller:#x}");
    }
}

/// Two functions that call each other and only hand a pointer on know it as one from the
/// function that reads through it.
#[test]
fn a_pointer_handed_on_around_a_cycle_is_one_for_each_function() {
    // 0: sub x1, x1, #1; b 0x10; 0x10: cbz x1, 0x18; b 0; b 0x20; 0x20: ldrb w0, [x0]; ret
    let words = [
        0xd100_0421,
        0x1400_0003,
        0,
        0,
        0xb400_0041,
        0x17ff_fffb,
        0x1400_0002,
        0,
        0x3940_0000,
        0xd65f_03c0,
    ];
    let mut image = image(&words);
    for (addr, size) in [(0, 8), (0x10, 0xc), (0x20, 8)] {
        let function = Function {
            addr,
            size: Some(size),
            ..image.functions[&0].clone()
        };
        image.functions.insert(addr, function);
    }
    let program = vlk_program::program::Program::new(image);
    for addr in [0, 0x10, 0x20] {
        assert_eq!(
            super::parameter_kinds(&program, addr).pointers,
            1,
            "{addr:#x}"
        );
    }
}

#[test]
fn landing_pads_of_an_extent_are_those_a_scan_of_all_finds() {
    let mut image = image(&[0xd65f03c0]);
    let pads: [(u64, &[(u64, u64)]); 6] = [
        (0x10, &[(0, 4), (40, 44)]),
        (0x18, &[(8, 8)]),
        (0x30, &[(0, 100)]),
        (0x50, &[(20, 24), (24, 28)]),
        (0x90, &[(60, 64)]),
        (0x200, &[(30, 20)]),
    ];
    for (pad, sites) in pads {
        image.set_landing_pad(pad, sites.to_vec());
    }
    for start in (0..0x220).step_by(4) {
        for length in [0, 4, 8, 40, 0x100] {
            let extent = start..start + length;
            let scanned: Vec<_> = image
                .landing_pads
                .iter()
                .filter(|(pad, sites)| {
                    extent.contains(*pad)
                        || sites
                            .iter()
                            .any(|(from, to)| from < to && extent.start < *to && *from < extent.end)
                })
                .map(|(&pad, sites)| (pad, sites.clone()))
                .collect();
            assert_eq!(image.landing_pads_of(extent.clone()), scanned, "{extent:?}");
        }
    }
}

#[test]
fn main_and_summary_keep_metadata_for_an_outside_landing_pad() {
    let mut program = vlk_program::program::Program::new(image(&[
        0x94000010, 0xf90003ff, 0x14000002, 0xd503201f, 0xf94003e0, 0xd65f03c0,
    ]));
    program.image_mut().set_landing_pad(0x100, vec![(0, 4)]);
    let pads = program.image().landing_pads_of(0..24);
    assert_eq!(pads, vec![(0x100, vec![(0, 4)])]);
    assert_eq!(
        super::super::exceptions::exception_starts(&pads, 0..24),
        rustc_hash::FxHashSet::from_iter([4])
    );
    let (_, _, seen) = super::compute(&program, 0, &|_| Summary::default(), None, false);
    let signature = seen.expect("summary with missing pad").signature;
    assert_eq!(signature.stack, vec![0]);
    let main = super::super::lift_function(&program, &program.image().functions[&0])
        .expect("main with missing pad");
    assert_eq!(
        main.ir
            .declaration
            .stack_params
            .iter()
            .map(|param| param.offset)
            .collect::<Vec<_>>(),
        signature.stack
    );
}

#[test]
fn a_protected_range_changed_in_the_image_changes_the_signature() {
    let mut program = vlk_program::program::Program::new(image(&[
        0x94000020, 0xf90003ff, 0x14000001, 0x9400001d, 0x14000003, 0xd503201f, 0x14000001,
        0xf94003e0, 0xd65f03c0,
    ]));
    let signature = |program: &vlk_program::program::Program| {
        let summaries = |_| Summary::default();
        let (_, _, seen) = super::compute(program, 0, &summaries, None, false);
        seen.expect("a function with a body").signature
    };
    program.image_mut().set_landing_pad(20, vec![(12, 16)]);
    assert!(signature(&program).stack.is_empty());
    program.image_mut().set_landing_pad(20, vec![(0, 16)]);
    assert_eq!(signature(&program).stack, vec![0]);
}

#[test]
fn raw_stack_summary_agrees_with_callee_and_caller_inputs() {
    use vlk_ir::ir::{BinOp, Call, Expr, Stmt, StmtKind};
    use vlk_types::types::Convention;

    let fixture = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures/go_probe");
    let mut binary = vlk::service::Binary::open(&fixture).expect("fixture");
    let callee = 0x461c80;
    let caller = 0x403b40;
    {
        let program = binary.program();
        assert_eq!(
            crate::lift::convention_of(program, callee),
            Convention::GoAbi0
        );
        let summary = super::summary(program, callee);
        let arguments = summary.arguments.expect("known arguments");
        assert!(arguments.stack(Convention::GoAbi0).eq([(0, 8)]));
        let lookup = |target| super::summary(program, target);
        let raw = super::body(program, callee, &lookup).expect("raw callee");
        assert!(raw.iter().any(|block| matches!(
            block.stmts.last(),
            Some(Stmt {
                kind: StmtKind::BrIndirect { .. },
                ..
            })
        )));
        let raw = super::body(program, caller, &lookup).expect("raw caller");
        let arguments = raw
            .iter()
            .flat_map(|block| &block.stmts)
            .find_map(|stmt| match &stmt.kind {
                StmtKind::Call(call)
                    if let Call {
                        target: Some(target),
                        args: Some(args),
                        ..
                    } = &**call
                        && *target == callee =>
                {
                    Some(args)
                }
                _ => None,
            })
            .expect("call arguments");
        assert_eq!(
            arguments,
            &vec![Expr::load(
                Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::number(0)),
                8
            )]
        );
    }
    let full = binary.analysis(callee, None).expect("callee analysis");
    assert_eq!(full.ir.declaration.stack_params.len(), 1);
    assert_eq!(full.ir.declaration.stack_params[0].offset, 8);
    assert_eq!(full.ir.declaration.stack_params[0].size, 8);
    let arguments = super::summary(binary.program(), callee).arguments;
    let arguments = arguments.expect("known arguments");
    assert_eq!(arguments.stack(Convention::GoAbi0).count(), 1);
    let caller = binary.analysis(caller, None).expect("caller analysis");
    let arguments = caller
        .ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .find_map(|stmt| match &stmt.kind {
            StmtKind::Call(call)
                if let Call {
                    target: Some(target),
                    args: Some(args),
                    ..
                } = &**call
                    && *target == callee =>
            {
                Some(args)
            }
            _ => None,
        })
        .expect("analyzed call arguments");
    assert_eq!(
        arguments.as_slice(),
        &[Expr::bin(
            BinOp::Add,
            Expr::reg(4, 64),
            Expr::number((-24_i64) as u64),
        )]
    );
}

/// The summaries of Go runtime functions whose prototypes vlk knows, and
/// how many summaries computing each one leaves: the walk of the call
/// graph stops at a known prototype.
#[test]
fn known_go_runtime_summaries() {
    use vlk_types::types::{AbiLocation, Passing, Registers};
    let fixture = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures/go_probe");
    let mut program =
        vlk_program::program::Program::new(crate::lift::load(&fixture).expect("fixture"));
    assert!(!program.image().go_argument_sizes.is_empty());
    let address = |program: &vlk_program::program::Program, name: &str| {
        program
            .image()
            .functions
            .iter()
            .find_map(|(&addr, function)| (function.name.as_deref() == Some(name)).then_some(addr))
            .unwrap_or_else(|| panic!("{name}"))
    };
    // `None` for the clobbers of the function's convention.
    for (name, arity, stack, clobbers, noreturn, pointers, computed) in [
        (
            "main.divmod",
            2,
            0,
            Some(Registers::from_low(13)),
            false,
            None,
            Some(2),
        ),
        ("runtime.printlock", 0, 0, None, false, None, Some(1)),
        (
            "runtime.morestack_noctxt",
            0,
            1,
            Some(Registers::from_low(1u128 << vlk_arch::arch::x86::RDX)),
            true,
            None,
            Some(1),
        ),
        // The prototypes take a pointer the register signature does not.
        ("runtime.unlock2", 1, 0, None, false, Some(0), Some(1)),
        ("runtime.mcall", 1, 0, None, false, Some(0), None),
    ] {
        // Nothing is known of the program again.
        program.image_mut();
        let addr = address(&program, name);
        let summary = super::summary(&program, addr);
        let convention = crate::lift::convention_of(&program, addr).clobbered();
        let arguments = summary.arguments.expect("known arguments");
        let called = crate::lift::convention_of(&program, addr);
        assert_eq!(arguments.count_in(called.arguments()), arity, "{name}");
        assert_eq!(arguments.count_in(called.float_arguments()), 0, "{name}");
        assert_eq!(arguments.stack(called).count(), stack, "{name}");
        assert_eq!(
            summary.clobbers,
            Some(clobbers.unwrap_or(convention)),
            "{name}"
        );
        assert_eq!(summary.noreturn, noreturn, "{name}");
        assert!(!summary.narrow_return, "{name}");
        if let Some(computed) = computed {
            let count = program.facts().summaries.entries().len();
            assert_eq!(count, computed, "{name}");
        }
        if let Some(pointers) = pointers {
            assert_eq!(
                super::parameter_kinds(&program, addr).pointers,
                pointers,
                "{name}"
            );
        }
    }
    // The closure's register comes before the words of the stack, as the function declares it.
    let addr = address(&program, "runtime.morestack");
    let places: Vec<_> = super::summary(&program, addr)
        .arguments
        .expect("known arguments")
        .values
        .iter()
        .map(|value| value.passing.clone())
        .collect();
    let in_closure = |passing: &Passing| {
        matches!(passing, Passing::Direct(pieces)
            if pieces[0].location == AbiLocation::Register(vlk_arch::arch::x86::RDX))
    };
    assert_eq!(places.iter().position(in_closure), Some(0), "{places:?}");
    assert!(places.len() > 1, "{places:?}");
}

#[test]
fn a_call_into_the_middle_of_a_function_is_summarized_alike_whether_asked_for_first() {
    let program = || {
        // str x30, [sp, #-16]!; bl 0x14; ldr x30, [sp], #16; ret
        let mut words = vec![0xf81f_0ffe, 0x9400_0004, 0xf841_07fe, 0xd65f_03c0];
        // mov x0, #1; 0x14: mov x9, #2; add x0, x9, x3; ret
        words.extend([0xd280_0020, 0xd280_0049, 0x8b03_0120, 0xd65f_03c0]);
        let mut image = image(&words);
        let template = image.functions[&0].clone();
        for addr in [0, 0x10] {
            let size = Some(0x10);
            let function = Function {
                addr,
                size,
                ..template.clone()
            };
            image.functions.insert(addr, function);
        }
        vlk_program::program::Program::new(image)
    };
    let entry = 0x14;
    let summaries = |program: &vlk_program::program::Program| {
        let summaries = &program.facts().summaries;
        [0, 0x10, entry].map(|addr| summaries.get(addr))
    };
    let cold = program();
    super::prepare(&cold, None).expect("no deadline");
    super::summary(&cold, entry);
    let asked = program();
    assert_eq!(
        super::body_shown::of(&asked, 0)
            .expect("body")
            .callees
            .interior,
        [entry].into()
    );
    let clobbers = super::summary(&asked, entry).clobbers.expect("followed");
    assert!(clobbers.contains(0) && clobbers.contains(9) && !clobbers.contains(3));
    super::prepare(&asked, None).expect("no deadline");
    assert_eq!(summaries(&cold), summaries(&asked));
}

/// Each function of a cycle of twelve hands its argument registers on to the next, and
/// only the last reads x3: every one of them takes four arguments.
fn cycle_of_twelve() -> vlk_program::program::Program {
    // add x0, x0, #1; b next
    let mut words = [0x9100_0400, 0x1400_0001].repeat(11);
    // cbz x3, 2f; b first; 2: ret
    words.extend([0xb400_0043, 0x17ff_ffe9, 0xd65f_03c0]);
    let mut image = image(&words);
    let template = image.functions[&0].clone();
    for index in 0..12 {
        let addr = index * 8;
        image.functions.insert(
            addr,
            Function {
                addr,
                size: Some(if index == 11 { 12 } else { 8 }),
                ..template.clone()
            },
        );
    }
    vlk_program::program::Program::new(image)
}

#[test]
fn an_argument_is_found_all_the_way_around_a_long_cycle() {
    let program = cycle_of_twelve();
    for index in 0..12 {
        let summary = super::summary(&program, index * 8);
        let arguments = summary.arguments.expect("known arguments");
        assert_eq!(arguments.values.len(), 4, "function {index}");
        assert!(!summary.noreturn, "function {index}");
    }
}

/// A function reads its caller's frame only after a call of one that never returns and calls
/// it back.
#[test]
fn what_is_read_after_a_call_that_never_returns_is_no_argument() {
    let bl = |from: usize, to: usize| 0x9400_0000 | (to.wrapping_sub(from) as u32 & 0x3ff_ffff);
    let reader = |at: usize, fails: usize| {
        // stp x29, x30, [sp, #-16]!; cbz x0, 1f; ldp x29, x30, [sp], #16; ret
        // 1: bl fails; ldr x0, [sp, #16]; ldp x29, x30, [sp], #16; ret
        let called = bl(at + 4, fails);
        [
            0xa9bf_7bfd,
            0xb400_0060,
            0xa8c1_7bfd,
            0xd65f_03c0,
            called,
            0xf940_0be0,
            0xa8c1_7bfd,
            0xd65f_03c0,
        ]
    };
    // stp x29, x30, [sp, #-16]!; bl reader; brk #0
    let failing = |at: usize, reads: usize| [0xa9bf_7bfd, bl(at + 1, reads), 0xd420_0000];
    let reader_first = [&reader(0, 8)[..], &failing(8, 0)].concat();
    let reader_last = [&failing(0, 3)[..], &reader(3, 0)].concat();
    for (words, reads, fails) in [(reader_first, 0, 8), (reader_last, 3, 0)] {
        let mut image = image(&words);
        let template = image.functions[&0].clone();
        for (at, words) in [(reads, 8), (fails, 3)] {
            let addr = at * 4;
            let function = Function {
                addr,
                size: Some(words * 4),
                ..template.clone()
            };
            image.functions.insert(addr, function);
        }
        let program = vlk_program::program::Program::new(image);
        assert!(super::summary(&program, fails * 4).noreturn);
        let arguments = super::summary(&program, reads * 4)
            .arguments
            .expect("known");
        assert_eq!(arguments.values.len(), 1, "{:?}", arguments.values);
    }
}

#[test]
fn summaries_that_a_deadline_interrupts_are_not_kept() {
    let program = cycle_of_twelve();
    let function = program.image().functions[&0].clone();
    let deadline = std::time::Instant::now() - std::time::Duration::from_secs(1);
    assert!(matches!(
        super::prepare_callees(&program, 0, Some(deadline)),
        Err(vlk_base::error::Error::TimedOut)
    ));
    assert!(
        program
            .image()
            .functions
            .keys()
            .all(|addr| !program.facts().summaries.contains(*addr))
    );
    let later = std::time::Instant::now() + std::time::Duration::from_secs(3600);
    let bounded = super::super::analyze(&program, &function, Some(later)).unwrap();
    let unbounded = super::super::analyze(&cycle_of_twelve(), &function, None).unwrap();
    assert_eq!(
        format!("{:?}", bounded.ir.code.blocks),
        format!("{:?}", unbounded.ir.code.blocks)
    );
}

/// int f(int n, ...), which adds the next `int` to `n`, by clang -O2.
#[test]
fn a_variadic_function_that_reads_no_float_tells_its_callers() {
    let code = vec![
        0x48, 0x83, 0xec, 0x58, 0x41, 0x89, 0xc2, 0x89, 0xf8, 0x48, 0x89, 0x74, 0x24, 0xa8, 0x48,
        0x89, 0x54, 0x24, 0xb0, 0x48, 0x89, 0x4c, 0x24, 0xb8, 0x4c, 0x89, 0x44, 0x24, 0xc0, 0x4c,
        0x89, 0x4c, 0x24, 0xc8, 0x45, 0x84, 0xd2, 0x74, 0x27, 0x0f, 0x29, 0x44, 0x24, 0xd0, 0x0f,
        0x29, 0x4c, 0x24, 0xe0, 0x0f, 0x29, 0x54, 0x24, 0xf0, 0x0f, 0x29, 0x1c, 0x24, 0x0f, 0x29,
        0x64, 0x24, 0x10, 0x0f, 0x29, 0x6c, 0x24, 0x20, 0x0f, 0x29, 0x74, 0x24, 0x30, 0x0f, 0x29,
        0x7c, 0x24, 0x40, 0x48, 0x8d, 0x4c, 0x24, 0xa0, 0x48, 0x89, 0x4c, 0x24, 0x90, 0x48, 0x8d,
        0x4c, 0x24, 0x60, 0x48, 0x89, 0x4c, 0x24, 0x88, 0x48, 0xb9, 0x08, 0x00, 0x00, 0x00, 0x30,
        0x00, 0x00, 0x00, 0x48, 0x89, 0x4c, 0x24, 0x80, 0xba, 0x08, 0x00, 0x00, 0x00, 0x48, 0x83,
        0xfa, 0x28, 0x77, 0x13, 0xb9, 0x08, 0x00, 0x00, 0x00, 0x48, 0x03, 0x4c, 0x24, 0x90, 0x83,
        0xc2, 0x08, 0x89, 0x54, 0x24, 0x80, 0xeb, 0x0e, 0x48, 0x8b, 0x4c, 0x24, 0x88, 0x48, 0x8d,
        0x51, 0x08, 0x48, 0x89, 0x54, 0x24, 0x88, 0x03, 0x01, 0x48, 0x83, 0xc4, 0x58, 0xc3,
    ];
    let size = code.len() as u64;
    let mut image = Image::from_code(Isa::X86_64, 0x1000, code);
    image.functions.insert(
        0x1000,
        Function {
            addr: 0x1000,
            size: Some(size),
            size_estimated: false,
            name: Some("add".to_owned()),
            aliases: Vec::new(),
            library: None,
            sources: Vec::new(),
        },
    );
    let program = vlk_program::program::Program::new(image);
    let arguments = super::summary(&program, 0x1000)
        .arguments
        .expect("known arguments");
    assert_eq!(arguments.values.len(), 1);
    assert_eq!(
        arguments.further,
        Some(Further {
            integers: true,
            floats: false,
        })
    );
}

#[test]
fn a_register_a_function_returns_as_it_got_it_is_no_declared_argument() {
    let source = "double kept; int count;
        void none(void) { count++; }
        void put(double value) { kept = value; }";
    let directory = std::env::temp_dir().join(format!("vlk-declared-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("a directory");
    let (file, object) = (directory.join("a.c"), directory.join("a.o"));
    std::fs::write(&file, source).expect("the source");
    for target in [
        "aarch64-linux-gnu",
        "powerpc-linux-gnu",
        "riscv32-linux-gnu",
        "x86_64-linux-gnu",
    ] {
        let compiled = std::process::Command::new("clang")
            .args(["-O2", "-g", "-c", &format!("--target={target}")])
            .arg(&file)
            .arg("-o")
            .arg(&object)
            .output();
        if !compiled.is_ok_and(|output| output.status.success()) {
            vlk_base::skip_test(format!("declared arguments: no compiler for {target}"));
            continue;
        }
        let program =
            vlk_program::program::Program::new(crate::lift::load(&object).expect("an object"));
        for (name, floats) in [("none", 0), ("put", 1)] {
            let functions = program.image().functions.values();
            let addr = functions
                .filter(|function| function.name.as_deref() == Some(name))
                .map(|function| function.addr)
                .next()
                .expect("the function");
            let convention = crate::lift::convention_of(&program, addr);
            let arguments = super::summary(&program, addr)
                .arguments
                .expect("known arguments");
            let expected = &convention.float_arguments()[..floats];
            assert!(
                arguments.registers().eq(expected.iter().copied()),
                "{target} {name}: {arguments:?}"
            );
        }
    }
    std::fs::remove_dir_all(&directory).expect("the directory");
}

#[test]
fn a_function_of_a_cycle_is_summarized_once_in_a_pass() {
    // Each calls the next, and the last calls all the others.
    let part: Vec<u64> = (1..10).collect();
    let calls = |addr: u64| match addr {
        9 => (1..9).collect(),
        _ => vec![addr + 1],
    };
    let edges: FxHashMap<u64, Vec<u64>> = part.iter().map(|addr| (*addr, calls(*addr))).collect();
    let mut cycle = super::Cycle::of(&part, &FxHashSet::default(), &edges);
    let mut summarized: Vec<u64> = Vec::new();
    while let Some(members) = cycle.next() {
        for addr in members {
            if !summarized.contains(&addr) {
                cycle.changed(addr);
            }
            summarized.push(addr);
        }
    }
    let last = summarized.iter().filter(|addr| **addr == 9).count();
    assert_eq!(last, 2, "{summarized:?}");
}
