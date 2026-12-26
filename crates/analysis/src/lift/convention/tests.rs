use super::*;
use vlk_arch::arch::RegisterIndex;
use vlk_types::types::Convention;

#[test]
fn arm64_assembly_functions_that_reach_the_callers_frame_take_the_assembly_abi() {
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures/go_probe_arm64");
    let program = vlk_program::program::Program::new(crate::lift::load(&path).unwrap());
    let at = |name: &str| {
        program
            .image()
            .functions
            .values()
            .find(|function| function.name.as_deref() == Some(name))
            .map(|function| function.addr)
            .unwrap()
    };
    let taken = |name: &str| {
        let summary = crate::analysis::summary::summary(&program, at(name));
        summary.arguments.expect("known arguments")
    };
    // Arguments on the stack, a result on the stack, and Go's register
    // ABI in assembly and in Go.
    for (name, convention) in [
        ("runtime.usleep", Convention::GoAbi0Arm64),
        ("runtime.nanotime1", Convention::GoAbi0Arm64),
        ("runtime.walltime", Convention::GoAbi0Arm64),
        ("runtime.memmove", Convention::GoArm64),
        ("runtime.send", Convention::GoArm64),
    ] {
        assert_eq!(convention_of(&program, at(name)), convention, "{name}");
    }
    assert_eq!(
        taken("runtime.usleep")
            .stack(convention_of(&program, at("runtime.usleep")))
            .count(),
        1
    );
    // The goroutine in x28 survives an assembly call, except one whose
    // code sets it.
    let changes_g = |name: &str| {
        let summary = crate::analysis::summary::summary(&program, at(name));
        let convention = convention_of(&program, at(name));
        convention.clobbered_by(summary.clobbers).contains(28)
    };
    assert!(changes_g("runtime.setg"));
    assert!(!changes_g("runtime.usleep"));
    assert!(!changes_g("runtime.systemstack"));
    // The function table gives bootstrapRand no argument bytes: calls
    // pass it nothing, whatever registers its body reads.
    assert_eq!(taken("runtime.bootstrapRand").registers().count(), 0);
    let nanotime = at("runtime.nanotime1");
    assert_eq!(
        crate::analysis::summary::summary(&program, nanotime).stack_results[0],
        (0, 8)
    );
    // runtime.send stores what nanotime1 returns on the stack.
    let send = program.image().functions.get(&at("runtime.send")).unwrap();
    let analysis = crate::analysis::analyze(&program, send, None).unwrap();
    let stored = analysis.ir.code.blocks.iter().any(|block| {
        let Some(call) = block.stmts.iter().position(|stmt| {
            matches!(stmt.call(), Some(vlk_ir::ir::Call { target: Some(target), .. }) if *target == nanotime)
        }) else {
            return false;
        };
        let results: Vec<RegisterIndex> = block.stmts[call]
            .call_outputs()
            .iter()
            .map(|output| output.dest.index)
            .collect();
        block.stmts[call + 1..].iter().any(|stmt| {
            let vlk_ir::ir::StmtKind::Store { value, .. } = &stmt.kind else {
                return false;
            };
            let mut reads = rustc_hash::FxHashSet::default();
            vlk_ir::ir::visit::collect_reads(value, &mut reads);
            results.iter().any(|result| reads.contains(result))
        })
    });
    assert!(stored);
    // Go's register ABI returns findObject's third value in x2, which
    // wbBufFlush1 reads.
    let find = at("runtime.findObject");
    let flush = program
        .image()
        .functions
        .get(&at("runtime.wbBufFlush1"))
        .unwrap();
    let lifted = crate::analysis::analyze(&program, flush, None).unwrap().ir;
    let outputs: Vec<RegisterIndex> = lifted
        .code.blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .find(|stmt| {
            matches!(stmt.call(), Some(vlk_ir::ir::Call { target: Some(target), .. }) if *target == find)
        })
        .unwrap()
        .call_outputs()
        .iter()
        .map(|output| output.register)
        .collect();
    assert!(outputs.contains(&2), "{outputs:?}");
    // walltime's assembly calls the vDSO through a register under the
    // procedure call standard, which keeps x20 and x21.
    let walltime = program
        .image()
        .functions
        .get(&at("runtime.walltime"))
        .unwrap();
    let lifted = crate::analysis::analyze(&program, walltime, None)
        .unwrap()
        .ir;
    let conventions: Vec<Convention> = lifted
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match &stmt.kind {
            vlk_ir::ir::StmtKind::Call(call)
                if let vlk_ir::ir::Call {
                    through: Some(_),
                    convention,
                    ..
                } = &**call =>
            {
                Some(*convention)
            }
            _ => None,
        })
        .collect();
    assert!(!conventions.is_empty());
    assert!(
        conventions
            .iter()
            .all(|convention| *convention == Convention::Aapcs64)
    );
}

#[test]
fn an_arm64_wrapper_of_a_compiled_function_takes_the_assembly_abi() {
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures/go_probe_arm64");
    let program = vlk_program::program::Program::new(crate::lift::load(&path).unwrap());
    let conventions = |name: &str| -> Vec<Convention> {
        program
            .image()
            .functions
            .values()
            .filter(|function| function.name.as_deref() == Some(name))
            .map(|function| convention_of(&program, function.addr))
            .collect()
    };
    // The assembly calls the wrappers of newproc and badmcall with an argument on the stack.
    // The other wrapper lets Go code call a function written in assembly.
    for (name, expected) in [
        (
            "runtime.newproc",
            [Convention::GoArm64, Convention::GoAbi0Arm64],
        ),
        (
            "runtime.badmcall",
            [Convention::GoArm64, Convention::GoAbi0Arm64],
        ),
        (
            "runtime.asmcgocall",
            [Convention::GoAbi0Arm64, Convention::GoArm64],
        ),
    ] {
        assert_eq!(conventions(name), expected, "{name}");
    }
}

#[test]
fn abi0_wrappers_initialize_fixed_registers_before_the_call() {
    let code = vec![
        0x45, 0x0f, 0x57, 0xff, 0x64, 0x4c, 0x8b, 0x34, 0x25, 0xf8, 0xff, 0xff, 0xff, 0xe8, 0, 0,
        0, 0, 0xc3,
    ];
    for (bytes, expected) in [
        (code.clone(), Convention::GoAbi0),
        (code[..14].to_vec(), Convention::GoAmd64),
        ([vec![0xb8], code.clone()].concat(), Convention::GoAmd64),
        ([vec![0xc3], code].concat(), Convention::GoAmd64),
    ] {
        let length = bytes.len();
        let mut image = Image::from_code(Isa::X86_64, 0x1000, bytes);
        image.go = true;
        vlk_loader::loader::upsert(
            &mut image.functions,
            0x1000,
            Some("wrapper".into()),
            Some(length as u64),
            vlk_loader::loader::NameSource::Pclntab,
        );
        let program = Program::new(image);
        assert_eq!(convention_of(&program, 0x1000), expected);
    }
}

#[test]
fn c_linked_into_go_takes_the_platform_convention() {
    let root = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."));
    for fixture in ["cgo_probe", "cgo_probe_stripped"] {
        let path = root.join("tests/data/cgo").join(fixture);
        let program = Program::new(crate::lift::load(&path).unwrap());
        let image = program.image();
        assert!(image.go, "{fixture}");
        // The same addresses in both builds: the stripped one keeps no
        // names of its C functions.
        for (address, name, convention, language) in [
            (0x46a550, "c_scale", Convention::SysV, Convention::SysV),
            (0x46a570, "c_checksum", Convention::SysV, Convention::SysV),
            (
                0x46a510,
                "_cgo_0042ca5c174c_Cfunc_c_scale",
                Convention::SysV,
                Convention::SysV,
            ),
            (
                0x46a240,
                "main.scale",
                Convention::GoAmd64,
                Convention::GoAmd64,
            ),
            (
                0x46a3a0,
                "main.add",
                Convention::GoAmd64,
                Convention::GoAmd64,
            ),
            // The Go side of a call into C passes its arguments on the
            // stack, as Go's assembly does.
            (
                0x46a120,
                "main._Cfunc_c_scale",
                Convention::GoAbi0,
                Convention::GoAmd64,
            ),
        ] {
            let function = &image.functions[&address];
            if fixture == "cgo_probe" || name.starts_with("main.") {
                assert!(
                    function
                        .name
                        .as_deref()
                        .is_some_and(|known| known.starts_with(name)),
                    "{fixture} {address:#x}"
                );
            }
            assert_eq!(
                convention_of(&program, address),
                convention,
                "{fixture} {name}"
            );
            assert_eq!(
                language_convention(image, address),
                language,
                "{fixture} {name}"
            );
        }
    }
}

#[test]
fn a_call_through_a_pointer_with_the_stack_rounded_is_to_c() {
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures/go_probe");
    let image = crate::lift::load(&path).unwrap();
    for (name, convention) in [
        ("runtime.sigfwd", Convention::SysV),
        ("runtime.nanotime1", Convention::SysV),
        ("runtime.systemstack", Convention::GoAmd64),
        ("main.main", Convention::GoAmd64),
    ] {
        let function = image
            .functions
            .values()
            .find(|function| function.name.as_deref() == Some(name))
            .unwrap_or_else(|| panic!("{name}"));
        assert_eq!(
            pointer_convention(&image, function.addr),
            convention,
            "{name}"
        );
    }
}

fn fixture(file: &str) -> Program {
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures")
        .join(file);
    Program::new(crate::lift::load(&path).unwrap())
}

/// The registers the calls of `callee` in `caller` pass and return in.
fn barrier_calls(
    program: &Program,
    caller: &str,
    callee: &str,
) -> Vec<(Vec<RegisterIndex>, Vec<RegisterIndex>)> {
    use vlk_ir::ir::{Call, Expr};
    let functions = &program.image().functions;
    let named = |name: &str| {
        let mut all = functions.values();
        all.find(|function| function.name.as_deref() == Some(name))
            .expect("a function of the name")
    };
    let (caller, callee) = (named(caller), named(callee).addr);
    let size = caller.size.unwrap();
    let blocks =
        crate::analysis::lifts::lift(program, caller.addr, size, &Default::default()).unwrap();
    let mut calls = Vec::new();
    for stmt in blocks.iter().flat_map(|block| &block.stmts) {
        let Some(Call {
            target: Some(target),
            args: Some(args),
            outputs,
            ..
        }) = stmt.call()
        else {
            continue;
        };
        if *target != callee {
            continue;
        }
        let args = args.iter().map(|arg| match arg {
            Expr::Reg { index, width: 64 } => *index,
            _ => panic!("{arg:?}"),
        });
        let outputs = outputs.iter().map(|output| output.register);
        calls.push((args.collect(), outputs.collect()));
    }
    assert!(!calls.is_empty());
    calls
}

#[test]
fn the_shared_write_barrier_of_go_1_21_takes_a_size_and_returns_a_buffer() {
    for (file, register) in [
        ("compilers/go_probe.go1.21", 11),
        ("go_probe", 11),
        ("go_probe_arm64_1_27", 25),
    ] {
        let program = fixture(file);
        let calls = barrier_calls(&program, "runtime.gcWriteBarrier2", "gcWriteBarrier");
        assert_eq!(calls, [(vec![register], vec![register])], "{file}");
        for name in ["runtime.gcWriteBarrier2", "gcWriteBarrier"] {
            let mut functions = program.image().functions.values();
            let function = functions
                .find(|function| function.name.as_deref() == Some(name))
                .unwrap();
            let analysis = crate::analysis::analyze(&program, function, None).unwrap();
            assert!(
                analysis.ir.declaration.ret_type.is_pointer(),
                "{file} {name}"
            );
        }
    }
}

#[test]
fn the_write_barrier_up_to_go_1_20_writes_the_pointer_itself() {
    let program = fixture("compilers/go_probe.go1.20");
    for (callee, pointer) in [
        ("runtime.gcWriteBarrier", 0),
        ("runtime.gcWriteBarrierDX", 2),
        ("runtime.gcWriteBarrierR9", 9),
    ] {
        for call in barrier_calls(&program, "internal/cpu.doinit", callee) {
            assert_eq!(call, (vec![7, pointer], vec![]), "{callee}");
        }
    }

    let words: [u32; 3] = [
        0x9400_0002, // bl 0x1008
        0xd65f_03c0, // ret
        0xd65f_03c0, // ret
    ];
    let code = words.iter().flat_map(|word| word.to_le_bytes()).collect();
    let mut image = Image::from_code(Isa::AArch64, 0x1000, code);
    image.go = true;
    for (address, name, size) in [
        (0x1000, "main.store", 8),
        (0x1008, "runtime.gcWriteBarrier", 4),
    ] {
        vlk_loader::loader::upsert(
            &mut image.functions,
            address,
            Some(name.into()),
            Some(size),
            vlk_loader::loader::NameSource::Pclntab,
        );
    }
    let calls = barrier_calls(&Program::new(image), "main.store", "runtime.gcWriteBarrier");
    assert_eq!(calls, [(vec![2, 3], vec![])]);
}

/// `runtime.vgetrandom1` takes its arguments in Go's registers and rounds its stack pointer
/// for the kernel's code; `runtime.send` calls Go functions through pointers.
#[test]
fn arm64_assembly_that_rounds_its_stack_pointer_calls_c_through_pointers() {
    let program = fixture("go_probe_arm64_1_27");
    let image = program.image();
    for (name, through) in [
        ("runtime.vgetrandom1", Convention::Aapcs64),
        ("runtime.send", Convention::GoArm64),
    ] {
        let mut functions = image.functions.values();
        let addr = functions
            .find(|function| function.name.as_deref() == Some(name))
            .unwrap()
            .addr;
        assert_eq!(convention_of(&program, addr), Convention::GoArm64, "{name}");
        assert_eq!(pointer_convention(image, addr), through, "{name}");
    }
}
