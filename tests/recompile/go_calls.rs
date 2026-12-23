use super::*;

/// The function calls `runtime.memhash` with its two parameters and a length.
#[test]
fn swapped_arguments_of_a_go_call_disagree() {
    const CALL: &str = "(a0, a1, 16)";
    for name in ["go_probe", "go_probe_arm64"] {
        let name = Path::new(name);
        let mut fixtures = [prepare_function(
            name,
            "runtime.memhash128",
            Mode::Registers,
        )];
        let count = fixtures[0].candidates.len();
        let scratch = scratch_dir("go-calls");
        let checked = check_parallel(&fixtures, &scratch, Mode::Registers);
        assert_comparisons(&checked[0], count);
        for candidate in &mut fixtures[0].candidates {
            assert!(candidate.code.contains(CALL), "{}", candidate.code);
            candidate.code = candidate.code.replace(CALL, "(a1, a0, 16)");
        }
        let checked = check_parallel(&fixtures, &scratch, Mode::Registers);
        assert_eq!(checked[0].differing, count, "{:?}", checked[0].lines);
        std::fs::remove_dir_all(scratch).ok();
    }
}

/// The function ends in calls of `runtime.panicunsafestringlen`, which the
/// machine code never comes back from.
#[test]
fn a_run_ends_at_a_go_call_that_does_not_return() {
    for name in ["go_probe", "go_probe_arm64"] {
        let fixture = prepare_function(Path::new(name), "runtime.gostring", Mode::Registers);
        let count = fixture.candidates.len();
        let scratch = scratch_dir("go-ends");
        let checked = check_parallel(&[fixture], &scratch, Mode::Registers);
        assert_comparisons(&checked[0], count);
        std::fs::remove_dir_all(scratch).ok();
    }
}

/// The function calls `runtime.throw` where the thread of the running goroutine has a
/// count, which it finds only through the goroutine's register.
#[test]
fn a_function_reads_the_same_goroutine_printed_and_lifted() {
    const THREAD: u64 = 0x30;
    for name in ["go_probe", "go_probe_arm64"] {
        let mut fixture = prepare_function(Path::new(name), "runtime.panicCheck2", Mode::Memory);
        // Not every host can map memory at the address a comparison usually gives it.
        let goroutine = region_start(fixture.candidates[0].ir.isa) + 0x1000;
        let usual = std::mem::replace(&mut fixture.entry_registers[0].1, goroutine);
        let code = &mut fixture.candidates[0].code;
        *code = code.replace(&format!("{usual:#x}ULL"), &format!("{goroutine:#x}ULL"));
        fixture
            .initial_memory
            .push((goroutine + THREAD, goroutine + 0x1000));
        let scratch = scratch_dir("go-goroutine");
        let checked = check_parallel(&[fixture], &scratch, Mode::Memory);
        assert_comparisons(&checked[0], 1);
        std::fs::remove_dir_all(scratch).ok();
    }
}

#[test]
fn another_goroutine_set_disagrees() {
    let mut candidate = printed_candidate(
        FunctionIr {
            convention: Convention::GoAmd64,
            ..synthetic_ir(
                "set_goroutine",
                vec![Param {
                    index: 0,
                    name: "a0".to_owned(),
                    ty: CType::U64,
                }],
                CType::U64,
                vec![assign(14, 64, Expr::reg(0, 64)), Stmt::ret(Expr::number(7))],
            )
        },
        vec![vec![3]],
    );
    let fixture = Fixture {
        name: "set-goroutine".into(),
        convention: Default::default(),
        entry_registers: Vec::new(),
        initial_memory: Vec::new(),
        functions: 1,
        excluded: BTreeMap::new(),
        candidates: Vec::new(),
    };
    let scratch = scratch_dir("set-goroutine");
    let differing = |candidate: &Candidate| {
        check_batch(&fixture, &[candidate], &scratch, Mode::Registers, &[]).differing
    };
    assert_eq!(differing(&candidate), 0, "{}", candidate.code);
    let right = candidate.code.clone();
    candidate.code = right.replace("vlk_set_goroutine(a0)", "vlk_set_goroutine(a0 + 1)");
    assert_ne!(candidate.code, right);
    assert_eq!(differing(&candidate), 1, "{}", candidate.code);
    std::fs::remove_dir_all(scratch).ok();
}

/// A PowerPC register holds a single as a double.
#[test]
fn powerpc_functions_take_and_return_singles_held_as_doubles() {
    for name in ["powerpc/float.O2.elf", "powerpc64/float.O2.elf"] {
        for function in ["lerp", "widen"] {
            let fixture = prepare_function(Path::new(name), function, Mode::Registers);
            let scratch = scratch_dir("powerpc-singles");
            let checked = check_parallel(&[fixture], &scratch, Mode::Registers);
            assert_comparisons(&checked[0], 1);
            std::fs::remove_dir_all(scratch).ok();
        }
    }
}
