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
