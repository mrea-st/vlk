use super::*;

/// The function calls `runtime.memhash` with its two parameters and a length.
#[test]
fn swapped_arguments_of_a_go_call_disagree() {
    const CALL: &str = "(a0, a1, 16)";
    for name in ["go_probe", "go_probe_arm64"] {
        let name = Path::new(name);
        let mut binary = Binary::open(&common::fixtures_dir().join(name)).expect("the fixture");
        let function = binary
            .find("runtime.memhash128")
            .expect("the function")
            .clone();
        let candidates = function_candidates(&mut binary, name, &function, Mode::Registers)
            .unwrap_or_else(|reason| panic!("{name:?}: {reason}"));
        let count = candidates.len();
        let mut fixtures = [Fixture {
            name: name.to_owned(),
            convention: trials::convention(binary.image()),
            entry_registers: trials::entry_state(binary.image()),
            initial_memory: trials::initial_memory(binary.image()),
            functions: 1,
            excluded: BTreeMap::new(),
            candidates,
        }];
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
