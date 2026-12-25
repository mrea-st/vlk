//! What the comparison itself must notice.

use super::*;

#[test]
fn a_wrong_result_and_a_missing_store_are_reported() {
    let scratch = scratch_dir("wrong-results");
    let check = |candidates: &[Candidate], mode| {
        let fixture = Fixture {
            name: "wrong-results".into(),
            convention: Default::default(),
            entry_registers: Vec::new(),
            initial_memory: Vec::new(),
            functions: candidates.len(),
            excluded: BTreeMap::new(),
            candidates: Vec::new(),
        };
        let candidates: Vec<&Candidate> = candidates.iter().collect();
        check_batch(&fixture, &candidates, &scratch, mode, &[])
    };
    for mode in [Mode::Registers, Mode::Memory] {
        let mut candidates = [0, 1].map(|index| {
            printed_candidate(
                synthetic_ir(
                    &format!("seven_{index}"),
                    Vec::new(),
                    CType::U64,
                    vec![Stmt::ret(Expr::number(7))],
                ),
                vec![Vec::new()],
            )
        });
        assert_comparison_runs(&check(&candidates, mode), 2, 2);
        let right = candidates[0].code.clone();
        candidates[0].code = right.replace("return 7;", "return 8;");
        assert_ne!(candidates[0].code, right);
        let wrong = check(&candidates, mode);
        assert_eq!((wrong.runs, wrong.differing), (2, 1));
        if mode == Mode::Memory {
            candidates[0].code = right;
            candidates[0].ir.code.blocks[0]
                .stmts
                .insert(0, sc_store(REGION, Expr::number(99)));
            let wrong = check(&candidates, mode);
            assert_eq!(wrong.differing, 1);
            assert!(wrong.lines[0].contains("and memory"), "{:?}", wrong.lines);
        }
    }
    std::fs::remove_dir_all(scratch).unwrap();
}

#[test]
fn a_missing_store_before_a_trap_or_outside_the_region_is_reported() {
    let scratch = scratch_dir("missing-stores");
    let fixture = Fixture {
        name: "missing-stores".into(),
        convention: Default::default(),
        entry_registers: Vec::new(),
        initial_memory: Vec::new(),
        functions: 1,
        excluded: BTreeMap::new(),
        candidates: Vec::new(),
    };
    let check = |candidate: &Candidate| {
        check_batch(&fixture, &[candidate], &scratch, Mode::Memory, &[]).differing
    };
    let outside = 0x3200_0000_0000;
    for (address, last) in [
        (REGION, Stmt::trap()),
        (outside, Stmt::trap()),
        (outside, Stmt::ret(Expr::number(7))),
    ] {
        let printed = |stmts: Vec<Stmt>| {
            printed_candidate(
                synthetic_ir("stores", Vec::new(), CType::U64, stmts),
                vec![Vec::new()],
            )
        };
        let mut candidate = printed(vec![sc_store(address, Expr::number(99)), last.clone()]);
        assert_eq!(check(&candidate), 0, "{}", candidate.code);
        candidate.code = printed(vec![last]).code;
        assert_eq!(check(&candidate), 1, "{}", candidate.code);
    }
    std::fs::remove_dir_all(scratch).unwrap();
}

#[test]
fn timed_out_programs_retry_once() {
    use std::os::unix::fs::PermissionsExt;
    let root = scratch_dir("timeout-retry");
    let program = root.join("run");
    let count = root.join("count");
    std::fs::write(&program, format!("#!/bin/sh\ncat >/dev/null\nif test -f '{}'; then echo 'v 7'; else touch '{}'; echo timeout; fi\n", count.display(), count.display())).unwrap();
    std::fs::set_permissions(&program, std::fs::Permissions::from_mode(0o700)).unwrap();
    assert_eq!(run(&program, ""), "v 7\n");
    std::fs::write(
        &program,
        format!(
            "#!/bin/sh\ncat >/dev/null\nprintf x >> '{}'\necho timeout\n",
            count.display()
        ),
    )
    .unwrap();
    assert_eq!(run(&program, ""), "timeout\n");
    assert_eq!(std::fs::read(&count).unwrap(), b"xx");
    std::fs::remove_dir_all(root).unwrap();
}
