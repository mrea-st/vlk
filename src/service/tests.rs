use super::*;
use crate::ir::{Expr, FunctionIr, Stmt};
use crate::loader::library::Certainty;
use crate::sigs::MatchScope;
use crate::target::Isa;
use crate::types::CType;

fn fixture(name: &str) -> Binary {
    Binary::open_with(
        &Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures")
            .join(name),
        &crate::service::OpenOptions {
            cache: Some(CacheLocation::Enabled(false)),
            ..crate::service::OpenOptions::default()
        },
    )
    .expect("fixture loads")
}

#[test]
fn similarity_index_reuses_analyses_and_discards_interrupted_builds() {
    let mut binary = fixture("arm64.o");
    assert!(matches!(
        binary.similarity_index(Some(Instant::now())),
        Err(Error::TimedOut)
    ));
    assert!(binary.derived.similarity.is_none());
    let addr = binary.find("pair_sum").unwrap().addr;
    let first = serde_json::to_value(binary.similar(addr, 3, None).unwrap()).unwrap();
    let count = binary.derived.analyses.len();
    let shared_count = binary.derived.shared_analyses.len();
    let original = binary.derived.similarity.as_ref().unwrap() as *const _;
    let second = serde_json::to_value(binary.similar(addr, 3, None).unwrap()).unwrap();
    assert_eq!(
        original,
        binary.derived.similarity.as_ref().unwrap() as *const _
    );
    assert_eq!(first, second);
    assert_eq!(count, binary.derived.analyses.len());
    assert_eq!(shared_count, binary.derived.shared_analyses.len());
    binary.identify(&Database::new(Vec::new()), None).unwrap();
    assert!(binary.derived.similarity.is_none());
}

#[test]
fn a_function_outside_the_chosen_module_is_not_called_missing() {
    let mut binary = fixture("arm64.o");
    let all = binary.code_functions();
    let image = binary.program.image_mut();
    image.modules = vec![crate::loader::Module {
        name: "chosen".to_owned(),
        ranges: std::iter::once(all[1]..all[1] + 1).collect(),
    }];
    image.scope = Some(0);
    let found = binary.similar(all[0], 3, None);
    assert!(matches!(found, Err(Error::NotCompared(addr)) if addr == all[0]));
}

#[test]
fn similarity_index_keeps_candidates_after_one_analysis_fails() {
    let mut binary = fixture("arm64.o");
    let failed = binary.find("pair_sum").unwrap().addr;
    binary
        .derived
        .shared_analyses
        .insert(failed, Err(LiftError::Unreadable));
    let index = binary.similarity_index(None).unwrap();
    assert!(index.features(failed).is_none());
    let addr = binary.find("sum3").unwrap().addr;
    let report = binary.similar(addr, usize::MAX, None).unwrap();
    assert!(!report.matches.is_empty());
    assert!(
        report
            .matches
            .iter()
            .all(|candidate| candidate.function.addr != failed)
    );
    assert!(
        report
            .failures
            .iter()
            .any(|failure| failure.function == failed)
    );
    assert!(matches!(
        binary.similar(failed, 1, None),
        Err(Error::Lift { .. })
    ));
}

#[test]
fn exact_names_prefer_definitions_over_linkage_stubs() {
    let mut binary = fixture("arm64.o");
    let definition = binary.find("pair_sum").unwrap().clone();
    let mut stub = definition.clone();
    stub.addr = definition.addr.saturating_sub(1);
    stub.sources = vec![loader::NameSource::Plt];
    binary
        .program
        .image_mut()
        .functions
        .insert(stub.addr, stub.clone());
    assert_eq!(binary.find("pair_sum").unwrap().addr, definition.addr);
    binary
        .program
        .image_mut()
        .functions
        .remove(&definition.addr);
    assert_eq!(binary.find("pair_sum").unwrap().addr, stub.addr);
}

#[test]
fn a_name_held_twice_is_listed_and_not_chosen() {
    let mut binary = fixture("arm64.o");
    let first = binary.find("pair_sum").unwrap().clone();
    let second = binary.find("sum3").unwrap().addr;
    let image = binary.program.image_mut();
    image.functions.get_mut(&second).unwrap().name = first.name.clone();
    let name = first.name.as_deref().unwrap();
    for found in [
        binary.find(name).map(|function| function.addr),
        binary.find_address(name),
        binary.find_code(name),
    ] {
        let Err(Error::AmbiguousName { shown, total, .. }) = found else {
            panic!("{found:?}");
        };
        assert_eq!(total, 2);
        for addr in [first.addr, second] {
            let addr = format!("({})", crate::addr::format(addr));
            assert!(shown.iter().any(|text| text.ends_with(&addr)), "{shown:?}");
        }
    }
}

#[test]
fn code_is_asked_for_by_a_name_that_data_has_too() {
    let mut binary = fixture("arm64.o");
    let function = binary.find("pair_sum").unwrap().clone();
    let name = function.name.as_deref().unwrap();
    let image = binary.program.image_mut();
    image.data_symbols.insert(0x10_0000, name.to_owned());
    assert_eq!(binary.find_code(name).unwrap(), function.addr);
    assert!(matches!(
        binary.find_address(name),
        Err(Error::AmbiguousName { total: 2, .. })
    ));

    // The slot of an import does not hide the definition of the same name.
    let image = binary.program.image_mut();
    image.data_symbols.clear();
    image.imports.insert(0x10_0000, name.to_owned());
    assert_eq!(binary.find_code(name).unwrap(), function.addr);
    assert_eq!(binary.find_address(name).unwrap(), function.addr);
}

#[test]
fn shared_layouts_do_not_depend_on_request_order() {
    let mut forward = fixture("cpp_virtual_x64.elf");
    let addresses: Vec<_> = forward.program.image().functions.keys().copied().collect();
    let mut expected = FxHashMap::default();
    for addr in &addresses {
        expected.insert(*addr, forward.decompile(*addr, None).unwrap());
    }
    let mut reverse = fixture("cpp_virtual_x64.elf");
    for addr in addresses.iter().rev() {
        assert_eq!(reverse.decompile(*addr, None).unwrap(), expected[addr]);
    }
    for addr in addresses {
        assert_eq!(forward.decompile(addr, None).unwrap(), expected[&addr]);
    }
}

#[test]
fn default_signatures_are_not_kept_once_matched() {
    let binary = fixture("cpp_virtual_x64_stripped.elf");
    assert!(crate::sigs::has_unnamed_candidates(binary.program.image()));
    assert!(binary.signature_database.entries.is_empty());
}

#[test]
fn symbolic_identification_checks_named_functions_with_default_signatures() {
    use std::io::Read as _;

    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/library_signatures/xxhash.x86_64.O2.elf.gz");
    let compressed = std::fs::read(path).expect("read library fixture");
    let mut decoder = flate2::read::GzDecoder::new(compressed.as_slice());
    let mut bytes = Vec::new();
    decoder
        .read_to_end(&mut bytes)
        .expect("decode library fixture");
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("target")
        .join(format!("symbolic-signatures-{}.elf", std::process::id()));
    std::fs::write(&path, bytes).expect("write library fixture");
    let mut binary = Binary::open_with(
        &path,
        &crate::service::OpenOptions {
            signatures: SignatureOptions {
                defaults: false,
                files: Vec::new(),
            },
            ..crate::service::OpenOptions::default()
        },
    )
    .expect("open named library fixture");
    binary.options.signatures.defaults = true;
    assert!(binary.signature_database.entries.is_empty());
    let address = binary.find_address("XXH32").expect("named function");
    let matches = binary
        .symbolic_identifications()
        .expect("identify functions");
    let evidence = matches
        .get(&address)
        .expect("named function identification");
    assert_eq!(evidence.certainty, Certainty::Exact);
    assert!(
        evidence
            .candidates
            .iter()
            .any(|candidate| candidate.name == "XXH32")
    );
    std::fs::remove_file(path).expect("remove library fixture");
}

#[test]
fn short_unnamed_functions_do_not_load_default_signatures() {
    let mut binary = fixture("pe64.exe");
    assert!(binary.signature_database.entries.is_empty());
    let mut eager = fixture("pe64.exe");
    let result = eager
        .apply_signatures(
            &crate::sigs::Signatures::bundled(eager.program.image().isa),
            None,
            MatchScope::Unnamed,
        )
        .unwrap();
    assert!(result.matches.is_empty());
    assert!(result.candidates.is_empty());
    for function in binary.functions() {
        assert_eq!(
            binary.decompile(function.addr, None).unwrap(),
            eager.decompile(function.addr, None).unwrap(),
        );
    }
}

#[test]
fn single_function_analysis_is_bounded_and_reused() {
    let mut binary = fixture("go_probe");
    assert!(
        binary
            .program
            .image()
            .functions
            .values()
            .all(|function| function.name.is_some()
                || function.sources == [loader::NameSource::Call])
    );
    assert!(binary.signature_database.entries.is_empty());
    assert!(
        binary
            .program
            .image()
            .functions
            .values()
            .all(|function| function.library.is_none())
    );
    let addr = binary.find("main.main").unwrap().addr;
    let code = binary.decompile(addr, None).unwrap();
    assert!(binary.derived.analyses.len() <= 9);
    let count = binary.derived.analyses.len();
    assert_eq!(binary.decompile(addr, None).unwrap(), code);
    assert_eq!(binary.derived.analyses.len(), count);
    assert_eq!(binary.derived.shared_analyses.len(), 1);
}

#[test]
fn a_session_closes_the_binary_unused_longest() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/arm64.o");
    let options = |number: usize| OpenOptions {
        project: Some(format!("no-project-{number}.json").into()),
        ..OpenOptions::default()
    };
    let mut session = Session::default();
    for number in (0..open::KEPT_BINARIES).chain([0, open::KEPT_BINARIES]) {
        session.open_with(&path, &options(number)).unwrap();
    }
    assert_eq!(session.binaries.len(), open::KEPT_BINARIES);
    let kept = |number| {
        let mut keys = session.binaries.keys();
        keys.any(|(_, kept)| kept.project == options(number).project)
    };
    assert!(kept(0) && !kept(1) && kept(open::KEPT_BINARIES));
}

#[test]
fn a_session_goes_on_after_a_request_that_panics() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/arm64.o");
    let mut session = Session::default();
    let failed = session.guarded(|session| -> crate::error::Result<()> {
        session.open(&path)?;
        panic!("on {}", "purpose");
    });
    assert!(matches!(failed, Err(Error::Internal(message)) if message == "on purpose"));
    assert!(session.binaries.is_empty());
    assert!(
        session
            .guarded(|session| session.open(&path).map(|_| ()))
            .is_ok()
    );
}

#[test]
fn a_file_whose_opening_ran_out_of_time_is_opened_further_the_next_time() {
    let path = std::fs::canonicalize(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/go_probe"),
    )
    .unwrap();
    let options = OpenOptions {
        cache: Some(CacheLocation::Enabled(false)),
        ..OpenOptions::default()
    };
    let mut loaded = Binary::load(path.clone().into(), None, &options, None).unwrap();
    // Tells this binary from one loaded again.
    loaded.printing.string_decoding = false;
    let mut session = Session::default();
    let key = (path.clone(), options.clone());
    session.binaries.insert(key.clone(), loaded);

    let now = Some(Instant::now());
    let late = session.open_within(&path, &options, now);
    assert!(matches!(late, Err(Error::OpeningTimedOut { .. })));
    assert!(session.binaries[&key].opening.is_some());

    let opened = session.open_with(&path, &options).unwrap();
    assert!(opened.opening.is_none());
    assert!(!opened.printing.string_decoding);
    let whole = Binary::open_with(&path, &options).unwrap();
    let listed = |binary: &Binary| serde_json::to_string(&binary.functions()).unwrap();
    assert_eq!(listed(opened), listed(&whole));
}

#[test]
fn timed_out_analysis_is_not_cached() {
    let mut binary = fixture("arm64.o");
    let addr = binary.find("pair_sum").expect("fixture function").addr;
    assert!(matches!(
        binary.analysis(addr, Some(Instant::now())),
        Err(Error::TimedOut)
    ));
    assert!(!binary.derived.analyses.contains_key(&addr));
    let code = binary.decompile(addr, None).expect("unlimited analysis");
    assert!(code.contains("pair_sum"));
    assert!(matches!(binary.derived.analyses.get(&addr), Some(Ok(_))));
    assert_eq!(binary.decompile(addr, None).unwrap(), code);
}

#[test]
fn decompile_string_wrapper_preserves_dependency_free_output() {
    let mut binary = fixture("arm64.o");
    let addr = binary.find("pair_sum").expect("fixture function").addr;
    let rendered = binary
        .decompile_with_dependencies(addr, None)
        .expect("typed decompilation");
    assert!(rendered.segment_bases.is_empty());
    assert_eq!(binary.decompile(addr, None).unwrap(), rendered.code);
    assert!(matches!(
        binary.decompile_with_dependencies(u64::MAX, None),
        Err(Error::NoFunctionAt(u64::MAX))
    ));
}

#[test]
fn decompile_keeps_dependencies_from_cached_analysis() {
    let mut binary = fixture("x64_div.o");
    let addr = binary.find("smod3x").expect("fixture function").addr;
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![Stmt::ret(Expr::Reg {
            index: crate::arch::x86::FS_BASE,
            width: 64,
        })],
    );
    ir.addr = addr;
    ir.declaration.ret_type = CType::U64;
    binary.derived.analyses.insert(
        addr,
        Ok(Analysis {
            ir,
            references: Vec::new(),
            simplification: Default::default(),
        }),
    );
    let rendered = binary
        .decompile_with_dependencies(addr, None)
        .expect("typed decompilation");
    assert_eq!(rendered.segment_bases.len(), 1);
    let dependency = &rendered.segment_bases[0];
    assert_eq!(dependency.segment, render::SegmentBase::Fs);
    assert!(
        rendered
            .code
            .contains(&format!("uint64_t {}(void);", dependency.provider))
    );
    assert_eq!(binary.decompile(addr, None).unwrap(), rendered.code);
}

#[test]
fn what_is_around_a_function_changes_its_parameters_only_where_it_may() {
    use crate::analysis::sharing::{declared_alone, definition};

    let mut alone = 0;
    for name in [
        "arm64_linked.elf",
        "calls_a64.elf",
        "cpp_virtual_x64.elf",
        "library_types_gcc",
        "member_types_a64.elf",
        "member_types_x64.elf",
        "metrics/calls.x86_64.O2.stripped.elf",
        "mips32/calls.O2.elf",
        "rust_demo",
    ] {
        let mut binary = fixture(name);
        let sharing = binary.sharing(None).unwrap();
        let given = binary.given(None).unwrap();
        for addr in binary.code_functions() {
            let Ok(shared) = binary.analysis(addr, None) else {
                continue;
            };
            let shared = shared.ir.clone();
            let mut made = binary.derived.analyses[&addr].as_ref().unwrap().ir.clone();
            if declared_alone(&made) {
                alone += 1;
                binary.printed_structures(&sharing, &given).apply(&mut made);
                let [made, shared] = [&made, &shared].map(|ir| definition(&binary.program, ir));
                assert_eq!(made, shared, "{name} {addr:x}");
            }
        }
    }
    assert!(alone > 500, "{alone}");
}

#[test]
fn an_analysis_read_back_from_its_bytes_renders_as_it_did() {
    for name in [
        "calls_a64.elf",
        "cpp_virtual_x64.elf",
        "riscv64/float.O2.elf",
    ] {
        let binary = fixture(name);
        let render = |analysis: &Analysis| {
            binary
                .render_analysis(analysis.clone(), &Default::default(), &[], &|_| None, None)
                .expect("the analysis renders")
                .0
                .code()
        };
        let mut compared = 0;
        for function in binary.program.image().functions.values() {
            let Ok(analysis) = analysis::analyze(&binary.program, function, None) else {
                continue;
            };
            compared += 1;
            let bytes = postcard::to_stdvec(&analysis).expect("an analysis encodes");
            let back: Analysis = postcard::from_bytes(&bytes).expect("its bytes decode");
            assert_eq!(
                render(&back),
                render(&analysis),
                "{name} 0x{:x}",
                function.addr
            );
        }
        assert!(compared > 0, "{name}");
    }
}

#[test]
fn an_interrupted_sharing_pass_keeps_no_structures_and_a_retry_goes_on_from_it() {
    let mut binary = fixture("cpp_demo.o");
    let mut expected = Vec::new();
    for function in binary.program.image().functions.values() {
        if let Ok(analysis) = analysis::analyze(&binary.program, function, None) {
            expected.push(analysis::shared_structures::Summary::of(
                &analysis.ir,
                &binary.data_ranges,
                &analysis.references,
                analysis::returns_any_pointer(&binary.program, function.addr),
                &|stmt| analysis::data_accesses::bytes_given(binary.program.image(), stmt),
            ));
        }
    }
    let expected = analysis::shared_structures::Sharing::of(&expected.iter().collect::<Vec<_>>());
    for wait in [0, 1, 5] {
        let deadline = std::time::Instant::now() + std::time::Duration::from_millis(wait);
        if binary.sharing(Some(deadline)).is_err() {
            assert!(binary.derived.sharing.is_none());
        }
    }
    assert_eq!(
        serde_json::to_value(binary.sharing(None).unwrap().as_ref()).unwrap(),
        serde_json::to_value(&expected).unwrap()
    );
}

#[test]
fn a_batch_goes_on_from_the_analyses_of_one_that_ran_out_of_time() {
    let mut binary = fixture("arm64.o");
    let addresses = binary.code_functions();
    let late = Some(Instant::now());
    assert!(binary.decompile_many(&addresses, late).is_err());
    let spill = spill::Spill::new();
    // No analysis made now would fail so.
    let known = Err(LiftError::Unreadable);
    spill.store(addresses[0], &known).unwrap();
    binary.derived.spill = Some(spill);
    let results = binary.decompile_many(&addresses, None).unwrap();
    assert!(matches!(
        results[0],
        Err(Error::Lift {
            source: LiftError::Unreadable,
            ..
        })
    ));
    assert!(results[1..].iter().all(Result::is_ok));
    assert!(binary.derived.spill.is_none());
}

#[test]
fn a_function_of_unknown_size_is_read_to_the_end_of_its_section() {
    let mut binary = fixture("arm64.o");
    let first = binary.find("pair_sum").unwrap().addr;
    let image = binary.program.image_mut();
    let section = image.section_at(first).unwrap();
    let addr = section.vaddr + section.size - 8;
    crate::loader::upsert(
        &mut image.functions,
        addr,
        None,
        None,
        crate::loader::NameSource::Entry,
    );
    image.functions.get_mut(&addr).unwrap().size = None;
    let lines = binary.disasm(addr, usize::MAX).unwrap();
    let listed: Vec<u64> = lines.iter().map(|line| line.addr).collect();
    assert_eq!(listed, [addr, addr + 4]);
    let card = binary.card(addr, 2000, None).unwrap();
    assert_eq!(card.disasm_preview.len(), 2);
    binary.decompile(addr, None).unwrap();
}

#[test]
fn relocations_not_applied_are_told_of_a_function_of_unknown_size() {
    let mut binary = fixture("arm64.o");
    let addr = binary.find("pair_sum").unwrap().addr;
    let image = binary.program.image_mut();
    let next = *image.functions.range(addr + 1..).next().unwrap().0;
    image.functions.get_mut(&addr).unwrap().size = None;
    for (at, name) in [(addr + 4, "inside"), (next, "beyond")] {
        image.unresolved_relocations.insert(at, name.to_owned());
    }
    let code = binary.decompile(addr, None).unwrap();
    assert!(
        code.contains("inside") && !code.contains("beyond"),
        "{code}"
    );
}

#[test]
fn a_binary_divided_between_processes_shares_the_structures_of_one() {
    for name in ["rust_probe", "go_probe", "arm64_loops.o"] {
        let mut processes = [fixture(name), fixture(name), fixture(name)];
        for step in Step::ALL {
            let parts = processes[0].divide(step).unwrap();
            if step == Step::Code && name == "rust_probe" {
                assert!(!parts[0].after.is_empty(), "no calls of imports to join");
            }
            let mut functions: Vec<u64> = Vec::new();
            let mut done = vec![false; parts.len()];
            while let Some(at) = (0..parts.len())
                .find(|at| !done[*at] && parts[*at].after.iter().all(|before| done[*before]))
            {
                done[at] = true;
                if let Work::Bodies(of) | Work::Summaries(of) | Work::Structures(of) =
                    &parts[at].work
                {
                    functions.extend(of);
                }
                let by = at % processes.len();
                let found = processes[by].find_part(&parts[at].work, None).unwrap();
                for binary in &mut processes {
                    binary.add_found(&found).unwrap();
                }
            }
            assert!(
                done.iter().all(|done| *done),
                "{name}: parts wait for one another"
            );
            functions.sort_unstable();
            assert!(functions.iter().eq(processes[0].image().functions.keys()));
        }
        let sharing = |binary: &mut Binary| {
            binary.share(None).unwrap();
            serde_json::to_value(binary.sharing(None).unwrap().as_ref()).unwrap()
        };
        let mut whole = fixture(name);
        let imports = |binary: &Binary| {
            let found = crate::analysis::import_arguments::found(&binary.program);
            let at_calls = (
                &found.undecided,
                &found.passed,
                &found.integers,
                &found.paired,
            );
            serde_json::to_value((&found.shown, at_calls, &found.variadic)).unwrap()
        };
        assert_eq!(imports(&processes[0]), imports(&whole));
        assert_eq!(sharing(&mut processes[0]), sharing(&mut whole));
        for addr in whole.code_functions().into_iter().step_by(40) {
            let divided = processes[0].decompile(addr, None).unwrap();
            assert_eq!(divided, whole.decompile(addr, None).unwrap());
        }
        assert!(processes[0].add_found(&[0xff]).is_err());
    }
}

#[test]
fn a_function_is_printed_without_what_others_share() {
    let mut binary = fixture("rust_probe");
    let functions = binary.code_functions();
    binary.share_nothing();
    for addr in functions.into_iter().step_by(40) {
        assert!(!binary.decompile(addr, None).unwrap().is_empty());
    }
    // The pass over all functions would have put what it made there.
    assert!(matches!(binary.derived.sharing, Some((_, false))));
}

/// Bytes that count how often they are read, one of them changed where they are `damaged`.
struct Counted {
    bytes: Vec<u8>,
    damaged: bool,
    reads: std::sync::Arc<std::sync::atomic::AtomicUsize>,
}

impl Storage for Counted {
    fn read(&self, start: u64, length: u64) -> Option<Vec<u8>> {
        self.reads
            .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let range = start as usize..(start + length) as usize;
        let mut bytes = self.bytes.get(range)?.to_vec();
        if self.damaged && start > 8 {
            bytes[0] ^= 1;
        }
        Some(bytes)
    }
}

#[test]
fn a_function_is_printed_alike_from_all_some_or_no_analyses_of_another_process() {
    for name in ["rust_probe", "go_probe_arm64"] {
        let mut other = fixture(name);
        let mut found = Vec::new();
        let mut analyses = Vec::new();
        for step in Step::ALL {
            let parts = other.divide(step).unwrap();
            let mut done = vec![false; parts.len()];
            while let Some(at) = (0..parts.len())
                .find(|at| !done[*at] && parts[*at].after.iter().all(|before| done[*before]))
            {
                done[at] = true;
                let mut made = Vec::new();
                let part = other.find_part(&parts[at].work, Some(&mut made)).unwrap();
                other.add_found(&part).unwrap();
                found.push(part);
                assert_eq!(made.is_empty(), step != Step::Structures);
                analyses.extend((!made.is_empty()).then_some(made));
            }
        }
        let all: usize = analyses.iter().map(Vec::len).sum();
        let mut whole = fixture(name);
        for (limit, damaged) in [(all, false), (16 << 10, false), (0, false), (all, true)] {
            let mut binary = fixture(name);
            for part in &found {
                binary.add_found(part).unwrap();
            }
            let reads = std::sync::Arc::default();
            let mut room = limit;
            let mut kept = 0;
            for bytes in &analyses {
                if bytes.len() <= room {
                    room -= bytes.len();
                    kept += 1;
                    binary.add_analyses(Box::new(Counted {
                        bytes: bytes.clone(),
                        damaged,
                        reads: std::sync::Arc::clone(&reads),
                    }));
                }
            }
            let added = reads.load(std::sync::atomic::Ordering::Relaxed);
            assert_eq!(kept > 0, limit > 0, "{name}");
            for addr in whole.code_functions().into_iter().step_by(40) {
                let printed = binary.decompile(addr, None).unwrap();
                assert_eq!(printed, whole.decompile(addr, None).unwrap(), "{name}");
            }
            let read = reads.load(std::sync::atomic::Ordering::Relaxed) - added;
            assert!(read > 0 || limit < all, "{name}: none is read");
        }
    }
}

#[test]
fn a_listing_is_the_printed_function_line_by_line() {
    for name in ["rust_probe", "arm64_loops.o"] {
        let mut binary = fixture(name);
        let functions = binary.code_functions();
        for addr in functions.iter().step_by(functions.len() / 12 + 1) {
            let Ok(code) = binary.decompile(*addr, None) else {
                continue;
            };
            let listing = binary.listing(*addr, None).unwrap();
            let left_out = ["/* vlk p", "/* end vlk p", "/* ref:"];
            let kept = code
                .lines()
                .filter(|line| !left_out.iter().any(|start| line.starts_with(start)));
            let listed = listing.lines.iter().map(|line| {
                let words = line.tokens.iter().map(|token| token.text.as_str());
                format!("{}{}", " ".repeat(line.indent), words.collect::<String>())
            });
            assert!(kept.eq(listed), "{name} {addr:#x}");
            let heading = &listing.lines[listing.heading].tokens;
            assert!(heading.iter().any(|token| {
                token.target == Some(crate::render::listing::Target::Address(*addr))
            }));
            let of_function = |at: u64| binary.image().function_containing(at).unwrap().addr;
            let origins = listing.lines.iter().filter_map(|line| line.origin);
            assert!(origins.clone().next().is_some());
            assert!(origins.map(of_function).all(|function| function == *addr));
        }
    }
}

#[test]
fn identification_replaces_what_was_derived_from_the_old_names() {
    let database = crate::sigs::build(
        &Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures/arm64_loops.o")
            .into(),
        None,
    )
    .unwrap();
    let mut binary = fixture("arm64_loops_stripped.o");
    let addresses: Vec<_> = binary.program.image().functions.keys().copied().collect();
    binary.decompile_many(&addresses, None).unwrap();
    binary.decoded_strings(None).unwrap();
    for addr in &addresses {
        let facts = binary.program.facts();
        facts.result_reads.insert((*addr, 0), true);
        facts.results_set.insert(*addr, None);
        binary.derived.unsettled.insert(*addr, None);
    }
    binary.derived.spill = Some(spill::Spill::new());
    binary.identify(&database, None).unwrap();
    let facts = binary.program.facts();
    assert!(facts.result_reads.entries().is_empty());
    assert!(facts.results_set.entries().is_empty());
    assert!(binary.derived.unsettled.is_empty());
    assert!(binary.derived.spill.is_none());
    assert!(binary.derived.decoded_strings.is_empty());

    binary.decompile(addresses[0], None).unwrap();
    let kept = binary.derived.shared_analyses.len();
    assert!(kept > 0);
    binary.identify(&database, None).unwrap();
    assert_eq!(binary.derived.shared_analyses.len(), kept);
}

#[test]
fn a_code_address_with_its_mode_bit_names_the_same_function() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/byte_search/thumb.elf");
    let mut binary = Binary::open(&path).unwrap();
    let mut answer = |kind: &str, target: &str| {
        let operation: crate::operations::Operation = serde_json::from_value(match kind {
            "callPath" => serde_json::json!({"op": kind, "from": target, "to": target}),
            "xrefs" => serde_json::json!({"op": kind, "target": target, "from": true}),
            _ => serde_json::json!({"op": kind, "target": target}),
        })
        .unwrap();
        operation.run(&mut binary, None).unwrap().value
    };
    for kind in [
        "summary",
        "callSites",
        "callers",
        "callees",
        "callPath",
        "xrefs",
    ] {
        assert_eq!(answer(kind, "0x20819"), answer(kind, "0x20818"), "{kind}");
    }
}

#[test]
fn whole_binary_requests_keep_to_the_chosen_module() {
    let mut binary = fixture("arm64.o");
    let all: Vec<u64> = binary.program.image().functions.keys().copied().collect();
    let chosen = all[1];
    let image = binary.program.image_mut();
    image.modules = vec![crate::loader::Module {
        name: "chosen".to_owned(),
        ranges: std::iter::once(chosen..chosen + 1).collect(),
    }];
    image.scope = Some(0);
    let listed: Vec<u64> = binary
        .functions()
        .iter()
        .map(|function| function.addr)
        .collect();
    assert_eq!(listed, [chosen]);
    assert_eq!(binary.code_functions(), [chosen]);

    assert!(binary.sections().count() < binary.image().sections.len());
    let index = binary.navigation(None).unwrap();
    let elsewhere = index
        .constants
        .iter()
        .find(|constant| constant.function != chosen)
        .expect("a constant of another function");
    let constants = crate::operations::Operation::Constants {
        value: crate::addr::format(elsewhere.value),
    };
    let answer = constants.run(&mut binary, None).unwrap().value;
    let function = crate::addr::format(chosen);
    for constant in answer["matches"].as_array().unwrap() {
        assert_eq!(constant["function"], function, "{answer}");
    }

    // A name is looked up there too, an address in the whole image.
    let outside = all[0];
    let name = binary.function(outside).unwrap().name.clone().unwrap();
    assert!(!matches!(binary.find(&name), Ok(found) if found.addr == outside));
    let find = crate::operations::Operation::Find {
        target: crate::addr::format(outside),
    };
    let answer = find.run(&mut binary, None).unwrap().value;
    assert_eq!(answer["addr"], crate::addr::format(outside));
}

#[test]
fn signatures_are_built_of_the_chosen_member_and_module() {
    let mut binary = fixture("arm64.o");
    let names = |database: Database| -> std::collections::BTreeSet<String> {
        let entries = database.entries.into_iter();
        entries.map(|entry| entry.name).collect()
    };
    let all = names(binary.build_signatures(None).unwrap());
    assert!(all.len() > 1, "{all:?}");
    let chosen = binary.find("pair_sum").unwrap().clone();
    let image = binary.program.image_mut();
    image.modules = vec![crate::loader::Module {
        name: "chosen".to_owned(),
        ranges: std::iter::once(chosen.addr..chosen.addr + 1).collect(),
    }];
    image.scope = Some(0);
    binary.options.member = Some("chosen".to_owned());
    let kept = names(binary.build_signatures(None).unwrap());
    assert_eq!(kept.into_iter().collect::<Vec<_>>(), [chosen.name.unwrap()]);
}

#[test]
fn a_request_prints_the_same_after_one_with_other_options() {
    let mut binary = fixture("arm64.o");
    let addr = binary.find("pair_sum").unwrap().addr;
    let before = binary.decompile(addr, None).unwrap();
    for operation in [
        crate::operations::Operation::Decompile {
            target: crate::addr::format(addr),
            decode_strings: false,
            addresses: true,
        },
        crate::operations::Operation::DecompileMany {
            targets: Some(vec![crate::addr::format(addr)]),
            addresses: true,
        },
    ] {
        operation.run(&mut binary, None).unwrap();
        assert!(binary.printing.string_decoding);
        assert_eq!(binary.decompile(addr, None).unwrap(), before);
    }
}

#[test]
fn a_binary_in_memory_prints_what_its_file_does_and_reads_no_file_beside_its_name() {
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures");
    let code = |binary: &mut Binary| {
        let functions = binary.code_functions();
        let code = functions.iter().map(|addr| {
            binary
                .decompile(*addr, None)
                .map_err(|error| error.to_string())
        });
        code.collect::<Vec<_>>()
    };
    let path = fixtures.join("arm64.o");
    let options = OpenOptions::default();
    let mut file = Binary::open_with(&path, &options).unwrap();
    let mut memory =
        Binary::from_bytes("no/such/file", std::fs::read(&path).unwrap(), &options).unwrap();
    assert_eq!(code(&mut memory), code(&mut file));
    assert_eq!(memory.path(), Path::new("no/such/file"));
    let built = |binary: &mut Binary| binary.build_signatures(None).unwrap().entries.len();
    assert_eq!(built(&mut memory), built(&mut file));

    let path = fixtures.join("codeview/loops.O2.dll");
    let file = Binary::open_with(&path, &options).unwrap();
    assert!(file.image().debug_path.is_some());
    let memory = Binary::from_bytes(&path, std::fs::read(&path).unwrap(), &options).unwrap();
    assert!(memory.image().debug_path.is_none());
}

#[test]
fn a_binary_in_memory_uses_the_annotations_its_options_name() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let directory = root.join(format!("target/memory-annotation-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let path = directory.join("arm64.o");
    std::fs::copy(root.join("tests/fixtures/arm64.o"), &path).unwrap();
    let addr = Binary::open(&path).unwrap().find("pair_sum").unwrap().addr;
    crate::project::update(&path, |project| {
        project.annotations = serde_json::from_value(serde_json::json!([{
            "target": {"kind": "function", "address": crate::addr::format(addr)},
            "name": "renamed"
        }]))
        .unwrap();
        Ok(())
    })
    .unwrap();
    let options = OpenOptions {
        project: Some(crate::project::path(&path)),
        ..OpenOptions::default()
    };
    let mut binary =
        Binary::from_bytes("arm64.o", std::fs::read(&path).unwrap(), &options).unwrap();
    assert!(binary.decompile(addr, None).unwrap().contains("renamed("));
    let other = Binary::from_bytes("other", b"\0asm\x01\0\0\0".to_vec(), &options);
    assert!(other.err().unwrap().to_string().contains("binary_mismatch"));
    std::fs::remove_dir_all(directory).unwrap();
}

#[test]
fn a_binary_in_memory_holds_annotations_as_a_file_keeps_them() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let directory = root.join(format!("target/held-annotation-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let path = directory.join("arm64.o");
    std::fs::copy(root.join("tests/fixtures/arm64.o"), &path).unwrap();
    let bytes = std::fs::read(&path).unwrap();
    let options = OpenOptions::default();
    let mut file = Binary::open(&path).unwrap();
    let mut memory = Binary::from_bytes("no/such/file", bytes.clone(), &options).unwrap();
    let code = |binary: &mut Binary| -> Vec<_> {
        let functions = binary.code_functions();
        let code = functions.iter().map(|addr| {
            let code = binary.decompile(*addr, None);
            (*addr, code.map_err(|error| error.to_string()))
        });
        code.collect()
    };
    let addr = file.find("pair_sum").unwrap().addr;
    let other = file.find("sum3").unwrap().addr;
    let parameter = &crate::project::origins(&file.analysis(other, None).unwrap().ir)[0]["target"];
    let annotations = serde_json::json!([
        {"target": {"kind": "function", "address": addr}, "name": "renamed"},
        {"target": {"kind": "comment", "address": addr}, "text": "adds both"},
        {"target": parameter, "name": "first", "c_type": "uint32_t"},
        {"target": {"kind": "declaration", "name": "count"}, "text": "typedef uint32_t count;"},
        {"target": {"kind": "signature", "function": other}, "text": "count (count a, count b, count c)"},
        {"target": {"kind": "classification", "address": addr}, "text": "data"},
        {"target": {"kind": "classification", "address": addr}, "text": "code"},
    ]);
    let annotations: Vec<crate::project::Annotation> = serde_json::from_value(annotations).unwrap();
    let mut before = code(&mut memory);
    for annotation in annotations {
        file.annotate(annotation.clone()).unwrap();
        memory.annotate(annotation.clone()).unwrap();
        let after = code(&mut memory);
        assert!(after == code(&mut file), "{annotation:?}");
        assert!(after != before, "{annotation:?}");
        before = after;
    }
    let project = memory.export_project().unwrap();
    assert_eq!(project, file.export_project().unwrap());

    let mut again = Binary::from_bytes("no/such/file", bytes, &options).unwrap();
    again.import_project(project.clone()).unwrap();
    assert!(code(&mut again) == before);
    let mut foreign = project.clone();
    foreign.binary_sha256 = "0".repeat(64);
    let mut twice = project.clone();
    twice.annotations.push(twice.annotations[0].clone());
    let mut unmapped = project.clone();
    unmapped.annotations.push(
        serde_json::from_value(serde_json::json!({
            "target": {"kind": "classification", "address": "0xffffffff0000"}, "text": "code"
        }))
        .unwrap(),
    );
    for (refused, code) in [
        (foreign, "binary_mismatch"),
        (twice, "duplicate_target"),
        (unmapped, "invalid_address"),
    ] {
        let error = again.import_project(refused).unwrap_err();
        assert!(error.to_string().contains(code), "{error}");
        assert_eq!(again.project(), Some(&project));
    }
    assert!(code(&mut again) == before);
    assert!(again.unannotate(&project.annotations[0].target).unwrap());
    assert!(code(&mut again) != before);
    std::fs::remove_dir_all(directory).unwrap();
}

/// A variable the printer splits, a value in two registers and a parameter where structures
/// are passed: each name is kept in the file, alone and in the whole program.
#[test]
fn every_kind_of_variable_keeps_its_name() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let directory = root.join(format!("target/kept-names-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    for (file, addr, variables) in [
        ("library_types_gcc", 0x1450, &["v4"][..]),
        ("arm32/neon_float.arm.O2.elf", 0x2_0218, &["vector"]),
        ("i386/aggregate_abi.O2.elf", 0x40_1260, &["a0", "a1"]),
    ] {
        let path = directory.join(Path::new(file).file_name().unwrap());
        std::fs::copy(root.join("tests/fixtures").join(file), &path).unwrap();
        let mut binary = Binary::open(&path).unwrap();
        let listing = binary.listing(addr, None).unwrap();
        let targets = binary.variables(addr, &listing, None).unwrap();
        let named = |variable: &str, name: &str| crate::project::Annotation {
            target: targets[variable].clone(),
            name: Some(name.to_owned()),
            c_type: None,
            text: None,
        };
        for variable in variables {
            let name = format!("given_{variable}");
            binary.annotate(named(variable, &name)).unwrap();
        }
        let mut again = Binary::open(&path).unwrap();
        let alone = again.decompile(addr, None).unwrap();
        let functions = again.code_functions();
        let whole = again.decompile_many(&functions, None).unwrap();
        let at = functions.iter().position(|other| *other == addr).unwrap();
        let whole = whole[at].as_ref().unwrap().code();
        for variable in variables {
            let name = format!("given_{variable}");
            assert!(alone.contains(&name), "{file} {name}\n{alone}");
            assert!(whole.contains(&name), "{file} {name}\n{whole}");
        }
        assert!(!alone.contains("is not applied"), "{alone}");
    }
    std::fs::remove_dir_all(directory).unwrap();
}

/// Each variable gets its new name wherever it has the old one, and nowhere else.
#[test]
fn a_variable_is_renamed_by_what_its_name_stands_for() {
    use crate::render::listing::{Listing, Target};
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures");
    let variables = |listing: &Listing| -> BTreeMap<String, Vec<(usize, usize)>> {
        let mut places: BTreeMap<_, Vec<_>> = BTreeMap::new();
        for (line, content) in listing.lines.iter().enumerate() {
            for (at, token) in content.tokens.iter().enumerate() {
                if token.target == Some(Target::Variable) {
                    places
                        .entry(token.text.clone())
                        .or_default()
                        .push((line, at));
                }
            }
        }
        places
    };
    // Some print one write several times, or name what is no variable of the analysis.
    for (file, are_all_named) in [
        ("go_probe", false),
        ("arm64.o", true),
        ("library_types_gcc", false),
        ("arm64_loops0.o", true),
        ("l6_abi_x64.o", true),
        ("x64_loops.o", true),
        ("seh.O2.dll", true),
        ("objc_arm64_O2", true),
        ("swift_shapes_arm64.dylib", false),
        ("i386/aggregate_abi.O2.elf", false),
    ] {
        let bytes = std::fs::read(fixtures.join(file)).unwrap();
        let mut binary = Binary::from_bytes(file, bytes, &OpenOptions::default()).unwrap();
        let mut without = Vec::new();
        let mut renamed = 0;
        // Calls that also write what they leave undefined, and a string from a parameter.
        let functions = match file {
            "go_probe" => vec![0x40_8220, 0x43_0e20],
            _ => binary.code_functions(),
        };
        for addr in functions {
            let Ok(listing) = binary.listing(addr, None) else {
                continue;
            };
            let targets = binary.variables(addr, &listing, None).unwrap();
            for (name, places) in variables(&listing) {
                let Some(target) = targets.get(&name) else {
                    without.push((addr, name));
                    continue;
                };
                let annotation = crate::project::Annotation {
                    target: target.clone(),
                    name: Some("given_here".to_owned()),
                    c_type: None,
                    text: None,
                };
                binary.annotate(annotation).unwrap();
                let after = binary.listing(addr, None).unwrap();
                let place = format!("{file} {addr:#x} {name} {target:?}");
                assert_eq!(
                    variables(&after).get("given_here"),
                    Some(&places),
                    "{place}"
                );
                let again = binary.variables(addr, &after, None).unwrap();
                assert_eq!(again.get("given_here"), Some(target), "{place}");
                binary.unannotate(target).unwrap();
                renamed += 1;
            }
        }
        assert!(renamed > 0, "{file}");
        assert!(without.is_empty() || !are_all_named, "{file} {without:?}");
    }
}

#[test]
fn a_type_annotation_lays_its_fields_out_for_the_target() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let directory = root.join(format!("target/type-annotation-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let path = directory.join("i386.elf");
    std::fs::copy(root.join("tests/data/byte_search/i386.elf"), &path).unwrap();
    let annotations: Vec<crate::project::Annotation> = serde_json::from_value(serde_json::json!([
            {
                "target": {"kind": "declaration", "name": "struct node"},
                "text": "struct node { uint8_t *next; uint32_t value; };"
            },
            {
                "target": {
                    "kind": "local",
                    "function": "0x401840",
                    "storage": {
                        "kind": "definition", "register": 1, "block": "0x401840", "statement": 0
                    }
                },
                "name": "n",
                "c_type": "struct node *"
            }
    ]))
    .unwrap();
    crate::project::update(&path, |project| {
        project.annotations = annotations;
        Ok(())
    })
    .unwrap();
    let mut binary = Binary::open(&path).unwrap();
    let code = binary.decompile(0x401840, None).unwrap();
    assert!(code.contains("n->value"), "{code}");
}

#[test]
fn a_request_for_several_functions_takes_the_saved_analyses() {
    let directory = std::env::temp_dir().join(format!("vlk-saved-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let options = crate::service::OpenOptions {
        cache: Some(CacheLocation::Path(directory.join("saved"))),
        ..crate::service::OpenOptions::default()
    };
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/arm64.o");
    let open = || Binary::open_with(&path, &options).unwrap();
    let mut binary = open();
    let addresses: Vec<u64> = binary.program.image().functions.keys().copied().collect();
    let made = binary.decompile_many(&addresses, None).unwrap();
    drop(binary);

    let mut binary = open();
    let some = binary.decompile_many(&addresses[..2], None).unwrap();
    for (some, made) in some.iter().zip(&made) {
        assert_eq!(some.as_ref().unwrap().code(), made.as_ref().unwrap().code());
    }
    let spill = binary.derived.spill.as_ref().unwrap();
    assert!(addresses.iter().all(|addr| spill.load(*addr).is_some()));
    drop(binary);
    std::fs::remove_dir_all(&directory).unwrap();
}

fn in_memory(name: &str) -> Binary {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures")
        .join(name);
    let bytes = std::fs::read(path).unwrap();
    Binary::from_bytes(name, bytes, &OpenOptions::default()).unwrap()
}

fn annotation(target: serde_json::Value, name: &str) -> crate::project::Annotation {
    serde_json::from_value(serde_json::json!({ "target": target, "name": name })).unwrap()
}

/// All functions, each printed alone and with the others.
fn printed(binary: &mut Binary) -> String {
    let functions = binary.code_functions();
    let whole = binary.decompile_many(&functions, None).unwrap();
    let whole = whole.into_iter().map(|unit| unit.unwrap().code());
    let whole: Vec<String> = whole.collect();
    let alone = functions.iter();
    let alone = alone.map(|addr| binary.decompile(*addr, None).unwrap());
    assert_eq!(alone.collect::<Vec<_>>(), whole);
    whole.concat()
}

#[test]
fn a_structure_and_its_members_are_called_what_the_project_says() {
    let mut binary = in_memory("metrics/structs.x86_64.O0.stripped.elf");
    let parameter = |function: &str| {
        serde_json::json!({
            "kind": "parameter", "function": function,
            "storage": {"kind": "register", "register": 7}
        })
    };
    let structure = |place| serde_json::json!({ "kind": "structure", "place": place });
    let member =
        |place, offset| serde_json::json!({ "kind": "member", "place": place, "offset": offset });
    let returned = serde_json::json!({ "kind": "result", "function": "0x201310" });
    for annotation in [
        annotation(structure(parameter("0x201240")), "rectangle"),
        annotation(member(parameter("0x201240"), "0x0"), "left"),
        annotation(member(parameter("0x201240"), "0x8"), "right"),
        annotation(member(parameter("0x201240"), "0xc"), "right"),
        annotation(member(parameter("0x201240"), "0x10"), "beyond"),
        annotation(structure(returned.clone()), "rectangle"),
        annotation(structure(parameter("0x201310")), "other"),
        annotation(structure(parameter("0x201370")), "nothing"),
    ] {
        binary.annotate(annotation).unwrap();
    }
    let code = printed(&mut binary);
    for expected in [
        "struct rectangle { uint32_t left; uint32_t f_4; uint32_t right; uint32_t f_c; };",
        "int32_t sub_201240(struct rectangle *a0) {",
        "return (a0->right - a0->left) * (a0->f_c - a0->f_4);",
        "`right` is not applied: another member is called `right`",
        "`beyond` is not applied: no member is at 0x10 in it",
        "struct rectangle_2 *sub_201310(struct rectangle_2 *result, uint64_t a1) {",
        "`other` is not applied: the structure is called `rectangle_2`",
        "`nothing` is not applied: no recovered structure is there",
    ] {
        assert!(code.contains(expected), "{expected}\n{code}");
    }
    let structures = binary.structures(None).unwrap();
    let named = structures.iter().find(|one| one.name == "rectangle");
    assert_eq!(named.unwrap().functions, [0x201240]);
    assert!(
        binary
            .unannotate(&serde_json::from_value(structure(returned)).unwrap())
            .unwrap()
    );
    let code = printed(&mut binary);
    assert!(
        code.contains("struct other *sub_201310(struct other *result"),
        "{code}"
    );

    for (target, name) in [
        (structure(parameter("0x201240")), "S_201240_a0"),
        (structure(parameter("0x201240")), "S_job_run_s1_e8"),
        (structure(parameter("0x201240")), "S_18340"),
        (member(parameter("0x201240"), "0x4"), "f_8"),
        (member(parameter("0x201240"), "0x4"), "gap_0x8"),
    ] {
        let error = binary.annotate(annotation(target, name)).unwrap_err();
        assert!(error.to_string().contains("reserved_name"), "{error}");
    }
    let declared = serde_json::json!({
        "target": {"kind": "declaration", "name": "struct S_18340"},
        "text": "struct S_18340 { int32_t value; };"
    });
    let error = binary.annotate(serde_json::from_value(declared).unwrap());
    assert!(error.unwrap_err().to_string().contains("reserved_name"));
}

#[test]
fn every_place_that_is_listed_names_its_structure() {
    for name in [
        "metrics/struct_arrays.x86_64.O2.stripped.elf",
        "metrics/struct_arrays.aarch64.O0.stripped.elf",
        "metrics/aggregate_abi.x86_64.O2.stripped.elf",
        "metrics/struct_calls.win64.O2.stripped.dll",
        "arm32/struct_arrays.thumb.O2.elf",
        "i386/struct_arrays.O2.nodebug.elf",
    ] {
        let mut binary = in_memory(name);
        let mut expected = printed(&mut binary);
        let listed = binary.structures(None).unwrap();
        assert!(!listed.is_empty(), "{name}");
        for (number, structure) in listed.iter().enumerate() {
            let place = structure.place.as_ref();
            let place = place.unwrap_or_else(|| panic!("{name}: {structure:?}"));
            let target = serde_json::json!({ "kind": "structure", "place": place });
            let given = format!("given_{number}_");
            binary.annotate(annotation(target, &given)).unwrap();
            for tail in [" ", "_e", "*"] {
                let tag = format!("struct {}{tail}", structure.name);
                expected = expected.replace(&tag, &format!("struct {given}{tail}"));
            }
        }
        assert_eq!(printed(&mut binary), expected, "{name}");
    }
}

#[test]
fn a_tag_follows_the_name_of_its_function() {
    let mut binary = in_memory("metrics/structs.x86_64.O0.stripped.elf");
    let before = printed(&mut binary);
    let head = "int32_t sub_201240(struct S_201240_a0 *a0)";
    assert!(before.contains(head), "{before}");
    let function = serde_json::json!({ "kind": "function", "address": "0x201240" });
    binary.annotate(annotation(function, "job_run")).unwrap();
    let after = printed(&mut binary);
    let head = "int32_t job_run(struct S_job_run_a0 *a0)";
    assert!(after.contains(head), "{after}");
    let renamed = before.replace("S_201240_a0", "S_job_run_a0");
    assert_eq!(after, renamed.replace("sub_201240", "job_run"));
}
