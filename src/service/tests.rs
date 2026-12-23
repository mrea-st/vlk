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
fn default_signature_databases_are_shared_between_binaries() {
    let first = fixture("cpp_virtual_x64_stripped.elf");
    let second = fixture("cpp_virtual_x64_stripped.elf");
    assert!(matches!(first.signature_database, Cow::Borrowed(_)));
    assert!(std::ptr::eq(
        first.signature_database.as_ref(),
        second.signature_database.as_ref(),
    ));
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
            crate::sigs::bundled(eager.program.image().isa),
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
fn rust_single_function_skips_unprinted_callee_optimization() {
    for name in ["rust_probe", "rust_probe_arm64"] {
        let mut binary = fixture(name);
        let addr = binary.find("rust_probe::main").unwrap().addr;
        let code = binary.decompile(addr, None).unwrap();
        assert!(code.contains("stdio___print("), "{code}");
        assert_eq!(binary.derived.analyses.len(), 1, "{name}");
        assert_eq!(binary.decompile(addr, None).unwrap(), code);
    }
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
    let mut loaded = Binary::load(&path, None, &options).unwrap();
    // Tells this binary from one loaded again.
    loaded.string_decoding = false;
    let mut session = Session::default();
    let key = (path.clone(), options.clone());
    session.binaries.insert(key.clone(), loaded);

    let now = Some(Instant::now());
    let late = session.open_within(&path, &options, now);
    assert!(matches!(late, Err(Error::OpeningTimedOut { .. })));
    assert!(session.binaries[&key].opening.is_some());

    let opened = session.open_with(&path, &options).unwrap();
    assert!(opened.opening.is_none());
    assert!(!opened.string_decoding);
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
    ir.ret_type = CType::U64;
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
fn an_analysis_read_back_from_its_bytes_renders_as_it_did() {
    for name in [
        "calls_a64.elf",
        "cpp_virtual_x64.elf",
        "riscv64/float.O2.elf",
    ] {
        let binary = fixture(name);
        let render = |analysis: &Analysis| {
            binary
                .render_analysis(analysis, &BTreeMap::new(), &[], None)
                .expect("the analysis renders")
                .code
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
fn a_binary_opened_again_without_a_cache_shares_the_structures_shared_before() {
    let mut first = fixture("tail_calls.o");
    let shared = first.sharing(None).unwrap();
    let mut again = fixture("tail_calls.o");
    assert!(std::sync::Arc::ptr_eq(
        &shared,
        &again.sharing(None).unwrap()
    ));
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
fn identification_replaces_what_was_derived_from_the_old_names() {
    let database = crate::sigs::build(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/arm64_loops.o"),
        None,
    )
    .unwrap();
    let mut binary = fixture("arm64_loops_stripped.o");
    let addresses: Vec<_> = binary.program.image().functions.keys().copied().collect();
    binary.decompile_many(&addresses, None).unwrap();
    binary.decoded_strings(None).unwrap();
    for addr in &addresses {
        let facts = binary.program.facts();
        facts.result_reads.insert(*addr, true);
        facts.results_set.insert(*addr, None);
        binary.derived.summaries.lock().unwrap().insert(*addr, None);
    }
    binary.identify(&database, None).unwrap();
    let facts = binary.program.facts();
    assert!(facts.result_reads.entries().is_empty());
    assert!(facts.results_set.entries().is_empty());
    assert!(binary.derived.summaries.lock().unwrap().is_empty());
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
