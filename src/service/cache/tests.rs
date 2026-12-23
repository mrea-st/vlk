use super::*;
use crate::loader::{RawArchitecture, RawOptions};
use crate::service::{Binary, Session, SignatureOptions};

fn directory(name: &str) -> PathBuf {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("target/cache-validity")
        .join(format!("{name}-{}", std::process::id()));
    fs::create_dir_all(&path).unwrap();
    path
}

fn context(
    binary: &Path,
    options: &OpenOptions,
    signatures: &SignatureOptions,
    project: Option<&crate::project::Project>,
) -> Cache {
    Cache::new(
        binary,
        &crate::project::path(binary),
        None,
        source_digest(binary, signatures).as_deref(),
        options,
        signatures,
        project,
    )
    .unwrap()
}

#[test]
fn keys_cover_mapping_signatures_annotations_version_and_format() {
    let directory = directory("keys");
    let binary = directory.join("code.bin");
    fs::write(&binary, [0x8d, 0x04, 0x37, 0xc3]).unwrap();
    let mut options = OpenOptions {
        raw: Some(RawOptions {
            arch: RawArchitecture::X86_64,
            base: 0x7000,
            entries: Vec::new(),
            byte_order: crate::loader::ByteOrder::Little,
        }),
        cache: Some(Location::Path(directory.join("analysis.json"))),
        ..OpenOptions::default()
    };
    let mut signatures = SignatureOptions {
        defaults: false,
        files: Vec::new(),
    };
    drop(Binary::open_input_with_signatures(&binary, None, &options, &signatures).unwrap());
    assert!(
        context(&binary, &options, &signatures, None)
            .read()
            .is_some()
    );
    let key = context(&binary, &options, &signatures, None).key;
    for raw in [
        RawOptions {
            base: 0x8000,
            ..options.raw.clone().unwrap()
        },
        RawOptions {
            entries: vec![0x7001],
            ..options.raw.clone().unwrap()
        },
        RawOptions {
            arch: RawArchitecture::I386,
            ..options.raw.clone().unwrap()
        },
        RawOptions {
            byte_order: crate::loader::ByteOrder::Big,
            ..options.raw.clone().unwrap()
        },
    ] {
        let changed = OpenOptions {
            raw: Some(raw),
            ..options.clone()
        };
        assert!(
            context(&binary, &changed, &signatures, None)
                .read()
                .is_none()
        );
    }
    options.arch = Some(crate::loader::Architecture::Arm64);
    assert!(
        context(&binary, &options, &signatures, None)
            .read()
            .is_none()
    );
    options.arch = None;
    signatures.defaults = true;
    assert!(
        context(&binary, &options, &signatures, None)
            .read()
            .is_none()
    );
    signatures.defaults = false;
    let signature_file = directory.join("signatures.json");
    fs::write(&signature_file, b"first").unwrap();
    signatures.files.push(signature_file.clone());
    let first = context(&binary, &options, &signatures, None).key;
    fs::write(&signature_file, b"other").unwrap();
    assert_ne!(context(&binary, &options, &signatures, None).key, first);
    signatures.files.clear();
    let project: crate::project::Project = serde_json::from_value(serde_json::json!({
        "version":1,"binary_sha256":digest(&fs::read(&binary).unwrap()),"annotations":[]
    }))
    .unwrap();
    let mut changed = project.clone();
    changed.annotations.push(serde_json::from_value(serde_json::json!({"target":{"kind":"classification","address":"0x7000"},"text":"data"})).unwrap());
    assert_ne!(
        context(&binary, &options, &signatures, Some(&project)).key,
        context(&binary, &options, &signatures, Some(&changed)).key
    );
    let cache_path = directory.join("analysis.json");
    let original = fs::read(&cache_path).unwrap();
    for change in 0..3 {
        let mut envelope: Envelope = serde_json::from_slice(&original).unwrap();
        match change {
            0 => envelope.format = FORMAT + 1,
            1 => envelope.version = "different release".to_owned(),
            _ => envelope.build = "different build".to_owned(),
        }
        fs::write(&cache_path, serde_json::to_vec(&envelope).unwrap()).unwrap();
        assert!(
            context(&binary, &options, &signatures, None)
                .read()
                .is_none()
        );
    }
    let mut envelope: Envelope = serde_json::from_slice(&original).unwrap();
    envelope.key = digest(format!("{key}-different-format-version-build").as_bytes());
    fs::write(&cache_path, serde_json::to_vec(&envelope).unwrap()).unwrap();
    assert!(
        context(&binary, &options, &signatures, None)
            .read()
            .is_none()
    );
    fs::write(&cache_path, &original).unwrap();
    envelope = serde_json::from_slice(&original).unwrap();
    envelope.payload.push(' ');
    fs::write(&cache_path, serde_json::to_vec(&envelope).unwrap()).unwrap();
    assert!(
        context(&binary, &options, &signatures, None)
            .read()
            .is_none()
    );
    envelope.payload = "{}".to_owned();
    envelope.checksum = digest(envelope.payload.as_bytes());
    fs::write(&cache_path, serde_json::to_vec(&envelope).unwrap()).unwrap();
    assert!(
        context(&binary, &options, &signatures, None)
            .read()
            .is_none()
    );
    fs::write(&cache_path, &original).unwrap();
    fs::write(&binary, [0x90, 0x90, 0x90, 0xc3]).unwrap();
    assert!(
        context(&binary, &options, &signatures, None)
            .read()
            .is_none()
    );
}

#[test]
fn sessions_notice_content_changes_with_unchanged_timestamps() {
    let directory = directory("session");
    let binary = directory.join("input.o");
    fs::copy(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/tail_calls.o"),
        &binary,
    )
    .unwrap();
    let options = OpenOptions {
        cache: Some(Location::Enabled(false)),
        ..OpenOptions::default()
    };
    let mut session = Session::default();
    let first = session
        .open_input(&binary, None, &options)
        .unwrap()
        .source_digest
        .clone();
    let modified = fs::metadata(&binary).unwrap().modified().unwrap();
    let mut bytes = fs::read(&binary).unwrap();
    bytes.push(0);
    fs::write(&binary, bytes).unwrap();
    fs::File::options()
        .write(true)
        .open(&binary)
        .unwrap()
        .set_times(fs::FileTimes::new().set_modified(modified))
        .unwrap();
    let second = session
        .open_input(&binary, None, &options)
        .unwrap()
        .source_digest
        .clone();
    assert_ne!(first, second);
}

#[test]
fn external_debug_file_changes_invalidate_the_cache() {
    let directory = directory("debug");
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/codeview");
    let binary = directory.join("loops.O2.dll");
    let pdb = directory.join("loops.O2.pdb");
    fs::copy(fixtures.join("loops.O2.dll"), &binary).unwrap();
    fs::copy(fixtures.join("loops.O2.pdb"), &pdb).unwrap();
    let options = OpenOptions {
        cache: Some(Location::Path(directory.join("cache.json"))),
        ..OpenOptions::default()
    };
    let signatures = SignatureOptions::default();
    drop(Binary::open_input(&binary, None, &options).unwrap());
    assert!(
        context(&binary, &options, &signatures, None)
            .read()
            .is_some()
    );
    fs::write(&pdb, b"damaged").unwrap();
    assert!(
        context(&binary, &options, &signatures, None)
            .read()
            .is_none()
    );
    fs::remove_file(&pdb).unwrap();
    assert!(
        context(&binary, &options, &signatures, None)
            .read()
            .is_none()
    );
}

#[test]
fn cache_destinations_cannot_replace_analysis_inputs() {
    let directory = directory("destinations");
    let binary = directory.join("input.o");
    fs::write(&binary, b"input").unwrap();
    let binary = fs::canonicalize(binary).unwrap();
    let project = crate::project::path(&binary);
    let signature = directory.join("signature.json");
    fs::write(&signature, b"signature").unwrap();
    let signatures = SignatureOptions {
        defaults: false,
        files: vec![signature.clone()],
    };
    for path in [&binary, &project, &signature] {
        let options = OpenOptions {
            cache: Some(Location::Path(path.to_owned())),
            ..OpenOptions::default()
        };
        assert!(
            Cache::new(
                &binary,
                &project,
                None,
                Some("digest"),
                &options,
                &signatures,
                None
            )
            .is_none()
        );
    }
    assert_eq!(fs::read(&binary).unwrap(), b"input");
    assert_eq!(fs::read(&signature).unwrap(), b"signature");
    assert!(!project.exists());
}

#[test]
fn summaries_round_trip_full_register_masks_and_lazy_navigation_and_structures() {
    let directory = directory("summaries");
    let binary_path = directory.join("input.o");
    fs::copy(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/tail_calls.o"),
        &binary_path,
    )
    .unwrap();
    let options = OpenOptions {
        cache: Some(Location::Path(directory.join("cache.json"))),
        ..OpenOptions::default()
    };
    let signatures = SignatureOptions::default();
    let mut binary = Binary::open_input(&binary_path, None, &options).unwrap();
    let navigation = serde_json::to_value(binary.navigation(None).unwrap()).unwrap();
    let address = binary.find("tail_one").unwrap().addr;
    let structures = serde_json::to_value(binary.sharing(None).unwrap().as_ref()).unwrap();
    binary.program.facts().summaries.insert(
        address,
        crate::program::Summary {
            inputs: Some(crate::types::Registers::from_low(u128::MAX)),
            clobbers: Some(crate::types::Registers::from_low(u128::MAX)),
            ..crate::program::Summary::default()
        },
    );
    drop(binary);
    let mut cache = context(&binary_path, &options, &signatures, None);
    let (_, facts) = cache.read().expect("saved analysis is accepted");
    assert_eq!(
        facts.summaries.get(address).unwrap().inputs,
        Some(crate::types::Registers::from_low(u128::MAX))
    );
    assert!(cache.navigation.is_some());
    assert_eq!(
        serde_json::to_value(cache.read_navigation().unwrap()).unwrap(),
        navigation
    );
    assert_eq!(
        serde_json::to_value(cache.read_structures().unwrap()).unwrap(),
        structures
    );
    // The structures are saved last; a shortened file loses them alone.
    let file = fs::OpenOptions::new()
        .write(true)
        .open(&cache.path)
        .unwrap();
    file.set_len(file.metadata().unwrap().len() - 1).unwrap();
    assert!(cache.read_structures().is_none());
    assert!(cache.read_navigation().is_some());
}

#[test]
fn what_callers_show_is_kept_for_the_next_open() {
    let directory = directory("further");
    let binary_path = directory.join("input.o");
    fs::copy(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/tail_calls.o"),
        &binary_path,
    )
    .unwrap();
    let options = OpenOptions {
        cache: Some(Location::Path(directory.join("cache.json"))),
        ..OpenOptions::default()
    };
    let binary = Binary::open_input(&binary_path, None, &options).unwrap();
    let address = binary.find("tail_one").unwrap().addr;
    binary
        .program
        .facts()
        .further_results
        .extend([((address, 2), 1), ((address, 0), 3)]);
    let call = crate::program::Undecided {
        known: 1,
        handed: vec![6, 2],
    };
    let mut arguments = crate::program::ImportArguments::default();
    arguments.undecided.insert(address, call.clone());
    assert!(
        binary
            .program
            .facts()
            .import_arguments
            .set(arguments)
            .is_ok()
    );
    let mut calls = crate::program::pairs32::CallEvidence {
        high_result: true,
        ..Default::default()
    };
    calls.sources[3].push(address);
    calls.floats.passed.push((address, 5));
    binary.program.facts().word_pairs.callers.extend([
        (address, Some(std::sync::Arc::new(calls))),
        (address + 1, None),
    ]);
    drop(binary);
    let binary = Binary::open_input(&binary_path, None, &options).unwrap();
    let kept = &binary.program.facts().further_results;
    assert_eq!(kept.get((address, 2)), Some(1));
    assert_eq!(kept.get((address, 0)), Some(3));
    let arguments = binary.program.facts().import_arguments.get().unwrap();
    assert_eq!(arguments.undecided.get(&address), Some(&call));
    let calls = &binary.program.facts().word_pairs.callers;
    assert!(matches!(calls.get(address + 1), Some(None)));
    let calls = calls.get(address).unwrap().unwrap();
    assert!(calls.high_result);
    assert_eq!(calls.sources[3], [address]);
    assert_eq!(calls.floats.passed, [(address, 5)]);
}

/// Two functions call `out`, which nothing declares: what their calls show of it is read
/// from the cache by the next request, and found again once an annotation renames it.
#[test]
fn what_the_calls_of_an_undeclared_function_show_is_found_once() {
    let directory = directory("undeclared");
    let source = directory.join("calls.c");
    fs::write(
        &source,
        "int out(int, int, int);\n\
         __attribute__((noinline)) int one(int a) { return out(a + 1, 2, a) + 1; }\n\
         __attribute__((noinline)) int two(int a, int b) { return out(b, a, 3) + 2; }\n\
         int both(int a) { return one(a) + two(a, 5); }\n",
    )
    .unwrap();
    let object = directory.join("calls.o");
    let compiled = std::process::Command::new("clang")
        .args(["--target=riscv32-linux-gnu", "-O2", "-c"])
        .arg(&source)
        .arg("-o")
        .arg(&object)
        .output();
    if !compiled.is_ok_and(|output| output.status.success()) {
        vlk_base::skip_test("undeclared calls: no compiler for riscv32");
        return;
    }
    let options = OpenOptions {
        cache: Some(Location::Path(directory.join("cache.json"))),
        ..OpenOptions::default()
    };
    let open = || Binary::open_input(&object, None, &options).unwrap();
    let print = |binary: &mut Binary| {
        let address = binary.find("two").unwrap().addr;
        binary.decompile(address, None, None).unwrap()
    };
    let mut binary = open();
    let import = binary.find("out").unwrap().addr;
    let first = print(&mut binary);
    drop(binary);

    let mut binary = open();
    let shown = binary.program.facts().import_arguments.get().unwrap();
    assert_eq!(shown.shown[&import].further_from, 3);
    assert!(binary.program.facts().word_pairs.callers.contains(import));
    assert_eq!(print(&mut binary), first);
    drop(binary);

    let project = serde_json::json!({
        "version": 1,
        "binary_sha256": digest(&fs::read(&object).unwrap()),
        "annotations": [{
            "target": {"kind": "function", "address": format!("{import:#x}")},
            "name": "renamed",
        }],
    });
    fs::write(crate::project::path(&object), project.to_string()).unwrap();
    let mut binary = open();
    assert!(binary.program.facts().import_arguments.get().is_none());
    assert!(
        binary
            .program
            .facts()
            .word_pairs
            .callers
            .entries()
            .is_empty()
    );
    assert!(print(&mut binary).contains("renamed("));
    fs::remove_file(crate::project::path(&object)).unwrap();
}

#[test]
fn cached_default_signature_decision_matches_initial_load() {
    let directory = directory("signature-decision");
    for (fixture, expected) in [("pe64.exe", false), ("cpp_virtual_x64_stripped.elf", true)] {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures")
            .join(fixture);
        let options = OpenOptions {
            cache: Some(Location::Path(directory.join(format!("{fixture}.json")))),
            ..OpenOptions::default()
        };
        let _ = fs::remove_file(match &options.cache {
            Some(Location::Path(path)) => path,
            _ => unreachable!(),
        });
        for _ in 0..2 {
            let binary = Binary::open_input(&path, None, &options).unwrap();
            assert_eq!(
                !binary.signature_database.entries.is_empty(),
                expected,
                "{fixture}"
            );
        }
    }
}

fn aged(path: &Path, length: usize, now: std::time::SystemTime, age: u64) {
    fs::write(path, vec![0; length]).unwrap();
    fs::File::options()
        .write(true)
        .open(path)
        .unwrap()
        .set_times(fs::FileTimes::new().set_modified(now - std::time::Duration::from_secs(age)))
        .unwrap();
}

#[test]
fn a_stamp_holds_only_for_settled_files_that_look_the_same() {
    let directory = directory("stamp");
    let binary = directory.join("input");
    let debug = directory.join("input.debug");
    let extra = directory.join("extra.json");
    let signatures = SignatureOptions {
        files: vec![extra.clone()],
        ..SignatureOptions::default()
    };
    let now = std::time::SystemTime::now();
    let fresh = |binary_age, debug_age, extra_age| {
        aged(&binary, 8, now, binary_age);
        aged(&debug, 8, now, debug_age);
        aged(&extra, 8, now, extra_age);
        Stamp::take(now, &binary, Some(&debug), &signatures)
    };

    assert!(fresh(60, 60, 60).holds());
    // A file changed just before it was read may change again within the
    // same tick of the file clock.
    assert!(!fresh(1, 60, 60).holds());
    assert!(!fresh(60, 1, 60).holds());
    assert!(!fresh(60, 60, 1).holds());

    for changed in [&binary, &debug, &extra] {
        let stamp = fresh(60, 60, 60);
        aged(changed, 9, now, 60);
        assert!(!stamp.holds(), "{}", changed.display());
        let stamp = fresh(60, 60, 60);
        aged(changed, 8, now, 61);
        assert!(!stamp.holds(), "{}", changed.display());
    }

    let stamp = fresh(60, 60, 60);
    fs::remove_file(&debug).unwrap();
    assert!(!stamp.holds());
    let stamp = Stamp::take(now, &binary, Some(&debug), &signatures);
    assert!(stamp.holds());
    aged(&debug, 8, now, 60);
    assert!(!stamp.holds());
}

#[test]
fn sessions_open_a_settled_input_again_without_reading_it() {
    let directory = directory("reopen");
    let binary = directory.join("input.o");
    fs::copy(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/tail_calls.o"),
        &binary,
    )
    .unwrap();
    let options = OpenOptions {
        cache: Some(Location::Enabled(false)),
        ..OpenOptions::default()
    };
    let mut session = Session::default();
    let settled = std::time::SystemTime::now() - std::time::Duration::from_secs(60);
    fs::File::options()
        .write(true)
        .open(&binary)
        .unwrap()
        .set_times(fs::FileTimes::new().set_modified(settled))
        .unwrap();
    let opened = session.open_input(&binary, None, &options).unwrap();
    assert!(opened.stamp.lock().unwrap().holds());
    let first = opened.source_digest.clone();
    let modified = fs::metadata(&binary).unwrap().modified().unwrap();
    let mut bytes = fs::read(&binary).unwrap();
    bytes.push(0);
    fs::write(&binary, bytes).unwrap();
    fs::File::options()
        .write(true)
        .open(&binary)
        .unwrap()
        .set_times(fs::FileTimes::new().set_modified(modified))
        .unwrap();
    let second = session
        .open_input(&binary, None, &options)
        .unwrap()
        .source_digest
        .clone();
    assert_ne!(first, second);
}
