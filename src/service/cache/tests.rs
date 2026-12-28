use super::*;
use crate::loader::{RawArchitecture, RawOptions};
use crate::service::{Binary, OpenOptions, Session, SignatureOptions};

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
    let bytes = fs::read(binary).unwrap();
    let debug = crate::loader::debug_path(binary, &bytes);
    let source = dependency_digest(Sha256::digest(&bytes).into(), debug.as_deref(), signatures);
    let options = OpenOptions {
        signatures: signatures.clone(),
        ..options.clone()
    };
    Cache::new(
        &binary.into(),
        Some(&crate::project::path(binary)),
        None,
        || source,
        &options,
        project,
    )
    .unwrap()
}

fn reads(binary: &Path, options: &OpenOptions, signatures: &SignatureOptions) -> bool {
    let mut image = Image::from_code(crate::target::Isa::X86_64, 0, Vec::new());
    context(binary, options, signatures, None).restore_image(&mut image)
}

#[test]
fn a_request_that_adds_nothing_leaves_the_file_alone() {
    let directory = directory("unchanged");
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/tail_calls.o");
    let path = directory.join("cache");
    let options = OpenOptions {
        cache: Some(Location::Path(path.clone())),
        ..OpenOptions::default()
    };
    let request = || {
        let mut binary = Binary::open_with(&fixture, &options).unwrap();
        let addr = binary.find("tail_one").unwrap().addr;
        serde_json::to_value(binary.summary(addr, None).unwrap()).unwrap()
    };
    let first = request();
    fs::File::options()
        .write(true)
        .open(&path)
        .unwrap()
        .set_times(fs::FileTimes::new().set_modified(std::time::UNIX_EPOCH))
        .unwrap();
    assert_eq!(request(), first);
    let modified = fs::metadata(&path).unwrap().modified().unwrap();
    assert_eq!(modified, std::time::UNIX_EPOCH);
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
    drop(
        Binary::open_with(
            &binary,
            &OpenOptions {
                signatures: signatures.clone(),
                ..options.clone()
            },
        )
        .unwrap(),
    );
    assert!(reads(&binary, &options, &signatures));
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
        assert!(!reads(&binary, &changed, &signatures));
    }
    options.arch = Some(crate::loader::Architecture::Arm64);
    assert!(!reads(&binary, &options, &signatures));
    options.arch = None;
    signatures.defaults = true;
    assert!(!reads(&binary, &options, &signatures));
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
    let mut commented = project.clone();
    commented.annotations.push(
        serde_json::from_value(
            serde_json::json!({"target":{"kind":"comment","address":"0x7000"},"text":"entry"}),
        )
        .unwrap(),
    );
    assert_eq!(
        context(&binary, &options, &signatures, Some(&project)).key,
        context(&binary, &options, &signatures, Some(&commented)).key
    );
    let cache_path = directory.join("analysis.json");
    let original = fs::read(&cache_path).unwrap();
    let line = original.iter().position(|byte| *byte == b'\n').unwrap();
    let rejected = |change: &dyn Fn(&mut Header, &mut Vec<u8>)| {
        let mut header: Header = serde_json::from_slice(&original[..line]).unwrap();
        let mut parts = original[line + 1..].to_vec();
        change(&mut header, &mut parts);
        let mut bytes = serde_json::to_vec(&header).unwrap();
        bytes.push(b'\n');
        bytes.extend(parts);
        fs::write(&cache_path, bytes).unwrap();
        !reads(&binary, &options, &signatures)
    };
    assert!(!rejected(&|_, _| {}));
    assert!(rejected(
        &|header, _| header.build = "different build".to_owned()
    ));
    assert!(rejected(&|header, _| header.key = digest(b"different key")));
    assert!(rejected(&|_, parts| parts[1] ^= 1));
    assert!(rejected(&|header, parts| {
        *parts = b"{}".to_vec();
        header.sections = Default::default();
        header.sections[0] = Some(Section {
            checksum: digest(parts),
            length: 2,
        });
    }));
    fs::write(&cache_path, &original).unwrap();
    fs::write(&binary, [0x90, 0x90, 0x90, 0xc3]).unwrap();
    assert!(!reads(&binary, &options, &signatures));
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
        .open_with(&binary, &options)
        .unwrap()
        .image()
        .input_digest
        .get();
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
        .open_with(&binary, &options)
        .unwrap()
        .image()
        .input_digest
        .get();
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
    drop(Binary::open_with(&binary, &options).unwrap());
    assert!(reads(&binary, &options, &signatures));
    fs::write(&pdb, b"damaged").unwrap();
    assert!(!reads(&binary, &options, &signatures));
    fs::remove_file(&pdb).unwrap();
    assert!(!reads(&binary, &options, &signatures));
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
    let program = Program::new(Image::from_code(crate::target::Isa::X86_64, 0, Vec::new()));
    for path in [&binary, &project, &signature] {
        let options = OpenOptions {
            cache: Some(Location::Path(path.to_owned())),
            signatures: signatures.clone(),
            ..OpenOptions::default()
        };
        let cache = Cache::new(
            &binary.as_path().into(),
            Some(&project),
            None,
            || Some("digest".to_owned()),
            &options,
            None,
        );
        let mut cache = cache.unwrap();
        cache.write(&program, None, None, None);
        assert!(cache.into_warning().is_some());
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
    let mut binary = Binary::open_with(&binary_path, &options).unwrap();
    let navigation = serde_json::to_value(binary.navigation(None).unwrap()).unwrap();
    let address = binary.find("tail_one").unwrap().addr;
    let structures = serde_json::to_value(binary.sharing(None).unwrap().as_ref()).unwrap();
    let arguments = std::sync::Arc::new(crate::program::Arguments {
        read: Some(crate::types::Registers::from_low(u128::MAX)),
        ..crate::program::Arguments::leading(crate::types::Convention::SysV, 2, 3)
    });
    binary.program.facts().summaries.insert(
        address,
        crate::program::Summary {
            arguments: Some(arguments.clone()),
            clobbers: Some(crate::types::Registers::from_low(u128::MAX)),
            ..crate::program::Summary::default()
        },
    );
    drop(binary);
    let binary = Binary::open_with(&binary_path, &options).unwrap();
    assert_eq!(
        binary
            .program
            .facts()
            .summaries
            .get(address)
            .unwrap()
            .arguments,
        Some(arguments)
    );
    let mut cache = context(&binary_path, &options, &signatures, None);
    assert!(cache.read_header().is_some());
    assert_eq!(
        serde_json::to_value(cache.read_navigation().unwrap()).unwrap(),
        navigation
    );
    assert_eq!(
        serde_json::to_value(cache.read_structures().unwrap()).unwrap(),
        structures
    );
    // A shortened file loses what is saved last alone: an analysis, then the structures.
    let file = fs::OpenOptions::new()
        .write(true)
        .open(&cache.path)
        .unwrap();
    let analyses = cache.read_analyses().unwrap();
    let held = || -> Vec<u64> {
        let addresses = analyses.places.keys().copied();
        addresses
            .filter(|addr| analyses.load(*addr).is_some())
            .collect()
    };
    let all = held();
    assert!(all.contains(&address));
    file.set_len(file.metadata().unwrap().len() - 1).unwrap();
    assert_eq!(held().len(), all.len() - 1);
    assert!(cache.read_structures().is_some());
    let places = cache.placed[Part::Analyses as usize].as_ref().unwrap();
    file.set_len(places.offset - 1).unwrap();
    assert!(cache.read_analyses().is_none());
    assert!(cache.read_structures().is_none());
    assert!(cache.read_navigation().is_some());
}

#[test]
fn damage_under_a_right_checksum_changes_nothing() {
    let directory = directory("crafted");
    let binary_path = directory.join("input.o");
    fs::copy(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/tail_calls.o"),
        &binary_path,
    )
    .unwrap();
    let path = directory.join("cache.json");
    let options = OpenOptions {
        cache: Some(Location::Path(path.clone())),
        ..OpenOptions::default()
    };
    let request = || {
        let mut binary = Binary::open_with(&binary_path, &options).unwrap();
        let navigation = serde_json::to_value(binary.navigation(None).unwrap()).unwrap();
        binary.sharing(None).unwrap();
        let address = binary.find("tail_one").unwrap().addr;
        (navigation, binary.decompile(address, None).unwrap())
    };
    let expected = request();
    let original = fs::read(&path).unwrap();
    let line = original.iter().position(|byte| *byte == b'\n').unwrap();
    let longest = [vec![0xff; 9], vec![1]].concat();
    let nested = [
        br#"{"addresses":[],"shared":[{"name":"S1","ty":"#.to_vec(),
        br#"{"Pointer":"#.repeat(1 << 20),
    ]
    .concat();
    for (part, damaged) in [
        (Part::Image, b"[".repeat(1 << 20)),
        (Part::Facts, longest.clone()),
        (Part::Navigation, longest),
        (Part::Structures, nested),
        (Part::Analyses, vec![0xff; 9]),
    ] {
        let mut header: Header = serde_json::from_slice(&original[..line]).unwrap();
        let mut offset = line + 1;
        let mut contents: Vec<u8> = Vec::new();
        for (at, section) in header.sections.iter_mut().enumerate() {
            let section = section.as_mut().unwrap();
            let end = offset + section.length as usize;
            if at == part as usize {
                section.checksum = digest(&damaged);
                section.length = damaged.len() as u64;
                contents.extend(&damaged);
            } else {
                contents.extend(&original[offset..end]);
            }
            offset = end;
        }
        let mut bytes = serde_json::to_vec(&header).unwrap();
        bytes.push(b'\n');
        bytes.extend(contents);
        fs::write(&path, bytes).unwrap();
        assert_eq!(request(), expected, "part {}", part as usize);
    }
}

#[test]
fn values_nested_without_end_are_not_read() {
    let pointers = postcard::to_stdvec(&crate::types::CType::pointer_to(crate::types::CType::Void));
    let extensions = postcard::to_stdvec(&crate::ir::Expr::SignExtend {
        value: Box::new(crate::ir::Expr::Reg { index: 0, width: 8 }),
        width: 4,
    });
    let nested = |bytes: Vec<u8>| vec![bytes[0]; 1 << 20];
    assert!(postcard::from_bytes::<crate::types::CType>(&nested(pointers.unwrap())).is_err());
    assert!(postcard::from_bytes::<crate::ir::Expr>(&nested(extensions.unwrap())).is_err());
}

#[test]
fn analyses_are_kept_when_the_file_is_written_again() {
    let directory = directory("analyses");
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
    let kept = || {
        let signatures = SignatureOptions::default();
        let mut cache = context(&binary_path, &options, &signatures, None);
        assert!(cache.read_header().is_some());
        let navigation = cache.read_navigation().is_some();
        let analyses = cache.read_analyses().unwrap();
        let addresses = analyses.places.keys();
        let printed: Vec<_> = addresses
            .map(|addr| (*addr, format!("{:?}", analyses.load(*addr).unwrap())))
            .collect();
        (navigation, printed)
    };
    let mut binary = Binary::open_with(&binary_path, &options).unwrap();
    let functions: Vec<u64> = binary.functions().iter().map(|f| f.addr).collect();
    let expected: Vec<String> = (binary.decompile_many(&functions, None).unwrap().iter())
        .map(|unit| unit.as_ref().unwrap().code())
        .collect();
    drop(binary);
    let (navigation, analyses) = kept();
    assert!(!navigation);
    let program = Binary::open_with(&binary_path, &OpenOptions::default()).unwrap();
    for (addr, printed) in &analyses {
        let function = program.function(*addr).unwrap();
        let made = crate::analysis::analyze(&program.program, function, None).unwrap();
        assert_eq!(format!("{made:?}"), *printed, "{addr:x}");
    }
    let mut binary = Binary::open_with(&binary_path, &options).unwrap();
    binary.navigation(None).unwrap();
    for (addr, expected) in functions.iter().zip(&expected) {
        assert_eq!(binary.decompile(*addr, None).unwrap(), *expected);
    }
    drop(binary);
    assert_eq!(kept(), (true, analyses));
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
    let binary = Binary::open_with(&binary_path, &options).unwrap();
    let address = binary.find("tail_one").unwrap().addr;
    binary
        .program
        .facts()
        .further_results
        .extend([(address, 1), (address + 1, 3)]);
    let call = crate::program::Undecided {
        known: 1,
        handed: vec![6, 2],
        float: true,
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
    let binary = Binary::open_with(&binary_path, &options).unwrap();
    let kept = &binary.program.facts().further_results;
    assert_eq!(kept.get(address), Some(1));
    assert_eq!(kept.get(address + 1), Some(3));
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
    let open = || Binary::open_with(&object, &options).unwrap();
    let print = |binary: &mut Binary| {
        let address = binary.find("two").unwrap().addr;
        binary.decompile(address, None).unwrap()
    };
    let mut binary = open();
    let import = binary.find("out").unwrap().addr;
    let first = print(&mut binary);
    drop(binary);

    let mut binary = open();
    let shown = binary.program.facts().import_arguments.get().unwrap();
    let taken = shown.shown[&import].arguments.as_ref().unwrap();
    assert_eq!(taken.values.len(), 3);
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
    assert!(binary.program.facts().import_arguments.get().is_some());
    assert!(
        !binary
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
fn cached_signature_matches_equal_those_of_the_initial_load() {
    let directory = directory("signature-matches");
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/cpp_virtual_x64_stripped.elf");
    let location = directory.join("matches.json");
    let _ = fs::remove_file(&location);
    let options = OpenOptions {
        cache: Some(Location::Path(location)),
        ..OpenOptions::default()
    };
    let functions = || {
        let binary = Binary::open_with(&path, &options).unwrap();
        serde_json::to_value(&binary.program.image().functions).unwrap()
    };
    assert_eq!(functions(), functions());
}

fn aged(path: &Path, contents: &[u8], now: std::time::SystemTime, age: u64) {
    fs::write(path, contents).unwrap();
    fs::File::options()
        .write(true)
        .open(path)
        .unwrap()
        .set_times(fs::FileTimes::new().set_modified(now - std::time::Duration::from_secs(age)))
        .unwrap();
}

#[test]
fn a_change_shows_in_the_size_the_time_or_the_contents() {
    let directory = directory("sources");
    let paths = ["input", "input.debug", "extra.json"].map(|name| directory.join(name));
    let now = std::time::SystemTime::now();
    let taken = |age| {
        let mut sources = Sources::default();
        for path in &paths {
            aged(path, b"contents", now, age);
            sources.add(path);
        }
        sources
    };
    for changed in &paths {
        let mut settled = taken(60);
        assert!(settled.unchanged());
        aged(changed, b"different", now, 60);
        assert!(!settled.unchanged(), "{}", changed.display());
        let mut settled = taken(60);
        aged(changed, b"contents", now, 61);
        assert!(!settled.unchanged(), "{}", changed.display());
        // A file changed just before it was read may change again within the same tick of
        // the file clock.
        let mut fresh = taken(0);
        assert!(fresh.unchanged());
        aged(changed, b"CONTENTS", now, 0);
        assert!(!fresh.unchanged(), "{}", changed.display());
        let mut fresh = taken(0);
        aged(changed, b"contents", now, 60);
        assert!(fresh.unchanged(), "{}", changed.display());
        fs::remove_file(changed).unwrap();
        assert!(!fresh.unchanged(), "{}", changed.display());
        let mut missing = Sources::default();
        missing.add(changed);
        assert!(missing.unchanged());
        aged(changed, b"contents", now, 60);
        assert!(!missing.unchanged());
    }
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
    let opened = session.open_with(&binary, &options).unwrap();
    assert!(opened.sources.unchanged());
    let first = opened.image().input_digest.get();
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
        .open_with(&binary, &options)
        .unwrap()
        .image()
        .input_digest
        .get();
    assert_ne!(first, second);
}

#[test]
fn a_session_keeps_the_analysis_where_the_options_name_no_other_place() {
    let directory = directory("session-default");
    let input = directory.join("input.o");
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/tail_calls.o");
    fs::copy(fixture, &input).unwrap();
    let beside = directory.join("input.o.vlk-cache");
    let _ = fs::remove_file(&beside);
    let elsewhere = directory.join("elsewhere");
    let _ = fs::remove_file(&elsewhere);

    let mut session = Session::default();
    session.open(&input).unwrap();
    drop(session);
    assert!(!beside.exists(), "the library was asked for no cache");

    let mut session = Session::with_cache(Location::Path(elsewhere.clone()));
    let off = OpenOptions {
        cache: Some(Location::Enabled(false)),
        ..OpenOptions::default()
    };
    session.open_with(&input, &off).unwrap();
    drop(session);
    assert!(!elsewhere.exists(), "the options come before the session");

    let mut session = Session::with_cache(Location::Path(elsewhere.clone()));
    session.open(&input).unwrap();
    drop(session);
    assert!(elsewhere.exists() && !beside.exists());
}
