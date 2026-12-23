//! A saved analysis gives the results that analysing again does.

use crate::common;

use std::fs;
use std::path::Path;
use std::process::Stdio;

use serde_json::{Value, json};
use vlk::service::OpenOptions;
use vlk::service::{Binary, CacheLocation};

fn options(path: &Path) -> OpenOptions {
    OpenOptions {
        cache: Some(CacheLocation::Path(path.to_owned())),
        ..OpenOptions::default()
    }
}

fn list_functions_cli(path: &Path, cache: &str) -> std::process::Output {
    common::command_line()
        .args(["--cache", cache, "--functions", "--json"])
        .arg(path)
        .output()
        .expect("running vlk")
}

#[test]
fn c_and_navigation_match_uncached_results_on_every_architecture() {
    let directory = common::scratch("cache-architectures");
    for (name, fixture) in [
        ("x86_64", "../raw_fixtures/l0_arith_x64.nodebug.o"),
        ("i386", "metrics/l0_arith.i386.O2.stripped.elf"),
        ("aarch64", "../raw_fixtures/l0_arith_a64.nodebug.o"),
        ("arm32", "../raw_fixtures/l0_arith.arm.O2.nodebug.elf"),
        ("thumb", "../raw_fixtures/l0_arith.thumb.O2.nodebug.elf"),
    ] {
        let path = common::fixtures_dir().join(fixture);
        let cache = directory.join(format!("{name}.json"));
        let mut uncached = Binary::open_with(
            &path,
            &OpenOptions {
                cache: Some(CacheLocation::Enabled(false)),
                ..OpenOptions::default()
            },
        )
        .unwrap();
        let address = uncached.find("add3").unwrap().addr;
        let expected = uncached.decompile(address, None).unwrap();
        let functions = serde_json::to_value(uncached.functions()).unwrap();
        let navigation = serde_json::to_value(uncached.navigation(None).unwrap()).unwrap();
        for _ in 0..2 {
            let mut binary = Binary::open_with(&path, &options(&cache)).unwrap();
            assert_eq!(
                serde_json::to_value(binary.functions()).unwrap(),
                functions,
                "{name}"
            );
            assert_eq!(binary.decompile(address, None).unwrap(), expected, "{name}");
            assert_eq!(
                serde_json::to_value(binary.navigation(None).unwrap()).unwrap(),
                navigation,
                "{name}"
            );
        }
        let bytes = fs::read(&cache).unwrap();
        let header: Value =
            serde_json::from_slice(bytes.split(|byte| *byte == b'\n').next().unwrap()).unwrap();
        let sections = header["sections"].as_array().unwrap();
        assert_eq!(sections.len(), 4, "{name}");
        for section in sections {
            assert!(section["checksum"].is_string(), "{name}: {header}");
        }
    }
}

/// What loading reads from Go's function table must survive a saved
/// analysis: every function prints the same from a cache as without one.
#[test]
fn go_functions_print_the_same_from_a_saved_analysis() {
    let directory = common::scratch("cache-go");
    let path = common::fixtures_dir().join("go_probe");
    let cache = directory.join("analysis.json");
    let mut uncached = Binary::open_with(
        &path,
        &OpenOptions {
            cache: Some(CacheLocation::Enabled(false)),
            ..OpenOptions::default()
        },
    )
    .unwrap();
    let addresses: Vec<u64> = uncached
        .functions()
        .iter()
        .map(|function| function.addr)
        .collect();
    let print = |binary: &mut Binary| -> Vec<String> {
        binary
            .decompile_many(&addresses, None)
            .unwrap()
            .into_iter()
            .map(|result| result.map_or_else(|error| error.to_string(), |unit| unit.code()))
            .collect()
    };
    let expected = print(&mut uncached);
    // Opening saves the functions before anything is analysed, so the
    // opens after it analyse from what the cache alone restores.
    drop(Binary::open_with(&path, &options(&cache)).unwrap());
    for round in ["read before any analysis", "read after it"] {
        let mut binary = Binary::open_with(&path, &options(&cache)).unwrap();
        let printed = print(&mut binary);
        for ((address, expected), printed) in addresses.iter().zip(&expected).zip(&printed) {
            assert_eq!(printed, expected, "0x{address:x} with the cache {round}");
        }
    }
}

#[test]
fn the_command_line_handles_damage_parallel_writers_and_disabled_cache() {
    let directory = common::scratch("cache-cli");
    let binary = directory.join("input.o");
    fs::copy(common::fixtures_dir().join("tail_calls.o"), &binary).unwrap();
    let path = directory.join("analysis.json");
    let path_text = path.to_str().unwrap();
    let expected = list_functions_cli(&binary, "off");
    assert!(expected.status.success(), "{expected:?}");
    assert!(list_functions_cli(&binary, path_text).status.success());
    let saved = fs::read(&path).unwrap();
    let header = saved.iter().position(|byte| *byte == b'\n').unwrap();
    let mut changed = saved.clone();
    changed[header + 1] ^= 1;
    let mut other_build = saved.clone();
    other_build[b"{\"build\":\"".len()] = b'-';
    let earlier = b"{\"format\":3,\"version\":\"0.3.0\",\"build\":\"\",\"key\":\"\"}";
    let damaged: [&[u8]; 6] = [
        b"",
        &saved[..header - 1],
        &saved[..saved.len() - 1],
        &changed,
        &other_build,
        earlier,
    ];
    for bytes in damaged {
        fs::write(&path, bytes).unwrap();
        let result = list_functions_cli(&binary, path_text);
        assert!(result.status.success(), "{result:?}");
        assert_eq!(result.stdout, expected.stdout);
        assert!(result.stderr.is_empty(), "{result:?}");
        assert_ne!(fs::read(&path).unwrap(), bytes);
    }
    let mut children = Vec::new();
    fs::remove_file(&path).unwrap();
    for _ in 0..6 {
        children.push(
            common::command_line()
                .args(["--cache", path_text, "--functions", "--json"])
                .arg(&binary)
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap(),
        );
    }
    for child in children {
        let result = child.wait_with_output().unwrap();
        assert!(result.status.success(), "{result:?}");
        assert_eq!(result.stdout, expected.stdout);
        assert!(result.stderr.is_empty(), "{result:?}");
    }
    assert_eq!(
        list_functions_cli(&binary, path_text).stdout,
        expected.stdout
    );
    assert!(fs::read_dir(&*directory).unwrap().all(|entry| {
        !entry
            .unwrap()
            .file_name()
            .to_string_lossy()
            .ends_with(".tmp")
    }));
    let disabled = directory.join("disabled.json");
    let result = common::command_line()
        .env("VLK_CACHE", &disabled)
        .args(["--cache", "off", "--functions", "--json"])
        .arg(&binary)
        .output()
        .unwrap();
    assert!(result.status.success());
    assert!(!disabled.exists());
    let result = common::command_line()
        .env("VLK_CACHE", &disabled)
        .args(["--functions", "--json"])
        .arg(&binary)
        .output()
        .unwrap();
    assert!(result.status.success());
    assert!(disabled.exists());
    assert_eq!(result.stdout, expected.stdout);
    let default_path = binary.with_file_name("input.o.vlk-cache");
    let _ = fs::remove_file(&default_path);
    assert!(list_functions_cli(&binary, "off").status.success());
    assert!(!default_path.exists());
    let result = common::command_line()
        .env_remove("VLK_CACHE")
        .arg("--functions")
        .arg(&binary)
        .output()
        .unwrap();
    assert!(result.status.success());
    assert!(default_path.exists());
}

#[test]
fn a_file_that_is_no_saved_analysis_is_not_overwritten() {
    let directory = common::scratch("cache-other-file");
    let binary = common::fixtures_dir().join("tail_calls.o");
    let path = directory.join("notes.json");
    for bytes in [b"notes".as_slice(), b"null", b"{\"build\":\"release\"}"] {
        fs::write(&path, bytes).unwrap();
        let result = list_functions_cli(&binary, path.to_str().unwrap());
        assert!(!result.status.success(), "{result:?}");
        let diagnostic = String::from_utf8_lossy(&result.stderr);
        assert!(diagnostic.contains("notes.json"), "{diagnostic}");
        assert_eq!(fs::read(&path).unwrap(), bytes);
    }
}

#[test]
fn unwritable_destination_warns_once_and_preserves_output() {
    let directory = common::scratch("cache-permissions");
    let path = common::fixtures_dir().join("tail_calls.o");
    // A file in place of the parent directory stops every user, root included.
    let parent = directory.join("not-a-directory");
    fs::write(&parent, b"").unwrap();
    let result = list_functions_cli(&path, parent.join("cache.json").to_str().unwrap());
    assert!(result.status.success(), "{result:?}");
    assert_eq!(result.stdout, list_functions_cli(&path, "off").stdout);
    let diagnostic = String::from_utf8(result.stderr).unwrap();
    assert_eq!(
        diagnostic.matches("analysis cache: cannot save").count(),
        1,
        "{diagnostic}"
    );
}

#[test]
fn a_script_chooses_its_cache() {
    let directory = common::scratch("cache-script");
    let path = common::fixtures_dir().join("tail_calls.o");
    let cache = directory.join("script.json");
    let run = |cache: Value| {
        common::script(&format!(
            "vlk.open({path:?}, {{cache: {cache}}}).getFunction('tail_one').decompile()"
        ))
    };
    let printed = run(json!(cache));
    assert!(cache.exists());
    fs::remove_file(&cache).unwrap();
    let query = directory.join("query.js");
    fs::write(
        &query,
        format!("vlk.open({path:?}, {{cache: false}}).getFunction('tail_one').decompile()"),
    )
    .unwrap();
    let disabled = common::command_line()
        .env("VLK_CACHE", &cache)
        .arg("--run")
        .arg(&query)
        .output()
        .unwrap();
    assert!(disabled.status.success(), "{disabled:?}");
    assert_eq!(
        String::from_utf8_lossy(&disabled.stdout).trim(),
        printed.trim()
    );
    assert!(!cache.exists());
}

#[test]
fn cached_metadata_preserves_entries_classes_and_exception_information() {
    let directory = common::scratch("cache-formats");
    for fixture in [
        "arm64_macho.o",
        "pe64.exe",
        "cpp/rtti.stripped.dylib",
        "cpp/rtti.stripped.dll",
        "cpp/rtti.stripped.elf",
        "seh_cpp.O2.dll",
    ] {
        let path = common::fixtures_dir().join(fixture);
        let cache = directory.join(fixture.replace('/', "-"));
        let baseline = Binary::open_with(
            &path,
            &OpenOptions {
                cache: Some(CacheLocation::Enabled(false)),
                ..OpenOptions::default()
            },
        )
        .unwrap();
        let expected = json!({"entry":baseline.image().entry,"functions":baseline.functions(),"classes":baseline.image().classes()});
        for _ in 0..2 {
            let cached = Binary::open_with(&path, &options(&cache)).unwrap();
            assert_eq!(
                json!({"entry":cached.image().entry,"functions":cached.functions(),"classes":cached.image().classes()}),
                expected,
                "{fixture}"
            );
        }
    }
}

#[test]
fn project_changes_rebuild_function_lists_and_reference_names() {
    use sha2::{Digest, Sha256};
    let directory = common::scratch("cache-annotations");
    let path = directory.join("input.o");
    fs::copy(common::fixtures_dir().join("tail_calls.o"), &path).unwrap();
    let project_path = directory.join("project.json");
    let cache_path = directory.join("analysis.cache");
    let cached = options(&cache_path);
    let disabled = OpenOptions {
        cache: Some(CacheLocation::Enabled(false)),
        ..OpenOptions::default()
    };
    let mut binary = Binary::open_with(
        &path,
        &OpenOptions {
            project: Some(project_path.clone()),
            ..cached.clone()
        },
    )
    .unwrap();
    let address = binary.find("tail_one").unwrap().addr;
    binary.navigation(None).unwrap();
    drop(binary);
    let hash = Sha256::digest(fs::read(&path).unwrap())
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect::<String>();
    for annotation in [
        json!({"target":{"kind":"function","address":format!("0x{address:x}")},"name":"renamed_function"}),
        json!({"target":{"kind":"classification","address":format!("0x{address:x}")},"text":"data"}),
    ] {
        fs::write(
            &project_path,
            serde_json::to_vec(
                &json!({"version":1,"binary_sha256":hash,"annotations":[annotation]}),
            )
            .unwrap(),
        )
        .unwrap();
        let mut baseline = Binary::open_with(
            &path,
            &OpenOptions {
                project: Some(project_path.clone()),
                ..disabled.clone()
            },
        )
        .unwrap();
        let functions = serde_json::to_value(baseline.functions()).unwrap();
        let xrefs = serde_json::to_value(baseline.navigation(None).unwrap()).unwrap();
        for _ in 0..2 {
            let mut binary = Binary::open_with(
                &path,
                &OpenOptions {
                    project: Some(project_path.clone()),
                    ..cached.clone()
                },
            )
            .unwrap();
            assert_eq!(serde_json::to_value(binary.functions()).unwrap(), functions);
            assert_eq!(
                serde_json::to_value(binary.navigation(None).unwrap()).unwrap(),
                xrefs
            );
        }
    }
}

#[test]
fn mcp_tools_forward_explicit_cache_selection() {
    let directory = common::scratch("cache-tools");
    let path = common::fixtures_dir().join("tail_calls.o");
    let caches = ["classes", "emulate"].map(|name| directory.join(name));
    for answer in common::mcp(&[
        common::tool_call(0, "vlk_classes", &json!({"path": path, "cache": caches[0]})),
        common::tool_call(
            1,
            "vlk_emulate",
            &json!({"path": path, "cache": caches[1], "start": "tail_one",
                "options": {"arguments": [5]}}),
        ),
    ]) {
        assert_eq!(answer["result"]["isError"], false, "{answer}");
    }
    assert!(caches.iter().all(|cache| cache.exists()));
}
