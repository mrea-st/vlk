//! Static libraries and ZIP files: one member is analyzed as if it were the input.

use crate::common;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::{Value, json};
use vlk::service::{Binary, OpenOptions};

fn library(path: &Path, members: &[(&str, PathBuf)]) {
    let mut bytes = b"!<arch>\n".to_vec();
    for (name, source) in members {
        let data = fs::read(source).expect("member file");
        let header = format!(
            "{:<16}{:<12}{:<6}{:<6}{:<8}{:<10}`\n",
            format!("{name}/"),
            0,
            0,
            0,
            644,
            data.len()
        );
        bytes.extend_from_slice(header.as_bytes());
        bytes.extend_from_slice(&data);
        if data.len() % 2 == 1 {
            bytes.push(b'\n');
        }
    }
    fs::write(path, bytes).expect("library file");
}

fn member(name: &str) -> OpenOptions {
    OpenOptions {
        member: Some(name.to_owned()),
        cache: Some(vlk::service::CacheLocation::Enabled(false)),
        ..OpenOptions::default()
    }
}

#[test]
fn a_member_decompiles_as_the_object_itself() {
    let directory = common::scratch("member");
    let archive = directory.join("libtail.a");
    let object = common::fixtures_dir().join("tail_calls.o");
    let other = common::fixtures_dir().join("com_x86_64.dll");
    library(
        &archive,
        &[("tail_calls.o", object.clone()), ("com.o", other)],
    );

    let mut alone = Binary::open(&object).unwrap();
    let mut taken = Binary::open_with(&archive, &member("tail_calls.o")).unwrap();
    let container = taken.image().container.clone().unwrap();
    assert_eq!(container.member, "tail_calls.o");
    assert_eq!(container.members, ["tail_calls.o", "com.o"]);
    let address = alone.find("tail_one").unwrap().addr;
    assert_eq!(taken.find("tail_one").unwrap().addr, address);
    assert_eq!(
        taken.decompile(address, None).unwrap(),
        alone.decompile(address, None).unwrap()
    );

    let error = Binary::open_with(&archive, &OpenOptions::default())
        .err()
        .unwrap()
        .to_string();
    assert!(
        error.contains("--member") && error.contains("tail_calls.o, com.o"),
        "{error}"
    );
}

#[test]
fn members_keep_separate_project_files() {
    let directory = common::scratch("projects");
    let archive = directory.join("libtail.a");
    let object = common::fixtures_dir().join("tail_calls.o");
    library(
        &archive,
        &[("tail_calls.o", object.clone()), ("again.o", object)],
    );
    let output = |member: &str, operation: &str, arguments: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_vlk"))
            .arg(operation)
            .arg(&archive)
            .args(arguments)
            .args(["--member", member, "--cache", "off"])
            .output()
            .unwrap()
    };
    let comment = r#"{"target":{"kind":"comment","address":"0x0"},"text":"first_member"}"#;
    let set = output("tail_calls.o", "--annotate", &[comment]);
    assert!(
        set.status.success(),
        "{}",
        String::from_utf8_lossy(&set.stderr)
    );
    assert!(
        vlk::project::member_path(&archive.canonicalize().unwrap(), Some("tail_calls.o"), None)
            .is_file()
    );
    assert!(!vlk::project::path(&archive.canonicalize().unwrap()).exists());
    let listed = output("again.o", "--annotations", &[]);
    let first = output("tail_calls.o", "--annotations", &[]);
    assert!(String::from_utf8_lossy(&first.stdout).contains("first_member"));
    assert!(
        listed.status.success(),
        "{}",
        String::from_utf8_lossy(&listed.stderr)
    );
    assert!(!String::from_utf8_lossy(&listed.stdout).contains("first_member"));
}

#[test]
fn analysis_tools_select_a_member_and_report_missing_arguments() {
    let directory = common::scratch("tools");
    let archive = directory.join("libtail.a");
    let fixture = |name: &str| common::fixtures_dir().join(name);
    let members = [
        ("tail_calls.o", fixture("tail_calls.o")),
        ("com.o", fixture("com_x86_64.dll")),
    ];
    library(&archive, &members);
    let calls = [
        (
            "vlk_emulate",
            json!({"path": archive, "member": "tail_calls.o", "start": "tail_one", "options": {"stepLimit": 1000}}),
        ),
        ("vlk_emulate", json!({"path": archive, "start": "tail_one"})),
        ("vlk_emulate", json!({"start": "tail_one"})),
        (
            "vlk_explore",
            json!({"path": archive, "member": "tail_calls.o"}),
        ),
    ];
    let input: String = calls
        .iter()
        .map(|(name, arguments)| {
            let request = json!({"jsonrpc": "2.0", "id": 1, "method": "tools/call",
                "params": {"name": name, "arguments": arguments}});
            format!("{request}\n")
        })
        .collect();
    let requests = archive.with_extension("jsonl");
    fs::write(&requests, input).expect("the requests");
    let output = Command::new(env!("CARGO_BIN_EXE_vlk"))
        .arg("--mcp")
        .stdin(fs::File::open(&requests).expect("the requests"))
        .output()
        .expect("the MCP server runs");
    let failed: Vec<bool> = String::from_utf8(output.stdout)
        .expect("UTF-8 responses")
        .lines()
        .map(|line| serde_json::from_str::<Value>(line).expect("a response"))
        .map(|response| response["result"]["isError"] == true)
        .collect();
    assert_eq!(failed, [false, true, true, true]);
}
