//! What the command line does for the people who type it: help and errors,
//! text output, and the files it writes. What it prints for programs is
//! compared with the scripts in interfaces.rs.

use crate::common;

use std::process::{Output, Stdio};

use common::command_line;

fn run(arguments: &[&str]) -> Output {
    command_line()
        .current_dir(common::fixtures_dir())
        .args(arguments)
        .output()
        .expect("the command line runs")
}

fn text(arguments: &[&str]) -> String {
    let output = run(arguments);
    assert!(output.status.success(), "{arguments:?}: {output:?}");
    String::from_utf8(output.stdout).expect("UTF-8")
}

#[test]
fn no_arguments_print_the_help_and_a_wrong_one_an_error() {
    let help = text(&["--help"]);
    let bare = run(&[]);
    assert_eq!(bare.status.code(), Some(2));
    assert_eq!(String::from_utf8_lossy(&bare.stdout), help);
    assert!(bare.stderr.is_empty(), "{bare:?}");
    let wrong = run(&["--unknown"]);
    assert_eq!(wrong.status.code(), Some(2));
    assert!(wrong.stdout.is_empty(), "{wrong:?}");
    let error = String::from_utf8_lossy(&wrong.stderr);
    assert!(error.starts_with("error:"), "{error}");
    assert!(
        error.contains("Usage:") && error.contains("--help"),
        "{error}"
    );
}

#[test]
fn an_option_of_another_operation_is_refused() {
    let file = common::fixtures_dir().join("arm64.o");
    let file = file.to_str().expect("a path in UTF-8");
    for (arguments, expected) in [
        (
            &["-d", file, "sum3", "--count", "2"][..],
            "'--count <COUNT>' is only for --read-memory",
        ),
        (
            &["-c", file, "sum3", "--addresses"],
            "'--addresses' is only for --decompile",
        ),
        (
            &["--callers", file, "sum3", "--from"],
            "'--from' is only for --xrefs",
        ),
        (
            &["-f", file, "sum3"],
            "'[FUNCTION]' is only for --compare, --annotate",
        ),
    ] {
        let output = run(arguments);
        let error = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(2), "{error}");
        assert!(error.contains(expected), "{error}");
    }
}

#[test]
fn a_failed_analysis_says_why_and_fails() {
    for (arguments, reason) in [
        (["--decompile", "arm64.o", "sum33"], "sum3"),
        (["--search", "arm64.o", "xx"], "memory query:"),
        (["--card", "no_such_file", "main"], "no_such_file"),
    ] {
        let output = run(&arguments);
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert!(output.stdout.is_empty(), "{output:?}");
        let error = String::from_utf8_lossy(&output.stderr);
        assert!(
            error.starts_with("error:") && error.contains(reason),
            "{error}"
        );
    }
}

/// A reader that closes the pipe early, as `head` does, is no error.
#[test]
fn a_closed_pipe_ends_the_output_quietly() {
    let mut child = command_line()
        .arg("--functions")
        .arg(common::fixtures_dir().join("go_probe"))
        .args(["--limit", "100000"])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("the command line runs");
    drop(child.stdout.take());
    let output = child.wait_with_output().expect("the command line ends");
    assert!(
        output.status.success() && output.stderr.is_empty(),
        "{output:?}"
    );
}

#[test]
fn lists_have_a_line_for_each_entry() {
    let functions = text(&["--functions", "arm64.o"]);
    let mut lines = functions.lines();
    let summary = lines.next().expect("a summary");
    assert!(
        summary.contains("arch: aarch64") && summary.contains("functions: 4"),
        "{summary}"
    );
    let names: Vec<&str> = lines
        .skip(1)
        .filter_map(|line| line.split_whitespace().nth(2))
        .collect();
    assert_eq!(names, ["sum3", "helper", "pair_sum", "sum_arr"]);
    let sections = text(&["--sections", "arm64.o"]);
    let code = sections
        .lines()
        .find(|line| line.starts_with(".text"))
        .expect("the code");
    assert!(code.ends_with('x') && code.contains("232"), "{code}");
}

#[test]
fn a_list_gives_long_names_whole() {
    let path = common::fixtures_dir().join("go_probe");
    let binary = vlk::service::Binary::open(&path).expect("the program");
    let functions = binary.functions();
    let limit = functions.len().to_string();
    let listed = text(&["--functions", "go_probe", "--limit", &limit]);
    let names = functions
        .iter()
        .filter_map(|function| function.name.as_deref());
    let long: Vec<&str> = names.filter(|name| name.len() > 26).collect();
    assert!(!long.is_empty());
    for name in long {
        assert!(listed.contains(name), "{name}");
    }
}

/// The comments of a listing stand in one column.
#[test]
fn a_listing_aligns_its_comments() {
    let listing = text(&["--disasm", "go_probe", "main.main", "--limit", "40"]);
    let columns: Vec<usize> = listing
        .lines()
        .filter_map(|line| line.find(" ; "))
        .collect();
    assert!(columns.len() > 1, "{listing}");
    assert!(
        columns.iter().all(|column| *column == columns[0]),
        "{listing}"
    );
}

/// A function of three instructions tells too little: it confirms a callee,
/// and gives no name of its own.
#[test]
fn a_signature_database_is_written_and_names_functions() {
    let scratch = common::scratch("signature-database");
    let database = scratch.join("signatures.json");
    let database = database.to_str().expect("UTF-8");
    let built = run(&["--build-signatures", "arm64.o", "--output", database]);
    assert!(built.status.success(), "{built:?}");
    let written = std::fs::read_to_string(database).expect("the database");
    assert!(written.contains("\"helper\"") && written.contains("\"sum3\""));
    let identified = text(&["--identify", "alt.o", "--signatures", database]);
    assert!(
        identified.contains("identified 1 of 2") && identified.contains("helper"),
        "{identified}"
    );
    assert!(!identified.contains("sum3"), "{identified}");
    let printed = text(&[
        "--decompile",
        "alt.o",
        "alt_helper",
        "--signatures",
        database,
    ]);
    assert!(printed.contains("identified: helper"), "{printed}");
    let card = text(&["--card", "alt.o", "alt_helper", "--signatures", database]);
    assert!(card.contains("\"identified\": \"helper\""), "{card}");
}

#[test]
fn the_topics_of_the_script_api_are_the_ones_the_server_names() {
    let tools = common::mcp(&[serde_json::json!(
        {"jsonrpc": "2.0", "id": 1, "method": "tools/list"}
    )]);
    let topics: Vec<&str> = tools[0]["result"]["tools"]
        .as_array()
        .expect("the tools")
        .iter()
        .find(|tool| tool["name"] == "vlk_read_api")
        .expect("the documentation tool")["inputSchema"]["properties"]["topic"]["enum"]
        .as_array()
        .expect("the topics")
        .iter()
        .map(|topic| topic.as_str().expect("a name"))
        .collect();
    assert_eq!(text(&["--api-docs"]).lines().collect::<Vec<_>>(), topics);
    let requests: Vec<_> = topics
        .iter()
        .enumerate()
        .map(|(id, topic)| {
            common::tool_call(id, "vlk_read_api", &serde_json::json!({"topic": topic}))
        })
        .collect();
    for (topic, answer) in topics.iter().zip(common::mcp(&requests)) {
        assert_eq!(text(&["--api-docs", topic]), common::tool_text(&answer));
    }
    assert!(!run(&["--api-docs", "unknown"]).status.success());
}

/// The program is installed without the repository.
#[test]
fn messages_name_no_file_of_the_repository() {
    for arguments in [
        &["--help"][..],
        &["--api-docs", "unknown"],
        &["--emulate"],
        &["--api-docs", "--save-unpacked", "output"],
    ] {
        let output = run(arguments);
        assert_eq!(output.status.success(), arguments == ["--help"]);
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(!text.contains("docs/") && !text.contains(".md"), "{text}");
    }
}
