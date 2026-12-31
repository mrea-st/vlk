use crate::common;

use std::io::Write as _;
use std::process::Stdio;

use common::{mcp, tool_call, tool_text};
use serde_json::{Value, json};

fn script(id: usize, code: &str) -> Value {
    tool_call(id, "vlk_run_script", &json!({"code": code}))
}

/// JSON-RPC 2.0, sections 4.1 and 5.1: a notification gets no response,
/// and an error response echoes the id, or is null when none was read.
#[test]
fn protocol_errors_have_their_json_rpc_codes_and_notifications_no_reply() {
    let requests = [
        "{\"jsonrpc\":\"2.0\",\"id\":",
        r#"{"jsonrpc":"2.0","method":"notifications/initialized"}"#,
        r#"{"jsonrpc":"2.0","id":1,"method":"no/such/method"}"#,
        r#"{"jsonrpc":"2.0","id":"two"}"#,
        r#"{"jsonrpc":"2.0","id":3,"method":"ping"}"#,
    ];
    let mut server = common::command_line()
        .arg("--mcp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("the MCP server starts");
    let mut input = server.stdin.take().expect("piped input");
    input
        .write_all(b"\xff\n")
        .expect("a line that is not UTF-8 is written");
    writeln!(input, "{}", requests.join("\n")).expect("the requests are written");
    drop(input);
    let output = server.wait_with_output().expect("the MCP server exits");
    assert!(
        output.status.success() && output.stderr.is_empty(),
        "{output:?}"
    );
    let responses: Vec<Value> = String::from_utf8(output.stdout)
        .expect("UTF-8 responses")
        .lines()
        .map(|line| serde_json::from_str(line).expect("a JSON-RPC response"))
        .collect();
    let expected = [
        (Value::Null, Some(-32700)),
        (Value::Null, Some(-32700)),
        (json!(1), Some(-32601)),
        (json!("two"), Some(-32600)),
        (json!(3), None),
    ];
    assert_eq!(responses.len(), expected.len(), "{responses:?}");
    for (response, (id, code)) in responses.iter().zip(expected) {
        assert_eq!(response["jsonrpc"], "2.0", "{response}");
        assert_eq!(response["id"], id, "{response}");
        match code {
            Some(code) => assert_eq!(response["error"]["code"], code, "{response}"),
            None => assert_eq!(response["result"], json!({}), "{response}"),
        }
    }
}

#[test]
fn a_line_that_is_not_utf_8_is_a_parse_error_and_the_next_is_answered() {
    let ping = br#"{"jsonrpc":"2.0","id":1,"method":"ping"}"#;
    let responses = common::mcp_lines(&[&[0xff][..], ping]);
    assert_eq!(responses.len(), 2, "{responses:?}");
    assert_eq!(responses[0]["error"]["code"], -32700);
    assert_eq!(responses[0]["id"], Value::Null);
    assert_eq!(responses[1]["id"], 1);
    assert_eq!(responses[1]["result"], json!({}));
}

/// JSON-RPC 2.0, section 6: a batch is answered by one array, without its notifications.
#[test]
fn a_batch_and_a_message_of_no_form_are_answered() {
    let responses = common::mcp_lines(&[
        r#"[{"jsonrpc":"2.0","id":1,"method":"ping"},{"jsonrpc":"2.0","method":"notifications/initialized"},{"jsonrpc":"2.0","id":2,"method":"ping"}]"#,
        r#"[{"jsonrpc":"2.0","method":"notifications/initialized"}]"#,
        "[]",
        r#"{"jsonrpc":"2.0"}"#,
        "7",
    ]);
    let answer = |id| json!({"jsonrpc": "2.0", "id": id, "result": {}});
    assert_eq!(responses[0], json!([answer(1), answer(2)]));
    assert_eq!(responses.len(), 4, "{responses:?}");
    for response in &responses[1..] {
        assert_eq!(response["error"]["code"], -32600, "{response}");
        assert_eq!(response["id"], Value::Null, "{response}");
    }
}

#[test]
fn an_unknown_protocol_version_is_answered_with_a_known_one() {
    let version = |asked: &str| {
        let request = json!({"jsonrpc": "2.0", "id": 1, "method": "initialize",
            "params": {"protocolVersion": asked}});
        mcp(&[request])[0]["result"]["protocolVersion"].clone()
    };
    assert_eq!(version("2025-06-18"), "2025-06-18");
    assert_eq!(version("1999-01-01"), "2025-11-25");
}

#[cfg(unix)]
#[test]
fn a_request_after_the_analysis_was_killed_is_answered() {
    use std::io::{BufRead as _, BufReader};
    let mut server = common::command_line()
        .arg("--mcp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("the MCP server starts");
    let mut input = server.stdin.take().expect("piped input");
    let mut answers = BufReader::new(server.stdout.take().expect("piped output")).lines();
    let mut ask = |id: usize| {
        writeln!(input, "{}", script(id, "1 + 1")).expect("the request is written");
        let answer = answers.next().expect("an answer").expect("UTF-8");
        let answer: Value = serde_json::from_str(&answer).expect("a JSON-RPC answer");
        assert_eq!(answer["id"], id, "{answer}");
        let text = &answer["result"]["content"][0]["text"];
        text.as_str().expect("a text").to_owned()
    };
    assert_eq!(ask(1), "2");
    let killed = std::process::Command::new("pkill")
        .args(["-KILL", "-P", &server.id().to_string()])
        .status()
        .expect("pkill runs");
    assert!(killed.success());
    // The request may still reach the process that is about to end.
    let next = ask(2);
    assert!(
        next == "2" || next.contains("ended without an answer"),
        "{next}"
    );
    assert_eq!(ask(3), "2");
    drop(input);
    assert!(server.wait().expect("the server exits").success());
}

#[test]
fn script_calls_have_separate_globals() {
    let responses = mcp(&[
        script(1, "globalThis.saved = 42"),
        script(2, "typeof saved"),
    ]);
    assert_eq!(tool_text(&responses[1]), "undefined");
}

#[test]
fn discovery_and_fresh_scripts_work_over_stdio() {
    let path = common::fixtures_dir().join("arm64.o");
    let responses = mcp(&[
        json!({"jsonrpc":"2.0", "id":0, "method":"initialize",
            "params":{"protocolVersion":"2024-11-05"}}),
        tool_call(2, "vlk_read_api", &json!({})),
        tool_call(3, "vlk_read_api", &json!({"topic":"binary"})),
        script(
            4,
            &format!("const b=vlk.open({path:?}); b.getFunction('sum3').decompile()"),
        ),
        script(5, "typeof b"),
    ]);
    assert_eq!(responses[0]["result"]["protocolVersion"], "2024-11-05");
    assert!(tool_text(&responses[1]).contains("fresh context"));
    assert!(tool_text(&responses[2]).contains("interface Binary"));
    let mut binary = vlk::service::Binary::open(&path).unwrap();
    let addr = binary.find("sum3").unwrap().addr;
    assert_eq!(
        tool_text(&responses[3]),
        binary.decompile(addr, None).unwrap()
    );
    assert_eq!(tool_text(&responses[4]), "undefined");
}

#[test]
fn errors_are_actionable_and_the_server_recovers() {
    let path = common::fixtures_dir().join("arm64.o");
    let prefix = format!("const b=vlk.open({path:?}); ");
    let run = |id, code| script(id, &format!("{prefix}{code}"));
    let responses = mcp(&[
        run(0, "b.getFunction('sum33')"),
        run(1, "b.getFunction('0xffffffffffffffff')"),
        run(2, "b.getFunction('*').decompile()"),
        script(
            3,
            &format!("vlk.open({:?})", common::root().join("Cargo.toml")),
        ),
        script(4, "function fail(){throw new Error('broken')} fail()"),
        tool_call(
            5,
            "vlk_run_script",
            &json!({"code":"while(true){}", "timeout_ms":5}),
        ),
        script(6, "({answer:42})"),
        tool_call(7, "vlk_read_api", &json!({"topic":"x".repeat(30_000)})),
    ]);
    for (index, response) in responses.iter().enumerate() {
        assert_eq!(response["id"], index);
        assert_eq!(response["result"]["isError"], index != 6, "{response}");
        assert!(!tool_text(response).contains("at <eval>"), "{response}");
        assert!(tool_text(response).chars().count() <= 4_000, "{response}");
    }
    assert!(tool_text(&responses[0]).contains("sum3 (0x0)"));
    assert!(tool_text(&responses[1]).contains("exact function start"));
    assert!(tool_text(&responses[2]).contains("slice(0, 5)"));
    assert!(
        tool_text(&responses[3]).contains("expected an ELF, PE/COFF, Mach-O or WebAssembly file")
    );
    assert_eq!(tool_text(&responses[4]), "error: Error: broken");
    assert!(tool_text(&responses[5]).contains("increase timeout_ms"));
    assert_eq!(tool_text(&responses[6]), "{\"answer\":42}");
}

#[test]
fn large_results_are_bounded_and_slices_retrieve_the_rest() {
    let path = common::fixtures_dir().join("arm64.o");
    let code = format!(
        "const b=vlk.open({path:?}); for(const f of b.functions()) console.log(f.decompile())"
    );
    let responses = mcp(&[
        script(0, "'あ🦀'.repeat(20000)"),
        tool_call(
            1,
            "vlk_run_script",
            &json!({"code":code, "max_output_chars":256}),
        ),
        script(
            2,
            &format!(
                "vlk.open({path:?}).getFunction('sum_arr').decompile().split('\\n').slice(0,20).join('\\n')"
            ),
        ),
        script(
            3,
            &format!(
                "vlk.open({path:?}).getFunction('sum_arr').decompile().split('\\n').slice(20).join('\\n')"
            ),
        ),
    ]);
    assert!((3_900..=4_000).contains(&tool_text(&responses[0]).chars().count()));
    assert!(tool_text(&responses[1]).chars().count() <= 256);
    assert!(tool_text(&responses[1]).contains("call vlk_next_page"));
    for response in &responses {
        assert_eq!(response["result"]["isError"], false, "{response}");
    }
    let mut binary = vlk::service::Binary::open(&path).unwrap();
    let address = binary.find("sum_arr").unwrap().addr;
    let code = binary.decompile(address, None).unwrap();
    assert_eq!(
        format!("{}\n{}", tool_text(&responses[2]), tool_text(&responses[3])),
        code
    );
}

#[test]
fn annotations_refresh_navigation_and_later_scripts() {
    let directory = common::scratch("mcp-project");
    let path = directory.join("calls.o");
    let project = directory.join("analysis.json");
    std::fs::copy(common::fixtures_dir().join("tail_calls.o"), &path).unwrap();
    let prefix = format!("const b=vlk.open({path:?},{{project:{project:?}}}); ");
    let run = |id, code| script(id, &format!("{prefix}{code}"));
    let responses = mcp(&[
        run(0, "b.xrefs('tail_one')"),
        run(
            1,
            "b.projectSet({target:{kind:'function',address:b.getFunction('tail_one').addr},name:'analyzed_tail'})",
        ),
        run(2, "b.getFunction('analyzed_tail').decompile()"),
        run(
            3,
            "({name:b.getFunction('analyzed_tail').summary().name,callees:b.callees('tail_two').functions,xrefs:b.xrefs('analyzed_tail').xrefs})",
        ),
        run(
            4,
            "b.projectRemove({kind:'function',address:b.getFunction('analyzed_tail').addr})",
        ),
        run(5, "b.getFunction('tail_one').summary().name"),
    ]);
    for response in &responses {
        assert_eq!(response["result"]["isError"], false, "{response}");
    }
    assert!(tool_text(&responses[2]).contains("analyzed_tail(uint32_t"));
    let navigation: Value = serde_json::from_str(tool_text(&responses[3])).unwrap();
    assert_eq!(navigation["name"], "analyzed_tail");
    assert_eq!(navigation["callees"][0]["name"], "analyzed_tail");
    assert_eq!(navigation["xrefs"][0]["name"], "analyzed_tail");
    assert_eq!(tool_text(&responses[5]), "tail_one");
}
