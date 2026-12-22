//! The command line's script runner (`--run`), the MCP server and the script
//! server (`--serve`) each wrap one script engine. For scripts that give each
//! kind of value, each interface gives what the engine gives; each MCP tool
//! that runs an analysis gives what the script it stands for gives. The
//! features are tested through the engine or the service, and the framing
//! (ids, errors, paging, limits) in mcp.rs and serve.rs.

use crate::common;

use std::io::{BufRead, BufReader, Write};
use std::process::{Command, Stdio};

use serde_json::{Value, json};
use vlk::script::Engine;

/// Scripts whose values are of each kind the interfaces carry: text over
/// several lines, an object, a number, an array, nothing, printed lines
/// before a value, and an error; then the first again, which a server
/// answers with what it analyzed before.
fn scripts() -> Vec<String> {
    let path = common::fixtures_dir().join("arm64.o");
    // The script server keeps one global scope, where a name is declared once.
    let open = format!("var b = vlk.open({path:?}); ");
    [
        "b.getFunction('sum_arr').decompile()",
        "b.getFunction('pair_sum').card()",
        "b.functions().length",
        "b.emulate('pair_sum', {arguments: [3, 4]})",
        "b.sections().map(section => section.name)",
        "undefined",
        "console.log('first'); console.log(b.functions()[0].name); 7",
        "b.getFunction('no_such_function')",
        "b.getFunction('sum_arr').decompile()",
    ]
    .into_iter()
    .map(|code| format!("{open}{code}"))
    .collect()
}

/// Longer than any of the scripts takes, so a slow machine does not stop one
/// that the engine, run without a limit, finishes.
const TIMEOUT_MS: u64 = 120_000;

fn mcp(requests: &[Value]) -> Vec<Value> {
    let mut child = Command::new(env!("CARGO_BIN_EXE_vlk"))
        .arg("--mcp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("the MCP server starts");
    let mut input = child.stdin.take().expect("piped input");
    for request in requests {
        writeln!(input, "{request}").expect("the request is written");
    }
    drop(input);
    let output = child.wait_with_output().expect("the MCP server exits");
    assert!(output.status.success(), "{output:?}");
    let responses: Vec<Value> = String::from_utf8(output.stdout)
        .expect("UTF-8 responses")
        .lines()
        .map(|line| serde_json::from_str(line).expect("a JSON-RPC response"))
        .collect();
    let ids = |messages: &[Value]| -> Vec<Value> {
        messages
            .iter()
            .map(|message| message["id"].clone())
            .collect()
    };
    assert_eq!(ids(&responses), ids(requests));
    responses
}

fn tool(id: usize, name: &str, arguments: Value) -> Value {
    json!({"jsonrpc": "2.0", "id": id, "method": "tools/call",
        "params": {"name": name, "arguments": arguments}})
}

fn text(response: &Value) -> &str {
    response["result"]["content"][0]["text"]
        .as_str()
        .unwrap_or_else(|| panic!("a text result: {response}"))
}

/// What the engine prints for a value the script server returns as JSON:
/// text as it is, anything else as JSON.
fn printed(value: &Value) -> String {
    match value {
        Value::String(text) => text.clone(),
        Value::Null => String::new(),
        other => other.to_string(),
    }
}

#[test]
fn every_interface_gives_what_the_engine_gives() {
    let engine = Engine::new().expect("a script engine");
    let scripts = scripts();
    let outcomes: Vec<_> = scripts.iter().map(|code| engine.run(code, None)).collect();
    let errors: Vec<_> = outcomes
        .iter()
        .filter_map(|outcome| outcome.error.as_ref())
        .collect();
    assert_eq!(errors.len(), 1, "{errors:?}");

    let scratch = common::root().join("target/interfaces");
    std::fs::create_dir_all(&scratch).expect("the scratch directory");
    for (index, (code, outcome)) in scripts.iter().zip(&outcomes).enumerate() {
        let script = scratch.join(format!("{index}.js"));
        std::fs::write(&script, code).expect("the script is written");
        let run = Command::new(env!("CARGO_BIN_EXE_vlk"))
            .arg("--run")
            .arg(&script)
            .output()
            .expect("the command line runs");
        let stdout = String::from_utf8(run.stdout).expect("UTF-8 output");
        let expected = if outcome.output.is_empty() {
            String::new()
        } else {
            format!("{}\n", outcome.output)
        };
        assert_eq!(stdout, expected, "--run {code}");
        match &outcome.error {
            None => assert!(run.status.success(), "--run {code}"),
            Some(error) => {
                assert!(!run.status.success(), "--run {code}");
                assert_eq!(
                    String::from_utf8_lossy(&run.stderr).trim_end(),
                    format!("error: {error}"),
                    "--run {code}"
                );
            }
        }
    }

    let requests: Vec<Value> = scripts
        .iter()
        .enumerate()
        .map(|(id, code)| {
            tool(
                id,
                "vlk_run_script",
                json!({"code": code, "timeout_ms": TIMEOUT_MS}),
            )
        })
        .collect();
    for ((response, outcome), code) in mcp(&requests).iter().zip(&outcomes).zip(&scripts) {
        let expected = match &outcome.error {
            None => outcome.output.clone(),
            Some(error) if outcome.output.is_empty() => format!("error: {error}"),
            Some(error) => format!("{}\nerror: {error}", outcome.output),
        };
        assert_eq!(text(response), expected, "MCP {code}");
        assert_eq!(
            response["result"]["isError"],
            outcome.error.is_some(),
            "MCP {code}"
        );
    }

    let mut child = Command::new(env!("CARGO_BIN_EXE_vlk"))
        .arg("--serve")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("the script server starts");
    let mut input = child.stdin.take().expect("piped input");
    let mut output = BufReader::new(child.stdout.take().expect("piped output"));
    for (id, (code, outcome)) in scripts.iter().zip(&outcomes).enumerate() {
        writeln!(
            input,
            "{}",
            json!({"id": id, "code": code, "timeout_ms": TIMEOUT_MS})
        )
        .expect("the request is written");
        input.flush().expect("the request is sent");
        let mut line = String::new();
        output.read_line(&mut line).expect("a reply");
        let reply: Value = serde_json::from_str(&line).expect("a JSON reply");
        assert_eq!(reply["id"], id, "serve {code}");
        match &outcome.error {
            None => {
                assert!(reply["error"].is_null(), "serve {code}: {reply}");
                let mut lines: Vec<String> = reply["log"]
                    .as_array()
                    .expect("the printed lines")
                    .iter()
                    .map(|line| line.as_str().expect("a line").to_owned())
                    .collect();
                let value = printed(&reply["result"]);
                if !value.is_empty() {
                    lines.push(value);
                }
                assert_eq!(lines.join("\n"), outcome.output, "serve {code}");
            }
            Some(error) => assert_eq!(reply["error"]["message"], *error, "serve {code}"),
        }
    }
    drop(input);
    assert!(child.wait().expect("the server exits").success());
}

/// Each MCP tool that runs an analysis gives what the script call it stands
/// for gives, and is an error when the script's result says the analysis did
/// not get what it was asked for.
#[test]
fn analysis_tools_give_what_their_scripts_give() {
    let engine = Engine::new().expect("a script engine");
    let arm64 = common::fixtures_dir().join("arm64.o");
    let classes = common::fixtures_dir().join("cpp/rtti.stripped.elf");
    let mut rows = vec![
        (
            tool(0, "vlk_classes", json!({"path": classes})),
            format!("vlk.open({classes:?}).classes()"),
        ),
        (
            tool(
                1,
                "vlk_emulate",
                json!({"path": arm64, "start": "pair_sum", "options": {"arguments": [3, 4]}}),
            ),
            format!("vlk.open({arm64:?}).emulate('pair_sum', {{arguments: [3, 4]}})"),
        ),
        (
            tool(
                2,
                "vlk_emulate",
                json!({"path": arm64, "start": "pair_sum", "options": {"stepLimit": 1}}),
            ),
            format!("vlk.open({arm64:?}).emulate('pair_sum', {{stepLimit: 1}})"),
        ),
    ];
    if common::solver_available("the symbolic MCP tools") {
        let search = json!({"arguments": [0], "returns": {"eq": 7}});
        let feasibility = json!({"arguments": [0]});
        for (index, (name, method, options)) in [
            ("vlk_explore", "explore", &search),
            ("vlk_solve", "solve", &search),
            ("vlk_branch_feasibility", "branchFeasibility", &feasibility),
        ]
        .into_iter()
        .enumerate()
        {
            rows.push((
                tool(
                    3 + index,
                    name,
                    json!({"path": arm64, "start": "pair_sum", "options": options}),
                ),
                format!("vlk.open({arm64:?}).{method}('pair_sum', {options})"),
            ));
        }
    }
    let requests: Vec<Value> = rows.iter().map(|(request, _)| request.clone()).collect();
    for (response, (request, code)) in mcp(&requests).iter().zip(&rows) {
        let outcome = engine.run(code, None);
        assert!(outcome.error.is_none(), "{code}: {:?}", outcome.error);
        assert_eq!(text(response), outcome.output, "{request}");
        // A search is an error when it found nothing, an emulation when it
        // stopped before the function finished; a feasibility report and
        // the other tools only when the script fails.
        let report = serde_json::from_str::<Value>(&outcome.output).unwrap_or_default();
        let failed = match request["params"]["name"].as_str() {
            Some("vlk_explore" | "vlk_solve") => report["found"] != true,
            Some("vlk_emulate") => !matches!(
                report["reason"].as_str(),
                Some("return" | "end address" | "exit")
            ),
            _ => false,
        };
        assert_eq!(response["result"]["isError"], failed, "{request}");
    }
}
