//! The command line's script runner (`--run`), the MCP server and the script
//! server (`--serve`) each wrap one script engine. For scripts that give each
//! kind of value, each interface gives what the engine gives; each MCP tool
//! and each operation of the command line that runs an analysis gives what
//! the script it stands for gives, with every option it takes. The features
//! are tested through the engine or the service, what the command line prints
//! for people in `command_line.rs`, and the framing (ids, errors, paging,
//! limits) in mcp.rs and serve.rs.

use crate::common;

use std::collections::BTreeSet;
use std::io::{BufRead, BufReader, Write};
use std::process::Stdio;

use common::{command_line, mcp, tool_call, tool_text};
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

    let scratch = common::scratch("interfaces");
    for (index, (code, outcome)) in scripts.iter().zip(&outcomes).enumerate() {
        let script = scratch.join(format!("{index}.js"));
        std::fs::write(&script, code).expect("the script is written");
        let run = command_line()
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
            tool_call(
                id,
                "vlk_run_script",
                &json!({"code": code, "timeout_ms": TIMEOUT_MS}),
            )
        })
        .collect();
    for ((response, outcome), code) in mcp(&requests).iter().zip(&outcomes).zip(&scripts) {
        let expected = match &outcome.error {
            None => outcome.output.clone(),
            Some(error) if outcome.output.is_empty() => format!("error: {error}"),
            Some(error) => format!("{}\nerror: {error}", outcome.output),
        };
        assert_eq!(tool_text(response), expected, "MCP {code}");
        assert_eq!(
            response["result"]["isError"],
            outcome.error.is_some(),
            "MCP {code}"
        );
    }

    let mut child = command_line()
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

/// Every option of a search but `argv`, and `returns` and `find`, one of which each kind
/// of search needs.
fn search_options() -> Value {
    json!({
        "antiAnalysis": {"debuggerPresent": true, "ptraceTracemeSucceeds": false,
            "parentProcessId": 7, "dumpable": false},
        "tlsBase": "0x20000000",
        "time": 42,
        "canary": "0x1234",
        "stdinDescriptors": [3],
        "files": {"input": [65]},
        "stdin": 1,
        "arguments": [0],
        "argumentValues": [1, 3],
        "registerValues": {"9": 5},
        "memory": [{"address": "0x10000000", "size": 2}],
        "stepLimit": 1000,
        "pathLimit": 16,
        "addressLimit": 4,
    })
}

/// Every option of an emulation but `argv`, for a function that takes a pointer.
fn emulation_options() -> Value {
    json!({
        "tlsBase": "0x20000000",
        "time": 42,
        "canary": "0x1234",
        "stdin": {"text": "in"},
        "socketPeer": {"hex": "00ff"},
        "stdinDescriptors": [3],
        "files": {"input": [65]},
        "windows": {"commandLine": "tool x", "imagePath": "C:\\tool.exe",
            "environment": {"KEY": "value"},
            "registry": {"HKLM\\Software": {"Name": {"type": 1, "bytes": [65, 0]}}}},
        "reads": [{"address": "0x10000000", "length": 4, "format": "integers", "width": 2}],
        "end": ["0x7fff0000"],
        "registers": {"x9": 5},
        "arguments": ["0x10000000"],
        "memory": [{"address": "0x10000000", "bytes": [1, 0, 0, 0, 2, 0, 0, 0]},
            {"address": "0x10000010", "value": 7, "width": 4}],
        "stepLimit": 1000,
        "timeLimitMs": 60000,
        "trace": true,
        "callReturns": {"puts": 1},
        "skipCalls": true,
        "antiAnalysis": {"debuggerPresent": true, "ptraceTracemeSucceeds": false,
            "parentProcessId": 7, "dumpable": false, "preload": null,
            "clockTicksPerInstruction": 2, "tracerProcessId": 9},
    })
}

/// Fields the declaration of an options object names at its top level.
fn declared_options(topic: &str, interface: &str) -> BTreeSet<String> {
    let text = std::fs::read_to_string(common::root().join("src/script/api").join(topic))
        .expect("the declarations");
    let body = text
        .split_once(&format!("interface {interface} {{\n"))
        .and_then(|(_, rest)| rest.split_once("\n}"))
        .expect("the interface")
        .0;
    body.lines()
        .filter_map(|line| line.strip_prefix("  "))
        .filter(|line| line.starts_with(|first: char| first.is_ascii_alphabetic()))
        .filter_map(|line| Some(line.split_once("?:")?.0.to_owned()))
        .collect()
}

#[test]
fn the_option_objects_here_name_every_declared_option() {
    let names = |options: &Value| -> BTreeSet<String> {
        options
            .as_object()
            .expect("options")
            .keys()
            .cloned()
            .collect()
    };
    let mut emulation = names(&emulation_options());
    // `argv` starts a C main, which takes no `arguments`.
    emulation.insert("argv".to_owned());
    assert_eq!(
        emulation,
        declared_options("emulation.d.ts", "EmulationOptions")
    );
    let mut search = names(&search_options());
    // `arguments` excludes `argv` and the symbolic registers `registers` chooses.
    search.extend(["argv", "find", "avoid", "returns", "registers"].map(str::to_owned));
    assert_eq!(search, declared_options("symbolic.d.ts", "SymbolicOptions"));
}

/// `value` with whole numbers written without a fraction, as scripts write 1.0.
fn numbers_as_in_scripts(value: Value) -> Value {
    match value {
        Value::Number(number) => match number.as_f64() {
            Some(float) if number.is_f64() && float.fract() == 0.0 => json!(float as i64),
            _ => Value::Number(number),
        },
        Value::Array(values) => values.into_iter().map(numbers_as_in_scripts).collect(),
        Value::Object(fields) => fields
            .into_iter()
            .map(|(name, value)| (name, numbers_as_in_scripts(value)))
            .collect(),
        other => other,
    }
}

fn with(mut options: Value, name: &str, value: Value) -> Value {
    options[name] = value;
    options
}

/// Each MCP tool that runs an analysis gives what the script call it stands
/// for gives, and is an error when the script's result says the analysis did
/// not get what it was asked for.
#[test]
fn analysis_tools_give_what_their_scripts_give() {
    let engine = Engine::new().expect("a script engine");
    let arm64 = common::fixtures_dir().join("arm64.o");
    let program = common::fixtures_dir().join("i386_switch.elf");
    let universal = common::root().join("tests/universal/universal.o");
    let classes = common::fixtures_dir().join("cpp/rtti.stripped.elf");
    let emulation = emulation_options();
    let mut rows = vec![
        (
            "vlk_classes",
            json!({"path": classes}),
            format!("vlk.open({classes:?}).classes()"),
        ),
        (
            "vlk_emulate",
            json!({"path": arm64, "start": "pair_sum", "options": emulation}),
            format!("vlk.open({arm64:?}).emulate('pair_sum', {emulation})"),
        ),
        (
            "vlk_emulate",
            json!({"path": arm64, "start": "pair_sum", "options": {"stepLimit": 1}}),
            format!("vlk.open({arm64:?}).emulate('pair_sum', {{stepLimit: 1}})"),
        ),
        (
            "vlk_emulate",
            json!({"path": program, "start": "main", "options": {"argv": ["tool", "x"]}}),
            format!("vlk.open({program:?}).emulate('main', {{argv: ['tool', 'x']}})"),
        ),
        (
            "vlk_emulate",
            json!({"path": universal, "arch": "x86_64", "start": "_sum3",
                "options": {"arguments": [1, 2, 3]}}),
            format!(
                "vlk.open({universal:?}, {{arch: 'x86_64'}}).emulate('_sum3', {{arguments: [1, 2, 3]}})"
            ),
        ),
    ];
    if common::solver_available("the symbolic MCP tools") {
        for (name, method, options) in [
            (
                "vlk_solve",
                "solve",
                with(search_options(), "returns", json!({"eq": 6})),
            ),
            (
                "vlk_explore",
                "explore",
                with(search_options(), "find", json!(["0x8"])),
            ),
            (
                "vlk_branch_feasibility",
                "branchFeasibility",
                json!({"arguments": [0]}),
            ),
        ] {
            rows.push((
                name,
                json!({"path": arm64, "start": "sum3", "options": options}),
                format!("vlk.open({arm64:?}).{method}('sum3', {options})"),
            ));
        }
        rows.push((
            "vlk_branch_feasibility",
            json!({"path": program, "start": "main", "options": {"argv": [1]}}),
            format!("vlk.open({program:?}).branchFeasibility('main', {{argv: [1]}})"),
        ));
    }
    let listed = &mcp(&[json!({"jsonrpc": "2.0", "id": 0, "method": "tools/list"})])[0];
    for tool in listed["result"]["tools"].as_array().expect("the tools") {
        let name = tool["name"].as_str().expect("a tool's name");
        assert!(
            ["vlk_run_script", "vlk_next_page", "vlk_read_api"].contains(&name)
                || name.starts_with("vlk_") && rows.iter().any(|(row, ..)| *row == name)
                || !common::tool_on_path("z3") && !common::tool_on_path("bitwuzla"),
            "{name} has no row here"
        );
    }
    let requests: Vec<Value> = rows
        .iter()
        .enumerate()
        .map(|(id, (name, arguments, _))| tool_call(id, name, arguments))
        .collect();
    for (response, (name, arguments, code)) in mcp(&requests).iter().zip(&rows) {
        let outcome = engine.run(code, None);
        assert!(outcome.error.is_none(), "{code}: {:?}", outcome.error);
        assert_eq!(tool_text(response), outcome.output, "{name} {arguments}");
        // A search is an error when it found nothing, an emulation when it
        // stopped before the function finished; a feasibility report and
        // the other tools only when the script fails.
        let report = serde_json::from_str::<Value>(&outcome.output).unwrap_or_default();
        let failed = match *name {
            "vlk_explore" | "vlk_solve" => report["found"] != true,
            "vlk_emulate" => !matches!(
                report["reason"].as_str(),
                Some("return" | "end address" | "exit")
            ),
            _ => false,
        };
        assert_eq!(response["result"]["isError"], failed, "{name} {arguments}");
    }
}

/// Operations of the command line that no row here compares with a script:
/// those that run or describe an interface, and those that print for people
/// or write a file, which `command_line.rs` and project.rs test.
const WITHOUT_ROWS: [&str; 17] = [
    "api-docs",
    "annotate",
    "annotation",
    "annotations",
    "build-signatures",
    "export-project",
    "identify",
    "import-project",
    "ir",
    "mcp",
    "mcp-install",
    "origins",
    "run",
    "sections",
    "serve",
    "unannotate",
    "decompile",
];

/// Each operation of the command line that prints JSON gives what the script
/// call it stands for gives, with each option it takes.
#[test]
fn operations_give_what_their_scripts_give() {
    let engine = Engine::new().expect("a script engine");
    let fixtures = common::fixtures_dir();
    let file = |name: &str| fixtures.join(name).display().to_string();
    let (arm64, calls, alternate) = (file("arm64.o"), file("tail_calls.o"), file("alt.o"));
    let strings = file("strings.o");
    let classes = file("cpp/rtti.stripped.elf");
    let bytes = common::root()
        .join("tests/data/byte_search/x86_64.elf")
        .display()
        .to_string();
    let universal = common::root()
        .join("tests/universal/universal.o")
        .display()
        .to_string();
    let emulation = emulation_options().to_string();
    let solve = with(search_options(), "returns", json!({"eq": 6}));
    let explore = with(search_options(), "find", json!(["0x8"]));
    let (solve_text, explore_text) = (solve.to_string(), explore.to_string());
    let mut rows: Vec<(Vec<&str>, String)> = vec![
        (
            vec!["--functions", &arm64, "--json", "--limit", "2"],
            format!("vlk.open({arm64:?}).functions().slice(0, 2)"),
        ),
        (
            vec!["--classes", &classes],
            format!("vlk.open({classes:?}).classes()"),
        ),
        (
            vec!["--card", &arm64, "sum_arr", "--budget", "200"],
            format!("vlk.open({arm64:?}).getFunction('sum_arr').card({{budget: 200}})"),
        ),
        (
            vec!["--disasm", &arm64, "sum_arr", "--json", "--limit", "5"],
            format!("vlk.open({arm64:?}).getFunction('sum_arr').disasm({{limit: 5}})"),
        ),
        (
            vec!["--xrefs", &calls, "tail_two", "--from"],
            format!("vlk.open({calls:?}).xrefs('tail_two', {{from: true}})"),
        ),
        (
            vec!["--callers", &calls, "tail_one", "--depth", "2"],
            format!("vlk.open({calls:?}).callers('tail_one', {{depth: 2}})"),
        ),
        (
            vec!["--callees", &calls, "tail_two", "--depth", "2"],
            format!("vlk.open({calls:?}).callees('tail_two', {{depth: 2}})"),
        ),
        (
            vec!["--path", &calls, "tail_two", "tail_one", "--depth", "1"],
            format!("vlk.open({calls:?}).callPath('tail_two', 'tail_one', {{depth: 1}})"),
        ),
        (
            vec![
                "--strings",
                &strings,
                "--contains",
                "aarch64",
                "--no-string-decoding",
            ],
            format!("vlk.open({strings:?}).strings({{contains: 'aarch64', decode: false}})"),
        ),
        (
            vec!["--iocs", &bytes, "--json"],
            format!("vlk.open({bytes:?}).iocs()"),
        ),
        (
            vec!["--constants", &calls, "0x1"],
            format!("vlk.open({calls:?}).constants('0x1')"),
        ),
        (
            vec!["--summary", &arm64, "sum_arr"],
            format!("vlk.open({arm64:?}).getFunction('sum_arr').summary()"),
        ),
        (
            vec![
                "--search",
                &bytes,
                "0xfedcba9876543210",
                "--encoding",
                "integer",
                "--width",
                "8",
                "--byte-order",
                "little",
                "--start",
                "0x1000",
                "--end",
                "0x7fffffff",
                "--section",
                ".rodata",
            ],
            format!(
                "vlk.open({bytes:?}).search('0xfedcba9876543210', {{encoding: 'integer', width: 8, \
                 byteOrder: 'little', start: '0x1000', end: '0x7fffffff', section: '.rodata'}})"
            ),
        ),
        (
            vec!["--search", &universal, "??", "--arch", "x86_64"],
            format!("vlk.open({universal:?}, {{arch: 'x86_64'}}).search('??')"),
        ),
        (
            vec![
                "--read-memory",
                &bytes,
                "zero_values",
                "--type",
                "u32",
                "--count",
                "4",
            ],
            format!("vlk.open({bytes:?}).readMemory('zero_values', 'u32', {{count: 4}})"),
        ),
        (
            vec!["--detect-constants", &bytes],
            format!("vlk.open({bytes:?}).detectConstants()"),
        ),
        (
            vec![
                "--similar",
                "helper",
                &arm64,
                "--in",
                &alternate,
                "--limit",
                "1",
                "--json",
            ],
            format!(
                "vlk.open({arm64:?}).getFunction('helper').similar({{in: vlk.open({alternate:?}), limit: 1}})"
            ),
        ),
        (
            vec!["--compare", &arm64, &alternate],
            format!("vlk.open({arm64:?}).compare(vlk.open({alternate:?}))"),
        ),
        (
            vec![
                "--emulate",
                &arm64,
                "pair_sum",
                "--json",
                "--emulation-options",
                &emulation,
            ],
            format!("vlk.open({arm64:?}).getFunction('pair_sum').emulate({emulation})"),
        ),
    ];
    if common::solver_available("the symbolic operations") {
        rows.push((
            vec![
                "--solve",
                "sum3",
                &arm64,
                "--returns",
                "eq:6",
                "--json",
                "--symbolic-options",
                &solve_text,
            ],
            format!("vlk.open({arm64:?}).solve('sum3', {solve})"),
        ));
        rows.push((
            vec![
                "--explore",
                "sum3",
                &arm64,
                "--find",
                "0x8",
                "--avoid",
                "0x4000",
                "--stdin",
                "1",
                "--json",
                "--symbolic-options",
                &explore_text,
            ],
            format!(
                "vlk.open({arm64:?}).explore('sum3', {})",
                with(explore, "avoid", json!(["0x4000"]))
            ),
        ));
        rows.push((
            vec!["--opaque", "sum_arr", &arm64],
            format!("vlk.open({arm64:?}).branchFeasibility('sum_arr')"),
        ));
        let help = command_line().arg("--help").output().expect("the help");
        let help = String::from_utf8(help.stdout).expect("UTF-8");
        let operations = help
            .split_once("Operations (choose one):")
            .expect("the operations")
            .1;
        for line in operations.lines() {
            let line = line.trim_start();
            let Some(name) = line
                .strip_prefix("--")
                .or_else(|| Some(line.strip_prefix('-')?.split_once(", --")?.1))
                .and_then(|rest| rest.split_whitespace().next())
            else {
                continue;
            };
            let compared = rows
                .iter()
                .any(|(arguments, _)| arguments[0].strip_prefix("--") == Some(name));
            assert_ne!(
                compared,
                WITHOUT_ROWS.contains(&name),
                "--{name} has a row here or is listed as having none"
            );
        }
    }
    for (arguments, code) in rows {
        let output = command_line()
            .args(&arguments)
            .output()
            .expect("the command line runs");
        let printed: Value = serde_json::from_slice(&output.stdout)
            .unwrap_or_else(|error| panic!("{arguments:?}: {error}: {output:?}"));
        let printed = numbers_as_in_scripts(match arguments[0] {
            "--functions" => printed["functions"].clone(),
            _ => printed,
        });
        let outcome = engine.run(&format!("JSON.stringify({code})"), None);
        assert_eq!(outcome.error, None, "{code}");
        let expected: Value = serde_json::from_str(&outcome.output).expect("JSON");
        assert_eq!(printed, expected, "{arguments:?}");
        let found = !matches!(arguments[0], "--solve" | "--explore") || expected["found"] == true;
        assert_eq!(output.status.success(), found, "{arguments:?}");
    }
    // The text of a function, and of several with a note of each.
    for arguments in [
        vec!["--decompile", &arm64, "sum_arr", "--addresses"],
        vec!["--ir", &arm64, "sum_arr"],
    ] {
        let output = command_line()
            .args(&arguments)
            .output()
            .expect("the command line runs");
        let method = if arguments[0] == "--ir" {
            "ir()"
        } else {
            "decompile({addresses: true})"
        };
        assert_eq!(
            String::from_utf8_lossy(&output.stdout).trim_end(),
            common::script(&format!(
                "vlk.open({arm64:?}).getFunction('sum_arr').{method}"
            ))
            .trim_end()
        );
    }
}

/// The command line prints what the script operation of the same name gives.
#[test]
fn the_command_line_gives_what_scripts_give() {
    let path = common::fixtures_dir().join("arm64.o");
    let engine = Engine::new().expect("a script engine");
    for (arguments, call) in [
        (vec!["--classes"], "b.classes()"),
        (vec!["--card", "sum_arr"], "b.getFunction('sum_arr').card()"),
        (
            vec!["--summary", "sum_arr"],
            "b.getFunction('sum_arr').summary()",
        ),
        (vec!["--xrefs", "sum_arr"], "b.xrefs('sum_arr')"),
        (vec!["--callers", "sum_arr"], "b.callers('sum_arr')"),
        (
            vec!["--callees", "sum_arr", "--depth", "2"],
            "b.callees('sum_arr', {depth: 2})",
        ),
        (
            vec!["--path", "sum_arr", "pair_sum"],
            "b.callPath('sum_arr', 'pair_sum')",
        ),
        (
            vec!["--strings", "--no-string-decoding"],
            "b.strings({decode: false})",
        ),
        (vec!["--constants", "0x4"], "b.constants('0x4')"),
        (vec!["--detect-constants"], "b.detectConstants()"),
        (
            vec!["--search", "0", "--encoding", "integer", "--width", "8"],
            "b.search('0', {encoding: 'integer', width: 8})",
        ),
        (
            vec!["--read-memory", "0x0", "--type", "u32"],
            "b.readMemory('0x0', 'u32')",
        ),
        (vec!["--iocs", "--json"], "b.iocs()"),
        (
            vec!["--origins", "sum_arr"],
            "b.getFunction('sum_arr').origins()",
        ),
        (vec!["--annotations"], "b.projectList()"),
    ] {
        let output = command_line()
            .arg(arguments[0])
            .arg(&path)
            .args(&arguments[1..])
            .output()
            .expect("running vlk");
        assert!(output.status.success(), "{arguments:?}: {output:?}");
        let printed: Value = serde_json::from_slice(&output.stdout).expect("JSON output");
        let outcome = engine.run(&format!("const b = vlk.open({path:?}); {call}"), None);
        assert!(outcome.error.is_none(), "{call}: {:?}", outcome.error);
        let given: Value = serde_json::from_str(&outcome.output).expect("a JSON result");
        assert_eq!(printed, given, "{call}");
    }
}
