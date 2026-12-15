//! Serves analysis requests over the Model Context Protocol.
#![deny(missing_docs)]

use std::collections::VecDeque;
use std::io::{BufRead, Write};
use std::sync::Mutex;
use std::time::Duration;

use serde_json::{Value, json};

use crate::error::{Error, Result};
use crate::script::{Engine, Outcome};

type RpcError = (i32, &'static str);

const PARSE_ERROR: RpcError = (-32700, "parse error");
const INVALID_REQUEST: RpcError = (-32600, "invalid request");
const METHOD_NOT_FOUND: RpcError = (-32601, "method not found");

const MIN_OUTPUT_CHARS: usize = 256;
const DEFAULT_OUTPUT_CHARS: usize = 4_000;
const MAX_OUTPUT_CHARS: usize = 20_000;
const MAX_ERROR_CHARS: usize = 2_000;
const DEFAULT_TIMEOUT_MS: u64 = 10_000;
const MAX_TIMEOUT_MS: u64 = 120_000;

const TRUNCATION_NOTICE: &str = "\n[truncated; filter or slice inside the script]";
const KEPT_PAGES: usize = 16;

/// The rest of recent outputs too long for one reply, for `vlk_next_page`.
static PAGES: Mutex<Pages> = Mutex::new(Pages {
    next: 0,
    kept: VecDeque::new(),
});

struct Pages {
    next: u64,
    kept: VecDeque<(u64, String)>,
}

impl Pages {
    fn keep(&mut self, text: String) -> u64 {
        let id = self.next;
        self.next += 1;
        if self.kept.len() == KEPT_PAGES {
            self.kept.pop_front();
        }
        self.kept.push_back((id, text));
        id
    }
}

fn more_notice(id: u64, offset: usize, remaining: usize) -> String {
    format!("\n[{remaining} more characters; call vlk_next_page with cursor \"{id}:{offset}\"]")
}

/// Takes up to `limit` characters of `text` from `offset`, ending with how
/// to get the rest when some is left.
fn page(id: u64, text: &str, offset: usize, limit: usize) -> String {
    let total = text.chars().count();
    let left = total.saturating_sub(offset);
    if left <= limit {
        return text.chars().skip(offset).collect();
    }
    let room = limit.saturating_sub(more_notice(id, total, total).chars().count());
    let mut out: String = text.chars().skip(offset).take(room).collect();
    out.push_str(&more_notice(id, offset + room, left - room));
    out
}

const RUN_DESCRIPTION: &str = "Run synchronous JavaScript against the cached binary-analysis API. \
Start with vlk_read_api, then e.g. const b = vlk.open('/path/to/binary'); \
For bounded unpacking of an ELF or a PE pass {unpack:{stepLimit:1000000}} to vlk.open and read b.unpacking. \
b.functions().slice(0, 5).map(f => ({addr:f.addr,name:f.name})). \
Each call has fresh JS variables; binaries and analysis remain cached. \
Return console output, then the final value, limited to 4000 characters by default. \
Longer output ends with a cursor; pass it to vlk_next_page for the rest, or filter inside the script. \
Select one function with b.getFunction(nameOrAddr); '*' is not supported. \
First navigation queries build a whole-binary index and may need a larger timeout_ms.";

const READ_DESCRIPTION: &str = "Read this first: omit topic for API overview and worked examples. \
Use binary for opening, listing, navigation and annotations; func for per-function \
decompilation and inspection; types for returned object fields; emulation for execution.";

/// API topic names and their embedded documentation.
pub const TOPICS: [(&str, &str); 6] = [
    ("binary", include_str!("script/api/binary.d.ts")),
    ("func", include_str!("script/api/func.d.ts")),
    ("types", include_str!("script/api/types.d.ts")),
    ("symbolic", include_str!("script/api/symbolic.d.ts")),
    ("emulation", include_str!("script/api/emulation.d.ts")),
    ("overview", include_str!("script/api/index.md")),
];

/// Serves newline-delimited JSON-RPC requests on standard input and output.
pub fn serve() -> Result<()> {
    let engine = match Engine::new() {
        Ok(value) => value,
        Err(error) => return Err(error),
    };
    let mut stdout = std::io::stdout().lock();
    for line in std::io::stdin().lock().lines() {
        let line = match line.map_err(Error::Stdio) {
            Ok(value) => value,
            Err(error) => return Err(error),
        };
        if line.trim().is_empty() {
            continue;
        }
        let response = match serde_json::from_str::<Value>(&line) {
            Ok(request) => dispatch_request(&engine, &request),
            Err(_) => Some(reply(Value::Null, Err(PARSE_ERROR))),
        };
        if let Some(response) = response {
            if let Err(error) = writeln!(stdout, "{response}").map_err(Error::Stdio) {
                return Err(error);
            }
            if let Err(error) = stdout.flush().map_err(Error::Stdio) {
                return Err(error);
            }
        }
    }
    Ok(())
}

/// Answers a request; notifications, which carry no id, get no reply.
fn dispatch_request(engine: &Engine, request: &Value) -> Option<Value> {
    let Some(value) = request.get("id") else {
        return None;
    };
    let id = value.clone();
    let result = match request.get("method").and_then(Value::as_str) {
        Some("initialize") => Ok(json!({
            "protocolVersion": request
                .pointer("/params/protocolVersion")
                .and_then(Value::as_str)
                .unwrap_or("2024-11-05"),
            "capabilities": { "tools": {} },
            "serverInfo": { "name": "vlk", "version": env!("CARGO_PKG_VERSION") }
        })),
        Some("ping") => Ok(json!({})),
        Some("tools/list") => Ok(json!({ "tools": tools() })),
        Some("tools/call") => call_tool(engine, request),
        Some(_) => Err(METHOD_NOT_FOUND),
        None => Err(INVALID_REQUEST),
    };
    Some(reply(id, result))
}

/// Exercises request dispatch without executing supplied scripts or opening files.
#[cfg(feature = "fuzzing")]
pub fn fuzz_request(engine: &Engine, bytes: &[u8]) {
    let Ok(mut request) = serde_json::from_slice::<Value>(bytes) else {
        return;
    };
    if let Some(arguments) = request.pointer_mut("/params/arguments")
        && let Some(arguments) = arguments.as_object_mut()
    {
        if arguments.get("code").is_some_and(Value::is_string) {
            arguments.insert("code".to_owned(), json!(""));
        }
        arguments.remove("path");
    }
    let _ = dispatch_request(engine, &request);
}

fn reply(id: Value, result: std::result::Result<Value, RpcError>) -> Value {
    match result {
        Ok(result) => json!({ "jsonrpc": "2.0", "id": id, "result": result }),
        Err((code, message)) => json!({
            "jsonrpc": "2.0",
            "id": id,
            "error": { "code": code, "message": message }
        }),
    }
}

fn tools() -> Value {
    json!([
        {
            "name": "vlk_run_script",
            "description": RUN_DESCRIPTION,
            "inputSchema": {
                "type": "object",
                "properties": {
                    "code": { "type": "string", "description": "Synchronous JavaScript; no await or imports. Reopen the binary in each script. The last expression is returned." },
                    "max_output_chars": {
                        "type": "integer",
                        "minimum": MIN_OUTPUT_CHARS,
                        "maximum": MAX_OUTPUT_CHARS,
                        "default": DEFAULT_OUTPUT_CHARS,
                        "description": format!("Final text limit in Unicode characters; default {DEFAULT_OUTPUT_CHARS}")
                    },
                    "timeout_ms": {
                        "type": "integer",
                        "minimum": 1,
                        "maximum": MAX_TIMEOUT_MS,
                        "default": DEFAULT_TIMEOUT_MS,
                        "description": "Time budget in milliseconds, checked at JavaScript interrupts and analysis boundaries; first navigation on large binaries can be slow."
                    }
                },
                "required": ["code"],
                "additionalProperties": false
            }
        },
        {
            "name": "vlk_classes",
            "description": "List C++ classes recovered from RTTI, with vtable addresses, direct bases and offsets, and virtual methods. Unknown method names and dynamic offsets are null.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "path": { "type": "string" },
                    "cache": { "type": ["string", "boolean"], "description": "Cache file path, or false to disable persistence" },
                    "arch": { "type": "string", "enum": ["arm64", "arm64e", "x86_64"] }
                },
                "required": ["path"],
                "additionalProperties": false
            }
        },
        {
            "name": "vlk_next_page",
            "description": "Continue an output that vlk_run_script or vlk_classes cut short, from the cursor its last line gives. The server keeps the last 16 such outputs.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "cursor": { "type": "string" },
                    "max_output_chars": {
                        "type": "integer",
                        "minimum": MIN_OUTPUT_CHARS,
                        "maximum": MAX_OUTPUT_CHARS,
                        "default": DEFAULT_OUTPUT_CHARS
                    }
                },
                "required": ["cursor"],
                "additionalProperties": false
            }
        },
        {
            "name": "vlk_read_api",
            "description": READ_DESCRIPTION,
            "inputSchema": {
                "type": "object",
                "properties": {
                    "topic": { "type": "string", "enum": TOPICS.map(|(name, _)| name) }
                },
                "additionalProperties": false
            }
        },
        {
            "name": "vlk_emulate",
            "description": "Execute a function or virtual address through the IR interpreter. Returns stdout, stderr, requested memory reads, final registers, return value, changed memory, steps, stop reason and optional trace. Read the emulation API topic for options. No system calls or host code execute.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "path": { "type": "string" },
                    "cache": { "type": ["string", "boolean"], "description": "Cache file path, or false to disable persistence" },
                    "start": { "type": "string", "description": "Function name or virtual address" },
                    "options": { "type": "object", "description": "EmulationOptions from the emulation API topic" },
                    "arch": { "type": "string", "enum": ["x86_64", "arm64", "arm64e"] },
                    "raw": { "type": "object", "description": "RawOptions from the binary API topic" }
                },
                "required": ["path", "start"],
                "additionalProperties": false
            }
        },
        {
            "name": "vlk_explore",
            "description": "Find a satisfiable path to a virtual address, returning concrete inputs and visited addresses. Requires an external SMT solver. Read the symbolic API topic for options and limits.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "path": {"type": "string"}, "start": {"type": "string"},
                    "options": {"type": "object"}, "cache": {"type": ["string", "boolean"]},
                    "arch": {"type": "string"}, "raw": {"type": "object"}
                },
                "required": ["path", "start", "options"], "additionalProperties": false
            }
        },
        {
            "name": "vlk_solve",
            "description": "Find inputs satisfying a return condition, returning concrete inputs and visited addresses. Requires an external SMT solver. Read the symbolic API topic for options and limits.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "path": {"type": "string"}, "start": {"type": "string"},
                    "options": {"type": "object"}, "cache": {"type": ["string", "boolean"]},
                    "arch": {"type": "string"}, "raw": {"type": "object"}
                },
                "required": ["path", "start", "options"], "additionalProperties": false
            }
        },
        {
            "name": "vlk_branch_feasibility",
            "description": "Report infeasible conditional branch sides with unsat or unknown proof status and incomplete-search diagnostics. Requires an external SMT solver. Read the symbolic API topic for options and limits.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "path": {"type": "string"}, "start": {"type": "string"},
                    "options": {"type": "object"}, "cache": {"type": ["string", "boolean"]},
                    "arch": {"type": "string"}, "raw": {"type": "object"}
                },
                "required": ["path", "start", "options"], "additionalProperties": false
            }
        }
    ])
}

fn call_tool(engine: &Engine, request: &Value) -> std::result::Result<Value, RpcError> {
    let arguments = request.pointer("/params/arguments").unwrap_or(&Value::Null);
    let (text, is_error) = match request.pointer("/params/name").and_then(Value::as_str) {
        Some(name @ ("vlk_explore" | "vlk_solve" | "vlk_branch_feasibility")) => {
            let Some(path) = arguments.get("path").and_then(Value::as_str) else {
                return Err((-32602, "missing path"));
            };
            let Some(start) = arguments.get("start").and_then(Value::as_str) else {
                return Err((-32602, "missing start"));
            };
            let action = match name {
                "vlk_solve" => "solve",
                "vlk_branch_feasibility" => "branchFeasibility",
                _ => "explore",
            };
            let code = execution_script(path, start, arguments, action);
            let outcome = evaluate_script(engine, &code, MAX_TIMEOUT_MS);
            match outcome.error {
                Some(error) => (error, true),
                None => {
                    let failed = serde_json::from_str::<Value>(&outcome.output)
                        .ok()
                        .and_then(|value| value.get("found").and_then(Value::as_bool))
                        .is_none_or(|found| !found);
                    (outcome.output, failed && name != "vlk_branch_feasibility")
                }
            }
        }
        Some("vlk_emulate") => emulate(engine, arguments),
        Some("vlk_run_script") => run_script(engine, arguments),
        Some("vlk_classes") => {
            let Some(path) = arguments.get("path").and_then(Value::as_str) else {
                return Ok(
                    json!({ "content": [{ "type": "text", "text": "missing path" }], "isError": true }),
                );
            };
            let code = classes_script(path, arguments);
            run_script(
                engine,
                &json!({"code": code, "max_output_chars": MAX_OUTPUT_CHARS}),
            )
        }
        Some("vlk_read_api") => read_api(arguments),
        Some("vlk_next_page") => next_page(arguments),
        Some(_) => return Err((-32602, "unknown tool")),
        None => return Err((-32602, "missing tool name")),
    };
    Ok(json!({
        "content": [{ "type": "text", "text": text }],
        "isError": is_error
    }))
}

fn classes_script(path: &str, arguments: &Value) -> String {
    let path = json!(path);
    let options = json!({"arch": arguments.get("arch"), "cache": arguments.get("cache")});
    format!("vlk.open({path}, {options}).classes()")
}

fn execution_script(path: &str, start: &str, arguments: &Value, method: &str) -> String {
    let options = arguments
        .get("options")
        .cloned()
        .unwrap_or_else(|| json!({}));
    let open = json!({ "arch": arguments.get("arch"), "raw": arguments.get("raw"), "cache": arguments.get("cache") });
    format!(
        "vlk.open({}, {}).{method}({}, {})",
        json!(path),
        open,
        json!(start),
        options
    )
}

fn evaluate_script(engine: &Engine, code: &str, millis: u64) -> Outcome {
    engine.run(code, Some(Duration::from_millis(millis)))
}

fn emulate(engine: &Engine, arguments: &Value) -> (String, bool) {
    let Some(path) = arguments.get("path").and_then(Value::as_str) else {
        return ("missing path".to_owned(), true);
    };
    let Some(start) = arguments.get("start").and_then(Value::as_str) else {
        return ("missing start".to_owned(), true);
    };
    let code = execution_script(path, start, arguments, "emulate");
    let outcome = evaluate_script(engine, &code, MAX_TIMEOUT_MS);
    match outcome.error {
        Some(error) => (error, true),
        None => {
            let failed = serde_json::from_str::<Value>(&outcome.output)
                .ok()
                .and_then(|value| {
                    value
                        .get("reason")
                        .and_then(Value::as_str)
                        .map(|reason| !matches!(reason, "return" | "end address" | "exit"))
                })
                .unwrap_or(true);
            (outcome.output, failed)
        }
    }
}

fn run_script(engine: &Engine, arguments: &Value) -> (String, bool) {
    let Some(code) = arguments.get("code").and_then(Value::as_str) else {
        return ("missing code".to_owned(), true);
    };
    let millis = arguments
        .get("timeout_ms")
        .and_then(Value::as_u64)
        .unwrap_or(DEFAULT_TIMEOUT_MS)
        .clamp(1, MAX_TIMEOUT_MS);
    let limit = output_limit(arguments);
    let outcome = evaluate_script(engine, code, millis);
    (
        script_output(&outcome.output, outcome.error.as_deref(), limit),
        outcome.error.is_some(),
    )
}

fn output_limit(arguments: &Value) -> usize {
    arguments
        .get("max_output_chars")
        .and_then(Value::as_u64)
        .unwrap_or(DEFAULT_OUTPUT_CHARS as u64)
        .clamp(MIN_OUTPUT_CHARS as u64, MAX_OUTPUT_CHARS as u64) as usize
}

fn next_page(arguments: &Value) -> (String, bool) {
    let cursor = arguments.get("cursor").and_then(Value::as_str);
    let Some((id, offset)) = cursor
        .and_then(|cursor| cursor.split_once(':'))
        .and_then(|(id, offset)| Some((id.parse::<u64>().ok()?, offset.parse::<usize>().ok()?)))
    else {
        return ("missing or malformed cursor".to_owned(), true);
    };
    let pages = PAGES
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    match pages.kept.iter().find(|(kept, _)| *kept == id) {
        Some((_, text)) => (page(id, text, offset, output_limit(arguments)), false),
        None => (
            "unknown or expired cursor; run the script again".to_owned(),
            true,
        ),
    }
}

fn read_api(arguments: &Value) -> (String, bool) {
    match arguments.get("topic").and_then(Value::as_str) {
        None => (include_str!("script/api/index.md").to_owned(), false),
        Some(topic) => match TOPICS.iter().find(|(name, _)| *name == topic) {
            Some((_, text)) => ((*text).to_owned(), false),
            None => {
                let names = TOPICS.map(|(name, _)| name);
                let (last, rest) = names.split_last().expect("topics");
                (
                    format!(
                        "unknown topic; use {} or {last}, or omit topic for the overview",
                        rest.join(", ")
                    ),
                    true,
                )
            }
        },
    }
}

fn script_output(output: &str, error: Option<&str>, limit: usize) -> String {
    let error = error
        .map(|error| {
            if error.starts_with("timed out after ") {
                format!("error: {error}; reduce the work per script or increase timeout_ms (maximum {MAX_TIMEOUT_MS}); interrupted navigation indexing restarts on retry")
            } else {
                format!("error: {error}")
            }
        })
        .unwrap_or_default();
    let output_chars = output.chars().count();
    let error_chars = error.chars().count();
    let separator = usize::from(output_chars > 0 && error_chars > 0);
    if output_chars + error_chars + separator <= limit && error_chars <= MAX_ERROR_CHARS {
        return fit(output, &error, limit, 0).0;
    }
    let (mut text, room) = fit(output, &error, limit, TRUNCATION_NOTICE.chars().count());
    if room >= output_chars {
        text.push_str(TRUNCATION_NOTICE);
        return text;
    }
    let mut pages = PAGES
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let id = pages.next;
    let longest = more_notice(id, output_chars, output_chars).chars().count();
    let (mut text, room) = fit(output, &error, limit, longest);
    pages.keep(output.to_owned());
    text.push_str(&more_notice(id, room, output_chars - room));
    text
}

/// The start of `output` and then `error`, within `limit` less `notice`
/// characters, and how many characters of `output` it kept.
fn fit(output: &str, error: &str, limit: usize, notice: usize) -> (String, usize) {
    let body = limit.saturating_sub(notice);
    let kept_error = error.chars().count().min(MAX_ERROR_CHARS).min(body);
    let room = if kept_error > 0 {
        body.saturating_sub(kept_error + 1)
    } else {
        body
    };
    let mut text: String = output.chars().take(room).collect();
    let room = text.chars().count();
    if kept_error > 0 {
        if !text.is_empty() {
            text.push('\n');
        }
        text.extend(error.chars().take(kept_error));
    }
    (text, room)
}

type Entries = indexmap::IndexMap<String, Box<serde_json::value::RawValue>>;

/// Adds this executable as the `vlk` server of the JSON configuration at
/// `config`, keeping the order and text of everything else in it, and
/// says what it did. An existing `vlk` entry is never replaced.
pub fn install(config: &std::path::Path) -> Result<String> {
    let failure = |message: String| Error::ClientConfig {
        path: config.to_owned(),
        message,
    };
    let io = |source| Error::Io {
        path: config.to_owned(),
        source,
    };
    let command = std::env::current_exe()
        .and_then(std::fs::canonicalize)
        .map_err(Error::Stdio)?;
    let entry = json!({ "command": command, "args": ["--mcp"] });
    let mut top: Entries = match std::fs::read_to_string(config) {
        Ok(text) => serde_json::from_str(&text)
            .map_err(|error| failure(format!("not a JSON object: {error}")))?,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Entries::new(),
        Err(error) => return Err(io(error)),
    };
    let mut servers: Entries = match top.get("mcpServers") {
        Some(raw) => serde_json::from_str(raw.get())
            .map_err(|error| failure(format!("mcpServers is not an object: {error}")))?,
        None => Entries::new(),
    };
    if let Some(existing) = servers.get("vlk") {
        if serde_json::from_str::<Value>(existing.get()).ok().as_ref() == Some(&entry) {
            return Ok(format!("{}: vlk is already registered", config.display()));
        }
        return Err(failure(
            "mcpServers already has a different vlk entry; it was left unchanged".to_owned(),
        ));
    }
    let raw = |value: String| {
        serde_json::value::RawValue::from_string(value).map_err(|error| failure(error.to_string()))
    };
    servers.insert("vlk".to_owned(), raw(entry.to_string())?);
    let servers = serde_json::to_string(&servers).map_err(|error| failure(error.to_string()))?;
    top.insert("mcpServers".to_owned(), raw(servers)?);
    let mut text =
        serde_json::to_string_pretty(&top).map_err(|error| failure(error.to_string()))?;
    text.push('\n');
    let mut partial = config.as_os_str().to_owned();
    partial.push(".vlk-partial");
    let partial = std::path::PathBuf::from(partial);
    std::fs::write(&partial, text).map_err(io)?;
    std::fs::rename(&partial, config).map_err(io)?;
    Ok(format!(
        "{}: registered vlk as {} --mcp",
        config.display(),
        command.display()
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_short_script_keeps_the_text_only_protocol_response() {
        let engine = Engine::new().expect("a script engine");
        let response = dispatch_request(
            &engine,
            &json!({
                "jsonrpc": "2.0",
                "id": 42,
                "method": "tools/call",
                "params": {
                    "name": "vlk_run_script",
                    "arguments": { "code": "console.log('progress'); ({answer: 42})" }
                }
            }),
        )
        .expect("a request receives a response");
        assert_eq!(response["jsonrpc"], "2.0");
        assert_eq!(response["id"], 42);
        let result = &response["result"];
        assert_eq!(result.as_object().expect("an object").len(), 2);
        assert_eq!(result["isError"], false);
        assert_eq!(
            result["content"],
            json!([{ "type": "text", "text": "progress\n{\"answer\":42}" }])
        );
    }

    #[test]
    fn an_unknown_topic_names_every_topic() {
        let (text, is_error) = read_api(&json!({ "topic": "unknown" }));
        assert!(is_error);
        assert_eq!(
            text,
            "unknown topic; use binary, func, types, symbolic, emulation or overview, or omit topic for the overview"
        );
    }

    #[test]
    fn script_output_limits_default_and_clamp_like_timeouts() {
        let engine = Engine::new().expect("a script engine");
        for (requested, expected) in [
            (None, DEFAULT_OUTPUT_CHARS),
            (Some(json!(MIN_OUTPUT_CHARS)), MIN_OUTPUT_CHARS),
            (Some(json!(MAX_OUTPUT_CHARS)), MAX_OUTPUT_CHARS),
            (Some(json!(0)), MIN_OUTPUT_CHARS),
            (Some(json!(100_000)), MAX_OUTPUT_CHARS),
            (Some(json!(-1)), DEFAULT_OUTPUT_CHARS),
            (Some(json!("invalid")), DEFAULT_OUTPUT_CHARS),
        ] {
            let mut arguments = json!({ "code": "'x'.repeat(30000)" });
            if let Some(requested) = requested {
                arguments["max_output_chars"] = requested;
            }
            let (text, is_error) = run_script(&engine, &arguments);
            assert!(!is_error, "{text}");
            let count = text.chars().count();
            assert!(
                count <= expected && count + 80 > expected,
                "{count} {expected}"
            );
            assert!(text.ends_with("\"]"), "{text}");
        }
    }

    /// Follows the cursors of a cut output and joins what they give.
    fn pages_after(first: &str) -> String {
        let mut text = String::new();
        let mut reply = first.to_owned();
        loop {
            let Some(at) = reply.rfind("\n[") else {
                text.push_str(&reply);
                return text;
            };
            text.push_str(&reply[..at]);
            let cursor = reply[at..].split('"').nth(1).expect("a cursor").to_owned();
            let (next, is_error) = next_page(&json!({ "cursor": cursor }));
            assert!(!is_error, "{next}");
            assert!(next.chars().count() <= DEFAULT_OUTPUT_CHARS);
            reply = next;
        }
    }

    #[test]
    fn a_cut_output_continues_through_its_cursors() {
        let output: String = (0..3000).map(|line| format!("line {line}\n")).collect();
        let first = script_output(&output, None, MIN_OUTPUT_CHARS);
        assert!(first.chars().count() <= MIN_OUTPUT_CHARS);
        assert_eq!(pages_after(&first), output);
    }

    #[test]
    fn install_adds_vlk_and_keeps_every_other_entry_and_its_text() {
        let scratch = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("target/mcp-install");
        std::fs::create_dir_all(&scratch).expect("a scratch directory");
        let config = scratch.join("client.json");
        let original = "{\n  \"zeta\": [1,  2],\n  \"mcpServers\": {\"other\": {\"command\": \"x\"}},\n  \"alpha\": true\n}\n";
        std::fs::write(&config, original).expect("a configuration");
        install(&config).expect("an installed entry");
        let text = std::fs::read_to_string(&config).expect("the configuration");
        let keys: Vec<&str> = ["zeta", "mcpServers", "alpha", "other", "vlk"]
            .into_iter()
            .filter(|key| text.contains(&format!("\"{key}\"")))
            .collect();
        assert_eq!(keys.len(), 5, "{text}");
        assert!(text.find("\"zeta\"") < text.find("\"alpha\""), "{text}");
        assert!(
            text.contains("[1,  2]") && text.contains("{\"command\": \"x\"}"),
            "{text}"
        );
        let value: Value = serde_json::from_str(&text).expect("JSON");
        assert_eq!(value["mcpServers"]["vlk"]["args"], json!(["--mcp"]));
        assert!(
            install(&config)
                .expect("a second run")
                .contains("already registered")
        );
        assert_eq!(
            std::fs::read_to_string(&config).expect("the configuration"),
            text
        );

        let other = "{\"mcpServers\":{\"vlk\":{\"command\":\"/elsewhere\"}}}";
        std::fs::write(&config, other).expect("a configuration");
        assert!(install(&config).is_err());
        assert_eq!(
            std::fs::read_to_string(&config).expect("the configuration"),
            other
        );
        std::fs::write(&config, "[1]").expect("a configuration");
        assert!(install(&config).is_err());

        let created = scratch.join("created.json");
        let _ = std::fs::remove_file(&created);
        install(&created).expect("a new configuration");
        let value: Value =
            serde_json::from_str(&std::fs::read_to_string(&created).expect("the file"))
                .expect("JSON");
        assert_eq!(
            value["mcpServers"].as_object().map(serde_json::Map::len),
            Some(1)
        );
    }

    #[test]
    fn an_unknown_cursor_is_an_error() {
        for cursor in [json!("nope"), json!("999999999:0"), Value::Null] {
            let (_, is_error) = next_page(&json!({ "cursor": cursor }));
            assert!(is_error);
        }
    }

    #[test]
    fn unicode_output_keeps_a_safe_prefix_inside_the_complete_budget() {
        let output = "あ🦀e\u{301}".repeat(500);
        let text = script_output(&output, None, MIN_OUTPUT_CHARS);
        assert!(text.chars().count() <= MIN_OUTPUT_CHARS);
        assert_eq!(pages_after(&text), output);
        for output in ["x".repeat(MIN_OUTPUT_CHARS), "🦀".repeat(MIN_OUTPUT_CHARS)] {
            assert_eq!(script_output(&output, None, MIN_OUTPUT_CHARS), output);
        }
    }

    #[test]
    fn short_output_and_error_separators_are_unchanged() {
        for (output, error, expected) in [
            ("", None, ""),
            ("answer", None, "answer"),
            ("progress", Some("boom"), "progress\nerror: boom"),
            ("progress\n", Some("boom"), "progress\n\nerror: boom"),
            ("", Some("boom"), "error: boom"),
        ] {
            assert_eq!(script_output(output, error, MIN_OUTPUT_CHARS), expected);
        }
    }

    #[test]
    fn an_error_survives_long_output_and_keeps_its_error_flag() {
        let engine = Engine::new().expect("a script engine");
        let (text, is_error) = run_script(
            &engine,
            &json!({
                "code": "console.log('x'.repeat(2000)); throw new Error('boom')",
                "max_output_chars": MIN_OUTPUT_CHARS,
            }),
        );
        assert!(is_error);
        assert!(text.contains("error: Error: boom"), "{text}");
        assert!(text.contains("call vlk_next_page"), "{text}");
        assert!(text.chars().count() <= MIN_OUTPUT_CHARS, "{text}");
    }

    #[test]
    fn a_long_error_is_marked_when_either_limit_omits_it() {
        let error = "失敗".repeat(3000);
        for limit in [MIN_OUTPUT_CHARS, DEFAULT_OUTPUT_CHARS] {
            let text = script_output("", Some(&error), limit);
            assert!(text.starts_with("error: "), "{text}");
            let prefix = text
                .strip_suffix(TRUNCATION_NOTICE)
                .expect("an omission notice");
            assert_eq!(
                prefix.chars().count(),
                MAX_ERROR_CHARS.min(limit - TRUNCATION_NOTICE.chars().count())
            );
            assert!(text.chars().count() <= limit);
        }
    }

    #[test]
    fn discovery_and_tool_errors_keep_their_existing_shapes() {
        let schema = tools();
        let output = &schema[0]["inputSchema"]["properties"]["max_output_chars"];
        assert_eq!(output["minimum"], MIN_OUTPUT_CHARS);
        assert_eq!(output["maximum"], MAX_OUTPUT_CHARS);
        assert_eq!(schema[0]["inputSchema"]["required"], json!(["code"]));
        assert_eq!(
            read_api(&json!({ "topic": "func" })),
            (TOPICS[1].1.to_owned(), false)
        );
        let engine = Engine::new().expect("a script engine");
        assert_eq!(
            run_script(&engine, &json!({})),
            ("missing code".to_owned(), true)
        );
        assert_eq!(
            call_tool(&engine, &json!({ "params": { "name": "missing" } })),
            Err((-32602, "unknown tool"))
        );
    }
}
