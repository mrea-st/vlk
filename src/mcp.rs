//! Serves analysis requests over the Model Context Protocol.
#![deny(missing_docs)]

use std::collections::VecDeque;
use std::io::Write;
use std::sync::Mutex;
use std::time::Duration;

use serde_json::{Value, json};

use crate::error::{Error, Result};
use crate::operations::Request;
use crate::relay::{Protocol, within};
use crate::script::Engine;

type RpcError = (i32, &'static str);

const PARSE_ERROR: RpcError = (-32700, "parse error");
const INVALID_REQUEST: RpcError = (-32600, "invalid request");
const METHOD_NOT_FOUND: RpcError = (-32601, "method not found");

/// The versions of the protocol whose tools are used alike, the newest first.
const PROTOCOL_VERSIONS: [&str; 4] = ["2025-11-25", "2025-06-18", "2025-03-26", "2024-11-05"];

const MIN_OUTPUT_CHARS: usize = 256;
const DEFAULT_OUTPUT_CHARS: usize = 4_000;
const MAX_OUTPUT_CHARS: usize = 20_000;
const MAX_ERROR_CHARS: usize = 2_000;
/// The time a script gets unless it asks for more, also over `serve`.
pub(crate) const DEFAULT_TIMEOUT_MS: u64 = 10_000;
pub(crate) const MAX_TIMEOUT_MS: u64 = 120_000;

/// The tools that run one operation, and the arguments each takes besides those for
/// opening the binary.
const OPERATIONS: [(&str, &str, &[&str], &str); 5] = [
    (
        "vlk_classes",
        "classes",
        &[],
        "List C++ classes recovered from RTTI, with vtable addresses, direct bases and offsets, and virtual methods. Unknown method names and dynamic offsets are null.",
    ),
    (
        "vlk_emulate",
        "emulate",
        &["start"],
        "Execute a function or virtual address through the IR interpreter. Returns stdout, stderr, requested memory reads, final registers, return value, changed memory, steps, stop reason and optional trace. Read the emulation API topic for options. No system calls or host code execute.",
    ),
    (
        "vlk_explore",
        "explore",
        &["start", "options"],
        "Find a satisfiable path to a virtual address, returning concrete inputs and visited addresses. Requires an external SMT solver. Read the symbolic API topic for options and limits.",
    ),
    (
        "vlk_solve",
        "solve",
        &["start", "options"],
        "Find inputs satisfying a return condition, returning concrete inputs and visited addresses. Requires an external SMT solver. Read the symbolic API topic for options and limits.",
    ),
    (
        "vlk_branch_feasibility",
        "branchFeasibility",
        &["start", "options"],
        "Report infeasible conditional branch sides with unsat or unknown proof status and incomplete-search diagnostics. Requires an external SMT solver. Read the symbolic API topic for options and limits.",
    ),
];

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
First navigation queries build a whole-binary index, and the first decompilation shares structures over every function of the binary; either may need a larger timeout_ms, and a retry goes on from the functions an interrupted structure pass or batch analyzed.";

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

/// What the process that answers has to know of the requests it passes on.
pub const PROTOCOL: Protocol = Protocol {
    option: "--mcp",
    limit: |line| {
        if line.trim_ascii().is_empty() {
            return None;
        }
        match serde_json::from_slice::<Value>(line) {
            Ok(Value::Array(requests)) if !requests.is_empty() => {
                requests.iter().filter_map(time_of).reduce(|a, b| a + b)
            }
            Ok(request) => time_of(&request),
            Err(_) => Some(Duration::from_millis(DEFAULT_TIMEOUT_MS)),
        }
    },
    failed: |line, reason| {
        let response = answers(line, |request| {
            Some(failure(request, reply_id(request)?, reason))
        });
        response.unwrap_or_default().to_string()
    },
};

/// Serves newline-delimited JSON-RPC requests on standard input and output.
pub fn serve() -> Result<()> {
    let engine = Engine::new()?;
    crate::serve::answer_lines(|line| {
        if line.trim_ascii().is_empty() {
            return Ok(None);
        }
        let response = within((PROTOCOL.limit)(line), || {
            answers(line, |request| dispatch_request(&engine, request))
        });
        Ok(response.map(|response| response.to_string()))
    })
}

/// The answers to a line, where `answer` gives that to each request.
fn answers(line: &[u8], answer: impl Fn(&Value) -> Option<Value>) -> Option<Value> {
    match serde_json::from_slice::<Value>(line) {
        Ok(Value::Array(requests)) if !requests.is_empty() => {
            let responses: Vec<Value> = requests.iter().filter_map(answer).collect();
            (!responses.is_empty()).then_some(Value::Array(responses))
        }
        Ok(request) => answer(&request),
        Err(_) => Some(reply(Value::Null, Err(PARSE_ERROR))),
    }
}

/// The id a request is answered with; notifications, which have a method but no id, get
/// no reply.
fn reply_id(request: &Value) -> Option<Value> {
    match request.get("id") {
        Some(id) => Some(id.clone()),
        None if request.get("method").is_some_and(Value::is_string) => None,
        None => Some(Value::Null),
    }
}

/// The time a request has, none for one that gets no reply.
fn time_of(request: &Value) -> Option<Duration> {
    reply_id(request)?;
    let name = request.pointer("/params/name").and_then(Value::as_str);
    let operation = OPERATIONS.iter().any(|(tool, ..)| Some(*tool) == name);
    let default = if operation {
        MAX_TIMEOUT_MS
    } else {
        DEFAULT_TIMEOUT_MS
    };
    let arguments = request.pointer("/params/arguments").unwrap_or(&Value::Null);
    Some(timeout(arguments, default))
}

/// The answer to a request that failed for a reason outside it.
fn failure(request: &Value, id: Value, reason: &str) -> Value {
    if request.get("method").and_then(Value::as_str) == Some("tools/call") {
        let text = script_output("", Some(reason), MAX_OUTPUT_CHARS);
        return reply(id, Ok(tool_result(&text, /* is_error */ true)));
    }
    json!({ "jsonrpc": "2.0", "id": id, "error": { "code": -32603, "message": reason } })
}

fn dispatch_request(engine: &Engine, request: &Value) -> Option<Value> {
    let id = reply_id(request)?;
    let result = match request.get("method").and_then(Value::as_str) {
        Some("initialize") => Ok(json!({
            "protocolVersion": protocol_version(request),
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

/// The version the client asks for, or the newest one where this server does not know it.
fn protocol_version(request: &Value) -> &'static str {
    let asked = request
        .pointer("/params/protocolVersion")
        .and_then(Value::as_str);
    PROTOCOL_VERSIONS
        .into_iter()
        .find(|version| Some(*version) == asked)
        .unwrap_or(PROTOCOL_VERSIONS[0])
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
    let mut tools = vec![
        json!({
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
                        "description": "Time budget in milliseconds, checked at JavaScript interrupts and analysis boundaries; first navigation and the first decompilation on large binaries can be slow."
                    }
                },
                "required": ["code"],
                "additionalProperties": false
            }
        }),
        json!({
            "name": "vlk_next_page",
            "description": "Continue an output that was cut short, from the cursor its last line gives. The server keeps the last 16 such outputs.",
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
        }),
        json!({
            "name": "vlk_read_api",
            "description": READ_DESCRIPTION,
            "inputSchema": {
                "type": "object",
                "properties": {
                    "topic": { "type": "string", "enum": TOPICS.map(|(name, _)| name) }
                },
                "additionalProperties": false
            }
        }),
    ];
    tools.extend(
        OPERATIONS
            .map(|(name, _, arguments, description)| operation_tool(name, arguments, description)),
    );
    Value::Array(tools)
}

fn operation_tool(name: &str, arguments: &[&str], description: &str) -> Value {
    let mut properties = json!({
        "path": { "type": "string" },
        "arch": { "type": "string", "enum": ["arm64", "arm64e", "x86_64"], "description": "Image of a Mach-O file with several" },
        "member": { "type": "string", "description": "Member of a static library or ZIP file" },
        "raw": { "type": "object", "description": "RawOptions from the binary API topic" },
        "unpack": { "type": "object", "description": "UnpackOptions from the binary API topic" },
        "upx": { "type": "boolean", "default": false, "description": "Let the upx program on PATH unpack a UPX variant the built-in decoder does not support" },
        "cache": { "type": ["string", "boolean"], "description": "Cache file path, or false to disable persistence" },
        "project": { "type": "string", "description": "Annotation file" },
        "signatures": { "type": "object", "description": "defaults: whether to match the embedded sets; files: further databases", "properties": { "defaults": { "type": "boolean" }, "files": { "type": "array", "items": { "type": "string" } } } },
        "max_output_chars": { "type": "integer", "minimum": MIN_OUTPUT_CHARS, "maximum": MAX_OUTPUT_CHARS, "default": MAX_OUTPUT_CHARS },
        "timeout_ms": { "type": "integer", "minimum": 1, "maximum": MAX_TIMEOUT_MS, "default": MAX_TIMEOUT_MS },
    });
    if arguments.contains(&"start") {
        properties["start"] =
            json!({ "type": "string", "description": "Function name or virtual address" });
        properties["options"] =
            json!({ "type": "object", "description": "Options from the API topic" });
    }
    let required: Vec<_> = std::iter::once("path")
        .chain(arguments.iter().copied())
        .collect();
    json!({
        "name": name,
        "description": description,
        "inputSchema": {
            "type": "object",
            "properties": properties,
            "required": required,
            "additionalProperties": false
        }
    })
}

fn call_tool(engine: &Engine, request: &Value) -> std::result::Result<Value, RpcError> {
    let arguments = request.pointer("/params/arguments").unwrap_or(&Value::Null);
    let Some(name) = request.pointer("/params/name").and_then(Value::as_str) else {
        return Err((-32602, "missing tool name"));
    };
    let (text, is_error) = match name {
        "vlk_run_script" => run_script(engine, arguments),
        "vlk_read_api" => read_api(arguments),
        "vlk_next_page" => next_page(arguments),
        _ => match OPERATIONS.iter().find(|(tool, ..)| *tool == name) {
            Some((_, operation, ..)) => run_operation(engine, operation, arguments),
            None => return Err((-32602, "unknown tool")),
        },
    };
    Ok(tool_result(&text, is_error))
}

fn tool_result(text: &str, is_error: bool) -> Value {
    json!({ "content": [{ "type": "text", "text": text }], "isError": is_error })
}

/// Runs one operation. What is not an argument of the operation is an option for opening
/// the binary.
fn run_operation(engine: &Engine, operation: &str, arguments: &Value) -> (String, bool) {
    let limit = output_limit(arguments, MAX_OUTPUT_CHARS);
    let timeout = timeout(arguments, MAX_TIMEOUT_MS);
    let mut options = arguments.as_object().cloned().unwrap_or_default();
    options.remove("max_output_chars");
    options.remove("timeout_ms");
    let mut request = json!({ "op": operation });
    for name in ["start", "options"] {
        if let Some(value) = options.remove(name) {
            request[name] = value;
        }
    }
    let Some(path) = options.remove("path") else {
        return ("missing path".to_owned(), true);
    };
    request["bin"] = json!({ "path": path, "options": options });
    let answer = match serde_json::from_value::<Request>(request) {
        Ok(request) => engine.operate(request, timeout),
        Err(error) => return (format!("invalid arguments: {error}"), true),
    };
    match answer {
        Ok(answer) => (
            script_output(&answer.value.to_string(), None, limit),
            !answer.reached,
        ),
        Err(Error::TimedOut) => {
            let error = format!("timed out after {} ms", timeout.as_millis());
            (script_output("", Some(&error), limit), true)
        }
        Err(error) => (script_output("", Some(&error.to_string()), limit), true),
    }
}

fn timeout(arguments: &Value, default: u64) -> Duration {
    let millis = arguments
        .get("timeout_ms")
        .and_then(Value::as_u64)
        .unwrap_or(default);
    Duration::from_millis(millis.clamp(1, MAX_TIMEOUT_MS))
}

fn run_script(engine: &Engine, arguments: &Value) -> (String, bool) {
    let Some(code) = arguments.get("code").and_then(Value::as_str) else {
        return ("missing code".to_owned(), true);
    };
    let limit = output_limit(arguments, DEFAULT_OUTPUT_CHARS);
    let outcome = engine.run(code, Some(timeout(arguments, DEFAULT_TIMEOUT_MS)));
    (
        script_output(&outcome.output, outcome.error.as_deref(), limit),
        outcome.error.is_some(),
    )
}

fn output_limit(arguments: &Value, default: usize) -> usize {
    arguments
        .get("max_output_chars")
        .and_then(Value::as_u64)
        .unwrap_or(default as u64)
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
        Some((_, text)) => (
            page(
                id,
                text,
                offset,
                output_limit(arguments, DEFAULT_OUTPUT_CHARS),
            ),
            false,
        ),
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
                format!("error: {error}; reduce the work per script or increase timeout_ms (maximum {MAX_TIMEOUT_MS}); interrupted navigation indexing restarts on retry, opening a file goes on")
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
    crate::replace::file(config, |file| file.write_all(text.as_bytes()), true).map_err(io)?;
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
    fn a_cut_output_continues_through_its_cursors_inside_the_budget() {
        let lines: String = (0..3000).map(|line| format!("line {line}\n")).collect();
        for output in [lines, "あ🦀e\u{301}".repeat(500)] {
            let text = script_output(&output, None, MIN_OUTPUT_CHARS);
            assert!(text.chars().count() <= MIN_OUTPUT_CHARS);
            assert_eq!(pages_after(&text), output);
        }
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
    fn a_line_has_the_time_of_its_requests_and_each_is_told_of_a_failure() {
        let script = r#"{"id":1,"method":"tools/call","params":{"name":"vlk_run_script","arguments":{"timeout_ms":5}}}"#;
        let ping = r#"{"id":2,"method":"ping"}"#;
        let notice = r#"{"method":"notifications/initialized"}"#;
        let time = |line: &str| (PROTOCOL.limit)(line.as_bytes()).map(|time| time.as_millis());
        assert_eq!(time(script), Some(5));
        assert_eq!(time(notice), None);
        assert_eq!(time(&format!("[{notice}]")), None);
        let batch = format!("[{script},{notice},{ping}]");
        assert_eq!(time(&batch), Some(10_005));
        let failed: Value =
            serde_json::from_str(&(PROTOCOL.failed)(batch.as_bytes(), "ended")).unwrap();
        assert_eq!(failed.as_array().map(Vec::len), Some(2));
        assert_eq!(failed[0]["result"]["content"][0]["text"], "error: ended");
        assert_eq!(failed[0]["result"]["isError"], true);
        assert_eq!(failed[1]["error"]["message"], "ended");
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
