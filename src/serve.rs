//! Serves the script API as newline-delimited JSON.

use std::io::{BufRead, Write};
use std::time::Duration;

use serde::{Deserialize, Deserializer, Serialize};
use serde_json::Value;
use serde_json::value::RawValue;

use crate::error::{Error, Result};
use crate::mcp::{DEFAULT_TIMEOUT_MS, MAX_TIMEOUT_MS};
use crate::script::{Engine, ScriptSession};

/// Answers each line of the standard input with a line on the standard output, or with
/// nothing.
pub(crate) fn answer_lines(mut answer: impl FnMut(&[u8]) -> Result<Option<String>>) -> Result<()> {
    let mut output = std::io::stdout().lock();
    let mut input = std::io::stdin().lock();
    let mut line = Vec::new();
    while input.read_until(b'\n', &mut line).map_err(Error::Stdio)? != 0 {
        if let Some(answer) = answer(&line)? {
            writeln!(output, "{answer}").map_err(Error::Stdio)?;
            output.flush().map_err(Error::Stdio)?;
        }
        line.clear();
    }
    Ok(())
}

#[derive(Deserialize)]
struct Request<'a> {
    /// Kept as it was written, so that a number of any size comes back unchanged.
    #[serde(borrow, default, deserialize_with = "present")]
    id: Option<&'a RawValue>,
    #[serde(default)]
    code: Value,
    #[serde(default)]
    timeout_ms: Value,
}

/// An id that is null is still an id.
fn present<'a, D: Deserializer<'a>>(
    deserializer: D,
) -> std::result::Result<Option<&'a RawValue>, D::Error> {
    <&RawValue>::deserialize(deserializer).map(Some)
}

#[derive(Serialize)]
struct Response<'a> {
    id: Option<&'a RawValue>,
    #[serde(skip_serializing_if = "Option::is_none")]
    error: Option<Failure>,
    log: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    result: Option<Value>,
}

#[derive(Serialize)]
struct Failure {
    message: String,
    stack: Option<String>,
}

impl Response<'_> {
    fn rejected(message: impl Into<String>) -> Self {
        Self {
            id: None,
            error: Some(Failure {
                message: message.into(),
                stack: None,
            }),
            log: Vec::new(),
            result: None,
        }
    }
}

pub fn serve() -> Result<()> {
    let engine = Engine::new()?;
    let session = engine.session()?;
    answer_lines(|line| {
        let response = match serde_json::from_slice(line) {
            Ok(request) => handle(&session, &request),
            Err(error) => Response::rejected(error.to_string()),
        };
        serde_json::to_string(&response)
            .map(Some)
            .map_err(|error| Error::Stdio(std::io::Error::other(error)))
    })
}

fn handle<'a>(session: &ScriptSession<'_>, request: &Request<'a>) -> Response<'a> {
    let Some(id) = request.id else {
        return Response::rejected("missing id");
    };
    let Some(code) = request.code.as_str() else {
        return Response::rejected("missing or invalid code");
    };
    let millis = request
        .timeout_ms
        .as_u64()
        .unwrap_or(DEFAULT_TIMEOUT_MS)
        .clamp(1, MAX_TIMEOUT_MS);
    let outcome = session.run_structured(code, Some(Duration::from_millis(millis)));
    let (error, result) = match outcome.error {
        Some(message) => {
            let stack = outcome.stack;
            (Some(Failure { message, stack }), None)
        }
        None => (None, Some(outcome.result)),
    };
    Response {
        id: Some(id),
        error,
        log: outcome.log,
        result,
    }
}
