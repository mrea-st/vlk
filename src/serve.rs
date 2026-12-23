//! Serves the script API as newline-delimited JSON.

use rustc_hash::FxHashMap;
use std::io::{BufRead, Write};
use std::time::Duration;

use serde_json::value::RawValue;
use serde_json::{Value, json};

use crate::error::{Error, Result};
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

pub fn serve() -> Result<()> {
    let engine = Engine::new()?;
    let session = engine.session()?;
    answer_lines(|line| {
        let request = serde_json::from_slice::<FxHashMap<String, Box<RawValue>>>(line);
        let (mut response, id) = match request {
            Ok(mut request) => {
                let id = request.remove("id");
                let mut request = serde_json::to_value(request)
                    .map_err(|error| Error::Stdio(std::io::Error::other(error)))?;
                if id.is_some() {
                    request["id"] = json!(true);
                }
                let response = handle(&session, &request);
                let id = if response.get("id").is_some_and(|id| !id.is_null()) {
                    id.as_ref().map_or("null", |id| id.get()).to_owned()
                } else {
                    "null".to_owned()
                };
                (response, id)
            }
            Err(error) => (
                json!({"id": null, "error": {"message": error.to_string(), "stack": null}, "log": []}),
                "null".to_owned(),
            ),
        };
        if let Some(object) = response.as_object_mut() {
            object.remove("id");
        }
        let fields = response.to_string();
        Ok(Some(format!("{{\"id\":{id},{}", &fields[1..])))
    })
}

fn handle(session: &ScriptSession<'_>, request: &Value) -> Value {
    let Some(id) = request.get("id") else {
        return json!({"id": null, "error": {"message": "missing id", "stack": null}, "log": []});
    };
    let Some(code) = request.get("code").and_then(Value::as_str) else {
        return json!({"id": null, "error": {"message": "missing or invalid code", "stack": null}, "log": []});
    };
    let millis = request
        .get("timeout_ms")
        .and_then(Value::as_u64)
        .unwrap_or(10_000)
        .clamp(1, 120_000);
    let outcome = session.run_structured(code, Some(Duration::from_millis(millis)));
    match outcome.error {
        Some(error) => {
            json!({"id": id, "error": {"message": error, "stack": outcome.stack}, "log": outcome.log})
        }
        None => json!({"id": id, "result": outcome.result, "log": outcome.log}),
    }
}
