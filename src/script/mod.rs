//! Runs JavaScript analysis scripts in a bounded runtime.
#![deny(missing_docs)]

mod symbolic;

use std::borrow::Cow;
use std::cell::{Cell, RefCell};
use std::rc::Rc;
use std::time::{Duration, Instant};

use rquickjs::context::EvalOptions;
use rquickjs::{
    CatchResultExt, CaughtError, Context, Ctx, Exception, FromJs, Function, Runtime, Value,
};

use crate::error::{Error, Result};
use crate::operations;
use crate::service::{CacheLocation, Session};

const PRELUDE: &str = include_str!("api/prelude.js");
const MEMORY_LIMIT: usize = 512 << 20;
const SCRIPT_NAME: &str = "script";
const PRELUDE_NAME: &str = "vlk-prelude";

/// A JavaScript runtime with a persistent binary analysis session.
pub struct Engine {
    runtime: Runtime,
    session: Rc<RefCell<Session>>,
    deadline: Rc<Cell<Option<Instant>>>,
    /// The error of a file whose opening ran out of time.
    unopened: Rc<Cell<Option<Error>>>,
    /// What the script running now has printed.
    log: Rc<RefCell<Log>>,
    /// The functions given to the script running now as code.
    printed: Rc<RefCell<crate::render::Printed>>,
}

#[derive(Default)]
struct Log {
    entries: Vec<String>,
    bytes: usize,
}

/// A JavaScript context retained across evaluations.
pub struct ScriptSession<'a> {
    engine: &'a Engine,
    context: Context,
}

/// Captured output and any failure from one script evaluation.
pub struct Outcome {
    /// Text emitted by the script and its final value.
    pub output: String,
    /// Evaluation failure or timeout, when one occurred.
    pub error: Option<String>,
    /// JSON completion value.
    pub result: serde_json::Value,
    /// Captured console messages.
    pub log: Vec<String>,
    /// JavaScript stack trace, if available.
    pub stack: Option<String>,
}

impl Engine {
    /// Creates a runtime with a memory limit and an empty analysis session.
    pub fn new() -> Result<Self> {
        let runtime = Runtime::new().map_err(|error| Error::Engine(error.to_string()))?;
        runtime.set_memory_limit(MEMORY_LIMIT);
        let deadline = Rc::new(Cell::new(None::<Instant>));
        let watched_deadline = Rc::clone(&deadline);
        runtime.set_interrupt_handler(Some(Box::new(move || {
            watched_deadline
                .get()
                .is_some_and(|deadline| Instant::now() > deadline)
        })));
        Ok(Self {
            runtime,
            session: Rc::new(RefCell::new(Session::with_cache(CacheLocation::of_tools()))),
            deadline,
            unopened: Rc::default(),
            log: Rc::default(),
            printed: Rc::default(),
        })
    }

    /// Evaluates code, stopping at interrupt or analysis boundaries after the timeout.
    #[must_use]
    pub fn run(&self, code: &str, timeout: Option<Duration>) -> Outcome {
        self.run_inner(code, timeout)
    }

    /// Executes one operation on the binaries that scripts have open.
    pub(crate) fn operate(
        &self,
        request: operations::Request,
        timeout: Duration,
    ) -> Result<operations::Answer> {
        let deadline = Some(Instant::now() + timeout);
        operations::handle(&mut self.session.borrow_mut(), request, deadline)
    }

    /// Creates a context whose globals and handles persist across evaluations.
    pub fn session(&self) -> Result<ScriptSession<'_>> {
        let context =
            Context::full(&self.runtime).map_err(|error| Error::Engine(error.to_string()))?;
        context
            .with(|ctx| self.install(&ctx))
            .map_err(|error| Error::Engine(error.to_string()))?;
        Ok(ScriptSession {
            engine: self,
            context,
        })
    }

    fn run_inner(&self, code: &str, timeout: Option<Duration>) -> Outcome {
        let context = match Context::full(&self.runtime) {
            Ok(context) => context,
            Err(error) => {
                return Outcome {
                    output: String::new(),
                    error: Some(error.to_string()),
                    result: serde_json::Value::Null,
                    log: Vec::new(),
                    stack: None,
                };
            }
        };
        let installed = context.with(|ctx| self.install(&ctx));
        if let Err(error) = installed {
            return Outcome {
                output: String::new(),
                error: Some(error.to_string()),
                result: serde_json::Value::Null,
                log: Vec::new(),
                stack: None,
            };
        }
        self.run_context(&context, code, timeout, /* structured */ false)
    }

    fn run_context(
        &self,
        context: &Context,
        code: &str,
        timeout: Option<Duration>,
        structured: bool,
    ) -> Outcome {
        self.log.take();
        self.unopened.take();
        self.printed.take();
        let deadline = timeout.map(|timeout| Instant::now() + timeout);
        self.deadline.set(deadline);
        let mut outcome = context.with(|ctx| self.evaluate(&ctx, code, structured));
        self.deadline.set(None);
        // A run past its time is a timeout even when the work it overran
        // finished.
        if deadline.is_some_and(|deadline| Instant::now() > deadline) {
            let millis = timeout.unwrap_or_default().as_millis();
            outcome.error = Some(match self.unopened.take() {
                Some(error) => format!("timed out after {millis} ms: {error}"),
                None => format!("timed out after {millis} ms"),
            });
            outcome.stack = None;
        }
        if let Cow::Owned(joined) = self.printed.borrow().joined(&outcome.output) {
            outcome.output = joined;
        }
        outcome
    }

    fn evaluate<'js>(&self, ctx: &Ctx<'js>, code: &str, structured_mode: bool) -> Outcome {
        let result = eval_named::<Value>(ctx, code, SCRIPT_NAME);
        let (value, error, stack) = match result.catch(ctx) {
            Ok(value) => (value, None, None),
            Err(error) => {
                let stack = match &error {
                    CaughtError::Exception(exception) => {
                        exception.as_object().get::<_, String>("stack").ok()
                    }
                    _ => None,
                };
                (
                    Value::new_undefined(ctx.clone()),
                    Some(describe(error)),
                    stack,
                )
            }
        };
        let shown = match error {
            None => show(ctx, value, structured_mode),
            Some(_) => Ok(None),
        };
        let mut log = self.log.take().entries;
        let (shown, error) = match shown {
            Ok(shown) => (shown, error),
            Err(failure) => (None, Some(failure)),
        };
        if !structured_mode {
            log.extend(shown);
            return Outcome {
                output: log.join("\n"),
                error,
                result: serde_json::Value::Null,
                log: Vec::new(),
                stack,
            };
        }
        let result = shown.map_or(Ok(serde_json::Value::Null), |text| {
            serde_json::from_str(&text)
        });
        let (result, failure) = match result {
            Ok(result) => (result, None),
            Err(error) => (serde_json::Value::Null, Some(error.to_string())),
        };
        Outcome {
            output: String::new(),
            error: error.or(failure),
            result,
            log,
            stack,
        }
    }

    fn install<'js>(&self, ctx: &Ctx<'js>) -> rquickjs::Result<()> {
        let session = Rc::clone(&self.session);
        let deadline = Rc::clone(&self.deadline);
        let unopened = Rc::clone(&self.unopened);
        let printed = Rc::clone(&self.printed);
        let symbols = RefCell::new(symbolic::Registry::default());
        let native = Function::new(
            ctx.clone(),
            move |ctx: Ctx<'js>, request: String| -> rquickjs::Result<String> {
                let value: serde_json::Value = serde_json::from_str(&request).map_err(|error| {
                    Exception::throw_type(&ctx, &format!("invalid request: {error}"))
                })?;
                let deadline = deadline.get();
                if deadline.is_some_and(|deadline| Instant::now() > deadline) {
                    return Err(Exception::throw_message(&ctx, &Error::TimedOut.to_string()));
                }
                let result = if value.get("op").and_then(serde_json::Value::as_str)
                    == Some("symbolic")
                {
                    symbolic::handle(
                        &mut session.borrow_mut(),
                        &mut symbols.borrow_mut(),
                        value,
                        deadline,
                    )
                } else {
                    let request = serde_json::from_value(value).map_err(|error| {
                        Exception::throw_type(&ctx, &format!("invalid request: {error}"))
                    })?;
                    operations::handle(&mut session.borrow_mut(), request, deadline).map(|answer| {
                        let mut functions = printed.borrow_mut();
                        for unit in answer.printed {
                            functions.add(unit);
                        }
                        answer.value
                    })
                };
                result.map(|value| value.to_string()).map_err(|error| {
                    let message = error.to_string();
                    if matches!(error, Error::OpeningTimedOut { .. }) {
                        unopened.set(Some(error));
                    }
                    Exception::throw_message(&ctx, &message)
                })
            },
        )?;
        ctx.globals().set("__vlk", native)?;
        let log = Rc::clone(&self.log);
        let print = Function::new(
            ctx.clone(),
            move |ctx: Ctx<'js>, text: String| -> rquickjs::Result<()> {
                let mut log = log.borrow_mut();
                log.bytes += text.len();
                if log.bytes > MEMORY_LIMIT {
                    return Err(Exception::throw_range(&ctx, "too much console output"));
                }
                log.entries.push(text);
                Ok(())
            },
        )?;
        ctx.globals().set("__vlkPrint", print)?;
        eval_named(ctx, PRELUDE, PRELUDE_NAME)
    }
}

/// The text of a script's value, or of its JSON for a structured result; none for an
/// undefined value.
fn show<'js>(
    ctx: &Ctx<'js>,
    value: Value<'js>,
    structured: bool,
) -> std::result::Result<Option<String>, String> {
    let shown = ctx
        .globals()
        .get::<_, Function>("__vlkShow")
        .and_then(|show| show.call::<_, Option<String>>((value, structured)));
    shown.catch(ctx).map_err(|error| {
        let action = if structured { "serialize" } else { "show" };
        let reason = match &error {
            CaughtError::Exception(exception) => exception.message().unwrap_or_default(),
            other => other.to_string(),
        };
        format!("cannot {action} the result: {reason}")
    })
}

impl ScriptSession<'_> {
    /// Evaluates one request and captures its result and console messages.
    #[must_use]
    pub fn run_structured(&self, code: &str, timeout: Option<Duration>) -> Outcome {
        self.engine
            .run_context(&self.context, code, timeout, /* structured */ true)
    }
}

fn eval_named<'js, V: FromJs<'js>>(
    ctx: &Ctx<'js>,
    source: &str,
    filename: &str,
) -> rquickjs::Result<V> {
    let mut options = EvalOptions::default();
    options.filename = Some(filename.to_owned());
    ctx.eval_with_options(source, options)
}

/// Describes the exception without exposing runtime stack frames.
fn describe(error: CaughtError) -> String {
    let CaughtError::Exception(exception) = error else {
        return error.to_string();
    };
    let name = exception
        .as_object()
        .get::<_, String>("name")
        .unwrap_or_else(|_| "Error".to_owned());
    format!("{name}: {}", exception.message().unwrap_or_default())
}
