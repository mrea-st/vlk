//! Comparison requests shared by JavaScript and MCP.

use std::time::Instant;

use serde_json::{Value, json};

use super::BinaryRef;
use crate::error::Result;
use crate::service::{Binary, Session};

pub(super) fn compare(
    session: &mut Session,
    first: BinaryRef,
    second: BinaryRef,
    carry_annotations: bool,
    deadline: Option<Instant>,
) -> Result<Value> {
    let first_project = first.open(session)?.project_path().to_owned();
    let second_project = second.open(session)?.project_path().to_owned();
    let mut first = Binary::open_input_with_signatures(
        &first,
        Some(&first_project),
        &first.options(),
        &first.signature_options(),
    )?;
    let mut second = Binary::open_input_with_signatures(
        &second,
        Some(&second_project),
        &second.options(),
        &second.signature_options(),
    )?;
    Ok(json!(crate::compare::compare(
        &mut first,
        &mut second,
        carry_annotations,
        deadline
    )?))
}
