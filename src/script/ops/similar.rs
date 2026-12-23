//! Similarity requests use the session's existing binary handles and indexes.

use std::time::Instant;

use serde_json::{Value, json};

use super::BinaryRef;
use crate::error::{Error, Result};
use crate::service::Session;

pub(super) fn search(
    session: &mut Session,
    bin: BinaryRef,
    target: String,
    other: Option<BinaryRef>,
    limit: usize,
    deadline: Option<Instant>,
) -> Result<Value> {
    let binary = bin.open(session)?;
    let addr = binary.find(&target)?.addr;
    let Some(other) = other else {
        return binary
            .similar(addr, limit, deadline)
            .map(|report| json!(report));
    };
    binary.analysis(addr, deadline)?;
    let index = binary.similarity_index(deadline)?;
    let Some(features) = index.features(addr) else {
        return Err(Error::NoFunctionAt(addr));
    };
    let binary = other.open(session)?;
    let index = binary.similarity_index(deadline)?;
    index
        .search(&features, None, limit, deadline)
        .map(|report| json!(report))
}
