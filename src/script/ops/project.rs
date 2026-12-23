//! Project annotation operations for scripts.
use super::BinaryRef;
use crate::error::Result;
use crate::service::Session;
use serde_json::{Value, json};
use std::time::Instant;

pub(super) fn execute_action(
    session: &mut Session,
    bin: BinaryRef,
    action: String,
    value: Value,
    deadline: Option<Instant>,
) -> Result<Value> {
    let binary = bin.open(session)?;
    let destination = binary.project_path().to_owned();
    let raw = binary.input_options().raw.clone();
    let cache = binary.input_options().cache.clone();
    let command = match action.as_str() {
        "origins" => {
            let address = binary.find(value.as_str().unwrap_or_default())?.addr;
            return Ok(json!(crate::project::origins(
                &binary.analysis(address, deadline)?.ir
            )));
        }
        "set" => crate::project::cli::Command::Set {
            json: value.to_string(),
        },
        "get" => crate::project::cli::Command::Get {
            target: value.to_string(),
        },
        "remove" => crate::project::cli::Command::Remove {
            target: value.to_string(),
        },
        "list" => crate::project::cli::Command::List,
        "export" => crate::project::cli::Command::Export,
        "import" => {
            return crate::project::update_cached(
                &bin,
                &destination,
                &mut binary.project_digest,
                |project| {
                    let mut imported: crate::project::Project = serde_json::from_value(value)
                        .map_err(|cause| {
                            crate::project::error("project_json", cause.to_string())
                        })?;
                    if imported
                        .raw
                        .as_ref()
                        .is_some_and(|mapping| Some(mapping) != raw.as_ref())
                    {
                        return Err(crate::project::error(
                            "invalid_mapping",
                            "imported project uses a different raw mapping",
                        ));
                    }
                    project.set_raw_mapping(raw.as_ref())?;
                    imported.raw = raw;
                    *project = imported;
                    Ok(json!({"ok": true}))
                },
            );
        }
        _ => {
            return Err(crate::project::error(
                "invalid_operation",
                format!("unknown project action: {action}"),
            ));
        }
    };
    crate::project::cli::execute_cached(
        crate::project::cli::Cli {
            binary: bin.to_path_buf(),
            arch: bin.arch(),
            member: bin.member(),
            raw,
            cache,
            project: Some(destination),
            command,
        },
        &mut binary.project_digest,
    )
}
