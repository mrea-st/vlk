use super::{Annotation, Project, Target, error};
use crate::error::Result;
use serde_json::{Value, json};
use std::fs;
use std::path::PathBuf;

/// Arguments for one JSON annotation operation.
pub struct Cli {
    pub binary: PathBuf,
    /// Architecture selected for function analysis.
    pub arch: Option<crate::loader::Architecture>,
    /// Member of a static library or ZIP file.
    pub member: Option<String>,
    /// Explicit headerless mapping.
    pub raw: Option<crate::loader::RawOptions>,
    /// Persistent analysis cache selection.
    pub cache: Option<crate::service::CacheLocation>,
    pub command: Command,
    pub project: Option<PathBuf>,
}

#[derive(Debug, PartialEq, Eq)]
/// Annotation operations available to terminal and script callers.
pub enum Command {
    /// List stable parameter and local storage targets for a function.
    Origins { function: String },
    /// Set one annotation from a JSON object.
    Set { json: String },
    /// Get one annotation by its JSON target.
    Get { target: String },
    /// List all annotations.
    List,
    /// Remove one annotation by its JSON target.
    Remove { target: String },
    /// Export the complete versioned JSON document to stdout.
    Export,
    /// Replace annotations from a complete JSON document read from a file.
    Import { file: PathBuf },
}

pub fn execute(cli: Cli) -> Result<Value> {
    execute_cached(cli, &mut None)
}

pub(crate) fn execute_cached(mut cli: Cli, digest: &mut Option<String>) -> Result<Value> {
    cli.binary = fs::canonicalize(&cli.binary).map_err(|cause| super::io(&cli.binary, cause))?;
    let destination = cli
        .project
        .unwrap_or_else(|| super::member_path(&cli.binary, cli.member.as_deref()));
    if cli.raw.is_some() {
        crate::service::Binary::open_input(
            &cli.binary,
            Some(&destination),
            &crate::service::OpenOptions {
                cache: cli.cache.clone(),
                arch: cli.arch,
                member: cli.member.clone(),
                raw: cli.raw.clone(),
                unpack: None,
            },
        )?;
    }
    match cli.command {
        Command::Origins { function } => {
            let mut binary = crate::service::Binary::open_input(
                &cli.binary,
                Some(&destination),
                &crate::service::OpenOptions {
                    cache: cli.cache.clone(),
                    arch: cli.arch,
                    member: cli.member.clone(),
                    raw: cli.raw.clone(),
                    unpack: None,
                },
            )?;
            let address = binary.find(&function)?.addr;
            Ok(json!(super::origins(&binary.analysis(address, None)?.ir)))
        }
        Command::Set { json: text } => {
            let annotation: Annotation = serde_json::from_str(&text)
                .map_err(|cause| error("project_json", cause.to_string()))?;
            super::update_cached(&cli.binary, &destination, digest, |project| {
                project.set_raw_mapping(cli.raw.as_ref())?;
                project.set(annotation);
                Ok(json!({"ok": true}))
            })
        }
        Command::Remove { target } => {
            let target = parse_target(&target)?;
            super::update_cached(&cli.binary, &destination, digest, |project| {
                project.set_raw_mapping(cli.raw.as_ref())?;
                Ok(json!({"removed": project.remove(&target)}))
            })
        }
        Command::Import { file } => {
            let text = fs::read(&file).map_err(|cause| super::io(&file, cause))?;
            let mut imported: Project = serde_json::from_slice(&text)
                .map_err(|cause| error("project_json", cause.to_string()))?;
            if let Some(raw) = &cli.raw {
                if imported.raw.as_ref().is_some_and(|mapping| mapping != raw) {
                    return Err(error(
                        "invalid_mapping",
                        "imported project uses a different raw mapping",
                    ));
                }
                imported.raw = Some(raw.clone());
            }
            super::update_cached(&cli.binary, &destination, digest, |project| {
                project.set_raw_mapping(cli.raw.as_ref())?;
                *project = imported;
                Ok(json!({"ok": true}))
            })
        }
        command => {
            let project = super::load_at(&cli.binary, &destination, digest)?;
            match command {
                Command::List => Ok(json!(project.map(|p| p.annotations).unwrap_or_default())),
                Command::Get { target } => {
                    let target = parse_target(&target)?;
                    Ok(json!(project.as_ref().and_then(|p| p.get(&target))))
                }
                Command::Export => match project {
                    Some(mut project) => {
                        project.set_raw_mapping(cli.raw.as_ref())?;
                        Ok(json!(project))
                    }
                    None => super::update_cached(&cli.binary, &destination, digest, |project| {
                        project.set_raw_mapping(cli.raw.as_ref())?;
                        Ok(json!(project))
                    }),
                },
                _ => unreachable!(),
            }
        }
    }
}

fn parse_target(text: &str) -> Result<Target> {
    match serde_json::from_str(text) {
        Ok(value) => Ok(value),
        Err(cause) => Err(error("project_json", cause.to_string())),
    }
}
