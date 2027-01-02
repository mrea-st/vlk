mod apply;
pub use apply::{Declared, Origin, origins};
pub(crate) use apply::{Prepared, called, scalar_parameters, targets};
mod storage;
mod structures;
mod types;

use std::path::Path;
use vlk_arch::arch::RegisterIndex;

use serde::{Deserialize, Serialize};

use crate::error::{Error, ProjectError, Result};
use crate::types::{is_numbered_member, is_recovered_tag};

pub(crate) use storage::{changed, load_at, no_file, passed_over, update_cached};
pub use storage::{load, member_path, path, read, text, update};
pub use structures::{Offset, Place};
pub(crate) use types::Layout;
pub use types::is_name;

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
/// A stable annotation selector independent of printed names.
pub enum Target {
    Function {
        #[serde(with = "address")]
        address: u64,
    },
    Parameter {
        #[serde(with = "address")]
        function: u64,
        storage: Storage,
    },
    Local {
        #[serde(with = "address")]
        function: u64,
        storage: Storage,
    },
    Global {
        #[serde(with = "address")]
        address: u64,
    },
    Declaration {
        name: String,
    },
    Comment {
        #[serde(with = "address")]
        address: u64,
    },
    Classification {
        #[serde(with = "address")]
        address: u64,
    },
    Signature {
        #[serde(with = "address")]
        function: u64,
    },
    /// A recovered structure, or that of the elements of its array at an offset.
    Structure {
        place: Place,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        element: Option<Offset>,
    },
    /// The member of one at an offset.
    Member {
        place: Place,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        element: Option<Offset>,
        offset: Offset,
    },
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Storage {
    Register {
        register: RegisterIndex,
    },
    Stack {
        offset: i64,
    },
    /// A split value identified by its machine register and one of its definitions.
    Definition {
        register: RegisterIndex,
        #[serde(with = "address")]
        block: u64,
        statement: usize,
    },
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Annotation {
    pub target: Target,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub name: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub c_type: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub text: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
/// A versioned document bound to the binary SHA-256.
pub struct Project {
    pub version: u32,
    pub binary_sha256: String,
    /// Headerless mapping retained for reopening the annotated file.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub raw: Option<crate::loader::RawOptions>,
    pub annotations: Vec<Annotation>,
}

pub(crate) fn error(code: &str, message: impl Into<String>) -> Error {
    Error::Project(ProjectError {
        code: code.to_owned(),
        message: message.into(),
    })
}

pub(super) fn io(path: &Path, cause: impl std::fmt::Display) -> Error {
    error("project_io", format!("{}: {cause}", path.display()))
}

impl Project {
    pub(crate) fn set_raw_mapping(
        &mut self,
        raw: Option<&crate::loader::RawOptions>,
    ) -> Result<()> {
        let Some(raw) = raw else {
            return Ok(());
        };
        if self.raw.as_ref().is_some_and(|current| current != raw) {
            return Err(error(
                "invalid_mapping",
                "project uses a different raw mapping",
            ));
        }
        self.raw = Some(raw.clone());
        Ok(())
    }

    #[must_use]
    pub fn get(&self, target: &Target) -> Option<&Annotation> {
        self.annotations
            .iter()
            .find(|entry| &entry.target == target)
    }

    /// Replaces one annotation. Validation of the entire transaction happens before writing.
    pub fn set(&mut self, annotation: Annotation) {
        if let Some(existing) = self
            .annotations
            .iter_mut()
            .find(|entry| entry.target == annotation.target)
        {
            *existing = annotation;
        } else {
            self.annotations.push(annotation);
        }
    }

    pub fn remove(&mut self, target: &Target) -> bool {
        let count = self.annotations.len();
        self.annotations.retain(|entry| &entry.target != target);
        count != self.annotations.len()
    }

    pub(super) fn validate(&self) -> Result<()> {
        if self.version != 1 {
            return Err(error(
                "project_version",
                format!("unsupported project version {}", self.version),
            ));
        }
        let mut targets = rustc_hash::FxHashSet::default();
        for entry in &self.annotations {
            if !targets.insert(&entry.target) {
                return Err(error(
                    "duplicate_target",
                    format!("duplicate target {:?}", entry.target),
                ));
            }
            if let Some(name) = &entry.name
                && !is_name(name)
            {
                return Err(error(
                    "invalid_identifier",
                    format!("invalid C identifier: {name}"),
                ));
            }
            let kept = match (&entry.target, &entry.name) {
                (Target::Structure { .. }, Some(name)) => is_recovered_tag(name).then_some(name),
                (Target::Member { .. }, Some(name)) => is_numbered_member(name).then_some(name),
                (Target::Declaration { name }, _) => {
                    let tag = name.split_whitespace().next_back();
                    tag.is_some_and(is_recovered_tag).then_some(name)
                }
                _ => None,
            };
            if let Some(name) = kept {
                return Err(error(
                    "reserved_name",
                    format!("vlk gives such names to what it recovers: {name}"),
                ));
            }
            let valid = match &entry.target {
                Target::Function { .. } | Target::Structure { .. } | Target::Member { .. } => {
                    entry.name.is_some() && entry.c_type.is_none() && entry.text.is_none()
                }
                Target::Parameter { .. } | Target::Local { .. } | Target::Global { .. } => {
                    (entry.name.is_some() || entry.c_type.is_some()) && entry.text.is_none()
                }
                Target::Comment { .. } => {
                    entry.text.is_some() && entry.name.is_none() && entry.c_type.is_none()
                }
                Target::Declaration { .. } | Target::Signature { .. } => {
                    entry.text.is_some() && entry.name.is_none() && entry.c_type.is_none()
                }
                Target::Classification { .. } => {
                    matches!(entry.text.as_deref(), Some("code" | "data"))
                        && entry.name.is_none()
                        && entry.c_type.is_none()
                }
            };
            if !valid {
                return Err(error(
                    "invalid_annotation",
                    format!("invalid fields for {:?}", entry.target),
                ));
            }
        }
        // Whether a declaration is valid does not depend on the target.
        let types = types::Types::new(self, Layout::ANY)?;
        for entry in &self.annotations {
            if let Some(ty) = &entry.c_type {
                types.parse(ty).map_err(types::unsupported)?;
            }
            if let Target::Signature { .. } = entry.target {
                types.signature(entry.text.as_deref().unwrap_or_default())?;
            }
        }
        Ok(())
    }
}

mod address {
    use serde::{Deserialize, Deserializer, Serializer};
    pub fn serialize<S: Serializer>(value: &u64, serializer: S) -> Result<S::Ok, S::Error> {
        crate::addr::serialize(value, serializer)
    }
    pub fn deserialize<'de, D: Deserializer<'de>>(deserializer: D) -> Result<u64, D::Error> {
        #[derive(Deserialize)]
        #[serde(untagged)]
        enum Address {
            Text(String),
            Number(u64),
        }
        match Address::deserialize(deserializer)? {
            Address::Number(value) => Ok(value),
            Address::Text(text) => crate::addr::parse(&text).ok_or_else(|| {
                serde::de::Error::custom("expected a decimal or 0x-prefixed address")
            }),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn apply(project: &Project, ir: &mut crate::ir::FunctionIr) -> Result<crate::render::Symbols> {
        let layout = Layout::of(ir.isa, crate::target::Format::Elf);
        let prepared = project.prepare(layout, &crate::render::Symbols::default())?;
        let mut symbols = std::borrow::Cow::Borrowed(&prepared.symbols);
        project.apply(&prepared, ir, &mut symbols)?;
        Ok(symbols.into_owned())
    }

    #[test]
    fn names_and_types_apply_to_a_32_bit_function() {
        let mut ir = crate::ir::FunctionIr::single_block(crate::target::Isa::Arm32, Vec::new());
        let mut project = Project {
            version: 1,
            binary_sha256: String::new(),
            raw: None,
            annotations: Vec::new(),
        };
        project.set(Annotation {
            target: Target::Function { address: ir.addr },
            name: Some("calculate".to_owned()),
            c_type: None,
            text: None,
        });
        let symbols = apply(&project, &mut ir).unwrap();
        assert!(crate::render::render(&ir, &[], &symbols, &[]).contains("calculate("));
        project.set(Annotation {
            target: Target::Global { address: 0x1234 },
            name: None,
            c_type: Some("int32_t *".to_owned()),
            text: None,
        });
        let datum = crate::ir::Expr::address(0x1234);
        ir.code.blocks[0].stmts = vec![crate::ir::Stmt::ret(datum)];
        apply(&project, &mut ir).unwrap();
        assert_eq!(ir.types.data[0].2, 4);
    }

    #[test]
    fn naming_an_unnamed_function_keeps_numeric_constants_numeric() {
        let ir = crate::ir::FunctionIr::single_block(
            crate::target::Isa::X86_64,
            vec![crate::ir::Stmt::ret(crate::ir::Expr::number(0x1234))],
        );
        let expected = crate::render::render(&ir, &[], &crate::render::Symbols::default(), &[]);
        let mut annotated = ir;
        let mut project = Project {
            version: 1,
            binary_sha256: String::new(),
            raw: None,
            annotations: Vec::new(),
        };
        project.set(Annotation {
            target: Target::Function { address: 0x1234 },
            name: Some("helper".to_owned()),
            c_type: None,
            text: None,
        });
        let symbols = apply(&project, &mut annotated).unwrap();
        assert_eq!(
            crate::render::render(&annotated, &[], &symbols, &[]),
            expected
        );
    }
    #[test]
    fn declared_layouts_cannot_be_hidden_by_inferred_layouts() {
        let mut ir = crate::ir::FunctionIr::single_block(crate::target::Isa::X86_64, Vec::new());
        ir.types.structures.push(crate::types::Structure {
            name: "record".to_owned(),
            fields: vec![(0, crate::types::CType::I32)],
            size: Some(4),
            elements: vec![0],
            names: Default::default(),
        });
        let mut project = Project {
            version: 1,
            binary_sha256: String::new(),
            raw: None,
            annotations: Vec::new(),
        };
        project.set(Annotation {
            target: Target::Declaration {
                name: "struct record".to_owned(),
            },
            name: None,
            c_type: None,
            text: Some("struct record { int32_t value; };".to_owned()),
        });
        let error = apply(&project, &mut ir).err().unwrap();
        assert!(error.to_string().contains("name_collision"));
    }
}
