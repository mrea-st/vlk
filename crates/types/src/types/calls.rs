//! What a callee's debug-information declaration says of a call: the
//! types it names and where the call passes each parameter and result.

use std::collections::BTreeMap;
use std::sync::Arc;

use super::abi::TypeLayout;
use super::{AbiIssue, CType, DeclaredSignature, Definition};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TypeSource {
    pub unit: u64,
    pub die: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionSource {
    pub function: TypeSource,
    pub parameters: Vec<Option<TypeSource>>,
    pub result: Option<TypeSource>,
}

#[derive(Debug)]
pub struct CallType {
    pub tag: u16,
    pub name: Option<String>,
    pub spelling: Option<CType>,
    pub size: Option<u64>,
    pub encoding: Option<u16>,
    pub layout: Result<TypeLayout, AbiIssue>,
    pub dimensions: Vec<u64>,
    pub enumerators: Vec<(String, i128)>,
    pub references: Vec<TypeSource>,
    pub members: Vec<(Option<String>, TypeSource)>,
    pub complete: bool,
    pub pointer: bool,
    pub aggregate: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CallMember {
    Field {
        name: String,
        ty: TypeSource,
        offset: u64,
        bytes: u64,
    },
    Bytes {
        offset: u64,
        bytes: u64,
    },
}

#[derive(Debug, Default)]
pub struct TypeGraph {
    pub types: BTreeMap<TypeSource, CallType>,
    pub definitions: BTreeMap<TypeSource, Definition>,
    pub generated_members: BTreeMap<TypeSource, Vec<CallMember>>,
}

#[derive(Debug)]
pub struct CallDeclaration {
    pub signature: DeclaredSignature,
    pub sources: Vec<CallSource>,
}

#[derive(Debug)]
pub struct CallSource {
    pub source: FunctionSource,
    pub graph: Arc<TypeGraph>,
    pub required_types: Vec<TypeSource>,
    pub required_definitions: Vec<TypeSource>,
}
