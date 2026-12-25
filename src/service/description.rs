//! Descriptions of one function for programs to read: its signature, what it calls and
//! refers to, and the calls of it.

use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;
use vlk_arch::arch::RegisterIndex;

use serde::{Serialize, Serializer};

use super::Binary;
use crate::analysis::Analysis;
use crate::api_hashes::ApiHash;
use crate::error::{Error, Result};
use crate::ir;
use crate::ir::{Expr, FunctionIr, Stmt, StmtKind};
use crate::passes::deobfuscation::Simplification;
use crate::project::Target;
use crate::xrefs::{Failure, ReferencedString};

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Parameter {
    pub name: String,
    pub r#type: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct Signature {
    pub calling_convention: String,
    pub parameter_count: usize,
    pub params: Vec<Parameter>,
    pub r#return: String,
    pub variadic: bool,
}

/// What the analysis of a function left open.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct Gaps {
    pub extent_unknown: bool,
    pub unknown_argument_counts: usize,
    pub unresolved_indirect_calls: usize,
    pub untranslated_instructions: usize,
}

impl Gaps {
    fn none(&self) -> bool {
        !self.extent_unknown
            && self.unknown_argument_counts == 0
            && self.unresolved_indirect_calls == 0
            && self.untranslated_instructions == 0
    }
}

#[derive(Debug, Clone, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct Call {
    pub argument_count: Option<usize>,
    #[serde(serialize_with = "crate::addr::serialize")]
    pub block: u64,
    pub calling_convention: String,
    #[serde(serialize_with = "addresses")]
    pub candidates: Vec<u64>,
    pub indirect: bool,
    pub signature: Option<Signature>,
    /// Statement within the optimized block, not a machine address.
    pub statement: usize,
    #[serde(serialize_with = "crate::addr::serialize_option")]
    pub target: Option<u64>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
pub struct Summary<'a> {
    #[serde(serialize_with = "crate::addr::serialize")]
    pub addr: u64,
    pub api_hashes: Vec<ApiHash>,
    #[serde(serialize_with = "addresses")]
    pub callees: Vec<u64>,
    pub calls: Vec<Call>,
    /// The functions whose references could not be computed.
    pub failures: &'a [Failure],
    pub gaps: Gaps,
    pub imports: BTreeSet<&'a str>,
    pub incoming_xrefs: usize,
    /// The library functions that printed C holds in place of their expanded code.
    pub inline_functions: Vec<crate::render::InlineFunction>,
    pub name: Option<String>,
    pub outgoing_xrefs: usize,
    pub signature: Signature,
    /// `annotation`, `debug information` or `recovered`.
    pub signature_source: &'static str,
    pub simplification: Simplification,
    pub size: Option<u64>,
    /// `complete`, or `partial` when `gaps` names any.
    pub status: &'static str,
    pub strings: Vec<ReferencedString<'a>>,
}

/// A value an argument can have, and the string at that address.
#[derive(Debug, Clone, Serialize)]
pub struct ArgumentValue {
    pub string: Option<String>,
    #[serde(serialize_with = "crate::addr::serialize")]
    pub value: u64,
}

#[derive(Debug, Clone, Serialize)]
pub struct Argument {
    pub ir: String,
    pub string: Option<String>,
    #[serde(serialize_with = "crate::addr::serialize_option")]
    pub value: Option<u64>,
    /// Every value it can have, where those are known.
    pub values: Option<Vec<ArgumentValue>>,
}

#[derive(Debug, Clone, Serialize)]
pub struct CallSite {
    pub args: Option<Vec<Argument>>,
    #[serde(serialize_with = "crate::addr::serialize_option")]
    pub at: Option<u64>,
    /// The function that makes the call.
    #[serde(serialize_with = "crate::addr::serialize")]
    pub function: u64,
    pub name: Option<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct CallSites {
    /// The C of each caller, by its address.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub code: Option<BTreeMap<String, Option<crate::render::Unit>>>,
    pub failures: Vec<Failure>,
    pub sites: Vec<CallSite>,
}

fn addresses<S: Serializer>(
    addresses: &[u64],
    serializer: S,
) -> std::result::Result<S::Ok, S::Error> {
    serializer.collect_seq(addresses.iter().map(|addr| crate::addr::format(*addr)))
}

pub(crate) fn signature(ir: &FunctionIr) -> Signature {
    let parameter = |name: &str, ty: &crate::types::CType| Parameter {
        name: name.to_owned(),
        r#type: ty.to_string(),
    };
    let params = match crate::project::scalar_parameters(ir) {
        Ok(scalar) => scalar
            .iter()
            .map(|(name, ty)| parameter(name, ty))
            .collect(),
        Err(_) => {
            let mut params: Vec<_> = ir
                .declaration
                .params
                .iter()
                .map(|param| parameter(&param.name, &param.ty))
                .collect();
            let mut stack: Vec<_> = ir.declaration.stack_params.iter().collect();
            stack.sort_by_key(|param| param.position);
            for param in stack {
                let position = param.position.min(params.len());
                params.insert(position, parameter(&param.name, &param.ty));
            }
            params
        }
    };
    Signature {
        calling_convention: format!("{:?}", ir.declaration.convention),
        parameter_count: params.len(),
        params,
        r#return: ir.declaration.ret_type.to_string(),
        variadic: ir.declaration.variadic,
    }
}

fn calls(ir: &FunctionIr) -> Vec<Call> {
    let mut calls = Vec::new();
    for block in &ir.code.blocks {
        for (statement, stmt) in block.stmts.iter().enumerate() {
            let StmtKind::Call(ir::Call {
                target,
                through,
                convention,
                args,
                via,
                ..
            }) = &stmt.kind
            else {
                continue;
            };
            let calling_convention = format!("{convention:?}");
            let declared = target.and_then(|target| ir.callee_signature(target));
            let signature = declared.map(|signature| Signature {
                calling_convention: calling_convention.clone(),
                parameter_count: signature.params.len(),
                params: signature
                    .params
                    .iter()
                    .map(|(name, ty)| Parameter {
                        name: name.to_string(),
                        r#type: ty.to_string(),
                    })
                    .collect(),
                r#return: signature.ret.to_string(),
                variadic: signature.variadic,
            });
            calls.push(Call {
                argument_count: args.as_ref().map(Vec::len),
                block: block.start,
                calling_convention,
                candidates: via
                    .iter()
                    .flat_map(|via| &via.candidates)
                    .copied()
                    .collect(),
                indirect: through.is_some(),
                signature,
                statement,
                target: *target,
            });
        }
    }
    calls
}

/// Every constant `register` can hold where it is read at `width` bits:
/// the ones its writes assign, when each of them assigns one and the
/// function does not bring the register in.
fn register_constants(
    ir: &FunctionIr,
    entry: &rustc_hash::FxHashSet<RegisterIndex>,
    register: RegisterIndex,
    width: u8,
) -> Option<Vec<u64>> {
    if entry.contains(&register) {
        return None;
    }
    let mask = |bits: u8| u64::MAX >> (64 - u32::from(bits.clamp(1, 64)));
    let mut values = Vec::new();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        if let StmtKind::Assign {
            dest,
            value: Expr::Const(value, _),
            ..
        } = &stmt.kind
            && dest.index == register
        {
            values.push(value & mask(dest.width) & mask(width));
            continue;
        }
        let mut written = false;
        crate::ir::visit::for_each_write(stmt, |other| written |= other == register);
        if written {
            return None;
        }
    }
    values.sort_unstable();
    values.dedup();
    (!values.is_empty()).then_some(values)
}

impl Binary {
    pub fn signature(&mut self, addr: u64, deadline: Option<Instant>) -> Result<Signature> {
        let ir = self.annotated_ir(addr, deadline)?;
        Ok(self.signature_of(&ir))
    }

    fn signature_of(&self, ir: &FunctionIr) -> Signature {
        let mut signature = signature(ir);
        if self.symbols.variadic_functions.get(&ir.addr) == Some(&signature.parameter_count) {
            signature.variadic = true;
        }
        signature
    }

    /// What `analysis` just found for the function at `addr`.
    fn kept_analysis(&self, addr: u64) -> &Analysis {
        let analyses = &self.derived.shared_analyses;
        match analyses.get(&self.program.image().code_address(addr)) {
            Some(Ok(analysis)) => analysis,
            _ => unreachable!("the analysis was kept"),
        }
    }

    fn signature_source(&self, addr: u64) -> &'static str {
        let annotated = self
            .project
            .as_ref()
            .is_some_and(|project| project.get(&Target::Signature { function: addr }).is_some());
        if annotated {
            "annotation"
        } else if crate::loader::dwarf::function_types(self.program.image(), addr).is_some() {
            "debug information"
        } else {
            "recovered"
        }
    }

    pub fn summary(&mut self, addr: u64, deadline: Option<Instant>) -> Result<Summary<'_>> {
        let function = self.function(addr)?;
        let (addr, size) = (function.addr, function.size);
        let signature = self.signature(addr, deadline)?;
        self.analysis(addr, deadline)?;
        let analysis = self.kept_analysis(addr);
        let simplification = analysis.simplification;
        let statements = analysis
            .ir
            .code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts);
        let untranslated = statements
            .filter(|stmt| matches!(&stmt.kind, StmtKind::Unsupported { .. }))
            .count();
        let mut calls = calls(&analysis.ir);
        let gaps = Gaps {
            extent_unknown: size.is_none(),
            unknown_argument_counts: calls
                .iter()
                .filter(|call| call.argument_count.is_none())
                .count(),
            unresolved_indirect_calls: calls
                .iter()
                .filter(|call| call.target.is_none() && call.candidates.is_empty())
                .count(),
            untranslated_instructions: untranslated,
        };
        for call in &mut calls {
            let Some(target) = call.target.filter(|_| call.signature.is_none()) else {
                continue;
            };
            if target == addr {
                call.signature = Some(signature.clone());
            } else if self.program.image().functions.contains_key(&target) {
                call.signature = match self.signature(target, deadline) {
                    Ok(signature) => Some(signature),
                    Err(Error::TimedOut) => return Err(Error::TimedOut),
                    Err(_) => None,
                };
            }
        }
        let (unit, api_hashes) = self.decompile_with_hashes(addr, deadline)?;
        self.navigation(deadline)?;
        let (index, names) = self.built_navigation();
        let outgoing = index.from(addr);
        let targets: BTreeSet<u64> = outgoing.iter().map(|xref| xref.target).collect();
        Ok(Summary {
            addr,
            api_hashes,
            callees: index.graph(addr, false, 1),
            calls,
            failures: &index.failures,
            status: if gaps.none() { "complete" } else { "partial" },
            gaps,
            imports: targets
                .iter()
                .filter_map(|target| self.imported_name(*target))
                .collect(),
            incoming_xrefs: index.to(addr).len(),
            inline_functions: unit.inline_functions,
            name: self.function_name(addr).map(str::to_owned),
            outgoing_xrefs: outgoing.len(),
            signature,
            signature_source: self.signature_source(addr),
            simplification,
            size,
            strings: index
                .strings()
                .iter()
                .filter(|string| targets.range(string.range()).next().is_some())
                .map(|string| index.referenced(string, &names))
                .collect(),
        })
    }

    /// The direct calls of `addr` that its callers make, with the arguments
    /// each passes as the analysis recovered them, and the callers' C when
    /// `decompile` asks for it.
    pub fn call_sites(
        &mut self,
        addr: u64,
        decompile: bool,
        deadline: Option<Instant>,
    ) -> Result<CallSites> {
        let addr = self.program.image().code_address(addr);
        let index = self.navigation(deadline)?;
        let callers: BTreeSet<u64> = index
            .to(addr)
            .into_iter()
            .filter(|xref| xref.kind.call())
            .map(|xref| xref.function)
            .collect();
        let mut failures = index.failures.clone();
        let mut sites = Vec::new();
        let mut code = decompile.then(BTreeMap::new);
        for caller in callers {
            match self.calls_of(caller, addr, deadline) {
                Ok(found) => sites.extend(found),
                Err(Error::TimedOut) => return Err(Error::TimedOut),
                Err(error) => {
                    failures.push(Failure {
                        function: caller,
                        error: error.to_string(),
                    });
                    continue;
                }
            }
            if let Some(code) = &mut code {
                let unit = match self.decompile_unit(caller, deadline) {
                    Ok(unit) => Some(unit),
                    Err(Error::TimedOut) => return Err(Error::TimedOut),
                    Err(error) => {
                        failures.push(Failure {
                            function: caller,
                            error: error.to_string(),
                        });
                        None
                    }
                };
                code.insert(crate::addr::format(caller), unit);
            }
        }
        Ok(CallSites {
            code,
            failures,
            sites,
        })
    }

    /// The direct calls of `target` that `caller` makes.
    fn calls_of(
        &mut self,
        caller: u64,
        target: u64,
        deadline: Option<Instant>,
    ) -> Result<Vec<CallSite>> {
        let name = self.function_name(caller).map(str::to_owned);
        self.analysis(caller, deadline)?;
        let ir = &self.kept_analysis(caller).ir;
        let (index, _) = self.built_navigation();
        let string = |value: u64| index.string_at(value).map(str::to_owned);
        let mut entry = None;
        let mut argument = |arg: &Expr| {
            let (value, values) = match arg {
                Expr::Const(value, _) => (Some(*value), Some(vec![*value])),
                Expr::Reg { index, width } => {
                    let entry = entry.get_or_insert_with(|| {
                        crate::ir::cfg::live_in(ir)
                            .into_iter()
                            .next()
                            .unwrap_or_default()
                    });
                    (None, register_constants(ir, entry, *index, *width))
                }
                _ => (None, None),
            };
            let values = values.map(|values| {
                let values = values.into_iter().map(|value| ArgumentValue {
                    string: string(value),
                    value,
                });
                values.collect()
            });
            Argument {
                ir: arg.render(ir.isa),
                string: value.and_then(string),
                value,
                values,
            }
        };
        let mut sites = Vec::new();
        for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
            if let Stmt {
                at,
                kind:
                    StmtKind::Call(ir::Call {
                        target: Some(called),
                        args,
                        ..
                    }),
            } = stmt
                && *called == target
            {
                sites.push(CallSite {
                    args: args
                        .as_ref()
                        .map(|args| args.iter().map(&mut argument).collect()),
                    at: *at,
                    function: caller,
                    name: name.clone(),
                });
            }
        }
        Ok(sites)
    }
}
