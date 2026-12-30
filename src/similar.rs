//! Deterministic, evidence-based function similarity over cached analysis.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

use serde::Serialize;

use crate::deadline::passed;
use crate::error::{Error, Result};
use crate::ir::{Expr, FunctionIr, Stmt, StmtKind};
use crate::loader::{Function, Image};
use crate::service::Binary;
use crate::types::CType;

const FEATURES: [(&str, f64); 6] = [
    ("cfg", 0.15),
    ("calls", 0.20),
    ("constants", 0.25),
    ("strings", 0.20),
    ("operations", 0.15),
    ("prototype", 0.05),
];
type Bag = BTreeMap<Cow<'static, str>, u64>;

/// A feature vector that can be searched in another binary's index.
#[derive(Clone)]
pub struct Features {
    bags: [Bag; 6],
}

/// The contribution of one feature to a candidate's score.
#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct Evidence {
    /// Feature name, in scoring order.
    pub feature: &'static str,
    /// Fixed weight in the total score.
    pub weight: f64,
    /// Multiset intersection divided by union; zero for two empty sets.
    pub similarity: f64,
    /// Shared tokens, in lexical order, limited to sixteen entries.
    pub shared: Vec<String>,
}

/// One ranked candidate. A score is evidence overlap, not a probability.
#[derive(Debug, Serialize)]
pub struct Match {
    pub function: Function,
    /// Weighted feature overlap, between zero and one.
    pub score: f64,
    /// Contributions that reproduce the score.
    pub evidence: Vec<Evidence>,
}

/// Search results and functions omitted because their analysis failed.
#[derive(Serialize)]
pub struct Report {
    /// Descending score, then ascending candidate address.
    pub matches: Vec<Match>,
    /// Analysis failures in the searched binary.
    pub failures: Vec<crate::xrefs::Failure>,
}

/// An immutable index of the successfully analyzed functions of one binary.
pub struct Index {
    entries: BTreeMap<u64, (Function, Features)>,
    failures: Vec<crate::xrefs::Failure>,
}

impl Index {
    pub(crate) fn build(binary: &mut Binary, deadline: Option<Instant>) -> Result<Self> {
        let mut calls = BTreeMap::<u64, Bag>::new();
        let mut strings = BTreeMap::<u64, Bag>::new();
        let (navigation, names) = binary.navigation_with_names(deadline)?;
        let mut failures = navigation.failures.clone();
        for reference in &navigation.xrefs {
            if reference.kind.call()
                && let Some(name) = reference.name_among(&names)
            {
                // A set avoids counting multiple recovered references to one call.
                calls
                    .entry(reference.function)
                    .or_default()
                    .insert(Cow::Owned(crate::loader::demangle_name(name)), 1);
            }
        }
        for literal in navigation.strings() {
            for reference in navigation.references(literal) {
                strings
                    .entry(reference.function)
                    .or_default()
                    .insert(Cow::Owned(literal.text.clone()), 1);
            }
        }
        let mut functions = binary.functions();
        functions.retain(|function| binary.image().has_code(function.addr));
        let addresses: Vec<u64> = functions.iter().map(|function| function.addr).collect();
        binary.prepare_analyses(&addresses, deadline)?;
        let mut entries = BTreeMap::new();
        for function in functions {
            passed(deadline)?;
            let analysis = match binary.analysis(function.addr, deadline) {
                Ok(analysis) => analysis,
                Err(Error::TimedOut) => return Err(Error::TimedOut),
                Err(error) => {
                    failures.push(crate::xrefs::Failure {
                        function: function.addr,
                        error: error.to_string(),
                    });
                    continue;
                }
            };
            let ir = &analysis.ir;
            let mut features = Features::from_ir(ir);
            features.bags[1] = calls.remove(&function.addr).unwrap_or_default();
            features.bags[3] = strings.remove(&function.addr).unwrap_or_default();
            features.bags[2] = numbers(constants(ir), binary.image())
                .into_iter()
                .map(|number| (Cow::Owned(number.to_string()), 1))
                .collect();
            entries.insert(function.addr, (function, features));
        }
        passed(deadline)?;
        failures.sort_by(|a, b| (a.function, &a.error).cmp(&(b.function, &b.error)));
        failures.dedup_by(|a, b| a.function == b.function && a.error == b.error);
        Ok(Self { entries, failures })
    }

    /// Copies a query vector; an omitted or failed function returns no vector.
    #[must_use]
    pub fn features(&self, addr: u64) -> Option<Features> {
        self.entries
            .get(&addr)
            .map(|(_, features)| features.clone())
    }

    /// Ranks candidates, optionally excluding a function in this index.
    /// A zero limit returns no matches. No analysis runs during a search.
    pub fn search(
        &self,
        query: &Features,
        exclude: Option<u64>,
        limit: usize,
        deadline: Option<Instant>,
    ) -> Result<Report> {
        let mut ranked = Vec::new();
        if limit != 0 {
            for (address, (_, candidate)) in &self.entries {
                passed(deadline)?;
                if exclude == Some(*address) {
                    continue;
                }
                let mut score = 0.0;
                for (at, (_, weight)) in FEATURES.iter().enumerate() {
                    score += weight * overlap(&query.bags[at], &candidate.bags[at]);
                }
                ranked.push((*address, score.clamp(0.0, 1.0)));
            }
        }
        ranked.sort_by(|(a, left), (b, right)| right.total_cmp(left).then(a.cmp(b)));
        ranked.truncate(limit);
        let mut matches = Vec::with_capacity(ranked.len());
        for (address, score) in ranked {
            let (function, candidate) = &self.entries[&address];
            let mut evidence = Vec::new();
            for (at, (feature, weight)) in FEATURES.iter().enumerate() {
                let mut shared = Vec::new();
                for token in query.bags[at].keys() {
                    if candidate.bags[at].contains_key(token) && shared.len() < 16 {
                        shared.push(token.clone().into_owned());
                    }
                }
                evidence.push(Evidence {
                    feature,
                    weight: *weight,
                    similarity: overlap(&query.bags[at], &candidate.bags[at]),
                    shared,
                });
            }
            matches.push(Match {
                function: function.clone(),
                score,
                evidence,
            });
        }
        passed(deadline)?;
        Ok(Report {
            matches,
            failures: self.failures.clone(),
        })
    }
}

fn increment(bag: &mut Bag, token: impl Into<Cow<'static, str>>) {
    let count = bag.entry(token.into()).or_default();
    *count = count.saturating_add(1);
}

fn overlap(left: &Bag, right: &Bag) -> f64 {
    let mut common = 0.0;
    let mut union = 0.0;
    for (token, count) in left {
        let other = right.get(token).copied().unwrap_or(0);
        common += (*count).min(other) as f64;
        union += (*count).max(other) as f64;
    }
    for (token, count) in right {
        if !left.contains_key(token) {
            union += *count as f64;
        }
    }
    if union == 0.0 { 0.0 } else { common / union }
}

impl Features {
    fn from_ir(ir: &FunctionIr) -> Self {
        let mut bags: [Bag; 6] = Default::default();
        let cfg = crate::ir::cfg::Cfg::of(ir);
        let successors = &cfg.successors;
        let dominators = cfg.dominators();
        let mut incoming = vec![0usize; successors.len()];
        let mut headers = BTreeSet::new();
        for (at, next) in successors.iter().enumerate() {
            for target in next {
                incoming[*target] = incoming[*target].saturating_add(1);
                if dominators.dominates(*target, at) {
                    headers.insert(*target);
                }
                increment(&mut bags[0], "edge");
            }
        }
        if !headers.is_empty() {
            bags[0].insert("loop".into(), headers.len() as u64);
        }
        for (at, block) in ir.code.blocks.iter().enumerate() {
            increment(&mut bags[0], "block");
            increment(
                &mut bags[0],
                format!("degree:{},{}", incoming[at], successors[at].len()),
            );
            for statement in &block.stmts {
                let operation = match &statement.kind {
                    StmtKind::Assign { .. } => "assign",
                    StmtKind::Store { .. } => "store",
                    StmtKind::Brif { .. } | StmtKind::BrifFlags { .. } => "condition",
                    StmtKind::Br { .. } | StmtKind::BrIndirect { .. } => "branch",
                    StmtKind::Switch { .. } => "switch",
                    StmtKind::Call(_) => "call",
                    StmtKind::Ret { .. } => "return",
                    StmtKind::Trap(_) => "trap",
                    StmtKind::ExceptionReturn => "eret",
                    StmtKind::Machine { .. } => "machine",
                    StmtKind::Unsupported { .. } => "unsupported",
                };
                increment(&mut bags[4], operation);
                for operand in statement.operands() {
                    expression(operand, &mut bags[4]);
                }
            }
        }
        let laid_out = |ty: &CType| ty.by_layout(&ir.types.structures);
        let types: Vec<String> = crate::service::parameters(ir)
            .iter()
            .map(|(_, ty)| laid_out(ty).to_string())
            .collect();
        bags[5].insert(
            format!(
                "{}({}){}",
                laid_out(&ir.declaration.ret_type),
                types.join(", "),
                if ir.declaration.variadic {
                    " variadic"
                } else {
                    ""
                }
            )
            .into(),
            1,
        );
        Self { bags }
    }
}

/// The constants of a function, each with whether it may be an address.
pub(crate) fn constants(ir: &FunctionIr) -> BTreeSet<(u64, bool)> {
    let statements = ir.code.blocks.iter().flat_map(|block| &block.stmts);
    let mut pending: Vec<&Expr> = statements.flat_map(Stmt::operands).collect();
    let mut constants = BTreeSet::new();
    while let Some(expression) = pending.pop() {
        if let Expr::Const(value, _) = expression {
            constants.insert((*value, expression.place().is_some()));
        }
        pending.extend(crate::ir::visit::children(expression));
    }
    constants
}

/// The constants that are no address, which says nothing about what a function does.
pub(crate) fn numbers(constants: BTreeSet<(u64, bool)>, image: &Image) -> BTreeSet<u64> {
    constants
        .into_iter()
        .filter(|(value, place)| !place || image.section_at(*value).is_none())
        .map(|(value, _)| value)
        .collect()
}

fn expression(root: &Expr, operations: &mut Bag) {
    let mut pending = vec![root];
    while let Some(expression) = pending.pop() {
        match expression {
            Expr::Bin { op, .. } => increment(operations, format!("binary:{op:?}")),
            Expr::Apply { op, .. } => increment(operations, format!("apply:{op:?}")),
            Expr::Load { .. } => increment(operations, "load"),
            Expr::SignExtend { .. } => increment(operations, "signExtend"),
            Expr::Select(_) => increment(operations, "select"),
            Expr::Const(..) | Expr::Reg { .. } => {}
        }
        pending.extend(crate::ir::visit::children(expression));
    }
}

/// What to search another binary's index for to find functions like that at `addr`.
pub(crate) fn features(
    source: &mut Binary,
    addr: u64,
    deadline: Option<Instant>,
) -> Result<Features> {
    let addr = source.image().code_address(addr);
    source.analysis(addr, deadline)?;
    source
        .similarity_index(deadline)?
        .features(addr)
        .ok_or(Error::NotCompared(addr))
}

/// Searches another binary using the source function's indexed features.
/// Unlike a same-binary query, no candidate address is excluded.
pub fn search(
    source: &mut Binary,
    addr: u64,
    destination: &mut Binary,
    limit: usize,
    deadline: Option<Instant>,
) -> Result<Report> {
    let features = features(source, addr, deadline)?;
    let index = destination.similarity_index(deadline)?;
    index.search(&features, None, limit, deadline)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::Block;
    use crate::target::Isa;

    #[test]
    fn overlap_is_bounded_symmetric_and_counts_multiplicity() {
        let left = Bag::from([("add".into(), 3), ("load".into(), 1)]);
        let right = Bag::from([("add".into(), 1), ("store".into(), 1)]);
        assert_eq!(overlap(&left, &right), 0.2);
        assert_eq!(overlap(&left, &right), overlap(&right, &left));
        assert_eq!(overlap(&left, &left), 1.0);
        assert_eq!(overlap(&Bag::new(), &Bag::new()), 0.0);
        assert_eq!(overlap(&left, &Bag::new()), 0.0);
        let large = Bag::from([("add".into(), u64::MAX)]);
        assert_eq!(overlap(&large, &large), 1.0);
    }

    /// The sections of an object file start at zero, where small numbers would lie too.
    #[test]
    fn a_number_that_equals_an_address_is_a_feature() {
        let image = Image::from_code(Isa::X86_64, 0, vec![0; 64]);
        let ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                Stmt::ret(Expr::number(4)),
                Stmt::ret(Expr::address(8)),
                Stmt::ret(Expr::literal(16, crate::ir::Origin::Unknown)),
                Stmt::ret(Expr::literal(100, crate::ir::Origin::Unknown)),
            ],
        );
        assert_eq!(numbers(constants(&ir), &image), BTreeSet::from([4, 100]));
    }

    #[test]
    fn cfg_ignores_addresses_and_counts_loop_headers() {
        let mut ir = FunctionIr::single_block(Isa::X86_64, vec![]);
        *ir.code.blocks = vec![
            Block {
                start: 100,
                stmts: vec![Stmt::branch(200)],
            },
            Block {
                start: 200,
                stmts: vec![Stmt::branch(100)],
            },
        ];
        let original = Features::from_ir(&ir);
        assert_eq!(original.bags[0]["loop"], 1);
        *ir.code.blocks = vec![
            Block {
                start: 300,
                stmts: vec![Stmt::branch(400)],
            },
            Block {
                start: 400,
                stmts: vec![Stmt::branch(300)],
            },
        ];
        assert_eq!(original.bags, Features::from_ir(&ir).bags);
    }
}
