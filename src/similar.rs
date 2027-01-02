//! Deterministic, evidence-based function similarity over cached analysis.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use std::time::Instant;

use rustc_hash::FxHashMap;
use serde::Serialize;

use crate::deadline::passed;
use crate::error::{Error, Result};
use crate::ir::{Expr, FunctionIr, Stmt, StmtKind};
use crate::loader::{Function, Image};
use crate::service::Binary;
use crate::types::CType;

/// What a function is compared by, and how much each of its tokens counts.
const FEATURES: [(&str, f64); 8] = [
    ("cfg", 0.3),
    ("calls", 1.0),
    ("constants", 1.0),
    ("strings", 1.0),
    ("operations", 0.3),
    ("prototype", 0.8),
    ("nearby", 0.3),
    ("callers", 0.1),
];
const CFG: usize = 0;
const CALLS: usize = 1;
const CONSTANTS: usize = 2;
const STRINGS: usize = 3;
const OPERATIONS: usize = 4;
const PROTOTYPE: usize = 5;
/// The names, constants and strings of a function and of those it calls.
const NEARBY: usize = 6;
/// The names, constants and strings of the functions that call it.
const CALLERS: usize = 7;
/// What calls a function that more than this many call says little about it.
const MOST_CALLERS: usize = 64;

/// How often a function has each token.
type Counts = BTreeMap<(usize, Cow<'static, str>), u64>;
/// A feature by its place in `FEATURES`, and something that a function has of it.
type Token = (usize, Arc<str>);

/// A feature vector that can be searched in another binary's index.
#[derive(Clone)]
pub struct Features {
    amounts: Vec<(Token, f32)>,
}

/// The contribution of one feature to a candidate's score.
#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct Evidence {
    /// Feature name, in scoring order.
    pub feature: &'static str,
    /// The share of this feature in all that the two functions have; the shares add up to one.
    pub weight: f64,
    /// The weight of what both have divided by that of what either has; zero for neither.
    pub similarity: f64,
    /// At most sixteen of the tokens that both have, those that count most first.
    pub shared: Vec<String>,
}

/// One ranked candidate. A score is feature overlap, not a probability.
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
#[derive(Default)]
pub struct Index {
    entries: BTreeMap<u64, Entry>,
    tokens: Tokens,
    /// What each token counts: the weight of its feature, and more the fewer functions have it.
    weights: Vec<f64>,
    failures: Vec<crate::xrefs::Failure>,
}

struct Entry {
    function: Function,
    /// The tokens by number, and how much there is of each.
    amounts: Vec<(u32, f32)>,
}

/// The tokens of a binary, numbered in the order of their first use.
#[derive(Default)]
struct Tokens {
    numbers: FxHashMap<Token, u32>,
    list: Vec<Token>,
}

impl Tokens {
    fn number(&mut self, token: Token) -> u32 {
        *self.numbers.entry(token).or_insert_with_key(|token| {
            self.list.push(token.clone());
            self.list.len() as u32 - 1
        })
    }
}

/// The weight of a token that `having` of `functions` functions have.
fn weight(feature: usize, having: usize, functions: usize) -> f64 {
    FEATURES[feature].1 * (functions as f64 / (having as f64 + 0.5)).ln_1p()
}

/// What a function has by itself.
pub(crate) struct Own {
    counts: Counts,
    /// Each with whether it may be an address.
    constants: BTreeSet<(u64, bool)>,
}

impl Own {
    pub(crate) fn of(ir: &FunctionIr) -> Self {
        Self {
            counts: counts(ir),
            constants: constants(ir),
        }
    }

    /// The constants that are no address, which says nothing about what a function does.
    pub(crate) fn numbers(&self, image: &Image) -> BTreeSet<u64> {
        numbers(&self.constants, image)
    }
}

/// What the functions of a binary refer to.
pub(crate) struct References {
    /// The names of called functions, and the strings.
    counts: BTreeMap<u64, Counts>,
    called: BTreeMap<u64, BTreeSet<u64>>,
    callers: BTreeMap<u64, BTreeSet<u64>>,
}

impl References {
    /// Names called functions as `names` does, and others as the binary does.
    pub(crate) fn of(navigation: &crate::xrefs::Index, names: &BTreeMap<u64, &str>) -> Self {
        let mut counts = BTreeMap::<u64, Counts>::new();
        let mut called = BTreeMap::<u64, BTreeSet<u64>>::new();
        let mut callers = BTreeMap::<u64, BTreeSet<u64>>::new();
        let mut add = |function, feature, text: String| {
            // Several references may come from one call.
            let counts = counts.entry(function).or_default();
            counts.insert((feature, text.into()), 1);
        };
        for reference in &navigation.xrefs {
            if !reference.kind.call() {
                continue;
            }
            let (from, to) = (reference.function, reference.target);
            if from != to {
                called.entry(from).or_default().insert(to);
                callers.entry(to).or_default().insert(from);
            }
            if let Some(name) = reference.name_among(names) {
                add(from, CALLS, crate::loader::demangle_name(name));
            }
        }
        for literal in navigation.strings() {
            for reference in navigation.references(literal) {
                add(reference.function, STRINGS, literal.text.clone());
            }
        }
        Self {
            counts,
            called,
            callers,
        }
    }
}

impl Index {
    pub(crate) fn build(binary: &mut Binary, deadline: Option<Instant>) -> Result<Self> {
        let (navigation, names) = binary.navigation_with_names(deadline)?;
        let mut failures = navigation.failures.clone();
        let references = References::of(navigation, &names);
        let mut functions = binary.functions();
        functions.retain(|function| binary.image().has_code(function.addr));
        let addresses: Vec<u64> = functions.iter().map(|function| function.addr).collect();
        let found = binary.map_analyses(&addresses, deadline, |analysis| Own::of(&analysis.ir))?;
        let mut analyzed = Vec::with_capacity(functions.len());
        for (function, found) in std::iter::zip(functions, found) {
            match found {
                Ok(own) => analyzed.push((function, own)),
                Err(error) => failures.push(crate::xrefs::Failure {
                    function: function.addr,
                    error: error.to_string(),
                }),
            }
        }
        passed(deadline)?;
        failures.sort_by(|a, b| (a.function, &a.error).cmp(&(b.function, &b.error)));
        failures.dedup_by(|a, b| a.function == b.function && a.error == b.error);
        let index = Self {
            failures,
            ..Self::of(analyzed, references, binary.image())
        };
        passed(deadline)?;
        Ok(index)
    }

    pub(crate) fn of(
        functions: Vec<(Function, Own)>,
        mut references: References,
        image: &Image,
    ) -> Self {
        let mut entries = BTreeMap::new();
        let mut tokens = Tokens::default();
        for (function, own) in functions {
            let numbers = own.numbers(image);
            let mut counts = own.counts;
            counts.extend(references.counts.remove(&function.addr).unwrap_or_default());
            for number in numbers {
                counts.insert((CONSTANTS, number.to_string().into()), 1);
            }
            let amounts = counts
                .into_iter()
                .map(|((feature, text), count)| {
                    // The tenth time says less than the first.
                    let amount = 1.0 + (count as f32).ln();
                    (tokens.number((feature, text.into())), amount)
                })
                .collect();
            entries.insert(function.addr, Entry { function, amounts });
        }
        add_surroundings(&mut entries, &mut tokens, &references);
        for entry in entries.values_mut() {
            entry.amounts.sort_unstable_by_key(|(token, _)| *token);
        }
        let mut index = Self {
            entries,
            tokens,
            weights: Vec::new(),
            failures: Vec::new(),
        };
        index.weights = std::iter::zip(&index.tokens.list, index.having())
            .map(|((feature, _), having)| weight(*feature, having, index.entries.len()))
            .collect();
        index
    }

    /// How many functions have each token.
    fn having(&self) -> Vec<usize> {
        let mut having = vec![0; self.tokens.list.len()];
        for entry in self.entries.values() {
            for (token, _) in &entry.amounts {
                having[*token as usize] += 1;
            }
        }
        having
    }

    /// Copies a query vector; an omitted or failed function returns no vector.
    #[must_use]
    pub fn features(&self, addr: u64) -> Option<Features> {
        let amounts = self.entries.get(&addr)?.amounts.iter();
        Some(Features {
            amounts: amounts
                .map(|(token, amount)| (self.tokens.list[*token as usize].clone(), *amount))
                .collect(),
        })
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
        let mut wanted = vec![0.0; self.weights.len()];
        let mut alone = [0.0; FEATURES.len()];
        for (token, amount) in &query.amounts {
            let weight = match self.tokens.numbers.get(token) {
                Some(number) => {
                    wanted[*number as usize] = *amount;
                    self.weights[*number as usize]
                }
                None => weight(token.0, 0, self.entries.len()),
            };
            alone[token.0] += weight * f64::from(*amount);
        }
        let mut ranked = Vec::new();
        if limit != 0 {
            for (address, candidate) in &self.entries {
                passed(deadline)?;
                if exclude != Some(*address) {
                    let overlap = self.overlap(&wanted, alone, candidate);
                    ranked.push((*address, overlap));
                }
            }
        }
        ranked
            .sort_by(|(a, left), (b, right)| right.score().total_cmp(&left.score()).then(a.cmp(b)));
        ranked.truncate(limit);
        let matches = ranked
            .into_iter()
            .map(|(address, overlap)| Match {
                function: self.entries[&address].function.clone(),
                score: overlap.score(),
                evidence: self.evidence(&wanted, &overlap, &self.entries[&address]),
            })
            .collect();
        passed(deadline)?;
        Ok(Report {
            matches,
            failures: self.failures.clone(),
        })
    }

    /// Compares a function with the amounts `wanted`, which weigh `alone` in each feature.
    fn overlap(&self, wanted: &[f32], alone: [f64; FEATURES.len()], candidate: &Entry) -> Overlap {
        let mut overlap = Overlap {
            common: [0.0; FEATURES.len()],
            union: alone,
        };
        for (token, amount) in &candidate.amounts {
            let token = *token as usize;
            let (feature, weight) = (self.tokens.list[token].0, self.weights[token]);
            let common = amount.min(wanted[token]);
            overlap.common[feature] += weight * f64::from(common);
            overlap.union[feature] += weight * f64::from(amount - common);
        }
        overlap
    }

    fn evidence(&self, wanted: &[f32], overlap: &Overlap, candidate: &Entry) -> Vec<Evidence> {
        let whole: f64 = overlap.union.iter().sum();
        let mut shared: [Vec<(f64, &str)>; FEATURES.len()] = Default::default();
        for (token, amount) in &candidate.amounts {
            let token = *token as usize;
            let common = amount.min(wanted[token]);
            if common != 0.0 {
                let (feature, text) = &self.tokens.list[token];
                shared[*feature].push((self.weights[token] * f64::from(common), text));
            }
        }
        let features = FEATURES.iter().zip(shared).enumerate();
        features
            .map(|(at, ((feature, _), mut shared))| {
                shared.sort_by(|a, b| b.0.total_cmp(&a.0).then(a.1.cmp(b.1)));
                Evidence {
                    feature,
                    weight: ratio(overlap.union[at], whole),
                    similarity: ratio(overlap.common[at], overlap.union[at]),
                    shared: shared
                        .iter()
                        .take(16)
                        .map(|(_, text)| (*text).to_owned())
                        .collect(),
                }
            })
            .collect()
    }
}

/// The functions of two binaries by tokens that have the same numbers in both.
pub(crate) struct Joined {
    /// The tokens of each function, and how much there is of each.
    pub(crate) amounts: [BTreeMap<u64, Vec<(u32, f32)>>; 2],
    /// What each token counts among the functions of both.
    pub(crate) weights: Vec<f64>,
}

impl Joined {
    pub(crate) fn of(first: &Index, second: &Index) -> Self {
        let amounts = |index: &Index, number: &dyn Fn(u32) -> u32| {
            let entries = index.entries.iter();
            entries
                .map(|(addr, entry)| {
                    let amounts = entry.amounts.iter();
                    let amounts = amounts.map(|(token, amount)| (number(*token), *amount));
                    (*addr, amounts.collect())
                })
                .collect()
        };
        let (mut having, mut tokens) = (first.having(), first.tokens.list.clone());
        let numbers: Vec<u32> = std::iter::zip(&second.tokens.list, second.having())
            .map(|(token, count)| match first.tokens.numbers.get(token) {
                Some(number) => {
                    having[*number as usize] += count;
                    *number
                }
                None => {
                    having.push(count);
                    tokens.push(token.clone());
                    tokens.len() as u32 - 1
                }
            })
            .collect();
        let functions = first.entries.len() + second.entries.len();
        Self {
            amounts: [
                amounts(first, &|token| token),
                amounts(second, &|token| numbers[token as usize]),
            ],
            weights: std::iter::zip(tokens, having)
                .map(|((feature, _), having)| weight(feature, having, functions))
                .collect(),
        }
    }
}

/// The weight of what two functions both have, and of what either has, for each feature.
struct Overlap {
    common: [f64; FEATURES.len()],
    union: [f64; FEATURES.len()],
}

impl Overlap {
    fn score(&self) -> f64 {
        ratio(self.common.iter().sum(), self.union.iter().sum())
    }
}

fn ratio(part: f64, whole: f64) -> f64 {
    if whole == 0.0 { 0.0 } else { part / whole }
}

/// Adds to each function what the functions around it in the call graph refer to.
fn add_surroundings(
    entries: &mut BTreeMap<u64, Entry>,
    tokens: &mut Tokens,
    References {
        called, callers, ..
    }: &References,
) {
    let telling: BTreeMap<u64, Vec<u32>> = entries
        .iter()
        .map(|(addr, entry)| {
            let numbers = entry.amounts.iter().map(|(token, _)| *token);
            let telling = numbers.filter(|token| {
                matches!(tokens.list[*token as usize].0, CALLS | CONSTANTS | STRINGS)
            });
            (*addr, telling.collect())
        })
        .collect();
    let none = BTreeSet::new();
    let mut numbers = FxHashMap::default();
    for (addr, entry) in entries {
        let callers = callers.get(addr).unwrap_or(&none);
        let callers = (callers.len() <= MOST_CALLERS).then_some(callers);
        let called = called.get(addr).unwrap_or(&none);
        let around: [(usize, Vec<&u64>); 2] = [
            (NEARBY, std::iter::once(addr).chain(called).collect()),
            (CALLERS, callers.into_iter().flatten().collect()),
        ];
        for (feature, functions) in around {
            let found: BTreeSet<u32> = functions
                .into_iter()
                .filter_map(|function| telling.get(function))
                .flatten()
                .map(|token| {
                    *numbers.entry((feature, *token)).or_insert_with(|| {
                        let text = tokens.list[*token as usize].1.clone();
                        tokens.number((feature, text))
                    })
                })
                .collect();
            entry
                .amounts
                .extend(found.into_iter().map(|token| (token, 1.0)));
        }
    }
}

fn increment(counts: &mut Counts, feature: usize, token: impl Into<Cow<'static, str>>) {
    *counts.entry((feature, token.into())).or_default() += 1;
}

/// The tokens that the statements and the prototype of a function give.
fn counts(ir: &FunctionIr) -> Counts {
    let mut counts = Counts::new();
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
            increment(&mut counts, CFG, "edge");
        }
    }
    if !headers.is_empty() {
        counts.insert((CFG, "loop".into()), headers.len() as u64);
    }
    for (at, block) in ir.code.blocks.iter().enumerate() {
        increment(&mut counts, CFG, "block");
        increment(
            &mut counts,
            CFG,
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
            increment(&mut counts, OPERATIONS, operation);
            for operand in statement.operands() {
                expression(operand, &mut counts);
            }
        }
    }
    let laid_out = |ty: &CType| ty.by_layout(&ir.types.structures);
    let types: Vec<String> = crate::service::parameters(ir)
        .iter()
        .map(|(_, ty)| laid_out(ty).to_string())
        .collect();
    increment(
        &mut counts,
        PROTOTYPE,
        format!("parameters:{}", types.len()),
    );
    for ty in types {
        increment(&mut counts, PROTOTYPE, ty);
    }
    let returned = laid_out(&ir.declaration.ret_type);
    increment(&mut counts, PROTOTYPE, format!("returns {returned}"));
    if ir.declaration.variadic {
        increment(&mut counts, PROTOTYPE, "variadic");
    }
    counts
}

/// The constants of a function, each with whether it may be an address.
fn constants(ir: &FunctionIr) -> BTreeSet<(u64, bool)> {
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

fn numbers(constants: &BTreeSet<(u64, bool)>, image: &Image) -> BTreeSet<u64> {
    constants
        .iter()
        .filter(|(value, place)| !place || image.section_at(*value).is_none())
        .map(|(value, _)| *value)
        .collect()
}

fn expression(root: &Expr, counts: &mut Counts) {
    let mut pending = vec![root];
    while let Some(expression) = pending.pop() {
        match expression {
            Expr::Bin { op, .. } => increment(counts, OPERATIONS, format!("binary:{op:?}")),
            Expr::Apply { op, .. } => increment(counts, OPERATIONS, format!("apply:{op:?}")),
            Expr::Load { .. } => increment(counts, OPERATIONS, "load"),
            Expr::SignExtend { .. } => increment(counts, OPERATIONS, "signExtend"),
            Expr::Select(_) => increment(counts, OPERATIONS, "select"),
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
        assert_eq!(numbers(&constants(&ir), &image), BTreeSet::from([4, 100]));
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
        let original = counts(&ir);
        assert_eq!(original[&(CFG, "loop".into())], 1);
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
        assert_eq!(original, counts(&ir));
    }
}
