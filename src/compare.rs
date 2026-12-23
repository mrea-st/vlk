//! Function comparison and conservative annotation transfer between program versions.

mod transfer;

pub use transfer::{Item as AnnotationTransfer, Report as TransferReport};

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::time::Instant;

use serde::Serialize;

use crate::deadline::passed;
use crate::error::Result;
use crate::ir::Expr;
use crate::loader::Function;
use crate::project::Target;
use crate::service::Binary;
use crate::target::Isa;
use crate::types::{CType, Convention};
use crate::xrefs::Xref;

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
pub struct FunctionMatch {
    pub first: Function,
    pub second: Function,
    pub rule: &'static str,
    /// Agreement of the matching evidence, from zero to one.
    pub similarity: f64,
    /// A unified replacement hunk of the printed C, or empty for equal text.
    pub c_diff: String,
    pub block_diff: String,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
pub struct Report {
    /// Matched functions whose bytes or printed C differ, in original address order.
    pub changed: Vec<FunctionMatch>,
    /// Matched functions with equal bytes and printed C on the same architecture.
    pub identical: Vec<FunctionMatch>,
    /// Unmatched original functions, including ambiguous candidates.
    pub only_first: Vec<Function>,
    /// Unmatched updated functions, including ambiguous candidates.
    pub only_second: Vec<Function>,
    pub failures: Vec<String>,
    pub transfer: Option<TransferReport>,
}

struct Entry {
    function: Function,
    hash: Option<String>,
    constants: BTreeSet<u64>,
    strings: BTreeSet<String>,
    calls: BTreeSet<u64>,
    code: Option<String>,
    blocks: String,
    block_starts: Vec<u64>,
    bytes: Option<Vec<u8>>,
    layout: Option<StorageLayout>,
    origins: Vec<Target>,
}

#[derive(PartialEq)]
struct StorageLayout {
    convention: Convention,
    parameters: Vec<(u16, CType)>,
    stack_parameters: Vec<(i64, u64, usize, CType)>,
    result: CType,
    variadic: bool,
}

/// What a comparison reads of one binary.
pub(crate) struct Snapshot {
    path: PathBuf,
    project_path: PathBuf,
    entries: Vec<Entry>,
    references: Vec<Xref>,
    failures: Vec<String>,
    isa: Isa,
    data_targets: BTreeSet<u64>,
}

impl Entry {
    fn record_analysis(&mut self, ir: &crate::ir::FunctionIr) {
        self.hash = Some(crate::shape::shape_hash(ir));
        self.blocks = ir.render();
        self.layout = Some(StorageLayout {
            convention: ir.convention,
            parameters: ir
                .params
                .iter()
                .map(|parameter| (parameter.index, parameter.ty.clone()))
                .collect(),
            stack_parameters: ir
                .stack_params
                .iter()
                .map(|parameter| {
                    (
                        parameter.offset,
                        parameter.size,
                        parameter.position,
                        parameter.ty.clone(),
                    )
                })
                .collect(),
            result: ir.ret_type.clone(),
            variadic: ir.variadic,
        });
        for origin in crate::project::origins(ir) {
            if let Ok(target) = serde_json::from_value(origin["target"].clone()) {
                self.origins.push(target);
            }
        }
        for block in &ir.blocks {
            self.block_starts.push(block.start);
            for statement in &block.stmts {
                for operand in statement.operands() {
                    constants(operand, &mut self.constants);
                }
            }
        }
    }
}

impl Snapshot {
    pub(crate) fn read(binary: &mut Binary, deadline: Option<Instant>) -> Result<Self> {
        binary.refresh_project(deadline)?;
        binary.set_string_decoding(true);
        binary.set_instruction_addresses(false);
        let mut snapshot = Self {
            path: binary.path().to_owned(),
            project_path: binary.project_path().to_owned(),
            entries: Vec::new(),
            references: Vec::new(),
            failures: Vec::new(),
            isa: binary.image().isa,
            data_targets: BTreeSet::new(),
        };
        let index = binary.navigation(deadline)?;
        snapshot.references = index.xrefs.clone();
        for failure in &index.failures {
            snapshot
                .failures
                .push(format!("0x{:x}: {}", failure.function, failure.error));
        }
        let mut strings = BTreeMap::<u64, BTreeSet<String>>::new();
        for literal in index.strings() {
            for reference in index.references(literal) {
                strings
                    .entry(reference.function)
                    .or_default()
                    .insert(literal.text.clone());
            }
        }
        let mut calls = BTreeMap::<u64, BTreeSet<u64>>::new();
        for reference in &snapshot.references {
            if reference.kind.call() {
                calls
                    .entry(reference.function)
                    .or_default()
                    .insert(reference.target);
            }
            if binary
                .image()
                .section_at(reference.target)
                .is_some_and(|section| section.loaded && !section.executable)
            {
                snapshot.data_targets.insert(reference.target);
            }
        }
        // Use binary names, not names supplied by the annotations being transferred.
        let addresses = binary.code_functions();
        let functions: Vec<_> = addresses
            .iter()
            .map(|addr| binary.image().functions[addr].clone())
            .collect();
        let rendered = binary.decompile_many(&addresses, deadline)?;
        binary.prepare_analyses(&addresses, deadline)?;
        for (function, code) in std::iter::zip(functions, rendered) {
            passed(deadline)?;
            let bytes = function.size.and_then(|size| {
                binary
                    .image()
                    .read_vaddr(function.addr, size)
                    .map(<[u8]>::to_vec)
            });
            let mut entry = Entry {
                hash: None,
                constants: BTreeSet::new(),
                strings: strings.remove(&function.addr).unwrap_or_default(),
                calls: calls.remove(&function.addr).unwrap_or_default(),
                function,
                code: None,
                blocks: String::new(),
                block_starts: Vec::new(),
                bytes,
                layout: None,
                origins: Vec::new(),
            };
            match binary.analysis(entry.function.addr, deadline) {
                Ok(analysis) => entry.record_analysis(&analysis.ir),
                Err(error) => snapshot
                    .failures
                    .push(format!("0x{:x}: {error}", entry.function.addr)),
            }
            entry
                .constants
                .retain(|value| binary.image().section_at(*value).is_none());
            match code {
                Ok(unit) => entry.code = Some(unit.code()),
                Err(error) => snapshot
                    .failures
                    .push(format!("0x{:x}: {error}", entry.function.addr)),
            }
            snapshot.entries.push(entry);
        }
        passed(deadline)?;
        Ok(snapshot)
    }
}

fn constants(expression: &Expr, values: &mut BTreeSet<u64>) {
    if let Expr::Const(value, _) = expression {
        values.insert(*value);
    }
    for child in crate::ir::visit::children(expression) {
        constants(child, values);
    }
}

fn names(function: &Function) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    for name in function.name.iter().chain(&function.aliases) {
        names.insert(crate::loader::demangle_name(name));
    }
    names
}

struct Pair {
    first: usize,
    second: usize,
    rule: &'static str,
    similarity: f64,
}

fn unique_pairs(
    first: &Snapshot,
    second: &Snapshot,
    pairs: &mut Vec<Pair>,
    rule: &'static str,
    keys: impl Fn(&Entry) -> BTreeSet<String>,
    deadline: Option<Instant>,
) -> Result<()> {
    let used_first: BTreeSet<_> = pairs.iter().map(|pair| pair.first).collect();
    let used_second: BTreeSet<_> = pairs.iter().map(|pair| pair.second).collect();
    let mut by_key = BTreeMap::<String, BTreeSet<usize>>::new();
    for (at, entry) in second.entries.iter().enumerate() {
        if used_second.contains(&at) {
            continue;
        }
        for key in keys(entry) {
            by_key.entry(key).or_default().insert(at);
        }
    }
    let mut candidates = Vec::new();
    let mut incoming = BTreeMap::<usize, usize>::new();
    for (first_index, left) in first.entries.iter().enumerate() {
        passed(deadline)?;
        if used_first.contains(&first_index) {
            continue;
        }
        let mut found = BTreeSet::<usize>::new();
        for key in keys(left) {
            if let Some(matches) = by_key.get(&key) {
                found.extend(matches);
            }
        }
        for second_index in &found {
            *incoming.entry(*second_index).or_default() += 1;
        }
        if found.len() == 1 {
            candidates.push((first_index, *found.first().expect("one candidate exists")));
        }
    }
    for (first_index, second_index) in candidates {
        if incoming.get(&second_index) == Some(&1) {
            pairs.push(Pair {
                first: first_index,
                second: second_index,
                rule,
                similarity: 1.0,
            });
        }
    }
    Ok(())
}

fn features(snapshot: &Snapshot, at: usize, pairs: &[Pair], first: bool) -> BTreeSet<String> {
    let entry = &snapshot.entries[at];
    let mut features = BTreeSet::new();
    for text in &entry.strings {
        features.insert(format!("string:{text}"));
    }
    for value in &entry.constants {
        if *value > 16 && *value != u64::MAX {
            features.insert(format!("constant:{value}"));
        }
    }
    for (index, pair) in pairs.iter().enumerate() {
        let matched = if first { pair.first } else { pair.second };
        let neighbour = &snapshot.entries[matched];
        if entry.calls.contains(&neighbour.function.addr) {
            features.insert(format!("callee:{index}"));
        }
        if neighbour.calls.contains(&entry.function.addr) {
            features.insert(format!("caller:{index}"));
        }
    }
    features
}

fn context_pairs(
    first: &Snapshot,
    second: &Snapshot,
    pairs: &mut Vec<Pair>,
    deadline: Option<Instant>,
) -> Result<()> {
    loop {
        passed(deadline)?;
        let left: Vec<_> = (0..first.entries.len())
            .map(|at| features(first, at, pairs, true))
            .collect();
        let right: Vec<_> = (0..second.entries.len())
            .map(|at| features(second, at, pairs, false))
            .collect();
        let mut scores = Vec::new();
        for (first_index, lhs) in left.iter().enumerate() {
            passed(deadline)?;
            if pairs.iter().any(|pair| pair.first == first_index)
                || first.entries[first_index].hash.is_none()
            {
                continue;
            }
            for (second_index, rhs) in right.iter().enumerate() {
                if pairs.iter().any(|pair| pair.second == second_index)
                    || second.entries[second_index].hash.is_none()
                {
                    continue;
                }
                let common: Vec<_> = lhs.intersection(rhs).collect();
                let shared_string = common.iter().any(|value| value.starts_with("string:"));
                let shared_neighbours = common
                    .iter()
                    .filter(|value| value.starts_with("caller:") || value.starts_with("callee:"))
                    .count();
                if common.len() < 2 || (!shared_string && shared_neighbours < 2) {
                    continue;
                }
                let union = lhs.union(rhs).count();
                let score = common.len() as f64 / union.max(1) as f64;
                if score >= 0.55 {
                    scores.push((first_index, second_index, score));
                }
            }
        }
        let mut added = Vec::new();
        for &(first_index, second_index, score) in &scores {
            let ambiguous =
                scores
                    .iter()
                    .any(|&(other_first_index, other_second_index, other_score)| {
                        (other_first_index == first_index || other_second_index == second_index)
                            && (other_first_index, other_second_index)
                                != (first_index, second_index)
                            && other_score + 0.15 > score
                    });
            if !ambiguous {
                added.push(Pair {
                    first: first_index,
                    second: second_index,
                    rule: "references",
                    similarity: score,
                });
            }
        }
        if added.is_empty() {
            return Ok(());
        }
        pairs.extend(added);
    }
}

/// Compares loaded binaries and optionally copies annotations into the second project.
/// Existing destination targets are always preserved. Ambiguous evidence stays unmatched.
pub fn compare(
    first: &mut Binary,
    second: &mut Binary,
    carry: bool,
    deadline: Option<Instant>,
) -> Result<Report> {
    let left = Snapshot::read(first, deadline)?;
    let right = Snapshot::read(second, deadline)?;
    finish(&left, &right, second, carry, deadline)
}

/// Pairs the functions of two snapshots: by name, then, where both are of
/// one instruction set, by shape and by the strings, constants and paired
/// callers and callees they share.
fn pair_functions(
    left: &Snapshot,
    right: &Snapshot,
    deadline: Option<Instant>,
) -> Result<Vec<Pair>> {
    let mut pairs = Vec::new();
    unique_pairs(
        left,
        right,
        &mut pairs,
        "name",
        |entry| names(&entry.function),
        deadline,
    )?;
    if left.isa == right.isa {
        unique_pairs(
            left,
            right,
            &mut pairs,
            "shape",
            |entry| match &entry.hash {
                Some(hash) => BTreeSet::from([format!(
                    "{hash}:{:?}:{:?}:{}",
                    entry.constants,
                    entry.strings,
                    entry.calls.len()
                )]),
                None => BTreeSet::new(),
            },
            deadline,
        )?;
        context_pairs(left, right, &mut pairs, deadline)?;
    }
    Ok(pairs)
}

/// Compares what was read of two binaries, `right` of `second`.
pub(crate) fn finish(
    left: &Snapshot,
    right: &Snapshot,
    second: &mut Binary,
    carry: bool,
    deadline: Option<Instant>,
) -> Result<Report> {
    let pairs = pair_functions(left, right, deadline)?;
    let mut report = Report {
        changed: Vec::new(),
        identical: Vec::new(),
        only_first: Vec::new(),
        only_second: Vec::new(),
        failures: Vec::new(),
        transfer: None,
    };
    for pair in &pairs {
        let first_entry = &left.entries[pair.first];
        let second_entry = &right.entries[pair.second];
        let matched = FunctionMatch {
            first: first_entry.function.clone(),
            second: second_entry.function.clone(),
            rule: pair.rule,
            similarity: pair.similarity,
            c_diff: diff(
                first_entry.code.as_deref().unwrap_or("/* C unavailable */"),
                second_entry
                    .code
                    .as_deref()
                    .unwrap_or("/* C unavailable */"),
            ),
            block_diff: diff(&first_entry.blocks, &second_entry.blocks),
        };
        if left.isa == right.isa
            && first_entry.bytes.is_some()
            && first_entry.bytes == second_entry.bytes
            && first_entry.code.is_some()
            && first_entry.code == second_entry.code
        {
            report.identical.push(matched);
        } else {
            report.changed.push(matched);
        }
    }
    report.changed.sort_by_key(|matched| matched.first.addr);
    report.identical.sort_by_key(|matched| matched.first.addr);
    for (at, entry) in left.entries.iter().enumerate() {
        if !pairs.iter().any(|pair| pair.first == at) {
            report.only_first.push(entry.function.clone());
        }
    }
    for (at, entry) in right.entries.iter().enumerate() {
        if !pairs.iter().any(|pair| pair.second == at) {
            report.only_second.push(entry.function.clone());
        }
    }
    for failure in &left.failures {
        report.failures.push(format!("first: {failure}"));
    }
    for failure in &right.failures {
        report.failures.push(format!("second: {failure}"));
    }
    passed(deadline)?;
    if carry {
        report.transfer = Some(transfer::carry(second, left, right, &pairs, deadline)?);
        second.refresh_project(deadline)?;
    }
    Ok(report)
}

// A single replacement hunk keeps memory linear even for very large functions.
fn diff(first: &str, second: &str) -> String {
    if first == second {
        return String::new();
    }
    let left: Vec<_> = first.split_inclusive('\n').collect();
    let right: Vec<_> = second.split_inclusive('\n').collect();
    let prefix = left.iter().zip(&right).take_while(|(a, b)| a == b).count();
    let suffix = left[prefix..]
        .iter()
        .rev()
        .zip(right[prefix..].iter().rev())
        .take_while(|(a, b)| a == b)
        .count();
    let mut out = format!(
        "--- first\n+++ second\n@@ -{},{} +{},{} @@\n",
        if left.len() - suffix == prefix {
            prefix
        } else {
            prefix + 1
        },
        left.len() - prefix - suffix,
        if right.len() - suffix == prefix {
            prefix
        } else {
            prefix + 1
        },
        right.len() - prefix - suffix
    );
    for (marker, lines) in [
        ("-", &left[prefix..left.len() - suffix]),
        ("+", &right[prefix..right.len() - suffix]),
    ] {
        for line in lines {
            out.push_str(marker);
            out.push_str(line);
            if !line.ends_with('\n') {
                out.push_str("\n\\ No newline at end of file\n");
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::diff;

    #[test]
    fn differences_preserve_hunk_positions_and_missing_newlines() {
        assert_eq!(
            diff("", "a\n"),
            "--- first\n+++ second\n@@ -0,0 +1,1 @@\n+a\n"
        );
        assert_eq!(
            diff("a\n", ""),
            "--- first\n+++ second\n@@ -1,1 +0,0 @@\n-a\n"
        );
        assert_eq!(
            diff("same\nbefore\nlast\n", "same\nafter\nlast\n"),
            "--- first\n+++ second\n@@ -2,1 +2,1 @@\n-before\n+after\n"
        );
        assert!(diff("a", "a\n").contains("\\ No newline at end of file"));
        assert!(diff("a", "a").is_empty());
    }
}
