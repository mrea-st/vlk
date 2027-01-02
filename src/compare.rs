//! Function comparison and conservative annotation transfer between program versions.

mod pairing;
mod transfer;

pub use transfer::{Item as AnnotationTransfer, Report as TransferReport};

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::time::Instant;
use vlk_arch::arch::RegisterIndex;

use serde::Serialize;

use crate::deadline::passed;
use crate::error::Result;
use crate::loader::{Function, Source};
use crate::project::Target;
use crate::service::{Binary, Printing};
use crate::similar;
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
    shown: Shown,
    constants: BTreeSet<u64>,
    strings: BTreeSet<String>,
    calls: BTreeSet<u64>,
    code: Option<String>,
    bytes: Option<Vec<u8>>,
}

/// What a comparison reads of the analysis of a function, if there is one.
#[derive(Default)]
struct Shown {
    hash: Option<String>,
    blocks: String,
    block_starts: Vec<u64>,
    layout: Option<StorageLayout>,
    origins: Vec<Target>,
    own: Option<similar::Own>,
}

#[derive(PartialEq)]
struct StorageLayout {
    convention: Convention,
    parameters: Vec<(RegisterIndex, CType)>,
    stack_parameters: Vec<(i64, u64, usize, CType)>,
    result: CType,
    variadic: bool,
}

/// What a comparison reads of one binary.
pub(crate) struct Snapshot {
    source: Source,
    project_path: Option<PathBuf>,
    entries: Vec<Entry>,
    references: Vec<Xref>,
    /// Why the functions that have no analysis or no C have none, by address.
    failures: BTreeMap<u64, String>,
    isa: Isa,
    data_targets: BTreeSet<u64>,
    index: similar::Index,
}

impl Shown {
    /// The variables an annotation can name are found where annotations are to be carried.
    fn of(ir: &crate::ir::FunctionIr, carry: bool) -> Self {
        let laid_out = |ty: &CType| ty.by_layout(&ir.types.structures);
        let layout = StorageLayout {
            convention: ir.declaration.convention,
            parameters: ir
                .declaration
                .params
                .iter()
                .map(|parameter| (parameter.index, laid_out(&parameter.ty)))
                .collect(),
            stack_parameters: ir
                .declaration
                .stack_params
                .iter()
                .map(|parameter| {
                    (
                        parameter.offset,
                        parameter.size,
                        parameter.position,
                        laid_out(&parameter.ty),
                    )
                })
                .collect(),
            result: laid_out(&ir.declaration.ret_type),
            variadic: ir.declaration.variadic,
        };
        let origins = if carry {
            crate::project::origins(ir)
        } else {
            Vec::new()
        };
        Self {
            hash: Some(crate::shape::shape_hash(ir)),
            blocks: ir.render(),
            block_starts: ir.code.blocks.iter().map(|block| block.start).collect(),
            layout: Some(layout),
            origins: origins.into_iter().map(|origin| origin.target).collect(),
            own: Some(similar::Own::of(ir)),
        }
    }
}

impl Snapshot {
    pub(crate) fn read(
        binary: &mut Binary,
        carry: bool,
        deadline: Option<Instant>,
    ) -> Result<Self> {
        binary.refresh_project(deadline)?;
        let mut snapshot = Self {
            source: binary.source().clone(),
            project_path: binary.project_path().map(Path::to_owned),
            entries: Vec::new(),
            references: Vec::new(),
            failures: BTreeMap::new(),
            isa: binary.image().isa,
            data_targets: BTreeSet::new(),
            index: similar::Index::default(),
        };
        let index = binary.navigation(deadline)?;
        snapshot.references = index.xrefs.clone();
        for failure in &index.failures {
            snapshot
                .failures
                .insert(failure.function, failure.error.clone());
        }
        // Use binary names, not names supplied by the annotations being transferred.
        let references = similar::References::of(index, &BTreeMap::new());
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
        let addresses = binary.code_functions();
        let functions: Vec<_> = addresses
            .iter()
            .map(|addr| binary.image().functions[addr].clone())
            .collect();
        let decodes_strings = binary.decodes_strings();
        let printing = Printing {
            string_decoding: decodes_strings,
            instruction_addresses: false,
        };
        let shown = Mutex::new(BTreeMap::new());
        let rendered = binary.print_with(printing, |binary| {
            binary.decompile_all(&addresses, deadline, &|addr, analysis| {
                let seen = Shown::of(&analysis.ir, carry);
                shown.lock().expect("comparison lock").insert(addr, seen);
            })
        })?;
        let mut analyzed = Vec::with_capacity(functions.len());
        let mut shown = shown.into_inner().expect("comparison lock");
        for (function, code) in std::iter::zip(functions, rendered) {
            passed(deadline)?;
            let bytes = function.size.and_then(|size| {
                binary
                    .image()
                    .read_vaddr(function.addr, size)
                    .map(<[u8]>::to_vec)
            });
            let mut shown = shown.remove(&function.addr).unwrap_or_default();
            let own = shown.own.take();
            let mut entry = Entry {
                shown,
                constants: own
                    .as_ref()
                    .map(|own| own.numbers(binary.image()))
                    .unwrap_or_default(),
                strings: strings.remove(&function.addr).unwrap_or_default(),
                calls: calls.remove(&function.addr).unwrap_or_default(),
                function,
                code: None,
                bytes,
            };
            match code {
                Ok(unit) => entry.code = Some(unit.code()),
                Err(error) => {
                    let failure = snapshot.failures.entry(entry.function.addr);
                    failure.or_insert_with(|| error.to_string());
                }
            }
            if let Some(own) = own {
                analyzed.push((entry.function.clone(), own));
            }
            snapshot.entries.push(entry);
        }
        snapshot.index = similar::Index::of(analyzed, references, binary.image());
        passed(deadline)?;
        Ok(snapshot)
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

/// Compares loaded binaries and optionally copies annotations into the second project.
/// Existing destination targets are always preserved. Ambiguous evidence stays unmatched.
pub fn compare(
    first: &mut Binary,
    second: &mut Binary,
    carry: bool,
    deadline: Option<Instant>,
) -> Result<Report> {
    let left = Snapshot::read(first, carry, deadline)?;
    let right = Snapshot::read(second, carry, deadline)?;
    finish(&left, &right, second, carry, deadline)
}

/// Pairs the functions of two snapshots: by name, then, where both are of
/// one instruction set, by shape and by what they have in common.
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
            |entry| match &entry.shown.hash {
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
        pairing::similar_pairs(left, right, &mut pairs, deadline)?;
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
            block_diff: diff(&first_entry.shown.blocks, &second_entry.shown.blocks),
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
    let paired: BTreeSet<usize> = pairs.iter().map(|pair| pair.first).collect();
    for (at, entry) in left.entries.iter().enumerate() {
        if !paired.contains(&at) {
            report.only_first.push(entry.function.clone());
        }
    }
    let paired: BTreeSet<usize> = pairs.iter().map(|pair| pair.second).collect();
    for (at, entry) in right.entries.iter().enumerate() {
        if !paired.contains(&at) {
            report.only_second.push(entry.function.clone());
        }
    }
    for (side, snapshot) in [("first", left), ("second", right)] {
        for (addr, error) in &snapshot.failures {
            report.failures.push(format!("{side}: 0x{addr:x}: {error}"));
        }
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
