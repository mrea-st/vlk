//! A session's immutable navigation index. Locations refer to lifted blocks and
//! statement ordinals, not instruction addresses.

pub mod constants;
pub(crate) mod strings;
pub mod tables;
pub mod users;

use vlk_arch::arch::RegisterIndex;

#[cfg(test)]
use strings::extract;
#[cfg(test)]
mod tests;

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::time::Instant;

use rustc_hash::FxHashMap;
use serde::{Deserialize, Serialize};

use crate::deadline::passed;
use crate::error::Result;
use crate::ir::{Call, Expr, Stmt, StmtKind};
use crate::loader::Image;
use crate::program::Program;
use crate::types::CallKind;

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, PartialOrd, Ord)]
#[serde(rename_all = "camelCase")]
pub struct Xref {
    #[serde(
        serialize_with = "crate::addr::serialize",
        deserialize_with = "crate::addr::deserialize"
    )]
    pub function: u64,
    #[serde(
        serialize_with = "crate::addr::serialize",
        deserialize_with = "crate::addr::deserialize"
    )]
    pub block: u64,
    pub statement: usize,
    #[serde(
        serialize_with = "crate::addr::serialize",
        deserialize_with = "crate::addr::deserialize"
    )]
    pub target: u64,
    pub kind: Kind,
    pub name: Option<String>,
}

impl Xref {
    /// The name `names` gives the target, or else the binary's.
    pub(crate) fn name_among<'a>(&'a self, names: &BTreeMap<u64, &'a str>) -> Option<&'a str> {
        names.get(&self.target).copied().or(self.name.as_deref())
    }
}

#[derive(Debug, Clone, Copy, Serialize, Deserialize, PartialEq, Eq, PartialOrd, Ord)]
#[serde(rename_all = "camelCase")]
pub enum Kind {
    Call,
    TailCall,
    ResolvedCall,
    CandidateCall,
    JumpTable,
    Read,
    Write,
    Address,
}

impl Kind {
    pub(crate) fn call(self) -> bool {
        matches!(self, Self::Call | Self::TailCall | Self::ResolvedCall)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Failure {
    #[serde(
        serialize_with = "crate::addr::serialize",
        deserialize_with = "crate::addr::deserialize"
    )]
    pub function: u64,
    pub error: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Encoding {
    Ascii,
    Utf8,
    Utf16le,
    Utf16be,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StringLiteral {
    #[serde(
        serialize_with = "crate::addr::serialize",
        deserialize_with = "crate::addr::deserialize"
    )]
    pub addr: u64,
    pub section: String,
    pub encoding: Encoding,
    pub text: String,
    pub bytes: usize,
}

impl StringLiteral {
    pub(crate) fn range(&self) -> std::ops::Range<u64> {
        self.addr..self.addr.saturating_add(self.bytes as u64)
    }
}

/// A string and the references to it.
#[derive(Serialize)]
pub struct ReferencedString<'a> {
    #[serde(flatten)]
    literal: &'a StringLiteral,
    xrefs: Vec<Cow<'a, Xref>>,
}

/// `xrefs` with the names of `names` in place of the binary's.
pub(crate) fn named<'a>(
    xrefs: impl IntoIterator<Item = &'a Xref>,
    names: &BTreeMap<u64, &str>,
) -> Vec<Cow<'a, Xref>> {
    xrefs
        .into_iter()
        .map(|xref| match names.get(&xref.target) {
            Some(name) => Cow::Owned(Xref {
                name: Some((*name).to_owned()),
                ..xref.clone()
            }),
            None => Cow::Borrowed(xref),
        })
        .collect()
}

pub(crate) fn string_at(image: &Image, address: u64) -> Option<String> {
    strings::at(image, address)
}

#[derive(Debug, Default, Serialize)]
pub struct Index {
    pub xrefs: Vec<Xref>,
    pub failures: Vec<Failure>,
    #[serde(skip)]
    pub constants: Vec<constants::Constant>,
    #[serde(skip)]
    incoming: BTreeMap<u64, Vec<usize>>,
    #[serde(skip)]
    outgoing: BTreeMap<u64, Vec<usize>>,
    #[serde(skip)]
    strings: Vec<StringLiteral>,
}

impl Index {
    fn new(
        xrefs: Vec<Xref>,
        failures: Vec<Failure>,
        strings: Vec<StringLiteral>,
        constants: Vec<constants::Constant>,
    ) -> Self {
        let mut index = Self {
            xrefs,
            failures,
            strings,
            constants,
            ..Self::default()
        };
        for (at, xref) in index.xrefs.iter().enumerate() {
            index.incoming.entry(xref.target).or_default().push(at);
            index.outgoing.entry(xref.function).or_default().push(at);
        }
        index
    }

    /// The references to the addresses of `range`, by address.
    pub(crate) fn into(&self, range: std::ops::Range<u64>) -> impl Iterator<Item = &Xref> {
        let found = (!range.is_empty()).then(|| self.incoming.range(range));
        found
            .into_iter()
            .flatten()
            .flat_map(|(_, refs)| refs)
            .map(|at| &self.xrefs[*at])
    }

    pub(crate) fn references(&self, literal: &StringLiteral) -> impl Iterator<Item = &Xref> {
        self.into(literal.range())
    }

    pub(crate) fn referenced<'a>(
        &'a self,
        literal: &'a StringLiteral,
        names: &BTreeMap<u64, &str>,
    ) -> ReferencedString<'a> {
        ReferencedString {
            literal,
            xrefs: named(self.references(literal), names),
        }
    }

    fn function(
        program: &Program,
        import_slots: &FxHashMap<&str, Vec<u64>>,
        function: &crate::loader::Function,
        deadline: Option<Instant>,
    ) -> Result<Self> {
        let image = program.image();
        passed(deadline)?;
        let mut index = Self::default();
        let blocks = match crate::analysis::navigation::blocks(program, function) {
            Ok(blocks) => blocks,
            Err(error) => {
                index.failures.push(Failure {
                    function: function.addr,
                    error: error.to_string(),
                });
                return Ok(index);
            }
        };
        let entries = crate::lift::known_registers::constants(&blocks, image);
        for (block, mut values) in std::iter::zip(&blocks, entries) {
            for (statement, stmt) in block.stmts.iter().enumerate() {
                let mut add = |target, kind| {
                    index.xrefs.push(Xref {
                        function: function.addr,
                        block: block.start,
                        statement,
                        target,
                        kind,
                        name: name(image, target),
                    })
                };
                add_call_references(stmt, image, import_slots, &values, &mut add);
                let at = stmt.at.unwrap_or(block.start);
                constants::of_statement(stmt, &values, &mut |value| {
                    // A 32-bit machine extends its negative numbers only here.
                    let value = if crate::arch::pointer_bytes(image.isa) == 4
                        && i32::try_from(value as i64).is_ok()
                    {
                        value & u64::from(u32::MAX)
                    } else {
                        value
                    };
                    index.constants.push(constants::Constant {
                        instruction: at,
                        value,
                        function: function.addr,
                    });
                });
                if let StmtKind::Switch { cases, default, .. } = &stmt.kind {
                    for target in cases.iter().map(|(_, target)| target).chain(default) {
                        add(*target, Kind::JumpTable);
                    }
                }
                if let StmtKind::Store { addr, value, .. } = &stmt.kind {
                    let addr = crate::lift::known_registers::resolve(addr, &values);
                    add_expression_references(&addr, Kind::Write, image, &mut add);
                    add_expression_references(
                        &crate::lift::known_registers::resolve(value, &values),
                        Kind::Address,
                        image,
                        &mut add,
                    );
                } else {
                    for operand in stmt.operands() {
                        add_expression_references(
                            &crate::lift::known_registers::resolve(operand, &values),
                            Kind::Address,
                            image,
                            &mut add,
                        );
                    }
                }
                crate::lift::known_registers::advance(stmt, &mut values);
            }
        }
        passed(deadline)?;
        Ok(index)
    }

    pub(crate) fn build(program: &Program, deadline: Option<Instant>) -> Result<Self> {
        let image = program.image();
        let mut import_slots = FxHashMap::<&str, Vec<u64>>::default();
        for (slot, name) in &image.imports {
            import_slots.entry(name).or_default().push(*slot);
        }
        let functions: Vec<_> = image
            .functions
            .values()
            .filter(|function| image.has_code(function.addr))
            .collect();
        let results = crate::parallel::map(&functions, |function| {
            Self::function(program, &import_slots, function, deadline)
        });
        let mut xrefs = Vec::new();
        let mut failures = Vec::new();
        let mut constants = Vec::new();
        for result in results {
            let mut function = result?;
            xrefs.append(&mut function.xrefs);
            failures.append(&mut function.failures);
            constants.append(&mut function.constants);
        }
        // The short functions that may set a virtual table were lifted for this; what is
        // decompiled later lifts again.
        program.facts().lifts.clear();
        passed(deadline)?;
        xrefs.sort();
        xrefs.dedup();
        constants.sort();
        constants.dedup();
        let strings = strings::strings(image, &xrefs);
        let index = Self::new(xrefs, failures, strings, constants);
        passed(deadline)?;
        Ok(index)
    }

    #[must_use]
    pub fn to(&self, target: u64) -> Vec<&Xref> {
        self.incoming
            .get(&target)
            .into_iter()
            .flatten()
            .map(|at| &self.xrefs[*at])
            .collect()
    }

    #[must_use]
    pub fn from(&self, function: u64) -> Vec<&Xref> {
        self.outgoing
            .get(&function)
            .into_iter()
            .flatten()
            .map(|at| &self.xrefs[*at])
            .collect()
    }

    #[must_use]
    pub fn strings(&self) -> &[StringLiteral] {
        &self.strings
    }

    /// The string that starts at `address`.
    pub(crate) fn string_at(&self, address: u64) -> Option<&str> {
        let end = self
            .strings
            .partition_point(|literal| literal.addr <= address);
        let literal = self.strings[..end].last()?;
        (literal.addr == address).then_some(literal.text.as_str())
    }

    fn neighbors(&self, function: u64, callers: bool) -> BTreeSet<u64> {
        let index = if callers {
            &self.incoming
        } else {
            &self.outgoing
        };
        index
            .get(&function)
            .into_iter()
            .flatten()
            .map(|at| &self.xrefs[*at])
            .filter(|xref| xref.kind.call())
            .map(|xref| if callers { xref.function } else { xref.target })
            .collect()
    }

    /// Breadth-first traversal; depth zero returns no neighbors.
    #[must_use]
    pub fn graph(&self, function: u64, callers: bool, depth: usize) -> Vec<u64> {
        let mut seen = BTreeSet::from([function]);
        let mut emitted = BTreeSet::new();
        let mut pending = VecDeque::from([(function, 0usize)]);
        let mut result = Vec::new();
        while let Some((node, distance)) = pending.pop_front() {
            if distance >= depth {
                continue;
            }
            for next in self.neighbors(node, callers) {
                if emitted.insert(next) {
                    result.push(next);
                }
                if seen.insert(next) {
                    pending.push_back((next, distance + 1));
                }
            }
        }
        result
    }

    /// A shortest call path, including both endpoints; empty when unreachable.
    #[must_use]
    pub fn path(&self, from: u64, to: u64, depth: usize) -> Vec<u64> {
        let mut previous = BTreeMap::from([(from, from)]);
        let mut pending = VecDeque::from([(from, 0usize)]);
        while let Some((node, distance)) = pending.pop_front() {
            if node == to {
                let mut result = vec![node];
                let mut at = node;
                while at != from {
                    at = previous[&at];
                    result.push(at);
                }
                result.reverse();
                return result;
            }
            if distance >= depth {
                continue;
            }
            for next in self.neighbors(node, false) {
                if let std::collections::btree_map::Entry::Vacant(entry) = previous.entry(next) {
                    entry.insert(node);
                    pending.push_back((next, distance + 1));
                }
            }
        }
        Vec::new()
    }
}

fn name(image: &Image, target: u64) -> Option<String> {
    image
        .imports
        .get(&target)
        .cloned()
        .or_else(|| image.functions.get(&target).and_then(|f| f.name.clone()))
        .or_else(|| image.data_symbols.get(&target).cloned())
}

fn add_call_references(
    stmt: &Stmt,
    image: &Image,
    import_slots: &FxHashMap<&str, Vec<u64>>,
    values: &FxHashMap<RegisterIndex, Expr>,
    add: &mut impl FnMut(u64, Kind),
) {
    let Some(Call {
        target,
        kind,
        through,
        via,
        ..
    }) = stmt.call()
    else {
        return;
    };
    let resolved = if *kind == CallKind::Tail {
        Kind::TailCall
    } else {
        Kind::ResolvedCall
    };
    if let Some(target) = target {
        add(
            *target,
            if *kind == CallKind::Tail {
                Kind::TailCall
            } else if via.is_some() {
                Kind::ResolvedCall
            } else {
                Kind::Call
            },
        );
        // Linkage stubs name the same import as their slot.
        // Keep the stub edge as well as the import use.
        if let Some(function) = image.functions.get(target)
            && function.is_import_stub()
            && let Some(name) = &function.name
        {
            for slot in import_slots.get(name.as_str()).into_iter().flatten() {
                add(*slot, Kind::ResolvedCall);
            }
        }
    } else if let Some(through) = through {
        match &crate::lift::known_registers::resolve(through, values) {
            Expr::Const(target, _) => add(image.code_address(*target), resolved),
            Expr::Load { addr, .. } => {
                if let Expr::Const(slot, _) = addr.as_ref()
                    && image.imports.contains_key(slot)
                {
                    add(*slot, resolved);
                }
            }
            _ => {}
        }
    }
    if let Some(via) = via {
        if via.table == crate::ir::Table::Pointer {
            add(via.slot, Kind::Read);
        }
        for target in &via.candidates {
            add(*target, Kind::CandidateCall);
        }
    }
}

fn add_expression_references(
    expr: &Expr,
    kind: Kind,
    image: &Image,
    add: &mut impl FnMut(u64, Kind),
) {
    match expr {
        // What is read or written is an address, however it was formed.
        Expr::Const(addr, _)
            if (kind != Kind::Address || expr.place().is_some())
                && (image.section_at(*addr).is_some() || image.imports.contains_key(addr)) =>
        {
            // A pointer to a function also holds the mode its code runs in.
            let code = image.code_address(*addr);
            let function = kind == Kind::Address && image.functions.contains_key(&code);
            add(if function { code } else { *addr }, kind)
        }
        Expr::Load { addr, .. } => add_expression_references(addr, Kind::Read, image, add),
        _ => {
            for child in crate::ir::visit::children(expr) {
                add_expression_references(child, Kind::Address, image, add);
            }
        }
    }
}

/// The parts of an index the cache file holds.
#[derive(Serialize, Deserialize)]
pub(crate) struct SavedIndex<'a> {
    xrefs: Cow<'a, [Xref]>,
    failures: Cow<'a, [Failure]>,
    strings: Cow<'a, [StringLiteral]>,
    constants: Cow<'a, [constants::Constant]>,
}

impl<'a> SavedIndex<'a> {
    pub(crate) fn capture(index: &'a Index) -> Self {
        Self {
            xrefs: Cow::Borrowed(&index.xrefs),
            failures: Cow::Borrowed(&index.failures),
            strings: Cow::Borrowed(&index.strings),
            constants: Cow::Borrowed(&index.constants),
        }
    }

    pub(crate) fn restore(self) -> Index {
        Index::new(
            self.xrefs.into_owned(),
            self.failures.into_owned(),
            self.strings.into_owned(),
            self.constants.into_owned(),
        )
    }
}
