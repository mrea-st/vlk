//! Names and types of variables by what writes them, as the printer splits a variable
//! whose values are independent.

use rustc_hash::FxHashMap;
use std::collections::BTreeMap;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::FunctionIr;
use vlk_types::types::CType;

use super::FunctionSymbols;
use super::structure::lower::Writes;

/// A write of a variable of the function as it is analysed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Write {
    pub variable: RegisterIndex,
    /// The instruction that writes it, when known.
    pub at: Option<u64>,
    /// Whether it is the first of the variable, for which the variable itself stands.
    pub is_first: bool,
}

/// What a project gives the variable that `write` is of.
#[derive(Clone, Debug)]
pub struct Given {
    /// Its number in the project.
    pub number: usize,
    pub write: Write,
    pub name: Option<String>,
    pub ty: Option<CType>,
}

/// The printed variables each write is of.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Written(FxHashMap<(u64, RegisterIndex), Vec<RegisterIndex>>);

impl Written {
    pub(super) fn new(writes: Writes) -> Self {
        let mut found: FxHashMap<_, Vec<_>> = FxHashMap::default();
        for (at, variable, printed) in writes {
            let all = found.entry((at, variable)).or_default();
            if !all.contains(&printed) {
                all.push(printed);
            }
        }
        Self(found)
    }

    /// The only variable `write` stands for in the printed code, of which `is_printed`
    /// tells whether it has a variable.
    pub fn variable(
        &self,
        write: Write,
        is_printed: impl Fn(RegisterIndex) -> bool,
    ) -> Option<RegisterIndex> {
        if write.is_first && is_printed(write.variable) {
            return Some(write.variable);
        }
        match self.0.get(&(write.at?, write.variable))?.as_slice() {
            [variable] if is_printed(*variable) => Some(*variable),
            _ => None,
        }
    }
}

/// The names and the types a project gives the printed variables of one function.
#[derive(Default)]
pub(super) struct Annotated {
    pub(super) names: BTreeMap<RegisterIndex, String>,
    pub(super) types: BTreeMap<RegisterIndex, CType>,
    /// The entries for writes that stand for no variable of the printed code.
    unprinted: Vec<usize>,
    /// The types of the variables that were given others which lose bits of them.
    refused: BTreeMap<RegisterIndex, CType>,
    /// The types of the values of those that `types` declares with one C does not read the
    /// same values from.
    pub(super) held: BTreeMap<RegisterIndex, CType>,
    /// The entries for the variables, each with the type it gives.
    entries: Vec<(RegisterIndex, usize, Option<CType>)>,
    /// Two names for one variable.
    pub(super) conflict: Option<(String, String)>,
}

impl Annotated {
    pub(super) fn new(
        ir: &FunctionIr,
        symbols: &FunctionSymbols<'_>,
        written: Option<&Written>,
        is_printed: impl Fn(RegisterIndex) -> bool,
    ) -> Self {
        let own = |(addr, index): &(u64, RegisterIndex)| (*addr == ir.addr).then_some(*index);
        let names = symbols.variable_names.iter();
        let types = symbols.variable_types.iter();
        let mut annotated = Self {
            names: names
                .filter_map(|(of, name)| Some((own(of)?, name.clone())))
                .collect(),
            types: types
                .filter_map(|(of, ty)| Some((own(of)?, ty.clone())))
                .collect(),
            ..Self::default()
        };
        for given in &symbols.written {
            let variable = written.and_then(|written| written.variable(given.write, &is_printed));
            let Some(variable) = variable else {
                annotated.unprinted.push(given.number);
                continue;
            };
            let entry = (variable, given.number, given.ty.clone());
            annotated.entries.push(entry);
            if let Some(name) = &given.name
                && let Some(other) = annotated.names.insert(variable, name.clone())
                && other != *name
            {
                annotated.conflict = Some((other, name.clone()));
            }
            if let Some(ty) = &given.ty
                && !symbols.untyped.contains(&given.number)
            {
                annotated.types.insert(variable, ty.clone());
            }
        }
        annotated
    }

    /// Keeps of the types those that lose no bit of the variables, which have the types
    /// `known` without them and hold no more than `bits`.
    pub(super) fn check(
        &mut self,
        known: &BTreeMap<RegisterIndex, CType>,
        bits: &FxHashMap<RegisterIndex, u32>,
        pointer: u8,
    ) {
        for (variable, ..) in &self.entries {
            let Some(given) = self.types.get(variable) else {
                continue;
            };
            let held = known.get(variable).cloned().unwrap_or(CType::U64);
            let is_truth = given.is_bool() && bits.get(variable).is_some_and(|bits| *bits <= 1);
            if !is_truth && !given.keeps(&held, pointer) {
                self.types.remove(variable);
                self.refused.insert(*variable, held);
            } else if !is_truth && !given.extends(&held, pointer) {
                self.held.insert(*variable, held);
            }
        }
    }

    /// The entries the printed code does not follow, where C has the registers `declared` with
    /// the type each: those without a variable in it, and the others with the reason.
    pub(super) fn unapplied(
        self,
        declared: &Declared,
        name: impl Fn(RegisterIndex) -> String,
    ) -> (Vec<usize>, Vec<(usize, String)>) {
        let (mut unprinted, mut refused) = (self.unprinted, Vec::new());
        for (variable, number, given) in self.entries {
            let Some(declared) = declared.get(&variable) else {
                unprinted.push(number);
                continue;
            };
            if given.is_none() || given == *declared {
                continue;
            }
            let name = name(variable);
            let reason = match (self.refused.get(&variable), declared) {
                (Some(held), _) => loses(held, &name),
                (None, Some(ty)) => format!("C has `{name}` as `{ty}`"),
                (None, None) => format!("`{name}` is a part of a value in several registers"),
            };
            refused.push((number, reason));
        }
        (unprinted, refused)
    }
}

/// The registers the printed code declares, each with its type where it is a variable alone.
pub(super) type Declared = BTreeMap<RegisterIndex, Option<CType>>;

/// Why nothing called `name`, of the type `held`, takes a type that loses bits of it.
#[must_use]
pub fn loses(held: &CType, name: &str) -> String {
    format!("it does not hold every value of `{name}`, which is `{held}`")
}
