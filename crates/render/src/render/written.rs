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
    /// The writes that stand for no variable of the printed code.
    pub(super) unprinted: Vec<Write>,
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
                annotated.unprinted.push(given.write);
                continue;
            };
            if let Some(name) = &given.name
                && let Some(other) = annotated.names.insert(variable, name.clone())
                && other != *name
            {
                annotated.conflict = Some((other, name.clone()));
            }
            if let Some(ty) = &given.ty {
                annotated.types.insert(variable, ty.clone());
            }
        }
        annotated
    }
}
