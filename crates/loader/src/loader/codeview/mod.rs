mod graph;
mod inputs;
mod locations;
mod msf;
mod records;
mod symbols;
mod types;

#[cfg(test)]
use inputs::type_stream;

use crate::loader::{Image, dwarf::FunctionTypes};
use object::{Object, ObjectSection, SectionIndex};
use rustc_hash::FxHashMap;
use std::collections::BTreeMap;
use std::path::Path;

pub(super) const SOURCE: u64 = u64::MAX;

#[derive(Debug, Default)]
pub struct CodeViewData {
    types: types::Types,
    ids: types::Types,
    pub procedures: Vec<Procedure>,
    /// The procedure at each address, none where several begin there.
    by_address: std::sync::OnceLock<FxHashMap<u64, Option<usize>>>,
    definitions: std::sync::OnceLock<(
        Vec<vlk_types::types::Definition>,
        Vec<vlk_types::types::Member>,
    )>,
}

#[derive(Debug)]
pub struct Procedure {
    addr: u64,
    size: u64,
    name: String,
    signature: Option<FunctionTypes>,
    /// None where the unwind information does not tell it.
    frame: Option<locations::Frame>,
    variables: Vec<(String, u32, u16, i64)>,
}

impl CodeViewData {
    pub(super) fn functions(&self) -> Vec<super::dwarf::DwarfFunction> {
        self.procedures
            .iter()
            .map(|function| super::dwarf::DwarfFunction {
                addr: function.addr,
                size: function.size,
                name: function.name.clone(),
            })
            .collect()
    }

    pub fn function_types(&self, image: &Image, addr: u64) -> Option<FunctionTypes> {
        let by_address = self.by_address.get_or_init(|| {
            let mut found = FxHashMap::default();
            for (index, procedure) in self.procedures.iter().enumerate() {
                found
                    .entry(procedure.addr)
                    .and_modify(|known| *known = None)
                    .or_insert(Some(index));
            }
            found
        });
        let procedure = &self.procedures[by_address.get(&addr).copied().flatten()?];
        let mut signature = procedure.signature.clone()?;
        let (definitions, members) = self.definitions.get_or_init(|| self.types.definitions());
        for ty in signature
            .params
            .iter_mut()
            .filter_map(|(_, ty)| ty.as_mut())
            .chain(signature.ret.iter_mut())
        {
            let mut target = ty;
            while let vlk_types::types::CType::Pointer(inner) = target {
                if let vlk_types::types::CType::Named(name) = inner.as_ref()
                    && name.starts_with("struct ")
                    && !definitions
                        .iter()
                        .any(|definition| definition.name == *name)
                {
                    **inner = vlk_types::types::CType::Void;
                    break;
                }
                target = inner;
            }
        }
        signature.definitions = definitions.clone();
        signature.members = members.clone();
        signature.locals = symbols::locals(self, image, procedure);
        Some(signature)
    }
}

pub fn read(
    path: &Path,
    file: &object::File<'_>,
    bases: &FxHashMap<SectionIndex, u64>,
) -> CodeViewData {
    if file.format() != object::BinaryFormat::Coff && file.format() != object::BinaryFormat::Pe {
        return CodeViewData::default();
    }
    if file.architecture() != object::Architecture::X86_64 {
        return CodeViewData::default();
    }
    let sections: Vec<_> = file
        .sections()
        .map(|section| {
            (
                bases
                    .get(&section.index())
                    .copied()
                    .unwrap_or(section.address()),
                section.size(),
            )
        })
        .collect();
    let mut data = match file.pdb_info() {
        Ok(Some(pdb)) => inputs::pdb(path, pdb.path(), pdb.age(), pdb.guid(), &sections),
        _ => inputs::coff(file, &sections),
    };
    let frames = locations::frames(file, bases);
    for procedure in &mut data.procedures {
        procedure.frame = match frames.get(&procedure.addr) {
            Some(frame) => frame.clone(),
            None => Some(locations::Frame::default()),
        };
    }
    data
}

pub(crate) fn call_index(image: &Image) -> super::dwarf::calls::CallIndex {
    let mut addresses = BTreeMap::new();
    for function in &image.codeview.procedures {
        if let Some(types) = &function.signature {
            addresses
                .entry(function.addr)
                .or_insert_with(Vec::new)
                .push(types.source.function);
        }
    }
    super::dwarf::calls::CallIndex {
        addresses,
        unresolved_ranges: Vec::new(),
    }
}

pub(crate) fn call_unit(image: &Image) -> super::dwarf::calls::CallUnit {
    let mut unit = super::dwarf::calls::CallUnit::default();
    for function in &image.codeview.procedures {
        if let Some(types) = &function.signature {
            unit.functions
                .insert(types.source.function, Ok(types.clone()));
        }
    }
    unit.graph = std::sync::Arc::new(graph::read(&image.codeview.types));
    unit
}

#[cfg(test)]
mod tests;
