mod frame_data;
mod graph;
mod inputs;
mod locations;
mod machine;
mod msf;
mod records;
mod symbols;
mod types;

#[cfg(test)]
use inputs::type_stream;

use crate::loader::aggregates::is_aggregate;
use crate::loader::dwarf::{FunctionTypes, UnitTypes};
use crate::loader::unread::Unread;
use crate::loader::{Image, Scan};
use object::{Object, ObjectSection};
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeMap;
use std::path::Path;
use std::sync::Arc;
use vlk_types::types::CType;

pub(super) const SOURCE: u64 = u64::MAX;

#[derive(Debug, Default)]
pub struct CodeViewData {
    types: types::Types,
    ids: types::Types,
    pub procedures: Vec<Procedure>,
    /// The data and the public symbols, those of a type before those without.
    symbols: Vec<Symbol>,
    /// Of 32-bit x86 code, by address.
    frame_data: Vec<frame_data::FrameData>,
    /// The procedure at each address, none where several begin there.
    by_address: std::sync::OnceLock<FxHashMap<u64, Option<usize>>>,
    unit: std::sync::OnceLock<Arc<UnitTypes>>,
}

#[derive(Debug)]
pub(super) struct Symbol {
    pub address: u64,
    pub name: String,
    pub function: bool,
    /// Of data, where the symbol gives it.
    ty: Option<u32>,
}

#[derive(Debug)]
pub struct Procedure {
    addr: u64,
    size: u64,
    name: String,
    signature: Option<FunctionTypes>,
    /// None where neither the unwind information nor the debug information tells it.
    frame: Option<locations::Frame>,
    variables: Vec<(String, u32, machine::Base, i64)>,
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

    /// The named data, and the functions that only a public symbol names.
    pub(super) fn symbols(&self) -> impl Iterator<Item = &Symbol> {
        let procedures: FxHashSet<u64> = self.procedures.iter().map(|known| known.addr).collect();
        self.symbols
            .iter()
            .filter(move |symbol| !procedures.contains(&symbol.address))
    }

    /// The type and size of data.
    fn globals(&self) -> Vec<(u64, CType, u64)> {
        let mut seen = FxHashSet::default();
        self.symbols
            .iter()
            .filter(|symbol| seen.insert(symbol.address))
            .filter_map(|symbol| {
                let ty = symbol.ty.filter(|ty| self.types.faithful(*ty, false))?;
                let size = self.types.layout(ty, 16)?.size;
                symbol.address.checked_add(size)?;
                Some((symbol.address, self.types.spelling(ty, 16)?, size))
            })
            .filter(|(_, _, size)| *size != 0)
            .collect()
    }

    /// Finds the frame register in the prologues whose unwind information does not tell it.
    pub(super) fn find_frame_registers(&mut self, image: &Image, scan: &dyn Scan) {
        for procedure in &mut self.procedures {
            let Some(frame) = procedure
                .frame
                .as_mut()
                .filter(|frame| frame.lacks_register())
            else {
                continue;
            };
            let size = procedure.size.min(frame.prologue.into());
            if procedure
                .variables
                .iter()
                .any(|(_, _, base, _)| *base == machine::Base::Frame)
                && let Some(code) = image.read_vaddr(procedure.addr, size)
                && let Some((at, above)) = scan.frame_register(code)
            {
                frame.set_register(at, above);
            }
        }
    }

    pub fn function_types(&self, addr: u64) -> Option<FunctionTypes> {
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
        let unit = self.unit_types();
        for ty in signature
            .params
            .iter_mut()
            .filter_map(|(_, ty)| ty.as_mut())
            .chain(signature.ret.iter_mut())
        {
            let mut target = ty;
            while let CType::Pointer(inner) = target {
                if let CType::Named(name) = inner.as_ref()
                    && is_aggregate(name)
                    && !unit
                        .definitions
                        .iter()
                        .any(|definition| definition.name == *name)
                {
                    **inner = CType::Void;
                    break;
                }
                target = inner;
            }
        }
        signature.locals = symbols::locals(self, procedure);
        Some(signature)
    }

    pub(super) fn unit_types(&self) -> Arc<UnitTypes> {
        let read = || {
            let definitions = self.types.definitions().values();
            let members = self.types.members();
            Arc::new(UnitTypes {
                definitions: definitions
                    .map(|(definition, _)| definition.clone())
                    .collect(),
                members: members.first,
                embedded_members: members.embedded,
                union_members: members.others,
                globals: self.globals(),
            })
        };
        self.unit.get_or_init(read).clone()
    }
}

pub fn read(
    path: Option<&Path>,
    file: &object::File<'_>,
    bases: &crate::loader::relocate::Bases,
    unread: &mut Unread,
) -> CodeViewData {
    if file.format() != object::BinaryFormat::Coff && file.format() != object::BinaryFormat::Pe {
        return CodeViewData::default();
    }
    let sections: Vec<_> = file
        .sections()
        .map(|section| {
            (
                crate::loader::relocate::section_base(bases, &section),
                section.size(),
            )
        })
        .collect();
    let machine = machine::Machine::of(file.architecture());
    let mut data = match file.pdb_info() {
        Ok(Some(pdb)) => {
            let read = match path.and_then(|path| inputs::sidecar(path, pdb.path())) {
                Some(Ok(bytes)) => {
                    let base = file.relative_address_base();
                    inputs::pdb(&bytes, machine, pdb.age(), pdb.guid(), &sections, base)
                        .map_err(str::to_owned)
                }
                Some(Err(error)) => Err(error.to_string()),
                None => Ok(CodeViewData::default()),
            };
            read.unwrap_or_else(|cause| {
                unread.note("PDB", cause);
                CodeViewData::default()
            })
        }
        _ => match machine {
            Some(machine) => inputs::coff(file, machine, &sections),
            None => return CodeViewData::default(),
        },
    };
    data.frame_data.sort_by_key(|frame| frame.start);
    let frames = locations::frames(file, bases);
    for procedure in &mut data.procedures {
        if let Some(frame) = frames.get(&procedure.addr) {
            procedure.frame.clone_from(frame);
        }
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
                .insert(types.source.function, Ok(Box::new(types.clone())));
        }
    }
    unit.graph = std::sync::Arc::new(graph::read(&image.codeview.types));
    unit
}

#[cfg(test)]
mod tests;
