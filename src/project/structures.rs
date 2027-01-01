//! The places that recovered structures are known by.

use super::apply::{never_written, resolve_local_storage, writes};
use super::{Storage, address};
use crate::ir::FunctionIr;
use crate::types::CType;

use vlk_arch::arch::RegisterIndex;

use serde::{Deserialize, Serialize};

/// Where the program shows a recovered structure, whatever its tag is. Every place that shows
/// it stands for it.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Place {
    /// A parameter points to it, or is one.
    Parameter {
        #[serde(with = "address")]
        function: u64,
        storage: Storage,
    },
    /// A function returns a pointer to it.
    Result {
        #[serde(with = "address")]
        function: u64,
    },
    /// A local points to it.
    Local {
        #[serde(with = "address")]
        function: u64,
        storage: Storage,
    },
    /// It is at an address, or what the data there point to.
    Global {
        #[serde(with = "address")]
        address: u64,
    },
}

/// How many bytes a member or an array is from the start of a structure.
#[derive(Debug, Clone, Copy, Serialize, Deserialize, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[serde(transparent)]
pub struct Offset(#[serde(with = "address")] pub u64);

impl Place {
    #[must_use]
    pub fn function(&self) -> Option<u64> {
        match self {
            Self::Parameter { function, .. }
            | Self::Result { function }
            | Self::Local { function, .. } => Some(*function),
            Self::Global { .. } => None,
        }
    }

    /// The first place in `ir` that shows the structure `tag`.
    pub(crate) fn of(ir: &FunctionIr, tag: &str) -> Option<Self> {
        let function = ir.addr;
        let shows = |ty: &CType| shown(ty) == Some(tag);
        let registers = ir.declaration.params.iter();
        let registers = registers.filter(|param| shows(&param.ty)).map(|param| {
            let register = param.index;
            Storage::Register { register }
        });
        let stack = ir.declaration.stack_params.iter();
        let stack = stack.filter(|param| shows(&param.ty)).map(|param| {
            let offset = param.offset;
            Storage::Stack { offset }
        });
        if let Some(storage) = registers.chain(stack).next() {
            return Some(Self::Parameter { function, storage });
        }
        if shows(&ir.declaration.ret_type) {
            return Some(Self::Result { function });
        }
        let is_shown = |index: &_| pointed(ir, *index) == Some(tag);
        let mut writes = writes(ir).into_iter();
        let written = writes.find(|(write, _)| write.is_first && is_shown(&write.variable));
        let written = written.map(|(_, storage)| storage);
        let read = || {
            let typed = ir.types.value_types.keys();
            let elements = ir.types.structures.iter().flat_map(|known| &known.elements);
            let read = typed.chain(elements).filter(|index| is_shown(index));
            read.copied().find_map(|index| never_written(ir, index))
        };
        let kept = || {
            let mut slots = ir.types.slot_types.iter();
            let (offset, _) = slots.find(|(_, ty)| shows(ty))?;
            Some(Storage::Stack { offset: *offset })
        };
        let storage = written.or_else(read).or_else(kept)?;
        Some(Self::Local { function, storage })
    }

    /// The tag of the structure that it shows in `ir`, the function it is in.
    pub(crate) fn tag<'a>(&self, ir: &'a FunctionIr) -> Option<&'a str> {
        let (declaration, types) = (&ir.declaration, &ir.types);
        let tag = match self {
            Self::Parameter { storage, .. } => shown(match storage {
                Storage::Stack { offset } => {
                    let mut params = declaration.stack_params.iter();
                    &params.find(|param| param.offset == *offset)?.ty
                }
                Storage::Register { register } | Storage::Definition { register, .. } => {
                    let mut params = declaration.params.iter();
                    &params.find(|param| param.index == *register)?.ty
                }
            }),
            Self::Result { .. } => shown(&declaration.ret_type),
            Self::Local { storage, .. } => match storage {
                Storage::Stack { offset } => shown(types.slot_types.get(offset)?),
                _ => pointed(ir, resolve_local_storage(ir, storage).ok().flatten()?),
            },
            Self::Global { .. } => None,
        }?;
        let mut recovered = types.structures.iter();
        recovered.any(|known| known.name == tag).then_some(tag)
    }
}

/// The structure that the variable `index` points to: one of the elements it is known to step
/// over, or that of its type.
fn pointed(ir: &FunctionIr, index: RegisterIndex) -> Option<&str> {
    let mut structures = ir.types.structures.iter();
    let element = structures.find(|known| known.elements.contains(&index));
    let element = element.map(|known| known.name.as_str());
    element.or_else(|| shown(ir.types.value_types.get(&index)?))
}

fn shown(ty: &CType) -> Option<&str> {
    ty.pointee_struct().or_else(|| ty.structure())
}
