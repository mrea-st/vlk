//! What the addresses in a function's frame are printed as.

use rustc_hash::FxHashMap;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::{BinOp, Expr};
use vlk_types::types::{CType, Precision};

use super::locals::Local;

/// An address as the register it is counted from and the bytes added to it.
pub(super) type Key = (RegisterIndex, i64);

/// The key of an address that is a register with constants added.
pub(super) fn key(addr: &Expr, sp: RegisterIndex) -> Option<Key> {
    if let Some(offset) = vlk_ir::ir::frame::frame_slot(addr, 0, sp) {
        return Some((sp, offset));
    }
    match addr {
        Expr::Reg { index, .. } => Some((*index, 0)),
        Expr::Bin { op, lhs, rhs, .. } => {
            let (Some((register, offset)), Expr::Const(by, _)) = (key(lhs, sp), rhs.as_ref())
            else {
                return None;
            };
            let offset = match op {
                BinOp::Add => offset.checked_add(*by as i64),
                BinOp::Sub => offset.checked_sub(*by as i64),
                _ => None,
            };
            Some((register, offset?))
        }
        _ => None,
    }
}

/// The slot each address means, of those that mean one wherever they are used: the
/// stack pointer may move between two uses.
pub(super) fn slots_meant(
    uses: impl IntoIterator<Item = (Key, Option<i64>)>,
) -> FxHashMap<Key, i64> {
    let mut meant: FxHashMap<Key, Option<i64>> = FxHashMap::default();
    for (key, slot) in uses {
        let known = meant.entry(key).or_insert(slot);
        if *known != slot {
            *known = None;
        }
    }
    meant
        .into_iter()
        .filter_map(|(key, slot)| Some((key, slot?)))
        .collect()
}

/// Bytes of a stack parameter that an access narrower than the parameter covers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Part {
    pub(super) width: u8,
    pub(super) address: String,
    /// How they are read from the parameter's value, when that is an integer.
    pub(super) read: Option<ParameterRead>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct ParameterRead {
    pub(super) name: String,
    pub(super) size: u8,
    pub(super) shift: u32,
    pub(super) signed: bool,
}

/// A local, a field of one or a parameter on the stack, as the body names it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Variable {
    pub(super) name: String,
    /// The bytes it is declared with.
    pub(super) width: u8,
    pub(super) ty: CType,
    /// The slot of the local it is a field of.
    pub(super) within: Option<i64>,
    /// The other members of a union at the same address.
    pub(super) views: Vec<Variable>,
}

impl Variable {
    pub(super) fn new(name: String, width: u8, ty: CType) -> Self {
        Self {
            name,
            width,
            ty,
            within: None,
            views: Vec::new(),
        }
    }

    pub(super) fn of(local: &Local) -> Self {
        let ty = local.ty.clone();
        let ty = ty.unwrap_or_else(|| CType::int(local.width, local.signed));
        Self::new(local.name.clone(), local.width, ty)
    }

    /// The variable, or the member of its union, that is `width` bytes wide.
    pub(super) fn member(&self, width: u8) -> Option<&Self> {
        std::iter::once(self)
            .chain(&self.views)
            .find(|member| member.width == width)
    }

    pub(super) fn signed(&self) -> bool {
        self.ty.integer().is_some_and(|(_, signed)| signed)
    }

    pub(super) fn precision(&self) -> Option<Precision> {
        self.ty.precision()
    }

    /// What it points at, when it is a pointer.
    pub(super) fn target(&self) -> Option<&CType> {
        match &self.ty {
            CType::Pointer(target) => Some(target),
            _ => None,
        }
    }
}

/// What is known of one address.
#[derive(Clone, Debug, Default)]
pub(super) struct Place {
    /// The local, field or parameter that starts there.
    pub(super) variable: Option<Variable>,
    /// The structure that starts there: its name and type.
    pub(super) structure: Option<(String, CType)>,
    /// The address as bytes into the object around it.
    pub(super) address: Option<String>,
    /// The address as the end of an object, where nothing is read or written.
    pub(super) bound: Option<String>,
    /// The address within one declared object, and the bytes left of it.
    pub(super) transfer: Option<(String, u64)>,
    pub(super) parts: Vec<Part>,
    /// What the address points at, where that is known and no byte.
    pub(super) target: Option<CType>,
}

#[derive(Clone, Debug, Default)]
pub(super) struct Places {
    starts: FxHashMap<Key, Place>,
    /// The ends of objects, by what their addresses add to the stack pointer: where the
    /// object starts, and its size.
    ends: FxHashMap<(i64, i64), Place>,
}

impl Places {
    pub(super) fn get(&self, key: Key) -> Option<&Place> {
        self.starts.get(&key)
    }

    /// The locals of one value that are no part of another, each with its distance from `sp`
    /// and its bytes.
    pub(super) fn variables_of_their_own(
        &self,
        sp: RegisterIndex,
    ) -> impl Iterator<Item = (i64, u8)> {
        self.starts
            .iter()
            .filter_map(move |(&(base, offset), place)| {
                let variable = place.variable.as_ref()?;
                (base == sp && variable.within.is_none() && variable.views.is_empty())
                    .then_some((offset, variable.width))
            })
    }

    pub(super) fn end_at(&mut self, start: i64, size: i64) -> &mut Place {
        self.ends.entry((start, size)).or_default()
    }

    pub(super) fn at(&mut self, key: Key) -> &mut Place {
        self.starts.entry(key).or_default()
    }

    #[cfg(test)]
    pub(super) fn values(&self) -> impl Iterator<Item = &Place> {
        self.starts.values()
    }

    pub(super) fn values_mut(&mut self) -> impl Iterator<Item = &mut Place> {
        self.starts.values_mut().chain(self.ends.values_mut())
    }
}

impl super::Ctx<'_> {
    pub(super) fn place(&self, addr: &Expr) -> Option<&Place> {
        let sp = vlk_arch::arch::stack_pointer(self.isa);
        self.end(addr).or_else(|| self.places.get(key(addr, sp)?))
    }

    /// The end of the object that `addr` is written as.
    pub(super) fn end(&self, addr: &Expr) -> Option<&Place> {
        let sp = vlk_arch::arch::stack_pointer(self.isa);
        let parts = vlk_analysis::passes::frame_objects::end_parts(addr, sp)?;
        self.places.ends.get(&parts)
    }

    pub(super) fn variable_at(&self, addr: &Expr) -> Option<&Variable> {
        self.place(addr)?.variable.as_ref()
    }

    /// The name of the local, field or parameter that starts at `addr`.
    pub(super) fn named_at(&self, addr: &Expr) -> Option<&String> {
        Some(&self.variable_at(addr)?.name)
    }

    /// `addr` as bytes into the object around it.
    pub(super) fn address_in_object(&self, addr: &Expr) -> Option<&String> {
        self.place(addr)?.address.as_ref()
    }

    /// `addr` as the end of an object.
    pub(super) fn bound_at(&self, addr: &Expr) -> Option<&String> {
        self.place(addr)?.bound.as_ref()
    }

    /// The bytes of a stack parameter that an access of `width` bytes at `addr` covers.
    pub(super) fn parameter_part(&self, addr: &Expr, width: u8) -> Option<&Part> {
        self.place(addr)?
            .parts
            .iter()
            .find(|part| part.width == width)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_address_has_one_key_however_it_is_written() {
        let sp = vlk_arch::arch::stack_pointer(vlk_base::target::Isa::X86_64);
        let below = Expr::bin(BinOp::Sub, Expr::reg(sp, 64), Expr::number(8));
        let above = Expr::bin(
            BinOp::Add,
            Expr::reg(sp, 64),
            Expr::number(8u64.wrapping_neg()),
        );
        assert_eq!(key(&below, sp), Some((sp, -8)));
        assert_eq!(key(&above, sp), key(&below, sp));
        let nested = Expr::bin(BinOp::Add, below, Expr::number(24));
        assert_eq!(key(&nested, sp), Some((sp, 16)));
        assert_eq!(key(&Expr::reg(7, 64), sp), Some((7, 0)));
        let indexed = Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::reg(7, 64));
        assert_eq!(key(&indexed, sp), None);
    }

    #[test]
    fn an_address_that_means_two_slots_means_none() {
        let sp = vlk_arch::arch::stack_pointer(vlk_base::target::Isa::X86_64);
        let uses = [
            ((sp, 0), Some(-8)),
            ((sp, 8), Some(0)),
            ((sp, 0), Some(-24)),
            ((sp, 8), Some(0)),
            ((sp, 16), Some(8)),
            ((sp, 16), None),
        ];
        assert_eq!(
            slots_meant(uses).into_iter().collect::<Vec<_>>(),
            [((sp, 8), 0)]
        );
    }
}
