//! What the addresses in a function's frame are printed as.

use rustc_hash::FxHashMap;
use vlk_ir::ir::{BinOp, Expr};

/// An address as the register it is counted from and the bytes added to it.
pub(super) type Key = (u16, i64);

/// The key of an address that is a register with constants added.
pub(super) fn key(addr: &Expr, sp: u16) -> Option<Key> {
    if let Some(offset) = vlk_analysis::passes::frame_slots::frame_slot(addr, 0, sp) {
        return Some((sp, offset));
    }
    match addr {
        Expr::Reg { index, .. } => Some((*index, 0)),
        Expr::Bin { op, lhs, rhs } => {
            let (Some((register, offset)), Expr::Const(by)) = (key(lhs, sp), rhs.as_ref()) else {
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

/// What is known of one address.
#[derive(Clone, Debug, Default)]
pub(super) struct Place {
    /// The local, field or parameter that starts there.
    pub(super) name: Option<String>,
    /// The address as bytes into the object around it.
    pub(super) address: Option<String>,
    /// The address as the end of an object, where nothing is read or written.
    pub(super) bound: Option<String>,
    /// The address within one declared object, and the bytes left of it.
    pub(super) transfer: Option<(String, u64)>,
    pub(super) parts: Vec<Part>,
}

#[derive(Clone, Debug, Default)]
pub(super) struct Places(FxHashMap<Key, Place>);

impl Places {
    pub(super) fn get(&self, key: Key) -> Option<&Place> {
        self.0.get(&key)
    }

    pub(super) fn at(&mut self, key: Key) -> &mut Place {
        self.0.entry(key).or_default()
    }

    pub(super) fn values(&self) -> impl Iterator<Item = &Place> {
        self.0.values()
    }

    pub(super) fn values_mut(&mut self) -> impl Iterator<Item = &mut Place> {
        self.0.values_mut()
    }
}

impl super::Ctx<'_> {
    pub(super) fn place(&self, addr: &Expr) -> Option<&Place> {
        self.places
            .get(key(addr, vlk_arch::arch::stack_pointer(self.isa))?)
    }

    /// The local, field or parameter that starts at `addr`.
    pub(super) fn named_at(&self, addr: &Expr) -> Option<&String> {
        self.place(addr)?.name.as_ref()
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
        let below = Expr::bin(BinOp::Sub, Expr::reg(sp, 64), Expr::Const(8));
        let above = Expr::bin(
            BinOp::Add,
            Expr::reg(sp, 64),
            Expr::Const(8u64.wrapping_neg()),
        );
        assert_eq!(key(&below, sp), Some((sp, -8)));
        assert_eq!(key(&above, sp), key(&below, sp));
        let nested = Expr::bin(BinOp::Add, below, Expr::Const(24));
        assert_eq!(key(&nested, sp), Some((sp, 16)));
        assert_eq!(key(&Expr::reg(7, 64), sp), Some((7, 0)));
        let indexed = Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::reg(7, 64));
        assert_eq!(key(&indexed, sp), None);
    }
}
