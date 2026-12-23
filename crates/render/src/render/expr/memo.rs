use rustc_hash::FxHashMap;
use std::cell::{Cell, RefCell};

use crate::render::int::Printed;
use crate::render::naming::Place;
use vlk_ir::ir::Expr;
use vlk_types::types::CType;

/// Naming the place an address points at prints the address, and printing a load names
/// its place, so without this the work doubles with every pointer an expression follows.
#[derive(Default)]
pub(crate) struct Memo {
    kept: Cell<bool>,
    printed: RefCell<FxHashMap<(u32, u8), FxHashMap<Expr, Printed>>>,
    targets: RefCell<FxHashMap<Expr, Option<CType>>>,
    places: RefCell<FxHashMap<u8, FxHashMap<Expr, Option<Place>>>>,
}

/// Keeps results in a [`Memo`] until dropped. It borrows the context, so
/// the context cannot change while results are kept.
pub(in crate::render) struct Kept<'m>(&'m Memo);

impl Memo {
    pub(in crate::render) fn keep(&self) -> Kept<'_> {
        self.kept.set(true);
        Kept(self)
    }

    /// Runs `render` without kept results, for a context that prints some
    /// expressions differently for a while.
    pub(in crate::render) fn paused<T>(&self, render: impl FnOnce() -> T) -> T {
        let kept = self.kept.replace(false);
        let result = render();
        self.kept.set(kept);
        result
    }

    pub(in crate::render) fn printed(
        &self,
        expr: &Expr,
        bits: u32,
        usage: u8,
        compute: impl FnOnce() -> Printed,
    ) -> Printed {
        if !self.kept.get() {
            return compute();
        }
        let key = (bits, usage);
        if let Some(printed) = self
            .printed
            .borrow()
            .get(&key)
            .and_then(|kept| known(kept, expr))
        {
            return printed.clone();
        }
        let printed = compute();
        self.printed
            .borrow_mut()
            .entry(key)
            .or_default()
            .entry(expr.clone())
            .or_insert_with(|| printed.clone());
        printed
    }

    pub(in crate::render) fn target(
        &self,
        expr: &Expr,
        compute: impl FnOnce() -> Option<CType>,
    ) -> Option<CType> {
        if !self.kept.get() {
            return compute();
        }
        if let Some(target) = known(&self.targets.borrow(), expr) {
            return target.clone();
        }
        let target = compute();
        self.targets
            .borrow_mut()
            .entry(expr.clone())
            .or_insert_with(|| target.clone());
        target
    }

    pub(in crate::render) fn place(
        &self,
        addr: &Expr,
        width: u8,
        compute: impl FnOnce() -> Option<Place>,
    ) -> Option<Place> {
        if !self.kept.get() {
            return compute();
        }
        if let Some(place) = self
            .places
            .borrow()
            .get(&width)
            .and_then(|kept| known(kept, addr))
        {
            return place.clone();
        }
        let place = compute();
        self.places
            .borrow_mut()
            .entry(width)
            .or_default()
            .entry(addr.clone())
            .or_insert_with(|| place.clone());
        place
    }
}

/// What is kept for `expr`: an address is printed otherwise than the number equal to it.
fn known<'k, T>(kept: &'k FxHashMap<Expr, T>, expr: &Expr) -> Option<&'k T> {
    kept.get_key_value(expr)
        .filter(|(key, _)| key.same_origins(expr))
        .map(|(_, result)| result)
}

impl Drop for Kept<'_> {
    fn drop(&mut self) {
        self.0.kept.set(false);
        self.0.printed.borrow_mut().clear();
        self.0.targets.borrow_mut().clear();
        self.0.places.borrow_mut().clear();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_address_and_the_number_equal_to_it_are_kept_apart() {
        let memo = Memo::default();
        let _kept = memo.keep();
        let pointer = || Some(CType::int(64, false));
        assert_eq!(memo.target(&Expr::address(0x1000), pointer), pointer());
        assert_eq!(memo.target(&Expr::number(0x1000), || None), None);
        assert_eq!(
            memo.target(&Expr::address(0x1000), || unreachable!()),
            pointer()
        );
    }
}
