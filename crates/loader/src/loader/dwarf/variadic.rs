use rustc_hash::{FxHashMap, FxHashSet};

use crate::loader::Image;

/// Mach-O uses native section names for the declaration that distinguishes a
/// variadic stack cursor from a named stack argument's address.
pub fn functions(image: &Image) -> FxHashMap<u64, usize> {
    let mut found = FxHashMap::default();
    let mut conflicts = FxHashSet::default();
    if vlk_types::types::Convention::of(image.isa, image.format, false)
        != vlk_types::types::Convention::AppleArm64
        || image.byte_order() != Some(object::Endianness::Little)
    {
        return found;
    }
    let dwarf = super::load(image);
    for (unit, functions) in &super::Subprograms::of(image, &dwarf).units {
        let Some(unit) = super::unit_at(&dwarf, *unit) else {
            continue;
        };
        for &(address, entry) in functions {
            let (parameters, variadic) = super::parameter_entries(&unit, entry);
            if variadic
                && image.functions.contains_key(&address)
                && found
                    .insert(address, parameters.len())
                    .is_some_and(|previous| previous != parameters.len())
            {
                conflicts.insert(address);
            }
        }
    }
    found.retain(|address, _| !conflicts.contains(address));
    found
}
