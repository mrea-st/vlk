use std::collections::BTreeMap;

use object::{Object, ObjectSection, ObjectSymbol, RelocationTarget};

use crate::loader::Image;

pub fn read(image: &Image) -> BTreeMap<u64, String> {
    let mut names = image.imports.clone();
    if !image.relocatable {
        return names;
    }
    let Ok(file) = object::File::parse(image.bytes.as_slice()) else {
        return names;
    };
    let bases = crate::loader::relocate::layout(&file);
    for section in file.sections() {
        let base = bases
            .get(&section.index())
            .copied()
            .unwrap_or(section.address());
        for (offset, relocation) in section.relocations() {
            let RelocationTarget::Symbol(index) = relocation.target() else {
                continue;
            };
            let Ok(symbol) = file.symbol_by_index(index) else {
                continue;
            };
            let (Ok(name), Some(address)) = (symbol.name(), base.checked_add(offset)) else {
                continue;
            };
            names.insert(address, name.to_owned());
        }
    }
    names
}
