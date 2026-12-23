use std::sync::Arc;

use gimli::AttributeValue;

use crate::loader::Image;

use super::FunctionTypes;

pub fn function_types(image: &Image, address: u64) -> Option<Arc<FunctionTypes>> {
    let mut types = super::function_types(image, address)?;
    if types.abi.is_ok() {
        return Some(types);
    }
    let Ok(abi) = image.platform_abi() else {
        return None;
    };
    let dwarf = super::load(image);
    let &(unit, entry) = super::subprograms_at(image, &dwarf, address).first()?;
    let header = dwarf
        .debug_info
        .header_from_offset(gimli::DebugInfoOffset(unit))
        .ok()?;
    let unit = dwarf.unit(header).ok()?;
    let Ok(origins) = super::calls::call_origins(&unit, entry) else {
        return None;
    };
    let mut result = None;
    for origin in origins {
        let Ok(origin) = unit.entry(origin) else {
            return None;
        };
        match super::attribute(&origin, gimli::DW_AT_calling_convention) {
            None | Some(AttributeValue::CallingConvention(gimli::DW_CC_normal)) => {}
            _ => return None,
        }
        let Ok(mut tree) = unit.entries_tree(Some(origin.offset())) else {
            return None;
        };
        let Ok(root) = tree.root() else {
            return None;
        };
        let mut children = root.children();
        let mut count = 0usize;
        loop {
            let child = match children.next() {
                Ok(Some(child)) => child,
                Ok(None) => break,
                Err(_) => return None,
            };
            match child.entry().tag() {
                gimli::DW_TAG_formal_parameter => count = count.saturating_add(1),
                gimli::DW_TAG_unspecified_parameters => return None,
                _ => {}
            }
        }
        if count != types.params.len() {
            return None;
        }
        if let Some(value) = super::attribute(&origin, gimli::DW_AT_type) {
            if result.is_some_and(|known| known != value) {
                return None;
            }
            result = Some(value);
        }
    }
    let Some(AttributeValue::UnitRef(result)) = result else {
        return None;
    };
    let unit = super::Types::of_function(unit);
    let ret = super::type_name(&dwarf, &unit, result, 16)?;
    if !ret.is_pointer()
        && !ret
            .integer()
            .is_some_and(|(bits, _)| matches!(bits, 32 | 64))
    {
        return None;
    }
    let Ok(layout) = super::layout::read(&unit, result, 16) else {
        return None;
    };
    let changed = Arc::make_mut(&mut types);
    changed.ret = Some(ret);
    changed.ret_layout = Ok(Some(layout));
    changed.ret_aggregate_size = None;
    changed.abi = Ok(abi);
    Some(types)
}
