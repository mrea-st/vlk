use super::functions;
use super::testing::{image, information};

pub(super) fn function_range_data() -> (Vec<u8>, Vec<u8>) {
    // Abbreviation 2: name, low_pc (addr), high_pc (data4);
    // abbreviation 3: name, low_pc (addr), high_pc (addr).
    let abbrev = [
        1, 0x11, 1, 0, 0, 2, 0x2e, 0, 0x03, 0x08, 0x11, 0x01, 0x12, 0x06, 0, 0, 3, 0x2e, 0, 0x03,
        0x08, 0x11, 0x01, 0x12, 0x01, 0, 0, 0,
    ];
    let mut dies = vec![1];
    for (name, low, size) in [
        ("relative_larger_than_low", 0x30u64, 0x3du32),
        ("relative_smaller_than_low", 0x1000, 0x20),
        ("relative_overflow", u64::MAX - 1, 4),
    ] {
        dies.push(2);
        dies.extend(name.as_bytes());
        dies.push(0);
        dies.extend(low.to_le_bytes());
        dies.extend(size.to_le_bytes());
    }
    for (name, low, high) in [
        ("absolute", 0x50u64, 0x74u64),
        ("absolute_reversed", 0x200, 0x1ff),
        ("absolute_empty", 0x400, 0x400),
    ] {
        dies.push(3);
        dies.extend(name.as_bytes());
        dies.push(0);
        dies.extend(low.to_le_bytes());
        dies.extend(high.to_le_bytes());
    }
    dies.push(0);
    (abbrev.to_vec(), dies)
}

#[test]
fn function_ranges_distinguish_address_and_constant_high_pc() {
    use gimli::AttributeValue;

    for (value, expected) in [
        (AttributeValue::Data1(u8::MAX), Some(u64::from(u8::MAX))),
        (AttributeValue::Data2(u16::MAX), Some(u64::from(u16::MAX))),
        (AttributeValue::Data4(u32::MAX), Some(u64::from(u32::MAX))),
        (AttributeValue::Data8(u64::MAX), Some(u64::MAX)),
        (AttributeValue::Udata(u64::MAX), Some(u64::MAX)),
        (AttributeValue::Sdata(0), Some(0)),
        (AttributeValue::Sdata(i64::MAX), Some(i64::MAX as u64)),
        (AttributeValue::Sdata(-1), None),
        (AttributeValue::Addr(8), None),
        (AttributeValue::Flag(true), None),
        (AttributeValue::UnitRef(gimli::UnitOffset(8)), None),
    ] {
        assert_eq!(super::byte_count(value), expected);
    }
    let (abbrev, dies) = function_range_data();
    let ranges: Vec<_> = functions(&image(&information(&dies), &abbrev))
        .0
        .into_iter()
        .map(|function| (function.name, function.addr, function.size))
        .collect();
    assert_eq!(
        ranges,
        vec![
            ("relative_larger_than_low".to_owned(), 0x30, 0x3d),
            ("absolute".to_owned(), 0x50, 0x24),
            ("relative_smaller_than_low".to_owned(), 0x1000, 0x20),
        ]
    );
}

#[test]
fn invalid_local_location_does_not_hide_the_next_variable() {
    let abbrev = [
        1, 0x11, 1, 0, 0, 2, 0x2e, 1, 0x03, 0x08, 0x11, 0x01, 0x12, 0x06, 0x40, 0x18, 0, 0, 3,
        0x34, 0, 0x03, 0x08, 0x49, 0x13, 0x02, 0x18, 0, 0, 4, 0x24, 0, 0x03, 0x08, 0x0b, 0x0b,
        0x3e, 0x0b, 0, 0, 0,
    ];
    let mut dies = vec![1, 2, b'f', 0];
    dies.extend(0x1000u64.to_le_bytes());
    dies.extend(0x20u32.to_le_bytes());
    dies.extend([1, 0x9c]); // DW_OP_call_frame_cfa
    let mut type_references = Vec::new();
    for (name, expr) in [("invalid", &[0xff][..]), ("value", &[0x91, 0x78][..])] {
        dies.push(3);
        dies.extend(name.as_bytes());
        dies.push(0);
        type_references.push(dies.len());
        dies.extend([0; 4]);
        dies.push(expr.len() as u8);
        dies.extend(expr);
    }
    dies.push(0);
    let ty = u32::try_from(dies.len() + 11).unwrap();
    dies.extend([4, b'i', b'n', b't', 0, 4, 5, 0]);
    for offset in type_references {
        dies[offset..offset + 4].copy_from_slice(&ty.to_le_bytes());
    }
    let image = image(&information(&dies), &abbrev);
    image
        .stack_rows
        .set(vec![crate::loader::unwind::StackRow {
            start: 0x1000,
            end: 0x1020,
            at_entry: true,
            cfa: (gimli::Register(31), 0),
            args_size: 0,
        }])
        .unwrap();
    let types = super::function_types(&image, 0x1000).expect("function types");
    assert_eq!(types.locals.len(), 1);
    assert_eq!(types.locals[0].name, "value");
    assert_eq!(types.locals[0].slot, -8);
    assert_eq!(types.locals[0].size, 4);
    let units = || image.function_types.units.lock().unwrap().len();
    assert_eq!(units(), 0, "a declaration reads nothing else of its unit");
    super::unit_types(&image, &types);
    assert_eq!(units(), 1);
}

#[test]
fn function_types_are_found_in_any_unit() {
    // Abbreviation 2: a subprogram with name, low_pc and high_pc (data4);
    // abbreviation 4: a base type.
    let abbrev = [
        1, 0x11, 1, 0, 0, 2, 0x2e, 0, 0x03, 0x08, 0x11, 0x01, 0x12, 0x06, 0, 0, 4, 0x24, 0, 0x03,
        0x08, 0x0b, 0x0b, 0x3e, 0x0b, 0, 0, 0,
    ];
    let unit = |name: &str, low: u64| {
        let mut dies = vec![1, 2];
        dies.extend(name.as_bytes());
        dies.push(0);
        dies.extend(low.to_le_bytes());
        dies.extend(0x20u32.to_le_bytes());
        dies.extend([4, b'i', b'n', b't', 0, 4, 5, 0]);
        information(&dies)
    };
    let mut info = unit("f", 0x2000);
    info.extend(unit("g", 0x1000));
    let image = image(&info, &abbrev);
    for address in [0x1000, 0x2000] {
        assert!(
            super::function_types(&image, address).is_some(),
            "{address:x}"
        );
    }
    assert!(super::function_types(&image, 0x3000).is_none());
}

#[test]
fn malformed_call_address_does_not_hide_other_declarations() {
    // The first subprogram has an invalid indexed address; the second has an address.
    let abbrev = [
        1, 0x11, 1, 0, 0, 2, 0x2e, 0, 0x11, 0x1b, 0, 0, 3, 0x2e, 0, 0x11, 0x01, 0x27, 0x19, 0, 0, 0,
    ];
    let mut dies = vec![1, 2, 0, 3];
    dies.extend(0x1000u64.to_le_bytes());
    dies.push(0);
    let image = image(&information(&dies), &abbrev);
    let index = super::calls::call_index(&image).unwrap();
    assert_eq!(index.addresses.len(), 1);
    let source = index.addresses[&0x1000][0];
    let unit = super::calls::call_unit(&image, source.unit).unwrap();
    assert!(unit.functions.contains_key(&source));
    assert_eq!(unit.functions.len(), 1);
}

#[test]
fn call_index_keeps_duplicate_addresses_for_compatibility_checks() {
    let abbrev = [1, 0x11, 1, 0, 0, 2, 0x2e, 0, 0x11, 0x01, 0, 0, 0];
    let mut dies = vec![1];
    for _ in 0..2 {
        dies.push(2);
        dies.extend(0x1000u64.to_le_bytes());
    }
    dies.push(0);
    let image = image(&information(&dies), &abbrev);
    let index = super::calls::call_index(&image).unwrap();
    assert_eq!(index.addresses[&0x1000].len(), 2);
    assert_ne!(index.addresses[&0x1000][0], index.addresses[&0x1000][1]);
}

/// A copy of `int f(int, int)` named `name`, whose first parameter is in the
/// first register on entry, and its second in the next where `both` is set
/// and in no place otherwise. `source` is the name the source gives
/// `f`, where the information has one, and `name` stands at the copy then.
fn copy(name: &str, both: bool, source: Option<&str>) -> std::sync::Arc<super::FunctionTypes> {
    use super::testing::{abbreviations, patch, reference};
    const HEADER: usize = 11;
    let mut dies = vec![1, 0x0c, 0];
    let int = dies.len();
    dies.push(6);
    dies.extend(b"int\0\x04\x05");
    let origin = dies.len();
    if let Some(source) = source {
        dies.push(19);
        dies.extend(source.as_bytes());
        dies.extend([0, 1]);
    } else {
        dies.extend([3, 1]);
    }
    let mut types = vec![reference(&mut dies)];
    if source.is_none() {
        dies.push(1);
    }
    let mut parameters = Vec::new();
    for _ in 0..2 {
        parameters.push(dies.len());
        dies.push(4);
        types.push(reference(&mut dies));
    }
    dies.push(0);
    if source.is_some() {
        dies.push(20);
        dies.extend(name.as_bytes());
        dies.push(0);
    } else {
        dies.push(2);
    }
    dies.extend(0x1000u64.to_le_bytes());
    let mut origins = vec![(reference(&mut dies), origin)];
    for (register, parameter) in parameters.into_iter().enumerate() {
        let placed = both || register == 0;
        dies.push(if placed { 18 } else { 5 });
        origins.push((reference(&mut dies), parameter));
        if placed {
            dies.extend([1, 0x50 + register as u8]);
        }
    }
    dies.extend([0, 0]);
    for (at, target) in types.into_iter().map(|at| (at, int)).chain(origins) {
        patch(&mut dies, at, HEADER + target);
    }
    let mut image = image(&information(&dies), &abbreviations());
    crate::loader::upsert(
        &mut image.functions,
        0x1000,
        Some(name.to_owned()),
        Some(4),
        crate::loader::NameSource::Symtab,
    );
    super::function_types(&image, 0x1000).expect("the copy has types")
}

#[test]
fn a_changed_copy_keeps_only_what_its_own_entry_shows() {
    let int = vlk_types::types::CType::Named("int".to_owned());
    let types = |copy: &super::FunctionTypes| -> Vec<_> {
        copy.params.iter().map(|(_, ty)| ty.clone()).collect()
    };
    let same = copy("f", false, None);
    assert_eq!(same.ret, Some(int.clone()));
    assert_eq!(types(&same), [Some(int.clone()), Some(int.clone())]);
    // It may return nothing, and does not say so.
    let kept = copy("f.constprop.0", true, None);
    assert_eq!(kept.ret, None);
    assert_eq!(types(&kept), [Some(int.clone()), Some(int)]);
    let changed = copy("f.isra.0", false, None);
    assert_eq!(
        (changed.ret.clone(), types(&changed)),
        (None, vec![None, None])
    );
    let changed = copy("main.f.isra.0", false, Some("main.f"));
    assert_eq!(
        (changed.ret.clone(), types(&changed)),
        (None, vec![None, None])
    );
    // The dot belongs to the name the source gives it.
    let own = copy("main.f", false, Some("main.f"));
    assert_eq!(own.ret, same.ret);
    assert_eq!(types(&own), types(&same));
}

/// The first parameter of a local function went, and the second moved to its register.
#[test]
fn a_function_with_a_convention_of_its_own_is_typed_where_each_parameter_has_a_place() {
    // 1: a unit, language (data1); 2: an int; 3: a function, name, low_pc, type (ref4) and
    // convention (data1); 4: a parameter, type; 5: one with a location (exprloc) too.
    let abbreviations = [
        1, 0x11, 1, 0x13, 0x0b, 0, 0, 2, 0x24, 0, 0x03, 0x08, 0x3e, 0x0b, 0x0b, 0x0b, 0, 0, 3,
        0x2e, 1, 0x03, 0x08, 0x11, 0x01, 0x49, 0x13, 0x36, 0x0b, 0, 0, 4, 5, 0, 0x49, 0x13, 0, 0,
        5, 5, 0, 0x49, 0x13, 0x02, 0x18, 0, 0, 0,
    ];
    let int = vlk_types::types::CType::Named("int".to_owned());
    let (normal, own) = (1, 3);
    for (convention, both, known) in [
        (normal, false, true),
        (own, true, true),
        (own, false, false),
    ] {
        let mut dies = vec![1, 0x0c];
        let ty = (dies.len() as u32 + 11).to_le_bytes();
        dies.extend(b"\x02int\0\x05\x04\x03f\0");
        dies.extend(0x1000u64.to_le_bytes());
        dies.extend(ty);
        dies.push(convention);
        dies.push(if both { 5 } else { 4 });
        dies.extend(ty);
        if both {
            dies.extend([1, 0x51]);
        }
        dies.push(5);
        dies.extend(ty);
        dies.extend([1, 0x50, 0, 0]);
        let image = image(&information(&dies), &abbreviations);
        let types = super::function_types(&image, 0x1000).expect("the function has types");
        let parameters: Vec<_> = types.params.iter().map(|(_, ty)| ty.clone()).collect();
        assert_eq!(parameters, vec![known.then(|| int.clone()); 2]);
    }
}

#[test]
fn an_entry_without_a_name_or_a_type_declares_nothing() {
    // 1: a unit, language (data1); 2: a function, name and low_pc; 3: one with
    // a linkage name in place of the name; 4: a declaration, name; 5: its
    // definition, specification (ref4) and low_pc; 6: an int.
    let abbreviations = [
        1, 0x11, 1, 0x13, 0x0b, 0, 0, 2, 0x2e, 0, 0x03, 0x08, 0x11, 0x01, 0, 0, 3, 0x2e, 0, 0x6e,
        0x08, 0x11, 0x01, 0, 0, 4, 0x2e, 0, 0x03, 0x08, 0, 0, 5, 0x2e, 0, 0x47, 0x13, 0x11, 0x01,
        0, 0, 6, 0x24, 0, 0x03, 0x08, 0x3e, 0x0b, 0x0b, 0x0b, 0, 0, 0,
    ];
    let mut dies = vec![1, 0x04, 6];
    dies.extend(b"int\0\x05\x04");
    dies.extend(b"\x02plain\0");
    dies.extend(0x1000u64.to_le_bytes());
    dies.extend(b"\x03_ZThn16_N1D1gEi\0");
    dies.extend(0x1010u64.to_le_bytes());
    let declaration = dies.len() as u32 + 11;
    dies.extend(b"\x04declared\0\x05");
    dies.extend(declaration.to_le_bytes());
    dies.extend(0x1020u64.to_le_bytes());
    dies.push(0);
    let image = image(&information(&dies), &abbreviations);
    let declared = |address| {
        super::function_types(&image, address).map(|types| (types.params.len(), types.ret.clone()))
    };
    let void = Some((0, Some(vlk_types::types::CType::Void)));
    assert_eq!(declared(0x1000), void);
    assert_eq!(declared(0x1010), None);
    assert_eq!(declared(0x1020), void);
}

#[test]
fn a_function_with_a_part_split_off_has_its_types_where_it_is_entered() {
    // 1: a unit; 2: a function, name and ranges (sec_offset); 3: an int.
    let abbreviations = [
        1, 0x11, 1, 0, 0, 2, 0x2e, 0, 0x03, 0x08, 0x55, 0x17, 0, 0, 3, 0x24, 0, 0x03, 0x08, 0x3e,
        0x0b, 0x0b, 0x0b, 0, 0, 0,
    ];
    let mut dies = vec![1];
    dies.extend(b"\x02split\0");
    dies.extend(0u32.to_le_bytes());
    dies.extend(b"\x03int\0\x05\x04\0");
    let ranges: Vec<u8> = [0x1000u64, 0x1010, 0x3000, 0x3020, 0, 0]
        .into_iter()
        .flat_map(u64::to_le_bytes)
        .collect();
    let image = super::testing::image_of(&[
        (".debug_info", &information(&dies)),
        (".debug_abbrev", &abbreviations),
        (".debug_ranges", &ranges),
    ]);
    assert!(super::function_types(&image, 0x1000).is_some());
    assert!(super::function_types(&image, 0x3000).is_none());
}

/// Units with code at the given addresses; one whose third entry has no abbreviation
/// where `damaged` says so.
fn units(entries: &[(&str, u64, bool)]) -> crate::loader::Image {
    // 1: a unit, low_pc and high_pc; 2: a declaration, name; 3: its definition,
    // specification (ref4), low_pc and high_pc.
    let abbreviations = [
        1, 0x11, 1, 0x11, 0x01, 0x12, 0x06, 0, 0, 2, 0x2e, 0, 0x03, 0x08, 0, 0, 3, 0x2e, 0, 0x47,
        0x13, 0x11, 0x01, 0x12, 0x06, 0, 0, 0,
    ];
    let mut bytes = Vec::new();
    for (name, address, damaged) in entries {
        let mut dies = vec![1];
        dies.extend(address.to_le_bytes());
        dies.extend(0x40u32.to_le_bytes());
        // The unit's header takes 11 bytes.
        let declaration = dies.len() as u32 + 11;
        dies.push(2);
        dies.extend(name.as_bytes());
        dies.push(0);
        if *damaged {
            dies.push(9);
        }
        dies.push(3);
        dies.extend(declaration.to_le_bytes());
        dies.extend(address.to_le_bytes());
        dies.extend(0x20u32.to_le_bytes());
        dies.push(0);
        bytes.extend(information(&dies));
    }
    image(&bytes, &abbreviations)
}

#[test]
fn a_definition_takes_the_name_of_its_declaration() {
    let (functions, unread) = functions(&units(&[("first", 0x1000, false)]));
    assert!(unread.is_empty());
    let found: Vec<_> = functions
        .iter()
        .map(|function| (function.name.as_str(), function.addr, function.size))
        .collect();
    assert_eq!(found, [("first", 0x1000, 0x20)]);
}

#[test]
fn a_damaged_unit_leaves_the_others_readable() {
    let image = units(&[
        ("first", 0x1000, false),
        ("second", 0x2000, true),
        ("third", 0x3000, false),
    ]);
    let (functions, unread) = functions(&image);
    let names: Vec<_> = functions
        .iter()
        .map(|function| function.name.as_str())
        .collect();
    assert_eq!(names, ["first", "third"]);
    assert_eq!(unread.len(), 1, "{unread:?}");
    let index = super::calls::call_index(&image).unwrap();
    assert_eq!(
        index.addresses.keys().copied().collect::<Vec<_>>(),
        [0x1000, 0x3000]
    );
    assert_eq!(
        index.unresolved_ranges,
        std::slice::from_ref(&(0x2000..0x2040))
    );
}

#[test]
fn a_member_whose_place_is_computed_has_no_constant_offset() {
    // Members without a location, with one in a byte, and with an expression.
    let abbreviations = [
        1, 0x11, 1, 0, 0, 2, 0x0d, 0, 0, 0, 3, 0x0d, 0, 0x38, 0x0b, 0, 0, 4, 0x0d, 0, 0x38, 0x18,
        0, 0, 0,
    ];
    let image = image(
        &information(&[1, 2, 3, 4, 4, 2, 0x23, 4, 0]),
        &abbreviations,
    );
    let dwarf = super::load(&image);
    let unit = dwarf.unit(dwarf.units().next().unwrap().unwrap()).unwrap();
    let mut entries = unit.entries();
    let mut offsets = Vec::new();
    while let Some(entry) = entries.next_dfs().unwrap() {
        if entry.tag() == gimli::DW_TAG_member {
            offsets.push(super::member_offset(entry));
        }
    }
    assert_eq!(offsets, [Some(0), Some(4), None]);
}

#[test]
fn a_global_keeps_its_qualifier_or_has_no_type() {
    use vlk_types::types::CType;
    // 1: a unit, language (data1); 2: a base type; 3: a variable, type and
    // location; 4 to 7: a volatile, a const, an atomic type and a pointer.
    let mut abbreviations = vec![
        1, 0x11, 1, 0x13, 0x0b, 0, 0, 2, 0x24, 0, 0x03, 0x08, 0x3e, 0x0b, 0x0b, 0x0b, 0, 0, 3,
        0x34, 0, 0x49, 0x13, 0x02, 0x18, 0, 0,
    ];
    for (code, tag) in [(4, 0x35), (5, 0x26), (6, 0x47), (7, 0x0f)] {
        abbreviations.extend([code, tag, 0, 0x49, 0x13, 0, 0]);
    }
    abbreviations.push(0);
    const HEADER: usize = 11;
    let mut dies = vec![1, crate::loader::language::DW_LANG_C23.0 as u8];
    let int = HEADER + dies.len();
    dies.extend(b"\x02int\0\x05\x04");
    let mut derived = |kind: u8, of: usize| {
        let at = HEADER + dies.len();
        dies.push(kind);
        dies.extend((of as u32).to_le_bytes());
        at
    };
    let volatile = derived(4, int);
    let both = derived(5, volatile);
    let atomic = derived(6, int);
    let pointer = derived(7, volatile);
    let volatile_pointer = derived(4, pointer);
    let types = [int, volatile, both, atomic, pointer, volatile_pointer];
    for (at, ty) in types.into_iter().enumerate() {
        dies.push(3);
        dies.extend((ty as u32).to_le_bytes());
        dies.extend([9, 0x03]);
        dies.extend((0x2000 + 8 * at as u64).to_le_bytes());
    }
    dies.push(0);
    let mut image = image(&information(&dies), &abbreviations);
    for at in 0..types.len() as u64 {
        image.data_symbols.insert(0x2000 + 8 * at, format!("v{at}"));
    }
    let dwarf = super::load(&image);
    let header = dwarf.units().next().unwrap().unwrap();
    let unit = super::Types::of_unit(dwarf.unit(header).unwrap());
    let named = |name: &str| CType::Named(name.to_owned());
    assert_eq!(
        super::globals::read(&dwarf, &unit, &image),
        [
            (0x2000, named("int"), 4),
            (0x2008, named("volatile int"), 4),
            (0x2010, named("const volatile int"), 4),
            (0x2020, CType::pointer_to(named("volatile int")), 8),
        ]
    );
}

#[test]
fn a_parameter_points_to_what_its_declaration_says() {
    let root = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."));
    let path = root.join("tests/fixtures/riscv64/memory.O0.elf");
    let image = crate::loader::load_file(&path).unwrap();
    let first = |name| {
        let address = crate::loader::named(&image, name).addr;
        let types = super::function_types(&image, address).unwrap();
        types.params[0].1.as_ref().unwrap().to_string()
    };
    assert_eq!(first("read_volatile"), "volatile int *");
    assert_eq!(first("string_length"), "const char *");
    assert_eq!(first("swap_ints"), "int *");
}

/// The definitions of the only unit of `dies`.
fn written(dies: &[u8], abbreviations: &[u8]) -> Vec<(String, String)> {
    let image = image(&information(dies), abbreviations);
    let dwarf = super::load(&image);
    let header = dwarf.units().next().unwrap().unwrap();
    let unit = super::Types::of_unit(dwarf.unit(header).unwrap());
    super::definitions(&dwarf, &unit, None)
        .into_iter()
        .map(|definition| (definition.name, definition.members.join(" ")))
        .collect()
}

/// `struct s { _Atomic int n; _Atomic int *p; };`
#[test]
fn an_atomic_member_has_the_size_of_its_type() {
    // 1: a unit; 2: a base type, name, encoding and size; 3: a structure, name and
    // size; 4: a member, name, type and place; 5: atomic; 6: a pointer.
    let abbreviations = [
        1, 0x11, 1, 0, 0, 2, 0x24, 0, 0x03, 0x08, 0x3e, 0x0b, 0x0b, 0x0b, 0, 0, 3, 0x13, 1, 0x03,
        0x08, 0x0b, 0x0b, 0, 0, 4, 0x0d, 0, 0x03, 0x08, 0x49, 0x13, 0x38, 0x0b, 0, 0, 5, 0x47, 0,
        0x49, 0x13, 0, 0, 6, 0x0f, 0, 0x49, 0x13, 0, 0, 0,
    ];
    let mut dies = vec![1];
    dies.extend(b"\x02int\0\x05\x04");
    let (int, atomic, pointer) = (12u32, 19u32, 24u32);
    dies.push(5);
    dies.extend(int.to_le_bytes());
    dies.push(6);
    dies.extend(atomic.to_le_bytes());
    dies.extend(b"\x03s\0\x10");
    for (name, ty, place) in [(b'n', atomic, 0), (b'p', pointer, 8)] {
        dies.extend([4, name, 0]);
        dies.extend(ty.to_le_bytes());
        dies.push(place);
    }
    dies.extend([0, 0]);
    let members = "int n; uint8_t gap_0x4[0x4]; int *p;";
    let expected = [("struct s".to_owned(), members.to_owned())];
    assert_eq!(written(&dies, &abbreviations), expected);
}

/// `class c; class d { int m; c *p; };`
#[test]
fn a_class_is_written_as_a_structure() {
    // 1: a unit; 2: a base type, name, encoding and size; 3: a class that is a
    // declaration, name; 4: a pointer; 5: a class, name and size; 6: a member, name,
    // type and place.
    let abbreviations = [
        1, 0x11, 1, 0, 0, 2, 0x24, 0, 0x03, 0x08, 0x3e, 0x0b, 0x0b, 0x0b, 0, 0, 3, 0x02, 0, 0x03,
        0x08, 0x3c, 0x19, 0, 0, 4, 0x0f, 0, 0x49, 0x13, 0, 0, 5, 0x02, 1, 0x03, 0x08, 0x0b, 0x0b,
        0, 0, 6, 0x0d, 0, 0x03, 0x08, 0x49, 0x13, 0x38, 0x0b, 0, 0, 0,
    ];
    let mut dies = vec![1];
    dies.extend(b"\x02int\0\x05\x04\x03c\0\x04");
    let (int, class, pointer) = (12u32, 19u32, 22u32);
    dies.extend(class.to_le_bytes());
    dies.extend(b"\x05d\0\x10");
    for (name, ty, place) in [(b'm', int, 0), (b'p', pointer, 8)] {
        dies.extend([6, name, 0]);
        dies.extend(ty.to_le_bytes());
        dies.push(place);
    }
    dies.extend([0, 0]);
    let members = "int m; uint8_t gap_0x4[0x4]; struct c *p;";
    let expected = [("struct d".to_owned(), members.to_owned())];
    assert_eq!(written(&dies, &abbreviations), expected);
}

#[test]
fn sections_with_the_old_name_of_compressed_ones_are_read() {
    let contents: [(&str, &[u8]); 2] = [(".zdebug_info", b"info"), (".debug_abbrev", b"abbrev")];
    let image = super::testing::image_of(&contents);
    let section = |id| super::section(&image, id);
    assert_eq!(section(gimli::SectionId::DebugInfo), b"info");
    assert_eq!(section(gimli::SectionId::DebugAbbrev), b"abbrev");
    assert_eq!(section(gimli::SectionId::DebugLine), b"");
}

#[test]
fn a_frame_counted_from_the_stack_pointer_is_where_the_function_leaves_it() {
    // 1: a unit; 2: a function, name, low_pc, high_pc (data4) and frame base; 3: a
    // variable, name, type and location; 4: a base type.
    let abbreviations = [
        1, 0x11, 1, 0, 0, 2, 0x2e, 1, 0x03, 0x08, 0x11, 0x01, 0x12, 0x06, 0x40, 0x18, 0, 0, 3,
        0x34, 0, 0x03, 0x08, 0x49, 0x13, 0x02, 0x18, 0, 0, 4, 0x24, 0, 0x03, 0x08, 0x0b, 0x0b,
        0x3e, 0x0b, 0, 0, 0,
    ];
    // The frame base is the stack pointer, and the variable 8 bytes below or above it.
    let slot = |offset: u8, rows: &[(u16, i64)]| {
        let mut dies = vec![1, 2, b'f', 0];
        dies.extend(0x1000u64.to_le_bytes());
        dies.extend(0x20u32.to_le_bytes());
        dies.extend([1, 0x6f, 3, b'v', 0]);
        let ty = 11 + dies.len() as u32 + 4 + 3 + 1;
        dies.extend(ty.to_le_bytes());
        dies.extend([2, 0x91, offset, 0]);
        dies.extend(b"\x04int\0\x04\x05\0");
        let image = image(&information(&dies), &abbreviations);
        let rows = rows.iter().enumerate().map(|(index, &(register, offset))| {
            let start = 0x1000 + index as u64 * 16;
            crate::loader::unwind::StackRow {
                start,
                end: start + 16,
                at_entry: index == 0,
                cfa: (gimli::Register(register), offset),
                args_size: 0,
            }
        });
        image.stack_rows.set(rows.collect()).unwrap();
        let types = super::function_types(&image, 0x1000).unwrap();
        types.locals.first().map(|local| local.slot)
    };
    let (below, above) = (0x78, 8);
    assert_eq!(slot(below, &[(31, 0)]), Some(-8));
    assert_eq!(slot(above, &[(31, 0), (31, 16)]), Some(-8));
    // It moves, and the table does not say how far.
    assert_eq!(slot(above, &[(31, 0), (29, 16)]), None);
}
