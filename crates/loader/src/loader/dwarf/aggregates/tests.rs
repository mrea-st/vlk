use gimli::{Dwarf, EndianSlice, RunTimeEndian, SectionId};
use vlk_types::types::CType;

use super::super::testing::{information, patch, reference};

/// `typedef struct { int a; int b; } pair;` and a `pair *`, with the
/// structure first, as compilers emit it.
fn untagged() -> (Vec<u8>, Vec<u8>, usize) {
    let mut abbrev = Vec::new();
    type Abbreviation = (u8, u8, bool, &'static [(u8, u8)]);
    let entries: &[Abbreviation] = &[
        (1, 0x11, true, &[]),
        (2, 0x24, false, &[(0x03, 0x08), (0x0b, 0x0b), (0x3e, 0x0b)]),
        (3, 0x13, true, &[(0x0b, 0x0b)]),
        (4, 0x0d, false, &[(0x03, 0x08), (0x49, 0x13), (0x38, 0x0b)]),
        (5, 0x16, false, &[(0x03, 0x08), (0x49, 0x13)]),
        (6, 0x0f, false, &[(0x0b, 0x0b), (0x49, 0x13)]),
    ];
    for (code, tag, children, attributes) in entries {
        abbrev.extend([*code, *tag, u8::from(*children)]);
        for (name, form) in *attributes {
            abbrev.extend([*name, *form]);
        }
        abbrev.extend([0, 0]);
    }
    abbrev.push(0);
    // Offsets within the unit count its 11-byte header.
    let header = 11;
    let mut dies = vec![1];
    let integer = dies.len() + header;
    dies.push(2);
    dies.extend(b"int\0");
    dies.extend([4, 5]);
    let structure = dies.len() + header;
    dies.extend([3, 8]);
    let mut members = Vec::new();
    for (name, at) in [("a", 0u8), ("b", 4)] {
        dies.push(4);
        dies.extend(name.as_bytes());
        dies.push(0);
        members.push(reference(&mut dies));
        dies.push(at);
    }
    dies.push(0);
    let typedef = dies.len() + header;
    dies.push(5);
    dies.extend(b"pair\0");
    let named = reference(&mut dies);
    let pointer = dies.len() + header;
    dies.extend([6, 8]);
    let pointed = reference(&mut dies);
    dies.push(0);
    for at in members {
        patch(&mut dies, at, integer);
    }
    patch(&mut dies, named, structure);
    patch(&mut dies, pointed, typedef);
    (information(&dies), abbrev, pointer)
}

#[test]
fn a_structure_without_a_tag_takes_its_typedefs_name() {
    let (info, abbrev, pointer) = untagged();
    let dwarf = Dwarf::load(|id| -> Result<_, gimli::Error> {
        Ok(EndianSlice::new(
            match id {
                SectionId::DebugInfo => &info[..],
                SectionId::DebugAbbrev => &abbrev[..],
                _ => &[],
            },
            RunTimeEndian::Little,
        ))
    })
    .unwrap();
    let unit = super::Types::of_unit(dwarf.unit(dwarf.units().next().unwrap().unwrap()).unwrap());
    let definitions = super::definitions(&dwarf, &unit, None);
    assert_eq!(definitions.len(), 1);
    assert_eq!(definitions[0].name, "struct pair");
    assert_eq!(definitions[0].fields, ["a", "b"]);
    assert_eq!(
        super::type_name(&dwarf, &unit, gimli::UnitOffset(pointer), 8),
        Some(CType::pointer_to(CType::Named("struct pair".into())))
    );
}

/// `struct inner { int a; int b; }; struct outer { int x; struct inner in; };`
fn nested() -> (Vec<u8>, Vec<u8>) {
    let mut abbrev = Vec::new();
    type Abbreviation = (u8, u8, bool, &'static [(u8, u8)]);
    let entries: &[Abbreviation] = &[
        (1, 0x11, true, &[]),
        (2, 0x24, false, &[(0x03, 0x08), (0x0b, 0x0b), (0x3e, 0x0b)]),
        (3, 0x13, true, &[(0x03, 0x08), (0x0b, 0x0b)]),
        (4, 0x0d, false, &[(0x03, 0x08), (0x49, 0x13), (0x38, 0x0b)]),
    ];
    for (code, tag, children, attributes) in entries {
        abbrev.extend([*code, *tag, u8::from(*children)]);
        for (name, form) in *attributes {
            abbrev.extend([*name, *form]);
        }
        abbrev.extend([0, 0]);
    }
    abbrev.push(0);
    let header = 11;
    let mut dies = vec![1];
    let integer = dies.len() + header;
    dies.push(2);
    dies.extend(b"int\0");
    dies.extend([4, 5]);
    let structure = |dies: &mut Vec<u8>, name: &str, size: u8, fields: &[(&str, u8)]| {
        let at = dies.len() + header;
        dies.push(3);
        dies.extend(name.as_bytes());
        dies.extend([0, size]);
        let mut references = Vec::new();
        for (field, offset) in fields {
            dies.push(4);
            dies.extend(field.as_bytes());
            dies.push(0);
            references.push(reference(dies));
            dies.push(*offset);
        }
        dies.push(0);
        (at, references)
    };
    let (inner, inner_fields) = structure(&mut dies, "inner", 8, &[("a", 0), ("b", 4)]);
    let (_, outer_fields) = structure(&mut dies, "outer", 12, &[("x", 0), ("in", 4)]);
    dies.push(0);
    for at in inner_fields.into_iter().chain([outer_fields[0]]) {
        patch(&mut dies, at, integer);
    }
    patch(&mut dies, outer_fields[1], inner);
    (information(&dies), abbrev)
}

#[test]
fn a_structure_held_by_value_is_listed_beside_its_fields() {
    let (info, abbrev) = nested();
    let dwarf = Dwarf::load(|id| -> Result<_, gimli::Error> {
        Ok(EndianSlice::new(
            match id {
                SectionId::DebugInfo => &info[..],
                SectionId::DebugAbbrev => &abbrev[..],
                _ => &[],
            },
            RunTimeEndian::Little,
        ))
    })
    .unwrap();
    let unit = super::Types::of_unit(dwarf.unit(dwarf.units().next().unwrap().unwrap()).unwrap());
    let definitions = super::definitions(&dwarf, &unit, None);
    let found = super::structure_members(&dwarf, &unit, &definitions);
    let (members, embedded) = (found.first, found.embedded);
    let outer: Vec<_> = members
        .iter()
        .filter(|member| member.structure == "outer")
        .map(|member| (member.offset, member.name.as_str()))
        .collect();
    assert_eq!(outer, [(0, "x"), (4, "in.a"), (8, "in.b")]);
    let embedded: Vec<_> = embedded
        .iter()
        .map(|member| {
            (
                member.structure.as_str(),
                member.offset,
                member.name.as_str(),
                member.ty.clone(),
                member.width,
            )
        })
        .collect();
    assert_eq!(
        embedded,
        [("outer", 4, "in", CType::Named("struct inner".into()), 8)]
    );
}

/// `union word { int number; int code; }; struct token { int kind; union word u; };`
fn union_held() -> (Vec<u8>, Vec<u8>) {
    let mut abbrev = Vec::new();
    type Abbreviation = (u8, u8, bool, &'static [(u8, u8)]);
    let entries: &[Abbreviation] = &[
        (1, 0x11, true, &[]),
        (2, 0x24, false, &[(0x03, 0x08), (0x0b, 0x0b), (0x3e, 0x0b)]),
        (3, 0x13, true, &[(0x03, 0x08), (0x0b, 0x0b)]),
        (4, 0x0d, false, &[(0x03, 0x08), (0x49, 0x13), (0x38, 0x0b)]),
        (5, 0x17, true, &[(0x03, 0x08), (0x0b, 0x0b)]),
        (6, 0x0d, false, &[(0x03, 0x08), (0x49, 0x13)]),
    ];
    for (code, tag, children, attributes) in entries {
        abbrev.extend([*code, *tag, u8::from(*children)]);
        for (name, form) in *attributes {
            abbrev.extend([*name, *form]);
        }
        abbrev.extend([0, 0]);
    }
    abbrev.push(0);
    let header = 11;
    let mut dies = vec![1];
    let integer = dies.len() + header;
    dies.push(2);
    dies.extend(b"int\0");
    dies.extend([4, 5]);
    let word = dies.len() + header;
    dies.push(5);
    dies.extend(b"word\0");
    dies.push(4);
    let mut integers = Vec::new();
    for name in ["number", "code"] {
        dies.push(6);
        dies.extend(name.as_bytes());
        dies.push(0);
        integers.push(reference(&mut dies));
    }
    dies.push(0);
    dies.push(3);
    dies.extend(b"token\0");
    dies.push(8);
    dies.push(4);
    dies.extend(b"kind\0");
    integers.push(reference(&mut dies));
    dies.push(0);
    dies.push(4);
    dies.extend(b"u\0");
    let held = reference(&mut dies);
    dies.push(4);
    dies.push(0);
    dies.push(0);
    for at in integers {
        patch(&mut dies, at, integer);
    }
    patch(&mut dies, held, word);
    (information(&dies), abbrev)
}

#[test]
fn the_members_of_a_union_beyond_the_first_are_listed_apart() {
    let (info, abbrev) = union_held();
    let dwarf = Dwarf::load(|id| -> Result<_, gimli::Error> {
        Ok(EndianSlice::new(
            match id {
                SectionId::DebugInfo => &info[..],
                SectionId::DebugAbbrev => &abbrev[..],
                _ => &[],
            },
            RunTimeEndian::Little,
        ))
    })
    .unwrap();
    let unit = super::Types::of_unit(dwarf.unit(dwarf.units().next().unwrap().unwrap()).unwrap());
    let definitions = super::definitions(&dwarf, &unit, None);
    let found = super::structure_members(&dwarf, &unit, &definitions);
    let (members, others) = (found.first, found.others);
    let token = |list: &[vlk_types::types::Member]| -> Vec<(i64, String)> {
        list.iter()
            .filter(|member| member.structure == "token")
            .map(|member| (member.offset, member.name.clone()))
            .collect()
    };
    assert_eq!(
        token(&members),
        [(0, "kind".to_owned()), (4, "u.number".to_owned())]
    );
    assert_eq!(token(&others), [(4, "u.code".to_owned())]);
}

/// `struct node { char *name; int count; };` for a target with 4-byte
/// addresses, whose pointer type gives no size of its own.
fn narrow_pointers() -> (Vec<u8>, Vec<u8>) {
    let mut abbrev = Vec::new();
    type Abbreviation = (u8, u8, bool, &'static [(u8, u8)]);
    let entries: &[Abbreviation] = &[
        (1, 0x11, true, &[]),
        (2, 0x24, false, &[(0x03, 0x08), (0x0b, 0x0b), (0x3e, 0x0b)]),
        (3, 0x13, true, &[(0x03, 0x08), (0x0b, 0x0b)]),
        (4, 0x0d, false, &[(0x03, 0x08), (0x49, 0x13), (0x38, 0x0b)]),
        (5, 0x0f, false, &[(0x49, 0x13)]),
    ];
    for (code, tag, children, attributes) in entries {
        abbrev.extend([*code, *tag, u8::from(*children)]);
        for (name, form) in *attributes {
            abbrev.extend([*name, *form]);
        }
        abbrev.extend([0, 0]);
    }
    abbrev.push(0);
    let header = 11;
    let mut dies = vec![1];
    let integer = dies.len() + header;
    dies.push(2);
    dies.extend(b"int\0");
    dies.extend([4, 5]);
    let character = dies.len() + header;
    dies.push(2);
    dies.extend(b"char\0");
    dies.extend([1, 6]);
    let pointer = dies.len() + header;
    dies.push(5);
    let pointed = reference(&mut dies);
    dies.push(3);
    dies.extend(b"node\0");
    dies.push(8);
    let mut fields = Vec::new();
    for (name, at) in [("name", 0u8), ("count", 4)] {
        dies.push(4);
        dies.extend(name.as_bytes());
        dies.push(0);
        fields.push(reference(&mut dies));
        dies.push(at);
    }
    dies.push(0);
    dies.push(0);
    patch(&mut dies, pointed, character);
    patch(&mut dies, fields[0], pointer);
    patch(&mut dies, fields[1], integer);
    let mut info = information(&dies);
    // The unit header's address size.
    info[10] = 4;
    (info, abbrev)
}

#[test]
fn a_pointer_without_a_size_is_as_wide_as_the_units_addresses() {
    let (info, abbrev) = narrow_pointers();
    let dwarf = Dwarf::load(|id| -> Result<_, gimli::Error> {
        Ok(EndianSlice::new(
            match id {
                SectionId::DebugInfo => &info[..],
                SectionId::DebugAbbrev => &abbrev[..],
                _ => &[],
            },
            RunTimeEndian::Little,
        ))
    })
    .unwrap();
    let unit = super::Types::of_unit(dwarf.unit(dwarf.units().next().unwrap().unwrap()).unwrap());
    let definitions = super::definitions(&dwarf, &unit, None);
    assert_eq!(definitions.len(), 1);
    assert_eq!(definitions[0].members, ["char *name;", "int count;"]);
    let members = super::structure_members(&dwarf, &unit, &definitions).first;
    let layout: Vec<_> = members
        .iter()
        .map(|member| (member.offset, member.name.as_str(), member.width))
        .collect();
    assert_eq!(layout, [(0, "name", 4), (4, "count", 4)]);
}

/// `struct table { int counts[3]; int total; };` with the array's upper bound
/// an implicit constant, which the abbreviation holds.
fn implicit_bound() -> (Vec<u8>, Vec<u8>) {
    let mut abbrev = Vec::new();
    type Abbreviation = (u8, u8, bool, &'static [(u8, u8)]);
    let entries: &[Abbreviation] = &[
        (1, 0x11, true, &[]),
        (2, 0x24, false, &[(0x03, 0x08), (0x0b, 0x0b), (0x3e, 0x0b)]),
        (3, 0x13, true, &[(0x03, 0x08), (0x0b, 0x0b)]),
        (4, 0x0d, false, &[(0x03, 0x08), (0x49, 0x13), (0x38, 0x0b)]),
        (5, 0x01, true, &[(0x49, 0x13)]),
    ];
    for (code, tag, children, attributes) in entries {
        abbrev.extend([*code, *tag, u8::from(*children)]);
        for (name, form) in *attributes {
            abbrev.extend([*name, *form]);
        }
        abbrev.extend([0, 0]);
    }
    // A subrange whose DW_AT_upper_bound is DW_FORM_implicit_const 2.
    abbrev.extend([6, 0x21, 0, 0x2f, 0x21, 2, 0, 0]);
    abbrev.push(0);
    let header = 11;
    let mut dies = vec![1];
    let integer = dies.len() + header;
    dies.push(2);
    dies.extend(b"int\0");
    dies.extend([4, 5]);
    let array = dies.len() + header;
    dies.push(5);
    let element = reference(&mut dies);
    dies.extend([6, 0]);
    dies.push(3);
    dies.extend(b"table\0");
    dies.push(16);
    let mut fields = Vec::new();
    for (name, at) in [("counts", 0u8), ("total", 12)] {
        dies.push(4);
        dies.extend(name.as_bytes());
        dies.push(0);
        fields.push(reference(&mut dies));
        dies.push(at);
    }
    dies.push(0);
    dies.push(0);
    patch(&mut dies, element, integer);
    patch(&mut dies, fields[0], array);
    patch(&mut dies, fields[1], integer);
    (information(&dies), abbrev)
}

#[test]
fn an_array_bound_given_as_an_implicit_constant_sizes_the_array() {
    let (info, abbrev) = implicit_bound();
    let dwarf = Dwarf::load(|id| -> Result<_, gimli::Error> {
        Ok(EndianSlice::new(
            match id {
                SectionId::DebugInfo => &info[..],
                SectionId::DebugAbbrev => &abbrev[..],
                _ => &[],
            },
            RunTimeEndian::Little,
        ))
    })
    .unwrap();
    let unit = super::Types::of_unit(dwarf.unit(dwarf.units().next().unwrap().unwrap()).unwrap());
    let definitions = super::definitions(&dwarf, &unit, None);
    assert_eq!(definitions.len(), 1);
    assert_eq!(definitions[0].members, ["int counts[3];", "int total;"]);
}

#[test]
fn structures_that_share_the_next_expand_to_a_limit() {
    let abbrev = [
        1, 0x11, 1, 0, 0, 2, 0x24, 0, 0x03, 0x08, 0x0b, 0x0b, 0x3e, 0x0b, 0, 0, 3, 0x13, 1, 0x03,
        0x08, 0x0b, 0x06, 0, 0, 4, 0x0d, 0, 0x03, 0x08, 0x49, 0x13, 0x38, 0x06, 0, 0, 5, 0x2e, 1,
        0x11, 0x01, 0, 0, 6, 0x05, 0, 0x49, 0x13, 0, 0, 0,
    ];
    let mut dies = vec![1];
    let mut inner = dies.len() + 11;
    dies.extend([2, b'i', b'n', b't', 0, 4, 5]);
    let mut size = 4u32;
    for level in 0..14 {
        let structure = dies.len() + 11;
        dies.extend([3, b's', b'a' + level, 0]);
        dies.extend((size * 4).to_le_bytes());
        for member in 0..4u8 {
            dies.extend([4, b'm', b'a' + member, 0]);
            let at = reference(&mut dies);
            patch(&mut dies, at, inner);
            dies.extend((size * u32::from(member)).to_le_bytes());
        }
        dies.push(0);
        inner = structure;
        size *= 4;
    }
    dies.push(5);
    dies.extend(0x1000u64.to_le_bytes());
    dies.push(6);
    let at = reference(&mut dies);
    patch(&mut dies, at, inner);
    dies.extend([0, 0]);
    let image = super::super::testing::image(&information(&dies), &abbrev);
    let types = super::super::function_types(&image, 0x1000).expect("types");
    assert_eq!(
        types.param_layouts,
        [Err(vlk_types::types::AbiIssue::UnknownLayout)]
    );
    let unit = super::super::unit_types(&image, &types);
    let alignment = |name: &str| {
        let mut definitions = unit.definitions.iter();
        definitions
            .find(|definition| definition.name == name)
            .and_then(|definition| definition.alignment)
    };
    assert_eq!(alignment("struct sb"), Some(4));
    assert_eq!(alignment("struct sn"), None);
}

/// `struct s { char a; int none[0]; int b; };`
#[test]
fn the_bytes_before_a_member_without_a_size_are_written_once() {
    let abbreviations = [
        1, 0x11, 1, 0, 0, 2, 0x24, 0, 0x03, 0x08, 0x0b, 0x0b, 0x3e, 0x0b, 0, 0, 3, 0x13, 1, 0x03,
        0x08, 0x0b, 0x0b, 0, 0, 4, 0x0d, 0, 0x03, 0x08, 0x49, 0x13, 0x38, 0x0b, 0, 0, 5, 0x01, 1,
        0x49, 0x13, 0, 0, 6, 0x21, 0, 0x37, 0x0b, 0, 0, 0,
    ];
    let header = 11;
    let mut dies = vec![1];
    let character = dies.len() + header;
    dies.extend(b"\x02char\0\x01\x06");
    let integer = dies.len() + header;
    dies.extend(b"\x02int\0\x04\x05");
    let array = dies.len() + header;
    dies.push(5);
    let element = reference(&mut dies);
    dies.extend([6, 0, 0]);
    dies.extend(b"\x03s\0\x08");
    let mut types = vec![(element, integer)];
    for (name, ty, at) in [("a", character, 0u8), ("none", array, 4), ("b", integer, 4)] {
        dies.push(4);
        dies.extend(name.as_bytes());
        dies.push(0);
        types.push((reference(&mut dies), ty));
        dies.push(at);
    }
    dies.extend([0, 0]);
    for (at, target) in types {
        patch(&mut dies, at, target);
    }
    let image = super::super::testing::image(&information(&dies), &abbreviations);
    let dwarf = super::super::load(&image);
    let unit = super::Types::of_unit(super::super::units(&dwarf).next().unwrap());
    let definitions = super::definitions(&dwarf, &unit, None);
    assert_eq!(
        definitions[0].members,
        ["char a;", "uint8_t gap_0x1[0x3];", "int b;"]
    );
}
