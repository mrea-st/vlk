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
    let unit = dwarf.unit(dwarf.units().next().unwrap().unwrap()).unwrap();
    let definitions = super::definitions(&dwarf, &unit, None);
    assert_eq!(definitions.len(), 1);
    assert_eq!(definitions[0].name, "struct pair");
    assert_eq!(definitions[0].fields, ["a", "b"]);
    assert_eq!(
        super::type_name(&dwarf, &unit, gimli::UnitOffset(pointer), 8),
        Some(CType::pointer_to(CType::Named("struct pair".into())))
    );
}
