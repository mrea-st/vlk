use super::{AttributeValue, CType, Kind, Slice, common, kind_of, truth, type_kind};
use std::fmt::Write as _;
use vlk::service::Binary;
use vlk::types::Structure;

pub(super) struct TruthLayout {
    size: u64,
    fields: Vec<TruthField>,
}

/// A member, or one of a structure nested in it, at its offset in the whole.
struct TruthField {
    offset: u64,
    kind: Kind,
    size: Option<u64>,
}

fn type_size(
    unit: &gimli::Unit<Slice<'_>>,
    value: Option<AttributeValue<Slice<'_>>>,
) -> Option<u64> {
    let Some(AttributeValue::UnitRef(mut offset)) = value else {
        return None;
    };
    for _ in 0..64 {
        let entry = unit.entry(offset).expect("DWARF field type");
        if let Some(size) = entry
            .attr_value(gimli::DW_AT_byte_size)
            .and_then(|value| value.udata_value())
        {
            return Some(size);
        }
        match entry.tag() {
            gimli::DW_TAG_pointer_type | gimli::DW_TAG_reference_type => {
                return Some(u64::from(unit.encoding().address_size));
            }
            gimli::DW_TAG_typedef
            | gimli::DW_TAG_const_type
            | gimli::DW_TAG_volatile_type
            | gimli::DW_TAG_restrict_type => {}
            _ => return None,
        }
        let Some(AttributeValue::UnitRef(next)) = entry.attr_value(gimli::DW_AT_type) else {
            return None;
        };
        offset = next;
    }
    None
}

pub(super) fn pointer_layout(
    unit: &gimli::Unit<Slice<'_>>,
    value: Option<AttributeValue<Slice<'_>>>,
) -> Option<TruthLayout> {
    let Some(AttributeValue::UnitRef(mut offset)) = value else {
        return None;
    };
    let mut pointer = false;
    // Bound malformed or cyclic type references.
    for _ in 0..64 {
        let entry = unit.entry(offset).expect("DWARF type");
        match entry.tag() {
            gimli::DW_TAG_pointer_type if !pointer => pointer = true,
            gimli::DW_TAG_typedef
            | gimli::DW_TAG_const_type
            | gimli::DW_TAG_volatile_type
            | gimli::DW_TAG_restrict_type => {}
            gimli::DW_TAG_structure_type if pointer => {
                let size = entry
                    .attr_value(gimli::DW_AT_byte_size)
                    .and_then(|value| value.udata_value())
                    .expect("structure size");
                let mut fields = Vec::new();
                members(unit, offset, 0, &mut fields);
                return Some(TruthLayout { size, fields });
            }
            _ => return None,
        }
        let Some(AttributeValue::UnitRef(next)) = entry.attr_value(gimli::DW_AT_type) else {
            return None;
        };
        offset = next;
    }
    None
}

/// Adds the members of the structure `offset` describes, which lies at `base`. In place of
/// a nested structure, or of an array of them, stand its own members.
fn members(
    unit: &gimli::Unit<Slice<'_>>,
    offset: gimli::UnitOffset,
    base: u64,
    fields: &mut Vec<TruthField>,
) {
    let mut tree = unit.entries_tree(Some(offset)).expect("structure tree");
    let mut children = tree.root().expect("structure root").children();
    while let Some(child) = children.next().expect("structure member") {
        let entry = child.entry();
        // Bit fields and expression locations need separate layout rules.
        if entry.tag() != gimli::DW_TAG_member || entry.attr_value(gimli::DW_AT_bit_size).is_some()
        {
            continue;
        }
        let Some(at) = entry
            .attr_value(gimli::DW_AT_data_member_location)
            .and_then(|value| value.udata_value())
        else {
            continue;
        };
        let ty = entry.attr_value(gimli::DW_AT_type);
        if let Some((nested, size, count)) = nested_structures(unit, ty) {
            for index in 0..count {
                members(unit, nested, base + at + index * size, fields);
            }
        } else {
            fields.push(TruthField {
                offset: base + at,
                kind: type_kind(unit, ty),
                size: type_size(unit, ty),
            });
        }
    }
}

/// The structure that a member of type `value` is or is an array of, with its size and how
/// many of them there are.
fn nested_structures(
    unit: &gimli::Unit<Slice<'_>>,
    value: Option<AttributeValue<Slice<'_>>>,
) -> Option<(gimli::UnitOffset, u64, u64)> {
    let mut value = value;
    let mut count = 1;
    while let Some(AttributeValue::UnitRef(offset)) = value {
        let entry = unit.entry(offset).expect("DWARF member type");
        match entry.tag() {
            gimli::DW_TAG_typedef | gimli::DW_TAG_const_type | gimli::DW_TAG_volatile_type => {}
            gimli::DW_TAG_array_type => count *= array_length(unit, offset)?,
            gimli::DW_TAG_structure_type => {
                let size = entry
                    .attr_value(gimli::DW_AT_byte_size)
                    .and_then(|value| value.udata_value())?;
                return Some((offset, size, count));
            }
            _ => return None,
        }
        value = entry.attr_value(gimli::DW_AT_type);
    }
    None
}

/// How many elements all dimensions of an array have together, where the type tells.
fn array_length(unit: &gimli::Unit<Slice<'_>>, offset: gimli::UnitOffset) -> Option<u64> {
    let mut tree = unit.entries_tree(Some(offset)).expect("array tree");
    let mut dimensions = tree.root().expect("array root").children();
    let mut length = 1;
    while let Some(dimension) = dimensions.next().expect("array dimension") {
        let number = |name| {
            dimension
                .entry()
                .attr_value(name)
                .and_then(|value| value.udata_value())
        };
        length *= number(gimli::DW_AT_count)
            .or_else(|| number(gimli::DW_AT_upper_bound).map(|last| last + 1))?;
    }
    Some(length)
}

#[derive(Default)]
struct Counts {
    correct: usize,
    wrong: usize,
    missed: usize,
}

impl Counts {
    fn add(&mut self, correct: Option<bool>) {
        match correct {
            Some(true) => self.correct += 1,
            Some(false) => self.wrong += 1,
            None => self.missed += 1,
        }
    }
}

fn compare(expected: &TruthLayout, got: Option<&Structure>, scores: &mut [Counts; 4]) {
    scores[3].add(
        got.and_then(|layout| layout.size)
            .map(|size| size == expected.size),
    );
    for field in &expected.fields {
        let found = got.and_then(|layout| layout.fields.iter().find(|(at, _)| *at == field.offset));
        scores[0].add(found.map(|_| true));
        let width = found.and_then(|(_, ty)| CType::pointer_to(ty.clone()).pointee_size(8));
        scores[1].add(
            field
                .size
                .zip(width)
                .map(|(want, got)| want == u64::from(got)),
        );
        scores[2].add(found.map(|(_, ty)| field.kind == kind_of(ty)));
    }
    if let Some(got) = got {
        for (offset, _) in &got.fields {
            if !expected.fields.iter().any(|field| field.offset == *offset) {
                for score in &mut scores[..3] {
                    score.wrong += 1;
                }
            }
        }
    }
}

fn differences(expected: &TruthLayout, got: &Structure) -> Vec<String> {
    let mut differences = Vec::new();
    if let Some(size) = got.size
        && size != expected.size
    {
        differences.push(format!("stride {size}, declared size {}", expected.size));
    }
    for (offset, ty) in &got.fields {
        let Some(field) = expected.fields.iter().find(|field| field.offset == *offset) else {
            differences.push(format!("access at {offset:#x} has no source member"));
            continue;
        };
        let width = CType::pointer_to(ty.clone()).pointee_size(8).map(u64::from);
        if width != field.size || kind_of(ty) != field.kind {
            differences.push(format!(
                "access at {offset:#x}: {ty} ({width:?} bytes), source {:?} ({:?} bytes)",
                field.kind, field.size,
            ));
        }
    }
    differences
}

#[test]
fn stripped_structure_layouts_match_debug_information() {
    let dir = common::fixtures_dir().join("metrics");
    let mut cases = Vec::new();
    for entry in std::fs::read_dir(&dir).expect("metrics fixtures") {
        let entry = entry.expect("fixture entry");
        let name = entry.file_name().to_string_lossy().into_owned();
        if name.starts_with("structs.") || name.starts_with("struct_arrays.") {
            for extension in ["elf", "dll"] {
                if let Some(case) = name.strip_suffix(&format!(".debug.{extension}")) {
                    cases.push((case.to_owned(), extension));
                }
            }
        }
    }
    cases.sort();
    assert!(!cases.is_empty());
    let mut output = String::from(
        "# fixture | metric | correct | wrong | missed\n# Access views compared with the non-bit-field source members. Nested structures, and those in arrays, are flattened:\n# an access is right where one of their own members lies at its offset with its width and type. Unions and arrays of scalars are one member.\n# Access types and strides need not be declared source types and sizes.\n",
    );
    for (case, extension) in cases {
        let expected = truth(&dir.join(format!("{case}.debug.{extension}")));
        let mut binary = Binary::open(&dir.join(format!("{case}.stripped.{extension}")))
            .expect("stripped fixture");
        let mut scores: [Counts; 4] = Default::default();
        for (addr, function) in expected {
            let analysis = binary.analysis(addr, None).ok();
            let params: Vec<_> = analysis
                .map(|analysis| {
                    analysis
                        .ir
                        .declaration
                        .params
                        .iter()
                        .filter(|param| param.name != "result")
                        .collect()
                })
                .unwrap_or_default();
            for (position, expected) in function.layouts.iter().enumerate() {
                let Some(expected) = expected else { continue };
                let param = if params.len() == function.params.len() {
                    params.get(position).copied()
                } else {
                    None
                };
                let layout = match (analysis, param) {
                    (Some(analysis), Some(param)) => {
                        analysis.ir.types.structures.iter().find(|layout| {
                            param.ty
                                == CType::pointer_to(CType::Named(format!(
                                    "struct {}",
                                    layout.name
                                )))
                        })
                    }
                    _ => None,
                };
                compare(expected, layout, &mut scores);
                if let Some(layout) = layout {
                    for difference in differences(expected, layout) {
                        writeln!(
                            output,
                            "# {case} {} parameter {position}: {difference}",
                            function.name
                        )
                        .expect("write difference");
                    }
                }
            }
        }
        for (metric, score) in [
            "field offsets",
            "field widths",
            "field types",
            "element sizes",
        ]
        .iter()
        .zip(scores)
        {
            writeln!(
                output,
                "{case} | {metric} | {} | {} | {}",
                score.correct, score.wrong, score.missed
            )
            .expect("write score");
        }
    }
    if let Some(diff) = common::check_expected(
        &common::root().join("tests/golden/structure_accuracy.txt"),
        &output,
    ) {
        panic!("structure accuracy changed: {diff}");
    }
}

#[test]
fn layout_scores_distinguish_missing_extra_and_wrong_fields() {
    let expected = TruthLayout {
        size: 16,
        fields: vec![
            TruthField {
                offset: 0,
                size: Some(4),
                kind: Kind::Scalar {
                    bytes: 4,
                    signed: true,
                },
            },
            TruthField {
                offset: 8,
                size: Some(8),
                kind: Kind::Scalar {
                    bytes: 8,
                    signed: true,
                },
            },
        ],
    };
    let got = Structure {
        name: "sample".into(),
        size: Some(24),
        elements: Vec::new(),
        fields: vec![(0, CType::U32), (4, CType::I32)],
        names: Default::default(),
    };
    let mut scores = Default::default();
    compare(&expected, Some(&got), &mut scores);
    assert_eq!(
        (scores[0].correct, scores[0].wrong, scores[0].missed),
        (1, 1, 1)
    );
    assert_eq!(
        (scores[1].correct, scores[1].wrong, scores[1].missed),
        (1, 1, 1)
    );
    assert_eq!(
        (scores[2].correct, scores[2].wrong, scores[2].missed),
        (0, 2, 1)
    );
    assert_eq!(
        (scores[3].correct, scores[3].wrong, scores[3].missed),
        (0, 1, 0)
    );
}

#[test]
fn members_of_nested_structures_and_of_arrays_of_them_have_their_own_offsets() {
    let layout = |fixture: &str, function: &str| -> Vec<(u64, Option<u64>)> {
        let path = common::fixtures_dir().join("metrics").join(fixture);
        let functions = truth(&path);
        let function = functions
            .values()
            .find(|found| found.name == function)
            .expect("the function");
        let layout = function.layouts[0].as_ref().expect("a structure");
        layout
            .fields
            .iter()
            .map(|field| (field.offset, field.size))
            .collect()
    };
    assert_eq!(
        layout("structs.x86_64.O0.debug.elf", "rect_area"),
        [0, 4, 8, 12].map(|offset| (offset, Some(4)))
    );
    // Sixteen structures of two shorts from 36 on, then the short after them.
    let shorts: Vec<u64> = layout("struct_calls.x86_64.O0.debug.elf", "state_tally")
        .into_iter()
        .filter(|(_, size)| *size == Some(2))
        .map(|(offset, _)| offset)
        .collect();
    assert_eq!(shorts, (36..=100).step_by(2).collect::<Vec<u64>>());
}
