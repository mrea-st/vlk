use std::sync::OnceLock;

use super::*;
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Expr, FunctionIr, Stmt};
use vlk_loader::loader::dwarf::calls::CallIndex;
use vlk_program::program::Program;
use vlk_types::types::abi::{LayoutField, LayoutKind, TypeLayout};
use vlk_types::types::{CallKind, Convention};

fn declaration_for(profile: AbiProfile, count: usize) -> Arc<CallDeclaration> {
    let layout = vlk_types::types::abi::TypeLayout {
        size: 8,
        alignment: Some(8),
        kind: vlk_types::types::abi::LayoutKind::Integer,
        trivial: true,
    };
    Arc::new(CallDeclaration {
        signature: DeclaredSignature {
            params: (0..count).map(|i| (format!("a{i}"), CType::U64)).collect(),
            ret: CType::U64,
            variadic: false,
            abi: crate::analysis::abi::allocate(
                profile,
                &vec![layout.clone(); count],
                Some(&layout),
            ),
        },
        sources: Vec::new(),
    })
}

fn call(args: Vec<Expr>) -> Stmt {
    Stmt::Call {
        kind: CallKind::Invoke,
        target: Some(0x1000),
        through: None,
        convention: Convention::Aapcs64,
        args: Some(args),
        floats_named: true,
        outputs: Vec::new(),
        clobbers: Some(Default::default()),
        via: None,
        pushed_args: 0,
        stack_depth: 0,
        argument_bytes: None,
        at: None,
    }
}

/// A program whose function at 0x1000 has `declaration`.
fn declaring(image: Image, declaration: Arc<CallDeclaration>) -> Program {
    let program = Program::new(image);
    let cell = Arc::new(OnceLock::new());
    cell.set(Ok(Some(declaration))).unwrap();
    program
        .image
        .call_declarations
        .addresses
        .lock()
        .unwrap()
        .insert(0x1000, cell);
    program
}

#[test]
fn printable_signatures_require_whole_scalars_in_argument_order() {
    for (profile, convention, count) in [
        (AbiProfile::SysV, Convention::SysV, 6),
        (AbiProfile::Win64, Convention::Win64, 4),
        (AbiProfile::Aapcs64, Convention::Aapcs64, 8),
    ] {
        let declaration = declaration_for(profile, count);
        assert!(printable(&declaration.signature, convention));
        assert!(printable(
            &declaration_for(profile, count + 1).signature,
            convention
        ));
        let mut signature = declaration.signature.clone();
        signature.variadic = true;
        assert!(!printable(&signature, convention));
        signature.variadic = false;
        signature.ret = CType::int(1, false);
        assert!(!printable(&signature, convention));
        signature.ret = CType::Void;
        assert!(!printable(&signature, convention));
        signature.ret = CType::U64;
        signature.params[0].1 = CType::pointer_to(CType::Named("struct item".into()));
        assert!(!printable(&signature, convention));
        signature.params[0].1 = CType::pointer_to(CType::Void);
        assert!(printable(&signature, convention));
        let abi = signature.abi.as_mut().unwrap();
        let vlk_types::types::Passing::Direct(pieces) = &mut abi.arguments[0].passing else {
            panic!("direct scalar");
        };
        pieces[0].bytes = 4;
        assert!(!printable(&signature, convention));
    }
}

#[test]
fn a_shared_prototype_requires_every_call_to_fit() {
    let program = declaring(
        Image::from_code(Isa::AArch64, 0, Vec::new()),
        declaration_for(AbiProfile::Aapcs64, 1),
    );
    let good = call(vec![Expr::Const(1)]);
    let ir = FunctionIr::single_block(Isa::AArch64, vec![good.clone()]);
    assert_eq!(printable_signatures(&program, &ir).len(), 1);
    for args in [
        None,
        Some(Vec::new()),
        Some(vec![Expr::Const(1), Expr::Const(2)]),
    ] {
        let mut bad = good.clone();
        if let Stmt::Call { args: values, .. } = &mut bad {
            *values = args;
        }
        for stmts in [vec![good.clone(), bad.clone()], vec![bad, good.clone()]] {
            let ir = FunctionIr::single_block(Isa::AArch64, stmts);
            assert!(printable_signatures(&program, &ir).is_empty());
        }
    }
}

#[test]
fn a_declared_32_bit_result_requires_a_proven_32_bit_machine_result() {
    let mut declaration = declaration_for(AbiProfile::Aapcs64, 1);
    let signature = &mut Arc::get_mut(&mut declaration).unwrap().signature;
    signature.ret = CType::I32;
    let result = signature.abi.as_mut().unwrap().result.as_mut().unwrap();
    result.size = 4;
    result.alignment = 4;
    result.defined_bits = vec![(0, 32)];
    if let vlk_types::types::Passing::Direct(pieces) = &mut result.passing {
        pieces[0].bytes = 4;
    }
    let program = declaring(Image::from_code(Isa::AArch64, 0, Vec::new()), declaration);
    let ir = FunctionIr::single_block(Isa::AArch64, vec![call(vec![Expr::Const(1)])]);
    program
        .summaries
        .write()
        .unwrap()
        .insert(0x1000, Default::default());
    assert!(printable_signatures(&program, &ir).is_empty());
    program
        .summaries
        .write()
        .unwrap()
        .get_mut(&0x1000)
        .unwrap()
        .narrow_return = true;
    assert_eq!(printable_signatures(&program, &ir).len(), 1);
}

#[test]
fn a_function_address_used_as_a_value_takes_the_declared_prototype() {
    let mut image = Image::from_code(Isa::AArch64, 0, Vec::new());
    image.functions.insert(
        0x1000,
        vlk_loader::loader::Function {
            addr: 0x1000,
            size: Some(0x10),
            size_estimated: false,
            name: None,
            aliases: Vec::new(),
            library: None,
            sources: Vec::new(),
        },
    );
    let program = declaring(image, declaration_for(AbiProfile::Aapcs64, 1));
    let returning = |value| {
        vec![Stmt::Ret {
            value: Expr::bin(BinOp::Add, Expr::reg(1, 64), value),
            at: None,
        }]
    };
    let found = |stmts| {
        printable_signatures(&program, &FunctionIr::single_block(Isa::AArch64, stmts))
            .into_keys()
            .collect::<Vec<_>>()
    };
    assert_eq!(found(returning(Expr::Const(0x1000))), [0x1000]);
    // A constant that is no function's address names no prototype.
    assert!(found(returning(Expr::Const(0x2000))).is_empty());
    // A call that does not fit refuses the prototype for the address too.
    let mut stmts = vec![call(Vec::new())];
    stmts.extend(returning(Expr::Const(0x1000)));
    assert!(found(stmts).is_empty());
}

#[test]
fn a_call_of_the_function_itself_needs_its_definition_to_match_the_declaration() {
    let program = declaring(
        Image::from_code(Isa::AArch64, 0, Vec::new()),
        declaration_for(AbiProfile::Aapcs64, 1),
    );
    let mut ir = FunctionIr::single_block(Isa::AArch64, vec![call(vec![Expr::Const(1)])]);
    ir.addr = 0x1000;
    ir.params = vec![vlk_types::types::Param {
        index: 0,
        name: "a0".to_owned(),
        ty: CType::U64,
    }];
    assert_eq!(printable_signatures(&program, &ir).len(), 1);
    for (name, change) in [
        (
            "another result type",
            (|ir| ir.ret_type = CType::I64) as fn(&mut FunctionIr),
        ),
        ("another parameter type", |ir| ir.params[0].ty = CType::I64),
        ("another parameter count", |ir| ir.params.clear()),
    ] {
        let mut ir = ir.clone();
        change(&mut ir);
        assert!(printable_signatures(&program, &ir).is_empty(), "{name}");
    }
}

mod declarations {
    use super::*;
    use vlk_base::target::Isa;
    use vlk_loader::loader::dwarf::FunctionTypes;
    use vlk_types::types::CType;
    use vlk_types::types::calls::{CallType, TypeGraph};

    fn source(unit: u64, die: usize) -> TypeSource {
        TypeSource { unit, die }
    }

    fn typed_unit(unit: u64, aggregate: bool, field: &str) -> (TypeSource, Arc<CallUnit>) {
        let integer = TypeLayout {
            size: 8,
            alignment: Some(8),
            kind: LayoutKind::Integer,
            trivial: true,
        };
        let layout = if aggregate {
            TypeLayout {
                kind: LayoutKind::Struct(vec![LayoutField {
                    bit_offset: 0,
                    bit_size: None,
                    defined: true,
                    layout: integer.clone(),
                }]),
                ..integer
            }
        } else {
            integer
        };
        let ty = if aggregate {
            CType::Named("struct shared".to_owned())
        } else {
            CType::U64
        };
        let root = source(unit, 1);
        let function = source(unit, 2);
        let types = FunctionTypes {
            globals: Vec::new(),
            locals: Vec::new(),
            registers: Vec::new(),
            param_function_results: Vec::new(),
            params: vec![(Some("value".to_owned()), Some(ty.clone()))],
            ret: Some(ty.clone()),
            ret_aggregate_size: aggregate.then_some(8),
            param_aggregate_sizes: vec![aggregate.then_some(8)],
            variadic: false,
            members: Vec::new(),
            embedded_members: Vec::new(),
            union_members: Vec::new(),
            definitions: Vec::new(),
            param_layouts: vec![Ok(layout.clone())],
            ret_layout: Ok(Some(layout.clone())),
            abi_profile: Ok(AbiProfile::Aapcs64),
            source: FunctionSource {
                function,
                parameters: vec![Some(root)],
                result: Some(root),
            },
        };
        let mut found = CallUnit::default();
        found.functions.insert(function, Ok(types));
        let mut graph = TypeGraph::default();
        graph.types.insert(
            root,
            CallType {
                tag: if aggregate {
                    gimli::DW_TAG_structure_type.0
                } else {
                    gimli::DW_TAG_base_type.0
                },
                name: aggregate.then(|| "shared".to_owned()),
                layout: Ok(layout),
                dimensions: Vec::new(),
                enumerators: Vec::new(),
                spelling: Some(ty),
                size: Some(8),
                encoding: (!aggregate).then_some(u16::from(gimli::DW_ATE_unsigned.0)),
                references: Vec::new(),
                members: Vec::new(),
                complete: true,
                pointer: false,
                aggregate,
            },
        );
        if aggregate {
            graph.definitions.insert(
                root,
                Definition {
                    name: "struct shared".to_owned(),
                    members: vec![format!("uint64_t {field};")],
                    fields: vec![field.to_owned()],
                    contains: Vec::new(),
                    size: 8,
                    alignment: Some(8),
                    compatible_profiles: vec![AbiProfile::Aapcs64],
                },
            );
        }
        found.graph = Arc::new(graph);
        (function, Arc::new(found))
    }

    #[test]
    fn generated_member_comparison_follows_source_types_and_gap_extents() {
        let (_, mut left) = typed_unit(0, true, "value");
        let (_, mut right) = typed_unit(32, true, "value");
        for (unit, id) in [(&mut left, 0), (&mut right, 32)] {
            let graph = Arc::get_mut(&mut Arc::get_mut(unit).unwrap().graph).unwrap();
            graph.generated_members.insert(
                source(id, 1),
                vec![CallMember::Bytes {
                    offset: 0,
                    bytes: 8,
                }],
            );
        }
        let call_source = |unit: &Arc<CallUnit>, id| CallSource {
            source: FunctionSource {
                function: source(id, 2),
                parameters: vec![Some(source(id, 1))],
                result: Some(source(id, 1)),
            },
            graph: unit.graph.clone(),
            required_types: vec![source(id, 1)],
            required_definitions: vec![source(id, 1)],
        };
        assert!(same_types(&call_source(&left, 0), &call_source(&right, 32)));
        Arc::get_mut(&mut Arc::get_mut(&mut right).unwrap().graph)
            .unwrap()
            .generated_members
            .insert(
                source(32, 1),
                vec![CallMember::Bytes {
                    offset: 0,
                    bytes: 7,
                }],
            );
        assert!(!same_types(
            &call_source(&left, 0),
            &call_source(&right, 32)
        ));
        for (unit, id) in [(&mut left, 0), (&mut right, 32)] {
            let (_, mut scalar) = typed_unit(id, false, "");
            let scalar = Arc::get_mut(&mut Arc::get_mut(&mut scalar).unwrap().graph)
                .unwrap()
                .types
                .remove(&source(id, 1))
                .unwrap();
            let graph = Arc::get_mut(&mut Arc::get_mut(unit).unwrap().graph).unwrap();
            graph.types.insert(source(id, 3), scalar);
            graph.generated_members.insert(
                source(id, 1),
                vec![CallMember::Field {
                    name: "value".to_owned(),
                    ty: source(id, 3),
                    offset: 0,
                    bytes: graph.types[&source(id, 3)].layout.as_ref().unwrap().size,
                }],
            );
        }
        assert!(same_types(&call_source(&left, 0), &call_source(&right, 32)));
        Arc::get_mut(&mut Arc::get_mut(&mut right).unwrap().graph)
            .unwrap()
            .types
            .get_mut(&source(32, 3))
            .unwrap()
            .encoding = Some(5);
        assert!(!same_types(
            &call_source(&left, 0),
            &call_source(&right, 32)
        ));
    }

    fn seeded_image(candidates: &[(u64, TypeSource, Arc<CallUnit>)]) -> Image {
        let image = Image::from_code(Isa::AArch64, 0, Vec::new());
        let mut index = CallIndex::default();
        for (address, source, unit) in candidates {
            index.addresses.entry(*address).or_default().push(*source);
            let cell = Arc::new(OnceLock::new());
            cell.set(Ok(unit.clone())).expect("new unit cell");
            image
                .call_declarations
                .units
                .lock()
                .unwrap()
                .insert(source.unit, cell);
        }
        image
            .call_declarations
            .index
            .set(Ok(index))
            .expect("new index");
        image
    }

    #[test]
    fn identical_tag_spelling_at_different_addresses_does_not_merge_types() {
        let (a, first) = typed_unit(0, true, "left");
        let (b, second) = typed_unit(100, true, "right");
        let image = seeded_image(&[(0x1000, a, first), (0x2000, b, second)]);
        let first = declaration(&image, 0x1000).unwrap().unwrap();
        let second = declaration(&image, 0x2000).unwrap().unwrap();
        assert_ne!(
            first.sources[0].required_types,
            second.sources[0].required_types
        );
        assert_eq!(first.signature.params[0].1, second.signature.params[0].1);
    }

    #[test]
    fn declaration_admission() {
        let unit = |unit, field| typed_unit(unit, false, field);
        let changed = |unit: u64, change: fn(&mut FunctionTypes)| {
            let (id, mut found) = typed_unit(unit, false, "word");
            change(
                Arc::get_mut(&mut found)
                    .unwrap()
                    .functions
                    .get_mut(&id)
                    .unwrap()
                    .as_mut()
                    .unwrap(),
            );
            (id, found)
        };
        let with_range = |mut image: Image, range: std::ops::Range<u64>| {
            let index = &mut image.call_declarations.index;
            if index.get().is_none() {
                index.set(Ok(CallIndex::default())).expect("new index");
            }
            let index = index.get_mut().unwrap().as_mut().unwrap();
            index.unresolved_ranges.push(range);
            image
        };
        let go = {
            let mut image = Image::from_code(Isa::X86_64, 0, Vec::new());
            image.go = true;
            image.functions.insert(
                0x1000,
                vlk_loader::loader::Function {
                    addr: 0x1000,
                    size: Some(0x10),
                    size_estimated: false,
                    name: None,
                    aliases: Vec::new(),
                    library: None,
                    sources: vec![vlk_loader::loader::NameSource::Pclntab],
                },
            );
            image
        };
        let scalar = || {
            let (id, found) = unit(0, "word");
            seeded_image(&[(0x1000, id, found)])
        };
        let (left, left_unit) = typed_unit(0, true, "word");
        let (equal, equal_unit) = typed_unit(100, true, "word");
        let (other, other_unit) = typed_unit(100, true, "other");
        let (word, word_unit) = unit(0, "word");
        let (incomplete, incomplete_unit) = changed(100, |types| types.params[0].1 = None);
        let (variadic, variadic_unit) = changed(0, |types| types.variadic = true);
        // Each answer is the cached one when asked again.
        type Row = (&'static str, Image, u64, Result<Option<usize>, AbiIssue>);
        let rows: Vec<Row> = vec![
            ("a scalar declaration", scalar(), 0x1000, Ok(Some(1))),
            (
                "no debug information",
                Image::from_code(Isa::AArch64, 0, Vec::new()),
                0x1000,
                Ok(None),
            ),
            (
                "a Go function",
                go,
                0x1000,
                Err(AbiIssue::UnsupportedProfile),
            ),
            (
                "an architecture without a profile",
                Image::from_code(Isa::Unsupported, 0, Vec::new()),
                0x1000,
                Err(AbiIssue::UnsupportedProfile),
            ),
            (
                "a variadic declaration",
                seeded_image(&[(0x1000, variadic, variadic_unit)]),
                0x1000,
                Err(AbiIssue::UnsupportedProfile),
            ),
            (
                "an address inside a range without a declaration",
                with_range(
                    Image::from_code(Isa::AArch64, 0, Vec::new()),
                    0x1000..0x1010,
                ),
                0x1000,
                Err(AbiIssue::UnknownLayout),
            ),
            (
                "an address past that range",
                with_range(
                    Image::from_code(Isa::AArch64, 0, Vec::new()),
                    0x1000..0x1010,
                ),
                0x1010,
                Ok(None),
            ),
            (
                "an exact entry inside another function's range",
                with_range(scalar(), 0x0ff0..0x1010),
                0x1000,
                Ok(Some(1)),
            ),
            (
                "another address inside that range",
                with_range(scalar(), 0x0ff0..0x1010),
                0x1008,
                Err(AbiIssue::UnknownLayout),
            ),
            (
                "one incomplete candidate beside a complete one",
                seeded_image(&[
                    (0x1000, word, word_unit),
                    (0x1000, incomplete, incomplete_unit),
                ]),
                0x1000,
                Err(AbiIssue::UnknownLayout),
            ),
            (
                "equivalent definitions at one address",
                seeded_image(&[
                    (0x1000, left, left_unit.clone()),
                    (0x1000, equal, equal_unit),
                ]),
                0x1000,
                Ok(Some(2)),
            ),
            (
                "definitions with other member names at one address",
                seeded_image(&[(0x1000, left, left_unit), (0x1000, other, other_unit)]),
                0x1000,
                Err(AbiIssue::IncompatibleDefinition),
            ),
        ];
        for (name, image, address, expected) in rows {
            for _ in 0..2 {
                let answer = declaration(&image, address)
                    .map(|found| found.map(|declaration| declaration.sources.len()));
                assert_eq!(answer, expected, "{name}");
            }
        }
    }

    const AGGREGATE_FIXTURE_FUNCTIONS: [&str; 11] = [
        "abi_pair_adjust",
        "abi_mixed_adjust",
        "abi_hfa1_adjust",
        "abi_hfa2_adjust",
        "abi_hfa3_adjust",
        "abi_hfa4_adjust",
        "abi_exhaust_five",
        "abi_exhaust_seven",
        "abi_indirect_make",
        "abi_exhaust_five_aligned",
        "abi_exhaust_seven_aligned",
    ];

    fn aggregate_fixture(isa: &str, optimization: &str) -> Image {
        crate::lift::load(
            &std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../..")).join(format!(
                "tests/fixtures/metrics/aggregate_abi.{isa}.{optimization}.debug.elf"
            )),
        )
        .expect("the compiled aggregate debug fixture")
    }

    fn aggregate_fixture_address(image: &Image, name: &str) -> u64 {
        let functions: Vec<_> = image
            .functions
            .values()
            .filter(|function| function.name.as_deref() == Some(name))
            .collect();
        assert_eq!(functions.len(), 1, "fixture symbol {name}");
        functions[0].addr
    }

    #[test]
    fn compiled_aggregate_declarations_match_the_definitions_debug_information() {
        let (mut accepted, mut rejected) = (0, 0);
        for isa in ["x86_64", "aarch64"] {
            for optimization in ["O0", "O2"] {
                let program = Program::new(aggregate_fixture(isa, optimization));
                let image = &program.image;
                for name in AGGREGATE_FIXTURE_FUNCTIONS {
                    let address = aggregate_fixture_address(image, name);
                    let types = crate::lift::pairs32::function_types(&program, address)
                        .expect("the definition's debug information");
                    let defined = crate::analysis::abi::declaration(
                        &types,
                        crate::lift::soft_float::declared_float_abi(image, address, false),
                    )
                    .expect("an aggregate signature");
                    match declaration(image, address) {
                        Ok(Some(found)) => {
                            assert_eq!(found.signature, defined, "{isa} {optimization} {name}");
                            assert!(defined.abi.is_ok(), "{isa} {optimization} {name}");
                            accepted += 1;
                        }
                        Err(issue) => {
                            assert_eq!(defined.abi, Err(issue), "{isa} {optimization} {name}");
                            rejected += 1;
                        }
                        Ok(None) => panic!("{isa} {optimization} {name}: no declaration"),
                    }
                }
            }
        }
        // x86-64 `abi_exhaust_seven` passes an aggregate whose stack
        // alignment the debug information leaves unknown.
        assert_eq!((accepted, rejected), (42, 2));
    }
}

mod read {
    use super::*;
    use std::path::Path;
    use vlk_loader::loader::dwarf::calls::call_unit;
    use vlk_loader::loader::dwarf::testing::{
        abbreviations, function, image, information, patch, reference,
    };

    #[test]
    fn pointer_array_shapes_are_read_without_byte_size_and_conflicts_are_rejected() {
        for shapes in [(vec![2u8], vec![3u8]), (vec![2, 6], vec![3, 4])] {
            let mut dies = vec![1, 2, 0];
            let functions = [function(&mut dies), function(&mut dies)];
            let mut arrays = Vec::new();
            let mut element_references = Vec::new();
            for (result, dimensions) in functions.into_iter().zip([&shapes.0, &shapes.1]) {
                let pointer = dies.len() + 11;
                dies.push(11);
                let target = reference(&mut dies);
                let array = dies.len() + 11;
                arrays.push(array);
                dies.push(12);
                element_references.push(reference(&mut dies));
                for count in dimensions {
                    dies.extend([13, *count]);
                }
                dies.push(0);
                patch(&mut dies, result, pointer);
                patch(&mut dies, target, array);
            }
            let integer = dies.len() + 11;
            dies.push(6);
            dies.extend(b"unsigned long\0");
            dies.extend([8, 7, 0]);
            for at in element_references {
                patch(&mut dies, at, integer);
            }
            let info = information(&dies);
            let abbrev = abbreviations();
            let image = image(&info, &abbrev);
            let unit = call_unit(&image, 0).unwrap();
            for (offset, expected) in arrays.into_iter().zip([&shapes.0, &shapes.1]) {
                let node = &unit.graph.types[&TypeSource {
                    unit: 0,
                    die: offset,
                }];
                assert_eq!(node.size, None);
                assert_eq!(
                    node.dimensions,
                    expected.iter().copied().map(u64::from).collect::<Vec<_>>()
                );
                assert!(node.layout.is_ok());
            }
            assert!(matches!(
                declaration(&image, 0x1000),
                Err(AbiIssue::IncompatibleDefinition)
            ));
        }
    }

    #[test]
    fn pointer_bitfield_positions_are_read_and_conflicting_declarations_rejected() {
        let mut dies = vec![1, 2, 0];
        let functions = [function(&mut dies), function(&mut dies)];
        let mut integer_references = Vec::new();
        let mut structures = Vec::new();
        for (result, positions) in functions.into_iter().zip([[0u8, 4], [4, 0]]) {
            let pointer = dies.len() + 11;
            dies.push(11);
            let target = reference(&mut dies);
            let structure = dies.len() + 11;
            structures.push(structure);
            dies.push(14);
            dies.extend(b"shared\0");
            dies.push(8);
            for (name, offset) in [b"a\0", b"b\0"].into_iter().zip(positions) {
                dies.push(15);
                dies.extend(name);
                integer_references.push(reference(&mut dies));
                dies.extend([offset, 4]);
            }
            dies.push(0);
            patch(&mut dies, result, pointer);
            patch(&mut dies, target, structure);
        }
        let integer = dies.len() + 11;
        dies.push(6);
        dies.extend(b"unsigned long\0");
        dies.extend([8, 7, 0]);
        for at in integer_references {
            patch(&mut dies, at, integer);
        }
        let info = information(&dies);
        let abbrev = abbreviations();
        let image = image(&info, &abbrev);
        let unit = call_unit(&image, 0).unwrap();
        let layouts: Vec<_> = structures
            .into_iter()
            .map(|die| {
                unit.graph.types[&TypeSource { unit: 0, die }]
                    .layout
                    .clone()
                    .unwrap()
            })
            .collect();
        assert_ne!(layouts[0], layouts[1]);
        assert!(matches!(
            declaration(&image, 0x1000),
            Err(AbiIssue::IncompatibleDefinition)
        ));
    }

    #[test]
    fn enum_constants_are_read_and_conflicting_declarations_rejected() {
        let mut dies = vec![1, 2, 0];
        let functions = [function(&mut dies), function(&mut dies)];
        let mut integers = Vec::new();
        let mut enums = Vec::new();
        for (result, value) in functions.into_iter().zip([1u8, 2]) {
            let enumeration = dies.len() + 11;
            enums.push(enumeration);
            dies.push(16);
            dies.extend(b"choice\0");
            integers.push(reference(&mut dies));
            dies.push(17);
            dies.extend(b"only\0");
            dies.extend([value, 0]);
            patch(&mut dies, result, enumeration);
        }
        let integer = dies.len() + 11;
        dies.push(6);
        dies.extend(b"unsigned long\0");
        dies.extend([8, 7, 0]);
        for at in integers {
            patch(&mut dies, at, integer);
        }
        let info = information(&dies);
        let abbrev = abbreviations();
        let image = image(&info, &abbrev);
        let unit = call_unit(&image, 0).unwrap();
        for (die, value) in enums.into_iter().zip([1i128, 2]) {
            let node = &unit.graph.types[&TypeSource { unit: 0, die }];
            assert_eq!(node.enumerators, vec![("only".to_owned(), value)]);
        }
        assert!(matches!(
            declaration(&image, 0x1000),
            Err(AbiIssue::IncompatibleDefinition)
        ));
    }

    #[test]
    fn codeview_callee_declarations_use_the_shared_abi_consumer() {
        for extension in ["obj", "dll"] {
            let path = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
                .join(format!("tests/fixtures/codeview/structs.O0.{extension}"));
            let image = crate::lift::load(&path).unwrap();
            for name in ["point_add", "rect_area", "big_sum"] {
                let function = image
                    .functions
                    .values()
                    .find(|f| f.name.as_deref() == Some(name))
                    .unwrap();
                let declaration = declaration(&image, function.addr)
                    .expect("read declaration")
                    .expect("declaration");
                assert!(
                    declaration.signature.abi.is_ok(),
                    "{name}: {:?}",
                    declaration.signature
                );
            }
        }
    }
}
