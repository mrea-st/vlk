use std::sync::OnceLock;

use super::*;
use vlk_base::target::Isa;
use vlk_ir::ir::{Expr, FunctionIr, Stmt};
use vlk_loader::loader::dwarf::calls::CallIndex;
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
        at: None,
    }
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
    let program = vlk_program::program::Program::new(Image::from_code(Isa::AArch64, 0, Vec::new()));
    let cell = Arc::new(OnceLock::new());
    cell.set(Ok(Some(declaration_for(AbiProfile::Aapcs64, 1))))
        .unwrap();
    program
        .image
        .call_declarations
        .addresses
        .lock()
        .unwrap()
        .insert(0x1000, cell);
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
    let program = vlk_program::program::Program::new(Image::from_code(Isa::AArch64, 0, Vec::new()));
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
    let cell = Arc::new(OnceLock::new());
    cell.set(Ok(Some(declaration))).unwrap();
    program
        .image
        .call_declarations
        .addresses
        .lock()
        .unwrap()
        .insert(0x1000, cell);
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
fn fixture_declarations_are_cached() {
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures/metrics/integers.aarch64.O0.debug.elf");
    let binary = vlk::service::Binary::open(&path).unwrap();
    let image = binary.image();
    let mut count = 0;
    for function in image.functions.values() {
        let Ok(Some(record)) = declaration(image, function.addr) else {
            continue;
        };
        assert!(Arc::ptr_eq(
            &record,
            &declaration(image, function.addr).unwrap().unwrap()
        ));
        assert!(!record.sources.is_empty());
        let source = &record.sources[0];
        assert_eq!(
            source.source.parameters.len(),
            record.signature.params.len()
        );
        for id in &source.required_types {
            assert!(source.graph.types.contains_key(id));
        }
        for id in &source.required_definitions {
            assert!(source.graph.definitions.contains_key(id));
        }
        count += 1;
    }
    assert!(count > 0);
    assert!(declaration(image, u64::MAX).unwrap().is_none());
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
    fn declarations_at_distinct_addresses_share_the_same_unit_graph() {
        let (first_id, mut unit) = typed_unit(0, true, "word");
        let second_id = source(0, 3);
        let mut second = unit.functions[&first_id].as_ref().unwrap().clone();
        second.source.function = second_id;
        Arc::get_mut(&mut unit)
            .unwrap()
            .functions
            .insert(second_id, Ok(second));
        let image = seeded_image(&[(0x1000, first_id, unit.clone()), (0x2000, second_id, unit)]);
        let first = declaration(&image, 0x1000).unwrap().unwrap();
        let second = declaration(&image, 0x2000).unwrap().unwrap();
        assert!(!Arc::ptr_eq(&first, &second));
        assert!(Arc::ptr_eq(
            &first.sources[0].graph,
            &second.sources[0].graph
        ));
        assert_eq!(first.sources[0].source.function, first_id);
        assert_eq!(second.sources[0].source.function, second_id);
        assert_eq!(
            first.sources[0].required_definitions,
            second.sources[0].required_definitions
        );
    }

    #[test]
    fn a_declaration_outlives_the_image_without_retaining_the_parser_table() {
        let (id, unit) = typed_unit(0, true, "word");
        let parser = Arc::downgrade(&unit);
        let graph = Arc::downgrade(&unit.graph);
        let image = seeded_image(&[(0x1000, id, unit)]);
        let declaration = declaration(&image, 0x1000).unwrap().unwrap();
        drop(image);
        assert!(parser.upgrade().is_none());
        let retained = &declaration.sources[0];
        assert!(Arc::ptr_eq(&graph.upgrade().unwrap(), &retained.graph));
        let ty = retained.required_types[0];
        assert_eq!(retained.graph.types[&ty].name.as_deref(), Some("shared"));
        let definition = retained.required_definitions[0];
        assert_eq!(retained.graph.definitions[&definition].fields, vec!["word"]);
        assert!(declaration.signature.abi.is_ok());
        drop(declaration);
        assert!(graph.upgrade().is_none());
    }

    #[test]
    fn identical_source_offsets_in_different_images_keep_distinct_graphs() {
        let (first_id, first_unit) = typed_unit(0, true, "left");
        let (second_id, second_unit) = typed_unit(0, true, "right");
        let first_image = seeded_image(&[(0x1000, first_id, first_unit)]);
        let second_image = seeded_image(&[(0x1000, second_id, second_unit)]);
        let first = declaration(&first_image, 0x1000).unwrap().unwrap();
        let second = declaration(&second_image, 0x1000).unwrap().unwrap();
        assert_eq!(
            first.sources[0].required_types,
            second.sources[0].required_types
        );
        assert!(!Arc::ptr_eq(
            &first.sources[0].graph,
            &second.sources[0].graph
        ));
        assert!(!same_types(&first.sources[0], &second.sources[0]));
    }

    #[test]
    fn go_rejection_does_not_build_the_dwarf_index() {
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
        for _ in 0..2 {
            assert!(matches!(
                declaration(&image, 0x1000),
                Err(AbiIssue::UnsupportedProfile)
            ));
        }
        assert!(image.call_declarations.index.get().is_none());
        assert!(image.call_declarations.units.lock().unwrap().is_empty());
        assert_eq!(image.call_declarations.addresses.lock().unwrap().len(), 1);
    }

    #[test]
    fn missing_declarations_are_cached_without_type_units() {
        let image = Image::from_code(Isa::AArch64, 0, Vec::new());
        for _ in 0..2 {
            assert!(declaration(&image, 0x1000).unwrap().is_none());
        }
        assert!(
            image
                .call_declarations
                .index
                .get()
                .unwrap()
                .as_ref()
                .unwrap()
                .addresses
                .is_empty()
        );
        assert!(image.call_declarations.units.lock().unwrap().is_empty());
        assert_eq!(image.call_declarations.addresses.lock().unwrap().len(), 1);
    }

    #[test]
    fn scalar_calls_reuse_allocation_without_changing_entry_admission() {
        let (id, unit) = typed_unit(0, false, "word");
        assert!(
            crate::analysis::abi::declaration(
                unit.functions[&id].as_ref().unwrap(),
                vlk_base::target::FloatAbi::default()
            )
            .is_none()
        );
        let image = seeded_image(&[(0x1000, id, unit)]);
        let first = declaration(&image, 0x1000).unwrap().unwrap();
        let second = declaration(&image, 0x1000).unwrap().unwrap();
        assert!(Arc::ptr_eq(&first, &second));
        assert_eq!(first.signature.params.len(), 1);
        assert!(first.signature.abi.is_ok());
    }

    #[test]
    fn equivalent_candidates_keep_distinct_source_identities() {
        let (a, first) = typed_unit(0, true, "word");
        let (b, second) = typed_unit(100, true, "word");
        let image = seeded_image(&[(0x1000, a, first), (0x1000, b, second)]);
        let declaration = declaration(&image, 0x1000).unwrap().unwrap();
        assert_eq!(declaration.sources.len(), 2);
        assert_ne!(
            declaration.sources[0].required_types,
            declaration.sources[1].required_types
        );
        assert!(!Arc::ptr_eq(
            &declaration.sources[0].graph,
            &declaration.sources[1].graph
        ));
    }

    #[test]
    fn same_address_conflicting_definitions_are_rejected_and_cached() {
        let (a, first) = typed_unit(0, true, "left");
        let (b, second) = typed_unit(100, true, "right");
        let image = seeded_image(&[(0x1000, a, first), (0x1000, b, second)]);
        for _ in 0..2 {
            assert!(matches!(
                declaration(&image, 0x1000),
                Err(AbiIssue::IncompatibleDefinition)
            ));
        }
        assert_eq!(image.call_declarations.addresses.lock().unwrap().len(), 1);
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
    fn range_only_candidates_do_not_become_a_missing_declaration() {
        let image = Image::from_code(Isa::AArch64, 0, Vec::new());
        image
            .call_declarations
            .index
            .set(Ok(CallIndex {
                addresses: Default::default(),
                unresolved_ranges: std::iter::once(0x1000..0x1010).collect(),
            }))
            .expect("new index");
        assert!(matches!(
            declaration(&image, 0x1000),
            Err(AbiIssue::UnknownLayout)
        ));
        assert!(declaration(&image, 0x1010).unwrap().is_none());
        assert!(image.call_declarations.units.lock().unwrap().is_empty());
    }

    #[test]
    fn unsupported_profiles_skip_the_dwarf_index() {
        let image = Image::from_code(Isa::Unsupported, 0, Vec::new());
        assert!(matches!(
            declaration(&image, 0x1000),
            Err(AbiIssue::UnsupportedProfile)
        ));
        assert!(image.call_declarations.index.get().is_none());
        assert!(image.call_declarations.units.lock().unwrap().is_empty());
    }

    #[test]
    fn variadic_declarations_cache_the_unsupported_result() {
        let (id, mut unit) = typed_unit(0, false, "word");
        Arc::get_mut(&mut unit)
            .unwrap()
            .functions
            .get_mut(&id)
            .unwrap()
            .as_mut()
            .unwrap()
            .variadic = true;
        let image = seeded_image(&[(0x1000, id, unit)]);
        for _ in 0..2 {
            assert!(matches!(
                declaration(&image, 0x1000),
                Err(AbiIssue::UnsupportedProfile)
            ));
        }
        let cells = image.call_declarations.addresses.lock().unwrap();
        assert!(matches!(
            cells[&0x1000].get(),
            Some(Err(AbiIssue::UnsupportedProfile))
        ));
    }

    #[test]
    fn one_incomplete_candidate_prevents_first_match_admission() {
        let (first, a) = typed_unit(0, false, "word");
        let (second, mut b) = typed_unit(100, false, "word");
        Arc::get_mut(&mut b)
            .unwrap()
            .functions
            .get_mut(&second)
            .unwrap()
            .as_mut()
            .unwrap()
            .params[0]
            .1 = None;
        let image = seeded_image(&[(0x1000, first, a), (0x1000, second, b)]);
        assert!(matches!(
            declaration(&image, 0x1000),
            Err(AbiIssue::UnknownLayout)
        ));
    }

    #[test]
    fn an_exact_entry_is_not_rejected_for_another_functions_overlapping_range() {
        let (id, unit) = typed_unit(0, false, "word");
        let mut image = seeded_image(&[(0x1000, id, unit)]);
        image
            .call_declarations
            .index
            .get_mut()
            .unwrap()
            .as_mut()
            .unwrap()
            .unresolved_ranges
            .push(0x0ff0..0x1010);
        assert!(declaration(&image, 0x1000).unwrap().is_some());
        assert!(matches!(
            declaration(&image, 0x1008),
            Err(AbiIssue::UnknownLayout)
        ));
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

    fn fixture_source_types(name: &str) -> (Vec<CType>, CType) {
        let integer = || CType::Named("unsigned long long".into());
        let named = |name: &str| CType::Named(format!("struct {name}"));
        match name {
            "abi_pair_adjust" => (vec![named("abi_pair"), integer()], named("abi_pair")),
            "abi_mixed_adjust" => (
                vec![named("abi_mixed"), integer(), CType::Named("double".into())],
                named("abi_mixed"),
            ),
            "abi_indirect_make" => (vec![named("abi_pair"), integer()], named("abi_triple")),
            name if name.starts_with("abi_hfa") => {
                let value = named(&name[..8]);
                (vec![value.clone(), CType::Named("double".into())], value)
            }
            name => {
                let count = if name.starts_with("abi_exhaust_five") {
                    5
                } else {
                    7
                };
                let mut params = vec![integer(); count];
                params.push(named(if name.ends_with("_aligned") {
                    "abi_pair_aligned"
                } else {
                    "abi_pair"
                }));
                params.push(integer());
                (params, integer())
            }
        }
    }

    fn assert_fixture_root(
        graph: &TypeGraph,
        id: TypeSource,
        expected: &CType,
        profile: AbiProfile,
    ) {
        use vlk_types::types::Precision;
        let node = &graph.types[&id];
        assert!(node.complete && !node.pointer);
        assert_eq!(node.spelling.as_ref(), Some(expected));
        let CType::Named(name) = expected else {
            panic!("unexpected fixture type")
        };
        let scalar = |floating| TypeLayout {
            size: 8,
            alignment: Some(8),
            kind: if floating {
                LayoutKind::Float(Precision::Double)
            } else {
                LayoutKind::Integer
            },
            trivial: true,
        };
        if !name.starts_with("struct ") {
            assert!(!node.aggregate);
            assert_eq!(node.tag, gimli::DW_TAG_base_type.0);
            assert_eq!(node.size, Some(8));
            assert_eq!(node.layout, Ok(scalar(name == "double")));
            assert_eq!(
                node.encoding,
                Some(u16::from(if name == "double" {
                    gimli::DW_ATE_float.0
                } else {
                    gimli::DW_ATE_unsigned.0
                }))
            );
            assert!(node.references.is_empty() && node.members.is_empty());
            return;
        }
        let (fields, floats): (&[&str], &[bool]) = match name.as_str() {
            "struct abi_pair" | "struct abi_pair_aligned" => (&["low", "high"], &[false, false]),
            "struct abi_mixed" => (&["floating", "integer"], &[true, false]),
            "struct abi_hfa1" => (&["a"], &[true]),
            "struct abi_hfa2" => (&["a", "b"], &[true, true]),
            "struct abi_hfa3" => (&["a", "b", "c"], &[true, true, true]),
            "struct abi_hfa4" => (&["a", "b", "c", "d"], &[true, true, true, true]),
            "struct abi_triple" => (&["first", "second", "third"], &[false, false, false]),
            _ => panic!("unexpected fixture aggregate {name}"),
        };
        assert!(node.aggregate);
        assert_eq!(node.tag, gimli::DW_TAG_structure_type.0);
        assert_eq!(node.name.as_deref(), name.strip_prefix("struct "));
        assert_eq!(node.size, Some(fields.len() as u64 * 8));
        assert_eq!(
            node.layout,
            Ok(TypeLayout {
                size: fields.len() as u64 * 8,
                alignment: name.ends_with("_aligned").then_some(8),
                trivial: true,
                kind: LayoutKind::Struct(
                    floats
                        .iter()
                        .enumerate()
                        .map(|(index, floating)| LayoutField {
                            bit_offset: index as u64 * 64,
                            bit_size: None,
                            defined: true,
                            layout: scalar(*floating),
                        })
                        .collect()
                ),
            })
        );
        assert_eq!(
            node.members
                .iter()
                .map(|(name, _)| name.as_deref().unwrap())
                .collect::<Vec<_>>(),
            fields
        );
        assert_eq!(
            node.references,
            node.members.iter().map(|(_, id)| *id).collect::<Vec<_>>()
        );
        for ((_, member), floating) in node.members.iter().zip(floats) {
            assert_eq!(member.unit, id.unit);
            assert_fixture_root(
                graph,
                *member,
                &CType::Named(
                    if *floating {
                        "double"
                    } else {
                        "unsigned long long"
                    }
                    .into(),
                ),
                profile,
            );
        }
        let definition = &graph.definitions[&id];
        assert_eq!(definition.name, *name);
        assert_eq!(definition.size, fields.len() as u64 * 8);
        assert_eq!(definition.alignment, Some(8));
        assert_eq!(definition.fields, fields);
        assert_eq!(definition.compatible_profiles, [profile]);
    }

    fn assert_fixture_call_binding(name: &str, signature: &DeclaredSignature, profile: AbiProfile) {
        use vlk_types::types::{AbiLocation, AbiPiece, Passing, RegisterClass};
        let x86 = profile == AbiProfile::SysV;
        let integers: &[u16] = if x86 {
            &[7, 6, 2, 1, 8, 9]
        } else {
            &[0, 1, 2, 3, 4, 5, 6, 7]
        };
        let simd = if x86 { 18 } else { 32 };
        let piece = |register, object_offset, class| AbiPiece {
            location: AbiLocation::Register(register),
            object_offset,
            bytes: 8,
            class: Some(class),
        };
        let integer = |register| Passing::Direct(vec![piece(register, 0, RegisterClass::Integer)]);
        let float = |register| Passing::Direct(vec![piece(register, 0, RegisterClass::Simd)]);
        let pair = |a, b| {
            Passing::Direct(vec![
                piece(a, 0, RegisterClass::Integer),
                piece(b, 8, RegisterClass::Integer),
            ])
        };
        let stack = |offset, bytes| {
            Passing::Direct(vec![AbiPiece {
                location: AbiLocation::Stack(offset),
                object_offset: 0,
                bytes,
                class: None,
            }])
        };
        let hidden = || Passing::Indirect {
            pointer: AbiLocation::Register(if x86 { 7 } else { 8 }),
            returned_pointer: x86.then_some(0),
        };
        let ordinary = name.strip_suffix("_aligned").unwrap_or(name);
        let (arguments, result) = match ordinary {
            "abi_pair_adjust" => (
                vec![pair(integers[0], integers[1]), integer(integers[2])],
                pair(0, if x86 { 2 } else { 1 }),
            ),
            "abi_mixed_adjust" if x86 => (
                vec![
                    Passing::Direct(vec![
                        piece(18, 0, RegisterClass::Simd),
                        piece(7, 8, RegisterClass::Integer),
                    ]),
                    integer(6),
                    float(20),
                ],
                Passing::Direct(vec![
                    piece(18, 0, RegisterClass::Simd),
                    piece(0, 8, RegisterClass::Integer),
                ]),
            ),
            "abi_mixed_adjust" => (vec![pair(0, 1), integer(2), float(32)], pair(0, 1)),
            "abi_indirect_make" => {
                let shift = usize::from(x86);
                (
                    vec![
                        pair(integers[shift], integers[shift + 1]),
                        integer(integers[shift + 2]),
                    ],
                    hidden(),
                )
            }
            "abi_exhaust_five" => {
                let mut arguments: Vec<_> = integers[..5].iter().copied().map(integer).collect();
                arguments.push(if x86 { stack(8, 16) } else { pair(5, 6) });
                arguments.push(integer(if x86 { 9 } else { 7 }));
                (arguments, integer(0))
            }
            "abi_exhaust_seven" => {
                let mut arguments: Vec<_> = integers.iter().take(7).copied().map(integer).collect();
                if x86 {
                    arguments.push(stack(8, 8));
                }
                arguments.push(stack(if x86 { 16 } else { 0 }, 16));
                arguments.push(stack(if x86 { 32 } else { 16 }, 8));
                (arguments, integer(0))
            }
            name if name.starts_with("abi_hfa") => {
                let lanes = u16::from(name.as_bytes()[7] - b'0');
                let hfa = Passing::Direct(
                    (0..lanes)
                        .map(|lane| {
                            piece(simd + lane * 2, u64::from(lane) * 8, RegisterClass::Simd)
                        })
                        .collect(),
                );
                if x86 && lanes > 2 {
                    (vec![stack(8, u64::from(lanes) * 8), float(simd)], hidden())
                } else {
                    (vec![hfa.clone(), float(simd + lanes * 2)], hfa)
                }
            }
            _ => panic!("unexpected fixture function {name}"),
        };
        let abi = signature.abi.as_ref().expect("the real source ABI");
        assert_eq!(abi.profile, profile);
        assert_eq!(abi.arguments.len(), arguments.len());
        for (actual, expected) in abi.arguments.iter().zip(arguments) {
            assert_eq!(actual.passing, expected, "{name}");
        }
        let actual = abi.result.as_ref().expect("fixture result");
        assert_eq!(actual.passing, result, "{name}");
        let (params, returned) = fixture_source_types(name);
        for (value, ty) in abi
            .arguments
            .iter()
            .chain(&abi.result)
            .zip(params.iter().chain([&returned]))
        {
            let CType::Named(ty) = ty else {
                panic!("unexpected fixture type")
            };
            assert_eq!(value.aggregate, ty.starts_with("struct "));
            let size = match ty.as_str() {
                "struct abi_pair" | "struct abi_pair_aligned" | "struct abi_mixed" => 16,
                "struct abi_triple" => 24,
                name if name.starts_with("struct abi_hfa") => {
                    u64::from(name.as_bytes()[14] - b'0') * 8
                }
                _ => 8,
            };
            assert_eq!(value.size, size);
            assert_eq!(value.alignment, 8);
            assert_eq!(value.defined_bits, [(0, value.size * 8)]);
            value.validate().unwrap();
        }
    }

    #[test]
    fn compiled_aggregate_declarations_preserve_source_roots_and_exact_abi_locations() {
        let (mut accepted, mut rejected) = (0, 0);
        for (isa, profile) in [
            ("x86_64", AbiProfile::SysV),
            ("aarch64", AbiProfile::Aapcs64),
        ] {
            for optimization in ["O0", "O2"] {
                let image = aggregate_fixture(isa, optimization);
                assert!(image.call_declarations.index.get().is_none());
                assert!(image.call_declarations.units.lock().unwrap().is_empty());
                assert!(image.call_declarations.addresses.lock().unwrap().is_empty());
                let mut function_ids = BTreeSet::new();
                let mut declarations = Vec::new();
                for name in AGGREGATE_FIXTURE_FUNCTIONS {
                    let address = aggregate_fixture_address(&image, name);
                    if matches!((isa, name), ("x86_64", "abi_exhaust_seven")) {
                        for _ in 0..2 {
                            assert!(
                                matches!(
                                    declaration(&image, address),
                                    Err(AbiIssue::UnknownLayout)
                                ),
                                "{isa} {optimization} {name}"
                            );
                        }
                        rejected += 1;
                        continue;
                    }
                    let found = declaration(&image, address)
                        .unwrap_or_else(|issue| panic!("{isa} {optimization} {name}: {issue:?}"))
                        .expect("a real source declaration");
                    let again = declaration(&image, address).unwrap().unwrap();
                    assert!(Arc::ptr_eq(&found, &again));
                    let (params, result) = fixture_source_types(name);
                    assert_eq!(
                        found
                            .signature
                            .params
                            .iter()
                            .map(|(_, ty)| ty.clone())
                            .collect::<Vec<_>>(),
                        params
                    );
                    assert_eq!(found.signature.ret, result);
                    assert!(!found.signature.variadic);
                    assert_fixture_call_binding(name, &found.signature, profile);
                    assert_eq!(found.sources.len(), 1);
                    let source = &found.sources[0];
                    assert!(function_ids.insert(source.source.function));
                    assert_eq!(
                        image
                            .call_declarations
                            .index
                            .get()
                            .unwrap()
                            .as_ref()
                            .unwrap()
                            .addresses[&address],
                        [source.source.function]
                    );
                    assert_eq!(source.source.parameters.len(), params.len());
                    if name.ends_with("_adjust") {
                        assert_eq!(source.source.parameters[0], source.source.result);
                    }
                    let roots: Vec<_> = source
                        .source
                        .parameters
                        .iter()
                        .map(|id| id.expect("parameter source"))
                        .chain([source.source.result.expect("result source")])
                        .collect();
                    for (root, expected) in roots.iter().zip(params.iter().chain([&result])) {
                        assert_eq!(root.unit, source.source.function.unit);
                        assert_ne!(root.die, source.source.function.die);
                        assert_fixture_root(&source.graph, *root, expected, profile);
                    }
                    let required: BTreeSet<_> = roots.iter().copied().collect();
                    assert_eq!(
                        source.required_types,
                        required.into_iter().collect::<Vec<_>>()
                    );
                    let definitions: BTreeSet<_> = roots
                        .iter()
                        .zip(params.iter().chain([&result]))
                        .filter_map(|(root, ty)| {
                            matches!(ty, CType::Named(name) if name.starts_with("struct "))
                                .then_some(*root)
                        })
                        .collect();
                    assert_eq!(
                        source.required_definitions,
                        definitions.into_iter().collect::<Vec<_>>()
                    );
                    if let Some(before) = declarations.first() {
                        let before: &Arc<CallDeclaration> = before;
                        assert!(Arc::ptr_eq(&before.sources[0].graph, &source.graph));
                    }
                    declarations.push(found);
                    accepted += 1;
                }
                assert_eq!(declarations.len(), if isa == "aarch64" { 11 } else { 10 });
                assert_eq!(image.call_declarations.units.lock().unwrap().len(), 1);
                let addresses = image.call_declarations.addresses.lock().unwrap();
                assert_eq!(addresses.len(), 11);
                assert!(addresses.values().all(|cell| cell.get().is_some()));
            }
        }
        assert_eq!((accepted, rejected), (42, 2));
    }

    #[test]
    fn compiled_aggregate_address_cache_shares_graphs_without_retaining_parsers() {
        let mut checked = 0;
        for isa in ["x86_64", "aarch64"] {
            for optimization in ["O0", "O2"] {
                let image = aggregate_fixture(isa, optimization);
                let first =
                    declaration(&image, aggregate_fixture_address(&image, "abi_pair_adjust"))
                        .unwrap()
                        .unwrap();
                let second = declaration(
                    &image,
                    aggregate_fixture_address(&image, "abi_indirect_make"),
                )
                .unwrap()
                .unwrap();
                assert!(!Arc::ptr_eq(&first, &second));
                assert!(Arc::ptr_eq(
                    &first.sources[0].graph,
                    &second.sources[0].graph
                ));
                assert_eq!(
                    first.sources[0].source.parameters,
                    second.sources[0].source.parameters
                );
                assert_ne!(
                    first.sources[0].source.result,
                    second.sources[0].source.result
                );
                assert_eq!(image.call_declarations.addresses.lock().unwrap().len(), 2);
                let parser = {
                    let units = image.call_declarations.units.lock().unwrap();
                    assert_eq!(units.len(), 1);
                    Arc::downgrade(
                        units
                            .values()
                            .next()
                            .unwrap()
                            .get()
                            .unwrap()
                            .as_ref()
                            .unwrap(),
                    )
                };
                let graph = Arc::downgrade(&first.sources[0].graph);
                drop(image);
                assert!(parser.upgrade().is_none());
                assert!(graph.upgrade().is_some());
                assert_fixture_call_binding(
                    "abi_pair_adjust",
                    &first.signature,
                    if isa == "x86_64" {
                        AbiProfile::SysV
                    } else {
                        AbiProfile::Aapcs64
                    },
                );
                assert_fixture_call_binding(
                    "abi_indirect_make",
                    &second.signature,
                    if isa == "x86_64" {
                        AbiProfile::SysV
                    } else {
                        AbiProfile::Aapcs64
                    },
                );
                drop(first);
                assert!(graph.upgrade().is_some());
                drop(second);
                assert!(graph.upgrade().is_none());
                checked += 1;
            }
        }
        assert_eq!(checked, 4);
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
