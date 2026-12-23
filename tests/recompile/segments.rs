use super::*;

#[test]
fn printed_segment_bases_preserve_controlled_state() {
    let offset = |index, amount: i64| {
        Expr::bin(BinOp::Add, Expr::reg(index, 64), Expr::Const(amount as u64))
    };
    let load = |addr| Expr::Load {
        addr: Box::new(addr),
        width: 8,
        signed: false,
    };
    let value_bits = |trial| 0xfedc_ba98_7654_3210 ^ trial;
    let mut candidates = Vec::new();
    for (case, name) in [
        "segment_fs_zero",
        "segment_fs_positive",
        "segment_fs_negative",
        "segment_gs_zero",
        "segment_distinct",
        "segment_store_alias",
        "segment_partial_store",
        "segment_nested",
        "segment_narrow_base",
        "segment_parameter_collision",
        "vlk_x86_fs_base",
        "segment_reserved_names",
    ]
    .into_iter()
    .enumerate()
    {
        let mut params = Vec::new();
        let mut stmts = Vec::new();
        let value = match case {
            0 => load(Expr::reg(16, 64)),
            1 | 10 => load(offset(16, 8)),
            2 => load(offset(16, -8)),
            3 => load(Expr::reg(17, 64)),
            4 => Expr::bin(BinOp::Xor, load(offset(16, 8)), load(offset(17, 8))),
            5 => {
                params.extend([
                    Param {
                        index: 7,
                        name: "alias".to_owned(),
                        ty: CType::pointer_to(CType::U64),
                    },
                    Param {
                        index: 6,
                        name: "value".to_owned(),
                        ty: CType::U64,
                    },
                ]);
                stmts.push(Stmt::store(offset(16, -8), Expr::reg(6, 64), 8));
                load(Expr::reg(7, 64))
            }
            6 => {
                params.push(Param {
                    index: 7,
                    name: "value".to_owned(),
                    ty: CType::U64,
                });
                stmts.push(Stmt::store(offset(17, -6), Expr::reg(7, 64), 2));
                load(offset(17, -8))
            }
            7 => Expr::Select {
                cond: Cond::Eq,
                lhs: Box::new(load(Expr::bin(
                    BinOp::Sub,
                    load(Expr::reg(16, 64)),
                    Expr::Const(0x20),
                ))),
                rhs: Box::new(Expr::Const(0)),
                then: Box::new(Expr::Const(1)),
                els: Box::new(Expr::Const(0)),
            },
            8 => Expr::bin(BinOp::Add, Expr::reg(16, 32), Expr::Const(1)),
            9 => {
                params.push(Param {
                    index: 7,
                    name: "fs_base".to_owned(),
                    ty: CType::U64,
                });
                Expr::bin(BinOp::Xor, Expr::reg(7, 64), load(offset(16, 8)))
            }
            11 => {
                params.push(Param {
                    index: 16,
                    name: "target_base".to_owned(),
                    ty: CType::U64,
                });
                Expr::bin(BinOp::Xor, Expr::reg(16, 64), load(offset(17, 8)))
            }
            _ => unreachable!(),
        };
        stmts.push(Stmt::ret(value));
        let ir = synthetic_ir(name, params, CType::U64, stmts);
        let inputs = (0..trials::TRIALS)
            .map(|trial| match case {
                5 => vec![
                    REGION + 0x1000 + (trial % 2) * 0x1000 - 8,
                    value_bits(trial),
                ],
                6 | 9 => vec![value_bits(trial)],
                11 => vec![REGION + 0x9000 + trial],
                _ => Vec::new(),
            })
            .collect();
        let mut candidate = printed_candidate(ir, inputs);
        if case == 11 {
            let symbols = vlk::render::Symbols {
                functions: [
                    (0x1110, "vlk_x86_fs_base".to_owned()),
                    (0x1120, "vlk_x86_gs_base".to_owned()),
                ]
                .into_iter()
                .collect(),
                ..Default::default()
            };
            let rendered = vlk::render::render_with_dependencies(&candidate.ir, &[], &symbols, &[]);
            candidate.code = rendered.code;
            candidate.segment_bases = rendered.segment_bases;
        }
        assert!(!candidate.segment_bases.is_empty(), "{name}");
        assert!(
            declared_functions(&candidate.code).is_empty(),
            "{}",
            candidate.code
        );
        if case == 4 {
            assert_eq!(candidate.segment_bases.len(), 2);
        }
        if case == 10 {
            assert!(
                candidate
                    .segment_bases
                    .iter()
                    .all(|read| read.provider != name)
            );
        }
        if case == 11 {
            assert_eq!(candidate.segment_bases.len(), 1);
            assert_eq!(candidate.segment_bases[0].segment, SegmentBase::Gs);
            assert_ne!(candidate.segment_bases[0].provider, "vlk_x86_gs_base");
        }
        candidates.push(candidate);
    }
    let fixture = Fixture {
        name: "segments".into(),
        convention: eval::Convention {
            arguments: Convention::SysV.arguments(),
            ..Default::default()
        },
        entry_registers: Vec::new(),
        initial_memory: vec![(REGION + 0x1008, 0x11), (REGION + 0x2008, 0x22)],
        functions: candidates.len(),
        excluded: BTreeMap::new(),
        candidates,
    };
    assert_eq!(fixture.candidates.len(), 12);
    for (case, candidate) in fixture.candidates.iter().enumerate() {
        for trial in 0..trials::TRIALS {
            let context = trial % 2;
            let fs = REGION + 0x1000 + context * 0x1000;
            let expected = match case {
                0 => REGION + 0x6000 + context * 0x1000,
                1 | 10 => segment_word(trial, context, 2),
                2 => segment_word(trial, context, 1),
                3 => segment_word(trial, context, 3),
                4 => segment_word(trial, context, 2) ^ segment_word(trial, context, 5),
                5 => value_bits(trial),
                6 => {
                    (segment_word(trial, context, 4) & !(0xffff << 16))
                        | ((value_bits(trial) & 0xffff) << 16)
                }
                7 => u64::from(context == 0),
                8 => (fs & 0xffff_ffff) + 1,
                9 => value_bits(trial) ^ segment_word(trial, context, 2),
                11 => (REGION + 0x9000 + trial) ^ segment_word(trial, context, 5),
                _ => unreachable!(),
            };
            let outcome = interpret(
                &fixture,
                candidate,
                trial,
                &candidate.inputs[trial as usize],
                Mode::Memory,
            )
            .expect("a controlled return");
            let Outcome::Return { value, calls, .. } = outcome else {
                panic!("{outcome:?}")
            };
            assert_eq!(value, expected, "{} trial {trial}", candidate.label);
            assert!(calls.is_empty());
        }
    }
    let scratch = scratch_dir("segments");
    let results = check(&[fixture], &scratch, Mode::Memory, &[]);
    std::fs::remove_dir_all(&scratch).ok();
    assert_comparisons(&results[0], 12);
}

#[test]
fn printed_real_segment_functions_use_controlled_state() {
    let mut fixtures = Vec::new();
    for (name, address) in [("go_probe", 0x460e80), ("rust_demo", 0x3b8e0)] {
        let mut fixture = prepare(Path::new(name), Mode::Memory);
        fixture
            .candidates
            .retain(|candidate| candidate.ir.addr == address);
        assert_eq!(
            fixture.candidates.len(),
            1,
            "{name}: expected the segment-dependent function"
        );
        assert_eq!(fixture.candidates[0].segment_bases.len(), 1);
        assert_eq!(
            fixture.candidates[0].segment_bases[0].segment,
            SegmentBase::Fs
        );
        // Go's stores to the thread block; Rust's reads a flag from it.
        assert_eq!(fixture.candidates[0].void, name.starts_with("go_"));
        fixtures.push(fixture);
    }
    let scratch = scratch_dir("real-segments");
    let results = check(&fixtures, &scratch, Mode::Memory, &[]);
    std::fs::remove_dir_all(&scratch).ok();
    assert_eq!(results.len(), 2);
    for result in &results {
        assert_comparisons(result, 1);
    }
}

#[test]
fn segment_dependencies_reject_missing_state() {
    let mut candidate = printed_candidate(
        synthetic_ir(
            "missing_segment",
            Vec::new(),
            CType::U64,
            vec![Stmt::ret(Expr::reg(16, 64))],
        ),
        (0..trials::TRIALS).map(|_| Vec::new()).collect(),
    );
    assert_eq!(candidate.segment_bases.len(), 1);
    candidate.states.clear();
    assert!(segment_state(&candidate, 0).is_err());
    candidate.states = segment_states();
    candidate.states[0].fs = None;
    assert!(segment_state(&candidate, 0).is_err());
}

#[test]
fn segment_fixture_overlays_preserve_region_boundaries() {
    let address = REGION + REGION_SIZE - 4;
    let load = |addr, width| Expr::Load {
        addr: Box::new(Expr::Const(addr)),
        width,
        signed: false,
    };
    let value = Expr::bin(
        BinOp::Xor,
        Expr::bin(
            BinOp::Or,
            load(address, 4),
            Expr::bin(BinOp::Shl, load(address + 4, 4), Expr::Const(32)),
        ),
        Expr::bin(
            BinOp::Or,
            load(address - 1, 1),
            Expr::bin(BinOp::Shl, load(address + 10, 1), Expr::Const(8)),
        ),
    );
    let candidate = printed_candidate(
        synthetic_ir(
            "fixture_boundary",
            Vec::new(),
            CType::U64,
            vec![Stmt::ret(value)],
        ),
        (0..trials::TRIALS).map(|_| Vec::new()).collect(),
    );
    assert!(candidate.segment_bases.is_empty());
    let fixture = Fixture {
        name: "segment-fixture-boundary".into(),
        convention: eval::Convention {
            arguments: Convention::SysV.arguments(),
            ..Default::default()
        },
        entry_registers: Vec::new(),
        initial_memory: vec![
            (address, 0x0123_4567_89ab_cdef),
            (address + 2, 0xfedc_ba98_7654_3210),
            (address + 10, 0x1122_3344_5566_775a),
        ],
        functions: 1,
        excluded: BTreeMap::new(),
        candidates: vec![candidate],
    };
    for trial in 0..trials::TRIALS {
        let outcome = interpret(&fixture, &fixture.candidates[0], trial, &[], Mode::Memory)
            .expect("defined fixture bytes");
        let Outcome::Return { value, .. } = outcome else {
            panic!("{outcome:?}")
        };
        assert_eq!(
            value,
            0xba98_7654_3210_cdef ^ (eval::hash(trial, address - 1) & 0xff) ^ 0x5a00
        );
    }
    let scratch = scratch_dir("segment-fixture-boundary");
    let results = check(&[fixture], &scratch, Mode::Memory, &[]);
    std::fs::remove_dir_all(&scratch).ok();
    assert_comparisons(&results[0], 1);
}

#[test]
fn segment_state_checks_ignore_void_returns_but_preserve_effects() {
    let address = REGION + 0x1230;
    let memory = [(address, 0)];
    let run = |ir: &FunctionIr, seed| {
        eval::run(
            ir,
            &eval::Setup {
                seed,
                convention: eval::Convention {
                    arguments: Convention::SysV.arguments(),
                    ..Default::default()
                },
                memory: &memory,
                step_limit: trials::STEP_LIMIT,
                ..Default::default()
            },
        )
    };
    let candidate = |value, returned| {
        printed_candidate(
            synthetic_ir(
                "void_effects",
                Vec::new(),
                CType::Void,
                vec![
                    Stmt {
                        at: None,
                        kind: StmtKind::Store {
                            addr: Expr::Const(address),
                            width: 8,
                            value,
                        },
                    },
                    Stmt::ret(returned),
                ],
            ),
            (0..trials::TRIALS).map(|_| Vec::new()).collect(),
        )
    };
    let mut defined_store = candidate(Expr::Const(5), Expr::reg(0, 64));
    let (first, second) = (run(&defined_store.ir, 1), run(&defined_store.ir, 2));
    let (
        Outcome::Return {
            value: a,
            memory: am,
            ..
        },
        Outcome::Return {
            value: b,
            memory: bm,
            ..
        },
    ) = (&first, &second)
    else {
        panic!("expected returns")
    };
    assert_ne!(a, b);
    assert_eq!(am, bm);
    assert!(same_outcome(&first, &second, &defined_store));
    defined_store.void = false;
    defined_store.ir.ret_type = CType::U64;
    assert!(!same_outcome(&first, &second, &defined_store));

    let undefined_store = candidate(Expr::reg(3, 64), Expr::Const(0));
    let (first, second) = (run(&undefined_store.ir, 1), run(&undefined_store.ir, 2));
    let (
        Outcome::Return {
            value: a,
            memory: am,
            ..
        },
        Outcome::Return {
            value: b,
            memory: bm,
            ..
        },
    ) = (&first, &second)
    else {
        panic!("expected returns")
    };
    assert_eq!(a, b);
    assert_ne!(am, bm);
    assert!(!same_outcome(&first, &second, &undefined_store));
}

#[test]
fn segment_provider_rebinding_preserves_other_c_tokens() {
    let code = "provider(); provider_more(); /* provider */\n// provider\n\"provider\\\"\" '\\'';";
    let expected =
        "rebound(); provider_more(); /* provider */\n// provider\n\"provider\\\"\" '\\'';";
    assert_eq!(replace_c_identifier(code, "provider", "rebound"), expected);
}

#[test]
fn segment_providers_need_an_adapter_and_do_not_replace_function_addresses() {
    let state = printed_candidate(
        synthetic_ir(
            "segment_binding",
            Vec::new(),
            CType::U64,
            vec![Stmt::ret(Expr::reg(16, 64))],
        ),
        (0..trials::TRIALS).map(|_| Vec::new()).collect(),
    );
    assert_eq!(state.segment_bases.len(), 1);
    assert!(declared_functions(&state.code).is_empty());
    let provider = &state.segment_bases[0].provider;
    let scratch = scratch_dir("segment-binding");
    let unbound = scratch.join("unbound.c");
    std::fs::write(
        &unbound,
        format!(
            "{HEADER}{}\nint main(void) {{ return (int)segment_binding(); }}\n",
            state.code
        ),
    )
    .expect("saved source");
    let syntax = Command::new(compiler())
        .args(FLAGS)
        .arg("-fsyntax-only")
        .arg(&unbound)
        .output()
        .expect("a C compiler");
    assert!(
        syntax.status.success(),
        "{}",
        String::from_utf8_lossy(&syntax.stderr)
    );
    let linked = Command::new(compiler())
        .args(FLAGS)
        .arg(&unbound)
        .arg("-o")
        .arg(scratch.join("unbound"))
        .output()
        .expect("a C compiler");
    assert!(
        !linked.status.success(),
        "a missing state adapter must not link"
    );
    assert!(
        String::from_utf8_lossy(&linked.stderr).contains(provider),
        "{}",
        String::from_utf8_lossy(&linked.stderr)
    );

    let mut address = printed_candidate(
        synthetic_ir(
            "address_binding",
            Vec::new(),
            CType::U64,
            vec![Stmt::ret(Expr::Const(0))],
        ),
        (0..trials::TRIALS).map(|_| Vec::new()).collect(),
    );
    // This address value is checked for compilation and binding, not execution.
    address.code = format!(
        "void {provider}(void);\nuint64_t address_binding(void) {{\n    return (uint64_t)(uintptr_t)&{provider};\n}}\n"
    );
    assert_eq!(declared_functions(&address.code), vec![provider.as_str()]);
    let source = program(&[&state, &address], &[&[], &[]], &[0, 1], Mode::Memory);
    assert!(source.text.contains(&format!("void {provider}(void) {{}}")));
    assert!(!source.text.contains(&format!("uint64_t {provider}(void)")));
    let executable = build(&source, &scratch, "-O0", &[]);
    assert!(executable.is_file());
    std::fs::remove_dir_all(&scratch).ok();
}
