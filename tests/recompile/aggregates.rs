use super::*;

#[test]
fn generic_comparisons_keep_declared_objects_on_the_focused_path() {
    let ir = integer_object_ir(4, false);
    for mode in [Mode::Registers, Mode::Memory] {
        assert_eq!(
            qualifies(&ir, true, mode),
            Err("takes an argument that is neither an integer nor a float")
        );
    }
    let (inputs, upper) = aggregate_inputs(&[4, 8], 1);
    let candidates = aggregate_candidates(ir.clone(), inputs, upper);
    assert_eq!(candidates.len(), 1);
    let call = candidates[0]
        .marshalling
        .as_ref()
        .expect("the focused object path");
    assert!(call.signature.abi.as_ref().unwrap().arguments[0].aggregate);
    assert_eq!(candidates[0].inputs.len(), 3);
    assert!(candidates[0].code.contains("struct bytes value"));

    for ty in [
        CType::Named("struct missing".into()),
        CType::Named("union missing".into()),
        CType::Named("long double".into()),
    ] {
        let mut unsupported = ir.clone();
        let signature = unsupported.declared_signature.as_mut().unwrap();
        signature.params[0].1 = ty.clone();
        signature.abi = Err(vlk::types::AbiIssue::UnsupportedType);
        for mode in [Mode::Registers, Mode::Memory] {
            assert_eq!(
                qualifies(&unsupported, true, mode),
                Err("takes an argument that is neither an integer nor a float")
            );
        }
        unsupported.declared_signature.as_mut().unwrap().ret = ty;
        for mode in [Mode::Registers, Mode::Memory] {
            assert_eq!(
                qualifies(&unsupported, true, mode),
                Err("returns neither an integer nor a float")
            );
        }
    }

    let mut scalar = ir;
    let signature = scalar.declared_signature.as_mut().unwrap();
    signature.params[0].1 = CType::U64;
    signature.abi = Err(vlk::types::AbiIssue::UnsupportedType);
    assert_eq!(qualifies(&scalar, true, Mode::Registers), Ok(()));

    let pointer = CType::pointer_to(CType::U64);
    let mut memory = synthetic_ir(
        "declared_pointer_store",
        vec![Param {
            index: 7,
            name: "output".into(),
            ty: pointer.clone(),
        }],
        CType::Void,
        vec![
            Stmt::store(Expr::reg(7, 64), Expr::number(1), 8),
            Stmt::ret(Expr::number(0)),
        ],
    );
    memory.declared_signature = Some(DeclaredSignature {
        params: vec![("output".into(), pointer)],
        ret: CType::Void,
        variadic: false,
        abi: Err(vlk::types::AbiIssue::UnsupportedType),
    });
    assert_eq!(qualifies(&memory, true, Mode::Memory), Ok(()));
    assert_eq!(
        qualifies(&memory, true, Mode::Registers),
        Err("returns nothing")
    );
}

/// The bits of an argument register past a structure are undefined, so a
/// body that observes them still takes the structure, whose own bits it reads.
#[test]
fn aggregate_object_view_leaves_non_object_bits_undefined() {
    let mut ir = integer_object_ir(4, false);
    ir.blocks[0].stmts = vec![Stmt::ret(Expr::reg(7, 64))];
    let code = vlk::render::render(&ir, &[], &Default::default(), &[]);
    let signature = code
        .lines()
        .find(|line| line.starts_with("uint64_t aggregate_bytes_4_scalar("))
        .expect("the function is printed");
    assert!(signature.contains("struct bytes value"), "{signature}");
    let driver = "#include <stdio.h>\n\
        int main(void) {\n\
            struct bytes value;\n\
            unsigned bits = 0x81234567u;\n\
            __builtin_memcpy(&value, &bits, 4);\n\
            return (uint32_t)aggregate_bytes_4_scalar(value, 0) != bits;\n\
        }\n";
    let directory = common::scratch("aggregate-padding");
    let source = directory.join("padding.c");
    std::fs::write(&source, format!("{code}{driver}")).expect("printed C");
    common::compiler::compile_and_run(&source).unwrap_or_else(|error| panic!("{error}\n{code}"));
}

#[test]
fn printed_aggregate_integer_objects_preserve_bounded_pieces() {
    let mut candidates = Vec::new();
    for size in 1..=16 {
        for aggregate_return in [false, true] {
            let ir = integer_object_ir(size, aggregate_return);
            let (inputs, upper) = aggregate_inputs(&[size, 8], 12);
            let batch = aggregate_candidates(ir, inputs, upper);
            assert_aggregate_oracle(&batch, |input, slice| {
                let words = size.div_ceil(8) as usize;
                let tail = input[words];
                if aggregate_return {
                    let at = slice.offset as usize / 8;
                    (input[at] ^ tail) & byte_mask(slice.bytes)
                } else {
                    input[..words]
                        .iter()
                        .enumerate()
                        .fold(tail, |value, (part, word)| {
                            value ^ (word & byte_mask((size - part as u64 * 8).min(8) as u8))
                        })
                }
            });
            candidates.extend(batch);
        }
    }
    check_candidates(
        "aggregate-integer-objects",
        candidates,
        Mode::Registers,
        &[],
    );
}

#[test]
fn printed_aggregate_capture_tracks_narrow_register_writes() {
    let mut candidates = Vec::new();
    for written in [0x1_0000_0001, 0x1_8000_0000, 0x1_ffff_ffff] {
        let mut ir = integer_object_ir(8, false);
        ir.name = Some(format!("aggregate_narrow_write_{written:x}"));
        ir.blocks[0].stmts = vec![
            Stmt::assign(
                vlk::ir::RegRef {
                    index: vlk::ir::VARIABLE_BASE,
                    width: 64,
                },
                Expr::reg(7, 64),
            ),
            Stmt::assign(
                vlk::ir::RegRef {
                    index: 7,
                    width: 32,
                },
                Expr::number(written),
            ),
            Stmt::ret(Expr::bin(
                BinOp::Xor,
                Expr::reg(vlk::ir::VARIABLE_BASE, 64),
                Expr::reg(7, 64),
            )),
        ];
        let (inputs, upper) = aggregate_inputs(&[8, 8], 12);
        let batch = aggregate_candidates(ir, inputs, upper);
        assert_aggregate_oracle(&batch, |input, _| input[0] ^ (written & 0xffff_ffff));
        candidates.extend(batch);
    }
    let mut ir = integer_object_ir(4, false);
    ir.name = Some("aggregate_capture_wide_write".into());
    let written = 0xfedc_ba98_8123_4567;
    ir.blocks[0].stmts = vec![
        Stmt::assign(
            vlk::ir::RegRef {
                index: vlk::ir::VARIABLE_BASE,
                width: 64,
            },
            Expr::reg(7, 32),
        ),
        Stmt::assign(
            vlk::ir::RegRef {
                index: 7,
                width: 64,
            },
            Expr::number(written),
        ),
        Stmt::ret(Expr::bin(
            BinOp::Xor,
            Expr::reg(vlk::ir::VARIABLE_BASE, 64),
            Expr::reg(7, 64),
        )),
    ];
    let (inputs, upper) = aggregate_inputs(&[4, 8], 12);
    let batch = aggregate_candidates(ir, inputs, upper);
    assert_aggregate_oracle(&batch, |input, _| (input[0] & 0xffff_ffff) ^ written);
    candidates.extend(batch);
    check_candidates("aggregate-narrow-write", candidates, Mode::Registers, &[]);
}

#[test]
fn printed_scalar_stack_parameter_views_preserve_loaded_values() {
    let mut candidates = Vec::new();
    for kind in ["u8", "u16", "u32", "i32", "f32", "f64"] {
        let (offset, width) = match kind {
            "u8" => (7, 1),
            "u16" => (1, 2),
            "u32" => (3, 4),
            "i32" | "f32" => (1, 4),
            "f64" => (0, 8),
            _ => unreachable!(),
        };
        let load = Expr::Load {
            addr: Box::new(Expr::bin(
                BinOp::Add,
                Expr::reg(4, 64),
                Expr::number(24 + offset),
            )),
            width,
            signed: kind == "i32",
        };
        let value = match kind {
            "f32" => Expr::Apply {
                op: Operation::FloatLess(Precision::Single),
                args: vec![load, Expr::number(u64::from(0.5f32.to_bits()))],
            },
            "f64" => Expr::Apply {
                op: Operation::FloatLess(Precision::Double),
                args: vec![load, Expr::number(0.5f64.to_bits())],
            },
            _ => load,
        };
        let ir = scalar_stack_ir(
            &format!("scalar_stack_read_{kind}"),
            3,
            vec![Stmt::ret(value)],
        );
        assert_scalar_stack_render_control(&ir);
        let (mut inputs, upper) = aggregate_inputs(&[8; 9], 12);
        for (trial, input) in inputs.iter_mut().enumerate() {
            let row = trial / 3;
            let raw = match kind {
                "f32" => u64::from([0.0f32, -0.0, 1.25, -2.5, 3.75, -4.0][row % 6].to_bits()),
                "f64" => [0.0f64, -0.0, 1.25, -2.5, 3.75, -4.0][row % 6].to_bits(),
                _ => {
                    let sign = 1u64 << (width * 8 - 1);
                    [0, 1, sign - 1, sign, byte_mask(width)][row % 5]
                }
            };
            let mask = byte_mask(width) << (8 * offset);
            input[8] = (input[8] & !mask) | ((raw << (8 * offset)) & mask);
        }
        let batch = aggregate_candidates(ir, inputs, upper);
        assert_aggregate_oracle(&batch, |input, _| {
            let raw = (input[8] >> (8 * offset)) & byte_mask(width);
            match kind {
                "i32" => (raw as i32) as i64 as u64,
                "f32" => u64::from(f32::from_bits(raw as u32) < 0.5),
                "f64" => u64::from(f64::from_bits(raw) < 0.5),
                _ => raw,
            }
        });
        candidates.extend(batch);
    }
    assert_eq!(candidates.len(), 6);
    check_candidates(
        "scalar-stack-parameter-views",
        candidates,
        Mode::Registers,
        &["-fsanitize=alignment", "-fno-sanitize-recover=alignment"],
    );
}

#[test]
fn printed_scalar_stack_parameter_stores_preserve_surrounding_bytes() {
    let address = |offset| Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::number(offset));
    let load = |offset, width| Expr::Load {
        addr: Box::new(address(offset)),
        width,
        signed: false,
    };
    let mut candidates = Vec::new();
    for width in [1u8, 2, 4] {
        let mut stmts = vec![Stmt::store(address(25), load(24, width), width)];
        for (part, offset) in [16, 24, 32].into_iter().enumerate() {
            stmts.push(Stmt::store(
                Expr::number(REGION + 0x1800 + part as u64 * 8),
                load(offset, 8),
                8,
            ));
        }
        stmts.push(Stmt::ret(load(24, 8)));
        let ir = scalar_stack_ir(&format!("scalar_stack_store_{width}"), 4, stmts);
        assert_scalar_stack_render_control(&ir);
        let (mut inputs, upper) = aggregate_inputs(&[8; 10], 12);
        for (trial, input) in inputs.iter_mut().enumerate() {
            input[8] =
                0xfedc_ba98_7654_3210 ^ (trial as u64 / 3).wrapping_mul(0x0101_0101_0101_0101);
        }
        let batch = aggregate_candidates(ir, inputs, upper);
        let fixture = Fixture {
            name: "scalar stack store oracle".into(),
            convention: Default::default(),
            entry_registers: Vec::new(),
            initial_memory: Vec::new(),
            functions: batch.len(),
            excluded: BTreeMap::new(),
            candidates: Vec::new(),
        };
        for candidate in &batch {
            for (trial, input) in candidate.inputs.iter().enumerate() {
                let before = input[8].to_le_bytes();
                let mut after = before;
                after[1..1 + usize::from(width)].copy_from_slice(&before[..usize::from(width)]);
                let changed = u64::from_le_bytes(after);
                let memory = [input[7], changed, input[9]]
                    .into_iter()
                    .enumerate()
                    .flat_map(|(part, word)| {
                        word.to_le_bytes()
                            .into_iter()
                            .enumerate()
                            .map(move |(byte, value)| {
                                (REGION + 0x1800 + part as u64 * 8 + byte as u64, value)
                            })
                    })
                    .collect();
                let outcome =
                    interpret(&fixture, candidate, trial as u64, input, Mode::Registers).unwrap();
                assert_eq!(
                    outcome,
                    Outcome::Return {
                        value: changed,
                        calls: Vec::new(),
                        memory
                    }
                );
            }
        }
        candidates.extend(batch);
    }
    assert_eq!(candidates.len(), 3);
    check_candidates(
        "scalar-stack-parameter-stores",
        candidates,
        Mode::Memory,
        &["-fsanitize=alignment", "-fno-sanitize-recover=alignment"],
    );
}

pub(super) fn scalar_stack_ir(name: &str, count: usize, stmts: Vec<Stmt>) -> FunctionIr {
    let registers = [7, 6, 2, 1, 8, 9];
    let mut ir = synthetic_ir(
        name,
        registers
            .into_iter()
            .enumerate()
            .map(|(position, index)| Param {
                index,
                name: format!("physical{position}"),
                ty: CType::U64,
            })
            .collect(),
        CType::U64,
        stmts,
    );
    ir.stack_params = (0..count)
        .map(|slot| vlk::types::StackParam {
            offset: (slot as i64 + 1) * 8,
            size: 8,
            name: format!("stack{slot}"),
            ty: CType::U64,
            position: 6 + slot,
        })
        .collect();
    let scalar = |location| ValueAbi {
        aggregate: false,
        size: 8,
        alignment: 8,
        defined_bits: vec![(0, 64)],
        passing: Passing::Direct(vec![AbiPiece {
            low: 0,
            copy: None,
            location,
            object_offset: 0,
            bytes: 8,
            class: if matches!(location, AbiLocation::Register(_)) {
                Some(RegisterClass::Integer)
            } else {
                None
            },
        }]),
    };
    ir.declared_signature = Some(DeclaredSignature {
        params: (0..6 + count)
            .map(|position| (format!("logical{position}"), CType::U64))
            .collect(),
        ret: CType::U64,
        variadic: false,
        abi: Ok(SignatureAbi {
            convention: Convention::SysV,
            arguments: registers
                .into_iter()
                .map(AbiLocation::Register)
                .chain((0..count).map(|slot| AbiLocation::Stack((slot as i64 + 1) * 8)))
                .map(scalar)
                .collect(),
            result: Some(scalar(AbiLocation::Register(0))),
        }),
    });
    ir
}

fn assert_scalar_stack_render_control(ir: &FunctionIr) {
    let abi = ir
        .declared_signature
        .as_ref()
        .expect("the scalar stack test requires a declared signature")
        .abi
        .as_ref()
        .expect("the scalar stack test requires a valid ABI");
    assert!(
        abi.arguments
            .iter()
            .chain(&abi.result)
            .all(|value| !value.aggregate)
    );
    let actual = vlk::render::render_with_dependencies(ir, &[], &Default::default(), &[]);
    let mut physical = ir.clone();
    physical.declared_signature = None;
    let expected = vlk::render::render_with_dependencies(&physical, &[], &Default::default(), &[]);
    assert_eq!(actual, expected);
}

#[test]
fn printed_aggregate_unaligned_object_accesses_preserve_bits() {
    let mut candidates = Vec::new();
    for offset in [0u64, 1] {
        for kind in ["u64", "i8", "i16", "i32", "f32", "f64"] {
            let width = match kind {
                "i8" => 1,
                "i16" => 2,
                "i32" | "f32" => 4,
                _ => 8,
            };
            let source = if kind == "u64" { 1 - offset } else { offset };
            let target = if kind == "u64" {
                offset
            } else {
                24 - u64::from(if kind.starts_with('i') { 8 } else { width }) - offset
            };
            let address = |at| Expr::bin(BinOp::Add, Expr::reg(0, 64), Expr::number(at));
            let load = |at, bytes, signed| Expr::Load {
                addr: Box::new(address(at)),
                width: bytes,
                signed,
            };
            let value = match kind {
                "f32" => Expr::Apply {
                    op: Operation::FloatAdd(Precision::Single),
                    args: vec![
                        load(source, 4, false),
                        Expr::number(u64::from(0.5f32.to_bits())),
                    ],
                },
                "f64" => Expr::Apply {
                    op: Operation::FloatAdd(Precision::Double),
                    args: vec![load(source, 8, false), Expr::number((-0.25f64).to_bits())],
                },
                _ => load(source, width, kind.starts_with('i')),
            };
            let stored = if kind.starts_with('i') { 8 } else { width };
            let ir = indirect_byte_object_ir(
                &format!("aggregate_unaligned_{kind}_{offset}"),
                vec![
                    Stmt::store(address(target), value, stored),
                    Stmt::ret(load(target, stored, false)),
                ],
            );
            let (mut inputs, upper) = aggregate_inputs(&[24, 8], 12);
            for (trial, input) in inputs.iter_mut().enumerate() {
                let row = trial / 3;
                let raw = match kind {
                    "f32" => u64::from([0.0f32, -0.0, 1.25, -2.5, 3.75, -4.0][row % 6].to_bits()),
                    "f64" => [0.0f64, -0.0, 1.25, -2.5, 3.75, -4.0][row % 6].to_bits(),
                    "i8" | "i16" | "i32" => {
                        let sign = 1u64 << (width * 8 - 1);
                        [0, 1, sign - 1, sign, byte_mask(width)][row % 5]
                    }
                    _ => continue,
                };
                for byte in 0..u64::from(width) {
                    let at = source + byte;
                    let shift = (at % 8) * 8;
                    input[at as usize / 8] = (input[at as usize / 8] & !(0xff << shift))
                        | ((raw >> (byte * 8)) & 0xff) << shift;
                }
            }
            let batch = aggregate_candidates(ir, inputs, upper);
            assert_aggregate_oracle(&batch, |input, _| {
                let bytes: Vec<_> = input[..3]
                    .iter()
                    .flat_map(|word| word.to_le_bytes())
                    .collect();
                let raw = (0..u64::from(width)).fold(0u64, |word, byte| {
                    word | u64::from(bytes[(source + byte) as usize]) << (8 * byte)
                });
                match kind {
                    "i8" => (raw as i8) as i64 as u64,
                    "i16" => (raw as i16) as i64 as u64,
                    "i32" => (raw as i32) as i64 as u64,
                    "f32" => u64::from((f32::from_bits(raw as u32) + 0.5).to_bits()),
                    "f64" => (f64::from_bits(raw) - 0.25).to_bits(),
                    _ => raw,
                }
            });
            candidates.extend(batch);
        }
    }
    check_candidates(
        "aggregate-unaligned-objects",
        candidates,
        Mode::Registers,
        &["-fsanitize=alignment", "-fno-sanitize-recover=alignment"],
    );
}

fn indirect_byte_object_ir(name: &str, stmts: Vec<Stmt>) -> FunctionIr {
    let mut ir = synthetic_ir(
        name,
        vec![
            Param {
                index: 0,
                name: "address".into(),
                ty: CType::pointer_to(CType::int(1, false)),
            },
            Param {
                index: 1,
                name: "tail".into(),
                ty: CType::U64,
            },
        ],
        CType::U64,
        stmts,
    );
    ir.isa = Isa::AArch64;
    ir.convention = Convention::Aapcs64;
    ir.definitions.push(Definition {
        name: "struct byte_object".into(),
        members: vec!["unsigned char bytes[24];".into()],
        fields: vec!["bytes".into()],
        contains: Vec::new(),
        size: 24,
        alignment: Some(1),
        compatible_with: vec![Convention::Aapcs64],
    });
    let scalar = |index| ValueAbi {
        aggregate: false,
        size: 8,
        alignment: 8,
        defined_bits: vec![(0, 64)],
        passing: Passing::Direct(vec![AbiPiece {
            low: 0,
            copy: None,
            location: AbiLocation::Register(index),
            object_offset: 0,
            bytes: 8,
            class: Some(RegisterClass::Integer),
        }]),
    };
    ir.declared_signature = Some(DeclaredSignature {
        params: vec![
            ("value".into(), CType::Named("struct byte_object".into())),
            ("tail".into(), CType::U64),
        ],
        ret: CType::U64,
        variadic: false,
        abi: Ok(SignatureAbi {
            convention: Convention::Aapcs64,
            arguments: vec![
                ValueAbi {
                    aggregate: true,
                    size: 24,
                    alignment: 1,
                    defined_bits: vec![(0, 192)],
                    passing: Passing::Indirect {
                        pointer: AbiLocation::Register(0),
                        returned_pointer: None,
                    },
                },
                scalar(1),
            ],
            result: Some(scalar(0)),
        }),
    });
    ir
}

#[test]
fn printed_aggregate_arguments_preserve_scalar_128_bit_results() {
    let mut candidates = Vec::new();
    for ty in ["unsigned __int128", "__int128"] {
        let mut ir = integer_object_ir(16, true);
        ir.name = Some(
            if ty.starts_with("unsigned") {
                "aggregate_unsigned_wide_result"
            } else {
                "aggregate_signed_wide_result"
            }
            .into(),
        );
        ir.ret_type = CType::Named(ty.into());
        let signature = ir.declared_signature.as_mut().unwrap();
        signature.ret = ir.ret_type.clone();
        let result = signature.abi.as_mut().unwrap().result.as_mut().unwrap();
        result.aggregate = false;
        result.alignment = 16;
        ir.blocks[0].stmts = vec![Stmt::ret(Expr::Apply {
            op: Operation::Results,
            args: vec![
                Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::reg(2, 64)),
                Expr::bin(BinOp::Xor, Expr::reg(6, 64), Expr::reg(2, 64)),
            ],
        })];
        let (mut inputs, upper) = aggregate_inputs(&[16, 8], 12);
        let boundaries = [
            0,
            1,
            u64::MAX,
            0x8000_0000_0000_0000,
            0x7fff_ffff_ffff_ffff,
            0x8123_4567_89ab_cdef,
        ];
        for (trial, input) in inputs.iter_mut().enumerate() {
            let row = trial / 3;
            input[0] = boundaries[row % boundaries.len()];
            input[1] = boundaries[(row + 3) % boundaries.len()];
            input[2] = boundaries[(row + 1) % boundaries.len()];
        }
        let batch = aggregate_candidates(ir, inputs, upper);
        assert_eq!(batch.len(), 2);
        assert_aggregate_oracle(&batch, |input, slice| {
            if slice.offset == 0 {
                input[0].wrapping_add(input[2])
            } else {
                input[1] ^ input[2]
            }
        });
        let high = batch
            .iter()
            .find(|candidate| candidate.marshalling.as_ref().unwrap().result.offset == 8)
            .unwrap();
        assert_ne!(
            high.inputs[0][1] ^ high.inputs[0][2],
            high.inputs[3][1] ^ high.inputs[3][2]
        );
        candidates.extend(batch);
    }
    check_candidates(
        "aggregate-scalar-wide-results",
        candidates,
        Mode::Registers,
        &[],
    );
}

#[test]
fn printed_aggregate_parameter_names_preserve_execution() {
    let mut candidates = Vec::new();
    for case in [
        "stack",
        "typedef",
        "duplicates",
        "free",
        "builtin",
        "true",
        "nullptr",
        "constexpr",
    ] {
        let mut ir = integer_object_ir(8, false);
        ir.name = Some(format!("aggregate_name_{case}"));
        let signature = ir.declared_signature.as_mut().unwrap();
        signature.params[0].0 = match case {
            "stack" => "local_0",
            "typedef" => "uint64_t",
            "builtin" => "__builtin_memcpy",
            "duplicates" => "value.x",
            "free" => "bytes",
            _ => case,
        }
        .into();
        if case == "duplicates" {
            signature.params[1].0 = "value-x".into();
        }
        match case {
            "stack" => {
                let address = Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::number((-8i64) as u64));
                ir.blocks[0].stmts = vec![
                    Stmt {
                        at: None,
                        kind: StmtKind::Store {
                            addr: address.clone(),
                            width: 8,
                            value: Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(1)),
                        },
                    },
                    Stmt::ret(Expr::bin(
                        BinOp::Xor,
                        Expr::Load {
                            addr: Box::new(address),
                            width: 8,
                            signed: false,
                        },
                        Expr::reg(6, 64),
                    )),
                ];
            }
            "typedef" => {
                ir.blocks[0].stmts = vec![
                    Stmt::assign(
                        vlk::ir::RegRef {
                            index: 7,
                            width: 32,
                        },
                        Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(1)),
                    ),
                    Stmt::ret(Expr::bin(BinOp::Xor, Expr::reg(7, 64), Expr::reg(6, 64))),
                ];
            }
            _ => {}
        }
        let (inputs, upper) = aggregate_inputs(&[8, 8], 12);
        let batch = aggregate_candidates(ir, inputs, upper);
        assert_aggregate_oracle(&batch, |input, _| {
            let first = match case {
                "stack" => input[0].wrapping_add(1),
                "typedef" => input[0].wrapping_add(1) & 0xffff_ffff,
                _ => input[0],
            };
            first ^ input[1]
        });
        if case == "free" {
            assert!(
                batch[0].code.contains("struct bytes bytes"),
                "{}",
                batch[0].code
            );
        } else if case == "stack" {
            assert!(
                batch[0].code.contains("uint64_t local_0"),
                "{}",
                batch[0].code
            );
        } else if matches!(case, "true" | "nullptr" | "constexpr") {
            assert!(
                batch[0].code.contains(&format!("struct bytes {case}_2")),
                "{}",
                batch[0].code
            );
        }
        candidates.extend(batch);
    }
    check_candidates(
        "aggregate-parameter-names",
        candidates,
        Mode::Registers,
        &[],
    );
}

#[test]
fn printed_indirect_aggregate_copy_keeps_external_stores_observable() {
    let pointer = CType::pointer_to(CType::int(1, false));
    let address = |index, offset| Expr::bin(BinOp::Add, Expr::reg(index, 64), Expr::number(offset));
    let load = |offset| Expr::Load {
        addr: Box::new(address(0, offset)),
        width: 8,
        signed: false,
    };
    let written = 0xdead_beef_8123_4567;
    let mut ir = synthetic_ir(
        "aggregate_private_copy",
        vec![
            Param {
                index: 0,
                name: "copy".into(),
                ty: pointer.clone(),
            },
            Param {
                index: 1,
                name: "output".into(),
                ty: pointer.clone(),
            },
        ],
        CType::U64,
        vec![
            Stmt::store(address(0, 8), Expr::number(written), 8),
            Stmt::store(
                Expr::reg(1, 64),
                Expr::bin(BinOp::Xor, load(0), load(16)),
                8,
            ),
            Stmt::ret(load(8)),
        ],
    );
    ir.isa = Isa::AArch64;
    ir.convention = Convention::Aapcs64;
    ir.definitions.push(Definition {
        name: "struct private_bytes".into(),
        members: vec!["unsigned char bytes[24];".into()],
        fields: vec!["bytes".into()],
        contains: Vec::new(),
        size: 24,
        alignment: Some(1),
        compatible_with: vec![Convention::Aapcs64],
    });
    let scalar = |index| ValueAbi {
        aggregate: false,
        size: 8,
        alignment: 8,
        defined_bits: vec![(0, 64)],
        passing: Passing::Direct(vec![AbiPiece {
            low: 0,
            copy: None,
            location: AbiLocation::Register(index),
            object_offset: 0,
            bytes: 8,
            class: Some(RegisterClass::Integer),
        }]),
    };
    ir.declared_signature = Some(DeclaredSignature {
        params: vec![
            ("value".into(), CType::Named("struct private_bytes".into())),
            ("output".into(), pointer),
        ],
        ret: CType::U64,
        variadic: false,
        abi: Ok(SignatureAbi {
            convention: Convention::Aapcs64,
            arguments: vec![
                ValueAbi {
                    aggregate: true,
                    size: 24,
                    alignment: 1,
                    defined_bits: vec![(0, 192)],
                    passing: Passing::Indirect {
                        pointer: AbiLocation::Register(0),
                        returned_pointer: None,
                    },
                },
                scalar(1),
            ],
            result: Some(scalar(0)),
        }),
    });
    let (mut inputs, upper) = aggregate_inputs(&[24, 8], 12);
    for input in &mut inputs {
        input[3] = REGION + 0x1800;
    }
    let mut candidates = Vec::new();
    for name in ["value", "uint64_t"] {
        let mut variant = ir.clone();
        variant.name = Some(format!("aggregate_private_copy_{name}"));
        variant.declared_signature.as_mut().unwrap().params[0].0 = name.into();
        candidates.extend(aggregate_candidates(variant, inputs.clone(), upper.clone()));
    }
    let fixture = Fixture {
        name: "aggregate private copy oracle".into(),
        convention: Default::default(),
        entry_registers: Vec::new(),
        initial_memory: Vec::new(),
        functions: candidates.len(),
        excluded: BTreeMap::new(),
        candidates: Vec::new(),
    };
    for candidate in &candidates {
        for (trial, input) in candidate.inputs.iter().enumerate() {
            let outcome =
                interpret(&fixture, candidate, trial as u64, input, Mode::Registers).unwrap();
            let expected = (input[0] ^ input[2])
                .to_le_bytes()
                .into_iter()
                .enumerate()
                .map(|(offset, byte)| (input[3] + offset as u64, byte))
                .collect();
            assert_eq!(
                outcome,
                Outcome::Return {
                    value: written,
                    calls: Vec::new(),
                    memory: expected
                }
            );
        }
    }
    check_candidates("aggregate-private-copy", candidates, Mode::Memory, &[]);
}

#[test]
fn printed_aggregate_struct_fixtures_match_independent_oracles() {
    let mut candidates = Vec::new();
    for isa in ["x86_64", "aarch64"] {
        for optimization in ["O0", "O2"] {
            let path = common::fixtures_dir()
                .join(format!("metrics/structs.{isa}.{optimization}.debug.elf"));
            let mut binary = Binary::open(&path).unwrap();
            for name in ["flags_level", "word_low_byte", "point_add", "big_sum"] {
                let address = binary.find(name).unwrap().addr;
                let mut ir = binary.analysis(address, None).unwrap().ir.clone();
                let signature = ir
                    .declared_signature
                    .as_ref()
                    .expect("the source signature");
                let abi = signature.abi.as_ref().expect("the source ABI layout");
                assert_eq!(
                    abi.convention,
                    if isa == "x86_64" {
                        Convention::SysV
                    } else {
                        Convention::Aapcs64
                    }
                );
                assert_struct_fixture_placement(name, abi);
                let sizes: Vec<_> = abi.arguments.iter().map(|argument| argument.size).collect();
                let rows = if matches!(name, "flags_level" | "word_low_byte") {
                    256
                } else {
                    12
                };
                let (mut inputs, mut upper) = aggregate_inputs(&sizes, rows);
                if name == "point_add" {
                    for (a, b) in [
                        (0, 0),
                        (u64::MAX, u64::MAX),
                        (0x7fff_ffff_7fff_ffff, 0x0000_0001_0000_0001),
                        (0x8000_0000_8000_0000, u64::MAX),
                        (0xffff_ffff_0000_0000, 0x0000_0001_ffff_ffff),
                    ] {
                        inputs.push(vec![a, b]);
                        upper.push(0);
                    }
                    if optimization == "O0" {
                        let code = vlk::render::render(&ir, &[], &Default::default(), &[]);
                        for field in ["a.x", "a.y", "b.x", "b.y", "result.x", "result.y"] {
                            assert!(code.contains(field), "{isa}: {code}");
                        }
                        assert!(!code.contains("__builtin_memcpy"), "{code}");
                        assert!(!code.contains("*(uint32_t *)"), "{code}");
                        assert!(!code.contains("(uint32_t)"), "{code}");
                        assert!(!code.contains("local_"), "{code}");
                    }
                    let code = vlk::render::render(&ir, &[], &Default::default(), &[]);
                    assert!(!code.contains("__builtin_memcpy"), "{code}");
                }
                if name == "big_sum" {
                    let code = vlk::render::render(&ir, &[], &Default::default(), &[]);
                    for field in ["value.a", "value.b", "value.c", "value.d"] {
                        assert!(code.contains(field), "{isa}: {code}");
                    }
                    assert!(!code.contains("__builtin_memcpy"), "{code}");
                    assert!(!code.contains("(uint8_t *)"), "{code}");
                }
                ir.name = Some(name.into());
                let mut batch = aggregate_candidates(ir, inputs, upper);
                assert_aggregate_oracle(&batch, |input, _| match name {
                    "flags_level" => {
                        let byte = input[0] as u8;
                        u64::from(if byte & 1 != 0 {
                            byte >> 4
                        } else {
                            (byte >> 1) & 7
                        })
                    }
                    "word_low_byte" => input[0] & 0xff,
                    "point_add" => {
                        let x = (input[0] as u32).wrapping_add(input[1] as u32);
                        let y = ((input[0] >> 32) as u32).wrapping_add((input[1] >> 32) as u32);
                        u64::from(x) | u64::from(y) << 32
                    }
                    "big_sum" => input
                        .iter()
                        .fold(0u64, |sum, value| sum.wrapping_add(*value)),
                    _ => unreachable!(),
                });
                for candidate in &mut batch {
                    candidate.label = format!("{isa} {optimization} {}", candidate.label);
                }
                candidates.extend(batch);
            }
        }
    }
    check_candidates(
        "aggregate-struct-fixtures",
        candidates,
        Mode::Registers,
        &[],
    );
}

fn assert_struct_fixture_placement(name: &str, abi: &SignatureAbi) {
    let x86 = abi.convention == Convention::SysV;
    let direct = |index, bytes| {
        Passing::Direct(vec![AbiPiece {
            low: 0,
            copy: None,
            location: AbiLocation::Register(index),
            object_offset: 0,
            bytes,
            class: Some(RegisterClass::Integer),
        }])
    };
    let arguments = &abi.arguments;
    let result = abi.result.as_ref().expect("a return layout");
    let first = if x86 { 7 } else { 0 };
    match name {
        "flags_level" | "word_low_byte" => {
            assert_eq!(arguments.len(), 1);
            assert!(arguments[0].aggregate);
            assert_eq!(arguments[0].size, 4);
            assert_eq!(arguments[0].passing, direct(first, 4));
            assert_eq!(
                result.passing,
                direct(0, if name == "flags_level" { 4 } else { 1 })
            );
        }
        "point_add" => {
            assert_eq!(arguments.len(), 2);
            for (argument, index) in arguments.iter().zip(if x86 { [7, 6] } else { [0, 1] }) {
                assert!(argument.aggregate);
                assert_eq!(argument.size, 8);
                assert_eq!(argument.passing, direct(index, 8));
            }
            assert!(result.aggregate);
            assert_eq!(result.size, 8);
            assert_eq!(result.passing, direct(0, 8));
        }
        "big_sum" => {
            assert_eq!(arguments.len(), 1);
            assert!(arguments[0].aggregate);
            assert_eq!(arguments[0].size, 32);
            assert_eq!(
                arguments[0].passing,
                if x86 {
                    Passing::Direct(vec![AbiPiece {
                        low: 0,
                        copy: None,
                        location: AbiLocation::Stack(8),
                        object_offset: 0,
                        bytes: 32,
                        class: None,
                    }])
                } else {
                    Passing::Indirect {
                        pointer: AbiLocation::Register(0),
                        returned_pointer: None,
                    }
                }
            );
            assert_eq!(result.passing, direct(0, 8));
        }
        _ => unreachable!(),
    }
}

#[test]
fn sysv_unresolved_alignment_uses_whole_function_fallback() {
    let mut checked = 0;
    let (isa, name) = ("x86_64", "abi_exhaust_seven");
    for optimization in ["O0", "O2"] {
        let path = common::fixtures_dir().join(format!(
            "metrics/aggregate_abi.{isa}.{optimization}.debug.elf"
        ));
        let mut binary = Binary::open(&path).unwrap();
        let address = binary.find(name).unwrap().addr;
        let ir = binary.analysis(address, None).unwrap().ir.clone();
        let signature = ir
            .declared_signature
            .as_ref()
            .expect("the source signature");
        assert_eq!(
            signature.abi,
            Err(vlk::types::AbiIssue::UnknownLayout),
            "{isa} {optimization} {name}"
        );
        let actual = vlk::render::render_with_dependencies(&ir, &[], &Default::default(), &[]);
        let mut physical = ir;
        physical.declared_signature = None;
        let expected =
            vlk::render::render_with_dependencies(&physical, &[], &Default::default(), &[]);
        assert_eq!(actual, expected, "{isa} {optimization} {name}");
        checked += 1;
    }
    assert_eq!(checked, 2);
}

#[test]
fn printed_aggregate_abi_fixtures_observe_every_result_piece() {
    let mut candidates = Vec::new();
    let mut ordinary = 0;
    let mut aligned = 0;
    for isa in ["x86_64", "aarch64"] {
        for optimization in ["O0", "O2"] {
            let path = common::fixtures_dir().join(format!(
                "metrics/aggregate_abi.{isa}.{optimization}.debug.elf"
            ));
            let mut binary = Binary::open(&path).unwrap();
            for name in [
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
            ] {
                if (isa, name) == ("x86_64", "abi_exhaust_seven") {
                    continue;
                }
                let address = binary.find(name).unwrap().addr;
                let mut ir = binary.analysis(address, None).unwrap().ir.clone();
                let signature = ir
                    .declared_signature
                    .as_ref()
                    .expect("the source signature");
                let abi = signature.abi.as_ref().expect("the source ABI layout");
                assert_eq!(
                    abi.convention,
                    if isa == "x86_64" {
                        Convention::SysV
                    } else {
                        Convention::Aapcs64
                    }
                );
                assert_abi_fixture_placement(name, abi);
                let sizes: Vec<_> = abi.arguments.iter().map(|argument| argument.size).collect();
                let (mut inputs, mut upper) = aggregate_inputs(&sizes, 12);
                if name.starts_with("abi_hfa") {
                    let lanes = sizes[0] as usize / 8;
                    for (trial, input) in inputs.iter_mut().enumerate() {
                        for (lane, value) in
                            [1.25f64, -2.5, 3.75, -4.0].iter().take(lanes).enumerate()
                        {
                            input[lane] = value.to_bits();
                        }
                        input[lanes] = if (trial / 3) % 2 == 0 {
                            0.5f64
                        } else {
                            -0.25f64
                        }
                        .to_bits();
                    }
                } else if name == "abi_mixed_adjust" {
                    for (trial, input) in inputs.iter_mut().enumerate() {
                        input[0] = (-2.5f64).to_bits();
                        input[3] = if (trial / 3) % 2 == 0 {
                            0.5f64
                        } else {
                            -0.25f64
                        }
                        .to_bits();
                    }
                }
                if name == "abi_hfa2_adjust" {
                    for bits in [
                        0,
                        1 << 63,
                        0x7ff0_0000_0000_0000,
                        0x7ff0_0000_0000_0001,
                        0x7ff8_0000_0000_1234,
                    ] {
                        let mut input = inputs[0].clone();
                        input[0] = bits;
                        inputs.push(input);
                        upper.push(0);
                    }
                }
                ir.name = Some(name.into());
                let mut batch = aggregate_candidates(ir, inputs, upper);
                if matches!(name, "abi_hfa1_adjust" | "abi_hfa2_adjust") {
                    for candidate in &batch {
                        assert!(candidate.code.contains("result.a ="), "{}", candidate.code);
                        assert!(
                            !candidate
                                .code
                                .contains("__builtin_memcpy((unsigned char *)&result"),
                            "{}",
                            candidate.code
                        );
                    }
                }
                assert_aggregate_oracle(&batch, |input, slice| {
                    abi_fixture_oracle(name, input, slice)
                });
                if name.starts_with("abi_hfa") {
                    let last_offset = sizes[0] - 8;
                    let last = batch
                        .iter()
                        .find(|candidate| {
                            candidate.marshalling.as_ref().unwrap().result.offset == last_offset
                        })
                        .expect("the last HFA result is observed");
                    let slice = last.marshalling.as_ref().unwrap().result;
                    assert_ne!(
                        abi_fixture_oracle(name, &last.inputs[0], slice),
                        abi_fixture_oracle(name, &last.inputs[3], slice)
                    );
                }
                for candidate in &mut batch {
                    candidate.label = format!("{isa} {optimization} {}", candidate.label);
                }
                if name.ends_with("_aligned") {
                    aligned += 1;
                } else {
                    ordinary += 1;
                }
                candidates.extend(batch);
            }
        }
    }
    assert_eq!(ordinary, 34);
    assert_eq!(aligned, 8);
    assert_eq!(candidates.len(), 82);
    check_candidates("aggregate-abi-fixtures", candidates, Mode::Registers, &[]);
}

fn abi_fixture_oracle(name: &str, input: &[u64], slice: ObjectSlice) -> u64 {
    let name = name.strip_suffix("_aligned").unwrap_or(name);
    let piece = slice.offset as usize / 8;
    match name {
        "abi_pair_adjust" => [input[0].wrapping_add(input[2]), input[1] ^ input[2]][piece],
        "abi_mixed_adjust" => [
            (f64::from_bits(input[0]) + f64::from_bits(input[3])).to_bits(),
            input[1] ^ input[2],
        ][piece],
        "abi_indirect_make" => [
            input[0].wrapping_add(input[2]),
            input[1] ^ input[2],
            input[0].wrapping_sub(input[1]),
        ][piece],
        "abi_exhaust_five" => [1u64, 3, 5, 7, 11, 13, 17, 19]
            .iter()
            .zip(input)
            .fold(0u64, |sum, (coefficient, value)| {
                sum.wrapping_add(coefficient.wrapping_mul(*value))
            }),
        "abi_exhaust_seven" => [1u64, 3, 5, 7, 11, 13, 17, 19, 23, 29]
            .iter()
            .zip(input)
            .fold(0u64, |sum, (coefficient, value)| {
                sum.wrapping_add(coefficient.wrapping_mul(*value))
            }),
        name if name.starts_with("abi_hfa") => {
            let lanes = input.len() - 1;
            if piece + 1 == lanes {
                (f64::from_bits(input[piece]) + f64::from_bits(input[lanes])).to_bits()
            } else {
                input[piece]
            }
        }
        _ => unreachable!(),
    }
}

fn assert_abi_fixture_placement(name: &str, abi: &SignatureAbi) {
    let name = name.strip_suffix("_aligned").unwrap_or(name);
    let x86 = abi.convention == Convention::SysV;
    let integer_registers: &[u16] = if x86 {
        &[7, 6, 2, 1, 8, 9]
    } else {
        &[0, 1, 2, 3, 4, 5, 6, 7]
    };
    let simd = if x86 { 18 } else { 32 };
    let reg = |index, offset, class| AbiPiece {
        low: 0,
        copy: None,
        location: AbiLocation::Register(index),
        object_offset: offset,
        bytes: 8,
        class: Some(class),
    };
    let integer = |index| Passing::Direct(vec![reg(index, 0, RegisterClass::Integer)]);
    let float = |index| Passing::Direct(vec![reg(index, 0, RegisterClass::Simd)]);
    let pair = |first, second| {
        Passing::Direct(vec![
            reg(first, 0, RegisterClass::Integer),
            reg(second, 8, RegisterClass::Integer),
        ])
    };
    let stack = |offset, bytes| {
        Passing::Direct(vec![AbiPiece {
            low: 0,
            copy: None,
            location: AbiLocation::Stack(offset),
            object_offset: 0,
            bytes,
            class: None,
        }])
    };
    let hidden = || Passing::Indirect {
        pointer: AbiLocation::Register(if x86 { 7 } else { 8 }),
        returned_pointer: if x86 { Some(0) } else { None },
    };
    let (arguments, result) = match name {
        "abi_pair_adjust" => (
            vec![
                pair(integer_registers[0], integer_registers[1]),
                integer(integer_registers[2]),
            ],
            pair(0, if x86 { 2 } else { 1 }),
        ),
        "abi_mixed_adjust" if x86 => (
            vec![
                Passing::Direct(vec![
                    reg(18, 0, RegisterClass::Simd),
                    reg(7, 8, RegisterClass::Integer),
                ]),
                integer(6),
                float(20),
            ],
            Passing::Direct(vec![
                reg(18, 0, RegisterClass::Simd),
                reg(0, 8, RegisterClass::Integer),
            ]),
        ),
        "abi_mixed_adjust" => (vec![pair(0, 1), integer(2), float(32)], pair(0, 1)),
        "abi_indirect_make" => (
            vec![
                pair(
                    integer_registers[usize::from(x86)],
                    integer_registers[usize::from(x86) + 1],
                ),
                integer(integer_registers[usize::from(x86) + 2]),
            ],
            hidden(),
        ),
        "abi_exhaust_five" => {
            let mut arguments: Vec<_> = integer_registers[..5]
                .iter()
                .copied()
                .map(integer)
                .collect();
            arguments.push(if x86 { stack(8, 16) } else { pair(5, 6) });
            arguments.push(integer(if x86 { 9 } else { 7 }));
            (arguments, integer(0))
        }
        "abi_exhaust_seven" => {
            let mut arguments: Vec<_> = integer_registers
                .iter()
                .take(7)
                .copied()
                .map(integer)
                .collect();
            if x86 {
                arguments.push(stack(8, 8));
            }
            arguments.push(stack(if x86 { 16 } else { 0 }, 16));
            arguments.push(stack(if x86 { 32 } else { 16 }, 8));
            (arguments, integer(0))
        }
        name if name.starts_with("abi_hfa") => {
            let lanes = name.as_bytes()[7] - b'0';
            let hfa = Passing::Direct(
                (0..lanes)
                    .map(|lane| {
                        reg(
                            simd + u16::from(lane) * 2,
                            u64::from(lane) * 8,
                            RegisterClass::Simd,
                        )
                    })
                    .collect(),
            );
            if x86 && lanes > 2 {
                (vec![stack(8, u64::from(lanes) * 8), float(simd)], hidden())
            } else {
                (vec![hfa.clone(), float(simd + u16::from(lanes) * 2)], hfa)
            }
        }
        _ => unreachable!(),
    };
    assert_eq!(abi.arguments.len(), arguments.len(), "{name}");
    for (actual, expected) in abi.arguments.iter().zip(arguments) {
        assert_eq!(actual.passing, expected, "{name}");
    }
    assert_eq!(
        abi.result.as_ref().expect("a result layout").passing,
        result,
        "{name}"
    );
}

pub(super) fn aggregate_inputs(sizes: &[u64], rows: u64) -> (Vec<Vec<u64>>, Vec<u64>) {
    let upper_patterns = [0, u64::MAX, 0xa55a_3cc3_9669_f00f];
    let mut inputs = Vec::new();
    let mut upper = Vec::new();
    for row in 0..rows {
        let mut input = Vec::new();
        for (argument, &size) in sizes.iter().enumerate() {
            for part in 0..size.div_ceil(8) {
                let word = eval::hash(row + 0x1020, argument as u64 * 16 + part);
                input.push(if part == 0 {
                    (word & !0xff) | (row & 0xff)
                } else {
                    word
                });
            }
        }
        for pattern in upper_patterns {
            inputs.push(input.clone());
            upper.push(pattern);
        }
    }
    (inputs, upper)
}

pub(super) fn integer_object_ir(size: u64, aggregate_return: bool) -> FunctionIr {
    let ty = CType::Named("struct bytes".into());
    let pieces: Vec<_> = (0..size)
        .step_by(8)
        .enumerate()
        .map(|(part, offset)| AbiPiece {
            low: 0,
            copy: None,
            location: AbiLocation::Register([7, 6][part]),
            object_offset: offset,
            bytes: (size - offset).min(8),
            class: Some(RegisterClass::Integer),
        })
        .collect();
    let tail = [6, 2][pieces.len() - 1];
    let mut params: Vec<_> = pieces
        .iter()
        .enumerate()
        .map(|(part, piece)| Param {
            index: match piece.location {
                AbiLocation::Register(index) => index,
                _ => unreachable!(),
            },
            name: format!("piece{part}"),
            ty: CType::U64,
        })
        .collect();
    params.push(Param {
        index: tail,
        name: "tail".into(),
        ty: CType::U64,
    });
    let values: Vec<_> = pieces
        .iter()
        .map(|piece| {
            let AbiLocation::Register(index) = piece.location else {
                unreachable!()
            };
            Expr::bin(
                BinOp::And,
                Expr::reg(index, 64),
                Expr::number(byte_mask(piece.bytes as u8)),
            )
        })
        .collect();
    let results: Vec<_> = values
        .iter()
        .zip(&pieces)
        .map(|(value, piece)| {
            Expr::bin(
                BinOp::And,
                Expr::bin(BinOp::Xor, value.clone(), Expr::reg(tail, 64)),
                Expr::number(byte_mask(piece.bytes as u8)),
            )
        })
        .collect();
    let return_type = if aggregate_return {
        ty.clone()
    } else {
        CType::U64
    };
    let expression = if aggregate_return {
        Expr::Apply {
            op: Operation::Results,
            args: results,
        }
    } else {
        values
            .into_iter()
            .fold(Expr::reg(tail, 64), |value, piece| {
                Expr::bin(BinOp::Xor, value, piece)
            })
    };
    let mut ir = synthetic_ir(
        &format!(
            "aggregate_bytes_{size}_{}",
            if aggregate_return { "object" } else { "scalar" }
        ),
        params,
        return_type.clone(),
        vec![Stmt::ret(expression)],
    );
    ir.definitions.push(Definition {
        name: ty.to_string(),
        members: vec![format!("unsigned char bytes[{size}];")],
        fields: vec!["bytes".into()],
        contains: Vec::new(),
        size,
        alignment: Some(1),
        compatible_with: vec![Convention::SysV],
    });
    let scalar = |index| ValueAbi {
        aggregate: false,
        size: 8,
        alignment: 8,
        defined_bits: vec![(0, 64)],
        passing: Passing::Direct(vec![AbiPiece {
            low: 0,
            copy: None,
            location: AbiLocation::Register(index),
            object_offset: 0,
            bytes: 8,
            class: Some(RegisterClass::Integer),
        }]),
    };
    let argument = ValueAbi {
        aggregate: true,
        size,
        alignment: 1,
        defined_bits: vec![(0, size * 8)],
        passing: Passing::Direct(pieces.clone()),
    };
    let result = if aggregate_return {
        ValueAbi {
            passing: Passing::Direct(
                pieces
                    .into_iter()
                    .enumerate()
                    .map(|(part, mut piece)| {
                        piece.location = AbiLocation::Register([0, 2][part]);
                        piece
                    })
                    .collect(),
            ),
            ..argument.clone()
        }
    } else {
        scalar(0)
    };
    ir.declared_signature = Some(DeclaredSignature {
        params: vec![("value".into(), ty), ("tail".into(), CType::U64)],
        ret: return_type,
        variadic: false,
        abi: Ok(SignatureAbi {
            convention: Convention::SysV,
            arguments: vec![argument, scalar(tail)],
            result: Some(result),
        }),
    });
    ir
}

#[test]
fn aggregate_result_projection_observes_each_piece() {
    let values = vec![
        Expr::bin(BinOp::Xor, Expr::reg(u16::MAX, 64), Expr::number(0x1234)),
        Expr::bin(BinOp::Add, Expr::reg(u16::MAX - 1, 64), Expr::number(1)),
    ];
    let ir = synthetic_ir(
        "aggregate_projection",
        Vec::new(),
        CType::Named("struct result".to_owned()),
        vec![
            Stmt::store(Expr::number(REGION + 0x100), Expr::number(0x5a), 1),
            Stmt::ret(Expr::Apply {
                op: Operation::Results,
                args: values.clone(),
            }),
        ],
    );
    for selected in 0..2 {
        let projected = project_result(&ir, 2, selected, 8).expect("a complete result");
        assert_eq!(projected.ret_type, CType::U64);
        assert_eq!(projected.blocks[0].stmts.len(), 4);
        let mut temporaries = BTreeSet::new();
        for (index, expected) in values.iter().enumerate() {
            let StmtKind::Assign { dest, value, .. } = &projected.blocks[0].stmts[index + 1].kind
            else {
                panic!("each result must be evaluated in order")
            };
            assert_eq!(value, expected);
            assert_eq!(dest.width, 64);
            assert!(![u16::MAX, u16::MAX - 1].contains(&dest.index));
            assert!(temporaries.insert(dest.index));
        }
        let StmtKind::Assign { dest, .. } = &projected.blocks[0].stmts[selected + 1].kind else {
            unreachable!()
        };
        let StmtKind::Ret { value, .. } = &projected.blocks[0].stmts[3].kind else {
            panic!("the projection must return its saved result")
        };
        assert_eq!(value, &Expr::reg(dest.index, 64));
        for second in [0xfedc_ba98_7654_3210, 0x8000_0000_0000_0000] {
            let registers = [(u16::MAX, 0x1122_3344_5566_7788), (u16::MAX - 1, second)];
            let run = |source| {
                eval::run(
                    source,
                    &eval::Setup {
                        seed: 1,
                        registers: &registers,
                        step_limit: trials::STEP_LIMIT,
                        ..Default::default()
                    },
                )
            };
            let Outcome::Return {
                value: original,
                memory: original_memory,
                calls: original_calls,
            } = run(&ir)
            else {
                panic!("the source must return")
            };
            let Outcome::Return {
                value,
                memory,
                calls,
            } = run(&projected)
            else {
                panic!("the projection must return")
            };
            assert_eq!(original, 0x1122_3344_5566_65bc);
            assert_eq!(
                value,
                [0x1122_3344_5566_65bc, second.wrapping_add(1)][selected]
            );
            assert_eq!(memory, original_memory);
            assert_eq!(memory.get(&(REGION + 0x100)), Some(&0x5a));
            assert_eq!(calls, original_calls);
        }
    }
    assert_eq!(ir.blocks[0].stmts.len(), 2);
}

#[test]
fn aggregate_result_projection_keeps_unknown_loads_and_faults() {
    let load = |addr| Expr::Load {
        addr: Box::new(addr),
        width: 8,
        signed: false,
    };
    let source = |second| {
        synthetic_ir(
            "aggregate_projection_load",
            Vec::new(),
            CType::U64,
            vec![Stmt::ret(Expr::Apply {
                op: Operation::Results,
                args: vec![Expr::number(7), second],
            })],
        )
    };
    let run = |ir: &FunctionIr, seed| {
        eval::run(
            ir,
            &eval::Setup {
                seed,
                step_limit: trials::STEP_LIMIT,
                ..Default::default()
            },
        )
    };
    let address = REGION + 0x780;
    let unknown = source(load(Expr::number(address)));
    let mut observed = Vec::new();
    for selected in 0..2 {
        let projected = project_result(&unknown, 2, selected, 8).unwrap();
        let StmtKind::Assign { value, .. } = &projected.blocks[0].stmts[1].kind else {
            panic!("the later load must still be evaluated")
        };
        assert_eq!(value, &load(Expr::number(address)));
        for seed in [11, 12] {
            let Outcome::Return { value, .. } = run(&projected, seed) else {
                panic!("a hashed load still returns")
            };
            let expected = if selected == 0 {
                7
            } else {
                (0..8).fold(0, |value, byte| {
                    value | (eval::hash(seed, address + byte) & 0xff) << (8 * byte)
                })
            };
            assert_eq!(value, expected);
            if selected == 1 {
                observed.push(value);
            }
        }
    }
    assert_ne!(observed[0], observed[1]);

    let fault = source(load(Expr::bin(
        BinOp::DivU,
        Expr::number(1),
        Expr::number(0),
    )));
    assert_eq!(run(&fault, 1), Outcome::Unknown("division by zero"));
    for selected in 0..2 {
        let projected = project_result(&fault, 2, selected, 8).unwrap();
        assert_eq!(run(&projected, 1), Outcome::Unknown("division by zero"));
    }
}

#[test]
fn aggregate_result_projection_validates_returns_and_tail_width() {
    let mut ir = synthetic_ir(
        "aggregate_projection_tail",
        Vec::new(),
        CType::U64,
        vec![Stmt::ret(Expr::number(0xfedc_ba98_7654_3210))],
    );
    for bytes in [1, 2, 3, 4, 5, 6, 7, 8] {
        let projected = project_result(&ir, 1, 0, bytes).unwrap();
        let outcome = eval::run(
            &projected,
            &eval::Setup {
                seed: 0,
                step_limit: trials::STEP_LIMIT,
                ..Default::default()
            },
        );
        let Outcome::Return { value, .. } = outcome else {
            panic!("{outcome:?}")
        };
        let mask = u64::MAX >> (64 - u32::from(bytes) * 8);
        assert_eq!(value, 0xfedc_ba98_7654_3210 & mask);
    }
    for (count, selected, bytes) in [(0, 0, 8), (1, 1, 8), (1, 0, 0), (1, 0, 9)] {
        assert!(project_result(&ir, count, selected, bytes).is_err());
    }
    assert!(project_result(&ir, 2, 0, 8).is_err());
    ir.blocks.push(Block {
        start: 4,
        stmts: vec![Stmt::ret(Expr::Apply {
            op: Operation::Results,
            args: vec![Expr::number(1), Expr::number(2)],
        })],
    });
    assert!(project_result(&ir, 1, 0, 8).is_err());
    ir.blocks.clear();
    assert!(project_result(&ir, 1, 0, 8).is_err());
}

#[test]
fn aggregate_field_projection_rejects_unverified_objects() {
    let path = common::fixtures_dir().join("metrics/structs.x86_64.O0.debug.elf");
    let mut binary = Binary::open(&path).unwrap();
    let address = binary.find("point_add").unwrap().addr;
    let original = binary.analysis(address, None).unwrap().ir.clone();
    let code = vlk::render::render(&original, &[], &Default::default(), &[]);
    assert!(code.contains("uint32_t a_x = a.x;"), "{code}");
    for case in 0..23 {
        let mut ir = original.clone();
        match case {
            0 => ir
                .members
                .iter_mut()
                .filter(|m| m.structure == "point")
                .for_each(|m| m.width = 2),
            1 => ir
                .members
                .iter_mut()
                .filter(|m| m.structure == "point")
                .for_each(|m| m.offset = 0),
            2 | 3 => ir
                .definitions
                .iter_mut()
                .filter(|d| d.name == "struct point")
                .for_each(|d| d.alignment = Some(if case == 2 { 1 } else { 16 })),
            4 => {
                ir.declared_signature.as_mut().unwrap().params[0].1 =
                    CType::Named("struct other".into());
                let mut other = ir
                    .definitions
                    .iter()
                    .find(|d| d.name == "struct point")
                    .unwrap()
                    .clone();
                other.name = "struct other".into();
                ir.definitions.push(other);
            }
            5 => {
                if let StmtKind::Store { width, .. } = &mut ir.blocks[0].stmts[0].kind {
                    *width = 4;
                }
            }
            6 => {
                let addr = match &ir.blocks[0].stmts[0].kind {
                    StmtKind::Store { addr, .. } => addr.clone(),
                    _ => panic!(),
                };
                if let StmtKind::Store { addr: target, .. } = &mut ir.blocks[0].stmts[1].kind {
                    *target = addr;
                }
            }
            7..=9 => {
                let abi = ir
                    .declared_signature
                    .as_mut()
                    .unwrap()
                    .abi
                    .as_mut()
                    .unwrap();
                if case == 7 {
                    abi.arguments[0].defined_bits = vec![(0, 32)];
                }
                if case == 8 {
                    abi.arguments[0].size = u64::MAX;
                }
                if case == 9 {
                    abi.arguments[0].size = 0;
                }
            }
            10 => {
                let signature = ir.declared_signature.as_mut().unwrap();
                signature.ret = CType::Named("union point".into());
                for (_, ty) in &mut signature.params {
                    *ty = CType::Named("union point".into());
                }
                for definition in &mut ir.definitions {
                    if definition.name == "struct point" {
                        definition.name = "union point".into();
                    }
                }
            }
            11 => {
                if let StmtKind::Store { width, .. } = &mut ir.blocks[0].stmts[2].kind {
                    *width = 2;
                }
            }
            12 => {
                let addr = match &ir.blocks[0].stmts[2].kind {
                    StmtKind::Store { addr, .. } => addr.clone(),
                    _ => panic!(),
                };
                if let StmtKind::Store { addr: target, .. } = &mut ir.blocks[0].stmts[3].kind {
                    *target = addr;
                }
            }
            13 => {
                let abi = ir
                    .declared_signature
                    .as_mut()
                    .unwrap()
                    .abi
                    .as_mut()
                    .unwrap();
                if let Passing::Direct(pieces) = &mut abi.arguments[0].passing {
                    pieces[0].class = Some(RegisterClass::Simd);
                }
            }
            14 | 15 | 19 => {
                let sp = if let StmtKind::Store { addr, .. } = &ir.blocks[0].stmts[0].kind {
                    match addr {
                        Expr::Bin { lhs, .. } => lhs.as_ref().clone(),
                        _ => panic!("expected frame address"),
                    }
                } else {
                    panic!("expected aggregate copy");
                };
                if let StmtKind::Store { addr, .. } = &mut ir.blocks[0].stmts[0].kind {
                    *addr = Expr::bin(
                        BinOp::Add,
                        sp,
                        Expr::number(match case {
                            14 => 8,
                            15 => i64::MAX as u64,
                            _ => i64::MIN as u64,
                        }),
                    );
                }
            }
            16 => {
                let address = match &ir.blocks[0].stmts[0].kind {
                    StmtKind::Store { addr, .. } => addr.clone(),
                    _ => panic!("expected aggregate copy"),
                };
                if let StmtKind::Store { value, .. } = &mut ir.blocks[0].stmts[2].kind {
                    *value = address;
                }
            }
            17 => {
                let extra = ir.blocks[0].stmts[0].clone();
                ir.blocks[0].stmts.insert(2, extra);
            }
            18 => {
                for definition in &mut ir.definitions {
                    if definition.name == "struct point" {
                        definition.size = u64::MAX;
                    }
                }
            }
            20 => {
                if let StmtKind::Store { value, .. } = &mut ir.blocks[0].stmts[2].kind {
                    *value = Expr::Load {
                        addr: Box::new(Expr::reg(7, 64)),
                        width: 2,
                        signed: false,
                    };
                }
            }
            21 => {
                if let StmtKind::Store { addr, .. } = &mut ir.blocks[0].stmts[3].kind {
                    *addr = Expr::reg(7, 64);
                }
            }
            22 => {
                let signature = ir.declared_signature.as_mut().unwrap();
                signature
                    .abi
                    .as_mut()
                    .unwrap()
                    .result
                    .as_mut()
                    .unwrap()
                    .defined_bits = vec![(0, 32)];
            }
            _ => unreachable!(),
        }
        let code = vlk::render::render(&ir, &[], &Default::default(), &[]);
        if case == 6 {
            // Both words go to one place, which then holds the second.
            assert!(code.contains("= b_x + "), "{code}");
            assert_eq!(code.matches("a_x").count(), 1, "{code}");
            continue;
        }
        assert!(!code.contains("uint32_t a_x = a.x;"), "case {case}: {code}");
    }
}

#[test]
fn aggregate_field_names_preserve_c_type_names() {
    let path = common::fixtures_dir().join("metrics/structs.x86_64.O0.debug.elf");
    let mut binary = Binary::open(&path).unwrap();
    let address = binary.find("point_add").unwrap().addr;
    let mut ir = binary.analysis(address, None).unwrap().ir.clone();
    ir.declared_signature.as_mut().unwrap().params[0].0 = "uint64".into();
    for member in &mut ir.members {
        if member.structure == "point" && member.name == "x" {
            member.name = "t".into();
        }
    }
    let definition = ir
        .definitions
        .iter_mut()
        .find(|d| d.name == "struct point")
        .unwrap();
    definition.fields[0] = "t".into();
    definition.members[0] = definition.members[0].replace(" x;", " t;");
    let code = vlk::render::render(&ir, &[], &Default::default(), &[]);
    assert!(code.contains("uint32_t uint64_t_2 = uint64.t;"), "{code}");
    let (inputs, upper) = aggregate_inputs(&[8, 8], 12);
    let candidates = aggregate_candidates(ir, inputs, upper);
    check_candidates("aggregate-field-names", candidates, Mode::Registers, &[]);
}
