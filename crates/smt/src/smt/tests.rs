use super::*;
use vlk_base::target::Isa;
use vlk_ir::ir::{FunctionIr, RegRef, Stmt};

fn select(cond: Cond, lhs: Expr, rhs: Expr, then: Expr, els: Expr) -> Expr {
    Expr::Select {
        cond,
        lhs: Box::new(lhs),
        rhs: Box::new(rhs),
        then: Box::new(then),
        els: Box::new(els),
    }
}

pub(super) fn check_rewrite(proofs: &mut Proofs, name: &str, before: &Expr, after: &Expr) {
    proofs.expression(name, before, after, 64);
    if vlk_ir::ir::semantics::width(before) == vlk_ir::ir::semantics::width(after) {
        return;
    }
    for cond in CONDITIONS {
        let original = select(
            cond,
            before.clone(),
            Expr::reg(2, 8),
            Expr::Const(1),
            Expr::Const(0),
        );
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![Stmt::Ret {
                value: original.clone(),
                at: None,
            }],
        );
        vlk_analysis::passes::simplify::simplify(&mut ir);
        let Stmt::Ret { value: actual, .. } = &ir.blocks[0].stmts[0] else {
            panic!("return remains");
        };
        proofs.expression(format!("{name}/context/{cond:?}"), &original, actual, 64);
    }
    for amount in [0, 1] {
        let original = raw_bin(BinOp::Sar, before.clone(), Expr::Const(amount));
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![Stmt::Ret {
                value: original.clone(),
                at: None,
            }],
        );
        vlk_analysis::passes::simplify::simplify(&mut ir);
        let Stmt::Ret { value: actual, .. } = &ir.blocks[0].stmts[0] else {
            panic!("return remains");
        };
        proofs.expression(format!("{name}/sar/{amount}"), &original, actual, 64);
    }
}

#[test]
fn constructors_and_simplification_are_equivalent() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for bits in [8, 16, 32, 64] {
        let x = Expr::reg(0, bits);
        let y = Expr::reg(1, bits);
        let c = Expr::Const;
        let mask = vlk_ir::ir::semantics::mask(u32::from(bits));
        let mut cases = Vec::new();
        let mut arbitrary = Expr::reg(0, bits);
        for part in 1..64 / bits {
            arbitrary = raw_bin(
                BinOp::Or,
                arbitrary,
                raw_bin(
                    BinOp::Shl,
                    Expr::reg(u16::from(part), bits),
                    Expr::Const(u64::from(part) * u64::from(bits)),
                ),
            );
        }
        proofs.expression(
            format!("zero arithmetic shift/arbitrary value/{bits}"),
            &raw_bin(BinOp::Sar, arbitrary.clone(), c(0)),
            &Expr::bin(BinOp::Sar, arbitrary, c(0)),
            64,
        );
        for op in [BinOp::Sub, BinOp::Xor] {
            let divided = raw_bin(BinOp::DivU, x.clone(), y.clone());
            Proofs::kept(
                format!("discard division/{bits}/{op:?}"),
                &raw_bin(op, divided.clone(), divided.clone()),
                &Expr::bin(op, divided.clone(), divided),
            );
        }
        for (name, zero_first) in [("zero first", true), ("zero last", false)] {
            let divided = raw_bin(BinOp::DivU, x.clone(), y.clone());
            let (a, b) = if zero_first {
                (c(0), divided)
            } else {
                (divided, c(0))
            };
            Proofs::kept(
                format!("keep division/{bits}/{name}"),
                &raw_bin(BinOp::Mul, a.clone(), b.clone()),
                &Expr::bin(BinOp::Mul, a, b),
            );
        }
        for op in [
            BinOp::Add,
            BinOp::Sub,
            BinOp::Or,
            BinOp::Xor,
            BinOp::And,
            BinOp::Mul,
            BinOp::Shl,
            BinOp::Shr,
            BinOp::Sar,
        ] {
            for (a, b) in [
                (x.clone(), c(0)),
                (c(0), x.clone()),
                (x.clone(), x.clone()),
                (x.clone(), c(1)),
            ] {
                let before = raw_bin(op, a.clone(), b.clone());
                let after = Expr::bin(op, a, b);
                check_rewrite(
                    &mut proofs,
                    &format!("constructor/{bits}/{op:?}/{before:?}"),
                    &before,
                    &after,
                );
                cases.push(before);
            }
        }
        for k in [0, 1, 7, 8, 15, 16, 31, 32, 63, 64, 65, 127, u64::MAX] {
            let shifted = raw_bin(BinOp::Shl, x.clone(), c(k));
            cases.extend([
                raw_bin(BinOp::Add, x.clone(), shifted.clone()),
                raw_bin(BinOp::Sub, shifted.clone(), x.clone()),
                raw_bin(BinOp::Mul, shifted, c(3)),
                raw_bin(BinOp::Shl, raw_bin(BinOp::Mul, x.clone(), c(3)), c(k)),
                raw_bin(
                    BinOp::Or,
                    x.clone(),
                    raw_bin(
                        BinOp::Shl,
                        raw_bin(BinOp::And, raw_bin(BinOp::Shr, x.clone(), c(k)), c(mask)),
                        c(k),
                    ),
                ),
            ]);
        }
        for offset in [0, 1, 0x80, 0xffff_ffff, 1 << 63, u64::MAX] {
            for delta in [0, 1, 0x100, u64::MAX] {
                for outer in [BinOp::Add, BinOp::Sub] {
                    for inner in [BinOp::Add, BinOp::Sub] {
                        cases.push(raw_bin(
                            outer,
                            raw_bin(inner, x.clone(), c(offset)),
                            c(delta),
                        ));
                    }
                }
            }
        }
        for kept in [0, 1, 0x7f, 0xff, 0xffff, 0xffff_ffff, u64::MAX] {
            cases.extend([
                raw_bin(BinOp::And, raw_bin(BinOp::And, x.clone(), c(kept)), c(mask)),
                raw_bin(
                    BinOp::And,
                    raw_bin(
                        BinOp::Or,
                        raw_bin(BinOp::And, x.clone(), c(!mask)),
                        y.clone(),
                    ),
                    c(kept),
                ),
            ]);
        }
        cases.push(raw_bin(
            BinOp::Sub,
            c(0),
            raw_bin(BinOp::Sub, c(0), x.clone()),
        ));
        for op in [
            BinOp::Add,
            BinOp::Sub,
            BinOp::Mul,
            BinOp::And,
            BinOp::Or,
            BinOp::Xor,
        ] {
            cases.push(raw_bin(
                BinOp::And,
                raw_bin(
                    op,
                    raw_bin(
                        BinOp::And,
                        raw_bin(BinOp::Add, x.clone(), c(1)),
                        c(0xffff_ffff),
                    ),
                    raw_bin(
                        BinOp::And,
                        raw_bin(BinOp::Sub, y.clone(), c(1)),
                        c(0xffff_ffff),
                    ),
                ),
                c(0xffff_ffff),
            ));
        }
        for bytes in [1, 2, 4, 8] {
            let low_mask = vlk_ir::ir::semantics::mask(u32::from(bytes) * 8);
            cases.push(Expr::SignExtend {
                width: bytes,
                value: Box::new(raw_bin(BinOp::And, x.clone(), c(low_mask))),
            });
            cases.push(Expr::SignExtend {
                width: bytes,
                value: Box::new(raw_bin(
                    BinOp::Or,
                    raw_bin(BinOp::And, Expr::reg(0, 64), c(!0xffff_ffff)),
                    Expr::reg(1, 32),
                )),
            });
            cases.push(Expr::SignExtend {
                width: bytes,
                value: Box::new(raw_bin(BinOp::And, x.clone(), c(0))),
            });
            cases.push(Expr::SignExtend {
                width: bytes,
                value: Box::new(raw_bin(
                    BinOp::Or,
                    raw_bin(BinOp::And, x.clone(), c(!low_mask)),
                    y.clone(),
                )),
            });
            cases.push(raw_bin(
                BinOp::And,
                Expr::Load {
                    addr: Box::new(x.clone()),
                    width: bytes,
                    signed: false,
                },
                c(low_mask),
            ));
        }
        for cond in CONDITIONS {
            cases.extend([
                select(cond, x.clone(), x.clone(), y.clone(), c(11)),
                select(cond, c(mask), c(0), x.clone(), y.clone()),
            ]);
            for inner in [cond, cond.invert()] {
                let nested = select(inner, x.clone(), y.clone(), c(1), c(2));
                cases.extend([
                    select(cond, x.clone(), y.clone(), c(0), nested.clone()),
                    select(cond, x.clone(), y.clone(), nested, x.clone()),
                ]);
            }
        }
        for (index, before) in cases.into_iter().enumerate() {
            let mut ir = FunctionIr::single_block(
                Isa::X86_64,
                vec![Stmt::Ret {
                    value: before.clone(),
                    at: None,
                }],
            );
            vlk_analysis::passes::simplify::simplify(&mut ir);
            let Stmt::Ret { value: after, .. } = &ir.blocks[0].stmts[0] else {
                panic!("return remains");
            };
            check_rewrite(
                &mut proofs,
                &format!("simplify/{bits}/{index}/{before:?}"),
                &before,
                after,
            );
        }
    }
    proofs.check();
}

#[test]
fn lane_identities_and_bit_counts_are_equivalent() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for bits in [8, 16, 32, 64] {
        for lane in [
            LaneOp::Equal,
            LaneOp::GreaterEqualSigned,
            LaneOp::GreaterEqualUnsigned,
            LaneOp::Sub,
            LaneOp::GreaterSigned,
            LaneOp::GreaterUnsigned,
        ] {
            let before = Expr::apply(
                Operation::Lanes(lane, bits),
                vec![Expr::reg(0, 64), Expr::reg(0, 64)],
            );
            let mut ir = FunctionIr::single_block(
                Isa::AArch64,
                vec![Stmt::Ret {
                    value: before.clone(),
                    at: None,
                }],
            );
            vlk_analysis::passes::simplify::simplify(&mut ir);
            let Stmt::Ret { value: after, .. } = &ir.blocks[0].stmts[0] else {
                panic!("return remains");
            };
            proofs.expression(format!("lanes/{bits}/{lane:?}"), &before, after, 64);
        }
    }
    for lane in [LaneOp::Sub, LaneOp::Equal] {
        let divided = raw_bin(BinOp::DivU, Expr::reg(0, 64), Expr::reg(1, 64));
        let before = Expr::apply(Operation::Lanes(lane, 8), vec![divided.clone(), divided]);
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![Stmt::Ret {
                value: before.clone(),
                at: None,
            }],
        );
        vlk_analysis::passes::simplify::simplify(&mut ir);
        let Stmt::Ret { value: after, .. } = &ir.blocks[0].stmts[0] else {
            panic!("return remains");
        };
        Proofs::kept(
            format!("lanes preserve division faults/{lane:?}"),
            &before,
            after,
        );
    }
    for args in [
        vec![Expr::reg(0, 64)],
        vec![Expr::reg(0, 64), Expr::reg(1, 64)],
    ] {
        let two_halves = args.len() == 2;
        let mut counts: Vec<Expr> = args
            .into_iter()
            .map(|arg| {
                Expr::apply(
                    Operation::Lanes(LaneOp::PopCount, 8),
                    vec![arg, Expr::Const(0)],
                )
            })
            .collect();
        if counts.len() == 1 {
            counts.push(Expr::Const(0));
        }
        let before = Expr::apply(
            Operation::SumLanesLong {
                bits: 8,
                signed: false,
            },
            counts,
        );
        let mut ir = FunctionIr::single_block(
            Isa::AArch64,
            vec![Stmt::Ret {
                value: before.clone(),
                at: None,
            }],
        );
        vlk_analysis::passes::simplify::simplify(&mut ir);
        let Stmt::Ret { value: after, .. } = &ir.blocks[0].stmts[0] else {
            panic!("return remains");
        };
        if !two_halves {
            proofs.expression("byte popcounts sum", &before, after, 64);
        } else {
            let expected = Expr::bin(
                BinOp::Add,
                Expr::apply(Operation::PopCount(64), vec![Expr::reg(0, 64)]),
                Expr::apply(Operation::PopCount(64), vec![Expr::reg(1, 64)]),
            );
            assert_eq!(after, &expected, "the two halves sum their own counts");
            let sum = raw_bin(BinOp::Add, Expr::reg(0, 8), Expr::reg(1, 8));
            proofs.expression(
                "two byte-count sums fit the widened result",
                &raw_bin(BinOp::And, sum.clone(), Expr::Const(0xffff)),
                &sum,
                64,
            );
        }
    }
    proofs.check();
}

#[test]
fn assignment_rewrites_preserve_truncation() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    let passes = [
        (
            "simplify",
            vlk_analysis::passes::simplify::simplify as fn(&mut FunctionIr),
        ),
        ("copies", vlk_analysis::passes::copies::copy_propagate),
        (
            "guarded copies",
            vlk_analysis::passes::copies::copy_propagate_guarded,
        ),
        (
            "local copies",
            vlk_analysis::passes::copies::inline_local_copies,
        ),
        (
            "read once",
            vlk_analysis::passes::read_once::fold_values_read_once,
        ),
        ("CSE", vlk_analysis::passes::cse::cse),
        ("SSA constants", vlk_analysis::ssa::propagate_constants),
        ("SSA ranges", |ir| {
            vlk_analysis::ssa::ranges::simplify(ir);
        }),
    ];
    for bits in [8, 16, 32, 64] {
        for read in [8, 16, 32, 64] {
            let mut values = vec![
                Expr::Const(0),
                Expr::Const(1),
                Expr::Const(1u64 << (bits - 1)),
                Expr::Const(u64::MAX),
                Expr::reg(0, 64),
                raw_bin(BinOp::Add, Expr::reg(0, 64), Expr::reg(1, 64)),
                Expr::SignExtend {
                    value: Box::new(Expr::reg(0, 64)),
                    width: bits / 8,
                },
            ];
            for op in [BinOp::Sar, BinOp::And, BinOp::Sub] {
                values.push(raw_bin(op, Expr::reg(0, bits), Expr::Const(1)));
            }
            for (index, assigned) in values.into_iter().enumerate() {
                for (name, pass) in passes {
                    // Values read once fold only from variables.
                    let register = if name == "read once" {
                        vlk_ir::ir::VARIABLE_BASE
                    } else {
                        3
                    };
                    let reg = Expr::reg(register, read);
                    let mut uses = vec![reg.clone()];
                    for op in [BinOp::Add, BinOp::Sar, BinOp::DivS, BinOp::ModS] {
                        uses.push(raw_bin(op, reg.clone(), Expr::Const(3)));
                    }
                    for cond in CONDITIONS {
                        uses.push(select(
                            cond,
                            reg.clone(),
                            Expr::Const(0xff),
                            Expr::Const(1),
                            Expr::Const(0),
                        ));
                    }
                    // A subtree read twice is shared.
                    let twice = raw_bin(BinOp::Sar, reg.clone(), Expr::Const(3));
                    uses.push(raw_bin(BinOp::Mul, twice.clone(), twice));
                    for (use_index, value) in uses.into_iter().enumerate() {
                        let before = FunctionIr::single_block(
                            Isa::X86_64,
                            vec![
                                Stmt::Assign {
                                    dest: RegRef {
                                        index: register,
                                        width: bits,
                                    },
                                    value: assigned.clone(),
                                    at: None,
                                },
                                Stmt::Ret { value, at: None },
                            ],
                        );
                        let mut after = before.clone();
                        pass(&mut after);
                        proofs.program(
                            format!("{name}/{bits}/{read}/{index}/{use_index}"),
                            &before.blocks[0].stmts,
                            &after.blocks[0].stmts,
                        );
                    }
                }
            }
        }
    }
    proofs.check();
}

#[test]
fn nested_frame_offsets_and_alias_differences_are_equivalent() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for isa in [Isa::I386, Isa::Arm32] {
        let sp = vlk_arch::arch::stack_pointer(isa);
        for first in [-512i64, -13, 0, 4, 256] {
            for second in [-32i64, 0, 12, 1024] {
                let nested = raw_bin(
                    BinOp::Sub,
                    raw_bin(BinOp::Add, Expr::reg(sp, 64), Expr::Const(first as u64)),
                    Expr::Const(second as u64),
                );
                let offset = vlk_analysis::passes::frame_slots::frame_slot(&nested, 0, sp).unwrap();
                let canonical = raw_bin(BinOp::Add, Expr::reg(sp, 64), Expr::Const(offset as u64));
                proofs.expression(
                    format!("frame offset/{isa:?}/{first}/{second}"),
                    &nested,
                    &canonical,
                    64,
                );
                let before = FunctionIr::single_block(
                    isa,
                    vec![
                        Stmt::Assign {
                            dest: RegRef {
                                index: 0,
                                width: 64,
                            },
                            value: nested,
                            at: None,
                        },
                        Stmt::Assign {
                            dest: RegRef {
                                index: 1,
                                width: 64,
                            },
                            value: raw_bin(BinOp::Add, Expr::reg(sp, 64), Expr::Const(7)),
                            at: None,
                        },
                        Stmt::Ret {
                            value: raw_bin(BinOp::Sub, Expr::reg(0, 64), Expr::reg(1, 64)),
                            at: None,
                        },
                    ],
                );
                let mut after = before.clone();
                vlk_analysis::passes::frame_slots::settle(&mut after);
                proofs.program(
                    format!("frame aliases/{isa:?}/{first}/{second}"),
                    &before.blocks[0].stmts,
                    &after.blocks[0].stmts,
                );
            }
        }
    }
    proofs.check();
}

#[test]
fn an_operation_names_a_long_argument_and_means_what_it_does_inline() {
    let apply = |op, arg: Expr| Expr::Apply {
        op,
        args: vec![arg],
    };
    let count = |arg| apply(Operation::CountLeadingZeros(64), arg);
    // Each count repeats its argument for every bit: four inline would be
    // some 64^4 copies of the innermost.
    let sum = raw_bin(BinOp::Add, Expr::reg(0, 64), Expr::reg(1, 64));
    let nested = count(count(count(count(raw_bin(BinOp::Mul, sum.clone(), sum)))));
    assert!(term(&nested).len() < 100_000);

    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    let long = Value {
        term: "(bvadd (bvmul r0 #x9e3779b97f4a7c15) (bvxor r1 (bvlshr r2 #x0000000000000007)))"
            .to_owned(),
        defined: "true".to_owned(),
    };
    for op in [
        Operation::CountLeadingZeros(64),
        Operation::CountLeadingZeros(32),
        Operation::CountTrailingZeros(64),
        Operation::ReverseBits(32),
        Operation::PopCount(64),
    ] {
        let named = applied(op, std::slice::from_ref(&long));
        let inline = operation(op, std::slice::from_ref(&long));
        assert!(named.starts_with("(let ((operand0 "), "{named}");
        proofs.predicate(format!("{op:?} of a named argument"), &named, &inline);
        // A name inside the argument of another is the inner one's own.
        let outer = applied(
            op,
            &[Value {
                term: named.clone(),
                defined: "true".to_owned(),
            }],
        );
        let outer_inline = operation(
            op,
            &[Value {
                term: inline,
                defined: "true".to_owned(),
            }],
        );
        proofs.predicate(format!("{op:?} of itself"), &outer, &outer_inline);
    }
    let short = Value {
        term: "r0".to_owned(),
        defined: "true".to_owned(),
    };
    assert_eq!(
        applied(Operation::ReverseBits(8), std::slice::from_ref(&short)),
        operation(Operation::ReverseBits(8), std::slice::from_ref(&short))
    );
    proofs.check();
}

#[test]
fn a_reciprocal_estimate_reads_its_operand_a_few_times() {
    // The estimate is a decision over nine bits of its operand; written out at
    // each of its branches, the operand was read some thousand times, and a
    // Newton-Raphson step on the estimate repeated the whole of it again.
    for square_root in [false, true] {
        for float in [false, true] {
            let estimate = Expr::Apply {
                op: Operation::ReciprocalEstimate { square_root, float },
                args: vec![Expr::reg(7, 64)],
            };
            let reads = term(&estimate).matches("r7").count();
            assert!(reads <= 16, "{square_root} {float}: {reads}");
        }
    }
}

/// The digest kept verdicts are tied to covers the analysis code the check
/// runs, and no module built only for tests, so editing a test keeps them.
#[test]
fn the_check_digest_covers_the_code_the_check_runs_and_no_test() {
    let manifest = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let files: Vec<&str> = env!("VLK_CHECK_FILES").split(':').collect();
    for test_only in [
        "src/smt/tests.rs",
        "src/smt/coverage.rs",
        "src/smt/c.rs",
        "src/smt/render_tests.rs",
        "src/smt/validate/tests.rs",
        "src/smt/validate/product/tests.rs",
        "../ir/src/ir/proofs.rs",
        "../ir/src/ir/tests.rs",
        "../arch/src/arch/x86/tests.rs",
        "../analysis/src/ssa/split/split_tests.rs",
    ] {
        assert!(manifest.join(test_only).exists(), "{test_only}");
        assert!(!files.contains(&test_only), "{test_only}");
    }
    for file in files.iter().filter(|file| file.ends_with(".rs")) {
        let source = std::fs::read_to_string(manifest.join(file)).expect("a digested file");
        let mut lines = source.lines().map(str::trim).peekable();
        while let Some(line) = lines.next() {
            if line == "#[cfg(test)]" {
                let next = lines.peek().copied().unwrap_or_default();
                assert!(
                    !(next.starts_with("mod ") || next.starts_with("pub mod "))
                        || next.ends_with(';'),
                    "{file} holds a test module inline: {next}"
                );
            }
            // A module path of the analysis crate names the file it is defined
            // in; the hook the passes report through, the callee facts they hand
            // over and the site of unreported rewrites are what the check is given,
            // not code it runs.
            for (at, _) in line.match_indices("vlk_analysis::") {
                let path: Vec<&str> = line[at + "vlk_analysis::".len()..]
                    .split(|c: char| !(c.is_alphanumeric() || c == '_' || c == ':'))
                    .next()
                    .unwrap_or_default()
                    .split("::")
                    .collect();
                if matches!(
                    path[..],
                    [
                        "passes",
                        "VALIDATION" | "Validation" | "Callees" | "UNREPORTED",
                        ..
                    ]
                ) {
                    continue;
                }
                let mut module = std::path::PathBuf::from("../analysis/src");
                let mut defined = None;
                for segment in &path {
                    let file = module.join(format!("{segment}.rs"));
                    let inner = module.join(segment).join("mod.rs");
                    if manifest.join(&file).exists() {
                        defined = Some(file);
                    } else if manifest.join(&inner).exists() {
                        defined = Some(inner);
                    } else {
                        break;
                    }
                    module.push(segment);
                }
                let defined = defined.expect("an analysis module");
                assert!(
                    files.contains(&defined.to_str().expect("a path")),
                    "{file} runs {} from {}, which the digest leaves out",
                    path.join("::"),
                    defined.display()
                );
            }
        }
    }
}

#[test]
#[should_panic(expected = "rule left every case as it was")]
fn a_rule_check_fails_when_the_rule_never_fires() {
    let mut proofs = Proofs::default();
    let x = Expr::reg(0, 64);
    proofs.expression("rule/a", &x, &x, 64);
    proofs.expression("rule/b", &x, &x, 64);
    proofs.check();
}

#[test]
#[should_panic(expected = "a case it must rewrite")]
fn a_case_that_must_be_rewritten_fails_when_left_as_it_was() {
    let mut proofs = Proofs::default();
    let x = Expr::reg(0, 64);
    proofs.expression(
        "rule/fired",
        &x,
        &raw_bin(BinOp::Or, x.clone(), x.clone()),
        64,
    );
    proofs.rewritten("rule/left", &x, &x, 64);
    proofs.check();
}

#[test]
#[should_panic(expected = "must leave this case as it is")]
fn a_case_the_rule_must_keep_fails_when_rewritten() {
    let x = Expr::reg(0, 64);
    Proofs::kept("keep", &x, &raw_bin(BinOp::Or, x.clone(), x.clone()));
}

#[test]
fn every_kind_of_obligation_refutes_a_wrong_rewrite() {
    if !Proofs::available() {
        return;
    }
    let (x, y) = (Expr::reg(0, 64), Expr::reg(1, 64));
    let ret = |value| Stmt::Ret { value, at: None };
    let assign = |value| Stmt::Assign {
        dest: RegRef {
            index: 3,
            width: 64,
        },
        value,
        at: None,
    };
    let store = |value| Stmt::Store {
        addr: y.clone(),
        value,
        width: 8,
        at: None,
    };
    let function = |stmts| FunctionIr::single_block(Isa::X86_64, stmts);
    let sum = raw_bin(BinOp::Add, x.clone(), y.clone());
    let difference = raw_bin(BinOp::Sub, x.clone(), y.clone());
    let quotient = raw_bin(BinOp::DivU, x.clone(), y.clone());
    type Obligation<'a> = Box<dyn Fn(&mut Proofs) + 'a>;
    let cases: [(&str, Obligation); 6] = [
        (
            "expression value",
            Box::new(|proofs| proofs.expression("wrong", &sum, &difference, 64)),
        ),
        (
            "expression low bits",
            Box::new(|proofs| {
                let wrong = raw_bin(BinOp::Xor, sum.clone(), Expr::Const(1 << 31));
                proofs.expression("wrong", &sum, &wrong, 32);
            }),
        ),
        (
            "expression defined where the original is not",
            Box::new(|proofs| proofs.expression("wrong", &quotient, &Expr::Const(0), 64)),
        ),
        (
            "program",
            Box::new(|proofs| {
                proofs.program(
                    "wrong".to_owned(),
                    &[assign(sum.clone()), ret(Expr::reg(3, 64))],
                    &[assign(difference.clone()), ret(Expr::reg(3, 64))],
                );
            }),
        ),
        (
            "function memory",
            Box::new(|proofs| {
                proofs.function(
                    "wrong",
                    &function(vec![store(sum.clone()), ret(x.clone())]),
                    &function(vec![store(difference.clone()), ret(x.clone())]),
                );
            }),
        ),
        (
            "function return value",
            Box::new(|proofs| {
                proofs.function_return_value(
                    "wrong",
                    &function(vec![ret(sum.clone())]),
                    &function(vec![ret(difference.clone())]),
                );
            }),
        ),
    ];
    for (name, add) in cases {
        let mut proofs = Proofs::default();
        add(&mut proofs);
        assert_eq!(proofs.cases.len(), 1, "{name}");
        proofs.refuted().check();
    }
}

/// Two words a machine with 32-bit pointers writes at `p` and `p + 4` lie together even
/// where the second address wraps; a machine with 64-bit pointers whose code masks that
/// address writes the second word elsewhere there.
#[test]
fn word_stores_join_where_addresses_wrap() {
    if !Proofs::available() {
        return;
    }
    let store = |addr, value, width| Stmt::Store {
        at: None,
        addr,
        value,
        width,
    };
    let word = |register| Expr::reg(register, 32);
    let next = raw_bin(
        BinOp::And,
        raw_bin(BinOp::Add, Expr::reg(0, 64), Expr::Const(4)),
        Expr::Const(0xffff_ffff),
    );
    let pair = vec![store(Expr::reg(0, 64), word(1), 4), store(next, word(2), 4)];
    let whole = raw_bin(
        BinOp::Or,
        raw_bin(BinOp::Shl, word(2), Expr::Const(32)),
        word(1),
    );
    let joined = vec![store(Expr::reg(0, 64), whole, 8)];
    let proofs = |isa| {
        let function = |stmts: &[Stmt]| {
            let mut stmts = stmts.to_vec();
            stmts.push(Stmt::Ret {
                value: Expr::Const(0),
                at: None,
            });
            FunctionIr::single_block(isa, stmts)
        };
        let mut proofs = Proofs::default();
        proofs.function("joined words", &function(&pair), &function(&joined));
        proofs
    };
    proofs(Isa::Arm32).check();
    proofs(Isa::X86_64).refuted().check();
}
