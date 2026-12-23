use super::*;
use vlk_smt::smt::{self, Proofs};

#[test]
fn decoded_extend_add_matches_symbolic_rotation_and_addition() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    let program = vlk_program::program::Program::new(Image::from_code(Isa::Arm32, 0, vec![0; 4]));
    let image = program.image();
    for mode in [ArmMode::Arm, ArmMode::Thumb] {
        for width in [1, 2] {
            for signed in [false, true] {
                for rotation in [0, 8, 16, 24] {
                    let word: u32 = if mode == ArmMode::Arm {
                        0xe680_0072
                            | (if signed { 0 } else { 1 << 22 })
                            | (if width == 1 { 2 << 20 } else { 3 << 20 })
                            | (1 << 16)
                            | ((rotation / 8) << 10)
                    } else {
                        0xfa01_f082
                            | (if signed { 0 } else { 1 << 20 })
                            | (if width == 1 { 1 << 22 } else { 0 })
                            | ((rotation / 8) << 4)
                    };
                    let bytes = if mode == ArmMode::Arm {
                        word.to_le_bytes()
                    } else {
                        let high = ((word >> 16) as u16).to_le_bytes();
                        let low = (word as u16).to_le_bytes();
                        [high[0], high[1], low[0], low[1]]
                    };
                    let instruction = instruction_fallback::decode(&bytes, mode)
                        .expect("extend-and-add encoding");
                    let mut lifter = Lifter {
                        program: &program,
                        image,
                        out: crate::lift::Emitter::pending(None),
                        float_compared: false,
                        float_control: super::FloatControl::Unwritten,
                        guarded: false,
                        extra: Vec::new(),
                    };
                    instruction.execute(&mut lifter, 0, mode == ArmMode::Thumb);
                    let rotated = format!(
                        "((_ zero_extend 32) ((_ rotate_right {rotation}) ((_ extract 31 0) r2)))"
                    );
                    let extended = if signed {
                        smt::signed(&rotated, width * 8)
                    } else {
                        smt::low(&rotated, width * 8)
                    };
                    let expected = smt::low(
                        &format!("(bvadd {} {extended})", smt::term(&Expr::reg(1, 32))),
                        32,
                    );
                    let [
                        Stmt {
                            kind: StmtKind::Assign { dest, value, .. },
                            ..
                        },
                    ] = lifter.out.stmts.as_slice()
                    else {
                        panic!("expected one assignment");
                    };
                    assert_eq!(dest.index, 0);
                    proofs.predicate(
                        format!("{mode:?}/{width}/{signed}/{rotation}"),
                        &expected,
                        &smt::term(&low(value.clone())),
                    );
                }
            }
        }
    }
    proofs.check();
}

#[test]
fn carry_arithmetic_is_symbolic() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    let program = vlk_program::program::Program::new(Image::from_code(Isa::Arm32, 0, vec![0; 4]));
    let image = program.image();
    for opcode in [Opcode::ADC, Opcode::SBC, Opcode::RSC] {
        let mut lifter = Lifter {
            program: &program,
            image,
            out: crate::lift::Emitter::pending(Some(Flags::difference(
                Expr::reg(3, 32),
                Expr::constant(1),
            ))),
            float_compared: false,
            float_control: super::FloatControl::Unwritten,
            guarded: false,
            extra: Vec::new(),
        };
        lifter.out.flags.pending.as_mut().unwrap().width = Some(32);
        let instruction = Instruction {
            opcode,
            s: true,
            operands: [
                Operand::Reg(armv7::Reg::from_u8(2)),
                Operand::Reg(armv7::Reg::from_u8(0)),
                Operand::Reg(armv7::Reg::from_u8(1)),
                Operand::Nothing,
            ],
            ..Instruction::default()
        };
        assert_eq!(lifter.execute(&instruction, 0, 4, None), Some(false));
        let a = smt::term(&Expr::reg(if opcode == Opcode::RSC { 1 } else { 0 }, 32));
        let b = smt::term(&Expr::reg(if opcode == Opcode::RSC { 0 } else { 1 }, 32));
        let carry = format!(
            "(ite (= {} {}) {} {})",
            smt::term(&Expr::reg(3, 32)),
            smt::constant(0),
            smt::constant(0),
            smt::constant(1)
        );
        let incoming = Expr::Select {
            cond: Cond::Eq,
            lhs: Box::new(Expr::reg(3, 32)),
            rhs: Box::new(Expr::constant(0)),
            then: Box::new(Expr::constant(0)),
            els: Box::new(Expr::constant(1)),
        };
        let without_carry = smt::raw_bin(
            if opcode == Opcode::ADC {
                BinOp::Add
            } else {
                BinOp::Sub
            },
            Expr::reg(if opcode == Opcode::RSC { 1 } else { 0 }, 32),
            Expr::reg(if opcode == Opcode::RSC { 0 } else { 1 }, 32),
        );
        let adjustment = if opcode == Opcode::ADC {
            incoming.clone()
        } else {
            smt::raw_bin(BinOp::Xor, incoming.clone(), Expr::Const(1))
        };
        let exact_value = smt::raw_bin(
            if opcode == Opcode::ADC {
                BinOp::Add
            } else {
                BinOp::Sub
            },
            without_carry.clone(),
            adjustment,
        );
        let expected = smt::raw_bin(BinOp::And, exact_value.clone(), Expr::Const(0xffff_ffff));
        let mut statements = lifter.out.stmts.clone();
        statements.push(Stmt::ret(Expr::reg(2, 64)));
        proofs.program(
            format!("carry arithmetic value/{opcode:?}"),
            &[Stmt::ret(expected.clone())],
            &statements,
        );
        let wrong = smt::raw_bin(BinOp::And, without_carry, Expr::Const(0xffff_ffff));
        proofs.counterexample(
            format!("missing incoming carry or borrow/{opcode:?}"),
            &smt::term(&expected),
            &smt::term(&wrong),
        );
        proofs.counterexample(
            format!("missing result truncation/{opcode:?}"),
            &smt::term(&expected),
            &smt::term(&exact_value),
        );
        let exact = if opcode == Opcode::ADC {
            format!("(bvadd (bvadd {a} {b}) {carry})")
        } else {
            format!(
                "(bvsub (bvsub {a} {b}) (bvxor {carry} {}))",
                smt::constant(1)
            )
        };
        let signed_a = smt::signed(&a, 32);
        let signed_b = smt::signed(&b, 32);
        let signed_exact = if opcode == Opcode::ADC {
            format!("(bvadd (bvadd {signed_a} {signed_b}) {carry})")
        } else {
            format!(
                "(bvsub (bvsub {signed_a} {signed_b}) (bvxor {carry} {}))",
                smt::constant(1)
            )
        };
        let overflow = format!(
            "(or (bvslt {signed_exact} {}) (bvsgt {signed_exact} {}))",
            smt::constant(0xffff_ffff_8000_0000),
            smt::constant(0x7fff_ffff)
        );
        let flags = lifter.out.flags.pending.as_ref().unwrap();
        for (cond, expected) in [
            (
                Cond::Eq,
                format!("(= {} {})", smt::low(&exact, 32), smt::constant(0)),
            ),
            (
                Cond::Mi,
                format!("(bvslt {} {})", smt::signed(&exact, 32), smt::constant(0)),
            ),
            (
                Cond::Cs,
                if opcode == Opcode::ADC {
                    format!("(bvugt {exact} {})", smt::constant(0xffff_ffff))
                } else {
                    format!(
                        "(bvuge {a} (bvadd {b} (bvxor {carry} {})))",
                        smt::constant(1)
                    )
                },
            ),
            (Cond::Vs, overflow.clone()),
            (Cond::Vc, format!("(not {overflow})")),
        ] {
            let actual = flags
                .test(cond, Isa::Arm32)
                .select(Expr::constant(1), Expr::constant(0))
                .unwrap();
            // Capture statements freeze the incoming carry before setting the output flags.
            let mut statements = lifter.out.stmts.clone();
            statements.push(Stmt::ret(actual));
            // Substitute the captured carry so the predicate remains a pure expression.
            vlk_ir::ir::visit::replace_reads(
                statements.last_mut().unwrap(),
                &[(vlk_ir::ir::EXCHANGE, incoming.clone())],
            );
            let StmtKind::Ret { value, .. } = &statements.last().unwrap().kind else {
                unreachable!()
            };
            proofs.predicate(
                format!("{opcode:?}/{cond:?}"),
                &format!("(ite {expected} {} {})", smt::constant(1), smt::constant(0)),
                &smt::term(value),
            );
            proofs.counterexample(
                format!("inverted carry-arithmetic flag/{opcode:?}/{cond:?}"),
                &format!("(ite {expected} {} {})", smt::constant(1), smt::constant(0)),
                &format!("(bvxor {} {})", smt::term(value), smt::constant(1)),
            );
        }
    }
    proofs.check();
}

#[test]
fn rotate_through_carry_preserves_value_and_flags() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    let program = vlk_program::program::Program::new(Image::from_code(Isa::Arm32, 0, vec![0; 4]));
    let image = program.image();
    for set_flags in [false, true] {
        let mut flags = Flags::stored(Expr::reg(3, 8), Some(Expr::reg(4, 1)));
        flags.width = Some(32);
        let mut lifter = Lifter {
            program: &program,
            image,
            out: crate::lift::Emitter::pending(Some(flags.clone())),
            float_compared: false,
            float_control: super::FloatControl::Unwritten,
            guarded: false,
            extra: Vec::new(),
        };
        let instruction = Instruction {
            opcode: Opcode::RRX,
            s: set_flags,
            operands: [
                Operand::Reg(armv7::Reg::from_u8(2)),
                Operand::Reg(armv7::Reg::from_u8(0)),
                Operand::Nothing,
                Operand::Nothing,
            ],
            ..Instruction::default()
        };
        assert_eq!(lifter.execute(&instruction, 0, 4, None), Some(false));
        let carry = flags
            .test(Cond::Cs, Isa::Arm32)
            .select(Expr::constant(1), Expr::constant(0))
            .unwrap();
        let x = smt::term(&Expr::reg(0, 32));
        let expected = format!(
            "(concat ((_ extract 0 0) {}) ((_ extract 31 1) r0))",
            smt::term(&carry)
        );
        let [
            Stmt {
                kind: StmtKind::Assign { dest, value, .. },
                ..
            },
        ] = lifter.out.stmts.as_slice()
        else {
            panic!("RRX assigns its destination once");
        };
        assert_eq!(dest.index, 2);
        let actual = smt::term(value);
        proofs.predicate(
            format!("RRX value/{set_flags}"),
            &format!("((_ zero_extend 32) {expected})"),
            &actual,
        );
        proofs.counterexample(
            format!("RRX missing carry/{set_flags}"),
            &actual,
            &format!("(bvlshr {x} {})", smt::constant(1)),
        );
        for cond in [Cond::Eq, Cond::Mi, Cond::Cs, Cond::Vs] {
            let expected_flag = if !set_flags || cond == Cond::Vs {
                let value = flags
                    .test(cond, Isa::Arm32)
                    .select(Expr::constant(1), Expr::constant(0))
                    .unwrap();
                smt::term(&value)
            } else {
                let condition = match cond {
                    Cond::Eq => format!("(= {expected} (_ bv0 32))"),
                    Cond::Mi => format!("(bvslt {expected} (_ bv0 32))"),
                    Cond::Cs => {
                        format!("(= (bvand {x} {}) {})", smt::constant(1), smt::constant(1))
                    }
                    _ => unreachable!(),
                };
                format!(
                    "(ite {condition} {} {})",
                    smt::constant(1),
                    smt::constant(0)
                )
            };
            let actual = lifter
                .out
                .flags
                .pending
                .as_ref()
                .unwrap()
                .test(cond, Isa::Arm32)
                .select(Expr::constant(1), Expr::constant(0))
                .unwrap();
            proofs.predicate(
                format!("RRX flag/{set_flags}/{cond:?}"),
                &expected_flag,
                &smt::term(&actual),
            );
            proofs.counterexample(
                format!("RRX inverted flag/{set_flags}/{cond:?}"),
                &expected_flag,
                &format!("(bvxor {} {})", smt::term(&actual), smt::constant(1)),
            );
        }
        lifter.out.flags.pending = None;
        assert_eq!(lifter.execute(&instruction, 0, 4, None), None);
    }
    proofs.check();
}

#[test]
fn shifted_carry_matches_extracted_bits() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for style in [
        ShiftStyle::LSL,
        ShiftStyle::LSR,
        ShiftStyle::ASR,
        ShiftStyle::ROR,
        ShiftStyle::RRX,
    ] {
        for amount in [0, 1, 7, 31, 32, 33, 63, 255] {
            let x = Expr::reg(0, 32);
            let old = Expr::bin(BinOp::And, Expr::reg(1, 32), Expr::constant(1));
            let actual =
                shifted_carry(x.clone(), style, &Expr::constant(amount), Some(old.clone()))
                    .unwrap();
            let bit = match (style, amount) {
                (ShiftStyle::RRX, _) => Some(0),
                (_, 0) => None,
                (ShiftStyle::LSL, 1..=32) => Some(32 - amount),
                (ShiftStyle::LSR, 1..=32) | (ShiftStyle::ASR, 1..=31) => Some(amount - 1),
                (ShiftStyle::ASR, _) => Some(31),
                (ShiftStyle::ROR, _) => Some((amount - 1) % 32),
                _ => Some(64),
            };
            let expected = match bit {
                None => smt::term(&old),
                Some(64) => smt::constant(0),
                Some(bit) => format!(
                    "((_ zero_extend 63) ((_ extract {bit} {bit}) {}))",
                    smt::term(&x)
                ),
            };
            proofs.predicate(
                format!("shift carry/{style:?}/{amount}"),
                &expected,
                &smt::term(&actual),
            );
        }
    }
    proofs.check();
}

#[test]
fn high_multiply_is_the_top_word_of_the_signed_product() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    let program = vlk_program::program::Program::new(Image::from_code(Isa::Arm32, 0, vec![0; 4]));
    let image = program.image();
    // smmul, smmla and smmls r3, r4, r5, r6 in ARM and Thumb, each also
    // rounding.
    for (name, arm, thumb) in [
        ("smmul", 0xe753_f514u32, 0xfb54_f305u32),
        ("smmla", 0xe753_6514, 0xfb54_6305),
        ("smmls", 0xe753_65d4, 0xfb64_6305),
    ] {
        for (mode, word, round_bit) in [(ArmMode::Arm, arm, 5), (ArmMode::Thumb, thumb, 4)] {
            for round in [false, true] {
                let word = word | (u32::from(round) << round_bit);
                let bytes = match mode {
                    ArmMode::Thumb => [(word >> 16) as u16, word as u16]
                        .iter()
                        .flat_map(|half| half.to_le_bytes())
                        .collect::<Vec<_>>(),
                    _ => word.to_le_bytes().to_vec(),
                };
                let instruction = instruction_fallback::decode(&bytes, mode)
                    .unwrap_or_else(|| panic!("{word:#010x} decodes"));
                let mut lifter = Lifter {
                    program: &program,
                    image,
                    out: crate::lift::Emitter::pending(None),
                    float_compared: false,
                    float_control: super::FloatControl::Unwritten,
                    guarded: false,
                    extra: Vec::new(),
                };
                instruction.execute(&mut lifter, 0, mode == ArmMode::Thumb);
                let [
                    Stmt {
                        kind: StmtKind::Assign { dest, value, .. },
                        ..
                    },
                ] = lifter.out.stmts.as_slice()
                else {
                    panic!("expected one assignment");
                };
                assert_eq!(dest.index, 3);
                let word = |name: &str| format!("((_ sign_extend 32) ((_ extract 31 0) {name}))");
                let product = format!("(bvmul {} {})", word("r4"), word("r5"));
                let high = "(concat ((_ extract 31 0) r6) #x00000000)";
                let result = match name {
                    "smmla" => format!("(bvadd {high} {product})"),
                    "smmls" => format!("(bvsub {high} {product})"),
                    _ => product,
                };
                let rounded = if round {
                    format!("(bvadd {result} #x0000000080000000)")
                } else {
                    result
                };
                let expected = format!("((_ zero_extend 32) ((_ extract 63 32) {rounded}))");
                proofs.predicate(
                    format!("{name}/{mode:?}/{round}"),
                    &expected,
                    &smt::term(&low(value.clone())),
                );
            }
        }
    }
    proofs.check();
}

#[test]
fn long_multiply_matches_a_wide_product() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    let program = vlk_program::program::Program::new(Image::from_code(Isa::Arm32, 0, vec![0; 4]));
    let image = program.image();
    for opcode in [Opcode::UMULL, Opcode::SMULL, Opcode::UMLAL, Opcode::SMLAL] {
        let mut lifter = Lifter {
            program: &program,
            image,
            out: crate::lift::Emitter::pending(None),
            float_compared: false,
            float_control: super::FloatControl::Unwritten,
            guarded: false,
            extra: Vec::new(),
        };
        let instruction = Instruction {
            opcode,
            operands: [0, 1, 2, 3].map(|index| Operand::Reg(armv7::Reg::from_u8(index))),
            ..Instruction::default()
        };
        assert_eq!(lifter.execute(&instruction, 0, 4, None), Some(false));
        lifter.out.stmts.push(Stmt::ret(super::super::pairs32::join(
            Expr::reg(0, 32),
            Expr::reg(1, 32),
        )));
        let signed = matches!(opcode, Opcode::SMULL | Opcode::SMLAL);
        let extend = |index| {
            if signed {
                Expr::SignExtend {
                    value: Box::new(Expr::reg(index, 32)),
                    width: 4,
                }
            } else {
                Expr::reg(index, 32)
            }
        };
        let mut expected = Expr::Bin {
            op: BinOp::Mul,
            lhs: Box::new(extend(2)),
            rhs: Box::new(extend(3)),
        };
        if matches!(opcode, Opcode::UMLAL | Opcode::SMLAL) {
            expected = Expr::Bin {
                op: BinOp::Add,
                lhs: Box::new(expected),
                rhs: Box::new(super::super::pairs32::join(
                    Expr::reg(0, 32),
                    Expr::reg(1, 32),
                )),
            };
        }
        // Multiplication is compared through its actual 64-bit modular IR semantics.
        proofs.program(
            format!("long multiply/{opcode:?}"),
            &[Stmt::ret(expected)],
            &lifter.out.stmts,
        );
    }
    proofs.check();
}

#[test]
fn rotated_extensions_and_shifted_operands_are_equivalent() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    let x = Expr::reg(0, 32);
    let input = "((_ extract 31 0) r0)";
    for bytes in [1, 2] {
        for signed in [false, true] {
            for rotation in [0, 8, 16, 24] {
                let rotated = format!("((_ zero_extend 32) ((_ rotate_right {rotation}) {input}))");
                let expected = if signed {
                    smt::signed(&rotated, u32::from(bytes) * 8)
                } else {
                    smt::low(&rotated, u32::from(bytes) * 8)
                };
                proofs.predicate(
                    format!("rotated extension/{bytes}/{signed}/{rotation}"),
                    &expected,
                    &smt::term(&extend(x.clone(), bytes, signed, rotation)),
                );
            }
        }
    }
    let amounts = std::iter::once(Expr::reg(1, 8)).chain([0, 1, 31, 32, 33, 255].map(Expr::Const));
    for amount in amounts {
        let count = smt::term(&amount);
        for style in [
            ShiftStyle::LSL,
            ShiftStyle::LSR,
            ShiftStyle::ASR,
            ShiftStyle::ROR,
        ] {
            let expected = match style {
                ShiftStyle::ROR => format!(
                    "((_ zero_extend 32) (ext_rotate_right {input} ((_ extract 31 0) {count})))"
                ),
                ShiftStyle::ASR => smt::low(
                    &format!("(bvashr {} {count})", smt::signed(&smt::term(&x), 32)),
                    32,
                ),
                _ => smt::low(
                    &format!(
                        "({} {} {count})",
                        if style == ShiftStyle::LSL {
                            "bvshl"
                        } else {
                            "bvlshr"
                        },
                        smt::term(&x)
                    ),
                    32,
                ),
            };
            let actual = shift_value(x.clone(), style, amount.clone()).expect("supported shift");
            proofs.predicate(
                format!("A32 shift/{style:?}/{amount:?}"),
                &expected,
                &smt::low(&smt::term(&actual), 32),
            );
        }
    }
    proofs.check();
}

/// The instruction `word` decodes to, in the byte order of its mode.
fn fallback(word: u32, mode: ArmMode) -> instruction_fallback::Instruction {
    let bytes = if mode == ArmMode::Arm {
        word.to_le_bytes()
    } else {
        let high = ((word >> 16) as u16).to_le_bytes();
        let low = (word as u16).to_le_bytes();
        [high[0], high[1], low[0], low[1]]
    };
    instruction_fallback::decode(&bytes, mode).unwrap_or_else(|| panic!("{word:08x}"))
}

/// The value the one assignment of `instruction` gives r0.
fn assigned(
    program: &vlk_program::program::Program,
    instruction: instruction_fallback::Instruction,
    mode: ArmMode,
) -> Expr {
    let mut lifter = Lifter {
        program,
        image: program.image(),
        out: crate::lift::Emitter::pending(None),
        float_compared: false,
        float_control: super::FloatControl::Unwritten,
        guarded: false,
        extra: Vec::new(),
    };
    instruction.execute(&mut lifter, 0, mode == ArmMode::Thumb);
    let [
        Stmt {
            kind: StmtKind::Assign { dest, value, .. },
            ..
        },
    ] = lifter.out.stmts.as_slice()
    else {
        panic!("expected one assignment");
    };
    assert_eq!(dest.index, 0);
    value.clone()
}

#[test]
fn bit_field_inserts_and_clears_replace_only_their_field() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    let program = vlk_program::program::Program::new(Image::from_code(Isa::Arm32, 0, vec![0; 4]));
    for mode in [ArmMode::Arm, ArmMode::Thumb] {
        for (start, width) in [(0, 1), (0, 32), (8, 8), (5, 13), (31, 1), (16, 16)] {
            for source in [Some(1u32), None] {
                let end = start + width - 1;
                let n = source.unwrap_or(15);
                let word = if mode == ArmMode::Arm {
                    0xe7c0_0010 | (end << 16) | (start << 7) | n
                } else {
                    0xf360_0000 | (n << 16) | ((start >> 2) << 12) | ((start & 3) << 6) | end
                };
                let instruction = fallback(word, mode);
                let field = (((1u64 << width) - 1) << start) as u32;
                let destination = "((_ extract 31 0) r0)";
                let kept = format!("(bvand {destination} #x{:08x})", !field);
                let expected = match source {
                    Some(_) => format!(
                        "(bvor {kept} (bvand (bvshl ((_ extract 31 0) r1) #x{start:08x}) #x{field:08x}))"
                    ),
                    None => kept,
                };
                proofs.predicate(
                    format!("{mode:?}/{start}/{width}/{source:?}"),
                    &format!("((_ zero_extend 32) {expected})"),
                    &smt::term(&low(assigned(&program, instruction, mode))),
                );
            }
        }
    }
    proofs.check();
}

#[test]
fn halfword_packs_keep_one_half_and_take_the_other_shifted() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    let program = vlk_program::program::Program::new(Image::from_code(Isa::Arm32, 0, vec![0; 4]));
    for mode in [ArmMode::Arm, ArmMode::Thumb] {
        for top in [false, true] {
            for imm in [0u32, 1, 8, 16, 31] {
                let word = if mode == ArmMode::Arm {
                    0xe680_0010 | (1 << 16) | (imm << 7) | (u32::from(top) << 6) | 2
                } else {
                    0xeac0_0000
                        | (1 << 16)
                        | ((imm >> 2) << 12)
                        | ((imm & 3) << 6)
                        | (u32::from(top) << 5)
                        | 2
                };
                let instruction = fallback(word, mode);
                let kept = "((_ extract 31 0) r1)";
                let shifted = "((_ extract 31 0) r2)";
                let expected = if top {
                    let amount = if imm == 0 { 32 } else { imm };
                    format!(
                        "(bvor (bvand {kept} #xffff0000) (bvand (bvashr {shifted} #x{amount:08x}) #x0000ffff))"
                    )
                } else {
                    format!(
                        "(bvor (bvand {kept} #x0000ffff) (bvand (bvshl {shifted} #x{imm:08x}) #xffff0000))"
                    )
                };
                proofs.predicate(
                    format!("{mode:?}/{top}/{imm}"),
                    &format!("((_ zero_extend 32) {expected})"),
                    &smt::term(&low(assigned(&program, instruction, mode))),
                );
            }
        }
    }
    proofs.check();
}

#[test]
fn byte_pair_extensions_extend_bytes_zero_and_two_into_halfwords() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    let program = vlk_program::program::Program::new(Image::from_code(Isa::Arm32, 0, vec![0; 4]));
    for mode in [ArmMode::Arm, ArmMode::Thumb] {
        for signed in [false, true] {
            for addend in [Some(1u32), None] {
                for rotation in [0u32, 8, 16, 24] {
                    let n = addend.unwrap_or(15);
                    let word = if mode == ArmMode::Arm {
                        0xe680_0072
                            | (if signed { 0 } else { 1 << 22 })
                            | (n << 16)
                            | ((rotation / 8) << 10)
                    } else {
                        0xfa20_f082
                            | (if signed { 0 } else { 1 << 20 })
                            | (n << 16)
                            | ((rotation / 8) << 4)
                    };
                    let instruction = fallback(word, mode);
                    let rotated = format!("((_ rotate_right {rotation}) ((_ extract 31 0) r2))");
                    let lane = |index: u32| {
                        let byte =
                            format!("((_ extract {} {}) {rotated})", index * 16 + 7, index * 16);
                        let extended = if signed {
                            format!("((_ sign_extend 8) {byte})")
                        } else {
                            format!("((_ zero_extend 8) {byte})")
                        };
                        match addend {
                            Some(_) => format!(
                                "(bvadd ((_ extract {} {}) r1) {extended})",
                                index * 16 + 15,
                                index * 16
                            ),
                            None => extended,
                        }
                    };
                    proofs.predicate(
                        format!("{mode:?}/{signed}/{addend:?}/{rotation}"),
                        &format!("((_ zero_extend 32) (concat {} {}))", lane(1), lane(0)),
                        &smt::term(&low(assigned(&program, instruction, mode))),
                    );
                }
            }
        }
    }
    proofs.check();
}

/// The statements of straight-line code at address 0 in `mode`, lifted as
/// one block.
fn lifted_line(code: Vec<u8>, mode: ArmMode) -> Vec<Stmt> {
    let mut image = Image::from_code(Isa::Arm32, 0, code.clone());
    image.arm_modes.insert(0, mode);
    let program = vlk_program::program::Program::new(image);
    let image = program.image();
    let (decoded, stop) = decode(image, &code, 0);
    assert!(stop.is_none(), "{stop:?}");
    let mut lifter = Lifter {
        program: &program,
        image,
        out: crate::lift::Emitter::pending(None),
        float_compared: false,
        float_control: super::FloatControl::Unwritten,
        guarded: false,
        extra: Vec::new(),
    };
    for step in &decoded {
        lifter.out.flags.written = false;
        assert!(
            !lifter.step_instruction(&step.instruction),
            "the code at 0x{:x} ends the block",
            step.pc
        );
    }
    assert!(lifter.extra.is_empty());
    lifter.out.stmts
}

#[test]
fn conditional_writes_select_between_the_written_and_kept_values() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    let thumb =
        |halves: &[u16]| -> Vec<u8> { halves.iter().flat_map(|h| h.to_le_bytes()).collect() };
    let arm = |words: &[u32]| -> Vec<u8> { words.iter().flat_map(|w| w.to_le_bytes()).collect() };
    let word = |value: &str| format!("((_ extract 31 0) {value})");
    for code in 0..14u16 {
        let cond = Cond::from_code(code as u8).expect("condition");
        let other = code ^ 1;
        let first = code & 1;
        let (k, n) = (u32::from(code) << 28, u32::from(other) << 28);
        let holds = smt::condition(cond, "r0", "r1", 32);
        let chosen =
            |then: &str, els: &str| format!("((_ zero_extend 32) (ite {holds} {then} {els}))");
        let truth = chosen("#x00000001", "#x00000000");
        let sum = format!("(bvadd {} {})", word("r0"), word("r1"));
        let difference = format!("(bvxor {} {})", word("r0"), word("r1"));
        // cmp r0, r1; ite c; movc r2, #1; mov!c r2, #0
        let selected = [
            (
                ArmMode::Thumb,
                thumb(&[
                    0x4288,
                    0xbf04 | code << 4 | (1 - first) << 3,
                    0x2201,
                    0x2200,
                ]),
            ),
            (
                ArmMode::Arm,
                arm(&[0xe150_0001, k | 0x03a0_2001, n | 0x03a0_2000]),
            ),
        ];
        // mov r2, #1; cmp r0, r1; it !c; mov!c r2, #0
        let cleared = [
            (
                ArmMode::Thumb,
                thumb(&[0x2201, 0x4288, 0xbf08 | other << 4, 0x2200]),
            ),
            (
                ArmMode::Arm,
                arm(&[0xe3a0_2001, 0xe150_0001, n | 0x03a0_2000]),
            ),
        ];
        for (mode, bytes) in selected.into_iter().chain(cleared) {
            let mut stmts = lifted_line(bytes, mode);
            stmts.push(Stmt::ret(Expr::reg(2, 32)));
            let result = smt::returned(&stmts);
            proofs.predicate(format!("{mode:?}/{cond:?}/truth"), &truth, &result.term);
        }
        // cmp r0, r1; itte c; addc r0, r0, r1; subc r1, r0, r1; eor!c r0, r0, r1;
        // ite c; movc r2, #1; mov!c r2, #0
        let overwritten = [
            (
                ArmMode::Thumb,
                thumb(&[
                    0x4288,
                    0xbf02 | code << 4 | first << 3 | (1 - first) << 2,
                    0x1840,
                    0x1a41,
                    0x4048,
                    0xbf04 | code << 4 | (1 - first) << 3,
                    0x2201,
                    0x2200,
                ]),
            ),
            (
                ArmMode::Arm,
                arm(&[
                    0xe150_0001,
                    k | 0x0080_0001,
                    k | 0x0040_1001,
                    n | 0x0020_0001,
                    k | 0x03a0_2001,
                    n | 0x03a0_2000,
                ]),
            ),
        ];
        for (mode, bytes) in overwritten {
            let stmts = lifted_line(bytes, mode);
            for (register, expected) in [
                (0, chosen(&sum, &difference)),
                (1, chosen(&word("r0"), &word("r1"))),
                (2, truth.clone()),
            ] {
                let mut stmts = stmts.clone();
                stmts.push(Stmt::ret(Expr::reg(register, 32)));
                let result = smt::returned(&stmts);
                proofs.predicate(
                    format!("{mode:?}/{cond:?}/overwritten r{register}"),
                    &expected,
                    &result.term,
                );
            }
        }
    }
    proofs.check();
}

#[test]
fn shift_flags_read_the_shifted_bits_and_keep_the_overflow() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    let thumb =
        |halves: &[u16]| -> Vec<u8> { halves.iter().flat_map(|h| h.to_le_bytes()).collect() };
    let word = "((_ extract 31 0) r1)";
    let bit = |index: u64| format!("(= ((_ extract {index} {index}) {word}) #b1)");
    // lsls, lsrs and asrs r0, r1, #amount, where 0 means 32 for the right shifts.
    for (opcode, name) in [(0x0000u16, "lsl"), (0x0800, "lsr"), (0x1000, "asr")] {
        for amount in [1u64, 7, 23, 31, 32] {
            if opcode == 0 && amount == 32 {
                continue;
            }
            let (result, carry) = match name {
                "lsl" => (
                    format!("(bvshl {word} (_ bv{amount} 32))"),
                    bit(32 - amount),
                ),
                "lsr" => (
                    format!("(bvlshr {word} (_ bv{amount} 32))"),
                    bit(amount - 1),
                ),
                _ => (
                    format!("(bvashr {word} (_ bv{} 32))", amount.min(31)),
                    bit(amount.min(32) - 1),
                ),
            };
            let negative = format!("(bvslt {result} (_ bv0 32))");
            let zero = format!("(= {result} (_ bv0 32))");
            let overflow = smt::condition(Cond::Vs, "r2", "r3", 32);
            let shift = opcode | ((amount & 31) as u16) << 6 | 1 << 3;
            for code in 0..14u16 {
                let cond = Cond::from_code(code as u8).expect("condition");
                let holds = match cond {
                    Cond::Eq => zero.clone(),
                    Cond::Ne => format!("(not {zero})"),
                    Cond::Cs => carry.clone(),
                    Cond::Cc => format!("(not {carry})"),
                    Cond::Mi => negative.clone(),
                    Cond::Pl => format!("(not {negative})"),
                    Cond::Vs => overflow.clone(),
                    Cond::Vc => format!("(not {overflow})"),
                    Cond::Hi => format!("(and {carry} (not {zero}))"),
                    Cond::Ls => format!("(not (and {carry} (not {zero})))"),
                    Cond::Ge => format!("(= {negative} {overflow})"),
                    Cond::Lt => format!("(not (= {negative} {overflow}))"),
                    Cond::Gt => format!("(and (not {zero}) (= {negative} {overflow}))"),
                    Cond::Le => format!("(not (and (not {zero}) (= {negative} {overflow})))"),
                };
                let truth = format!("((_ zero_extend 32) (ite {holds} #x00000001 #x00000000))");
                // cmp r2, r3; <shift> r0, r1; ite c; movc r2, #1; mov!c r2, #0
                let mut stmts = lifted_line(
                    thumb(&[
                        0x429a,
                        shift,
                        0xbf04 | code << 4 | (1 - (code & 1)) << 3,
                        0x2201,
                        0x2200,
                    ]),
                    ArmMode::Thumb,
                );
                stmts.push(Stmt::ret(Expr::reg(2, 32)));
                let lifted = smt::returned(&stmts).term;
                proofs.predicate(format!("{name} #{amount}/{cond:?}"), &truth, &lifted);
                // Simplified, a test of N, Z or C reads the source's bits.
                let mut ir = vlk_ir::ir::FunctionIr::single_block(Isa::Arm32, stmts);
                crate::passes::simplify::simplify(&mut ir);
                let Some(Stmt {
                    kind: StmtKind::Ret { value, .. },
                    ..
                }) = ir.blocks[0].stmts.last()
                else {
                    panic!("{}", ir.render());
                };
                proofs.predicate(
                    format!("{name} #{amount}/{cond:?}/simplified"),
                    &truth,
                    &smt::returned(&ir.blocks[0].stmts).term,
                );
                if name == "lsl" && matches!(cond, Cond::Eq | Cond::Ne | Cond::Mi | Cond::Pl) {
                    fn shifts(expr: &Expr) -> bool {
                        matches!(expr, Expr::Bin { op: BinOp::Shl, .. })
                            || vlk_ir::ir::visit::children(expr).into_iter().any(shifts)
                    }
                    assert!(!shifts(value), "{name} #{amount} {cond:?}: {}", ir.render());
                }
            }
        }
    }
    proofs.check();
}

#[test]
fn shifted_carry_by_a_register_matches_the_last_bit_out() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    let value = "((_ extract 31 0) r0)";
    let amount = "((_ zero_extend 256) ((_ extract 7 0) r2))";
    let old = Expr::bin(BinOp::And, Expr::reg(1, 32), Expr::constant(1));
    for style in [
        ShiftStyle::LSL,
        ShiftStyle::LSR,
        ShiftStyle::ASR,
        ShiftStyle::ROR,
    ] {
        let actual = shifted_carry(
            Expr::reg(0, 32),
            style,
            &Expr::bin(BinOp::And, Expr::reg(2, 32), Expr::constant(255)),
            Some(old.clone()),
        )
        .unwrap();
        // The bit `Shift_C` leaves in the carry, from a 264-bit extension
        // that no count of up to 255 shifts out of.
        let wide = |extend: &str| format!("((_ {extend} 231) (concat {value} #b0))");
        let out = match style {
            ShiftStyle::LSL => {
                format!("((_ extract 32 32) (bvshl ((_ zero_extend 232) {value}) {amount}))")
            }
            ShiftStyle::LSR => format!(
                "((_ extract 0 0) (bvlshr {} {amount}))",
                wide("zero_extend")
            ),
            ShiftStyle::ASR => format!(
                "((_ extract 0 0) (bvashr {} {amount}))",
                wide("sign_extend")
            ),
            _ => {
                let turn = "((_ zero_extend 24) (bvand ((_ extract 7 0) r2) #x1f))";
                format!(
                    "((_ extract 31 31) (bvor (bvlshr {value} {turn}) (bvshl {value} (bvsub #x00000020 {turn}))))"
                )
            }
        };
        let expected = format!(
            "(ite (= ((_ extract 7 0) r2) #x00) {} ((_ zero_extend 63) {out}))",
            smt::term(&old)
        );
        proofs.predicate(
            format!("register shift carry/{style:?}"),
            &expected,
            &smt::term(&actual),
        );
    }
    proofs.check();
}

#[test]
fn logical_flags_take_the_carry_from_the_shifter() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    let arm = |words: &[u32]| -> Vec<u8> { words.iter().flat_map(|w| w.to_le_bytes()).collect() };
    let thumb =
        |halves: &[u16]| -> Vec<u8> { halves.iter().flat_map(|h| h.to_le_bytes()).collect() };
    let first = "((_ extract 31 0) r1)";
    let second = "((_ extract 31 0) r5)";
    let carry_in = smt::condition(Cond::Cs, "r2", "r3", 32);
    let overflow = smt::condition(Cond::Vs, "r2", "r3", 32);
    let bit = |value: &str, index: u32| format!("(= ((_ extract {index} {index}) {value}) #b1)");
    let count = "((_ zero_extend 24) ((_ extract 7 0) r4))";
    let wide = |extend: &str| format!("((_ {extend} 231) (concat {second} #b0))");
    let wide_count = "((_ zero_extend 256) ((_ extract 7 0) r4))";
    let by_register = |style: ShiftStyle| -> (String, String) {
        let (value, out) = match style {
            ShiftStyle::LSL => (
                format!("(bvshl {second} {count})"),
                format!(
                    "(= ((_ extract 32 32) (bvshl ((_ zero_extend 232) {second}) {wide_count})) #b1)"
                ),
            ),
            ShiftStyle::LSR => (
                format!("(bvlshr {second} {count})"),
                format!(
                    "(= ((_ extract 0 0) (bvlshr {} {wide_count})) #b1)",
                    wide("zero_extend")
                ),
            ),
            ShiftStyle::ASR => (
                format!("(bvashr {second} {count})"),
                format!(
                    "(= ((_ extract 0 0) (bvashr {} {wide_count})) #b1)",
                    wide("sign_extend")
                ),
            ),
            _ => {
                let turn = "((_ zero_extend 24) (bvand ((_ extract 7 0) r4) #x1f))";
                let rotated = format!(
                    "(bvor (bvlshr {second} {turn}) (bvshl {second} (bvsub #x00000020 {turn})))"
                );
                let out = bit(&rotated, 31);
                (rotated, out)
            }
        };
        (
            value,
            format!("(ite (= ((_ extract 7 0) r4) #x00) {carry_in} {out})"),
        )
    };
    let by_constant = |style: ShiftStyle, amount: u32| -> (String, String) {
        match style {
            ShiftStyle::LSL => (
                format!("(bvshl {second} (_ bv{amount} 32))"),
                bit(second, 32 - amount),
            ),
            ShiftStyle::LSR => (
                format!("(bvlshr {second} (_ bv{amount} 32))"),
                bit(second, amount - 1),
            ),
            ShiftStyle::ASR => (
                format!("(bvashr {second} (_ bv{amount} 32))"),
                bit(second, amount.min(32) - 1),
            ),
            ShiftStyle::ROR => (
                format!("((_ rotate_right {amount}) {second})"),
                bit(second, amount - 1),
            ),
            ShiftStyle::RRX => (
                format!(
                    "(bvor (bvlshr {second} #x00000001) (ite {carry_in} #x80000000 #x00000000))"
                ),
                bit(second, 0),
            ),
        }
    };
    let immediate = |value: u32, rotated: bool| -> (String, String) {
        (
            format!("(_ bv{value} 32)"),
            if rotated {
                (value >> 31 == 1).to_string()
            } else {
                carry_in.clone()
            },
        )
    };
    let mut cases: Vec<(String, ArmMode, Vec<u8>, String, String)> = Vec::new();
    // ands r0, r1, <operand>; tst r1, <operand>; movs r0, <operand>, and the
    // other logical forms, each with the operand and the carry the manual gives.
    type Combine = fn(&str, &str) -> String;
    let operations: [(&str, u32, Combine); 8] = [
        ("and", 0x0, |a, b| format!("(bvand {a} {b})")),
        ("eor", 0x1, |a, b| format!("(bvxor {a} {b})")),
        ("tst", 0x8, |a, b| format!("(bvand {a} {b})")),
        ("teq", 0x9, |a, b| format!("(bvxor {a} {b})")),
        ("orr", 0xc, |a, b| format!("(bvor {a} {b})")),
        ("mov", 0xd, |_, b| b.to_owned()),
        ("bic", 0xe, |a, b| format!("(bvand {a} (bvnot {b}))")),
        ("mvn", 0xf, |_, b| format!("(bvnot {b})")),
    ];
    for (name, opcode, combine) in operations {
        let result = |operand: &str| combine(first, operand);
        let base = 0xe010_0000 | opcode << 21;
        let base = if matches!(name, "mov" | "mvn") {
            base
        } else {
            base | 1 << 16
        };
        for (rotation, imm8) in [(0u32, 0xffu32), (1, 2), (1, 4), (4, 0x81), (15, 0xff)] {
            let value = imm8.rotate_right(2 * rotation);
            let (operand, carry) = immediate(value, rotation != 0);
            cases.push((
                format!("{name} #{value:#x} rotated by {rotation}"),
                ArmMode::Arm,
                arm(&[base | 1 << 25 | rotation << 8 | imm8]),
                result(&operand),
                carry,
            ));
        }
        for (style, code, amounts) in [
            (ShiftStyle::LSL, 0u32, &[0u32, 1, 5, 31][..]),
            (ShiftStyle::LSR, 1, &[1, 17, 31, 32][..]),
            (ShiftStyle::ASR, 2, &[1, 9, 31, 32][..]),
            (ShiftStyle::ROR, 3, &[1, 8, 31][..]),
            (ShiftStyle::RRX, 3, &[0][..]),
        ] {
            for &amount in amounts {
                let (operand, carry) = if amount == 0 && style == ShiftStyle::LSL {
                    (second.to_owned(), carry_in.clone())
                } else {
                    by_constant(style, amount)
                };
                cases.push((
                    format!("{name} r5, {style:?} #{amount}"),
                    ArmMode::Arm,
                    arm(&[base | (amount & 31) << 7 | code << 5 | 5]),
                    result(&operand),
                    carry,
                ));
            }
            if style != ShiftStyle::RRX {
                let (operand, carry) = by_register(style);
                cases.push((
                    format!("{name} r5, {style:?} r4"),
                    ArmMode::Arm,
                    arm(&[base | 4 << 8 | code << 5 | 1 << 4 | 5]),
                    result(&operand),
                    carry,
                ));
            }
        }
    }
    // Thumb: ands.w r0, r1, #imm with and without a rotation, and the
    // 16-bit ands r1, r5, which shifts nothing.
    for (i, imm3, imm8, value, rotated) in [
        (0u16, 0u16, 0xffu16, 0xffu32, false),
        (0, 3, 0x81, 0x8181_8181, false),
        (0, 4, 0x00, 0x8000_0000, true),
        (1, 7, 0x7f, 0x0000_03fc, true),
    ] {
        let (operand, carry) = immediate(value, rotated);
        cases.push((
            format!("thumb ands.w #{value:#x}"),
            ArmMode::Thumb,
            thumb(&[0xf011 | i << 10, imm3 << 12 | imm8]),
            format!("(bvand {first} {operand})"),
            carry,
        ));
    }
    cases.push((
        "thumb ands r1, r5".to_owned(),
        ArmMode::Thumb,
        thumb(&[0x4029]),
        format!("(bvand {first} {second})"),
        carry_in.clone(),
    ));
    for (name, mode, instruction, result, carry) in cases {
        let negative = bit(&result, 31);
        let zero = format!("(= {result} #x00000000)");
        for code in 0..14u8 {
            let cond = Cond::from_code(code).expect("condition");
            let holds = flags_reference(cond, &negative, &zero, &carry, &overflow);
            let truth = format!("((_ zero_extend 32) (ite {holds} #x00000001 #x00000000))");
            let code = u32::from(code);
            // cmp r2, r3; <instruction>; mov<c> r2, #1; mov<!c> r2, #0
            let mut bytes = arm(&[0xe152_0003]);
            if mode == ArmMode::Thumb {
                bytes = thumb(&[0x429a]);
            }
            let mut tail = if mode == ArmMode::Thumb {
                thumb(&[
                    0xbf04 | (code as u16) << 4 | (1 - (code as u16 & 1)) << 3,
                    0x2201,
                    0x2200,
                ])
            } else {
                arm(&[code << 28 | 0x03a0_2001, (code ^ 1) << 28 | 0x03a0_2000])
            };
            bytes.extend(instruction.iter().copied());
            bytes.append(&mut tail);
            let mut stmts = lifted_line(bytes, mode);
            stmts.push(Stmt::ret(Expr::reg(2, 32)));
            proofs.predicate(
                format!("{name}/{cond:?}"),
                &truth,
                &smt::returned(&stmts).term,
            );
        }
    }
    proofs.check();
}

fn flags_reference(cond: Cond, n: &str, z: &str, c: &str, v: &str) -> String {
    match cond {
        Cond::Eq => z.to_owned(),
        Cond::Ne => format!("(not {z})"),
        Cond::Cs => c.to_owned(),
        Cond::Cc => format!("(not {c})"),
        Cond::Hi => format!("(and {c} (not {z}))"),
        Cond::Ls => format!("(not (and {c} (not {z})))"),
        Cond::Mi => n.to_owned(),
        Cond::Pl => format!("(not {n})"),
        Cond::Vs => v.to_owned(),
        Cond::Vc => format!("(not {v})"),
        Cond::Ge => format!("(= {n} {v})"),
        Cond::Lt => format!("(not (= {n} {v}))"),
        Cond::Gt => format!("(and (not {z}) (= {n} {v}))"),
        Cond::Le => format!("(not (and (not {z}) (= {n} {v})))"),
    }
}
