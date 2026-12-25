use super::*;
use crate::analysis::lifts::lift;
use crate::analysis::word_calls;
use vlk_smt::smt::{self, Proofs};

#[test]
fn return_address_calls_preserve_registers_memory_and_flags() {
    use vlk_ir::ir::{BinOp, FunctionIr};
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for register in 0..8u16 {
        for observed in 0..8u16 {
            let mut code = vec![0xe8, 0x1b, 0, 0, 0, 0xc3];
            code.resize(32, 0x90);
            code.extend([0x8b, 0x04 | ((register as u8) << 3), 0x24, 0xc3]);
            let program =
                vlk_program::program::Program::new(Image::from_code(Isa::I386, 0x1000, code));
            let blocks = lift(&program, 0x1000, 6, &FxHashSet::default())
                .expect("return-address call lifts");
            let mut after = blocks[0].stmts.clone();
            if register == 4 {
                assert!(
                    after
                        .iter()
                        .any(|stmt| matches!(&stmt.kind, StmtKind::Call(_)))
                );
                continue;
            }
            assert!(
                !after
                    .iter()
                    .any(|stmt| matches!(&stmt.kind, StmtKind::Call(_)))
            );
            after.pop();
            after.push(Stmt::ret(Expr::reg(observed, 64)));
            let address = Expr::bin(
                BinOp::And,
                Expr::bin(BinOp::Sub, Expr::reg(4, 64), Expr::number(4)),
                Expr::number(0xffff_ffff),
            );
            let before = vec![
                Stmt::store(address.clone(), Expr::number(0x1005), 4),
                Stmt::assign(
                    vlk_ir::ir::RegRef {
                        index: register,
                        width: 64,
                    },
                    Expr::Load {
                        addr: Box::new(address),
                        width: 4,
                        signed: false,
                    },
                ),
                Stmt::assign(
                    vlk_ir::ir::RegRef {
                        index: 4,
                        width: 64,
                    },
                    Expr::bin(BinOp::And, Expr::reg(4, 64), Expr::number(0xffff_ffff)),
                ),
                Stmt::ret(Expr::reg(observed, 64)),
            ];
            let before = FunctionIr::single_block(Isa::I386, before);
            let after = FunctionIr::single_block(Isa::I386, after);
            proofs.function(
                format!("return address/{register}/{observed}"),
                &before,
                &after,
            );
        }
    }
    for register in [0u8, 1] {
        let mut code = vec![
            0x83, 0xf8, 0, 0xe8, 0x18, 0, 0, 0, 0x0f, 0x9c, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3,
        ];
        code.resize(32, 0x90);
        code.extend([0x8b, 0x04 | (register << 3), 0x24, 0xc3]);
        let program = vlk_program::program::Program::new(Image::from_code(Isa::I386, 0x1000, code));
        let after = lift(&program, 0x1000, 15, &FxHashSet::default())
            .expect("comparison survives the call");
        let address = Expr::bin(
            BinOp::And,
            Expr::bin(BinOp::Sub, Expr::reg(4, 64), Expr::number(4)),
            Expr::number(0xffff_ffff),
        );
        let before = vec![
            Stmt::store(address, Expr::number(0x1008), 4),
            Stmt::ret(Expr::choice(
                vlk_ir::ir::Cond::Lt,
                Expr::reg(0, 32),
                Expr::number(0),
                Expr::number(1),
                Expr::number(0),
            )),
        ];
        let before = FunctionIr::single_block(Isa::I386, before);
        let after = FunctionIr::single_block(Isa::I386, after[0].stmts.clone());
        proofs.function(format!("return address/flags/{register}"), &before, &after);
    }
    proofs.check();
}

#[test]
fn word_result_splitting_and_joining_preserve_all_bits() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    // The last has the high word in the first register.
    for (isa, high_first) in [
        (Isa::I386, false),
        (Isa::Arm32, false),
        (Isa::Mips32, false),
        (Isa::Mips32, true),
    ] {
        let (low, high) = match (isa, high_first) {
            (Isa::I386, _) => (0, 2),
            (_, true) => (1, 0),
            (_, false) => (0, 1),
        };
        let before = [Stmt::ret(Expr::reg(0, 64))];
        let mut after = vec![Stmt::assign(
            vlk_ir::ir::RegRef {
                index: word_calls::TEMPORARIES[3],
                width: 64,
            },
            Expr::reg(0, 64),
        )];
        after.extend(word_calls::split_result(isa, high_first));
        after.push(Stmt::ret(crate::conventions::words::join(
            Expr::reg(low, 32),
            Expr::reg(high, 32),
        )));
        proofs.program(format!("word result/{isa:?}/{high_first}"), &before, &after);
    }
    // The remainder of `__aeabi_ldivmod` takes r2 and r3 as the quotient
    // takes r0 and r1: the high word first on a big-endian target.
    for (high_first, (low, high)) in [(false, (2, 3)), (true, (3, 2))] {
        let before = [Stmt::ret(Expr::reg(0, 64))];
        let mut after = vec![Stmt::assign(
            vlk_ir::ir::RegRef {
                index: word_calls::TEMPORARIES[2],
                width: 64,
            },
            Expr::reg(0, 64),
        )];
        after.extend(word_calls::split_remainder((low, high)));
        after.push(Stmt::ret(crate::conventions::words::join(
            Expr::reg(low, 32),
            Expr::reg(high, 32),
        )));
        proofs.program(format!("remainder pair/{high_first}"), &before, &after);
    }
    proofs.check();
}

#[test]
fn rotations_and_byte_reversals_are_equivalent() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for bits in [8, 16, 32, 64] {
        let x = Expr::reg(0, bits);
        for right in [false, true] {
            for amount in [
                Expr::reg(1, 64),
                Expr::number(0),
                Expr::number(1),
                Expr::number(u64::from(bits)),
                Expr::number(63),
                Expr::number(64),
                Expr::number(u64::MAX),
            ] {
                let count = smt::term(&amount);
                let input = smt::term(&x);
                let input = format!("((_ extract {} 0) {input})", bits - 1);
                let count = format!("((_ extract {} 0) {count})", bits - 1);
                let rotated = format!(
                    "(ext_rotate_{} {input} {count})",
                    if right { "right" } else { "left" }
                );
                let expected = if bits < 64 {
                    format!("((_ zero_extend {}) {rotated})", 64 - bits)
                } else {
                    rotated
                };
                let actual = smt::low(
                    &smt::term(&rotate(x.clone(), amount.clone(), bits, right)),
                    u32::from(bits),
                );
                if matches!(amount, Expr::Reg { .. }) {
                    // Cover every count residue while keeping all upper count bits symbolic.
                    // Bind after lowering so the real variable-count expression is checked.
                    let count_bits = bits.ilog2();
                    for residue in 0..bits {
                        let count = format!(
                            "(concat ((_ extract 63 {count_bits}) r1) (_ bv{residue} {count_bits}))"
                        );
                        proofs.predicate(
                            format!("rotate/{bits}/{right}/count residue {residue}"),
                            &format!("(let ((r1 {count})) {expected})"),
                            &format!("(let ((r1 {count})) {actual})"),
                        );
                    }
                } else {
                    proofs.predicate(
                        format!("rotate/{bits}/{right}/{amount:?}"),
                        &expected,
                        &actual,
                    );
                }
            }
        }
        for chunk in [1, 2, 4, 8] {
            if chunk > bits / 8 {
                continue;
            }
            let input = smt::term(&x);
            let bytes = bits / 8;
            let mut pieces = Vec::new();
            for byte in (0..bytes).rev() {
                let source = byte / chunk * chunk + chunk - 1 - byte % chunk;
                pieces.push(format!(
                    "((_ extract {} {}) {input})",
                    u32::from(source) * 8 + 7,
                    u32::from(source) * 8
                ));
            }
            let mut expected = pieces[0].clone();
            for piece in &pieces[1..] {
                expected = format!("(concat {expected} {piece})");
            }
            if bits < 64 {
                expected = format!("((_ zero_extend {}) {expected})", 64 - bits);
            }
            let actual = smt::term(&reverse_bytes(x.clone(), bits, chunk));
            proofs.predicate(format!("reverse bytes/{bits}/{chunk}"), &expected, &actual);
        }
    }
    proofs.check();
}

#[test]
fn recovered_operands_and_partial_register_writes_are_equivalent() {
    use vlk_ir::ir::{BinOp, FunctionIr, RegRef};
    // `r0 = r0 + r0` does not give r0 back, nor does a product.
    let a = Expr::reg(0, 64);
    for written in [
        Expr::bin(BinOp::Add, a.clone(), a.clone()),
        Expr::bin(BinOp::Mul, a.clone(), Expr::number(3)),
    ] {
        assert_eq!(recover_operand(&a, &written, 0, 64), None, "{written:?}");
    }
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for bits in [8, 16, 32, 64] {
        let x = Expr::reg(0, bits);
        let kept = Expr::number(vlk_ir::ir::semantics::mask(u32::from(bits)));
        for (op, masked) in [
            (BinOp::Add, false),
            (BinOp::Add, true),
            (BinOp::Sub, false),
            (BinOp::Sub, true),
        ] {
            let mut written = Expr::bin(op, x.clone(), Expr::reg(1, bits));
            if masked {
                written = Expr::bin(BinOp::And, written, kept.clone());
            }
            let recovered = recover_operand(&x, &written, 0, bits).expect("invertible operand");
            let before = FunctionIr::single_block(Isa::X86_64, vec![Stmt::ret(x.clone())]);
            let after = FunctionIr::single_block(
                Isa::X86_64,
                vec![
                    Stmt::assign(
                        RegRef {
                            index: 0,
                            width: bits,
                        },
                        written,
                    ),
                    Stmt::ret(Expr::bin(BinOp::And, recovered, kept.clone())),
                ],
            );
            proofs.function(
                format!("recover operand/{bits}/{op:?}/{masked}"),
                &before,
                &after,
            );
        }
    }
    for (code, bits, offset) in [
        (vec![0x88, 0xf8, 0xc3], 8, 0),        // mov al, bh
        (vec![0x66, 0x89, 0xf8, 0xc3], 16, 0), // mov ax, di
        (vec![0x89, 0xf8, 0xc3], 32, 0),       // mov eax, edi
        (vec![0x48, 0x89, 0xf8, 0xc3], 64, 0), // mov rax, rdi
        (vec![0x40, 0x88, 0xf8, 0xc3], 8, 0),  // mov al, dil
        (vec![0x88, 0xfc, 0xc3], 8, 8),        // mov ah, bh
    ] {
        let size = code.len() as u64;
        let program =
            vlk_program::program::Program::new(Image::from_code(Isa::X86_64, 0, code.clone()));
        let mut actual = FunctionIr::single_block(Isa::X86_64, Vec::new());
        actual.code.blocks =
            lift(&program, 0, size, &FxHashSet::default()).expect("register move lifts");
        // BH is the second byte of RBX; the REX and wider encodings read RDI.
        let source = if code[0] == 0x88 {
            Expr::bin(BinOp::Shr, Expr::reg(3, 64), Expr::number(8))
        } else {
            Expr::reg(7, 64)
        };
        let mask = vlk_ir::ir::semantics::mask(bits) << offset;
        let placed = Expr::bin(
            BinOp::Shl,
            Expr::bin(
                BinOp::And,
                source,
                Expr::number(vlk_ir::ir::semantics::mask(bits)),
            ),
            Expr::number(offset),
        );
        let value = if bits >= 32 {
            placed
        } else {
            Expr::bin(
                BinOp::Or,
                Expr::bin(BinOp::And, Expr::reg(0, 64), Expr::number(!mask)),
                placed,
            )
        };
        let expected = FunctionIr::single_block(Isa::X86_64, vec![Stmt::ret(value)]);
        proofs.function(format!("partial write/{code:?}"), &expected, &actual);
    }
    proofs.check();
}
