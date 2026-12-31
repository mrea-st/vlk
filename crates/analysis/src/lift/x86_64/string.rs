use super::{
    BinOp, Block, Cond, Expr, Flags, Instruction, Lifter, MachineInstruction, Mnemonic, OpKind,
    RAX, RDX, RegRef, Stmt, StmtKind, Write, load_at,
};

use super::machine::OUTPUT;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::temporaries::{STRING_FLAGS, STRING_OVERFLOW, STRING_UNKNOWN};
use vlk_ir::ir::x86::System;

pub(super) fn string_size(ins: &Instruction) -> Option<u8> {
    use Mnemonic::*;
    let size = match ins.mnemonic() {
        Movsb | Stosb | Lodsb | Cmpsb | Scasb | Insb | Outsb => 1,
        Movsw | Stosw | Lodsw | Cmpsw | Scasw | Insw | Outsw => 2,
        Movsd | Stosd | Lodsd | Cmpsd | Scasd | Insd | Outsd => 4,
        Movsq | Stosq | Lodsq | Cmpsq | Scasq => 8,
        _ => return None,
    };
    let mut string = false;
    for index in 0..ins.op_count() {
        match ins.op_kind(index) {
            OpKind::MemorySegDI | OpKind::MemorySegSI | OpKind::MemoryESDI => return None,
            OpKind::MemorySegRSI
            | OpKind::MemoryESRDI
            | OpKind::MemoryESEDI
            | OpKind::MemorySegESI
            | OpKind::MemorySegEDI => string = true,
            _ => {}
        }
    }
    string.then_some(size)
}

fn stored_flags() -> Flags {
    Flags::stored(
        Expr::reg(STRING_FLAGS, 64),
        Some(Expr::reg(STRING_OVERFLOW, 64)),
    )
}

fn save_flags(flags: Option<&Flags>, isa: vlk_base::target::Isa) -> Vec<Stmt> {
    let unknown = || Expr::reg(STRING_UNKNOWN, 64);
    let byte = flags
        .and_then(|flags| flags.byte(isa, 2, |_| Some(unknown())))
        .unwrap_or_else(unknown);
    let overflow = flags
        .and_then(|flags| {
            flags
                .test(Cond::Vs, isa)
                .select(Expr::number(1), Expr::number(0))
        })
        .unwrap_or_else(unknown);
    vec![
        Stmt::assign(
            RegRef {
                index: STRING_FLAGS,
                width: 64,
            },
            byte,
        ),
        Stmt::assign(
            RegRef {
                index: STRING_OVERFLOW,
                width: 64,
            },
            overflow,
        ),
    ]
}

/// String instructions execute one element at a time, including overlapping moves.
pub(super) fn lift_string(lifter: &mut Lifter, ins: &Instruction) -> bool {
    use Mnemonic::*;
    let Some(size) = string_size(ins) else {
        return false;
    };
    let bits = if (0..ins.op_count()).any(|index| {
        matches!(
            ins.op_kind(index),
            OpKind::MemoryESEDI | OpKind::MemorySegESI | OpKind::MemorySegEDI
        )
    }) {
        32
    } else {
        64
    };
    let read = |index| Lifter::read_reg(index, bits);
    let source = super::in_segment(ins, read(6));
    let narrow = |value| {
        if bits == 32 {
            Expr::bin(BinOp::And, value, Expr::number(0xffff_ffff))
        } else {
            value
        }
    };
    let (rsi, rdi, rcx) = (6, 7, 1);
    let comparing = matches!(
        ins.mnemonic(),
        Cmpsb | Cmpsw | Cmpsd | Cmpsq | Scasb | Scasw | Scasd | Scasq
    );
    let repeated = ins.has_rep_prefix() || ins.has_repne_prefix();
    lifter.out.preserve(Write::Memory);
    for index in [rsi, rdi, rcx, RAX] {
        lifter.out.preserve(Write::Register(index, None));
    }
    let increment = Expr::select(
        Cond::Eq,
        64,
        Expr::reg(super::DIRECTION, 64),
        Expr::number(0),
        Expr::number(u64::from(size)),
        Expr::number(0u64.wrapping_sub(u64::from(size))),
    );
    let advance = |index: RegisterIndex| {
        Stmt::assign(
            RegRef { index, width: 64 },
            narrow(Expr::bin(BinOp::Add, read(index), increment.clone())),
        )
    };
    let mut step = Vec::new();
    match ins.mnemonic() {
        Movsb | Movsw | Movsd | Movsq => {
            step.push(Stmt::store(read(rdi), load_at(source, size), size));
            step.extend([advance(rsi), advance(rdi)]);
        }
        Stosb | Stosw | Stosd | Stosq => {
            step.push(Stmt::store(
                read(rdi),
                Lifter::read_reg(RAX, size * 8),
                size,
            ));
            step.push(advance(rdi));
        }
        Lodsb | Lodsw | Lodsd | Lodsq => {
            let before = lifter.out.stmts.len();
            lifter.assign(RAX, size * 8, load_at(source, size));
            step.extend(lifter.out.stmts.drain(before..));
            step.push(advance(rsi));
        }
        Insb | Insw | Insd | Outsb | Outsw | Outsd => {
            let write = matches!(ins.mnemonic(), Outsb | Outsw | Outsd);
            let port = Lifter::read_reg(RDX, 16);
            let access = MachineInstruction::X86System(System::Port { width: size, write });
            if write {
                let inputs = vec![port, load_at(source, size)];
                step.extend([Stmt::machine(access, inputs, Vec::new()), advance(rsi)]);
            } else {
                let value = RegRef {
                    index: OUTPUT,
                    width: 64,
                };
                lifter.out.preserve(Write::Register(OUTPUT, None));
                step.extend([
                    Stmt::machine(access, vec![port], vec![value]),
                    Stmt::store(read(rdi), Expr::reg(OUTPUT, 64), size),
                    advance(rdi),
                ]);
            }
        }
        _ => {
            let lhs = if matches!(ins.mnemonic(), Cmpsb | Cmpsw | Cmpsd | Cmpsq) {
                load_at(source, size)
            } else {
                Lifter::read_reg(RAX, size * 8)
            };
            let flags = Flags::difference(size * 8, lhs, load_at(read(rdi), size));
            step.extend(save_flags(Some(&flags), lifter.image.isa));
            if matches!(ins.mnemonic(), Cmpsb | Cmpsw | Cmpsd | Cmpsq) {
                step.push(advance(rsi));
            }
            step.push(advance(rdi));
        }
    }
    if !repeated {
        lifter.out.stmts.extend(step);
        if comparing {
            lifter.set_flags(stored_flags());
        }
        return false;
    }
    if comparing {
        // Only a zero count needs the incoming flags. A nonempty comparison
        // sets them before any following instruction can read them.
        if lifter.out.flags.pending.is_none() {
            lifter.out.want(crate::lift::flags::ALL);
        }
        let initial = save_flags(lifter.out.flags.pending.as_ref(), lifter.image.isa);
        for stmt in initial {
            if let StmtKind::Assign { dest, value } = stmt.kind {
                lifter.out.stmts.push(Stmt::assign(
                    dest,
                    Expr::select(
                        Cond::Eq,
                        bits,
                        read(rcx),
                        Expr::number(0),
                        value,
                        Expr::number(0),
                    ),
                ));
            }
        }
        lifter.set_flags(stored_flags());
    }
    lifter.out.stmts.push(Stmt::branch_if(
        Cond::Eq,
        bits,
        read(rcx),
        Expr::number(0),
        ins.next_ip(),
    ));
    step.push(Stmt::assign(
        RegRef {
            index: rcx,
            width: 64,
        },
        narrow(Expr::bin(BinOp::Sub, read(rcx), Expr::number(1))),
    ));
    if comparing {
        let keep = Expr::select(
            if ins.has_repne_prefix() {
                Cond::Eq
            } else {
                Cond::Ne
            },
            64,
            Expr::bin(BinOp::And, Expr::reg(STRING_FLAGS, 64), Expr::number(64)),
            Expr::number(0),
            read(rcx),
            Expr::number(0),
        );
        step.push(Stmt::branch_if(
            Cond::Ne,
            bits,
            keep,
            Expr::number(0),
            ins.ip() + 1,
        ));
    } else {
        step.push(Stmt::branch_if(
            Cond::Ne,
            bits,
            read(rcx),
            Expr::number(0),
            ins.ip() + 1,
        ));
    }
    lifter.extra.push((
        Block {
            start: ins.ip() + 1,
            stmts: step,
        },
        crate::lift::carry::Exit::setting(lifter.out.flags.pending.clone()),
    ));
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_base::target::Isa;
    use vlk_smt::smt::{CONDITIONS, Proofs};

    #[test]
    fn smt_saved_string_comparison_flags_preserve_conditions() {
        if !Proofs::available() {
            return;
        }
        let mut proofs = Proofs::default();
        for bits in [8, 16, 32, 64] {
            for isa in [Isa::I386, Isa::X86_64] {
                let flags = Flags::difference(bits, Expr::reg(0, bits), Expr::reg(1, bits));
                let assignments = save_flags(Some(&flags), isa);
                let [
                    Stmt {
                        kind: StmtKind::Assign { value: byte, .. },
                        ..
                    },
                    Stmt {
                        kind:
                            StmtKind::Assign {
                                value: overflow, ..
                            },
                        ..
                    },
                ] = assignments.as_slice()
                else {
                    panic!("saved flags have two values");
                };
                let saved = Flags::stored(byte.clone(), Some(overflow.clone()));
                for condition in CONDITIONS {
                    let before = flags
                        .test(condition, isa)
                        .select(Expr::number(1), Expr::number(0))
                        .expect("comparison condition is known");
                    let after = saved
                        .test(condition, isa)
                        .select(Expr::number(1), Expr::number(0))
                        .expect("saved condition is known");
                    proofs.expression(
                        format!("string comparison flags/{isa:?}/{bits}/{condition:?}"),
                        &before,
                        &after,
                        64,
                    );
                }
            }
        }
        proofs.check();
    }
}
