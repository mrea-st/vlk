use crate::ir::x86::System;
use crate::ir::{BinOp, Expr, FunctionIr, MachineInstruction, Select, StmtKind};

/// A digest of the operations of a function, without its registers, constants and addresses.
#[must_use]
pub(crate) fn shape_hash(ir: &FunctionIr) -> String {
    hash(&tokens(ir))
}

fn tokens(ir: &FunctionIr) -> Vec<String> {
    let mut out = Vec::new();
    for block in &ir.code.blocks {
        for stmt in &block.stmts {
            match &stmt.kind {
                StmtKind::Assign { value, .. } => expr_tokens(value, &mut out),
                StmtKind::Store {
                    addr, value, width, ..
                } => {
                    expr_tokens(addr, &mut out);
                    expr_tokens(value, &mut out);
                    out.push(format!("store{}", width * 8));
                }
                StmtKind::Brif { cond, .. } => out.push(format!("brif:{}", cond.text())),
                StmtKind::BrifFlags { cond, .. } => out.push(format!("brifflags:{}", cond.text())),
                StmtKind::Br { .. } => out.push("br".to_owned()),
                StmtKind::BrIndirect { target, .. } => {
                    expr_tokens(target, &mut out);
                    out.push("brind".to_owned());
                }
                StmtKind::Switch { cases, index, .. } => {
                    expr_tokens(index, &mut out);
                    out.push(format!("switch:{}", cases.len()));
                }
                StmtKind::Call(call) => {
                    for arg in call.args.iter().flatten() {
                        expr_tokens(arg, &mut out);
                    }
                    out.push(format!("call:{}", call.args.as_ref().map_or(0, Vec::len)));
                }
                // The returned value separates two functions that both end
                // in a single return.
                StmtKind::Ret { value, .. } => {
                    expr_tokens(value, &mut out);
                    out.push("ret".to_owned());
                }
                StmtKind::Trap(_) => out.push("trap".to_owned()),
                StmtKind::ExceptionReturn => out.push("eret".to_owned()),
                StmtKind::Machine { instruction, .. } => {
                    out.push(format!("machine:{}", machine(*instruction)));
                }
                StmtKind::Unsupported { .. } => out.push("unsupported".to_owned()),
            }
        }
    }
    out
}

fn expr_tokens(expr: &Expr, out: &mut Vec<String>) {
    match expr {
        Expr::Reg { .. } => out.push("reg".to_owned()),
        Expr::Const(..) => out.push("imm".to_owned()),
        Expr::Bin { op, lhs, rhs, .. } => {
            expr_tokens(lhs, out);
            expr_tokens(rhs, out);
            out.push(operator(*op).to_owned());
        }
        Expr::Load { addr, width, .. } => {
            expr_tokens(addr, out);
            out.push(format!("load{}", width * 8));
        }
        Expr::SignExtend { value, width } => {
            expr_tokens(value, out);
            out.push(format!("sext{}", width * 8));
        }
        Expr::Select(select) => {
            let Select {
                cond,
                lhs,
                rhs,
                then,
                els,
                ..
            } = &**select;
            expr_tokens(lhs, out);
            expr_tokens(rhs, out);
            expr_tokens(then, out);
            expr_tokens(els, out);
            out.push(format!("select:{}", cond.text()));
        }
        Expr::Apply { op, args } => {
            for arg in args {
                expr_tokens(arg, out);
            }
            out.push(crate::ir::operation_name(*op));
        }
    }
}

fn machine(instruction: MachineInstruction) -> String {
    match instruction {
        MachineInstruction::ArmSystem { register: _, write } => format!("ArmSystem:{write}"),
        MachineInstruction::RiscvCsr {
            register: _,
            change,
        } => format!("RiscvCsr:{change}"),
        MachineInstruction::MipsFloatControl { register: _, write } => {
            format!("MipsFloatControl:{write}")
        }
        MachineInstruction::ArmFloatSystem { register: _, write } => {
            format!("ArmFloatSystem:{write}")
        }
        MachineInstruction::ArmSpecial { register: _, write } => format!("ArmSpecial:{write}"),
        MachineInstruction::X86System(System::State { register: _, write }) => {
            format!("X86State:{write}")
        }
        other => format!("{other:?}"),
    }
}

fn operator(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "add",
        BinOp::Sub => "sub",
        BinOp::Mul => "mul",
        BinOp::MulHigh => "mulh",
        BinOp::MulHighS => "mulhs",
        BinOp::And => "and",
        BinOp::Or => "or",
        BinOp::Xor => "xor",
        BinOp::Shl => "shl",
        BinOp::Shr => "shr",
        BinOp::Sar => "sar",
        BinOp::DivS => "divs",
        BinOp::ModS => "mods",
        BinOp::DivU => "divu",
        BinOp::ModU => "modu",
    }
}

fn hash(tokens: &[String]) -> String {
    let mut value: u64 = 0xcbf2_9ce4_8422_2325;
    for token in tokens {
        for byte in token.as_bytes() {
            value ^= u64::from(*byte);
            value = value.wrapping_mul(0x0000_0100_0000_01b3);
        }
        value ^= u64::from(b'|');
        value = value.wrapping_mul(0x0000_0100_0000_01b3);
    }
    format!("{value:016x}")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{RegRef, Stmt};

    #[test]
    fn functions_that_differ_only_at_their_end_have_different_hashes() {
        let ending = |op: BinOp| {
            let register = RegRef::new(0, 64);
            let mut stmts: Vec<_> = (0..500)
                .map(|value| Stmt::assign(register, Expr::number(value)))
                .collect();
            stmts.push(Stmt::ret(Expr::bin(op, Expr::reg(0, 64), Expr::number(1))));
            FunctionIr::single_block(crate::target::Isa::AArch64, stmts)
        };
        assert_ne!(
            shape_hash(&ending(BinOp::Add)),
            shape_hash(&ending(BinOp::Xor))
        );
        assert_eq!(
            shape_hash(&ending(BinOp::Add)),
            shape_hash(&ending(BinOp::Add))
        );
    }

    #[test]
    fn a_machine_instruction_counts_without_the_register_it_names() {
        let hash = |instruction| {
            let machine = StmtKind::Machine {
                instruction,
                inputs: Vec::new(),
                outputs: Vec::new(),
            };
            shape_hash(&FunctionIr::single_block(
                crate::target::Isa::AArch64,
                vec![machine.into()],
            ))
        };
        let system = |register, write| hash(MachineInstruction::ArmSystem { register, write });
        assert_eq!(system(0xde82, false), system(0xda20, false));
        assert_ne!(system(0xde82, false), system(0xde82, true));
        let barrier = |option| hash(MachineInstruction::ArmBarrier { kind: 0, option });
        assert_ne!(barrier(11), barrier(15));
    }
}
