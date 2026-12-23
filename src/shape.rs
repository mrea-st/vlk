use crate::ir::{BinOp, Call, Expr, FunctionIr, StmtKind};

const TOKEN_LIMIT: usize = 128;

/// A digest of the operations of a function, without its registers, constants and addresses.
#[must_use]
pub(crate) fn shape_hash(ir: &FunctionIr) -> String {
    hash(&tokens(ir))
}

fn tokens(ir: &FunctionIr) -> Vec<String> {
    let mut out = Vec::new();
    for block in &ir.blocks {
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
                StmtKind::Call(Call { args, .. }) => {
                    for arg in args.iter().flatten() {
                        expr_tokens(arg, &mut out);
                    }
                    out.push(format!("call:{}", args.as_ref().map_or(0, Vec::len)));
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
                    out.push(format!("machine:{instruction:?}"))
                }
                StmtKind::Unsupported { .. } => out.push("unsupported".to_owned()),
            }
            if out.len() >= TOKEN_LIMIT {
                out.truncate(TOKEN_LIMIT);
                return out;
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
        Expr::Select {
            cond,
            lhs,
            rhs,
            then,
            els,
            ..
        } => {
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
