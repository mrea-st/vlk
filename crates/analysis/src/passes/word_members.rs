//! A register that holds several members of a structure on entry, read as one variable
//! for each member.

use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::visit::{children_mut, statement_reads_register, statement_writes_register};
use vlk_ir::ir::{BinOp, Expr, FunctionIr, RegRef, Stmt, StmtKind};

/// A member's variable, its bytes from the start of the word and the place of its lowest
/// bit in the register.
#[derive(Clone, Copy)]
struct Member {
    variable: u16,
    offset: u64,
    width: u8,
    shift: u64,
}

impl Member {
    fn bits(self) -> u8 {
        self.width * 8
    }
}

/// Splits `register`, a word of `word` bytes with members at the offsets and widths
/// `places`, which cover it. Gives the variable of each, or `None` where the function
/// reads the word in another way and stays as it was.
pub fn split(
    ir: &mut FunctionIr,
    register: u16,
    word: u8,
    places: &[(u64, u8)],
) -> Option<Vec<u16>> {
    super::checked("passes::word_members::split", ir, |ir| {
        let big_endian = ir.big_endian;
        let members: Vec<Member> = places
            .iter()
            .zip(ir.unused_variables())
            .map(|(&(offset, width), variable)| Member {
                variable,
                offset,
                width,
                shift: if big_endian {
                    (u64::from(word) - offset - u64::from(width)) * 8
                } else {
                    offset * 8
                },
            })
            .collect();
        if members.len() != places.len() {
            return None;
        }
        let mut read = false;
        let mut edits = Vec::new();
        for (block, body) in ir.blocks.iter().enumerate() {
            for (position, stmt) in body.stmts.iter().enumerate() {
                if statement_writes_register(stmt, register) {
                    return None;
                }
                if !statement_reads_register(stmt, register) {
                    continue;
                }
                read = true;
                edits.push((block, position, rewritten(stmt, register, word, &members)?));
            }
        }
        if !read {
            return None;
        }
        for (block, position, stmts) in edits.into_iter().rev() {
            ir.blocks[block].stmts.splice(position..=position, stmts);
        }
        let whole = || Expr::reg(register, word * 8);
        ir.blocks[0].stmts.splice(
            0..0,
            members.iter().map(|member| {
                Stmt::assign(
                    RegRef {
                        index: member.variable,
                        width: 64,
                    },
                    Expr::bin(
                        BinOp::And,
                        if member.shift == 0 {
                            whole()
                        } else {
                            Expr::bin(BinOp::Shr, whole(), Expr::Const(member.shift))
                        },
                        Expr::Const(mask(u32::from(member.bits()))),
                    ),
                )
            }),
        );
        Some(members.iter().map(|member| member.variable).collect())
    })
}

fn rewritten(stmt: &Stmt, register: u16, word: u8, members: &[Member]) -> Option<Vec<Stmt>> {
    let mut stmt = stmt.clone();
    if let Stmt {
        at,
        kind:
            StmtKind::Store {
                addr,
                value: Expr::Reg { index, .. },
                width,
            },
    } = &stmt
        && *index == register
        && *width == word
        && !vlk_ir::ir::visit::reads_memory(addr)
        && {
            let mut reads = rustc_hash::FxHashSet::default();
            vlk_ir::ir::visit::collect_reads(addr, &mut reads);
            !reads.contains(&register)
        }
    {
        return Some(
            members
                .iter()
                .map(|member| Stmt {
                    at: *at,
                    kind: StmtKind::Store {
                        addr: if member.offset == 0 {
                            addr.clone()
                        } else {
                            let (base, offset) = super::memory::split_offset(addr);
                            let offset = (offset as u64).wrapping_add(member.offset);
                            if offset == 0 {
                                base.clone()
                            } else {
                                Expr::bin(BinOp::Add, base.clone(), Expr::Const(offset))
                            }
                        },
                        value: Expr::reg(member.variable, member.bits()),
                        width: member.width,
                    },
                })
                .collect(),
        );
    }
    for operand in stmt.operands_mut() {
        replace(operand, register, members);
    }
    (!statement_reads_register(&stmt, register)).then(|| vec![stmt])
}

/// Replaces what reads the bits of one member and no others.
fn replace(expr: &mut Expr, register: u16, members: &[Member]) {
    let shifted = |expr: &Expr| match expr {
        Expr::Reg { index, width } if *index == register => Some((0, *width)),
        Expr::Bin {
            op: BinOp::Shr,
            lhs,
            rhs,
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (Expr::Reg { index, width }, Expr::Const(shift))
                if *index == register && *shift < u64::from(*width) =>
            {
                Some((*shift, *width - *shift as u8))
            }
            _ => None,
        },
        _ => None,
    };
    let read = match expr {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } => match rhs.as_ref() {
            Expr::Const(kept) if kept.wrapping_add(1).is_power_of_two() => {
                shifted(lhs).map(|(shift, bits)| (shift, bits.min(kept.trailing_ones() as u8)))
            }
            _ => None,
        },
        _ => shifted(expr),
    };
    if let Some((shift, bits)) = read
        && let Some(member) = members
            .iter()
            .find(|member| member.shift == shift && member.bits() == bits)
    {
        *expr = Expr::reg(member.variable, bits);
        return;
    }
    for child in children_mut(expr) {
        replace(child, register, members);
    }
}
