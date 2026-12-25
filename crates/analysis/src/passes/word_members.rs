//! A register that holds several members of a structure on entry, read as one variable
//! for each member, and one that returns several, read from the frame a member at a time.

use rustc_hash::FxHashMap;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::visit::{
    children_mut, rename_registers, statement_reads_register, statement_writes_register,
};
use vlk_ir::ir::{BinOp, Expr, FunctionIr, Operation, RegRef, Stmt, StmtKind};

/// A member's variable, its bytes from the start of the word and the place of its lowest
/// bit in the register.
#[derive(Clone, Copy)]
struct Member {
    variable: RegisterIndex,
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
    register: RegisterIndex,
    word: u8,
    places: &[(u64, u8)],
) -> Option<Vec<RegisterIndex>> {
    crate::observer::checked("passes::word_members::split", ir, |ir| {
        let big_endian = ir.big_endian;
        let members: Vec<Member> = places
            .iter()
            .zip(ir.unused_variables())
            .map(|(&(offset, width), variable)| Member {
                variable,
                offset,
                width,
                shift: shift(word, offset, width, big_endian),
            })
            .collect();
        if members.len() != places.len() {
            return None;
        }
        // A variable that is the parameter for its whole life is read as the word.
        let same: FxHashMap<RegisterIndex, RegisterIndex> =
            super::parameters::parameter_variables(ir)
                .into_iter()
                .filter(|(_, parameter)| *parameter == register)
                .collect();
        let mut read = false;
        let mut edits = Vec::new();
        for (block, body) in ir.code.blocks.iter().enumerate() {
            for (position, stmt) in body.stmts.iter().enumerate() {
                if statement_writes_register(stmt, register) {
                    return None;
                }
                if let StmtKind::Assign { dest, .. } = &stmt.kind
                    && same.contains_key(&dest.index)
                {
                    edits.push((block, position, Vec::new()));
                    continue;
                }
                let mut stmt = stmt.clone();
                for operand in stmt.operands_mut() {
                    rename_registers(operand, &same);
                }
                if same
                    .keys()
                    .any(|index| statement_reads_register(&stmt, *index))
                {
                    return None;
                }
                if !statement_reads_register(&stmt, register) {
                    continue;
                }
                read = true;
                edits.push((block, position, rewritten(&stmt, register, word, &members)?));
            }
        }
        if !read {
            return None;
        }
        for (block, position, stmts) in edits.into_iter().rev() {
            ir.code.blocks[block]
                .stmts
                .splice(position..=position, stmts);
        }
        let whole = || Expr::reg(register, word * 8);
        ir.code.blocks[0].stmts.splice(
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
                            Expr::bin(BinOp::Shr, whole(), Expr::number(member.shift))
                        },
                        Expr::number(mask(u32::from(member.bits()))),
                    ),
                )
            }),
        );
        Some(members.iter().map(|member| member.variable).collect())
    })
}

/// The place in a word of `word` bytes of the lowest bit of the `width` bytes at `offset`.
fn shift(word: u8, offset: u64, width: u8, big_endian: bool) -> u64 {
    if big_endian {
        (u64::from(word) - offset - u64::from(width)) * 8
    } else {
        offset * 8
    }
}

/// Reads the word the function returns as its result `number`, of `word` bytes, a member at
/// a time where it is loaded whole from the frame. `places` are the offsets and widths of
/// the members, which cover it. Whether any return changed.
pub fn split_returned(ir: &mut FunctionIr, number: usize, word: u8, places: &[(u64, u8)]) -> bool {
    crate::observer::checked("passes::word_members::split_returned", ir, |ir| {
        let volatile = vlk_ir::ir::frame::MayBeVolatile::of(ir);
        let big_endian = ir.big_endian;
        let mut changed = false;
        for stmt in ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
            let StmtKind::Ret { value, .. } = &mut stmt.kind else {
                continue;
            };
            let returned = match value {
                Expr::Apply {
                    op: Operation::Results,
                    args,
                } => args.get_mut(number),
                value => (number == 0).then_some(value),
            };
            let Some(returned) = returned else { continue };
            let Expr::Load {
                addr,
                width,
                signed: false,
            } = &*returned
            else {
                continue;
            };
            if *width != word || volatile.reads(returned) {
                continue;
            }
            let parts = places.iter().map(|&(offset, width)| {
                let part = Expr::bin(
                    BinOp::And,
                    Expr::Load {
                        addr: Box::new(moved(addr, offset)),
                        width,
                        signed: false,
                    },
                    Expr::number(mask(u32::from(width) * 8)),
                );
                match shift(word, offset, width, big_endian) {
                    0 => part,
                    shift => Expr::bin(BinOp::Shl, part, Expr::number(shift)),
                }
            });
            let Some(joined) = parts.reduce(|low, high| Expr::bin(BinOp::Or, low, high)) else {
                continue;
            };
            *returned = joined;
            changed = true;
        }
        changed
    })
}

/// `addr` and `offset` bytes more.
fn moved(addr: &Expr, offset: u64) -> Expr {
    if offset == 0 {
        return addr.clone();
    }
    let (base, start) = super::memory::split_offset(addr);
    match (start as u64).wrapping_add(offset) {
        0 => base.clone(),
        offset => Expr::bin(BinOp::Add, base.clone(), Expr::number(offset)),
    }
}

fn rewritten(
    stmt: &Stmt,
    register: RegisterIndex,
    word: u8,
    members: &[Member],
) -> Option<Vec<Stmt>> {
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
                        addr: moved(addr, member.offset),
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

/// The lowest bit of `register` that `expr`, the signed value of some bits of it, reads, how
/// many those are and how many bits their value is extended to.
fn signed_bits(expr: &Expr, register: RegisterIndex) -> Option<(u64, u8, u8)> {
    match expr {
        Expr::SignExtend { value, width } => match value.as_ref() {
            Expr::Reg { index, .. } if *index == register => Some((0, *width * 8, 64)),
            Expr::Bin {
                op: BinOp::Shr,
                lhs,
                rhs,
                ..
            } => match (lhs.as_ref(), rhs.as_ref()) {
                (Expr::Reg { index, .. }, Expr::Const(shift, _)) if *index == register => {
                    Some((*shift, *width * 8, 64))
                }
                _ => None,
            },
            _ => None,
        },
        Expr::Bin {
            op: BinOp::Sar,
            width,
            lhs,
            rhs,
        } => match (signed_bits(lhs, register), rhs.as_ref()) {
            (Some((from, bits, extended)), Expr::Const(shift, _))
                if *shift < u64::from(bits) && bits <= *width && *width <= extended =>
            {
                Some((from + shift, bits - *shift as u8, *width))
            }
            _ => None,
        },
        _ => None,
    }
}

/// Replaces what reads the bits of one member and no others.
fn replace(expr: &mut Expr, register: RegisterIndex, members: &[Member]) {
    let holding = |shift: u64, bits: u8| {
        members
            .iter()
            .find(|member| member.shift == shift && member.bits() == bits)
    };
    if let Some((shift, bits, extended)) = signed_bits(expr, register)
        && let Some(member) = holding(shift, bits)
    {
        let value = Expr::SignExtend {
            value: Box::new(Expr::reg(member.variable, 64)),
            width: bits / 8,
        };
        *expr = super::copies::truncated(&value, extended);
        return;
    }
    let shifted = |expr: &Expr| match expr {
        Expr::Reg { index, width } if *index == register => Some((0, *width)),
        Expr::Bin {
            op: BinOp::Shr,
            lhs,
            rhs,
            ..
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (Expr::Reg { index, width }, Expr::Const(shift, _))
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
            ..
        } => match rhs.as_ref() {
            Expr::Const(kept, _) if kept.wrapping_add(1).is_power_of_two() => {
                shifted(lhs).map(|(shift, bits)| (shift, bits.min(kept.trailing_ones() as u8)))
            }
            _ => None,
        },
        _ => shifted(expr),
    };
    if let Some((shift, bits)) = read
        && let Some(member) = holding(shift, bits)
    {
        *expr = Expr::reg(member.variable, bits);
        return;
    }
    for child in children_mut(expr) {
        replace(child, register, members);
    }
}

#[cfg(test)]
mod tests;
