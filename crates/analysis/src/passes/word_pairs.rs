//! A function whose only block copies each 64-bit register argument to
//! the stack, stores two 32-bit words computed from the copies and returns
//! the eight bytes it stored reads the words of the arguments from the
//! registers and returns the words joined; the copies then go.

use vlk_ir::ir::{BinOp, Expr, FunctionIr, Operation, RegRef, Stmt};

const WORD: u64 = 0xffff_ffff;

/// Rewrites the block for the argument `registers`, in the order they are
/// copied, and gives for each the two variables that hold its words, in
/// address order; `None` leaves the function as it was.
pub fn project(ir: &mut FunctionIr, registers: &[u16]) -> Option<Vec<[u16; 2]>> {
    let words = super::checked("passes::word_pairs::project", ir, |ir| {
        let mut projected = ir.clone();
        let words = project_inner(&mut projected, registers)?;
        *ir = projected;
        Some(words)
    })?;
    // Nothing reads the copies on the stack any more.
    super::checked("passes::word_pairs::drop_copies", ir, |ir| {
        ir.blocks[0]
            .stmts
            .retain(|stmt| !matches!(stmt, Stmt::Store { .. }));
    });
    Some(words)
}

/// The bit position of the 32-bit word `field` of eight bytes in memory.
fn shift(big_endian: bool, field: usize) -> u64 {
    let field = field as u64;
    if big_endian {
        32 - field * 32
    } else {
        field * 32
    }
}

fn slot(sp: u16, addr: &Expr) -> Option<i64> {
    match addr {
        Expr::Reg { index, width: 64 } if *index == sp => Some(0),
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (Expr::Reg { index, width: 64 }, Expr::Const(offset)) if *index == sp => {
                Some(*offset as i64)
            }
            _ => None,
        },
        _ => None,
    }
}

/// The frame bytes `[start, start + 8)` below the entry stack pointer.
fn frame_slot(start: i64) -> Option<(i64, i64)> {
    let end = start.checked_add(8)?;
    (start >= -(vlk_arch::arch::STACK_SPAN as i64) && end <= 0).then_some((start, end))
}

fn project_inner(ir: &mut FunctionIr, registers: &[u16]) -> Option<Vec<[u16; 2]>> {
    if registers.is_empty() || ir.blocks.len() != 1 || !ir.landing_pads.is_empty() {
        return None;
    }
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let stmts = &ir.blocks[0].stmts;
    let count = registers.len();
    if stmts.len() != count.checked_add(3)? {
        return None;
    }
    let mut slots: Vec<(i64, i64)> = Vec::new();
    for (stmt, register) in stmts.iter().zip(registers) {
        let Stmt::Store {
            addr,
            value: Expr::Reg { index, width: 64 },
            width: 8,
            ..
        } = stmt
        else {
            return None;
        };
        let (start, end) = frame_slot(slot(sp, addr)?)?;
        if index != register
            || slots
                .iter()
                .any(|&(other, stop)| start < stop && other < end)
        {
            return None;
        }
        slots.push((start, end));
    }
    let Stmt::Ret {
        value: Expr::Apply {
            op: Operation::Results,
            args,
        },
        at,
    } = &stmts[count + 2]
    else {
        return None;
    };
    let at = *at;
    let [Expr::Load { addr, width: 8, .. }] = args.as_slice() else {
        return None;
    };
    let (output, end) = frame_slot(slot(sp, addr)?)?;
    if slots
        .iter()
        .any(|&(start, stop)| output < stop && start < end)
    {
        return None;
    }
    let mut values = Vec::new();
    for field in 0..2 {
        let Stmt::Store {
            addr,
            value,
            width: 4,
            ..
        } = &stmts[count + field]
        else {
            return None;
        };
        if slot(sp, addr) != output.checked_add(field as i64 * 4) {
            return None;
        }
        values.push(value.clone());
    }
    let mut next = ir
        .params
        .iter()
        .map(|param| param.index)
        .chain(ir.value_types.keys().copied())
        .chain(ir.variable_registers.keys().copied())
        .chain(ir.variable_registers.values().copied())
        .max()
        .unwrap_or(0)
        .max(vlk_ir::ir::VARIABLE_BASE);
    let mut words = Vec::new();
    for _ in registers {
        let mut pair = [0; 2];
        for word in &mut pair {
            next = next.checked_add(1)?;
            if next >= vlk_ir::ir::VALUE_BASE {
                return None;
            }
            *word = next;
        }
        words.push(pair);
    }
    fn replace(expr: &mut Expr, slots: &[(i64, i64)], words: &[[u16; 2]], sp: u16) -> bool {
        match expr {
            Expr::Load {
                addr,
                width: 4,
                signed: false,
            } => {
                let Some(offset) = slot(sp, addr) else {
                    return false;
                };
                for (&(start, _), pair) in slots.iter().zip(words) {
                    for (field, word) in pair.iter().enumerate() {
                        if start.checked_add(field as i64 * 4) == Some(offset) {
                            *expr = Expr::reg(*word, 32);
                            return true;
                        }
                    }
                }
                false
            }
            Expr::Const(_) => true,
            Expr::Bin {
                op: BinOp::Add | BinOp::Sub | BinOp::And | BinOp::Or | BinOp::Xor,
                lhs,
                rhs,
            } => replace(lhs, slots, words, sp) && replace(rhs, slots, words, sp),
            _ => false,
        }
    }
    if !values
        .iter_mut()
        .all(|value| replace(value, &slots, &words, sp))
    {
        return None;
    }
    let big_endian = ir.big_endian;
    let positioned = |value: Expr, field: usize| {
        let word = Expr::bin(BinOp::And, value, Expr::constant(WORD));
        match shift(big_endian, field) {
            0 => word,
            bits => Expr::bin(BinOp::Shl, word, Expr::constant(bits)),
        }
    };
    let stores = ir.blocks[0].stmts[..count + 2].to_vec();
    let mut stmts = Vec::new();
    for (register, pair) in registers.iter().zip(&words) {
        for (field, word) in pair.iter().enumerate() {
            let whole = Expr::reg(*register, 64);
            let value = match shift(big_endian, field) {
                0 => whole,
                bits => Expr::bin(BinOp::Shr, whole, Expr::constant(bits)),
            };
            stmts.push(Stmt::Assign {
                dest: RegRef {
                    index: *word,
                    width: 64,
                },
                value: Expr::bin(BinOp::And, value, Expr::constant(WORD)),
                at: None,
            });
        }
    }
    stmts.extend(stores);
    let mut fields = values.into_iter().enumerate();
    let (_, first) = fields.next()?;
    let joined = fields.fold(positioned(first, 0), |joined, (field, value)| {
        Expr::bin(BinOp::Or, joined, positioned(value, field))
    });
    stmts.push(Stmt::Ret {
        value: Expr::Apply {
            op: Operation::Results,
            args: vec![joined],
        },
        at,
    });
    ir.blocks[0].stmts = stmts;
    Some(words)
}
