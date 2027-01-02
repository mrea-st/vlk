//! Lifted code as the engines run it.

use std::sync::{Arc, Mutex};

use rustc_hash::{FxHashMap, FxHashSet};

use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::temporaries::{CONDITION_BYTE, CONDITION_OVERFLOW};
use vlk_ir::ir::{BinOp, Block, Expr, Stmt, StmtKind, semantics, visit};

use super::recent::Recent;
use super::{LiftKey, key};

/// The statements that all code kept may have together.
const ROOM: usize = 1 << 13;

/// Code to run, which every caller of a function asks for again.
#[derive(Debug)]
pub struct RunCode(Mutex<Recent<Arc<Code>>>);

impl Default for RunCode {
    fn default() -> Self {
        Self(Mutex::new(Recent::new(ROOM)))
    }
}

impl RunCode {
    /// The code of the function at `addr` with the block starts `targets`, lifted by `lift`
    /// unless it is kept.
    pub fn get<E>(
        &self,
        addr: u64,
        size: u64,
        targets: &FxHashSet<u64>,
        lift: impl FnOnce() -> Result<Vec<Block>, E>,
    ) -> Result<Arc<Code>, E> {
        let key: (u64, LiftKey) = (addr, key(size, targets));
        if let Some(code) = self.0.lock().expect("code lock").ask(&key) {
            return Ok(code);
        }
        let code = Arc::new(Code::new(lift()?));
        let room = code.blocks.iter().map(|block| block.stmts.len() + 1).sum();
        let mut kept = self.0.lock().expect("code lock");
        kept.keep(key, Arc::clone(&code), room);
        Ok(code)
    }
}

/// Where a function leaves its flags for a caller that reads them: a byte as x86 stores it, and
/// the overflow.
pub const FLAGS: [RegisterIndex; 2] = [CONDITION_BYTE, CONDITION_OVERFLOW];

#[derive(Debug)]
pub struct Code {
    pub blocks: Vec<Block>,
    starts: FxHashMap<u64, usize>,
    /// Whether the flags that a call leaves are read.
    pub reads_returned_flags: bool,
}

impl Code {
    pub fn new(mut blocks: Vec<Block>) -> Self {
        for stmt in blocks.iter_mut().flat_map(|block| &mut block.stmts) {
            for operand in stmt.operands_mut() {
                compute_words(operand);
            }
        }
        let starts = blocks
            .iter()
            .enumerate()
            .map(|(index, block)| (block.start, index))
            .collect();
        let reads_returned_flags = blocks.iter().any(|block| {
            let calls = |stmt: &Stmt| matches!(stmt.kind, StmtKind::Call(_));
            let after = block.stmts.iter().skip_while(|stmt| !calls(stmt));
            let mut read = false;
            for stmt in after {
                visit::for_each_read(stmt, |register| read |= FLAGS.contains(&register));
            }
            read
        });
        Self {
            blocks,
            starts,
            reads_returned_flags,
        }
    }

    /// The block that begins at `address`.
    pub fn block_at(&self, address: u64) -> Option<usize> {
        self.starts.get(&address).copied()
    }
}

/// Computes in 32 bits what the analysis writes as computed in 64 and then cut: most
/// operations of 32-bit code, of which fewer are left to evaluate.
fn compute_words(expr: &mut Expr) {
    for child in visit::children_mut(expr) {
        compute_words(child);
    }
    let Expr::Bin {
        op: BinOp::And,
        lhs,
        rhs,
        ..
    } = expr
    else {
        return;
    };
    let Expr::Const(mask, _) = **rhs else {
        return;
    };
    let Some(bits) = [8, 16, 32]
        .into_iter()
        .find(|bits| mask == semantics::mask(*bits))
    else {
        return;
    };
    match &mut **lhs {
        value if fits(value, bits) => {}
        Expr::Reg { width, .. } => *width = bits as u8,
        Expr::Bin { op, width, rhs, .. }
            if bits == 32
                && (matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul)
                    || *op == BinOp::Shl && fits(rhs, 5)) =>
        {
            *width = 32;
        }
        _ => return,
    }
    *expr = std::mem::replace(&mut **lhs, Expr::number(0));
}

/// Whether the value of `expr` is known to have no more than `bits` bits.
fn fits(expr: &Expr, bits: u32) -> bool {
    match expr {
        Expr::Const(value, _) => *value <= semantics::mask(bits),
        Expr::Reg { width, .. } => u32::from(*width) <= bits,
        Expr::Load { width, signed, .. } => !signed && u32::from(*width) * 8 <= bits,
        Expr::Bin {
            op,
            width,
            lhs,
            rhs,
        } => {
            u32::from(*width) <= bits
                || match op {
                    BinOp::And => fits(lhs, bits) || fits(rhs, bits),
                    BinOp::Or | BinOp::Xor => fits(lhs, bits) && fits(rhs, bits),
                    BinOp::Shr => fits(lhs, bits),
                    _ => false,
                }
        }
        Expr::Select(select) => fits(&select.then, bits) && fits(&select.els, bits),
        Expr::SignExtend { .. } | Expr::Apply { .. } => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_ir::ir::Cond;

    /// Every operation on parts that fill their width or not, cut to 8, 16 and 32 bits.
    #[test]
    fn words_keep_the_values_of_what_was_cut_from_64_bits() {
        let values = [0, 1, 31, 32, 0x80, 0xffff, 0x8000_0000, 0xffff_ffff];
        let values = values
            .into_iter()
            .chain([1 << 32, u64::MAX, 0x1234_5678_9abc_def0]);
        let registers: Vec<[u64; 2]> = (values.clone())
            .flat_map(|first| values.clone().map(move |second| [first, second]))
            .collect();
        let cut =
            |expr, bits| Expr::unfolded(BinOp::And, expr, Expr::number(semantics::mask(bits)));
        let mut parts = Vec::new();
        for index in 0..2 {
            let whole = Expr::reg(index, 64);
            parts.extend([cut(whole.clone(), 5), cut(whole.clone(), 32), whole]);
        }
        parts.push(Expr::number(7));
        let mut changed = 0;
        for op in [
            BinOp::Add,
            BinOp::Sub,
            BinOp::Mul,
            BinOp::And,
            BinOp::Or,
            BinOp::Xor,
            BinOp::Shl,
            BinOp::Shr,
            BinOp::Sar,
            BinOp::DivU,
        ] {
            for left in &parts {
                for right in &parts {
                    let whole = Expr::unfolded(op, left.clone(), right.clone());
                    let chosen = Expr::select(
                        Cond::Ne,
                        64,
                        left.clone(),
                        right.clone(),
                        whole.clone(),
                        left.clone(),
                    );
                    for before in [whole, chosen] {
                        for bits in [8, 16, 32] {
                            let before = cut(before.clone(), bits);
                            let mut after = before.clone();
                            compute_words(&mut after);
                            changed += usize::from(before != after);
                            for held in &registers {
                                let read = |index| Some(held[index as usize]);
                                assert_eq!(
                                    semantics::evaluate(&before, &read),
                                    semantics::evaluate(&after, &read),
                                    "{before:?} {after:?} {held:x?}"
                                );
                            }
                        }
                    }
                }
            }
        }
        assert!(changed > 1000, "{changed}");
    }
}
