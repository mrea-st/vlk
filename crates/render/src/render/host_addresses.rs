//! The addresses a 32-bit target computes, as sums the host of the printed C computes: a
//! pointer there may have more bits, so the pointer in a sum stays whole and what is added
//! to it counts with its sign.

use rustc_hash::FxHashSet;
use vlk_analysis::ssa::ranges;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::visit::{children_mut, low_word, scaled};
use vlk_ir::ir::{BinOp, Expr, FunctionIr, Stmt, StmtKind};

use super::structure::node::{Node, for_each_mut};

#[cfg(test)]
mod tests;

/// What holds an address of the host: pointers, and what is computed from one and an
/// offset, known or not.
pub(super) struct Addresses<'a> {
    registers: FxHashSet<RegisterIndex>,
    stack: RegisterIndex,
    /// The names of the words in the frame an address is stored in.
    words: FxHashSet<&'a str>,
    /// What an address in the frame is the place of.
    slots: &'a dyn Fn(&Expr) -> Option<Slot<'a>>,
    /// Whether data of the image lies at an address.
    data: &'a dyn Fn(u64) -> bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Slot<'a> {
    Pointer,
    /// A local of 32 bits, by its name, that can be declared to hold an address.
    Word(&'a str),
}

impl<'a> Addresses<'a> {
    /// Those of `ir`, of which the registers `pointers` are some. `None` for a target with
    /// wider pointers, where every address has the bits of the host's.
    pub(super) fn of(
        ir: &FunctionIr,
        pointers: impl IntoIterator<Item = RegisterIndex>,
        slots: &'a dyn Fn(&Expr) -> Option<Slot<'a>>,
        data: &'a dyn Fn(u64) -> bool,
    ) -> Option<Self> {
        if vlk_arch::arch::pointer_bytes(ir.isa) != 4 {
            return None;
        }
        let stack = vlk_arch::arch::stack_pointer(ir.isa);
        let mut found = Self {
            registers: pointers.into_iter().chain([stack]).collect(),
            stack,
            words: FxHashSet::default(),
            slots,
            data,
        };
        loop {
            let known = (found.registers.len(), found.words.len());
            for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
                match &stmt.kind {
                    StmtKind::Assign { dest, value, .. } if found.address(value).is_some() => {
                        found.registers.insert(dest.index);
                    }
                    StmtKind::Store {
                        addr,
                        value,
                        width: 4,
                    } if let Some(Slot::Word(name)) = slots(addr)
                        && found.address(value).is_some() =>
                    {
                        found.words.insert(name);
                    }
                    _ => {}
                }
            }
            if (found.registers.len(), found.words.len()) == known {
                return Some(found);
            }
        }
    }

    pub(super) fn registers(&self) -> impl Iterator<Item = RegisterIndex> + '_ {
        self.registers.iter().copied()
    }

    pub(super) fn words(&self) -> impl Iterator<Item = &'a str> + '_ {
        self.words.iter().copied()
    }

    /// `value` as the host computes it, where it is an address.
    fn address(&self, value: &Expr) -> Option<Expr> {
        let value = word(value);
        match value {
            Expr::Reg { index, width } if *width >= 32 && self.registers.contains(index) => {
                Some(Expr::reg(*index, 64))
            }
            Expr::Load { addr, width: 4, .. } => match (self.slots)(addr)? {
                Slot::Word(name) if !self.words.contains(name) => None,
                _ => Some(value.clone()),
            },
            Expr::Const(..) if value.place().is_some_and(self.data) => Some(value.clone()),
            // An address rounded down.
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            } => match rhs.as_ref() {
                Expr::Const(mask, _) if rounds_down(*mask as u32) => Some(Expr::bin(
                    BinOp::And,
                    self.address(lhs)?,
                    Expr::number(*mask as i32 as u64),
                )),
                _ => None,
            },
            Expr::Bin {
                op: BinOp::Add | BinOp::Sub,
                ..
            } => self.sum(value),
            Expr::Select(select) => {
                self.address(&select.then)
                    .or_else(|| self.address(&select.els))?;
                let mut choice = value.clone();
                if let Some(choice) = choice.as_select_mut() {
                    self.widen(&mut choice.then);
                    self.widen(&mut choice.els);
                }
                Some(choice)
            }
            _ => None,
        }
    }

    fn sum(&self, value: &Expr) -> Option<Expr> {
        let mut parts = Vec::new();
        terms(value, false, &mut parts);
        let constant = |term: &Expr| matches!(term, Expr::Const(..));
        // A constant beside a pointer is a distance.
        let named = !parts
            .iter()
            .any(|(term, _)| !constant(term) && self.address(term).is_some());
        let mut base = None;
        let mut in_frame = false;
        let mut offset = 0i32;
        let mut rest = Vec::new();
        for (term, negative) in parts {
            if let Expr::Const(number, _) = term
                && !(named && !negative && self.address(term).is_some())
            {
                let number = *number as i32;
                offset = offset.wrapping_add(if negative {
                    number.wrapping_neg()
                } else {
                    number
                });
            } else if let Some(address) = self.address(term) {
                // The distance between two addresses, or no address at all.
                if negative || base.is_some() {
                    return None;
                }
                in_frame = matches!(address, Expr::Reg { index, .. } if index == self.stack);
                base = Some(address);
            } else {
                rest.push((signed(term), negative));
            }
        }
        let mut base = base?;
        // The place in the frame an index counts from.
        if in_frame && offset != 0 {
            base = Expr::bin(BinOp::Add, base, Expr::number(offset as u64));
            offset = 0;
        }
        let sum = rest.into_iter().fold(base, |sum, (term, negative)| {
            let op = if negative { BinOp::Sub } else { BinOp::Add };
            Expr::bin(op, sum, term)
        });
        Some(match offset {
            0 => sum,
            // Not folded: the end of an object is written by the object.
            offset => Expr::Bin {
                op: BinOp::Add,
                width: 64,
                lhs: Box::new(sum),
                rhs: Box::new(Expr::number(offset as u64)),
            },
        })
    }

    /// The addresses `expr` reads memory at.
    fn widen_loads(&self, expr: &mut Expr) {
        for child in children_mut(expr) {
            self.widen_loads(child);
        }
        if let Expr::Load { addr, .. } = expr {
            self.widen(addr);
        }
    }

    fn widen(&self, value: &mut Expr) {
        if let Some(address) = self.address(value) {
            *value = address;
        }
    }

    fn widen_statement(&self, stmt: &mut Stmt) {
        for operand in stmt.operands_mut() {
            self.widen_loads(operand);
        }
        match &mut stmt.kind {
            StmtKind::Assign { dest, value, .. } if self.registers.contains(&dest.index) => {
                self.widen(value);
            }
            StmtKind::Store { addr, value, .. } => {
                self.widen(addr);
                self.widen(value);
            }
            StmtKind::Call(call) => {
                for arg in call.args.iter_mut().flatten() {
                    self.widen(arg);
                }
            }
            StmtKind::Ret { value, .. } => self.widen(value),
            _ => {}
        }
    }

    /// `ir` with its addresses written for the host, as those in `nodes`, its structured
    /// code, are.
    pub(super) fn widened(&self, ir: &FunctionIr, nodes: &mut [Node]) -> FunctionIr {
        let mut ir = ir.clone();
        for stmt in ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
            self.widen_statement(stmt);
        }
        for_each_mut(nodes, &mut |node| match node {
            Node::Stmt(stmt) => self.widen_statement(stmt),
            node => {
                for operand in node.operands_mut() {
                    self.widen_loads(operand);
                }
            }
        });
        ir
    }
}

/// Whether `mask` clears low bits alone.
fn rounds_down(mask: u32) -> bool {
    mask != 0 && mask.leading_ones() + mask.trailing_zeros() == 32
}

/// `expr` without what sets its high bits alone.
fn word(expr: &Expr) -> &Expr {
    match low_word(expr) {
        Expr::SignExtend { value, width: 4 } => word(value),
        expr => expr,
    }
}

/// The terms of a sum of 32 bits, and which are subtracted.
fn terms<'e>(value: &'e Expr, negative: bool, out: &mut Vec<(&'e Expr, bool)>) {
    match word(value) {
        Expr::Bin {
            op: op @ (BinOp::Add | BinOp::Sub),
            lhs,
            rhs,
            ..
        } => {
            terms(lhs, negative, out);
            terms(rhs, negative != (*op == BinOp::Sub), out);
        }
        term => out.push((term, negative)),
    }
}

/// What is added to an address, with the sign its 32 bits have. An index is taken to be
/// one of an object, whose size the address space holds: it has the sign, and its product
/// with the size of an element does not wrap.
fn signed(term: &Expr) -> Expr {
    let (index, scale) = scaled(term);
    let index = word(index);
    let fits = ranges::of(index)
        .hi
        .checked_mul(scale)
        .is_some_and(|most| most <= i32::MAX as u64);
    let index = if fits {
        index.clone()
    } else {
        Expr::SignExtend {
            value: Box::new(index.clone()),
            width: 4,
        }
    };
    match (scale, term) {
        (1, _) => index,
        (_, Expr::Bin { op: BinOp::Shl, .. }) => Expr::bin(
            BinOp::Shl,
            index,
            Expr::number(scale.trailing_zeros().into()),
        ),
        _ => Expr::bin(BinOp::Mul, index, Expr::number(scale)),
    }
}
