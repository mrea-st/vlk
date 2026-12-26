//! A variable whose readers never look above its low 8, 16 or 32 bits is declared that
//! wide, so C computes on it at that width without masks or casts.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;

use vlk_ir::ir::{BinOp, Expr, FunctionIr, Operation, Select, StmtKind};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Narrow {
    /// Every reader looks at no more than the low `bits`, so the variable
    /// may take either sign; `extended` when some reader extends them with
    /// zeros, as a variable of no sign does by itself.
    Read { bits: u32, extended: bool },
    /// Every value assigned fits in `bits`, and must extend with its sign or
    /// with zeros when a reader looks further.
    Held { bits: u32, signed: bool },
}

impl Narrow {
    pub fn bits(self) -> u32 {
        match self {
            Narrow::Read { bits, .. } => bits,
            Narrow::Held { bits, .. } => bits,
        }
    }
}

/// `narrow` are the registers never read wider than 32 bits; `pointers` hold
/// addresses, a sum with which prints whole.
pub fn narrow_variables(
    ir: &FunctionIr,
    ints: &FxHashSet<RegisterIndex>,
    narrow: &FxHashSet<RegisterIndex>,
    pointers: &FxHashSet<RegisterIndex>,
) -> FxHashMap<RegisterIndex, Narrow> {
    let held = crate::types::value_width::value_bits(ir);
    let sign_extended = crate::types::value_width::sign_extended(ir);
    let saved = saved_casts(ir, &held);
    let decide = |readers: &Readers| -> FxHashMap<RegisterIndex, Narrow> {
        ints.iter()
            .filter_map(|index| {
                // A narrow variable saves a cast where the body reads a narrow
                // part, and costs one where C would compute narrower than the reader.
                let bits = match readers.bits.get(index) {
                    None => Some(32),
                    Some(read) => [8, 16, 32].into_iter().find(|bits| read <= bits),
                }
                .or(narrow.contains(index).then_some(32));
                let fits = held
                    .get(index)
                    .and_then(|held| [8, 16, 32].into_iter().find(|bits| held <= bits));
                let read = bits.unwrap_or(64);
                let signed = sign_extended
                    .get(index)
                    .filter(|held| held.bits < read.min(fits.unwrap_or(64)) && read <= held.whole);
                let kind = if let Some(held) = signed {
                    Narrow::Held {
                        bits: held.bits,
                        signed: true,
                    }
                } else if let Some(bits) = bits {
                    Narrow::Read {
                        bits,
                        extended: readers.extended.contains(&(*index, bits)),
                    }
                } else {
                    let bits = fits?;
                    Narrow::Held {
                        bits,
                        signed: false,
                    }
                };
                let widened = readers.widened.get(index).copied().unwrap_or(0);
                let saved: usize = [8, 16, 32]
                    .into_iter()
                    .filter(|bits| *bits >= kind.bits())
                    .map(|bits| saved.get(&(*index, bits)).copied().unwrap_or(0))
                    .sum();
                if widened > 0 && widened >= saved {
                    return None;
                }
                Some((*index, kind))
            })
            .collect()
    };
    // Each round reads the assignments at the widths the last one gave
    // their destinations, which only grow, until they no longer change.
    let mut decided = decide(&Readers::default());
    for _ in 0..=ints.len() + 1 {
        let next = decide(&read_bits(ir, &decided, ints, pointers, &held));
        if next == decided {
            return decided;
        }
        decided = next;
    }
    FxHashMap::default()
}

fn saved_casts(
    ir: &FunctionIr,
    held: &FxHashMap<RegisterIndex, u32>,
) -> FxHashMap<(RegisterIndex, u32), usize> {
    fn reads(
        expr: &Expr,
        held: &FxHashMap<RegisterIndex, u32>,
        counts: &mut FxHashMap<(RegisterIndex, u32), usize>,
    ) {
        match expr {
            Expr::Reg { index, width }
                if *width < 64 && held.get(index).is_none_or(|bits| *bits > u32::from(*width)) =>
            {
                *counts.entry((*index, u32::from(*width))).or_insert(0) += 1;
            }
            Expr::SignExtend { value, width }
                if let Expr::Reg { index, width: 64 } = value.as_ref() =>
            {
                *counts.entry((*index, u32::from(*width) * 8)).or_insert(0) += 1;
            }
            _ => {
                for child in vlk_ir::ir::visit::children(expr) {
                    reads(child, held, counts);
                }
            }
        }
    }
    let mut counts = FxHashMap::default();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        if let StmtKind::Assign { dest, value, .. } = &stmt.kind {
            let bits = match value {
                Expr::Bin {
                    op: BinOp::And,
                    rhs,
                    ..
                } => match rhs.as_ref() {
                    Expr::Const(mask @ (0xff | 0xffff | 0xffff_ffff), _) => {
                        Some(64 - mask.leading_zeros())
                    }
                    _ => None,
                },
                Expr::Reg { width, .. } if *width < 64 => Some(u32::from(*width)),
                _ => None,
            };
            if let Some(bits) = bits {
                *counts.entry((dest.index, bits)).or_insert(0) += 1;
            }
        }
        for value in stmt.operands() {
            reads(value, held, &mut counts);
        }
    }
    counts
}

#[derive(Default)]
pub(crate) struct Readers {
    pub(crate) bits: FxHashMap<RegisterIndex, u32>,
    /// Readers that would compute at 64 bits, as C does only after a cast: arithmetic or a
    /// left shift whose result is read beyond 32 bits.
    pub(crate) widened: FxHashMap<RegisterIndex, usize>,
    pub(crate) extended: FxHashSet<(RegisterIndex, u32)>,
}

pub(crate) fn read_bits(
    ir: &FunctionIr,
    narrow: &FxHashMap<RegisterIndex, Narrow>,
    ints: &FxHashSet<RegisterIndex>,
    pointers: &FxHashSet<RegisterIndex>,
    held: &FxHashMap<RegisterIndex, u32>,
) -> Readers {
    let mut reads = Reads {
        readers: Readers::default(),
        ints,
        pointers,
        held,
        narrow_params: ir
            .declaration
            .params
            .iter()
            .filter(|param| param.ty.integer().is_some_and(|(bits, _)| bits <= 32))
            .map(|param| param.index)
            .collect(),
    };
    let returned = match ir.declaration.ret_type {
        vlk_types::types::CType::Void => 0,
        ref ty => ty.integer().map_or(64, |(bits, _)| bits),
    };
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        match &stmt.kind {
            StmtKind::Assign { dest, value, .. } => {
                let bits = if let Some(narrow) = narrow.get(&dest.index) {
                    narrow.bits()
                } else {
                    ir.declaration
                        .params
                        .iter()
                        .find(|param| param.index == dest.index)
                        .and_then(|param| param.ty.integer())
                        .map_or(64, |(bits, _)| bits)
                };
                reads.read_expression(value, bits);
            }
            // A choice stored in place is printed as a compare-and-exchange,
            // which reads its values whole.
            StmtKind::Store {
                addr,
                value: value @ Expr::Select(_),
                ..
            } => {
                reads.read_expression(addr, 64);
                reads.read_expression(value, 64);
            }
            StmtKind::Store {
                addr, value, width, ..
            } => {
                reads.read_expression(addr, 64);
                reads.read_expression(value, u32::from(*width) * 8);
            }
            StmtKind::Brif {
                width, lhs, rhs, ..
            } => reads.compared(u32::from(*width), lhs, rhs),
            StmtKind::Switch { width, index, .. } => {
                reads.compared(u32::from(*width), index, &Expr::number(0))
            }
            StmtKind::Ret { value, .. } => match value {
                Expr::Apply {
                    op: Operation::Results,
                    args,
                } => {
                    for (at, arg) in args.iter().enumerate() {
                        reads.read_expression(arg, if at == 0 { returned } else { 64 });
                    }
                }
                _ => reads.read_expression(value, returned),
            },
            _ => {
                for value in stmt.operands() {
                    reads.read_expression(value, 64);
                }
            }
        }
    }
    reads.readers
}

struct Reads<'a> {
    readers: Readers,
    ints: &'a FxHashSet<RegisterIndex>,
    pointers: &'a FxHashSet<RegisterIndex>,
    held: &'a FxHashMap<RegisterIndex, u32>,
    narrow_params: FxHashSet<RegisterIndex>,
}

impl Reads<'_> {
    fn note(&mut self, index: RegisterIndex, bits: u32) {
        let entry = self.readers.bits.entry(index).or_insert(0);
        *entry = (*entry).max(bits);
    }

    /// Counts a reader C computes at its operands' type when `other` gives no wider type;
    /// a register read narrower is cast whatever its type.
    fn widens(&mut self, expr: &Expr, other: Option<&Expr>, bits: u32) {
        fn register(expr: &Expr) -> Option<RegisterIndex> {
            match expr {
                Expr::Reg { index, width: 64 } => Some(*index),
                Expr::Bin {
                    op: BinOp::And | BinOp::Shr,
                    lhs,
                    rhs,
                    ..
                } if matches!(rhs.as_ref(), Expr::Const(..)) => register(lhs),
                _ => None,
            }
        }
        let Some(index) = register(expr) else {
            return;
        };
        let narrow_other = match other {
            None => true,
            // A sum with an address is as wide as a pointer.
            Some(Expr::Const(_, origin)) => !origin.is_place(),
            Some(Expr::Reg { index, .. }) => {
                self.ints.contains(index) || self.narrow_params.contains(index)
            }
            Some(_) => false,
        };
        if bits > 32 && narrow_other {
            *self.readers.widened.entry(index).or_insert(0) += 1;
        }
    }

    /// The operands of a comparison at its width. A narrow
    /// variable compared whole with a narrow parameter, which may differ in
    /// sign, is compared through a cast.
    fn compared(&mut self, bits: u32, lhs: &Expr, rhs: &Expr) {
        for (side, other) in [(lhs, rhs), (rhs, lhs)] {
            if matches!(other, Expr::Reg { index, .. } if self.narrow_params.contains(index)) {
                self.widens(side, Some(other), bits);
            }
        }
        self.read_expression(lhs, bits);
        self.read_expression(rhs, bits);
    }

    fn read_expression(&mut self, expr: &Expr, bits: u32) {
        let bits = bits.min(64);
        match expr {
            Expr::Reg { index, width } => self.note(*index, bits.min(u32::from(*width))),
            Expr::Const(..) => {}
            Expr::Load { addr, .. } => self.read_expression(addr, 64),
            Expr::SignExtend { value, width } => self.read_expression(value, u32::from(*width) * 8),
            Expr::Select(select) => {
                let Select {
                    width,
                    lhs,
                    rhs,
                    then,
                    els,
                    ..
                } = &**select;
                self.compared(u32::from(*width), lhs, rhs);
                self.read_expression(then, bits);
                self.read_expression(els, bits);
            }
            Expr::Apply { op, args } => {
                let bits = match op {
                    Operation::CountLeadingZeros(bits)
                    | Operation::CountTrailingZeros(bits)
                    | Operation::PopCount(bits) => {
                        if *bits == 64 {
                            64
                        } else {
                            32
                        }
                    }
                    Operation::ReverseBits(bits) => u32::from(*bits),
                    _ => 64,
                };
                for arg in args {
                    self.read_expression(arg, bits);
                }
            }
            Expr::Bin {
                op,
                width,
                lhs,
                rhs,
                ..
            } => match op {
                BinOp::And
                    if let Some(mask) = rhs.known_bits()
                        && mask != 0 =>
                {
                    let kept = 64 - mask.leading_zeros();
                    if bits > kept
                        && let Expr::Reg { index, .. } = lhs.as_ref()
                    {
                        self.readers.extended.insert((*index, kept));
                    }
                    self.read_expression(lhs, bits.min(kept));
                }
                // A sum through a pointer or a frame address is printed as
                // an index or an offset, whole.
                BinOp::Add | BinOp::Sub if bits < 64 && self.contains_pointer_term(expr) => {
                    self.read_expression(lhs, 64);
                    self.read_expression(rhs, 64);
                }
                BinOp::Sub if matches!(lhs.as_ref(), Expr::Const(0, _)) => {
                    self.widens(rhs, None, bits);
                    self.read_expression(rhs, bits);
                }
                BinOp::Xor if matches!(rhs.as_ref(), Expr::Const(u64::MAX, _)) => {
                    self.widens(lhs, None, bits);
                    self.read_expression(lhs, bits);
                }
                BinOp::Add | BinOp::Sub | BinOp::Mul => {
                    if vlk_ir::ir::semantics::value_width_in(expr, self.held) > 31 {
                        self.widens(lhs, Some(rhs), bits);
                        self.widens(rhs, Some(lhs), bits);
                    }
                    self.read_expression(lhs, bits);
                    self.read_expression(rhs, bits);
                }
                BinOp::And | BinOp::Or | BinOp::Xor => {
                    self.read_expression(lhs, bits);
                    self.read_expression(rhs, bits);
                }
                BinOp::Shl => {
                    if vlk_ir::ir::semantics::value_width_in(expr, self.held) > 31 {
                        self.widens(lhs, None, bits);
                    }
                    let kept = match rhs.as_ref() {
                        Expr::Const(amount, _) if *amount < 64 => {
                            bits.saturating_sub(*amount as u32)
                        }
                        _ => bits,
                    };
                    self.read_expression(lhs, kept);
                    self.read_expression(rhs, 64);
                }
                BinOp::Shr => {
                    let needed = match rhs.as_ref() {
                        Expr::Const(amount, _) => bits.saturating_add((*amount).min(64) as u32),
                        _ => 64,
                    };
                    self.read_expression(lhs, needed);
                    self.read_expression(rhs, 64);
                }
                BinOp::Sar => {
                    self.read_expression(lhs, u32::from(*width));
                    self.read_expression(rhs, 64);
                }
                BinOp::DivS | BinOp::ModS => {
                    let width = u32::from(*width);
                    self.read_expression(lhs, width);
                    self.read_expression(rhs, width);
                }
                BinOp::DivU | BinOp::ModU | BinOp::MulHigh | BinOp::MulHighS => {
                    self.read_expression(lhs, 64);
                    self.read_expression(rhs, 64);
                }
            },
        }
    }

    fn contains_pointer_term(&self, expr: &Expr) -> bool {
        let mut terms = Vec::new();
        vlk_ir::ir::visit::sum_terms(expr, false, &mut terms);
        terms.iter().any(|(term, _)| match term {
            Expr::Reg { index, .. } => self.pointers.contains(index),
            Expr::Load { width: 8, .. } => true,
            _ => false,
        })
    }
}

/// The registers and variables that `ir` reads at no more than 32 bits.
pub fn registers_read_narrow(ir: &FunctionIr) -> rustc_hash::FxHashSet<RegisterIndex> {
    let mut wide: rustc_hash::FxHashSet<RegisterIndex> = rustc_hash::FxHashSet::default();
    let mut seen: rustc_hash::FxHashSet<RegisterIndex> = rustc_hash::FxHashSet::default();
    for block in &ir.code.blocks {
        for stmt in &block.stmts {
            for operand in stmt.operands() {
                collect_register_read_widths(operand, &mut seen, &mut wide);
            }
        }
    }
    // The x86 segment bases and xmm halves have no 32-bit names to take.
    let named = |index: &RegisterIndex| {
        ir.isa != vlk_base::target::Isa::X86_64 || !(16..vlk_ir::ir::TEMP_BASE).contains(index)
    };
    seen.into_iter()
        .filter(|index| !wide.contains(index) && named(index))
        .collect()
}

pub(crate) fn collect_register_read_widths(
    expr: &Expr,
    seen: &mut rustc_hash::FxHashSet<RegisterIndex>,
    wide: &mut rustc_hash::FxHashSet<RegisterIndex>,
) {
    match expr {
        Expr::Reg { index, width } => {
            seen.insert(*index);
            if u32::from(*width) > 32 {
                wide.insert(*index);
            }
        }
        // A read masked to 32 bits or fewer observes only the low 32 bits.
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if rhs.known_bits().is_some_and(|mask| mask <= 0xffff_ffff)
            && let Expr::Reg { index, .. } = lhs.as_ref() =>
        {
            seen.insert(*index);
        }
        _ => {
            for child in vlk_ir::ir::visit::children(expr) {
                collect_register_read_widths(child, seen, wide);
            }
        }
    }
}

#[cfg(test)]
mod tests;
