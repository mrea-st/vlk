//! How the IR is written: every operation and comparison is given the width it computes
//! at, every constant where it comes from.

use super::{
    BinOp, Call, Cond, Expr, MachineInstruction, RegRef, Stmt, StmtKind, fallback_call_outputs,
    semantics,
};
use vlk_types::types::{CallKind, Convention};

/// What the code says of a constant: whether it names a place in the image.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Origin {
    /// No address: an immediate of code that may lie anywhere, a mask, a count.
    Number,
    /// Formed from a relocation, the program counter, or a base register that holds one.
    Address,
    /// An immediate of code at a fixed address, where either is written the same.
    Unknown,
}

impl Expr {
    /// A constant that is a number.
    #[must_use]
    pub fn number(value: u64) -> Self {
        Expr::literal(value, Origin::Number)
    }

    /// A constant that names a place in the image.
    #[must_use]
    pub fn address(value: u64) -> Self {
        Expr::literal(value, Origin::Address)
    }

    #[must_use]
    pub fn literal(value: u64, _origin: Origin) -> Self {
        Expr::Const(value)
    }

    /// `lhs op rhs` on the low `width` bits of each, the result cut to them and zeros
    /// above it.
    #[must_use]
    pub fn op(op: BinOp, width: u8, lhs: Expr, rhs: Expr) -> Self {
        let bits = u32::from(width);
        let cut = |expr: Expr| Expr::bin(BinOp::And, expr, Expr::Const(semantics::mask(bits)));
        let (lhs, rhs) = match op {
            BinOp::Sar | BinOp::DivS | BinOp::ModS => at_width(lhs, rhs, bits),
            BinOp::Shr | BinOp::DivU | BinOp::ModU | BinOp::MulHigh | BinOp::MulHighS => {
                (narrowed(lhs, bits), narrowed(rhs, bits))
            }
            BinOp::Shl => (lhs, narrowed(rhs, bits)),
            _ => (lhs, rhs),
        };
        if bits < 64 {
            match op {
                BinOp::MulHigh => {
                    let product = Expr::bin(BinOp::Mul, lhs, rhs);
                    return Expr::bin(BinOp::Shr, product, Expr::Const(u64::from(bits)));
                }
                BinOp::MulHighS => {
                    let extended = |expr| Expr::SignExtend {
                        value: Box::new(expr),
                        width: width / 8,
                    };
                    let product = Expr::bin(BinOp::Mul, extended(lhs), extended(rhs));
                    let high = Expr::bin(BinOp::Shr, product, Expr::Const(u64::from(bits)));
                    return cut(high);
                }
                _ => {}
            }
        }
        let fits = |expr: &Expr| match expr {
            Expr::Const(value) => value & !semantics::mask(bits) == 0,
            Expr::Reg { .. } | Expr::Load { .. } => semantics::width(expr) <= bits,
            _ => false,
        };
        let within = bits >= 64
            || match op {
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Shl => false,
                BinOp::And => fits(&lhs) || fits(&rhs),
                BinOp::Or | BinOp::Xor => fits(&lhs) && fits(&rhs),
                _ => true,
            };
        if let (Expr::Const(a), Expr::Const(b)) = (&lhs, &rhs)
            && let Some(value) = semantics::scalar(op, *a, *b, bits)
        {
            return Expr::Const(value & semantics::mask(bits));
        }
        let value = Expr::bin(op, lhs, rhs);
        if within { value } else { cut(value) }
    }

    /// `then` where `cond` holds of the low `width` bits of `lhs` and `rhs`, else `els`.
    #[must_use]
    pub fn select(cond: Cond, width: u8, lhs: Expr, rhs: Expr, then: Expr, els: Expr) -> Self {
        let (lhs, rhs) = at_width(lhs, rhs, u32::from(width));
        Expr::Select {
            cond,
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
            then: Box::new(then),
            els: Box::new(els),
        }
    }

    /// One where `cond` holds of the low `width` bits of `lhs` and `rhs`, else zero.
    #[must_use]
    pub fn holds(cond: Cond, width: u8, lhs: Expr, rhs: Expr) -> Self {
        Expr::select(cond, width, lhs, rhs, Expr::Const(1), Expr::Const(0))
    }

    /// The low `width` bits of the value, zeros above them.
    #[must_use]
    pub fn low(self, width: u8) -> Self {
        narrowed(self, u32::from(width))
    }
}

/// `expr` with zeros above its low `bits`.
fn narrowed(expr: Expr, bits: u32) -> Expr {
    match expr {
        Expr::Const(value) => Expr::Const(value & semantics::mask(bits)),
        _ if semantics::width(&expr) <= bits && !matches!(expr, Expr::Bin { .. }) => expr,
        _ if bits >= 64 => expr,
        _ => Expr::bin(BinOp::And, expr, Expr::Const(semantics::mask(bits))),
    }
}

/// `lhs` and `rhs` so that an operation on them computes at `bits`.
fn at_width(lhs: Expr, rhs: Expr, bits: u32) -> (Expr, Expr) {
    let (lhs, rhs) = (narrowed(lhs, bits), narrowed(rhs, bits));
    if semantics::operand_width(&lhs, &rhs) == bits {
        return (lhs, rhs);
    }
    let whole = |expr: Expr| {
        if bits >= 64 {
            Expr::SignExtend {
                value: Box::new(expr),
                width: 8,
            }
        } else {
            Expr::Bin {
                op: BinOp::And,
                lhs: Box::new(expr),
                rhs: Box::new(Expr::Const(semantics::mask(bits))),
            }
        }
    };
    if matches!(lhs, Expr::Const(_)) {
        (lhs, whole(rhs))
    } else {
        (whole(lhs), rhs)
    }
}

impl Stmt {
    #[must_use]
    pub fn assign(dest: RegRef, value: Expr) -> Self {
        StmtKind::Assign { dest, value }.into()
    }

    /// The low `width` bytes of `value` written at `addr`.
    #[must_use]
    pub fn store(addr: Expr, value: Expr, width: u8) -> Self {
        StmtKind::Store { addr, value, width }.into()
    }

    /// A branch to `target` where `cond` holds of the low `width` bits of `lhs` and
    /// `rhs`.
    #[must_use]
    pub fn branch_if(cond: Cond, width: u8, lhs: Expr, rhs: Expr, target: u64) -> Self {
        let (lhs, rhs) = at_width(lhs, rhs, u32::from(width));
        StmtKind::Brif {
            cond,
            lhs,
            rhs,
            target,
        }
        .into()
    }

    #[must_use]
    pub fn branch(target: u64) -> Self {
        StmtKind::Br { target }.into()
    }

    /// A branch to `target` on flags the code before it does not decide.
    #[must_use]
    pub fn branch_on_flags(cond: Cond, target: u64) -> Self {
        StmtKind::BrifFlags { cond, target }.into()
    }

    #[must_use]
    pub fn jump(target: Expr) -> Self {
        StmtKind::BrIndirect { target }.into()
    }

    #[must_use]
    pub fn ret(value: Expr) -> Self {
        StmtKind::Ret { value }.into()
    }

    #[must_use]
    pub fn trap() -> Self {
        StmtKind::Trap.into()
    }

    #[must_use]
    pub fn machine(
        instruction: MachineInstruction,
        inputs: Vec<Expr>,
        outputs: Vec<RegRef>,
    ) -> Self {
        StmtKind::Machine {
            instruction,
            inputs,
            outputs,
        }
        .into()
    }

    pub fn unsupported(text: impl Into<String>) -> Self {
        StmtKind::Unsupported {
            text: text.into(),
            writes: None,
        }
        .into()
    }
}

impl Call {
    /// A call of which only the convention is known: it reads every argument register
    /// and leaves nothing in a result register anyone is known to read.
    #[must_use]
    pub fn new(kind: CallKind, convention: Convention) -> Self {
        Self {
            kind,
            target: None,
            through: None,
            convention,
            args: None,
            floats_named: false,
            outputs: Vec::new(),
            clobbers: None,
            via: None,
            pushed_args: 0,
            stack_depth: 0,
            argument_bytes: None,
            undecided: false,
        }
    }

    /// A call of the function at `target`.
    #[must_use]
    pub fn to(target: u64, convention: Convention) -> Self {
        Self {
            target: Some(target),
            ..Self::new(CallKind::Invoke, convention)
        }
    }

    /// A call of the function whose address `through` computes.
    #[must_use]
    pub fn through(through: Expr, convention: Convention) -> Self {
        Self {
            through: Some(through),
            ..Self::new(CallKind::Invoke, convention)
        }
    }

    #[must_use]
    pub fn system(convention: Convention) -> Self {
        Self::new(CallKind::Syscall, convention)
    }

    #[must_use]
    pub fn of_kind(mut self, kind: CallKind) -> Self {
        self.kind = kind;
        self
    }

    /// The arguments, all of them.
    #[must_use]
    pub fn with_args(mut self, args: Vec<Expr>) -> Self {
        self.args = Some(args);
        self
    }

    /// The result registers the convention names, each as wide as the machine's.
    #[must_use]
    pub fn with_results(mut self, isa: vlk_base::target::Isa) -> Self {
        self.outputs = fallback_call_outputs(self.convention, isa, self.clobbers);
        self
    }
}

#[cfg(test)]
mod tests;
