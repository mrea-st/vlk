//! How the IR is written: every operation and comparison is given the width it computes
//! at, every constant where it comes from.

use super::{
    BinOp, Call, Cond, Expr, FunctionIr, MachineInstruction, RegRef, Select, Stmt, StmtKind, Trap,
    fallback_call_outputs, semantics, visit,
};
use vlk_types::types::{CallKind, Convention};

/// What the code says of a constant: whether it names a place in the image.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Origin {
    /// No address: an immediate of code that may lie anywhere, a mask, a count.
    Number,
    /// Formed from a relocation, the program counter, or a base register that holds one.
    Address,
    /// The first part of an address, which the code shifts or masks to put the others beside
    /// it.
    Part,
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

    /// The constant, unless it is known to be a number. Where its origin is unknown, what
    /// lies at the address decides, and a zero is a null pointer.
    #[must_use]
    pub fn place(&self) -> Option<u64> {
        match self {
            Expr::Const(_, Origin::Number) | Expr::Const(0, Origin::Unknown) => None,
            Expr::Const(value, _) => Some(*value),
            _ => None,
        }
    }

    /// Whether it is a constant that names a place in the image, so that what is added
    /// to it is a distance.
    #[must_use]
    pub fn is_address(&self) -> bool {
        matches!(self, Expr::Const(_, origin) if origin.is_place())
    }

    /// The bits of a constant, unless it names a place: those of an address are known only
    /// where the code runs.
    #[must_use]
    pub fn known_bits(&self) -> Option<u64> {
        match self {
            Expr::Const(value, _) if !self.is_address() => Some(*value),
            _ => None,
        }
    }

    #[must_use]
    pub fn literal(value: u64, origin: Origin) -> Self {
        Expr::Const(value, origin)
    }

    /// The `width` bytes at `addr`, zeros above them.
    #[must_use]
    pub fn load(addr: Expr, width: u8) -> Self {
        Expr::Load {
            addr: Box::new(addr),
            width,
            signed: false,
        }
    }

    /// `lhs op rhs` on the low `width` bits of each, zeros above them in the result.
    /// The result has the one form [`Expr::Bin`] states.
    #[must_use]
    pub fn op(op: BinOp, width: u8, lhs: Expr, rhs: Expr) -> Self {
        let bits = u32::from(width);
        let gone =
            |expr: &Expr| !crate::ir::visit::reads_memory(expr) && !crate::ir::visit::faults(expr);
        // As `or edx, -1` sets edx, whatever it holds.
        let every = semantics::mask(bits);
        if op == BinOp::Or && rhs.known_bits().is_some_and(|set| set & every == every) && gone(&lhs)
        {
            return Expr::number(every);
        }
        if bits < 64 {
            let extended = |value: Expr| Expr::SignExtend {
                value: Box::new(value),
                width: width / 8,
            };
            let high = |product| Expr::bin(BinOp::Shr, product, Expr::number(u64::from(bits)));
            match op {
                BinOp::Sar | BinOp::DivS | BinOp::ModS => {}
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::And | BinOp::Or | BinOp::Xor => {
                    return Expr::op(op, 64, lhs, rhs).low(width);
                }
                BinOp::Shl => return Expr::op(op, 64, lhs, rhs.low(width)).low(width),
                BinOp::Shr | BinOp::DivU | BinOp::ModU => {
                    return Expr::op(op, 64, lhs.low(width), rhs.low(width));
                }
                BinOp::MulHigh => {
                    return high(Expr::bin(BinOp::Mul, lhs.low(width), rhs.low(width)));
                }
                BinOp::MulHighS => {
                    return high(Expr::bin(BinOp::Mul, extended(lhs), extended(rhs))).low(width);
                }
            }
        }
        if let (Expr::Const(a, first), Expr::Const(b, second)) = (&lhs, &rhs)
            && let Some((value, origin)) =
                semantics::combined(op, (*a, *first), (*b, *second), bits)
        {
            return Expr::Const(value, origin);
        }
        match (op, &lhs, &rhs) {
            (
                BinOp::Shl
                | BinOp::Shr
                | BinOp::Sar
                | BinOp::Add
                | BinOp::Sub
                | BinOp::Or
                | BinOp::Xor,
                _,
                Expr::Const(0, _),
            )
            | (BinOp::Mul, _, Expr::Const(1, _))
                // What is told apart from a place at zero stays a use of that place.
                if !(rhs.is_address() && matches!(op, BinOp::Sub | BinOp::Xor)) =>
            {
                lhs.low(width)
            }
            (BinOp::Add | BinOp::Or | BinOp::Xor, Expr::Const(0, _), _) => rhs.low(width),
            // As `sbb rdx, rdx` starts, whatever rdx holds.
            (BinOp::Sub | BinOp::Xor, a, b) if a == b && gone(a) => Expr::number(0),
            (BinOp::And | BinOp::Or, a, b) if a == b => lhs.low(width),
            (BinOp::Mul, Expr::Const(0, _), other)
            | (BinOp::Mul | BinOp::And, other, Expr::Const(0, _))
                if gone(other) =>
            {
                Expr::number(0)
            }
            (
                BinOp::And,
                Expr::Bin {
                    op: BinOp::And,
                    rhs: inner,
                    ..
                },
                Expr::Const(0xffff_ffff, _),
            ) if matches!(inner.as_ref(), Expr::Const(0xffff_ffff, _)) => lhs,
            _ => Expr::Bin {
                op,
                width,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            },
        }
    }

    /// `then` where `cond` holds of the low `width` bits of `lhs` and `rhs`, else `els`.
    #[must_use]
    pub fn select(cond: Cond, width: u8, lhs: Expr, rhs: Expr, then: Expr, els: Expr) -> Self {
        Expr::Select(Box::new(Select {
            cond,
            width,
            lhs,
            rhs,
            then,
            els,
        }))
    }

    /// One where `cond` holds of the low `width` bits of `lhs` and `rhs`, else zero.
    #[must_use]
    pub fn holds(cond: Cond, width: u8, lhs: Expr, rhs: Expr) -> Self {
        Expr::select(cond, width, lhs, rhs, Expr::number(1), Expr::number(0))
    }

    /// The low `width` bits of the value, zeros above them.
    #[must_use]
    pub fn low(self, width: u8) -> Self {
        let bits = u32::from(width);
        if let Expr::Const(value, origin) = self
            && let Some((value, origin)) = semantics::low((value, origin), bits)
        {
            return Expr::Const(value, origin);
        }
        match self {
            Expr::Reg { width: read, .. } | Expr::Bin { width: read, .. } if read <= width => self,
            Expr::Load {
                width: read,
                signed: false,
                ..
            } if u32::from(read) * 8 <= bits => self,
            Expr::Bin {
                op: BinOp::And,
                ref rhs,
                ..
            } if rhs
                .known_bits()
                .is_some_and(|kept| kept <= semantics::mask(bits)) =>
            {
                self
            }
            _ if bits >= 64 => self,
            _ => Expr::Bin {
                op: BinOp::And,
                width: 64,
                lhs: Box::new(self),
                rhs: Box::new(Expr::number(semantics::mask(bits))),
            },
        }
    }
}

impl BinOp {
    /// Whether the operation reads its operands' sign at its width.
    #[must_use]
    pub fn reads_sign(self) -> bool {
        matches!(self, BinOp::Sar | BinOp::DivS | BinOp::ModS)
    }
}

impl FunctionIr {
    /// An operation that does not have the form [`Expr::Bin`] states.
    #[must_use]
    pub fn misformed(&self) -> Option<&Expr> {
        fn within(expr: &Expr) -> Option<&Expr> {
            if let Expr::Bin { op, width, .. } = expr
                && *width != 64
                && !(op.reads_sign() && (1..64).contains(width))
            {
                return Some(expr);
            }
            visit::children(expr).into_iter().find_map(within)
        }
        self.code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .flat_map(Stmt::operands)
            .find_map(within)
    }
}

impl Origin {
    /// `result`, which `op` makes of `value` from here and of `by`, and where it comes from.
    pub(super) fn computing(
        self,
        op: BinOp,
        value: u64,
        (by, other): (u64, Origin),
        result: u64,
    ) -> (u64, Origin) {
        let origin = match (op, self, other) {
            // What leaves a constant as it is leaves its origin.
            (_, one, Origin::Number) if result == value => one,
            (BinOp::Add | BinOp::And | BinOp::Or | BinOp::Xor, Origin::Number, one)
                if result == by =>
            {
                one
            }
            // The high half, which ARM code sets last, makes the address whole.
            (BinOp::Or, Origin::Part, Origin::Number) if by > 0xffff && by & 0xffff == 0 => {
                Origin::Address
            }
            (BinOp::Add | BinOp::Or, one, Origin::Number)
            | (BinOp::Add | BinOp::Or, Origin::Number, one)
            // Shifted up, the first part of an address makes room for the next.
            | (BinOp::Sub | BinOp::Shl, one, Origin::Number) => one,
            (BinOp::Add, one @ (Origin::Address | Origin::Part), Origin::Unknown)
            | (BinOp::Add, Origin::Unknown, one @ (Origin::Address | Origin::Part))
            | (BinOp::Sub, one @ (Origin::Address | Origin::Part), Origin::Unknown) => one,
            (BinOp::Add | BinOp::Or | BinOp::Sub, Origin::Unknown, Origin::Unknown) => {
                Origin::Unknown
            }
            (BinOp::And, one, Origin::Number | Origin::Unknown)
                if semantics::keeps_place(value, by) =>
             one,
            _ => Origin::Number,
        };
        (result, origin)
    }

    /// Whether a value from here names a place, wherever the code lies.
    #[must_use]
    pub fn is_place(self) -> bool {
        matches!(self, Origin::Address | Origin::Part)
    }

    /// The origin of a value that comes from here on one way and from `other` on another.
    #[must_use]
    pub fn either(self, other: Origin) -> Origin {
        if self == other { self } else { Origin::Unknown }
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
        StmtKind::Brif {
            cond,
            width,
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
        StmtKind::Ret {
            instruction: None,
            value,
        }
        .into()
    }

    #[must_use]
    pub fn trap() -> Self {
        StmtKind::Trap(Trap::Other).into()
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
            reads: None,
        }
        .into()
    }

    /// A call into software of a higher privilege, as `text` says it, of which the registers
    /// it uses are not known. It comes back on the stack it was made from.
    pub fn privileged(text: impl Into<String>, isa: vlk_base::target::Isa) -> Self {
        let sp = vlk_arch::arch::stack_pointer(isa);
        let registers = vlk_arch::arch::machine_registers();
        StmtKind::Unsupported {
            text: text.into(),
            writes: Some(registers.filter(|register| *register != sp).collect()),
            reads: None,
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
            closure: None,
            floats_named: false,
            outputs: Vec::new(),
            clobbers: None,
            via: None,
            pushed_args: 0,
            stack_depth: 0,
            argument_bytes: None,
            next: None,
            undecided: false,
            result_address_known: false,
            formatted: false,
            message: None,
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
