//! The IR computes on 64-bit values; C computes at the type of its operands, extends a
//! narrower value as its type says, and wraps at its width. The printer compares the
//! two to decide where a cast or a mask is needed.

use std::cmp::Ordering;
use std::sync::Arc;

use crate::render::expr::Ctx;
use vlk_analysis::types::value_width::sign_bits;
use vlk_ir::ir::Expr;
use vlk_ir::ir::semantics::value_width_in;
use vlk_types::types::{CType, Precision, type_of};

/// The agreement of a value equal to the IR's in every bit.
pub(crate) const ALL: u32 = 128;

/// An integer type as C computes with it: never narrower than `int`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Int {
    pub(crate) bits: u32,
    pub(crate) signed: bool,
}

impl Int {
    pub(crate) const INT: Int = Int {
        bits: 32,
        signed: true,
    };
    pub(crate) const U32: Int = Int {
        bits: 32,
        signed: false,
    };
    pub(crate) const U64: Int = Int {
        bits: 64,
        signed: false,
    };

    pub(crate) fn promoted(bits: u32, signed: bool) -> Int {
        if bits < 32 {
            Int::INT
        } else {
            Int {
                bits: bits.min(64),
                signed,
            }
        }
    }

    pub(crate) fn common(self, other: Int) -> Int {
        match self.bits.cmp(&other.bits) {
            Ordering::Greater => self,
            Ordering::Less => other,
            Ordering::Equal => Int {
                bits: self.bits,
                signed: self.signed && other.signed,
            },
        }
    }

    pub fn literal(value: u64) -> Int {
        match value {
            0..=0x7fff_ffff => Int::INT,
            0x8000_0000..=0xffff_ffff => Int::U32,
            0x1_0000_0000..=0x7fff_ffff_ffff_ffff => Int {
                bits: 64,
                signed: true,
            },
            _ => Int::U64,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Printed {
    pub(crate) text: String,
    pub(crate) kind: ValueKind,
    pub(crate) ty: Int,
    /// How many low bits of the printed value agree with the IR's value
    /// when both are extended without bound, the printed one as its type
    /// extends and the IR's with zeros; `ALL` when they are equal.
    pub(crate) exact: u32,
    pub(crate) precedence: u8,
    pub(crate) range: Range,
    pub(crate) form: Form,
}

/// What the text is made of, where its reader may write it otherwise.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Form {
    Plain,
    /// A literal that is not negative.
    Number,
    /// A literal of a negative number.
    Negative,
    /// The address of data or of a local.
    Address,
    /// The memory at an address, given as the operand of a cast to a pointer.
    Memory(String),
    /// A cast of an integer to `bits` bits.
    Cast {
        bits: u32,
        operand: Arc<Printed>,
    },
    Binary {
        operator: &'static str,
        sides: Arc<(Printed, Printed)>,
    },
    /// A pointer converted to another or to an integer as wide, which keeps its bits:
    /// converted once more, it is converted from the start.
    Converted(Arc<Printed>),
    /// The bits of the float.
    Bits(Arc<Printed>),
}

/// The C type of a printed expression: an integer's is its `ty`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum ValueKind {
    Integer,
    /// What it points to, unless that is not known.
    Pointer(Option<CType>),
    Float(Precision),
    /// A value C computes neither integers nor addresses with, as a `long double`.
    Opaque,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Range {
    Any,
    /// From zero below `2^n`.
    Unsigned(u32),
    /// From `-2^(n-1)` below `2^(n-1)`.
    Signed(u32),
}

impl Printed {
    pub(crate) fn new(text: String, ty: Int, exact: u32, precedence: u8) -> Printed {
        Printed {
            text,
            kind: ValueKind::Integer,
            ty,
            exact,
            precedence,
            range: Range::Any,
            form: Form::Plain,
        }
    }

    /// `lhs operator rhs`, for an operator of binding strength `strength`.
    pub(crate) fn binary(
        operator: &'static str,
        (lhs, rhs): (Printed, Printed),
        ty: Int,
        exact: u32,
        strength: u8,
    ) -> Printed {
        Printed {
            form: Form::Binary {
                operator,
                sides: Arc::new((lhs.clone(), rhs.clone())),
            },
            ..Printed::new(
                format!(
                    "{} {operator} {}",
                    lhs.within(strength, false).text,
                    rhs.within(strength, true).text
                ),
                ty,
                exact,
                strength,
            )
        }
    }

    /// `pointer operator offset`, itself a pointer.
    pub(crate) fn moved(
        operator: &'static str,
        sides: (Printed, Printed),
        target: Option<CType>,
    ) -> Printed {
        Printed {
            kind: ValueKind::Pointer(target),
            ..Printed::binary(operator, sides, Int::U64, ALL, 10)
        }
    }

    pub(crate) fn ranging(self, range: Range) -> Printed {
        Printed { range, ..self }
    }

    /// The fewest bits the value fits in without a sign, ALL when unknown.
    pub(crate) fn unsigned_bits(&self) -> u32 {
        let own = match self.range {
            Range::Unsigned(bits) => bits,
            _ => ALL,
        };
        if self.ty.signed {
            own
        } else {
            own.min(self.ty.bits)
        }
    }

    /// The fewest bits the value fits in with a sign, ALL when unknown.
    pub(crate) fn signed_bits(&self) -> u32 {
        let own = match self.range {
            Range::Signed(bits) => bits,
            Range::Unsigned(bits) => bits + 1,
            Range::Any => ALL,
        };
        if self.ty.signed {
            own.min(self.ty.bits)
        } else {
            own
        }
    }

    /// The value of a cast or a call to the integer type of `bits` bits, where the IR
    /// holds the same bits with zeros above them and C extends a signed one with its sign.
    pub(crate) fn typed(text: String, bits: u8, signed: bool, precedence: u8) -> Printed {
        let bits = u32::from(bits);
        let exact = if signed && bits < 64 { bits } else { ALL };
        Printed::new(text, Int::promoted(bits, signed), exact, precedence).ranging(if signed {
            Range::Signed(bits)
        } else {
            Range::Unsigned(bits)
        })
    }

    /// An unsigned 64-bit word.
    pub(crate) fn word(text: String) -> Printed {
        Printed::new(text, Int::U64, ALL, 13)
    }

    pub(crate) fn opaque(text: String, precedence: u8) -> Printed {
        Printed {
            kind: ValueKind::Opaque,
            ..Printed::new(text, Int::U64, ALL, precedence)
        }
    }

    pub(crate) fn float(text: String, precision: Precision, precedence: u8) -> Printed {
        Printed {
            kind: ValueKind::Float(precision),
            ..Printed::new(text, Int::U64, ALL, precedence)
        }
    }

    pub(crate) fn pointer(text: String, precedence: u8, target: Option<CType>) -> Printed {
        Printed {
            kind: ValueKind::Pointer(target),
            ..Printed::new(text, Int::U64, ALL, precedence)
        }
    }

    pub(crate) fn is_literal(&self) -> bool {
        matches!(self.form, Form::Number | Form::Negative)
    }

    /// Whether the value is the same wherever the function computes it.
    pub(crate) fn is_constant(&self) -> bool {
        self.is_literal() || matches!(self.form, Form::Address)
    }

    pub(crate) fn is_pointer(&self) -> bool {
        matches!(self.kind, ValueKind::Pointer(_))
    }

    /// The bits of a pointer or a float as an integer, which C computes with
    /// without scaling by an element's size or converting to a number.
    pub(crate) fn address_integer(self) -> Printed {
        if let ValueKind::Float(precision) = self.kind {
            crate::render::expr::float_bits(self, precision)
        } else if self.is_pointer() {
            let exact = self.exact;
            let pointer = self.unconverted();
            Printed {
                form: Form::Converted(Arc::new(pointer.clone())),
                ..Printed::new(
                    format!("(uintptr_t){}", pointer.within(12, false).text),
                    Int::U64,
                    exact,
                    12,
                )
            }
        } else {
            self
        }
    }

    /// The pointer that conversions which keep its bits made the value from, or the value.
    pub(crate) fn unconverted(self) -> Printed {
        match self.form {
            Form::Converted(pointer) => pointer.as_ref().clone(),
            _ => self,
        }
    }

    /// The value where C takes a pointer to `target`: only pointers convert without a cast.
    pub(crate) fn converted_to(self, target: &CType) -> Printed {
        let untyped = target.unqualified() == CType::Void;
        let taken = |pointer: &Printed| match &pointer.kind {
            ValueKind::Pointer(Some(source)) => source.points_as(target),
            ValueKind::Pointer(None) => untyped,
            _ => false,
        };
        match &self.kind {
            ValueKind::Pointer(_) if untyped && taken(&self.clone().unconverted()) => {
                self.unconverted()
            }
            ValueKind::Pointer(_) if taken(&self) => self,
            ValueKind::Pointer(_) => self.pointing(target),
            _ => self
                .address_integer()
                .assigned(64)
                .address_sized()
                .pointing(target),
        }
    }

    /// The operand of a cast to a pointer. C converts between pointers and integers as
    /// wide as them, and the code may be compiled where pointers are wider than the
    /// target's, so an integer narrower than 64 bits converts through `uintptr_t`, which
    /// extends it as its type says.
    pub(crate) fn address_sized(self) -> Printed {
        if self.kind == ValueKind::Integer && self.ty.bits < 64 {
            Printed::new(
                format!("(uintptr_t){}", self.within(12, false).text),
                Int::U64,
                self.exact,
                12,
            )
        } else {
            self
        }
    }

    /// The value cast to a pointer to `target`.
    pub(crate) fn pointing(self, target: &CType) -> Printed {
        let converted = matches!(self.form, Form::Converted(_));
        let operand = self.unconverted();
        if converted
            && let ValueKind::Pointer(Some(source)) = &operand.kind
            && source.unqualified() == target.unqualified()
            && source.points_as(target)
        {
            return operand;
        }
        let text = format!(
            "({}){}",
            CType::pointer_to(target.clone()),
            operand.within(12, false).text
        );
        let form = if operand.is_pointer() {
            Form::Converted(Arc::new(operand))
        } else {
            Form::Plain
        };
        Printed {
            form,
            ..Printed::pointer(text, 12, Some(target.clone()))
        }
    }

    pub(crate) fn within(&self, parent: u8, right: bool) -> Printed {
        let binds = (self.precedence > parent || (self.precedence == parent && !right))
            && !(parent == 9 && self.precedence == 10)
            && !(matches!(parent, 4..=8) && matches!(self.precedence, 7 | 8));
        if parent == 12
            && let Some(object) = crate::render::naming::object(&self.text)
        {
            Printed {
                text: format!("&{object}"),
                precedence: 12,
                ..self.clone()
            }
        } else if binds {
            self.clone()
        } else {
            Printed {
                text: format!("({})", self.text),
                precedence: 13,
                ..self.clone()
            }
        }
    }

    /// The value cast to the `bits`-bit type of the given sign, which then
    /// agrees with the IR's in `exact` bits.
    pub(crate) fn cast(self, bits: u32, signed: bool, exact: u32) -> Printed {
        if matches!(self.form, Form::Cast { bits: cast, .. } if cast >= bits) {
            return self.without_casts(bits).cast(bits, signed, exact);
        }
        if self.kind == ValueKind::Integer
            && self.ty == Int::promoted(bits, signed)
            && (bits >= 32
                || if signed {
                    self.signed_bits() <= bits
                } else {
                    self.unsigned_bits() <= bits
                })
        {
            return Printed { exact, ..self };
        }
        // C converts a pointer only to an integer as wide as it.
        let operand = if bits < 64 || matches!(self.kind, ValueKind::Float(_)) {
            self.address_integer()
        } else {
            self.unconverted()
        };
        let mut printed = Printed::new(
            format!(
                "({}){}",
                type_of((bits / 8) as u8, signed),
                operand.within(12, false).text
            ),
            Int::promoted(bits, signed),
            exact,
            12,
        )
        .ranging(if signed {
            Range::Signed(bits)
        } else {
            Range::Unsigned(bits)
        });
        if !operand.is_pointer() {
            printed.form = Form::Cast {
                bits,
                operand: Arc::new(operand),
            };
        }
        printed
    }

    /// The bits the value fits in with a sign, as far as its type and range tell.
    pub(crate) fn with_sign_bits(&self) -> u32 {
        self.signed_bits()
            .min(self.unsigned_bits().saturating_add(1))
    }

    /// The value converted to the unsigned type of `bits` bits, a literal by
    /// its suffix.
    pub(crate) fn unsigned(self, bits: u32) -> Printed {
        if !matches!(self.form, Form::Number) {
            let ty = Int {
                bits,
                signed: false,
            };
            let exact = converted(&self, ty);
            return self.cast(bits, false, exact);
        }
        let digits = self.text.trim_end_matches(['U', 'L']);
        Printed {
            text: format!("{digits}{}", if bits == 64 { "ULL" } else { "U" }),
            ty: Int {
                bits,
                signed: false,
            },
            ..self
        }
    }

    /// Omits outer integer casts when the destination keeps only `bits` bits.
    /// This must only be used at an integer assignment, return or fixed parameter,
    /// or where an integer is converted to a pointer.
    pub(crate) fn assigned(self, bits: u32) -> Printed {
        self.without_casts(bits)
    }

    /// The value its outer integer casts of at least `bits` bits convert.
    pub(crate) fn uncast(&self, bits: u32) -> Printed {
        self.clone().without_casts(bits)
    }

    fn without_casts(mut self, bits: u32) -> Printed {
        while let Form::Cast {
            bits: cast,
            operand,
        } = &self.form
            && *cast >= bits
        {
            self = operand.as_ref().clone();
        }
        self
    }
}

/// Whether a sum, difference or product computed at the signed type `ty`, of
/// operands that fit in `a` and `b` bits with their signs, may leave it.
pub(crate) fn overflows(operator: &str, a: u32, b: u32, ty: Int) -> bool {
    ty.signed
        && match operator {
            "+" | "-" => a.max(b) >= ty.bits,
            "*" => a.saturating_add(b) > ty.bits,
            _ => false,
        }
}

/// How many low bits of `printed` still agree once C converts it to `to`.
pub(crate) fn converted(printed: &Printed, to: Int) -> u32 {
    let (from, exact) = (printed.ty, printed.exact);
    let kept = if to.bits < from.bits {
        exact.min(to.bits)
    } else if to.signed == from.signed
        || (from.signed && exact == ALL)
        || (to.bits > from.bits && to.signed)
    {
        exact
    } else {
        exact.min(to.bits)
    };
    // An unsigned 64-bit value right in all its bits is the IR's value.
    if kept >= 64 && to == Int::U64 {
        ALL
    } else {
        kept
    }
}

/// The agreement of a result C computes modulo the width of `ty` from
/// operands that agree in `exact` bits.
pub(crate) fn wrapped(exact: u32, ty: Int) -> u32 {
    let kept = exact.min(ty.bits);
    if kept >= 64 && !ty.signed { ALL } else { kept }
}

pub(crate) fn value_width(expr: &Expr, ctx: &Ctx<'_>) -> u32 {
    value_width_in(expr, &ctx.value_bits)
}

/// Makes `printed` agree with the IR's value in `bits` bits by a cast to an unsigned type
/// it fits in or the signed type it is extended from; widening an operation is left to it.
pub(crate) fn fit(mut printed: Printed, expr: &Expr, bits: u32, ctx: &Ctx<'_>) -> Printed {
    if printed.kind != ValueKind::Integer {
        return printed;
    }
    let zero = value_width(expr, ctx);
    // A value right in all the bits of its type is the IR's value when that
    // fits in fewer bits, or in as many without a sign.
    if printed.exact >= printed.ty.bits
        && (zero < printed.ty.bits || (zero == printed.ty.bits && !printed.ty.signed))
    {
        printed.exact = ALL;
    }
    if printed.exact >= bits {
        return printed;
    }
    if let Some(width) = [8, 16, 32, 64].into_iter().find(|width| *width >= zero)
        && width <= printed.exact
    {
        return printed.cast(width, false, ALL);
    }
    if printed.exact < 64
        && let Some(width) = sign_bits(expr)
        && width <= printed.exact
    {
        return printed.cast(width, true, 64);
    }
    printed
}

#[cfg(test)]
mod tests;
