use crate::render::int::{Form, Printed, overflows};

/// `target = value;`, or `target operator= value;`.
#[derive(Clone, Debug)]
pub(in crate::render) struct Assignment {
    pub(in crate::render) target: String,
    pub(in crate::render) operator: Option<&'static str>,
    pub(in crate::render) value: Printed,
}

impl Assignment {
    pub(in crate::render) fn plain(target: String, value: Printed) -> Self {
        Self {
            target,
            operator: None,
            value,
        }
    }

    /// The assignment of `value` to a target that keeps `bits` bits of it.
    /// One that reads the target is written as its update where C computes
    /// the same: only the bits the target keeps are the same where the
    /// conversion around it is left out, and a sum, difference or product
    /// that may overflow stays unsigned by a conversion of the other side, unless `exact`
    /// tells that it never leaves the target's type.
    pub(super) fn of(
        target: String,
        value: Printed,
        bits: u32,
        exact: impl FnOnce() -> bool,
    ) -> Self {
        let Form::Binary { operator, sides } = &value.form else {
            return Self::plain(target, value);
        };
        let (lhs, rhs) = sides.as_ref();
        let update = |other: Printed| Self {
            target: target.clone(),
            operator: Some(operator),
            value: other,
        };
        if lhs.text == target {
            return update(rhs.clone());
        }
        let commutes = matches!(*operator, "+" | "*" | "&" | "|" | "^");
        if commutes && rhs.text == target {
            return update(lhs.clone());
        }
        // A byte may be a `_Bool`, which keeps no bits but tests them all.
        let kept = if bits > 8 { bits } else { 32 };
        let (place, other) = if (commutes || *operator == "-") && lhs.uncast(kept).text == target {
            (lhs.uncast(kept), rhs)
        } else if commutes && rhs.uncast(kept).text == target {
            (rhs.uncast(kept), lhs)
        } else {
            return Self::plain(target, value);
        };
        let ty = place.ty.common(other.ty);
        update(
            if overflows(operator, place.with_sign_bits(), other.with_sign_bits(), ty) && !exact() {
                other.clone().unsigned(ty.bits)
            } else {
                other.clone()
            },
        )
    }

    /// `++` or `--` for an update by one.
    fn step(&self) -> Option<&'static str> {
        let one = matches!(self.value.form, Form::Number)
            && matches!(self.value.text.as_str(), "1" | "0x1");
        match self.operator {
            Some("+") if one => Some("++"),
            Some("-") if one => Some("--"),
            _ => None,
        }
    }

    pub(in crate::render) fn statement(&self) -> String {
        match self.step() {
            Some(step) => format!("{step}{};", self.target),
            None => format!("{};", self.expression()),
        }
    }

    /// The assignment as the clause of a `for`.
    pub(in crate::render) fn clause(&self) -> String {
        match self.step() {
            Some(step) => format!("{}{step}", self.target),
            None => self.expression(),
        }
    }

    fn expression(&self) -> String {
        format!(
            "{} {}= {}",
            self.target,
            self.operator.unwrap_or_default(),
            self.value.text
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::render::int::{ALL, Int, Range};

    fn signed(name: &str, bits: u32) -> Printed {
        Printed::new(name.to_owned(), Int::promoted(bits, true), bits, 13)
            .ranging(Range::Signed(bits))
    }

    fn updated(operator: &'static str, lhs: Printed, rhs: Printed, bits: u32) -> String {
        let ty = lhs.ty.common(rhs.ty);
        let value = Printed::binary(operator, (lhs, rhs), ty, bits, 10);
        Assignment::of("x".to_owned(), value, bits, || false).statement()
    }

    #[test]
    fn an_update_that_may_overflow_stays_unsigned() {
        let place = || signed("x", 32).cast(32, false, 32);
        assert_eq!(
            updated("+", place(), signed("y", 32), 32),
            "x += (uint32_t)y;"
        );
        assert_eq!(
            updated("+", signed("y", 32), place(), 32),
            "x += (uint32_t)y;"
        );
        assert_eq!(updated("^", place(), signed("y", 32), 32), "x ^= y;");
        let five = Printed {
            form: Form::Number,
            ..Printed::new("5".to_owned(), Int::INT, ALL, 13)
        };
        assert_eq!(updated("-", place(), five, 32), "x -= 5U;");
    }

    #[test]
    fn an_exact_update_needs_no_conversion() {
        let place = signed("x", 32).cast(32, false, 32);
        let one = Printed {
            form: Form::Number,
            ..Printed::new("1".to_owned(), Int::INT, ALL, 13)
        };
        let ty = place.ty.common(one.ty);
        let value = Printed::binary("+", (place, one), ty, 32, 10);
        let updated = |exact| Assignment::of("x".to_owned(), value.clone(), 32, || exact);
        assert_eq!(updated(true).statement(), "++x;");
        assert_eq!(updated(false).statement(), "x += 1U;");
    }

    #[test]
    fn an_update_reads_the_whole_target() {
        let low = signed("x", 32).cast(8, false, 8);
        assert_eq!(
            updated("+", low, signed("y", 32), 32),
            "x = (uint8_t)x + y;"
        );
        let place = signed("x", 32).cast(32, false, 32);
        assert_eq!(
            updated("/", place, signed("y", 32), 32),
            "x = (uint32_t)x / y;"
        );
        assert_eq!(
            updated("-", signed("y", 16), signed("x", 16), 16),
            "x = y - x;"
        );
    }

    #[test]
    fn a_narrow_target_is_computed_at_int() {
        let place = signed("x", 16).cast(32, false, 16);
        assert_eq!(updated("+", place, signed("y", 16), 16), "x += y;");
    }
}
