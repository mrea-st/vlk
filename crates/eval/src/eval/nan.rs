use vlk_base::target::Isa;
use vlk_ir::ir::semantics::apply;
use vlk_ir::ir::{Expr, ExtendedArithmetic, ExtendedOp, Operation};
use vlk_types::types::Precision;

/// Which NaN an instruction set gives for an operation without a number as
/// its result.
struct Rule {
    choice: Choice,
    /// The NaN of an invalid operation on numbers, as a double.
    default: u64,
}

enum Choice {
    /// Always the default one.
    Default,
    /// The first operand that is a NaN, made quiet.
    First,
    /// The first signaling operand, or else the first quiet one.
    SignalingFirst,
}

const POSITIVE: u64 = 0x7ff8_0000_0000_0000;
const NEGATIVE: u64 = 0xfff8_0000_0000_0000;

/// None where the choice is left to the processor.
fn rule(isa: Isa) -> Option<Rule> {
    let (choice, default) = match isa {
        // SSE; [`x87`] tells the operations of the other unit.
        Isa::X86_64 | Isa::I386 => (Choice::First, NEGATIVE),
        Isa::AArch64 | Isa::Arm32 => (Choice::SignalingFirst, POSITIVE),
        Isa::PowerPc | Isa::PowerPc64 => (Choice::First, POSITIVE),
        Isa::RiscV32 | Isa::RiscV64 => (Choice::Default, POSITIVE),
        Isa::Mips32 | Isa::Mips64 | Isa::Wasm32 | Isa::Unsupported => return None,
    };
    Some(Rule { choice, default })
}

/// `result`, or the NaN the instruction set gives in its place: the
/// processor running the evaluator would give its own.
pub(super) fn result(isa: Isa, op: Operation, args: &[u64], result: u64) -> u64 {
    let op = match op {
        Operation::Rounded { operation, .. } => operation.nearest(),
        other => other,
    };
    let (from, to) = match op {
        Operation::FloatAdd(p)
        | Operation::FloatSub(p)
        | Operation::FloatMul(p)
        | Operation::FloatDiv(p)
        | Operation::FloatSqrt(p)
        | Operation::FloatRound(p, _)
        | Operation::FloatMulAdd(p)
        | Operation::FloatScale(p)
        | Operation::FloatExponent(p)
        | Operation::FloatSignificand { precision: p, .. }
        | Operation::ReciprocalStep { precision: p, .. } => (p, p),
        Operation::FloatConvert { from, to } => (from, to),
        _ => return result,
    };
    if !is_nan(result, to) {
        return result;
    }
    // The step negates its first operand, whatever it is.
    let negated;
    let args = if let Operation::ReciprocalStep { .. } = op {
        negated = [apply(Operation::FloatNegate(from), args), args[1]];
        negated.as_slice()
    } else {
        args
    };
    let Some(rule) = rule(isa) else {
        return result;
    };
    // A fused operation looks at its addend first on Arm, and second on
    // PowerPC.
    let order: &[usize] = match (op, isa) {
        (Operation::FloatMulAdd(_), Isa::AArch64 | Isa::Arm32) => &[2, 0, 1],
        (Operation::FloatMulAdd(_), Isa::PowerPc | Isa::PowerPc64) => &[0, 2, 1],
        (Operation::FloatMulAdd(_), _) => &[0, 1, 2],
        _ => &[0, 1],
    };
    let mut nans = order
        .iter()
        .filter_map(|index| args.get(*index))
        .copied()
        .filter(|value| is_nan(*value, from));
    let chosen = match rule.choice {
        Choice::Default => None,
        // On Arm a product of infinity and zero is invalid beside a quiet
        // addend too.
        Choice::SignalingFirst
            if matches!(op, Operation::FloatMulAdd(_))
                && invalid_product(args, from)
                && args
                    .get(2)
                    .is_some_and(|addend| addend & quiet_bit(from) != 0) =>
        {
            None
        }
        Choice::First => nans.next(),
        Choice::SignalingFirst => {
            let first = nans.clone().next();
            nans.find(|value| value & quiet_bit(from) == 0).or(first)
        }
    };
    let double = chosen.map_or(rule.default, |value| match from {
        Precision::Double => value | quiet_bit(from),
        Precision::Single => (value >> 31 & 1) << 63 | POSITIVE | (value & 0x3f_ffff) << 29,
    });
    match to {
        Precision::Double => double,
        Precision::Single => (double >> 63) << 31 | 0x7fc0_0000 | (double >> 29 & 0x3f_ffff),
    }
}

/// What an operation on doubles computes for an x87 instruction whose results
/// the control word rounds to doubles: its operands are values of the register
/// stack, rounded, or made quiet where they were doubles before.
pub(super) fn x87(op: Operation, args: &[Expr]) -> Option<ExtendedArithmetic> {
    let arithmetic = match op {
        Operation::FloatAdd(Precision::Double) => ExtendedArithmetic::Add,
        Operation::FloatSub(Precision::Double) => ExtendedArithmetic::Sub,
        Operation::FloatMul(Precision::Double) => ExtendedArithmetic::Mul,
        Operation::FloatDiv(Precision::Double) => ExtendedArithmetic::Div,
        Operation::FloatSqrt(Precision::Double) => ExtendedArithmetic::Sqrt,
        _ => return None,
    };
    args.iter()
        .all(|arg| {
            matches!(
                arg,
                Expr::Apply {
                    op: Operation::RoundExtended(_) | Operation::FloatQuiet(_),
                    ..
                }
            )
        })
        .then_some(arithmetic)
}

/// The NaN the x87 unit gives for `operands`, the two halves of each value: the
/// choice looks at all 64 bits of the significands.
pub(super) fn x87_result(arithmetic: ExtendedArithmetic, operands: &[u64]) -> u64 {
    let halves = [
        ExtendedOp::Significand(arithmetic),
        ExtendedOp::Top(arithmetic),
    ]
    .map(|half| apply(Operation::Extended(half), operands));
    apply(Operation::RoundExtended(Precision::Double), &halves)
}

fn is_nan(value: u64, precision: Precision) -> bool {
    match precision {
        Precision::Double => f64::from_bits(value).is_nan(),
        Precision::Single => f32::from_bits(value as u32).is_nan(),
    }
}

fn invalid_product(args: &[u64], precision: Precision) -> bool {
    let [a, b, ..] = args else {
        return false;
    };
    let magnitude = |value: u64| match precision {
        Precision::Double => f64::from_bits(value).abs(),
        Precision::Single => f64::from(f32::from_bits(value as u32).abs()),
    };
    let (a, b) = (magnitude(*a), magnitude(*b));
    a == 0.0 && b == f64::INFINITY || a == f64::INFINITY && b == 0.0
}

fn quiet_bit(precision: Precision) -> u64 {
    match precision {
        Precision::Double => 1 << 51,
        Precision::Single => 1 << 22,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(isa: Isa, op: Operation, args: &[u64]) -> u64 {
        result(isa, op, args, apply(op, args))
    }

    #[test]
    fn each_instruction_set_chooses_its_own_nan() {
        let add = Operation::FloatAdd(Precision::Double);
        let (quiet, signaling) = (0x7ff8_0000_0000_0001, 0xfff0_0000_0000_0002);
        let quieted = signaling | 1 << 51;
        let infinities = [f64::INFINITY.to_bits(), f64::NEG_INFINITY.to_bits()];
        for (isa, operands, invalid) in [
            (Isa::X86_64, quiet, NEGATIVE),
            (Isa::I386, quiet, NEGATIVE),
            (Isa::AArch64, quieted, POSITIVE),
            (Isa::Arm32, quieted, POSITIVE),
            (Isa::PowerPc64, quiet, POSITIVE),
            (Isa::RiscV64, POSITIVE, POSITIVE),
        ] {
            assert_eq!(run(isa, add, &[quiet, signaling]), operands, "{isa:?}");
            assert_eq!(run(isa, add, &infinities), invalid, "{isa:?}");
            let sum = run(isa, add, &[1f64.to_bits(), 2f64.to_bits()]);
            assert_eq!(sum, 3f64.to_bits());
        }
    }

    #[test]
    fn a_conversion_keeps_the_sign_and_the_top_of_the_payload() {
        let narrow = Operation::FloatConvert {
            from: Precision::Double,
            to: Precision::Single,
        };
        let widen = Operation::FloatConvert {
            from: Precision::Single,
            to: Precision::Double,
        };
        let double = 0xfff0_0000_6000_0000;
        assert_eq!(run(Isa::X86_64, narrow, &[double]), 0xffc0_0003);
        assert_eq!(
            run(Isa::AArch64, widen, &[0xff80_0003]),
            0xfff8_0000_6000_0000
        );
        assert_eq!(run(Isa::RiscV64, narrow, &[double]), 0x7fc0_0000);
    }

    #[test]
    fn a_step_gives_the_nan_of_its_first_operand_negated() {
        let step = Operation::ReciprocalStep {
            precision: Precision::Double,
            square_root: false,
        };
        let (nan, one) = (POSITIVE | 1, 1f64.to_bits());
        assert_eq!(run(Isa::AArch64, step, &[nan, one]), NEGATIVE | 1);
        assert_eq!(run(Isa::AArch64, step, &[one, nan]), nan);
    }

    #[test]
    fn a_fused_operation_takes_its_operands_in_the_order_of_the_manual() {
        let fused = Operation::FloatMulAdd(Precision::Double);
        let [a, b, c] = [1, 2, 3].map(|payload| POSITIVE | payload);
        for (isa, expected) in [
            (Isa::AArch64, c),
            (Isa::PowerPc64, a),
            (Isa::X86_64, a),
            (Isa::RiscV64, POSITIVE),
        ] {
            assert_eq!(run(isa, fused, &[a, b, c]), expected, "{isa:?}");
        }
        assert_eq!(run(Isa::PowerPc64, fused, &[1f64.to_bits(), b, c]), c);
    }

    #[test]
    fn an_invalid_product_beside_a_quiet_nan_gives_the_default_on_arm() {
        let fused = Operation::FloatMulAdd(Precision::Double);
        let (infinity, quiet) = (f64::INFINITY.to_bits(), POSITIVE | 1);
        let signaling = 0x7ff0_0000_0000_0001;
        for isa in [Isa::AArch64, Isa::Arm32] {
            for [a, b] in [[0, infinity], [infinity, 1 << 63]] {
                assert_eq!(run(isa, fused, &[a, b, quiet]), POSITIVE, "{isa:?}");
                assert_eq!(run(isa, fused, &[a, b, signaling]), quiet, "{isa:?}");
            }
            assert_eq!(run(isa, fused, &[0, 0, quiet]), quiet, "{isa:?}");
        }
        assert_eq!(run(Isa::PowerPc64, fused, &[0, infinity, quiet]), quiet);
        let single = Operation::FloatMulAdd(Precision::Single);
        assert_eq!(
            run(Isa::AArch64, single, &[0, 0x7f80_0000, 0x7fc0_0001]),
            0x7fc0_0000
        );
    }
}
