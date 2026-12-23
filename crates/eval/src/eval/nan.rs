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
        | Operation::FloatMulAdd(p) => (p, p),
        Operation::FloatConvert { from, to } => (from, to),
        _ => return result,
    };
    if !is_nan(result, to) {
        return result;
    }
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
}
