use std::fmt::{self, Write as _};

use super::{
    AesRound, Approximated, BinOp, Call, CallOutput, ChosenSign, Estimated, Expr,
    ExtendedArithmetic, ExtendedOp, FunctionIr, Inverted, LaneOp, Limit, Operation, Rounding,
    Select, Sha1Function, SignificandInterval, Stmt, StmtKind, StringFunction, StringRelation,
    Unrepresentable, reg_name,
};
use vlk_base::target::Isa;
use vlk_types::types::{Param, Precision};

pub(crate) fn lane_op_name(op: LaneOp) -> &'static str {
    match op {
        LaneOp::Add => "add_lanes",
        LaneOp::Sub => "sub_lanes",
        LaneOp::Mul => "mul_lanes",
        LaneOp::Equal => "equal_lanes",
        LaneOp::GreaterSigned => "greater_lanes",
        LaneOp::GreaterUnsigned => "greater_lanes_u",
        LaneOp::GreaterEqualSigned => "greater_equal_lanes",
        LaneOp::GreaterEqualUnsigned => "greater_equal_lanes_u",
        LaneOp::MinSigned => "min_lanes",
        LaneOp::MinUnsigned => "min_lanes_u",
        LaneOp::MaxSigned => "max_lanes",
        LaneOp::MaxUnsigned => "max_lanes_u",
        LaneOp::ShiftLeft => "shift_left_lanes",
        LaneOp::ShiftRight => "shift_right_lanes",
        LaneOp::ShiftRightSigned => "shift_right_lanes_s",
        LaneOp::ShiftVariableUnsigned => "shift_variable_lanes_u",
        LaneOp::ShiftVariableSigned => "shift_variable_lanes_s",
        LaneOp::RotateLeft => "rotate_left_lanes",
        LaneOp::AddSaturatingSigned => "add_saturating_lanes",
        LaneOp::AddSaturatingUnsigned => "add_saturating_lanes_u",
        LaneOp::SubSaturatingSigned => "sub_saturating_lanes",
        LaneOp::SubSaturatingUnsigned => "sub_saturating_lanes_u",
        LaneOp::Average => "average_lanes_u",
        LaneOp::MulHighSigned => "mul_high_lanes",
        LaneOp::MulHighUnsigned => "mul_high_lanes_u",
        LaneOp::MulCarryless => "mul_carryless_lanes",
        LaneOp::MulHighCarryless => "mul_high_carryless_lanes",
        LaneOp::PopCount => "popcount_lanes",
        LaneOp::CountLeadingZeros => "clz_lanes",
    }
}

fn arithmetic_name(op: ExtendedArithmetic) -> String {
    let name = match op {
        ExtendedArithmetic::Add => "add",
        ExtendedArithmetic::Sub => "sub",
        ExtendedArithmetic::Mul => "mul",
        ExtendedArithmetic::Div => "div",
        ExtendedArithmetic::Sqrt => "sqrt",
        ExtendedArithmetic::Round(rounding) => return format!("round{}", rounding_name(rounding)),
        ExtendedArithmetic::Scale => "scale",
        ExtendedArithmetic::PartialRemainder { nearest: false } => "partial_remainder",
        ExtendedArithmetic::PartialRemainder { nearest: true } => "partial_remainder.even",
        ExtendedArithmetic::Exponent => "exponent",
        ExtendedArithmetic::Fraction => "fraction",
        ExtendedArithmetic::Approximate(of) => match of {
            Approximated::Sine => "approximate_sine",
            Approximated::Cosine => "approximate_cosine",
            Approximated::Tangent => "approximate_tangent",
            Approximated::ArcTangent => "approximate_arc_tangent",
            Approximated::TimesLogarithm => "approximate_times_logarithm",
            Approximated::TimesLogarithmOfNext => "approximate_times_logarithm_of_next",
            Approximated::PowerLessOne => "approximate_power_less_one",
        },
    };
    name.to_owned()
}

fn rounding_name(rounding: Rounding) -> &'static str {
    match rounding {
        Rounding::TowardZero => "",
        Rounding::NearestEven => ".even",
        Rounding::NearestAway => ".away",
        Rounding::Down => ".down",
        Rounding::Up => ".up",
    }
}

fn limit_name(limit: Limit) -> &'static str {
    match limit {
        Limit::Zero => "zero",
        Limit::Least => "min",
        Limit::Greatest => "max",
    }
}

/// Nothing for the least value throughout, `.sat` for saturation with a NaN
/// to zero, and the results spelled out otherwise.
fn unrepresentable_name(invalid: Unrepresentable) -> String {
    if invalid == Unrepresentable::constant(Limit::Least) {
        String::new()
    } else if invalid == Unrepresentable::saturating(Limit::Zero) {
        ".sat".to_owned()
    } else if invalid == Unrepresentable::saturating(invalid.nan) {
        format!(".sat.nan_{}", limit_name(invalid.nan))
    } else if invalid == Unrepresentable::constant(invalid.nan) {
        format!(".invalid_{}", limit_name(invalid.nan))
    } else {
        format!(
            ".nan_{}.below_{}.above_{}",
            limit_name(invalid.nan),
            limit_name(invalid.below),
            limit_name(invalid.above)
        )
    }
}

fn precision_name(precision: Precision) -> &'static str {
    match precision {
        Precision::Single => "single",
        Precision::Double => "double",
    }
}

pub fn operation_name(op: Operation) -> String {
    let precision_suffix = |precision: Precision| match precision {
        Precision::Single => "s",
        Precision::Double => "d",
    };
    match op {
        Operation::FloatAdd(x) => format!("fadd.{}", precision_suffix(x)),
        Operation::FloatSub(x) => format!("fsub.{}", precision_suffix(x)),
        Operation::FloatMul(x) => format!("fmul.{}", precision_suffix(x)),
        Operation::FloatDiv(x) => format!("fdiv.{}", precision_suffix(x)),
        Operation::FloatSqrt(x) => format!("fsqrt.{}", precision_suffix(x)),
        Operation::FloatNegate(x) => format!("fneg.{}", precision_suffix(x)),
        Operation::FloatNegateNumber(x) => format!("fneg_number.{}", precision_suffix(x)),
        Operation::FloatAbs(x) => format!("fabs.{}", precision_suffix(x)),
        Operation::FloatMulAdd(x) => format!("fma.{}", precision_suffix(x)),
        Operation::FloatEqual(x) => format!("feq.{}", precision_suffix(x)),
        Operation::FloatLess(x) => format!("flt.{}", precision_suffix(x)),
        Operation::FloatLessEqual(x) => format!("fle.{}", precision_suffix(x)),
        Operation::FloatUnordered(x) => format!("funord.{}", precision_suffix(x)),
        Operation::IntToFloat { signed, bits, to } => {
            format!(
                "{}{bits}tof.{}",
                if signed { "s" } else { "u" },
                precision_suffix(to)
            )
        }
        Operation::FloatToInt {
            signed,
            bits,
            from,
            invalid,
            rounding,
        } => format!(
            "f.{}to{}{bits}{}{}",
            precision_suffix(from),
            if signed { "s" } else { "u" },
            rounding_name(rounding),
            unrepresentable_name(invalid)
        ),
        Operation::FloatRound(x, rounding) => {
            format!("fround{}.{}", rounding_name(rounding), precision_suffix(x))
        }
        Operation::Rounded {
            operation,
            rounding,
        } => {
            let toward = match rounding {
                Rounding::TowardZero => ".zero",
                other => rounding_name(other),
            };
            format!("{}{toward}", operation_name(operation.nearest())).replace('.', "_")
        }
        Operation::FloatConvert { from, to } => {
            format!("f.{}tof.{}", precision_suffix(from), precision_suffix(to))
        }
        Operation::FloatExtreme {
            precision,
            larger,
            numbers,
        } => format!(
            "{}_{}{}",
            precision_name(precision),
            if larger { "maximum" } else { "minimum" },
            if numbers { "_number" } else { "" }
        ),
        Operation::HalfToFloat { to, quiet } => {
            let kept = if quiet { "" } else { "_unquieted" };
            format!("half_to_{}{kept}", precision_name(to))
        }
        Operation::FloatToHalf(from) => format!("{}_to_half", precision_name(from)),
        Operation::ExtendSignificand { from, quiet } => {
            let kept = if quiet { "" } else { "_unquieted" };
            format!("{}_to_extended_significand{kept}", precision_name(from))
        }
        Operation::ExtendTop(from) => format!("{}_to_extended_top", precision_name(from)),
        Operation::RoundExtended(to) => format!("extended_to_{}", precision_name(to)),
        Operation::FloatQuiet(x) => format!("fquiet.{}", precision_suffix(x)),
        Operation::Extended(op) => match op {
            ExtendedOp::Significand(op) => {
                format!("extended_{}_significand", arithmetic_name(op))
            }
            ExtendedOp::Top(op) => format!("extended_{}_top", arithmetic_name(op)),
            ExtendedOp::IntegerSignificand => "int64_to_extended_significand".to_owned(),
            ExtendedOp::IntegerTop => "int64_to_extended_top".to_owned(),
            ExtendedOp::ToInteger { bits, rounding } => {
                format!("extended_to_int{bits}{}", rounding_name(rounding))
            }
            ExtendedOp::Equal => "extended_equal".to_owned(),
            ExtendedOp::Less => "extended_less".to_owned(),
            ExtendedOp::LessEqual => "extended_less_equal".to_owned(),
            ExtendedOp::Unordered => "extended_unordered".to_owned(),
            ExtendedOp::Relation => "extended_relation".to_owned(),
            ExtendedOp::Class => "extended_class".to_owned(),
            ExtendedOp::RemainderStatus { nearest } => format!(
                "extended_{}_status",
                arithmetic_name(ExtendedArithmetic::PartialRemainder { nearest })
            ),
        },
        Operation::FloatChoice {
            precision,
            larger,
            absolute,
            sign,
        } => format!(
            "{}_{}{}{}",
            precision_name(precision),
            if larger { "larger" } else { "smaller" },
            if absolute { "_magnitude" } else { "" },
            match sign {
                ChosenSign::First => "_signed_as_first",
                ChosenSign::Chosen => "",
                ChosenSign::Positive => "_positive",
                ChosenSign::Negative => "_negative",
            }
        ),
        Operation::FloatExponent(precision) => format!("{}_exponent", precision_name(precision)),
        Operation::FloatSignificand {
            precision,
            interval,
            positive,
            refused,
        } => format!(
            "{}_significand_{}{}{}",
            precision_name(precision),
            match interval {
                SignificandInterval::OneToTwo => "1_to_2",
                SignificandInterval::HalfToTwo => "half_to_2",
                SignificandInterval::HalfToOne => "half_to_1",
                SignificandInterval::ThreeQuartersToThreeHalves => "3_quarters_to_3_halves",
            },
            if positive { "_positive" } else { "" },
            if refused { "_of_positive" } else { "" }
        ),
        Operation::FloatFixup(precision) => format!("{}_fixup", precision_name(precision)),
        Operation::FloatScale(precision) => format!("{}_scale", precision_name(precision)),
        Operation::ReciprocalStep {
            precision,
            square_root,
        } => format!(
            "{}_reciprocal{}_step",
            precision_name(precision),
            if square_root { "_sqrt" } else { "" }
        ),
        Operation::ReciprocalEstimate { square_root, of } => format!(
            "reciprocal{}_estimate_{}",
            if square_root { "_sqrt" } else { "" },
            match of {
                Estimated::Fraction => "u32",
                Estimated::Single { flushed: true } => "f32",
                Estimated::Single { flushed: false } => "gradual_f32",
                Estimated::Double => "gradual_f64",
            }
        ),
        Operation::Lanes(op, bits) => format!("{}{bits}", lane_op_name(op)),
        Operation::InterleaveLow(bits) => format!("interleave_low{bits}"),
        Operation::InterleaveHigh(bits) => format!("interleave_high{bits}"),
        Operation::Widen { bits, signed, high } => format!(
            "widen_{}{bits}{}",
            if high { "high" } else { "low" },
            if signed { "_s" } else { "_u" }
        ),
        Operation::Narrow(from) => format!("narrow_lanes{from}"),
        Operation::SignBits(bits) => format!("sign_bits{bits}"),
        Operation::SumLanes(bits) => format!("sum_lanes{bits}"),
        Operation::Pack { from, unsigned } => {
            format!("pack_lanes{from}{}", if unsigned { "_u" } else { "" })
        }
        Operation::MultiplyAddPairs => "multiply_add_pairs16".to_owned(),
        Operation::SumLanesLong { bits, signed } => {
            format!("sum_lanes_long{bits}{}", if signed { "_s" } else { "" })
        }
        Operation::Crc32 { castagnoli, bits } => {
            format!("crc32{}_{bits}", if castagnoli { "c" } else { "" })
        }
        Operation::GatherBits => "gather_bits".to_owned(),
        Operation::ScatterBits => "scatter_bits".to_owned(),
        Operation::FromDecimal => "from_decimal".to_owned(),
        Operation::ToDecimal => "to_decimal".to_owned(),
        Operation::SumAbsoluteDifferences => "sum_absolute_differences8".to_owned(),
        Operation::Permute { bits, tables } => format!("permute{bits}_from{tables}"),
        Operation::Lookup { tables } => format!("lookup8_from{tables}"),
        Operation::Gf2Affine(constant) => format!("gf2_affine_{constant:02x}"),
        Operation::Compress {
            bits,
            parts,
            position,
        } => format!("compress{bits}_from{parts}_part{position}"),
        Operation::Expand {
            bits,
            parts,
            position,
        } => format!("expand{bits}_from{parts}_part{position}"),
        Operation::LaneMask(bits) => format!("lane_mask{bits}"),
        Operation::Results => "results".to_owned(),
        Operation::LongDouble => "long_double".to_owned(),
        Operation::VaList => "va_list".to_owned(),
        Operation::VaListAddress => "va_list_address".to_owned(),
        Operation::String(StringFunction::Length) => "strlen".to_owned(),
        Operation::String(StringFunction::Compare) => "strcmp".to_owned(),
        Operation::String(StringFunction::CompareCounted) => "strncmp".to_owned(),
        Operation::String(StringFunction::Find) => "strchr".to_owned(),
        Operation::Undefined => "undefined".to_owned(),
        Operation::CountLeadingZeros(bits) => format!("clz{bits}"),
        Operation::CountTrailingZeros(bits) => format!("ctz{bits}"),
        Operation::PopCount(bits) => format!("popcount{bits}"),
        Operation::ReverseBits(bits) => format!("bitreverse{bits}"),
        Operation::WideDivide {
            signed,
            remainder,
            bits,
        } => format!(
            "{}{}{bits}",
            if remainder {
                "wide_remainder"
            } else {
                "wide_divide"
            },
            if signed { "_s" } else { "_u" }
        ),
        Operation::QuadAdd { high } => {
            format!("fadd_q_{}", if high { "high" } else { "low" })
        }
        Operation::Sha1 { function, high } => format!(
            "sha1_{}_{}",
            match function {
                Sha1Function::Choose => "choose",
                Sha1Function::Parity => "parity",
                Sha1Function::Majority => "majority",
            },
            if high { "cd" } else { "ab" }
        ),
        Operation::CompareStrings(compared) => format!(
            "strings_{}_{}{}{}",
            match compared.relation {
                StringRelation::Any => "any",
                StringRelation::Ranges => "ranges",
                StringRelation::Each => "each",
                StringRelation::Within => "within",
            },
            if compared.signed { "s" } else { "u" },
            compared.bits,
            match compared.inverted {
                Inverted::Never => "",
                Inverted::Always => "_not",
                Inverted::InString => "_not_in_string",
            }
        ),
        Operation::Sha256 { rounds, part } => format!(
            "sha256_rounds{rounds}_{}",
            ["ab", "cd", "ef", "gh"][usize::from(part)]
        ),
        Operation::Aes { round, high } => format!(
            "{}_{}",
            match round {
                AesRound::Encrypt => "aesenc",
                AesRound::EncryptLast => "aesenclast",
                AesRound::Decrypt => "aesdec",
                AesRound::DecryptLast => "aesdeclast",
                AesRound::MixColumns => "aesmc",
                AesRound::InverseMixColumns => "aesimc",
            },
            if high { "high" } else { "low" }
        ),
    }
}

fn operator(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::MulHigh => "hi128",
        BinOp::MulHighS => "hi128s",
        BinOp::And => "&",
        BinOp::Or => "|",
        BinOp::Xor => "^",
        BinOp::Shl => "<<",
        BinOp::Shr => ">>",
        BinOp::Sar => ">>>",
        BinOp::DivS => "/s",
        BinOp::ModS => "%s",
        BinOp::DivU => "/",
        BinOp::ModU => "%",
    }
}

/// The width of an operation or a comparison that is not of 64 bits.
struct Narrow(u8);

impl fmt::Display for Narrow {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            64 => Ok(()),
            width => write!(f, ".{width}"),
        }
    }
}

/// A part of the code as it is written for its processor.
struct Written<'a, T: ?Sized>(&'a T, Isa);

/// Writes `items` with commas between them.
fn listed<T>(
    f: &mut fmt::Formatter<'_>,
    items: &[T],
    write: impl Fn(&mut fmt::Formatter<'_>, &T) -> fmt::Result,
) -> fmt::Result {
    for (at, item) in items.iter().enumerate() {
        if at != 0 {
            f.write_str(", ")?;
        }
        write(f, item)?;
    }
    Ok(())
}

impl fmt::Display for Written<'_, [Expr]> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        listed(f, self.0, |f, item| Written(item, self.1).fmt(f))
    }
}

/// What a call assigns.
impl fmt::Display for Written<'_, [CallOutput]> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Self(outputs, isa) = *self;
        if outputs.is_empty() {
            return Ok(());
        }
        listed(f, outputs, |f, output| {
            f.write_str(&reg_name(isa, output.dest.index, output.dest.width))?;
            if output.dest.index == output.register {
                return Ok(());
            }
            write!(f, ":{}", reg_name(isa, output.register, 64))
        })?;
        f.write_str(" = ")
    }
}

impl fmt::Display for Written<'_, Stmt> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Self(stmt, isa) = *self;
        match &stmt.kind {
            StmtKind::Assign { dest, value, .. } => {
                let dest = reg_name(isa, dest.index, dest.width);
                write!(f, "{dest} = {}", Written(value, isa))
            }
            StmtKind::Store {
                addr, value, width, ..
            } => {
                let (value, addr) = (Written(value, isa), Written(addr, isa));
                write!(f, "store{}({value}, {addr})", width * 8)
            }
            StmtKind::Brif {
                cond,
                width,
                lhs,
                rhs,
                target,
            } => write!(
                f,
                "brif{} {} {}, {} -> 0x{target:x}",
                Narrow(*width),
                cond.text(),
                Written(lhs, isa),
                Written(rhs, isa)
            ),
            StmtKind::BrifFlags { cond, target, .. } => {
                write!(f, "brif {} -> 0x{target:x}", cond.text())
            }
            StmtKind::Br { target, .. } => write!(f, "br 0x{target:x}"),
            StmtKind::BrIndirect { target, .. } => write!(f, "br {}", Written(target, isa)),
            StmtKind::Switch {
                width,
                index,
                cases,
                default,
                open,
                ..
            } => {
                write!(f, "switch{width} {} [", Written(index, isa))?;
                listed(f, cases, |f, (value, target)| {
                    write!(f, "{value}->0x{target:x}")
                })?;
                match default {
                    Some(target) => write!(f, "] default 0x{target:x}")?,
                    None => f.write_str("] default <none>")?,
                }
                f.write_str(if *open { ", open" } else { "" })
            }
            StmtKind::Call(call) => {
                let Call {
                    target,
                    through,
                    args,
                    outputs,
                    ..
                } = &**call;
                Written(&**outputs, isa).fmt(f)?;
                match (target, through) {
                    (Some(target), _) => write!(f, "call 0x{target:x}")?,
                    (None, Some(through)) => write!(f, "call *{}", Written(through, isa))?,
                    (None, None) => f.write_str("call <dynamic>")?,
                }
                match args {
                    Some(args) => write!(f, "({})", Written(&**args, isa)),
                    None => Ok(()),
                }
            }
            StmtKind::Ret { value, .. } => write!(f, "ret {}", Written(value, isa)),
            StmtKind::Machine {
                instruction,
                inputs,
                outputs,
                ..
            } => {
                let inputs = Written(&**inputs, isa);
                write!(f, "{instruction:?} {outputs:?} ({inputs})")
            }
            StmtKind::Unsupported { text, .. } => write!(f, "unsupported: {text}"),
            StmtKind::Trap(_) => f.write_str("trap"),
            StmtKind::ExceptionReturn => f.write_str("exception return"),
        }
    }
}

impl fmt::Display for Written<'_, Expr> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Self(expression, isa) = *self;
        match expression {
            Expr::Reg { index, width } => f.write_str(&reg_name(isa, *index, *width)),
            Expr::Const(value, _) => write!(f, "#0x{value:x}"),
            Expr::Bin {
                op,
                width,
                lhs,
                rhs,
            } => {
                let (lhs, rhs) = (Written(&**lhs, isa), Written(&**rhs, isa));
                write!(f, "({lhs} {}{} {rhs})", operator(*op), Narrow(*width))
            }
            Expr::Load {
                addr,
                width,
                signed,
            } => {
                let sign = if *signed { "s" } else { "" };
                write!(f, "load{}({}){sign}", width * 8, Written(&**addr, isa))
            }
            Expr::SignExtend { value, width } => {
                write!(f, "sext{}({})", width * 8, Written(&**value, isa))
            }
            Expr::Select(select) => {
                let Select {
                    cond,
                    width,
                    lhs,
                    rhs,
                    then,
                    els,
                } = &**select;
                write!(
                    f,
                    "select{} {} {}, {} ? {}, {}",
                    Narrow(*width),
                    cond.text(),
                    Written(lhs, isa),
                    Written(rhs, isa),
                    Written(then, isa),
                    Written(els, isa)
                )
            }
            Expr::Apply { op, args } => {
                write!(f, "{}({})", operation_name(*op), Written(&**args, isa))
            }
        }
    }
}

impl Expr {
    #[must_use]
    pub fn render(&self, isa: Isa) -> String {
        Written(self, isa).to_string()
    }
}

impl FunctionIr {
    /// Each pointer parameter's fields, as `a0 +0x8:uint32_t, +0x10:uint64_t`.
    #[must_use]
    pub fn access_lines(&self) -> Vec<String> {
        self.access_lines_named(&self.declaration.params)
    }

    /// The fields of each pointer parameter, which is named as in `params`
    /// or else after its register.
    #[must_use]
    pub fn access_lines_named(&self, params: &[Param]) -> Vec<String> {
        self.types
            .accesses
            .iter()
            .map(|access| {
                let name = params
                    .iter()
                    .find(|param| param.index == access.register)
                    .map_or_else(
                        || reg_name(self.isa, access.register, 64),
                        |param| param.name.clone(),
                    );
                let fields: Vec<String> = access
                    .fields
                    .iter()
                    .map(|(offset, ty)| format!("+0x{offset:x}:{ty}"))
                    .collect();
                format!("{name} {}", fields.join(", "))
            })
            .collect()
    }
}

impl FunctionIr {
    #[must_use]
    pub fn render(&self) -> String {
        let mut out = String::new();
        self.write(&mut out).expect("a string takes all text");
        out
    }

    fn write(&self, out: &mut String) -> fmt::Result {
        let name = self.name.as_deref().unwrap_or("<unnamed>");
        let (addr, size) = (self.addr, self.size);
        writeln!(out, "fn {name} @ 0x{addr:x} (size {size})")?;
        for (index, block) in self.code.blocks.iter().enumerate() {
            writeln!(out, "  blk{index} @ 0x{:x}:", block.start)?;
            for stmt in &block.stmts {
                writeln!(out, "    {}", Written(stmt, self.isa))?;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests;
