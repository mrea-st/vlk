use super::helpers::Helpers;
use super::int::Printed;
use super::support::guarded;
use vlk_ir::ir::{ExtendedOp, LaneOp, Operation, RoundedOperation, Rounding};
use vlk_types::types::{Precision, type_of};
mod aes;
mod float_bits;
mod float_parts;
mod rounded;
mod sha;
mod strings;

pub(super) const VALUE_DEFINITION: &str = "struct vlk_vector { union { uint64_t u64; int64_t s64; uint32_t u32; int32_t s32; uint16_t u16; int16_t s16; uint8_t u8; int8_t s8; float f32; double f64; } low, high; };\n\n";

/// The name of the function the output defines for `op`, in the `vlk_`
/// namespace the program's own names do not use.
fn name(op: Operation) -> String {
    format!("vlk_{}", vlk_ir::ir::operation_name(op))
}

/// The name of the function for `op`, which the output then defines.
fn called(op: Operation, helpers: &Helpers) -> String {
    let name = name(op);
    if let Some(body) = definition(op) {
        helpers.called(&name, || body);
    }
    name
}

/// What the function for an operation returns.
enum Returned {
    Float(Precision),
    Integer { bits: u8, signed: bool },
}

impl Returned {
    fn of(op: Operation) -> Self {
        match op {
            Operation::RoundExtended(precision)
            | Operation::FloatExtreme { precision, .. }
            | Operation::FloatChoice { precision, .. }
            | Operation::FloatSignificand { precision, .. }
            | Operation::FloatScale(precision)
            | Operation::ReciprocalStep { precision, .. } => Self::Float(precision),
            Operation::Rounded { operation, .. } if let Some(precision) = operation.result() => {
                Self::Float(precision)
            }
            Operation::Extended(ExtendedOp::ToInteger { bits, .. }) => {
                Self::Integer { bits, signed: true }
            }
            Operation::Crc32 { .. } => Self::Integer {
                bits: 32,
                signed: false,
            },
            _ => Self::Integer {
                bits: 64,
                signed: false,
            },
        }
    }
}

/// The name of the type the function for `op` returns.
fn result(op: Operation) -> &'static str {
    match Returned::of(op) {
        Returned::Float(precision) => precision.name(),
        Returned::Integer { bits, signed } => type_of(bits / 8, signed),
    }
}

/// A call of the function for `op`.
pub(super) fn call(op: Operation, arguments: &str, helpers: &Helpers) -> Printed {
    let text = format!("{}({arguments})", called(op, helpers));
    match Returned::of(op) {
        Returned::Float(precision) => Printed::float(text, precision, 13),
        Returned::Integer { bits, signed } => Printed::typed(text, bits, signed, 13),
    }
}

fn definition(op: Operation) -> Option<String> {
    match op {
        Operation::Aes { round, high } => return Some(aes::definition(round, high)),
        Operation::Sha1 { function, high } => return Some(sha::sha1(op, function, high)),
        Operation::Sha256 { rounds, part } => return Some(sha::sha256(op, rounds, part)),
        Operation::HalfToFloat { .. }
        | Operation::FloatToHalf(_)
        | Operation::Rounded {
            operation: RoundedOperation::ToHalf(_),
            ..
        } => return float_bits::half(op),
        Operation::ExtendSignificand { .. }
        | Operation::ExtendTop(_)
        | Operation::RoundExtended(_) => {
            return float_bits::extended(op);
        }
        Operation::QuadAdd { high } => return Some(float_bits::quad_sum(&name(op), high)),
        Operation::Extended(op) => return float_bits::extended_operation(op),
        Operation::FloatExtreme { .. } => return float_bits::extreme(op),
        Operation::Rounded {
            operation,
            rounding,
        } => return Some(rounded::definition(op, operation, rounding)),
        Operation::ReciprocalStep { .. } => return float_bits::step(op),
        Operation::FloatChoice { .. }
        | Operation::FloatSignificand { .. }
        | Operation::FloatFixup(_) => return float_parts::definition(op),
        Operation::FloatScale(precision) => {
            return Some(rounded::scale(&name(op), precision, Rounding::NearestEven));
        }
        Operation::ReciprocalEstimate { .. } => return float_bits::estimate(op),
        _ => {}
    }
    if let Some(body) = table_definition(op) {
        return Some(guarded(&name(op), &body));
    }
    let (name, result) = (name(op), result(op));
    let (bits, body) = match op {
        Operation::Lanes(LaneOp::Add, 64) => return None,
        Operation::Lanes(lane @ (LaneOp::MulCarryless | LaneOp::MulHighCarryless), bits) => {
            let (first, part) = if lane == LaneOp::MulCarryless {
                (0, "x << j")
            } else {
                (1, "x >> (BITS - j)")
            };
            (bits, format!("    for (unsigned i = 0; i < 64; i += BITS) {{\n        uint64_t x = (a >> i) & mask, y = (b >> i) & mask, product = 0;\n        for (unsigned j = {first}; j < BITS; ++j) if ((y >> j) & 1) product ^= {part};\n        out |= (product & mask) << i;\n    }}\n"))
        }
        Operation::Lanes(lane, bits) => {
            let value = lane_expression(lane, bits);
            (bits, format!("    for (unsigned i = 0; i < 64; i += BITS) {{\n        uint64_t x = (a >> i) & mask, y = (b >> i) & mask;\n        int64_t sx = (int{bits}_t)x, sy = (int{bits}_t)y;\n        int64_t high = (int64_t)(mask >> 1), low = -high - 1;\n        out |= (({value}) & mask) << i;\n    }}\n"))
        }
        Operation::Widen { bits, signed, high } => {
            let start = if high { 32 } else { 0 };
            let lane = if signed { format!("(int{bits}_t)x") } else { "x".into() };
            (bits, format!("    for (unsigned i = 0; i < 32 / BITS; ++i) {{\n        uint64_t x = (a >> ({start} + i * BITS)) & mask;\n        out |= ({lane} & (UINT64_MAX >> (64 - 2 * BITS))) << (2 * i * BITS);\n    }}\n"))
        }
        Operation::Narrow(bits) => (bits, "    for (unsigned i = 0; i < 128 / BITS; ++i) {\n        uint64_t half = i < 64 / BITS ? a : b;\n        out |= ((half >> ((i % (64 / BITS)) * BITS)) & (mask >> (BITS / 2))) << (i * BITS / 2);\n    }\n".into()),
        Operation::SumLanes(bits) => (bits, "    for (unsigned i = 0; i < 64; i += BITS) out += ((a >> i) & mask) + ((b >> i) & mask);\n    out &= mask;\n".into()),
        Operation::InterleaveLow(bits) | Operation::InterleaveHigh(bits) => {
            let start = if matches!(op, Operation::InterleaveHigh(_)) { 32 } else { 0 };
            (bits, format!("    for (unsigned i = 0; i < 32 / BITS; ++i) {{\n        out |= ((a >> ({start} + i * BITS)) & mask) << (2 * i * BITS);\n        out |= ((b >> ({start} + i * BITS)) & mask) << ((2 * i + 1) * BITS);\n    }}\n"))
        }
        Operation::SignBits(bits) => (bits, "    for (unsigned i = 0; i < 64 / BITS; ++i) out |= ((a >> ((i + 1) * BITS - 1)) & 1) << i;\n".into()),
        Operation::Pack { from: bits, unsigned } => {
            let low = if unsigned { "0".into() } else { "-((int64_t)1 << (BITS / 2 - 1))".to_owned() };
            let high = if unsigned { "mask >> (BITS / 2)" } else { "((int64_t)1 << (BITS / 2 - 1)) - 1" };
            (bits, format!("    for (unsigned i = 0; i < 128 / BITS; ++i) {{\n        uint64_t half = i < 64 / BITS ? a : b;\n        int64_t x = (int{bits}_t)(half >> ((i % (64 / BITS)) * BITS));\n        int64_t low = {low}, high = {high};\n        uint64_t held = x < low ? low : (x > high ? high : x);\n        out |= (held & (mask >> (BITS / 2))) << (i * BITS / 2);\n    }}\n"))
        }
        Operation::SumLanesLong { bits, signed } => {
            let sum = if signed { format!("(uint64_t)(int{bits}_t)x + (int{bits}_t)y") } else { "x + y".into() };
            (bits, format!("    for (unsigned i = 0; i < 64; i += BITS) {{\n        uint64_t x = (a >> i) & mask, y = (b >> i) & mask;\n        out += {sum};\n    }}\n    out &= UINT64_MAX >> (64 - 2 * BITS);\n"))
        }
        Operation::MultiplyAddPairs => (16, "    for (unsigned i = 0; i < 2; ++i) {\n        int64_t x = (int16_t)(a >> (32 * i)), y = (int16_t)(b >> (32 * i));\n        int64_t z = (int16_t)(a >> (32 * i + 16)), w = (int16_t)(b >> (32 * i + 16));\n        out |= ((uint64_t)(x * y + z * w) & UINT32_MAX) << (32 * i);\n    }\n".into()),
        Operation::SumAbsoluteDifferences => (8, "    for (unsigned i = 0; i < 64; i += 8) {\n        uint64_t x = (a >> i) & 255, y = (b >> i) & 255;\n        out += x > y ? x - y : y - x;\n    }\n".into()),
        _ => return None,
    };
    if !matches!(bits, 8 | 16 | 32 | 64) {
        return None;
    }
    let parameters = if op.arity() == Some(1) {
        "uint64_t a"
    } else {
        "uint64_t a, uint64_t b"
    };
    let body = body.replace("BITS", &bits.to_string());
    let body = format!(
        "static inline {result} {name}({parameters}) {{\n    const uint64_t mask = UINT64_MAX >> {};\n    uint64_t out = 0;\n{body}    return out;\n}}\n",
        64 - bits
    );
    Some(guarded(&name, &body))
}

/// The definitions of the operations on more than two halves, or on a
/// constant: permutes, lookups, GF(2) affine maps, compression and lane masks.
fn table_definition(op: Operation) -> Option<String> {
    let (name, result) = (name(op), result(op));
    let list = |prefix: &str, count: u8| {
        (0..count)
            .map(|index| format!("{prefix}{index}"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let parameters = |prefix: &str, count: u8| {
        (0..count)
            .map(|index| format!("uint64_t {prefix}{index}"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    Some(match op {
        Operation::CompareStrings(compared) => strings::definition(&name, compared),
        Operation::Permute { bits, tables } => {
            let count = u32::from(tables) * 64 / u32::from(bits);
            format!(
                "static inline {result} {name}(uint64_t a, {}) {{\n    const uint64_t table[{tables}] = {{{}}};\n    uint64_t out = 0;\n    for (unsigned i = 0; i < 64; i += {bits}) {{\n        unsigned chosen = (unsigned)((a >> i) & {}) * {bits};\n        out |= ((table[chosen / 64] >> (chosen % 64)) & (UINT64_MAX >> {})) << i;\n    }}\n    return out;\n}}\n",
                parameters("t", tables),
                list("t", tables),
                count - 1,
                64 - bits
            )
        }
        Operation::Lookup { tables } => format!(
            "static inline {result} {name}(uint64_t a, uint64_t outside, {}) {{\n    const uint64_t table[{tables}] = {{{}}};\n    uint64_t out = 0;\n    for (unsigned i = 0; i < 64; i += 8) {{\n        unsigned index = (a >> i) & 255;\n        uint64_t byte = index < {} ? table[index / 8] >> (index % 8 * 8) : outside >> i;\n        out |= (byte & 255) << i;\n    }}\n    return out;\n}}\n",
            parameters("t", tables),
            list("t", tables),
            8 * u32::from(tables)
        ),
        Operation::Gf2Affine(constant) => format!(
            "static inline {result} {name}(uint64_t a, uint64_t m) {{\n    uint64_t out = 0;\n    for (unsigned i = 0; i < 64; i += 8) {{\n        uint64_t x = (a >> i) & 255, y = 0;\n        for (unsigned bit = 0; bit < 8; ++bit) y |= (uint64_t)(__builtin_popcountll((m >> (8 * (7 - bit))) & x) & 1) << bit;\n        out |= (y ^ {constant}) << i;\n    }}\n    return out;\n}}\n"
        ),
        Operation::Compress {
            bits,
            parts,
            position,
        }
        | Operation::Expand {
            bits,
            parts,
            position,
        } => {
            let per_part = 64 / u32::from(bits);
            let (from, to) = if matches!(op, Operation::Compress { .. }) {
                ("lane", "count")
            } else {
                ("count", "lane")
            };
            format!(
                "static inline {result} {name}(uint64_t k, {}, uint64_t out) {{\n    const uint64_t source[{parts}] = {{{}}};\n    const uint64_t mask = UINT64_MAX >> {};\n    unsigned count = 0;\n    for (unsigned lane = 0; lane < {}; ++lane) {{\n        if (!((k >> lane) & 1)) continue;\n        if ({to} / {per_part} == {position}) {{\n            uint64_t value = (source[{from} / {per_part}] >> ({from} % {per_part} * {bits})) & mask;\n            unsigned place = {to} % {per_part} * {bits};\n            out = (out & ~(mask << place)) | (value << place);\n        }}\n        ++count;\n    }}\n    return out;\n}}\n",
                parameters("s", parts),
                list("s", parts),
                64 - bits,
                u32::from(parts) * per_part
            )
        }
        Operation::FromDecimal => format!(
            "static inline uint64_t {name}(uint64_t digits) {{\n    uint64_t out = 0;\n    for (unsigned place = 64; place > 0; place -= 4) out = out * 10 + (digits >> (place - 4) & 15);\n    return out;\n}}\n"
        ),
        Operation::ToDecimal => format!(
            "static inline uint64_t {name}(uint64_t value) {{\n    uint64_t out = 0;\n    for (unsigned place = 0; place < 64; place += 4, value /= 10) out |= value % 10 << place;\n    return out;\n}}\n"
        ),
        Operation::GatherBits | Operation::ScatterBits => {
            let (from, to) = if op == Operation::GatherBits {
                ("at", "low")
            } else {
                ("low", "at")
            };
            format!(
                "static inline {result} {name}(uint64_t a, uint64_t mask) {{\n    uint64_t out = 0;\n    unsigned low = 0;\n    for (unsigned at = 0; at < 64; ++at) {{\n        if ((mask >> at) & 1) {{\n            out |= ((a >> {from}) & 1) << {to};\n            ++low;\n        }}\n    }}\n    return out;\n}}\n"
            )
        }
        Operation::Crc32 { castagnoli, bits } => {
            let polynomial = if castagnoli {
                "0x82f63b78"
            } else {
                "0xedb88320"
            };
            format!(
                "static inline {result} {name}(uint32_t crc, uint64_t value) {{\n    for (unsigned i = 0; i < {bits}; ++i) {{\n        uint32_t bit = (crc ^ (uint32_t)(value >> i)) & 1;\n        crc = crc >> 1 ^ (bit ? {polynomial} : 0);\n    }}\n    return crc;\n}}\n"
            )
        }
        Operation::LaneMask(bits) => format!(
            "static inline {result} {name}(uint64_t a) {{\n    uint64_t out = 0;\n    for (unsigned i = 0; i < {}; ++i) {{\n        if ((a >> i) & 1) out |= (UINT64_MAX >> {}) << (i * {bits});\n    }}\n    return out;\n}}\n",
            64 / u32::from(bits),
            64 - bits
        ),
        _ => return None,
    })
}

/// One lane's result in 64-bit arithmetic, which holds every lane's
/// intermediate values but a 64-bit lane's high product.
fn lane_expression(lane: LaneOp, bits: u8) -> &'static str {
    match lane {
        LaneOp::Add => "x + y",
        LaneOp::Sub => "x - y",
        LaneOp::Mul => "x * y",
        LaneOp::Equal => "x == y ? mask : 0",
        LaneOp::GreaterSigned => "sx > sy ? mask : 0",
        LaneOp::GreaterUnsigned => "x > y ? mask : 0",
        LaneOp::GreaterEqualSigned => "sx >= sy ? mask : 0",
        LaneOp::GreaterEqualUnsigned => "x >= y ? mask : 0",
        LaneOp::MinSigned => "sx <= sy ? x : y",
        LaneOp::MinUnsigned => "x <= y ? x : y",
        LaneOp::MaxSigned => "sx >= sy ? x : y",
        LaneOp::MaxUnsigned => "x >= y ? x : y",
        LaneOp::ShiftLeft => "b < BITS ? x << b : 0",
        LaneOp::ShiftRight => "b < BITS ? x >> b : 0",
        LaneOp::ShiftRightSigned => "sx >> (b < BITS ? b : BITS - 1)",
        LaneOp::ShiftVariableUnsigned => {
            "(int8_t)y >= BITS || (int8_t)y <= -BITS ? 0 : ((int8_t)y >= 0 ? x << (int8_t)y : x >> -(int8_t)y)"
        }
        LaneOp::ShiftVariableSigned => {
            "(int8_t)y >= BITS ? 0 : ((int8_t)y >= 0 ? x << (int8_t)y : (uint64_t)(sx >> (-(int8_t)y < BITS ? -(int8_t)y : BITS - 1)))"
        }
        LaneOp::RotateLeft => "x << (y % BITS) | x >> 1 >> (BITS - 1 - y % BITS)",
        LaneOp::AddSaturatingSigned => {
            "sy > 0 && sx > high - sy ? high : (sy < 0 && sx < low - sy ? low : sx + sy)"
        }
        LaneOp::SubSaturatingSigned => {
            "sy < 0 && sx > high + sy ? high : (sy > 0 && sx < low + sy ? low : sx - sy)"
        }
        LaneOp::AddSaturatingUnsigned => "y > mask - x ? mask : x + y",
        LaneOp::SubSaturatingUnsigned => "x < y ? 0 : x - y",
        LaneOp::Average => "(x >> 1) + (y >> 1) + ((x | y) & 1)",
        LaneOp::MulHighSigned if bits == 64 => "((__int128)sx * sy) >> BITS",
        LaneOp::MulHighUnsigned if bits == 64 => "((unsigned __int128)x * y) >> BITS",
        LaneOp::MulHighSigned => "(sx * sy) >> BITS",
        LaneOp::MulHighUnsigned => "(x * y) >> BITS",
        LaneOp::MulCarryless | LaneOp::MulHighCarryless => {
            unreachable!("a product without carries takes a loop")
        }
        LaneOp::PopCount => "__builtin_popcountll(x)",
        LaneOp::CountLeadingZeros => "x ? __builtin_clzll(x) - (64 - BITS) : BITS",
    }
}

#[cfg(test)]
mod tests;
