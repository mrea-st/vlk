use super::support::guarded;
use std::collections::BTreeMap;
use vlk_ir::ir::{Expr, FunctionIr, LaneOp, Operation};
mod aes;
mod float_bits;

pub(super) const VALUE_DEFINITION: &str = "struct vlk_vector { union { uint64_t u64; int64_t s64; uint32_t u32; int32_t s32; uint16_t u16; int16_t s16; uint8_t u8; int8_t s8; float f32; double f64; } low, high; };\n\n";

/// The name of the function the output defines for `op`, in the `vlk_`
/// namespace the program's own names do not use.
pub(super) fn name(op: Operation) -> String {
    format!("vlk_{}", vlk_ir::ir::operation_name(op))
}

/// The definitions of the functions `code` calls for the operations in `ir`.
pub(super) fn definitions(ir: &FunctionIr, code: &str) -> Vec<super::unit::Definition> {
    fn collect(expr: &Expr, found: &mut BTreeMap<String, String>) {
        if let Expr::Apply { op, .. } = expr
            && let Some(body) = definition(*op)
        {
            found.insert(name(*op), body);
        }
        for child in vlk_ir::ir::visit::children(expr) {
            collect(child, found);
        }
    }
    let mut found = BTreeMap::new();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        for value in stmt.operands() {
            collect(value, &mut found);
        }
    }
    for (name, body) in super::expr::extended::HELPERS {
        found.insert(name.to_owned(), guarded(name, body));
    }
    let called: rustc_hash::FxHashSet<&str> = super::function::code_names(code).collect();
    found
        .into_iter()
        .filter(|(name, _)| called.contains(name.as_str()))
        .map(|(_, body)| super::unit::Definition::helper(body.trim_end()))
        .collect()
}

fn definition(op: Operation) -> Option<String> {
    match op {
        Operation::Aes { round, high } => return Some(aes::definition(round, high)),
        Operation::HalfToFloat(_) | Operation::FloatToHalf(_) => return float_bits::half(op),
        Operation::ExtendSignificand(_) | Operation::ExtendTop(_) | Operation::RoundExtended(_) => {
            return float_bits::extended(op);
        }
        Operation::Extended(op) => return float_bits::extended_operation(op),
        Operation::FloatExtreme { .. } => return float_bits::extreme(op),
        Operation::ReciprocalEstimate { .. } => return float_bits::estimate(op),
        _ => {}
    }
    if let Some(body) = table_definition(op) {
        return Some(guarded(&name(op), &body));
    }
    let name = name(op);
    let (bits, body) = match op {
        Operation::Lanes(LaneOp::Add, 64) => return None,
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
        "static inline uint64_t {name}({parameters}) {{\n    const uint64_t mask = UINT64_MAX >> {};\n    uint64_t out = 0;\n{body}    return out;\n}}\n",
        64 - bits
    );
    Some(guarded(&name, &body))
}

/// The definitions of the operations on more than two halves, or on a
/// constant: permutes, lookups, GF(2) affine maps, compression and lane masks.
fn table_definition(op: Operation) -> Option<String> {
    let name = name(op);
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
        Operation::Permute { bits, tables } => {
            let count = u32::from(tables) * 64 / u32::from(bits);
            format!(
                "static inline uint64_t {name}(uint64_t a, {}) {{\n    const uint64_t table[{tables}] = {{{}}};\n    uint64_t out = 0;\n    for (unsigned i = 0; i < 64; i += {bits}) {{\n        unsigned chosen = (unsigned)((a >> i) & {}) * {bits};\n        out |= ((table[chosen / 64] >> (chosen % 64)) & (UINT64_MAX >> {})) << i;\n    }}\n    return out;\n}}\n",
                parameters("t", tables),
                list("t", tables),
                count - 1,
                64 - bits
            )
        }
        Operation::Lookup { tables } => format!(
            "static inline uint64_t {name}(uint64_t a, uint64_t outside, {}) {{\n    const uint64_t table[{tables}] = {{{}}};\n    uint64_t out = 0;\n    for (unsigned i = 0; i < 64; i += 8) {{\n        unsigned index = (a >> i) & 255;\n        uint64_t byte = index < {} ? table[index / 8] >> (index % 8 * 8) : outside >> i;\n        out |= (byte & 255) << i;\n    }}\n    return out;\n}}\n",
            parameters("t", tables),
            list("t", tables),
            8 * u32::from(tables)
        ),
        Operation::Gf2Affine(constant) => format!(
            "static inline uint64_t {name}(uint64_t a, uint64_t m) {{\n    uint64_t out = 0;\n    for (unsigned i = 0; i < 64; i += 8) {{\n        uint64_t x = (a >> i) & 255, y = 0;\n        for (unsigned bit = 0; bit < 8; ++bit) y |= (uint64_t)(__builtin_popcountll((m >> (8 * (7 - bit))) & x) & 1) << bit;\n        out |= (y ^ {constant}) << i;\n    }}\n    return out;\n}}\n"
        ),
        Operation::Compress {
            bits,
            parts,
            position,
        } => {
            let per_part = 64 / u32::from(bits);
            format!(
                "static inline uint64_t {name}(uint64_t k, {}, uint64_t fallback) {{\n    const uint64_t source[{parts}] = {{{}}};\n    const uint64_t mask = UINT64_MAX >> {};\n    uint64_t out = 0;\n    unsigned found = 0;\n    for (unsigned lane = 0; lane < {}; ++lane) {{\n        if (lane >= 64 || !((k >> lane) & 1)) continue;\n        if (found / {per_part} == {position}) out |= ((source[lane / {per_part}] >> ((lane % {per_part}) * {bits})) & mask) << ((found % {per_part}) * {bits});\n        ++found;\n    }}\n    for (unsigned lane = 0; lane < {per_part}; ++lane) {{\n        if ({} + lane >= found) out |= ((fallback >> (lane * {bits})) & mask) << (lane * {bits});\n    }}\n    return out;\n}}\n",
                parameters("s", parts),
                list("s", parts),
                64 - bits,
                u32::from(parts) * per_part,
                u32::from(position) * per_part
            )
        }
        Operation::GatherBits | Operation::ScatterBits => {
            let (from, to) = if op == Operation::GatherBits {
                ("at", "low")
            } else {
                ("low", "at")
            };
            format!(
                "static inline uint64_t {name}(uint64_t a, uint64_t mask) {{\n    uint64_t out = 0;\n    unsigned low = 0;\n    for (unsigned at = 0; at < 64; ++at) {{\n        if ((mask >> at) & 1) {{\n            out |= ((a >> {from}) & 1) << {to};\n            ++low;\n        }}\n    }}\n    return out;\n}}\n"
            )
        }
        Operation::Crc32 { castagnoli, bits } => {
            let polynomial = if castagnoli {
                "0x82f63b78"
            } else {
                "0xedb88320"
            };
            format!(
                "static inline uint32_t {name}(uint32_t crc, uint64_t value) {{\n    for (unsigned i = 0; i < {bits}; ++i) {{\n        uint32_t bit = (crc ^ (uint32_t)(value >> i)) & 1;\n        crc = crc >> 1 ^ (bit ? {polynomial} : 0);\n    }}\n    return crc;\n}}\n"
            )
        }
        Operation::LaneMask(bits) => format!(
            "static inline uint64_t {name}(uint64_t a) {{\n    uint64_t out = 0;\n    for (unsigned i = 0; i < {}; ++i) {{\n        if ((a >> i) & 1) out |= (UINT64_MAX >> {}) << (i * {bits});\n    }}\n    return out;\n}}\n",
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
        LaneOp::PopCount => "__builtin_popcountll(x)",
        LaneOp::CountLeadingZeros => "x ? __builtin_clzll(x) - (64 - BITS) : BITS",
    }
}

#[cfg(test)]
mod tests {
    use vlk_ir::ir::{LaneOp, Operation};

    #[test]
    fn a_checksum_step_is_defined_where_it_is_called() {
        use vlk_ir::ir::{Expr, FunctionIr, Stmt};
        let op = Operation::Crc32 {
            castagnoli: true,
            bits: 32,
        };
        let value = Expr::apply(op, vec![Expr::reg(7, 64), Expr::reg(6, 64)]);
        let ir = FunctionIr::single_block(vlk_base::target::Isa::X86_64, vec![Stmt::ret(value)]);
        let name = super::name(op);
        let definitions: super::super::unit::Definitions =
            super::definitions(&ir, &format!("return {name}(a0, a1);"))
                .into_iter()
                .collect();
        let definitions = definitions.texts();
        assert!(
            definitions.contains(&format!("static inline uint32_t {name}(")),
            "{definitions}"
        );
    }

    #[test]
    fn lane_helpers_need_no_128_bit_integers_below_64_bit_lanes() {
        use LaneOp::*;
        for lane in [
            Sub,
            Mul,
            Equal,
            GreaterSigned,
            GreaterUnsigned,
            GreaterEqualSigned,
            GreaterEqualUnsigned,
            MinSigned,
            MinUnsigned,
            MaxSigned,
            MaxUnsigned,
            ShiftLeft,
            ShiftRight,
            ShiftRightSigned,
            ShiftVariableUnsigned,
            ShiftVariableSigned,
            AddSaturatingSigned,
            AddSaturatingUnsigned,
            SubSaturatingSigned,
            SubSaturatingUnsigned,
            Average,
            MulHighSigned,
            MulHighUnsigned,
            PopCount,
            CountLeadingZeros,
        ] {
            for bits in [8, 16, 32] {
                let definition =
                    super::definition(Operation::Lanes(lane, bits)).expect("a lane helper");
                assert!(!definition.contains("__int128"), "{definition}");
            }
        }
    }
}
