//! Comparisons of two strings of up to 16 bytes.

use vlk_ir::ir::{Inverted, StringRelation, StringsCompared};
use vlk_types::types::type_of;

pub(super) fn definition(name: &str, of: StringsCompared) -> String {
    let (bits, elements) = (of.bits, of.elements());
    let per_slot = 64 / bits;
    let ty = type_of(bits / 8, of.signed);
    let element = |string: &str, index: &str| {
        format!("({ty})({string}[({index}) / {per_slot}] >> (({index}) % {per_slot} * {bits}))")
    };
    let (a, b) = (element("a", "i"), element("b", "at"));
    let found = match of.relation {
        StringRelation::Any => format!(
            "        for (unsigned i = 0; i < a_length; ++i) holds |= at < b_length && {a} == {b};\n"
        ),
        StringRelation::Ranges => format!(
            "        for (unsigned i = 0; i + 1 < a_length; i += 2) holds |= at < b_length && {a} <= {b} && {b} <= {};\n",
            element("a", "i + 1")
        ),
        StringRelation::Each => format!(
            "        holds = at < a_length && at < b_length ? {} == {b} : at >= a_length && at >= b_length;\n",
            element("a", "at")
        ),
        StringRelation::Within => format!(
            "        holds = 1;\n        for (unsigned i = 0; i < a_length && at + i < {elements}; ++i) holds &= at + i < b_length && {a} == {};\n",
            element("b", "at + i")
        ),
    };
    let inverted = match of.inverted {
        Inverted::Never => "",
        Inverted::Always => "        holds = !holds;\n",
        Inverted::InString => "        if (at < b_length) holds = !holds;\n",
    };
    format!(
        "static inline uint64_t {name}(uint64_t a0, uint64_t a1, uint64_t a_length, uint64_t b0, uint64_t b1, uint64_t b_length) {{\n    const uint64_t a[2] = {{a0, a1}}, b[2] = {{b0, b1}};\n    uint64_t out = 0;\n    for (unsigned at = 0; at < {elements}; ++at) {{\n        int holds = 0;\n{found}{inverted}        out |= (uint64_t)holds << at;\n    }}\n    return out;\n}}\n"
    )
}
