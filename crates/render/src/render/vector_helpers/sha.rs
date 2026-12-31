use super::{guarded, name, result};
use vlk_ir::ir::{Operation, Sha1Function};

/// The declarations of the 32-bit `names`, two in each of `halves`.
fn split(names: &[&str], halves: &[&str]) -> String {
    let words = halves.iter().flat_map(|half| {
        [
            format!("(uint32_t){half}"),
            format!("(uint32_t)({half} >> 32)"),
        ]
    });
    let declared: Vec<_> = names
        .iter()
        .zip(words)
        .map(|(name, word)| format!("{name} = {word}"))
        .collect();
    format!("    uint32_t {};\n", declared.join(", "))
}

pub(super) fn sha1(op: Operation, function: Sha1Function, high: bool) -> String {
    let (name, result) = (name(op), result(op));
    let state = split(&["a", "b", "c", "d"], &["ab", "cd"]);
    let mixed = match function {
        Sha1Function::Choose => "(b & c) | (~b & d)",
        Sha1Function::Parity => "b ^ c ^ d",
        Sha1Function::Majority => "(b & c) | (b & d) | (c & d)",
    };
    let (first, second) = if high { ("c", "d") } else { ("a", "b") };
    let body = format!(
        "static inline {result} {name}(uint64_t ab, uint64_t cd, uint64_t last, uint64_t first, uint64_t second) {{\n{state}    uint32_t e = (uint32_t)last;\n    for (unsigned i = 0; i < 4; ++i) {{\n        uint32_t word = (uint32_t)((i < 2 ? first : second) >> (32 * (i % 2)));\n        uint32_t next = (a << 5 | a >> 27) + ({mixed}) + e + word;\n        e = d;\n        d = c;\n        c = b << 30 | b >> 2;\n        b = a;\n        a = next;\n    }}\n    return (uint64_t){second} << 32 | {first};\n}}\n"
    );
    guarded(&name, &body)
}

pub(super) fn sha256(op: Operation, rounds: u8, part: u8) -> String {
    let (name, result) = (name(op), result(op));
    let names = ["a", "b", "c", "d", "e", "f", "g", "h"];
    let state = split(&names, &["ab", "cd", "ef", "gh"]);
    let (words, word) = if rounds == 2 {
        ("uint64_t first", "first")
    } else {
        (
            "uint64_t first, uint64_t second",
            "(i < 2 ? first : second)",
        )
    };
    let part = 2 * usize::from(part);
    let (first, second) = (names[part], names[part + 1]);
    let turned = |x: &str, counts: [u32; 3]| {
        counts
            .map(|count| format!("({x} >> {count} | {x} << {})", 32 - count))
            .join(" ^ ")
    };
    let body = format!(
        "static inline {result} {name}(uint64_t ab, uint64_t cd, uint64_t ef, uint64_t gh, {words}) {{\n{state}    for (unsigned i = 0; i < {rounds}; ++i) {{\n        uint32_t word = (uint32_t)({word} >> (32 * (i % 2)));\n        uint32_t x = h + ({}) + ((e & f) ^ (~e & g)) + word;\n        uint32_t y = ({}) + ((a & b) ^ (a & c) ^ (b & c));\n        h = g;\n        g = f;\n        f = e;\n        e = d + x;\n        d = c;\n        c = b;\n        b = a;\n        a = x + y;\n    }}\n    return (uint64_t){second} << 32 | {first};\n}}\n",
        turned("e", [6, 11, 25]),
        turned("a", [2, 13, 22]),
    );
    guarded(&name, &body)
}
