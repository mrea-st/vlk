//! The text of an instruction, as the text format writes it.

use super::decode::{BlockType, Op};
use vlk_loader::loader::wasm::ValType;

/// A float as its exact hexadecimal form, `0x1.8p1` for 3.
fn hex_float(bits: u64, fraction_bits: u32, exponent_bits: u32) -> String {
    let sign = if bits >> (fraction_bits + exponent_bits) & 1 == 1 {
        "-"
    } else {
        ""
    };
    let fraction = bits & ((1 << fraction_bits) - 1);
    let biased = (bits >> fraction_bits) & ((1 << exponent_bits) - 1);
    let bias = (1i64 << (exponent_bits - 1)) - 1;
    if biased == (1 << exponent_bits) - 1 {
        return if fraction == 0 {
            format!("{sign}inf")
        } else {
            format!("{sign}nan:0x{fraction:x}")
        };
    }
    let (lead, exponent) = match (biased, fraction) {
        (0, 0) => (0, 0),
        (0, _) => (0, 1 - bias),
        _ => (1, biased as i64 - bias),
    };
    // The fraction in whole hexadecimal digits, without the trailing zeros.
    let padded = fraction << ((4 - fraction_bits % 4) % 4);
    let digits = format!(
        "{padded:0width$x}",
        width = fraction_bits.div_ceil(4) as usize
    );
    let digits = digits.trim_end_matches('0');
    let point = if digits.is_empty() { "" } else { "." };
    format!("{sign}0x{lead}{point}{digits}p{exponent}")
}

fn value_type(ty: ValType) -> &'static str {
    match ty {
        ValType::I32 => "i32",
        ValType::I64 => "i64",
        ValType::F32 => "f32",
        ValType::F64 => "f64",
        ValType::V128 => "v128",
        ValType::Ref => "ref",
    }
}

fn block(name: &str, ty: BlockType) -> String {
    match ty {
        BlockType::Empty => name.to_owned(),
        BlockType::Value(ty) => format!("{name} {}", value_type(ty)),
        BlockType::Type(index) => format!("{name} (type {index})"),
    }
}

/// The text of `op`; an access to memory shows its offset.
#[must_use]
pub fn text(op: &Op) -> String {
    match op {
        Op::Entry { locals, params } => {
            let declared: Vec<&str> = locals[*params..].iter().map(|ty| value_type(*ty)).collect();
            if declared.is_empty() {
                String::new()
            } else {
                format!(".local {}", declared.join(", "))
            }
        }
        Op::Stop => String::new(),
        Op::Unreachable => "unreachable".to_owned(),
        Op::Nop => "nop".to_owned(),
        Op::Block(ty) => block("block", *ty),
        Op::Loop(ty) => block("loop", *ty),
        Op::If(ty) => block("if", *ty),
        Op::Else => "else".to_owned(),
        Op::End => "end".to_owned(),
        Op::Br(depth) => format!("br {depth}"),
        Op::BrIf(depth) => format!("br_if {depth}"),
        Op::BrTable(cases, default) => {
            let labels: Vec<String> = cases.iter().chain([default]).map(u32::to_string).collect();
            format!("br_table {{{}}}", labels.join(", "))
        }
        Op::Return => "return".to_owned(),
        Op::Call(function) => format!("call {function}"),
        Op::CallIndirect(ty, table) => format!("call_indirect {table} (type {ty})"),
        Op::ReturnCall(function) => format!("return_call {function}"),
        Op::ReturnCallIndirect(ty, table) => format!("return_call_indirect {table} (type {ty})"),
        Op::Drop => "drop".to_owned(),
        Op::Select => "select".to_owned(),
        Op::LocalGet(local) => format!("local.get {local}"),
        Op::LocalSet(local) => format!("local.set {local}"),
        Op::LocalTee(local) => format!("local.tee {local}"),
        Op::GlobalGet(global) => format!("global.get {global}"),
        Op::GlobalSet(global) => format!("global.set {global}"),
        Op::I32Const(value) => format!("i32.const {value}"),
        Op::I64Const(value) => format!("i64.const {value}"),
        Op::F32Const(bits) => format!("f32.const {}", hex_float(u64::from(*bits), 23, 8)),
        Op::F64Const(bits) => format!("f64.const {}", hex_float(*bits, 52, 11)),
        Op::Plain(row, immediates) => {
            let immediates: Vec<String> = immediates.iter().map(u32::to_string).collect();
            format!("{} {}", row.name, immediates.join(", "))
                .trim_end()
                .to_owned()
        }
        Op::RefNull => "ref.null".to_owned(),
        Op::RefFunc(function) => format!("ref.func {function}"),
    }
}

#[cfg(test)]
mod tests {
    use super::{Op, hex_float, text};

    #[test]
    fn a_branch_table_lists_its_default_last() {
        let table = |cases: &[u32]| text(&Op::BrTable(cases.into(), 2));
        assert_eq!(table(&[]), "br_table {2}");
        assert_eq!(table(&[0, 1]), "br_table {0, 1, 2}");
    }

    #[test]
    fn floats_are_written_exactly_in_hexadecimal() {
        let double = |value: f64| hex_float(value.to_bits(), 52, 11);
        let single = |value: f32| hex_float(u64::from(value.to_bits()), 23, 8);
        assert_eq!(double(0.0), "0x0p0");
        assert_eq!(double(2.0), "0x1p1");
        assert_eq!(double(3.0), "0x1.8p1");
        assert_eq!(double(-0.1), "-0x1.999999999999ap-4");
        assert_eq!(double(f64::from_bits(1)), "0x0.0000000000001p-1022");
        assert_eq!(double(f64::INFINITY), "inf");
        assert_eq!(single(1.5), "0x1.8p0");
        assert_eq!(single(0.1), "0x1.99999ap-4");
        assert_eq!(single(-f32::INFINITY), "-inf");
    }
}
