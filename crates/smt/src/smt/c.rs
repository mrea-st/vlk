//! What printed C means, read from the compiler's typed syntax tree
//! (`-Xclang -ast-dump=json`) as bit-vector terms with the conditions under which the C
//! standard defines them. The model is written from the standard and reads nothing of the
//! renderer, so a renderer error cannot appear on both sides of a comparison.
//!
//! It covers straight-line scalar integer functions: parameters, locals, assignments,
//! `if`, `return`, integer arithmetic, comparisons and logic, casts, the conditional
//! operator, the bit-counting builtins, and reads of memory through addresses held in
//! integers, from the array `memory`, least significant byte first. Anything else is an
//! error, so a construct it does not model is never taken as checked.

use serde_json::Value as Json;
use std::collections::BTreeMap;

/// A function's returned value, extended to 64 bits as its type says, and when C defines
/// it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Meaning {
    pub name: String,
    pub term: String,
    pub defined: String,
}

/// The symbols the parameters enter as, in order: 64-bit registers.
const PARAMETERS: [&str; 3] = ["r7", "r6", "r2"];

/// The meaning of each function of `source` named in `names`.
///
/// # Errors
///
/// When the compiler rejects the source, a named function is missing, or a function uses
/// a construct the model does not cover.
pub fn meanings(source: &str, names: &[&str]) -> Result<Vec<Meaning>, String> {
    use std::io::Write as _;
    let mut child = std::process::Command::new("clang")
        .args([
            "-x",
            "c",
            "-std=c11",
            "-Werror=implicit-function-declaration",
            "-Xclang",
            "-ast-dump=json",
            "-fsyntax-only",
            "-",
        ])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .map_err(|error| format!("start the C compiler: {error}"))?;
    let mut stdin = child.stdin.take().ok_or("the compiler's input")?;
    let writing = std::thread::scope(|scope| {
        let writer = scope.spawn(move || stdin.write_all(source.as_bytes()));
        let output = child.wait_with_output();
        (writer.join(), output)
    });
    let output = match writing {
        (Ok(Ok(())), Ok(output)) => output,
        (_, Err(error)) | (Ok(Err(error)), _) => return Err(format!("run the compiler: {error}")),
        (Err(_), _) => return Err("write the source to the compiler".to_owned()),
    };
    if !output.status.success() {
        return Err(String::from_utf8_lossy(&output.stderr).into_owned());
    }
    let tree: Json = serde_json::from_slice(&output.stdout).map_err(|error| error.to_string())?;
    let mut found = Vec::new();
    for node in children(&tree) {
        let Some(name) = node["name"].as_str() else {
            continue;
        };
        if node["kind"] != "FunctionDecl" || !names.contains(&name) {
            continue;
        }
        found.push(function(node).map_err(|error| format!("{name}: {error}"))?);
    }
    if found.len() != names.len() {
        return Err("the compiler did not return every requested function".to_owned());
    }
    Ok(found)
}

fn function(node: &Json) -> Result<Meaning, String> {
    let mut values = BTreeMap::new();
    for child in children(node) {
        if child["kind"] == "ParmVarDecl" {
            let symbol = PARAMETERS
                .get(values.len())
                .ok_or("more parameters than the model has symbols")?;
            values.insert(text(&child["name"])?.to_owned(), (*symbol).to_owned());
        }
    }
    let body = children(node).last().ok_or("no body")?;
    if body["kind"] != "CompoundStmt" {
        return Err("expected a function body".to_owned());
    }
    let (term, defined) = statements(children(body), &values, "true")?;
    Ok(Meaning {
        name: text(&node["name"])?.to_owned(),
        term,
        defined,
    })
}

fn children(node: &Json) -> &[Json] {
    node["inner"].as_array().map_or(&[], Vec::as_slice)
}

fn text(value: &Json) -> Result<&str, String> {
    value
        .as_str()
        .ok_or_else(|| format!("expected text: {value}"))
}

/// A C integer type: its bits and whether it is signed.
fn integer_type(node: &Json) -> Result<(u32, bool), String> {
    let ty = &node["type"];
    let spelled = ty["desugaredQualType"]
        .as_str()
        .or_else(|| ty["qualType"].as_str())
        .ok_or("an expression without a type")?
        .replace("const ", "");
    if spelled == "_Bool" {
        return Ok((1, false));
    }
    for (prefix, signed) in [("uint", false), ("int", true)] {
        if let Some(bits) = spelled
            .strip_prefix(prefix)
            .and_then(|rest| rest.strip_suffix("_t"))
            .and_then(|bits| bits.parse().ok())
            .filter(|bits| [8, 16, 32, 64, 128].contains(bits))
        {
            return Ok((bits, signed));
        }
    }
    let signed = !spelled.starts_with("unsigned ");
    let plain = spelled
        .strip_prefix("unsigned ")
        .or_else(|| spelled.strip_prefix("signed "))
        .unwrap_or(&spelled);
    let bits = match plain {
        "char" => 8,
        "short" => 16,
        "int" => 32,
        "long" | "long long" => 64,
        "__int128" => 128,
        _ => return Err(format!("unsupported C integer type: {spelled}")),
    };
    Ok((bits, signed))
}

/// `value` modulo 2^`bits` as a bit-vector constant.
fn bv(value: i128, bits: u32) -> String {
    let wrapped = if bits >= 128 {
        value.cast_unsigned()
    } else {
        value.cast_unsigned() & ((1u128 << bits) - 1)
    };
    format!("(_ bv{wrapped} {bits})")
}

fn cast(term: &str, old: u32, new: u32, signed: bool) -> String {
    if old > new {
        format!("((_ extract {} 0) {term})", new - 1)
    } else if old < new {
        let extension = if signed { "sign_extend" } else { "zero_extend" };
        format!("((_ {extension} {}) {term})", new - old)
    } else {
        term.to_owned()
    }
}

fn truth(term: &str, bits: u32) -> String {
    format!("(not (= {term} {}))", bv(0, bits))
}

fn boolean(test: &str, bits: u32) -> String {
    format!("(ite {test} {} {})", bv(1, bits), bv(0, bits))
}

/// The least and greatest values `node` can take, from its type and literal values; none
/// for an unsigned 128-bit type, whose greatest value has no signed 128-bit form.
fn bounds(node: &Json) -> Result<Option<(i128, i128)>, String> {
    let (bits, signed) = integer_type(node)?;
    let full = match (bits, signed) {
        (128, true) => Some((i128::MIN, i128::MAX)),
        (128, false) => None,
        (_, true) => Some((-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1)),
        (_, false) => Some((0, (1i128 << bits) - 1)),
    };
    let kind = &node["kind"];
    if kind == "IntegerLiteral" {
        let value = literal(node)?;
        return Ok(Some((value, value)));
    }
    if kind == "ParenExpr" || kind == "ConstantExpr" {
        return bounds(first(node)?);
    }
    if (kind == "ImplicitCastExpr" || kind == "CStyleCastExpr")
        && let Some(inner) = bounds(first(node)?)?
        && full.is_some_and(|full| full.0 <= inner.0 && inner.1 <= full.1)
    {
        return Ok(Some(inner));
    }
    Ok(full)
}

fn literal(node: &Json) -> Result<i128, String> {
    text(&node["value"])?
        .parse()
        .map_err(|error| format!("an integer literal: {error}"))
}

fn first(node: &Json) -> Result<&Json, String> {
    children(node)
        .first()
        .ok_or_else(|| "an operand".to_owned())
}

fn cast_kind(node: &Json) -> &str {
    node["castKind"].as_str().unwrap_or_default()
}

/// A pointer as its 64-bit address and when it is defined. C compilers convert an
/// integer to one as to a 64-bit integer, extending it as its type says.
fn pointer(node: &Json, values: &BTreeMap<String, String>) -> Result<(String, String), String> {
    let kind = text(&node["kind"])?;
    match (kind, cast_kind(node)) {
        ("ParenExpr", _) => pointer(first(node)?, values),
        ("DeclRefExpr", _) => Ok((variable(node, values)?.to_owned(), "true".to_owned())),
        ("ImplicitCastExpr" | "CStyleCastExpr", "IntegralToPointer") => {
            let (term, bits, signed, defined) = expression(first(node)?, values)?;
            Ok((cast(&term, bits, 64, signed), defined))
        }
        ("ImplicitCastExpr" | "CStyleCastExpr", "BitCast" | "NoOp" | "LValueToRValue") => {
            pointer(first(node)?, values)
        }
        (kind, cast) => Err(format!("unsupported C pointer: {kind} {cast}")),
    }
}

fn variable<'v>(node: &Json, values: &'v BTreeMap<String, String>) -> Result<&'v str, String> {
    let name = text(&node["referencedDecl"]["name"])?;
    values
        .get(name)
        .map(String::as_str)
        .ok_or_else(|| format!("unknown variable {name}"))
}

/// An expression's term, its bits, whether its type is signed, and when it is defined.
type Typed = (String, u32, bool, String);

fn expression(node: &Json, values: &BTreeMap<String, String>) -> Result<Typed, String> {
    let kind = text(&node["kind"])?;
    let inner = children(node);
    if kind == "UnaryOperator" && node["opcode"] == "*" {
        // Memory holds the least significant byte of a value first.
        let (address, defined) = pointer(first(node)?, values)?;
        let (bits, signed) = integer_type(node)?;
        let mut term = String::new();
        for index in 0..bits / 8 {
            let byte = format!(
                "(select memory (bvadd {address} {}))",
                bv(i128::from(index), 64)
            );
            term = if index == 0 {
                byte
            } else {
                format!("(concat {byte} {term})")
            };
        }
        return Ok((term, bits, signed, defined));
    }
    if matches!(kind, "ImplicitCastExpr" | "CStyleCastExpr")
        && cast_kind(node) == "PointerToIntegral"
    {
        let (address, defined) = pointer(first(node)?, values)?;
        let (bits, signed) = integer_type(node)?;
        return Ok((cast(&address, 64, bits, false), bits, signed, defined));
    }
    if kind == "CallExpr" {
        return builtin(node, values);
    }
    let (bits, signed) = integer_type(node)?;
    match kind {
        "IntegerLiteral" => Ok((bv(literal(node)?, bits), bits, signed, "true".to_owned())),
        "DeclRefExpr" => Ok((
            cast(variable(node, values)?, 64, bits, false),
            bits,
            signed,
            "true".to_owned(),
        )),
        "ParenExpr" | "ConstantExpr" => expression(first(node)?, values),
        "ImplicitCastExpr" | "CStyleCastExpr" => {
            let (term, old, sign, defined) = expression(first(node)?, values)?;
            let term = if cast_kind(node) == "IntegralToBoolean" {
                boolean(&truth(&term, old), bits)
            } else {
                cast(&term, old, bits, sign)
            };
            Ok((term, bits, signed, defined))
        }
        "ConditionalOperator" => {
            let [condition, then, els] = inner else {
                return Err("a conditional operator of three operands".to_owned());
            };
            let (condition, condition_bits, _, condition_defined) = expression(condition, values)?;
            let (then, _, _, then_defined) = expression(then, values)?;
            let (els, _, _, els_defined) = expression(els, values)?;
            let test = truth(&condition, condition_bits);
            Ok((
                format!("(ite {test} {then} {els})"),
                bits,
                signed,
                format!("(and {condition_defined} (ite {test} {then_defined} {els_defined}))"),
            ))
        }
        "UnaryOperator" => {
            let (term, operand_bits, _, mut defined) = expression(first(node)?, values)?;
            let term = match text(&node["opcode"])? {
                "!" => {
                    return Ok((
                        format!(
                            "(ite {} {} {})",
                            truth(&term, operand_bits),
                            bv(0, bits),
                            bv(1, bits)
                        ),
                        bits,
                        signed,
                        defined,
                    ));
                }
                "-" => {
                    if signed {
                        defined = format!(
                            "(and {defined} (not (= {term} {})))",
                            bv(minimum(bits), bits)
                        );
                    }
                    format!("(bvneg {term})")
                }
                "~" => format!("(bvnot {term})"),
                "+" => term,
                opcode => return Err(format!("unsupported unary C operator: {opcode}")),
            };
            Ok((term, bits, signed, defined))
        }
        "BinaryOperator" => binary(node, bits, signed, values),
        kind => Err(format!("unsupported C syntax: {kind}")),
    }
}

fn minimum(bits: u32) -> i128 {
    if bits >= 128 {
        i128::MIN
    } else {
        1i128 << (bits - 1)
    }
}

fn builtin(node: &Json, values: &BTreeMap<String, String>) -> Result<Typed, String> {
    let inner = children(node);
    let mut callee = first(node)?;
    while let Some(next) = children(callee).first() {
        callee = next;
    }
    let name = text(&callee["referencedDecl"]["name"])?;
    let (operand, width, _, mut defined) =
        expression(inner.get(1).ok_or("a builtin's operand")?, values)?;
    if name.starts_with("__builtin_bitreverse") {
        let mut term = format!("((_ extract 0 0) {operand})");
        for index in 1..width {
            term = format!("(concat {term} ((_ extract {index} {index}) {operand}))");
        }
        return Ok((term, width, false, defined));
    }
    let leading = name.starts_with("__builtin_clz");
    if !leading && !name.starts_with("__builtin_ctz") {
        return Err(format!("unsupported C call: {name}"));
    }
    let (bits, signed) = integer_type(node)?;
    let mut result = bv(i128::from(width), bits);
    for index in 0..width {
        let bit = if leading { index } else { width - 1 - index };
        result = format!(
            "(ite (= ((_ extract {bit} {bit}) {operand}) #b1) {} {result})",
            bv(i128::from(width - 1 - index), bits)
        );
    }
    if name.ends_with('g') {
        if integer_type(&inner[1])?.1 {
            return Err(format!("{name} of a signed operand"));
        }
        let (fallback, fallback_bits, fallback_signed, fallback_defined) =
            expression(inner.get(2).ok_or("a fallback operand")?, values)?;
        let fallback = cast(&fallback, fallback_bits, bits, fallback_signed);
        result = format!("(ite (= {operand} {}) {fallback} {result})", bv(0, width));
        defined = format!("(and {defined} {fallback_defined})");
    } else {
        defined = format!("(and {defined} {})", truth(&operand, width));
    }
    Ok((result, bits, signed, defined))
}

fn binary(
    node: &Json,
    bits: u32,
    signed: bool,
    values: &BTreeMap<String, String>,
) -> Result<Typed, String> {
    let [lhs, rhs] = children(node) else {
        return Err("a binary operator of two operands".to_owned());
    };
    let (a, a_bits, a_signed, a_defined) = expression(lhs, values)?;
    let (b, b_bits, _, b_defined) = expression(rhs, values)?;
    let opcode = text(&node["opcode"])?;
    let mut defined = format!("(and {a_defined} {b_defined})");
    match opcode {
        "&&" | "||" => {
            let (a_true, b_true) = (truth(&a, a_bits), truth(&b, b_bits));
            let (result, defined) = if opcode == "&&" {
                (
                    format!("(and {a_true} {b_true})"),
                    format!("(and {a_defined} (ite {a_true} {b_defined} true))"),
                )
            } else {
                (
                    format!("(or {a_true} {b_true})"),
                    format!("(and {a_defined} (ite {a_true} true {b_defined}))"),
                )
            };
            return Ok((boolean(&result, bits), bits, signed, defined));
        }
        "==" | "!=" | "<" | ">" | "<=" | ">=" => {
            if a_bits != b_bits {
                return Err(format!(
                    "{opcode} of operands of {a_bits} and {b_bits} bits"
                ));
            }
            let sign = if a_signed { "s" } else { "u" };
            let result = match opcode {
                "==" => format!("(= {a} {b})"),
                "!=" => format!("(not (= {a} {b}))"),
                "<" => format!("(bv{sign}lt {a} {b})"),
                ">" => format!("(bv{sign}gt {a} {b})"),
                "<=" => format!("(bv{sign}le {a} {b})"),
                _ => format!("(bv{sign}ge {a} {b})"),
            };
            return Ok((boolean(&result, bits), bits, signed, defined));
        }
        "<<" | ">>" => {
            let in_range = format!(
                "(and (bvuge {b} {}) (bvult {b} {}))",
                bv(0, b_bits),
                bv(i128::from(bits), b_bits)
            );
            let count = cast(&b, b_bits, bits, false);
            let operator = match (opcode, signed) {
                ("<<", _) => "bvshl",
                (_, true) => "bvashr",
                _ => "bvlshr",
            };
            let result = format!("({operator} {a} {count})");
            defined = format!("(and {defined} {in_range})");
            if signed && opcode == "<<" {
                let wide = format!(
                    "(bvshl ((_ zero_extend {bits}) {a}) ((_ zero_extend {bits}) {count}))"
                );
                defined = format!(
                    "(and {defined} (bvsge {a} {}) (= {wide} ((_ sign_extend {bits}) {result})))",
                    bv(0, bits)
                );
            }
            return Ok((result, bits, signed, defined));
        }
        _ => {}
    }
    if a_bits != bits || b_bits != bits {
        return Err(format!(
            "{opcode} of operands of {a_bits} and {b_bits} bits"
        ));
    }
    let operator = match (opcode, signed) {
        ("+", _) => "bvadd",
        ("-", _) => "bvsub",
        ("*", _) => "bvmul",
        ("&", _) => "bvand",
        ("|", _) => "bvor",
        ("^", _) => "bvxor",
        ("/", true) => "bvsdiv",
        ("/", false) => "bvudiv",
        ("%", true) => "bvsdiv",
        ("%", false) => "bvudiv",
        (opcode, _) => return Err(format!("unsupported binary C operator: {opcode}")),
    };
    let result = if opcode == "%" {
        super::remainder(operator, &a, &b)
    } else {
        format!("({operator} {a} {b})")
    };
    if matches!(opcode, "/" | "%") {
        defined = format!("(and {defined} (not (= {b} {})))", bv(0, bits));
        if signed {
            defined = format!(
                "(and {defined} (not (and (= {a} {}) (= {b} {}))))",
                bv(minimum(bits), bits),
                bv(-1, bits)
            );
        }
    }
    if signed && matches!(opcode, "+" | "-" | "*") && may_overflow(opcode, lhs, rhs, bits)? {
        let wide =
            format!("({operator} ((_ sign_extend {bits}) {a}) ((_ sign_extend {bits}) {b}))");
        defined = format!("(and {defined} (= {wide} ((_ sign_extend {bits}) {result})))");
    }
    Ok((result, bits, signed, defined))
}

/// Whether the operands' bounds let a signed `+`, `-` or `*` leave its type's range.
fn may_overflow(opcode: &str, lhs: &Json, rhs: &Json, bits: u32) -> Result<bool, String> {
    let (Some((a_low, a_high)), Some((b_low, b_high))) = (bounds(lhs)?, bounds(rhs)?) else {
        return Ok(true);
    };
    let possible = match opcode {
        "+" => a_low.checked_add(b_low).zip(a_high.checked_add(b_high)),
        "-" => a_low.checked_sub(b_high).zip(a_high.checked_sub(b_low)),
        _ => {
            let products = [
                a_low.checked_mul(b_low),
                a_low.checked_mul(b_high),
                a_high.checked_mul(b_low),
                a_high.checked_mul(b_high),
            ];
            products
                .iter()
                .copied()
                .collect::<Option<Vec<i128>>>()
                .map(|products| {
                    (
                        products.iter().copied().min().unwrap_or_default(),
                        products.iter().copied().max().unwrap_or_default(),
                    )
                })
        }
    };
    // A bound past the signed 128-bit range is past any signed type's.
    Ok(match possible {
        Some((low, high)) if bits < 128 => {
            low < -(1i128 << (bits - 1)) || high >= 1i128 << (bits - 1)
        }
        Some(_) => false,
        None => true,
    })
}

/// The value `nodes` return from `values`, the terms of the variables, and when C defines
/// it, given that it was defined until them by `defined`.
fn statements(
    nodes: &[Json],
    values: &BTreeMap<String, String>,
    defined: &str,
) -> Result<(String, String), String> {
    let mut values = values.clone();
    let mut defined = defined.to_owned();
    for (index, node) in nodes.iter().enumerate() {
        let kind = text(&node["kind"])?;
        let inner = children(node);
        match kind {
            "ReturnStmt" => {
                let (term, bits, signed, valid) = expression(first(node)?, &values)?;
                return Ok((
                    cast(&term, bits, 64, signed),
                    format!("(and {defined} {valid})"),
                ));
            }
            "DeclStmt" => {
                for declaration in inner {
                    if declaration["kind"] != "VarDecl" {
                        return Err(format!("unsupported declaration: {}", declaration["kind"]));
                    }
                    if let Some(initializer) = children(declaration).last() {
                        let (term, bits, signed, valid) = expression(initializer, &values)?;
                        values.insert(
                            text(&declaration["name"])?.to_owned(),
                            cast(&term, bits, 64, signed),
                        );
                        defined = format!("(and {defined} {valid})");
                    }
                }
            }
            "BinaryOperator" | "CompoundAssignOperator"
                if text(&node["opcode"])?.ends_with('=')
                    && !matches!(text(&node["opcode"])?, "==" | "!=" | "<=" | ">=") =>
            {
                let [target, source] = inner else {
                    return Err("an assignment of two operands".to_owned());
                };
                if target["kind"] != "DeclRefExpr" {
                    return Err("an assignment target must be a scalar variable".to_owned());
                }
                let opcode = text(&node["opcode"])?;
                let source = if opcode == "=" {
                    source.clone()
                } else {
                    // The compiler records the arithmetic type apart from the destination's.
                    let calculation = serde_json::json!({
                        "kind": "BinaryOperator",
                        "opcode": &opcode[..opcode.len() - 1],
                        "type": node["computeResultType"],
                        "inner": [
                            { "kind": "CStyleCastExpr", "type": node["computeLHSType"], "inner": [target] },
                            source,
                        ],
                    });
                    serde_json::json!({
                        "kind": "CStyleCastExpr",
                        "type": target["type"],
                        "inner": [calculation],
                    })
                };
                let (term, bits, signed, valid) = expression(&source, &values)?;
                values.insert(
                    text(&target["referencedDecl"]["name"])?.to_owned(),
                    cast(&term, bits, 64, signed),
                );
                defined = format!("(and {defined} {valid})");
            }
            "IfStmt" => {
                let (condition, condition_bits, _, valid) =
                    expression(inner.first().ok_or("an if without a condition")?, &values)?;
                let guarded = format!("(and {defined} {valid})");
                let mut branches = Vec::new();
                for arm in [inner.get(1), inner.get(2)] {
                    let mut rest: Vec<Json> = match arm {
                        None => Vec::new(),
                        Some(arm) if arm["kind"] == "CompoundStmt" => children(arm).to_vec(),
                        Some(arm) => vec![arm.clone()],
                    };
                    rest.extend_from_slice(&nodes[index + 1..]);
                    branches.push(statements(&rest, &values, &guarded)?);
                }
                let test = truth(&condition, condition_bits);
                return Ok((
                    format!("(ite {test} {} {})", branches[0].0, branches[1].0),
                    format!("(ite {test} {} {})", branches[0].1, branches[1].1),
                ));
            }
            "NullStmt" => {}
            kind => return Err(format!("unsupported C statement: {kind}")),
        }
    }
    Err("a scalar function must return on every path".to_owned())
}
