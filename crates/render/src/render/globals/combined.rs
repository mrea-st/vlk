use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeMap;

#[derive(Clone, PartialEq)]
struct Declaration {
    address: u64,
    ty: String,
    name: String,
    array: bool,
    /// The elements of a definition, as printed.
    values: Option<Vec<String>>,
}

impl Declaration {
    /// The declaration `line` starts; a definition printed on several lines
    /// takes the rest of them from `lines`.
    fn parse<'code>(
        line: &'code str,
        lines: &mut impl Iterator<Item = &'code str>,
    ) -> Option<Self> {
        if let Some(line) = line.strip_prefix("static const ") {
            let Some((declaration, rest)) = line.split_once(" = {") else {
                return None;
            };
            let Some((declaration, _)) = declaration.rsplit_once('[') else {
                return None;
            };
            let Some((ty, name)) = declaration.rsplit_once(' ') else {
                return None;
            };
            let mut values = Vec::new();
            let mut rest = rest;
            let address = loop {
                if let Some((last, address)) = rest.split_once("}; /* address: 0x") {
                    values.extend(elements(last));
                    break address;
                }
                values.extend(elements(rest));
                match lines.next() {
                    Some(next) => rest = next,
                    None => return None,
                }
            };
            let Some(address) = address.strip_suffix(" */") else {
                return None;
            };
            let Ok(address) = u64::from_str_radix(address, 16) else {
                return None;
            };
            return Some(Self {
                address,
                ty: ty.to_owned(),
                name: name.to_owned(),
                array: true,
                values: Some(values),
            });
        }
        let Some(line) = line.strip_prefix("extern ") else {
            return None;
        };
        let Some((declaration, address)) = line.split_once("; /* address: 0x") else {
            return None;
        };
        let Some(address) = address.strip_suffix(" */") else {
            return None;
        };
        let Ok(address) = u64::from_str_radix(address, 16) else {
            return None;
        };
        // The name of a pointer to a function stands inside its type.
        if declaration.contains('(') {
            return None;
        }
        let Some((ty, name)) = declaration.rsplit_once(' ') else {
            return None;
        };
        Some(Self {
            address,
            ty: ty.to_owned(),
            name: name.trim_end_matches("[]").to_owned(),
            array: name.ends_with("[]"),
            values: None,
        })
    }

    fn count(&self) -> u64 {
        self.values.as_ref().map_or(1, |values| values.len() as u64)
    }

    fn print(&self) -> String {
        let Self {
            ty, name, address, ..
        } = self;
        match &self.values {
            Some(values) => super::table_definition(ty, name, values, *address),
            None => {
                let array = if self.array { "[]" } else { "" };
                format!("extern {ty} {name}{array}; /* address: 0x{address:x} */")
            }
        }
    }

    fn pointer(&self) -> String {
        if self.array {
            self.name.clone()
        } else {
            format!("(&{})", self.name)
        }
    }

    fn rank(&self) -> u8 {
        match self.ty.as_str() {
            "uint8_t" | "int8_t" | "char" | "unsigned char" | "signed char" => 1,
            "uint16_t" | "int16_t" | "short" | "unsigned short" => 2,
            "uint32_t" | "int32_t" | "int" | "unsigned int" | "float" => 4,
            "uint64_t" | "int64_t" | "double" => 8,
            _ => 16,
        }
    }
}

fn elements(line: &str) -> impl Iterator<Item = String> + '_ {
    line.split(',')
        .map(str::trim)
        .filter(|value| !value.is_empty())
        .map(str::to_owned)
}

/// The text of one function with the globals it declares. The text is the
/// lines it was given, each ended by a newline: a part of the code they
/// come from while they follow one another there ended that way.
#[derive(Default)]
struct Body<'code> {
    text: std::borrow::Cow<'code, str>,
    declarations: Vec<Declaration>,
}

impl<'code> Body<'code> {
    fn push(&mut self, code: &'code str, line: &'code str) {
        let start = line.as_ptr() as usize - code.as_ptr() as usize;
        let end = start + line.len();
        let ended = code.as_bytes().get(end) == Some(&b'\n');
        match self.text {
            _ if ended && self.text.is_empty() => {
                self.text = std::borrow::Cow::Borrowed(&code[start..=end]);
            }
            std::borrow::Cow::Borrowed(text)
                if ended && text.as_ptr() as usize + text.len() == line.as_ptr() as usize =>
            {
                self.text = std::borrow::Cow::Borrowed(&code[start - text.len()..=end]);
            }
            _ => {
                let text = self.text.to_mut();
                text.push_str(line);
                text.push('\n');
            }
        }
    }
}

// A standalone function may infer a different access type from another
// function. Resolve those declarations before their support sections merge.
pub(in crate::render) fn resolve(code: &str) -> String {
    let mut globals = BTreeMap::<u64, Declaration>::new();
    let mut conflicts = false;
    let mut lines = code.lines();
    while let Some(line) = lines.next() {
        let Some(declaration) = Declaration::parse(line, &mut lines) else {
            continue;
        };
        if let Some(previous) = globals.get_mut(&declaration.address) {
            conflicts |= *previous != declaration;
            // A definition stays one where every function reads the same
            // elements; the one reaching furthest holds the others.
            if declaration.ty != previous.ty || declaration.values.is_none() {
                previous.values = None;
            } else if declaration.count() > previous.count() && previous.values.is_some() {
                previous.values.clone_from(&declaration.values);
            }
            if declaration.rank() > previous.rank() {
                previous.ty.clone_from(&declaration.ty);
            }
            previous.array |= declaration.array;
            if declaration.name.len() < previous.name.len() {
                previous.name.clone_from(&declaration.name);
            }
        } else {
            globals.insert(declaration.address, declaration);
        }
    }
    let mut destinations = BTreeMap::new();
    let mut merged = BTreeMap::<u64, Declaration>::new();
    let mut end = 0;
    for (address, declaration) in globals {
        let width = if declaration.rank() == 16 {
            1
        } else {
            u64::from(declaration.rank())
        };
        let next_end = address.saturating_add(width * declaration.count());
        if address < end
            && let Some((base, global)) = merged.last_key_value()
        {
            let base = *base;
            let capacity = u64::from(global.rank());
            destinations.insert(address, (base, address - base));
            merged
                .get_mut(&base)
                .expect("the last global is present")
                .values = None;
            if declaration.array {
                merged
                    .get_mut(&base)
                    .expect("the last global is present")
                    .array = true;
            }
            if next_end.saturating_sub(base) > capacity {
                let global = merged.get_mut(&base).expect("the last global is present");
                global.ty = "uint8_t".to_owned();
                global.array = true;
            }
            end = end.max(next_end);
            conflicts = true;
        } else {
            destinations.insert(address, (address, 0));
            merged.insert(address, declaration);
            end = next_end;
        }
    }
    let mut globals = merged;
    if !conflicts {
        return code.to_owned();
    }

    let mut bodies = Vec::new();
    let mut body = Body::default();
    let mut support = String::new();
    let mut in_support = false;
    let mut pending = Vec::new();
    let mut lines = code.lines();
    while let Some(line) = lines.next() {
        if line == "/* vlk prelude */" {
            if !body.text.is_empty() {
                bodies.push(body);
                body = Body::default();
            }
            in_support = true;
            support.push('\n');
        } else if line == "/* end vlk prelude */" {
            in_support = false;
            support.push('\n');
        } else if in_support {
            if let Some(declaration) = Declaration::parse(line, &mut lines) {
                pending.push(declaration);
            } else {
                support.push_str(line);
                support.push('\n');
            }
        } else {
            if line.starts_with("/* vlk pseudo-C:") {
                bodies.push(body);
                body = Body {
                    declarations: std::mem::take(&mut pending),
                    ..Body::default()
                };
            } else if !pending.is_empty() {
                body.declarations.append(&mut pending);
            }
            body.push(code, line);
        }
    }
    bodies.push(body);
    // The words of the bodies stay where they are: there is one for every
    // few bytes of the output. `reserved` holds the rest.
    let mut reserved = FxHashSet::default();
    for word in support.split(|ch: char| !ch.is_ascii_alphanumeric() && ch != '_') {
        reserved.insert(word.to_owned());
    }
    let mut words = FxHashSet::default();
    for body in &bodies {
        for word in body
            .text
            .split(|ch: char| !ch.is_ascii_alphanumeric() && ch != '_')
        {
            if !words.contains(word)
                && !body
                    .declarations
                    .iter()
                    .any(|declaration| declaration.name == word)
            {
                words.insert(word);
            }
        }
    }
    for global in globals.values_mut() {
        let base = global.name.clone();
        if words.contains(global.name.as_str()) || reserved.contains(&global.name) {
            global.name = format!("{base}_{:x}", global.address);
        }
        let candidate = global.name.clone();
        let mut suffix = 2;
        while words.contains(global.name.as_str()) || !reserved.insert(global.name.clone()) {
            global.name = format!("{candidate}_{suffix}");
            suffix += 1;
        }
        support.push_str(&format!("\n{}\n\n", global.print()));
    }
    // No more than the input holds, and allocated in one piece, so that
    // the buffer of the text this one was made from can be used again.
    let support = crate::render::prelude::section(&support);
    let mut output = String::with_capacity(code.len().max(support.len()));
    output.push_str(&support);
    drop(support);
    for body in bodies {
        let mut replacements = FxHashMap::default();
        for declaration in body.declarations {
            let (base, offset) = destinations[&declaration.address];
            let global = &globals[&base];
            let pointer =
                super::view_pointer(&global.pointer(), &global.ty, &declaration.ty, offset);
            let value = if declaration.array {
                pointer.clone()
            } else if offset == 0 && declaration.ty == global.ty && !global.array {
                global.name.clone()
            } else if offset == 0 && declaration.ty == global.ty {
                format!("{}[0]", global.name)
            } else {
                format!("(*{pointer})")
            };
            replacements.insert(format!("(&{})", declaration.name), pointer.clone());
            replacements.insert(format!("*(&{})", declaration.name), format!("(*{pointer})"));
            replacements.insert(format!("{}[", declaration.name), format!("{value}["));
            replacements.insert(declaration.name, value);
        }
        output.push_str(&replace_expressions(&body.text, &replacements));
    }
    output
}

/// `code` with the names and addresses of globals written as `replacements` has them.
fn replace_expressions(code: &str, replacements: &FxHashMap<String, String>) -> String {
    let mut output = String::new();
    let bytes = code.as_bytes();
    let mut at = 0;
    let mut copied = 0;
    let mut member = false;
    let mut record_type = false;
    let mut record_tag = false;
    let mut record_braces = 0usize;
    while at < bytes.len() {
        if bytes[at..].starts_with(b"//") {
            while at < bytes.len() && bytes[at] != b'\n' {
                at += 1;
            }
        } else if bytes[at..].starts_with(b"/*") {
            at += 2;
            while at < bytes.len() && !bytes[at..].starts_with(b"*/") {
                at += 1;
            }
            at = at.saturating_add(2).min(bytes.len());
        } else if matches!(bytes[at], b'\'' | b'"') {
            let quote = bytes[at];
            at += 1;
            while at < bytes.len() {
                let next = bytes[at];
                at += 1;
                if next == b'\\' {
                    at = at.saturating_add(1).min(bytes.len());
                } else if next == quote {
                    break;
                }
            }
        } else if (record_type || record_tag) && bytes[at..].starts_with(b"__attribute__(") {
            at += b"__attribute__(".len();
            let mut depth = 1usize;
            while at < bytes.len() && depth != 0 {
                if bytes[at] == b'(' {
                    depth += 1;
                }
                if bytes[at] == b')' {
                    depth -= 1;
                }
                at += 1;
            }
        } else {
            let start = at;
            let was_member = member;
            member = false;
            if bytes[at..].starts_with(b"*(&") || bytes[at..].starts_with(b"(&") {
                let prefix = if bytes[at] == b'*' { 3 } else { 2 };
                at += prefix;
                while at < bytes.len() && (bytes[at].is_ascii_alphanumeric() || bytes[at] == b'_') {
                    at += 1;
                }
                if bytes.get(at) == Some(&b')') {
                    at += 1;
                }
            } else if bytes[at].is_ascii_alphabetic() || bytes[at] == b'_' {
                while at < bytes.len() && (bytes[at].is_ascii_alphanumeric() || bytes[at] == b'_') {
                    at += 1;
                }
                if bytes.get(at) == Some(&b'[') {
                    at += 1;
                }
            } else {
                if bytes[at] == b'{' && (record_type || record_tag || record_braces != 0) {
                    record_braces += 1;
                    record_type = false;
                } else if bytes[at] == b'}' && record_braces != 0 {
                    record_braces -= 1;
                }
                if bytes[at..].starts_with(b"->") {
                    member = true;
                    at += 2;
                    continue;
                }
                member = if bytes[at].is_ascii_whitespace() {
                    was_member
                } else {
                    record_tag = false;
                    bytes[at] == b'.'
                };
                at += 1;
                continue;
            }
            if !was_member
                && !record_type
                && record_braces == 0
                && let Some(to) = replacements.get(&code[start..at])
            {
                output.push_str(&code[copied..start]);
                output.push_str(to);
                copied = at;
            }
            if bytes[start].is_ascii_alphabetic() || bytes[start] == b'_' {
                record_tag = record_type;
                record_type = matches!(&code[start..at], "struct" | "union");
            }
        }
    }
    output.push_str(&code[copied..]);
    output
}

#[cfg(test)]
mod tests {
    use super::*;

    fn function(name: &str, declaration: &str, value: &str) -> String {
        format!(
            "/* vlk prelude */\n#include <stdint.h>\n\n{declaration}\n/* end vlk prelude */\n\
             /* vlk pseudo-C: {name} @ 0x1000 */\nint {name}(int a0) {{\n    return {value};\n}}\n"
        )
    }

    #[test]
    fn a_table_defined_by_two_functions_is_defined_once_as_far_as_either_reads() {
        let short = "static const uint8_t g_b50[2] = {10, 20}; /* address: 0xb50 */";
        let long = "static const uint8_t g_b50[3] = {10, 20, 35}; /* address: 0xb50 */";
        for order in [[short, long], [long, short]] {
            let code = [
                function("f", order[0], "g_b50[a0]"),
                function("g", order[1], "g_b50[a0]"),
            ]
            .concat();
            let combined = crate::render::prelude::combine(&code);
            assert_eq!(combined.matches("g_b50[").count(), 3, "{combined}");
            assert!(combined.contains(long), "{combined}");
        }
        let same = [
            function("f", long, "g_b50[a0]"),
            function("g", long, "g_b50[a0]"),
        ]
        .concat();
        let combined = crate::render::prelude::combine(&same);
        assert_eq!(combined.matches(long).count(), 1, "{combined}");
    }

    #[test]
    fn a_table_too_long_for_one_line_is_read_and_printed_on_several() {
        let values: Vec<String> = (0..40)
            .map(|value| format!("0x{:x}", value * 0x1111))
            .collect();
        let long = crate::render::globals::table_definition("uint32_t", "g_b50", &values, 0xb50);
        assert!(long.lines().count() > 3, "{long}");
        assert!(long.lines().all(|line| line.len() <= 100), "{long}");
        let short =
            crate::render::globals::table_definition("uint32_t", "g_b50", &values[..2], 0xb50);
        assert_eq!(
            short,
            "static const uint32_t g_b50[2] = {0x0, 0x1111}; /* address: 0xb50 */"
        );
        let code = [
            function("f", &short, "g_b50[a0]"),
            function("g", &long, "g_b50[a0]"),
        ]
        .concat();
        let combined = crate::render::prelude::combine(&code);
        assert_eq!(combined.matches("static const").count(), 1, "{combined}");
        assert!(combined.contains(&long), "{combined}");
        let mut lines = long.lines();
        let first = lines.next().expect("a line");
        let parsed = Declaration::parse(first, &mut lines).expect("a definition");
        assert_eq!(parsed.values, Some(values));
    }

    #[test]
    fn a_pointer_to_a_function_keeps_its_declaration_where_others_are_merged() {
        let pointers = "extern int (*gtab[])(int); /* address: 0xb00 */";
        let code = [
            function("f", pointers, "gtab[a0](1)"),
            function("g", pointers, "gtab[a0](2)"),
            function("h", "extern uint8_t g_b50; /* address: 0xb50 */", "g_b50"),
            function("i", "extern uint32_t g_b50; /* address: 0xb50 */", "g_b50"),
        ]
        .concat();
        let combined = crate::render::prelude::combine(&code);
        assert_eq!(combined.matches(pointers).count(), 1, "{combined}");
        assert_eq!(combined.matches("extern ").count(), 2, "{combined}");
        assert!(combined.contains("gtab[a0](2)"), "{combined}");
    }

    #[test]
    fn a_table_another_function_reads_without_a_bound_is_declared() {
        let table = "static const uint8_t g_b50[3] = {10, 20, 35}; /* address: 0xb50 */";
        for (other, value, declared) in [
            (
                "extern uint8_t g_b50[]; /* address: 0xb50 */",
                "g_b50[a0]",
                "extern uint8_t g_b50[]; /* address: 0xb50 */",
            ),
            (
                "extern uint32_t g_b50[]; /* address: 0xb50 */",
                "g_b50[a0]",
                "extern uint32_t g_b50[]; /* address: 0xb50 */",
            ),
            (
                "extern uint8_t g_b52; /* address: 0xb52 */",
                "g_b52",
                "extern uint8_t g_b50[]; /* address: 0xb50 */",
            ),
        ] {
            for first in [true, false] {
                let reads = [
                    function("f", table, "g_b50[a0]"),
                    function("g", other, value),
                ];
                let code = if first {
                    format!("{}{}", reads[0], reads[1])
                } else {
                    format!("{}{}", reads[1], reads[0])
                };
                let combined = crate::render::prelude::combine(&code);
                assert!(!combined.contains("static const"), "{combined}");
                assert_eq!(combined.matches(declared).count(), 1, "{combined}");
                assert_eq!(combined.matches("/* address:").count(), 1, "{combined}");
            }
        }
    }

    #[test]
    fn lines_keep_one_newline_each_wherever_they_come_from() {
        let code = "first\n\nsecond\nskipped\nthird\r\nlast";
        let lines: Vec<_> = code.lines().collect();
        let mut body = Body::default();
        for line in &lines[..3] {
            body.push(code, line);
        }
        assert_eq!(body.text, "first\n\nsecond\n");
        let mut apart = Body::default();
        apart.push(code, lines[0]);
        apart.push(code, lines[3]);
        assert_eq!(apart.text, "first\nskipped\n");
        for (line, text) in [(lines[4], "third\n"), (lines[5], "last\n")] {
            let mut body = Body::default();
            body.push(code, line);
            assert_eq!(body.text, text);
        }
    }
}
