//! Readability counts over printed C.

#[path = "../../crates/render/src/render/cost.rs"]
pub mod cost;

use std::collections::BTreeSet;

#[derive(Default)]
pub struct Readability {
    pub tokens: usize,
    pub unrelated_webs: String,
    pub group: String,
    pub structures: BTreeSet<String>,
    pub lines: usize,
    pub prelude_lines: usize,
    pub variables: usize,
    pub local_classes: [usize; 5],
    pub casts: usize,
    pub cast_classes: [usize; 5],
    pub registers: usize,
    pub unsigned: usize,
    pub traps: usize,
    pub gotos: usize,
    pub indirect_calls: usize,
    pub unknowns: usize,
    pub nesting: usize,
}

impl Readability {
    pub fn add_structures(&mut self, decompiled: &str) {
        let mut definition = None;
        for line in decompiled.lines() {
            if let Some(definition) = &mut definition {
                *definition += line;
            }
            if let Some((name, _)) = line
                .strip_prefix("struct ")
                .and_then(|line| line.split_once(" {"))
                && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
            {
                definition = Some(line.to_owned());
            }
            if line.trim_end().ends_with("};")
                && let Some(definition) = definition.take()
            {
                self.structures.insert(definition);
            }
        }
    }

    pub fn add(&mut self, decompiled: &str) {
        let mut in_function = false;
        let mut deepest = 0;
        for line in decompiled.lines() {
            if !line.starts_with(char::is_whitespace) {
                if line.ends_with(") {") {
                    in_function = true;
                } else if line == "}" {
                    in_function = false;
                    self.nesting += deepest;
                    deepest = 0;
                }
            } else if in_function && !line.trim().is_empty() {
                let indent = line.len() - line.trim_start_matches(' ').len();
                deepest = deepest.max((indent / 4).saturating_sub(1));
            }
            self.lines += 1;
            let code = line.split("/*").next().unwrap_or("");
            if in_function
                && (is_declaration(code) || (line.contains("; /* [sp") && !code.contains('(')))
            {
                self.variables += 1;
                let class = if code.contains('=') {
                    0
                } else if line.contains("; /* [sp") {
                    1
                } else if code.contains('*') {
                    2
                } else if code.trim_start().starts_with("struct ")
                    || code.trim_start().starts_with("union ")
                    || code.contains('[')
                {
                    3
                } else {
                    4
                };
                self.local_classes[class] += 1;
            }
            self.casts += cost::casts(code);
            for (total, count) in self.cast_classes.iter_mut().zip(cast_classes(code)) {
                *total += count;
            }
            self.indirect_calls += indirect_calls(code);
            self.registers += register_words(code);
        }
        self.unsigned += decompiled.matches("/* unsigned */").count();
        self.traps += decompiled.matches("__builtin_trap").count();
        self.gotos += decompiled.matches("goto ").count();
        // Values the code depends on that C cannot name.
        self.unknowns += [
            "/* undefined */",
            "vlk_entry_stack_pointer(",
            "vlk_return_address_slot(",
            "vlk_jump_target(",
            "vlk_dynamic_call_target(",
        ]
        .iter()
        .map(|marker| decompiled.matches(marker).count())
        .sum::<usize>();
    }
}

impl std::fmt::Display for Readability {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(
            f,
            "{} lines, {} prelude lines, {} variables, {} casts, {} registers, {} unsigned, {} traps, {} gotos, \
             {} indirect calls, {} unknowns, {} nesting",
            self.lines,
            self.prelude_lines,
            self.variables,
            self.casts,
            self.registers,
            self.unsigned,
            self.traps,
            self.gotos,
            self.indirect_calls,
            self.unknowns,
            self.nesting
        )
    }
}

pub fn is_declaration(code: &str) -> bool {
    let Some(body) = code.strip_prefix("    ") else {
        return false;
    };
    let body = body.trim_start();
    if let Some(header) = body.strip_prefix("for (")
        && let Some((init, _)) = header.split_once(';')
    {
        return is_declaration(&format!("    {init};"));
    }
    if body.starts_with('{') || body.starts_with("return ") || body.starts_with("goto ") {
        return false;
    }
    if let Some((declaration, _)) = body.split_once('=') {
        if declaration.contains('[') {
            return false;
        }
        return is_declaration(&format!("    {};", declaration.trim_end()));
    }
    let Some(body) = body.trim_end().strip_suffix(';') else {
        return false;
    };
    if body.contains('(') {
        return false;
    }
    let name = body
        .rsplit([' ', '*'])
        .next()
        .unwrap_or("")
        .split('[')
        .next()
        .unwrap_or("");
    body.contains(' ')
        && !is_register(name)
        && name
            .bytes()
            .next()
            .is_some_and(|byte| byte.is_ascii_alphabetic() || byte == b'_')
        && name
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
}

/// Disjoint syntactic classes using the same type recognition as `casts`.
pub fn cast_classes(code: &str) -> [usize; 5] {
    let mut counts = [0; 5];
    for (start, _) in code.match_indices('(') {
        let rest = &code[start + 1..];
        let Some(end) = rest.find(')') else {
            continue;
        };
        let ty = &rest[..end];
        // With the character after it, which tells a cast from a value.
        let text = code
            .get(start..start + end + 3)
            .unwrap_or(&code[start..start + end + 2]);
        if ty.contains('(') || cost::casts(text) != 1 {
            continue;
        }
        let class = if ty.trim_end().ends_with('*') {
            if code[..start].trim_end().ends_with('*') {
                0
            } else if ty.trim() == "uint8_t *" {
                1
            } else {
                2
            }
        } else if matches!(ty.trim(), "uintptr_t" | "intptr_t") {
            3
        } else {
            4
        };
        counts[class] += 1;
    }
    counts
}

/// Calls through a pointer the analysis could not resolve, printed
/// `((uint64_t (*)())address)(arguments)`.
fn indirect_calls(code: &str) -> usize {
    // A callee returning several values returns a structure of them.
    code.matches("((uint64_t (*)())").count() + code.matches("((struct vlk_results").count()
}

/// The words of `code` that name machine registers. A member of a
/// structure, which follows `.` or `->`, is none whatever its name.
pub fn register_words(code: &str) -> usize {
    let word = |c: char| c.is_ascii_alphanumeric() || c == '_';
    let mut count = 0;
    let mut rest = code;
    let mut member = false;
    while let Some(start) = rest.find(word) {
        member |= rest[..start].ends_with('.') || rest[..start].ends_with("->");
        let end = rest[start..]
            .find(|c: char| !word(c))
            .map_or(rest.len(), |end| start + end);
        if !member && is_register(&rest[start..end]) {
            count += 1;
        }
        member = false;
        rest = &rest[end..];
    }
    count
}

fn is_register(word: &str) -> bool {
    const X86: [&str; 16] = [
        "rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "rsp", "eax", "ebx", "ecx", "edx", "esi",
        "edi", "r8", "r9",
    ];
    let numbered = |prefix: &str, range: std::ops::Range<u32>| {
        word.strip_prefix(prefix).is_some_and(|digits| {
            (digits == "0" || !digits.starts_with('0'))
                && digits.parse::<u32>().is_ok_and(|n| range.contains(&n))
        })
    };
    X86.contains(&word)
        || numbered("r", 10..16)
        || numbered("xmm", 0..16)
        || numbered("x", 0..31)
        || numbered("w", 0..31)
}
