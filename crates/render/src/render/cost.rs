/// What makes one way to print a function harder to read than another.
#[derive(Clone, Copy)]
pub(crate) struct Cost {
    pub(crate) casts: usize,
    pub(crate) lines: usize,
    pub(crate) jumps: usize,
}

impl Cost {
    /// Whether it is no higher than `other` in any part.
    pub(crate) fn within(self, other: Self) -> bool {
        self.casts <= other.casts && self.lines <= other.lines && self.jumps <= other.jumps
    }
}

/// Casts to a scalar, pointer or structure type, such as `(int8_t)` or `(struct s1 *)`,
/// or to a pointer to a function returning one, such as `(int (*)(int))`.
/// A type before a brace, as in `(struct s1){ 1, 2 }`, writes a value of
/// the type and converts nothing, and one right after a name or a
/// parenthesis, as in `int (*f)(int)`, lists parameters.
pub(crate) fn casts(code: &str) -> usize {
    code.match_indices('(')
        .filter_map(|(start, _)| {
            if parameter_list(&code[..start]) {
                return None;
            }
            let rest = &code[start + 1..];
            let end = rest.find(')')?;
            let ty = match rest[..end].split_once(" (*") {
                // The result type of a pointer to a function, past its
                // declarator and parameters.
                Some((result, pointers)) if pointers.bytes().all(|b| b == b'*') => {
                    let close = closing(&rest[end + 1..])?;
                    let after = &rest[end + 1 + close + 1..];
                    (rest[end + 1..].starts_with('(') && !after.starts_with('{'))
                        .then_some(result)?
                }
                _ => rest[..end].trim_end(),
            };
            (!rest[end + 1..].starts_with('{')).then_some(ty)
        })
        .filter(|ty| {
            let ty = ty.trim();
            let mut inner = ty.trim_end_matches([' ', '*']);
            while let Some(unqualified) = inner
                .strip_prefix("const ")
                .or_else(|| inner.strip_prefix("volatile "))
            {
                inner = unqualified;
            }
            inner.ends_with("_t")
                && inner
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'_')
                || inner.strip_prefix("struct ").is_some_and(|name| {
                    !name.is_empty() && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                })
                || matches!(
                    inner,
                    "float"
                        | "double"
                        | "bool"
                        | "char"
                        | "int"
                        | "unsigned int"
                        | "long"
                        | "unsigned long"
                        | "long long"
                        | "unsigned long long"
                        | "short"
                        | "unsigned short"
                        | "FILE"
                )
                || (inner == "void" && ty.ends_with('*'))
        })
        .count()
}

/// Where the parenthesis that closes the one `text` begins with closes,
/// and with it the cast that holds it.
fn closing(text: &str) -> Option<usize> {
    let mut depth = 0;
    for (index, c) in text.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return text[index + 1..].starts_with(')').then_some(index + 1);
                }
            }
            _ => {}
        }
    }
    None
}

/// Whether a parenthesis after `before` opens a parameter list: one that
/// follows a name, or a declarator in parentheses that begins with `*`.
fn parameter_list(before: &str) -> bool {
    match before.chars().next_back() {
        Some(')') => {
            let mut depth = 0;
            for (index, c) in before.char_indices().rev() {
                match c {
                    ')' => depth += 1,
                    '(' => {
                        depth -= 1;
                        if depth == 0 {
                            return before[index + 1..].starts_with('*');
                        }
                    }
                    _ => {}
                }
            }
            false
        }
        Some(c) => c.is_ascii_alphanumeric() || c == '_',
        None => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn casts_are_told_from_parameters_and_values() {
        let cases = [
            ("(uint64_t)", 1),
            ("( uint64_t)", 1),
            ("(uint64_t\t)", 1),
            ("(const uint64_t *)", 1),
            ("(volatile const struct item *)", 1),
            ("(unsigned int)", 1),
            ("(void *)", 1),
            ("(void)", 0),
            ("(FILE *)", 1),
            ("(struct item *)", 1),
            ("(struct bad-name)", 0),
            ("(float)", 1),
            ("(uint_t + x)", 0),
            ("(outer(uint64_t))", 0),
            ("int (*f)(int)", 0),
            ("short (*pick(int))(int)", 0),
            ("x = (int)y", 1),
            ("(uint32_t)(int16_t)x", 2),
            ("(*p)(int)", 0),
            ("(int (*)(int))twice", 1),
            ("((uint64_t (*)())f)(x)", 1),
            ("(int (**)(int, char *))p", 1),
            ("(int (*f)(int))", 0),
            ("(struct item){ 1 }", 0),
            ("(struct item) { 1 }", 1),
            ("(uint64_t", 0),
        ];
        for (text, count) in cases {
            assert_eq!(casts(text), count, "{text}");
        }
    }
}
