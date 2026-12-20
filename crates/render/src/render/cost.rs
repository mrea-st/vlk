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
            let Some(end) = rest.find(')') else {
                return None;
            };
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

/// Counts casts using the narrower type recognition used to select memory transfers.
pub(crate) fn transfer_casts(text: &str) -> usize {
    let mut count = 0;
    for ty in parenthesized_text(text) {
        let ty = ty.trim_end_matches([' ', '*']);
        if ty.ends_with("_t")
            && ty
                .bytes()
                .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
            || ty.strip_prefix("struct ").is_some_and(|name| {
                !name.is_empty()
                    && name
                        .bytes()
                        .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
            })
            || matches!(ty, "float" | "double" | "bool" | "char")
        {
            count += 1;
        }
    }
    count
}

fn parenthesized_text(code: &str) -> impl Iterator<Item = &str> {
    code.match_indices('(').filter_map(|(start, _)| {
        let rest = &code[start + 1..];
        let Some(end) = rest.find(')') else {
            return None;
        };
        Some(&rest[..end])
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cast_policies_preserve_whitespace_and_qualifier_differences() {
        let cases = [
            ("(uint64_t)", 1, 1),
            ("( uint64_t)", 1, 0),
            ("(uint64_t\t)", 1, 0),
            ("(const uint64_t *)", 1, 0),
            ("(volatile const struct item *)", 1, 0),
            ("(unsigned int)", 1, 0),
            ("(void *)", 1, 0),
            ("(void)", 0, 0),
            ("(FILE *)", 1, 0),
            ("(struct item *)", 1, 1),
            ("(struct bad-name)", 0, 0),
            ("(float)", 1, 1),
            ("(uint_t + x)", 0, 0),
            ("(outer(uint64_t))", 0, 1),
            ("int (*f)(int)", 0, 0),
            ("short (*pick(int))(int)", 0, 0),
            ("x = (int)y", 1, 0),
            ("(uint32_t)(int16_t)x", 2, 2),
            ("(*p)(int)", 0, 0),
            ("(int (*)(int))twice", 1, 0),
            ("((uint64_t (*)())f)(x)", 1, 0),
            ("(int (**)(int, char *))p", 1, 0),
            ("(int (*f)(int))", 0, 0),
            ("(struct item){ 1 }", 0, 1),
            ("(struct item) { 1 }", 1, 1),
            ("(uint64_t", 0, 0),
        ];
        for (text, general, transfer) in cases {
            assert_eq!(casts(text), general, "{text}");
            assert_eq!(transfer_casts(text), transfer, "{text}");
        }
    }
}
