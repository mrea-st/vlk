//! Type names in the decorated form that MSVC type descriptors hold.

/// Back references can make a short name stand for a very long one.
const LONGEST: usize = 4096;
const DEEPEST: usize = 64;

/// The C++ type that `name` stands for.
pub(super) fn type_name(name: &str) -> Option<String> {
    let mut reader = Reader {
        rest: name,
        names: Vec::new(),
        parameters: Vec::new(),
        depth: 0,
    };
    let text = reader.ty()?.text();
    reader.rest.is_empty().then_some(text)
}

/// A type as a declaration writes it: what stands before the name and what after it.
#[derive(Clone)]
struct Type {
    before: String,
    after: String,
}

impl Type {
    fn named(name: impl Into<String>) -> Self {
        Self {
            before: name.into(),
            after: String::new(),
        }
    }

    fn text(mut self) -> String {
        self.before += &self.after;
        self.before
    }

    fn qualified(mut self, qualifiers: &str) -> Self {
        self.before += qualifiers;
        self
    }

    fn pointed_to(self, mark: &str) -> Self {
        // Functions and arrays bind tighter than the mark.
        if self.after.is_empty() || self.after.starts_with(')') {
            self.qualified(mark)
        } else {
            let Self { before, after } = self;
            Self {
                before: format!("{before}({mark}"),
                after: format!("){after}"),
            }
        }
    }
}

struct Reader<'a> {
    rest: &'a str,
    /// The first ten names and the first ten parameter types, which a digit repeats.
    /// Each template has its own.
    names: Vec<String>,
    parameters: Vec<Type>,
    depth: usize,
}

impl Reader<'_> {
    fn eat(&mut self, prefix: &str) -> bool {
        let rest = self.rest.strip_prefix(prefix);
        self.rest = rest.unwrap_or(self.rest);
        rest.is_some()
    }

    fn next(&mut self) -> Option<char> {
        let mut rest = self.rest.chars();
        let next = rest.next()?;
        self.rest = rest.as_str();
        Some(next)
    }

    fn digit(&mut self) -> Option<usize> {
        let digit = self.rest.chars().next()?.to_digit(10)?;
        self.next();
        Some(digit as usize)
    }

    fn ty(&mut self) -> Option<Type> {
        if self.depth == DEEPEST {
            return None;
        }
        self.depth += 1;
        let ty = self.ty_inside()?;
        self.depth -= 1;
        (ty.before.len() + ty.after.len() <= LONGEST).then_some(ty)
    }

    fn ty_inside(&mut self) -> Option<Type> {
        if self.eat("?") || self.eat("$$C") {
            let qualifiers = self.qualifiers()?;
            return Some(self.ty()?.qualified(qualifiers));
        }
        if self.eat("$$A6") {
            return self.function();
        }
        if self.eat("$$BY") {
            return self.array();
        }
        if self.eat("$$Q") {
            return self.pointer("&&");
        }
        if self.eat("$$T") {
            return Some(Type::named("std::nullptr_t"));
        }
        Some(Type::named(match self.next()? {
            'P' => return self.pointer("*"),
            'Q' => return self.pointer("* const"),
            'R' => return self.pointer("* volatile"),
            'S' => return self.pointer("* const volatile"),
            'A' => return self.pointer("&"),
            'Y' => return self.array(),
            'T' | 'U' | 'V' => return Some(Type::named(self.name()?)),
            'W' => {
                self.digit()?;
                return Some(Type::named(self.name()?));
            }
            'C' => "signed char",
            'D' => "char",
            'E' => "unsigned char",
            'F' => "short",
            'G' => "unsigned short",
            'H' => "int",
            'I' => "unsigned int",
            'J' => "long",
            'K' => "unsigned long",
            'M' => "float",
            'N' => "double",
            'O' => "long double",
            'X' => "void",
            '_' => match self.next()? {
                'J' => "__int64",
                'K' => "unsigned __int64",
                'N' => "bool",
                'Q' => "char8_t",
                'S' => "char16_t",
                'U' => "char32_t",
                'W' => "wchar_t",
                _ => return None,
            },
            _ => return None,
        }))
    }

    fn qualifiers(&mut self) -> Option<&'static str> {
        Some(match self.next()? {
            'A' => "",
            'B' => " const",
            'C' => " volatile",
            'D' => " const volatile",
            _ => return None,
        })
    }

    fn pointer(&mut self, mark: &str) -> Option<Type> {
        if self.eat("6") {
            return Some(self.function()?.pointed_to(mark));
        }
        if self.eat("8") {
            let class = self.name()?;
            self.skip_modifiers();
            let qualifiers = self.qualifiers()?;
            let mut method = self.function()?;
            method.after += qualifiers;
            return Some(method.pointed_to(&format!("{class}::{mark}")));
        }
        self.skip_modifiers();
        for (member, qualifiers) in [
            ("Q", ""),
            ("R", " const"),
            ("S", " volatile"),
            ("T", " const volatile"),
        ] {
            if self.eat(member) {
                let class = self.name()?;
                let field = self.ty()?.qualified(qualifiers);
                return Some(field.pointed_to(&format!(" {class}::{mark}")));
            }
        }
        let qualifiers = self.qualifiers()?;
        Some(self.ty()?.qualified(qualifiers).pointed_to(mark))
    }

    /// Whether a pointer has 64 bits, is restricted or unaligned.
    fn skip_modifiers(&mut self) {
        while self.eat("E") || self.eat("I") || self.eat("F") {}
    }

    fn array(&mut self) -> Option<Type> {
        let mut dimensions = String::new();
        for _ in 0..self.number()?.parse::<u8>().ok()? {
            dimensions += &format!("[{}]", self.number()?);
        }
        let mut element = self.ty()?;
        if element.after.is_empty() {
            element.before.push(' ');
        }
        element.after.insert_str(0, &dimensions);
        Some(element)
    }

    /// A function type from its calling convention on.
    fn function(&mut self) -> Option<Type> {
        self.next().filter(char::is_ascii_uppercase)?;
        let mut result = self.ty()?;
        let mut parameters: Vec<String> = Vec::new();
        let mut length = 0;
        if !self.eat("X") {
            while !self.eat("@") {
                if self.eat("Z") {
                    parameters.push("...".to_owned());
                    break;
                }
                let parameter = if let Some(earlier) = self.digit() {
                    self.parameters.get(earlier)?.clone()
                } else {
                    let left = self.rest.len();
                    let parameter = self.ty()?;
                    if left - self.rest.len() > 1 && self.parameters.len() < 10 {
                        self.parameters.push(parameter.clone());
                    }
                    parameter
                };
                let parameter = parameter.text();
                length += parameter.len();
                if length > LONGEST {
                    return None;
                }
                parameters.push(parameter);
            }
        }
        // What it may throw: anything or nothing.
        if !self.eat("Z") && !self.eat("_E") {
            return None;
        }
        if result.after.is_empty() {
            result.before.push(' ');
        }
        result.after = format!("({}){}", parameters.join(", "), result.after);
        Some(result)
    }

    /// A name and the scopes around it, innermost first.
    fn name(&mut self) -> Option<String> {
        let mut parts = vec![self.part()?];
        let mut length = parts[0].len();
        while !self.eat("@") {
            let part = self.part()?;
            length += part.len();
            if length > LONGEST {
                return None;
            }
            parts.push(part);
        }
        parts.reverse();
        Some(parts.join("::"))
    }

    fn part(&mut self) -> Option<String> {
        if let Some(earlier) = self.digit() {
            return self.names.get(earlier).cloned();
        }
        let part = if self.eat("?$") {
            self.template()?
        } else if self.eat("?A") {
            self.identifier_or_nothing()?;
            "(anonymous namespace)".to_owned()
        } else {
            self.identifier()?
        };
        self.remember(&part);
        Some(part)
    }

    fn template(&mut self) -> Option<String> {
        let names = std::mem::take(&mut self.names);
        let parameters = std::mem::take(&mut self.parameters);
        let name = self.identifier()?;
        self.remember(&name);
        let mut arguments: Vec<String> = Vec::new();
        let mut length = name.len();
        while !self.eat("@") {
            // An empty pack, or the end of one.
            if self.eat("$$V") || self.eat("$$$V") || self.eat("$$Z") || self.eat("$S") {
                continue;
            }
            let argument = if self.eat("$0") {
                self.number()?
            } else {
                self.ty()?.text()
            };
            length += argument.len();
            if length > LONGEST {
                return None;
            }
            arguments.push(argument);
        }
        self.names = names;
        self.parameters = parameters;
        Some(format!("{name}<{}>", arguments.join(", ")))
    }

    fn identifier(&mut self) -> Option<String> {
        self.identifier_or_nothing().filter(|name| !name.is_empty())
    }

    fn identifier_or_nothing(&mut self) -> Option<String> {
        let (name, rest) = self.rest.split_once('@')?;
        self.rest = rest;
        let plain = |character: char| character.is_alphanumeric() || matches!(character, '_' | '$');
        name.chars().all(plain).then(|| name.to_owned())
    }

    fn remember(&mut self, name: &str) {
        if self.names.len() < 10 && !self.names.iter().any(|known| known == name) {
            self.names.push(name.to_owned());
        }
    }

    /// A digit stands for the number after it; others are hexadecimal, from `A` for zero.
    fn number(&mut self) -> Option<String> {
        let sign = if self.eat("?") { "-" } else { "" };
        if let Some(digit) = self.digit() {
            return Some(format!("{sign}{}", digit + 1));
        }
        let (digits, rest) = self.rest.split_once('@')?;
        self.rest = rest;
        let mut value = 0u64;
        for digit in digits.bytes() {
            let digit = digit.checked_sub(b'A').filter(|digit| *digit < 16)?;
            value = value.checked_mul(16)? | u64::from(digit);
        }
        (!digits.is_empty()).then(|| format!("{sign}{value}"))
    }
}

#[cfg(test)]
mod tests;
