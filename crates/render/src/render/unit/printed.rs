use std::borrow::Cow;

use rustc_hash::FxHashMap;

use super::{END, START, Unit, joined};

/// The functions a program was given one by one, so that what it writes of them compiles
/// as one file.
#[derive(Default)]
pub struct Printed {
    /// By the line that follows what a function needs declared.
    units: FxHashMap<String, Vec<Unit>>,
}

impl Printed {
    pub fn add(&mut self, unit: Unit) {
        let code = unit.code();
        let units = self.units.entry(first_line(&code).to_owned()).or_default();
        if units.iter().all(|known| known.code() != code) {
            units.push(unit);
        }
    }

    /// `text` with the functions it holds whole joined, when there are several.
    #[must_use]
    pub fn joined<'t>(&self, text: &'t str) -> Cow<'t, str> {
        let mut found = Vec::new();
        let mut at = 0;
        while at < text.len() {
            let line = text[at..].find('\n').map_or(text.len(), |end| at + end + 1);
            let start = text[at..line]
                .find(START.trim_end())
                .map_or(at, |start| at + start);
            let length = self
                .units
                .get(first_line(&text[start..]))
                .into_iter()
                .flatten()
                .find_map(|unit| {
                    let code = unit.code();
                    text[start..]
                        .starts_with(&code)
                        .then_some((unit, code.len()))
                });
            at = match length {
                Some((unit, length)) => {
                    found.push((start, start + length, unit));
                    start + length
                }
                None => line,
            };
        }
        if found.len() < 2 {
            return text.into();
        }
        let program = joined(found.iter().map(|(_, _, unit)| *unit));
        let mut output = program.declarations;
        let mut copied = 0;
        for ((start, end, _), function) in found.iter().zip(&program.functions) {
            output.push_str(&text[copied..*start]);
            output.push_str(function);
            copied = *end;
        }
        output.push_str(&text[copied..]);
        output.into()
    }
}

/// The first line of `code` after what it needs declared.
fn first_line(code: &str) -> &str {
    let body = code
        .strip_prefix(START)
        .and_then(|rest| Some(rest.split_once(END)?.1))
        .unwrap_or(code);
    body.lines().next().unwrap_or("")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::render::unit::{Definition, Definitions};
    use vlk_prototypes::prototypes::headers::Platform;

    fn function(name: &str, value: u32) -> Unit {
        let definitions = Definitions::from_iter([Definition::include("stdint.h")]);
        let code = format!("/* {name} */\nuint32_t {name}(void) {{\n    return {value};\n}}\n");
        Unit::new(definitions, code, Platform::default())
    }

    #[test]
    fn the_pieces_of_a_program_are_its_text() {
        let units = vec![function("f", 1), function("g", 3)];
        let joined = crate::render::join(&units);
        assert_eq!(crate::render::pieces(units).collect::<String>(), joined);
    }

    #[test]
    fn functions_among_other_text_share_what_they_need() {
        let mut printed = Printed::default();
        let units = [function("f", 1), function("f", 2), function("g", 3)];
        for unit in &units {
            printed.add(unit.clone());
        }
        let [f, other, g] = units.map(|unit| unit.code());
        assert_eq!(printed.joined(&format!("one {f}")), format!("one {f}"));
        let body = |code: &str| code.split_once(END).unwrap().1.to_owned();
        assert_eq!(
            printed.joined(&format!("first: {f}\nthen\n{g}end")),
            format!(
                "{START}#include <stdint.h>\n{END}first: {}\nthen\n{}end",
                body(&f),
                body(&g)
            )
        );
        // What was changed is no function of the program.
        let changed = other.replace("return 2", "return 4");
        assert_eq!(
            printed.joined(&format!("{changed}{g}")),
            format!("{changed}{g}")
        );
    }
}
