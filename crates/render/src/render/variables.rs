use super::function::mentioned_names;
use vlk_ir::ir::{Call, FunctionIr};

/// The parameter and result types the symbols give the functions `ir`
/// calls directly.
pub(super) fn prototypes(
    ir: &FunctionIr,
    symbols: &super::FunctionSymbols<'_>,
) -> vlk_analysis::passes::signature::Prototypes {
    // Not what the analysis of the function adds: a value typed as a pointer
    // by that prints the address of a string and not the string.
    let mut prototypes = vlk_analysis::passes::signature::Prototypes::default();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        let Some(Call {
            target: Some(target),
            through: None,
            ..
        }) = stmt.call()
        else {
            continue;
        };
        if let Some(arguments) = ir
            .callee(*target)
            .and_then(|callee| callee.arguments.as_ref())
        {
            prototypes.recovered.insert(*target, arguments.clone());
        }
        let parameters = symbols
            .original_or_printed_function_name(*target)
            .and_then(|name| symbols.library_prototype(name))
            .map(|prototype| &prototype.params)
            .or_else(|| symbols.runtime_parameters.get(target))
            .cloned();
        if let Some(parameters) = parameters {
            prototypes.parameters.insert(*target, parameters);
        }
        if let Some(ty) = symbols.function_returns.get(target) {
            prototypes.returns.insert(*target, ty.clone());
        }
    }
    prototypes
}

/// Whether `text` has the name of a variable, `name`, or a path from one.
pub(crate) fn mentions(text: &str, name: &str) -> bool {
    WordSearch::new(name).contains(text)
        && (!is_identifier(name) || mentioned_names(text).any(|mentioned| mentioned == name))
}

fn is_identifier(name: &str) -> bool {
    !name.is_empty()
        && name
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
}

/// A whole-word search whose substring finder can be reused across lines.
pub(super) struct WordSearch<'a> {
    finder: memchr::memmem::Finder<'a>,
}

impl<'a> WordSearch<'a> {
    pub(super) fn new(name: &'a str) -> Self {
        Self {
            finder: memchr::memmem::Finder::new(name),
        }
    }

    pub(super) fn contains(&self, text: &str) -> bool {
        let word = |byte: u8| byte.is_ascii_alphanumeric() || byte == b'_';
        let bytes = text.as_bytes();
        let name = self.finder.needle();
        if name.is_empty() {
            // Empty string matches occur only at UTF-8 character boundaries.
            return text.match_indices("").any(|(at, _)| {
                (at == 0 || !word(bytes[at - 1])) && !bytes.get(at).copied().is_some_and(word)
            });
        }
        self.finder.find_iter(bytes).any(|at| {
            (at == 0 || !word(bytes[at - 1]))
                && !bytes.get(at + name.len()).copied().is_some_and(word)
        })
    }
}

/// The names in a rendered body, without members and the words of literals.
pub(super) struct Mentions<'a> {
    text: &'a str,
    words: rustc_hash::FxHashSet<&'a str>,
}

impl<'a> Mentions<'a> {
    pub(super) fn new(text: &'a str) -> Self {
        Self::of(text, mentioned_names(text))
    }

    /// The same, where `words` are the names [`mentioned_names`] finds in `text`.
    pub(super) fn of(text: &'a str, words: impl Iterator<Item = &'a str>) -> Self {
        let words = words.collect();
        Self { text, words }
    }

    /// Each name once, in no order.
    pub(super) fn words(&self) -> impl Iterator<Item = &'a str> + '_ {
        self.words.iter().copied()
    }

    pub(super) fn contains(&self, name: &str) -> bool {
        if is_identifier(name) {
            self.words.contains(name)
        } else {
            mentions(self.text, name)
        }
    }
}
