use vlk_ir::ir::{Call, FunctionIr, StmtKind};

/// The parameter and result types the symbols give the functions `ir`
/// calls directly.
pub(super) fn prototypes(
    ir: &FunctionIr,
    symbols: &super::FunctionSymbols<'_>,
) -> vlk_analysis::passes::signature::Prototypes {
    // Not what the analysis of the function adds: a value typed as a pointer
    // by that prints the address of a string and not the string.
    let program: &super::Symbols = symbols;
    let mut prototypes = vlk_analysis::passes::signature::Prototypes::default();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        let StmtKind::Call(Call {
            target: Some(target),
            through: None,
            ..
        }) = &stmt.kind
        else {
            continue;
        };
        if let Some(parameters) = symbols.function_parameters.get(target) {
            prototypes.recovered.insert(*target, parameters.clone());
        }
        let parameters = program
            .function_parameters
            .get(target)
            .cloned()
            .or_else(|| {
                symbols
                    .original_or_printed_function_name(*target)
                    .and_then(|name| {
                        let name = vlk_types::types::sanitize(name);
                        symbols
                            .library_prototypes
                            .get(&name)
                            .or_else(|| {
                                vlk_prototypes::prototypes::of(
                                    &name,
                                    symbols.target_format == Some(vlk_base::target::Format::MachO),
                                )
                            })
                            .map(|prototype| prototype.params.clone())
                    })
            });
        if let Some(parameters) = parameters {
            prototypes.parameters.insert(*target, parameters);
        }
        if let Some(ty) = program.function_returns.get(target) {
            prototypes.returns.insert(*target, ty.clone());
        }
    }
    prototypes
}

pub(crate) fn mentions(text: &str, name: &str) -> bool {
    WordSearch::new(name).contains(text)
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

/// Whole words borrowed from a rendered body, including comments and literals.
pub(super) struct Mentions<'a> {
    text: &'a str,
    words: rustc_hash::FxHashSet<&'a str>,
}

impl<'a> Mentions<'a> {
    pub(super) fn new(text: &'a str) -> Self {
        let words = text
            .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .collect();
        Self { text, words }
    }

    pub(super) fn contains(&self, name: &str) -> bool {
        if !name.is_empty()
            && name
                .bytes()
                .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
        {
            self.words.contains(name)
        } else {
            mentions(self.text, name)
        }
    }
}
