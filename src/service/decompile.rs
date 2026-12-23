use std::borrow::Cow;
use std::collections::BTreeMap;
use std::time::Instant;

use super::{Binary, cached};
use crate::analysis::Analysis;
use crate::deadline::passed;
use crate::error::{Error, Result};
use crate::render;
use crate::sigs::Database;

impl Binary {
    pub fn decompile(
        &mut self,
        addr: u64,
        signatures: Option<&Database>,
        deadline: Option<Instant>,
    ) -> Result<String> {
        self.decompile_with_dependencies(addr, signatures, deadline)
            .map(|rendered| rendered.code)
    }

    /// Renders pseudo-C and the external segment-base reads its caller must bind.
    pub fn decompile_with_dependencies(
        &mut self,
        addr: u64,
        signatures: Option<&Database>,
        deadline: Option<Instant>,
    ) -> Result<render::Rendered> {
        self.refresh_project()?;
        let addr = self.program.image().code_address(addr);
        if !self.program.image().functions.contains_key(&addr) {
            return Err(Error::NoFunctionAt(addr));
        }
        // Names the signatures give change what the rest is inferred from, so
        // they come first and a repeated request renders the same.
        let identified = self.identify_selected(addr, signatures, deadline)?;
        let decoded_strings = if self.string_decoding {
            self.decoded_strings_at(addr, deadline)?.to_vec()
        } else {
            Vec::new()
        };
        let overrides = self.project_signatures(deadline)?;
        self.prepare_structures(addr, deadline)?;
        let Some(function) = self.program.image().functions.get(&addr) else {
            return Err(Error::NoFunctionAt(addr));
        };
        if let Err(source) = cached(&mut self.shared_analyses, &self.program, function, deadline)? {
            return Err(Error::Lift {
                addr,
                source: source.clone(),
            });
        }
        let Some(Ok(analysis)) = self.shared_analyses.get(&addr) else {
            unreachable!("successful analysis is cached");
        };
        self.render_analysis(
            analysis,
            &overrides,
            identified.as_deref(),
            &decoded_strings,
            deadline,
        )
    }

    pub(super) fn render_analysis(
        &self,
        analysis: &Analysis,
        overrides: &std::collections::BTreeMap<u64, crate::types::DeclaredSignature>,
        identified: Option<&str>,
        decoded_strings: &[crate::eval::emulation::DecodedString],
        deadline: Option<Instant>,
    ) -> Result<render::Rendered> {
        passed(deadline)?;
        let mut ir = std::borrow::Cow::Borrowed(&analysis.ir);
        let mut symbols = std::borrow::Cow::Borrowed(&self.symbols);
        let callee_results = crate::analysis::results::callee_results(&self.program, &ir);
        if !callee_results.is_empty() {
            ir.to_mut().callee_results = callee_results;
        }
        self.apply_project(&mut ir, &mut symbols, overrides)?;
        let api_hashes = crate::api_hashes::recover(&self.program, &ir, deadline)?;
        let mut function_symbols = render::FunctionSymbols::new_with_analysis(&symbols, analysis);
        function_symbols.addresses = self.instruction_addresses;
        let decoded = decoded_strings
            .iter()
            .map(|string| (string.site, crate::string_decoding::comment(string)));
        let resolved = api_hashes
            .iter()
            .filter_map(|hash| crate::api_hashes::comment(hash, &ir));
        for (at, text) in decoded.chain(resolved) {
            function_symbols
                .call_comments
                .entry(at)
                .or_default()
                .push(text);
        }
        let mut rendered = render::render_with_symbols(
            &ir,
            &analysis.references,
            &function_symbols,
            &self.data_ranges,
        );
        if let Some(project) = &self.project {
            project.validate_rendered_names(&rendered.code)?;
        }
        self.add_heading(&mut rendered.code, &ir, identified)?;
        Ok(rendered)
    }

    /// Applies the project's annotations to `ir` and `symbols`, and gives
    /// `ir` the declared signatures of its callees. A direct call whose
    /// argument count differs from its callee's declared one is an error.
    fn apply_project(
        &self,
        ir: &mut Cow<'_, crate::ir::FunctionIr>,
        symbols: &mut Cow<'_, render::Symbols>,
        overrides: &BTreeMap<u64, crate::types::DeclaredSignature>,
    ) -> Result<()> {
        let Some(project) = &self.project else {
            return Ok(());
        };
        project.apply(ir.to_mut(), symbols.to_mut())?;
        for (&target, signature) in overrides {
            let statements = ir.blocks.iter().flat_map(|block| &block.stmts);
            for stmt in statements {
                if let crate::ir::StmtKind::Call(crate::ir::Call {
                    target: Some(callee),
                    through: None,
                    args,
                    ..
                }) = &stmt.kind
                    && *callee == target
                    && args
                        .as_ref()
                        .is_none_or(|args| args.len() != signature.params.len())
                {
                    return Err(crate::project::error(
                        "unsupported_signature",
                        format!("call to 0x{target:x} has an incompatible argument count"),
                    ));
                }
            }
            ir.to_mut()
                .callee_signatures
                .insert(target, signature.clone());
        }
        Ok(())
    }

    fn add_heading(
        &self,
        code: &mut String,
        ir: &crate::ir::FunctionIr,
        identified: Option<&str>,
    ) -> Result<()> {
        let addr = ir.addr;
        code.insert_str(
            0,
            &render::seh::comments(&self.program.image().exception_handlers, addr),
        );
        code.insert_str(
            0,
            &render::seh::cpp_comments(&self.program.image().exception_regions, addr),
        );
        code.insert_str(0, &render::classes::comments(ir, self.program.image()));
        if let Some(name) = identified {
            code.insert_str(0, &self.identified_comment(addr, name));
        }
        if let Some(project) = &self.project {
            let declarations = project.declarations()?;
            code.insert_str(0, &project.comments(ir));
            code.insert_str(0, &declarations);
        }
        Ok(())
    }

    fn identified_comment(&self, addr: u64, name: &str) -> String {
        format!(
            "/* identified: {}{} */\n",
            name.replace("*/", "* /"),
            self.program
                .image()
                .functions
                .get(&addr)
                .and_then(|function| function.library.as_ref())
                .map(|evidence| format!(
                    "; {}; exact",
                    evidence
                        .candidates
                        .iter()
                        .map(|candidate| candidate.set.replace("*/", "* /"))
                        .collect::<Vec<_>>()
                        .join(", ")
                ))
                .unwrap_or_default()
        )
    }

    pub(super) fn project_signatures(
        &mut self,
        deadline: Option<Instant>,
    ) -> Result<std::collections::BTreeMap<u64, crate::types::DeclaredSignature>> {
        let Some(project) = self.project.clone() else {
            return Ok(Default::default());
        };
        let targets: std::collections::BTreeSet<_> = project
            .annotations
            .iter()
            .filter_map(|annotation| match annotation.target {
                crate::project::Target::Parameter { function, .. }
                    if annotation.c_type.is_some() =>
                {
                    Some(function)
                }
                crate::project::Target::Signature { function } => Some(function),
                _ => None,
            })
            .collect();
        let mut signatures = std::collections::BTreeMap::new();
        for target in targets {
            let mut ir = self.analysis(target, deadline)?.ir.clone();
            project.apply(&mut ir, &mut self.symbols.clone())?;
            let parameters = crate::project::scalar_parameters(&ir)?;
            signatures.insert(
                target,
                crate::types::DeclaredSignature {
                    params: parameters,
                    ret: ir.ret_type.clone(),
                    variadic: false,
                    abi: Err(crate::types::AbiIssue::UnsupportedType),
                },
            );
        }
        Ok(signatures)
    }
}
