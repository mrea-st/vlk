use std::collections::BTreeMap;
use std::sync::Arc;
use std::time::Instant;

use super::Binary;
use crate::analysis::Analysis;
use crate::analysis::sharing::{defined_callees, definition};
use crate::api_hashes::ApiHash;
use crate::deadline::passed;
use crate::error::{Error, Result};
use crate::project::{Prepared, Project};
use crate::render;
use crate::types::DeclaredSignature;

impl Binary {
    pub fn decompile(&mut self, addr: u64, deadline: Option<Instant>) -> Result<String> {
        Ok(self.decompile_unit(addr, deadline)?.code())
    }

    /// The printed function, to be joined with others into a program.
    pub fn decompile_unit(&mut self, addr: u64, deadline: Option<Instant>) -> Result<render::Unit> {
        Ok(self.decompile_with_hashes(addr, deadline)?.0)
    }

    /// Renders pseudo-C and the external segment-base reads its caller must bind.
    pub fn decompile_with_dependencies(
        &mut self,
        addr: u64,
        deadline: Option<Instant>,
    ) -> Result<render::Rendered> {
        Ok(self.decompile_unit(addr, deadline)?.rendered())
    }

    /// The printed function with the API hashes found for its comments.
    pub(super) fn decompile_with_hashes(
        &mut self,
        addr: u64,
        deadline: Option<Instant>,
    ) -> Result<(render::Unit, Vec<ApiHash>)> {
        self.refresh_project(deadline)?;
        let addr = self.program.image().code_address(addr);
        if !self.program.image().functions.contains_key(&addr) {
            return Err(Error::NoFunctionAt(addr));
        }
        let decoded_strings = if self.printing.string_decoding {
            self.decoded_strings_at(addr, deadline)?.to_vec()
        } else {
            Vec::new()
        };
        let overrides = self.declared_signatures(deadline)?;
        let mut analysis = self.analysis(addr, deadline)?.clone();
        let callees: Vec<u64> = defined_callees(self.program.image(), &analysis.ir)
            .into_iter()
            .collect();
        self.prepare_analyses(&callees, deadline)?;
        let parameters = callees
            .into_iter()
            .filter_map(|callee| {
                let analysis = self.derived.shared_analyses.get(&callee)?.as_ref().ok()?;
                Some((callee, definition(&self.program, &analysis.ir)?))
            })
            .collect();
        crate::analysis::sharing::apply(&mut analysis, &parameters);
        let kept = |addr| {
            let analysis = self.derived.analyses.get(&addr)?.as_ref().ok()?;
            Some(analysis.ir.clone())
        };
        self.render_analysis(&analysis, &overrides, &decoded_strings, &kept, deadline)
    }

    pub(super) fn render_analysis(
        &self,
        analysis: &Analysis,
        overrides: &BTreeMap<u64, DeclaredSignature>,
        decoded_strings: &[crate::eval::emulation::DecodedString],
        kept: crate::api_hashes::Kept<'_>,
        deadline: Option<Instant>,
    ) -> Result<(render::Unit, Vec<ApiHash>)> {
        passed(deadline)?;
        let mut ir = std::borrow::Cow::Borrowed(&analysis.ir);
        let annotations = self.annotations()?;
        let mut symbols = std::borrow::Cow::Borrowed(
            annotations.map_or(&self.symbols, |(_, prepared)| &prepared.symbols),
        );
        let callee_results = crate::analysis::results::multiple_results(&self.program, &ir);
        for (target, results) in callee_results {
            ir.to_mut().callee_mut(target).results = Some(results);
        }
        if let Some((project, prepared)) = annotations {
            project.apply(prepared, ir.to_mut(), &mut symbols)?;
            apply_overrides(ir.to_mut(), overrides)?;
        }
        let api_hashes = crate::api_hashes::recover(
            &self.program,
            &self.derived.resolvers,
            kept,
            &ir,
            deadline,
        )?;
        let mut function_symbols = render::FunctionSymbols::new(&symbols);
        function_symbols.addresses = self.printing.instruction_addresses;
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
        let mut unit = render::render_with_symbols(
            &ir,
            &analysis.references,
            &function_symbols,
            &self.data_ranges,
            deadline,
        )?;
        if let Some((project, _)) = annotations {
            project.validate_names(&unit)?;
        }
        self.add_heading(&mut unit, &ir, annotations);
        Ok((unit, api_hashes))
    }

    /// The annotation project with what it changes for every function.
    pub(super) fn annotations(&self) -> Result<Option<(&Project, &Prepared)>> {
        let Some(project) = &self.project else {
            return Ok(None);
        };
        let prepared = &self.derived.prepared;
        if prepared.get().is_none() {
            let image = self.program.image();
            let layout = crate::project::Layout::of(image.isa, image.format);
            let _ = prepared.set(project.prepare(layout, &self.symbols)?);
        }
        Ok(prepared.get().map(|prepared| (project, prepared)))
    }

    fn add_heading(
        &self,
        unit: &mut render::Unit,
        ir: &crate::ir::FunctionIr,
        annotations: Option<(&Project, &Prepared)>,
    ) {
        let addr = ir.addr;
        let image = self.program.image();
        unit.comment(&render::seh::comments(
            &image.exception_handlers,
            image.isa,
            addr,
        ));
        unit.comment(&render::seh::cpp_comments(&image.exception_regions, addr));
        unit.comment(&render::classes::comments(ir, image));
        unit.comment(&self.unresolved_comments(ir));
        if let Some(evidence) = self.identified(addr) {
            unit.comment(&identified_comment(evidence));
        }
        if let Some((project, prepared)) = annotations {
            unit.comment(&project.comments(ir));
            if let Some(declarations) = prepared.declarations() {
                unit.declare(&declarations);
            }
        }
    }

    /// The relocations in the function that were not applied, so that what it
    /// takes from their fields is not taken for what the program computes.
    fn unresolved_comments(&self, ir: &crate::ir::FunctionIr) -> String {
        let image = self.program.image();
        let mut end = ir.addr.saturating_add(ir.size);
        let known = image.functions.get(&ir.addr);
        if known.is_none_or(|function| function.size.is_none())
            && let Some((next, _)) = image.functions.range(ir.addr.saturating_add(1)..).next()
        {
            end = end.min(*next);
        }
        image
            .unresolved_relocations
            .range(ir.addr..end)
            .map(|(at, relocation)| {
                format!(
                    "/* relocation not applied at 0x{at:x}: {} */\n",
                    vlk_base::text::in_comment(relocation)
                )
            })
            .collect()
    }

    /// The signatures the annotations declare functions to have, by address.
    pub(super) fn declared_signatures(
        &mut self,
        deadline: Option<Instant>,
    ) -> Result<Arc<BTreeMap<u64, DeclaredSignature>>> {
        if let Some(signatures) = &self.derived.declared_signatures {
            return Ok(Arc::clone(signatures));
        }
        let Some(project) = &self.project else {
            return Ok(Arc::default());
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
        let mut signatures = BTreeMap::new();
        for target in targets {
            let ir = self.annotated_ir(target, deadline)?;
            let parameters = crate::project::scalar_parameters(&ir)?;
            signatures.insert(
                target,
                DeclaredSignature {
                    params: parameters,
                    ret: ir.declaration.ret_type,
                    variadic: false,
                    abi: Err(crate::types::AbiIssue::UnsupportedType),
                },
            );
        }
        let signatures = Arc::new(signatures);
        self.derived.declared_signatures = Some(Arc::clone(&signatures));
        Ok(signatures)
    }
}

/// Gives `ir` the declared signatures of its callees. A direct call whose argument
/// count differs from its callee's declared one is an error.
fn apply_overrides(
    ir: &mut crate::ir::FunctionIr,
    overrides: &BTreeMap<u64, DeclaredSignature>,
) -> Result<()> {
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        if let crate::ir::StmtKind::Call(crate::ir::Call {
            target: Some(target),
            through: None,
            args,
            ..
        }) = &stmt.kind
            && let Some(signature) = overrides.get(target)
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
    for (target, signature) in overrides {
        ir.callee_mut(*target).signature = Some(signature.clone());
    }
    Ok(())
}

fn identified_comment(evidence: &crate::loader::library::Evidence) -> String {
    let sets: Vec<_> = evidence
        .candidates
        .iter()
        .map(|candidate| vlk_base::text::in_comment(&candidate.set))
        .collect();
    format!(
        "/* identified: {}; {}; exact */\n",
        vlk_base::text::in_comment(&evidence.candidates[0].name),
        sets.join(", ")
    )
}
