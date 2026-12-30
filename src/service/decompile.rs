use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;
use std::time::Instant;

use rustc_hash::{FxHashMap, FxHashSet};

use super::{Binary, Derived};
use crate::analysis::Analysis;
use crate::analysis::sharing::{Placed, declared_alone, defined_callees, definition};
use crate::api_hashes::ApiHash;
use crate::deadline::passed;
use crate::error::{Error, Result};
use crate::loader::discover::Reference;
use crate::project::{Prepared, Project};
use crate::render;
use crate::types::DeclaredSignature;

impl Binary {
    pub fn decompile(&mut self, addr: u64, deadline: Option<Instant>) -> Result<String> {
        Ok(self.decompile_unit(addr, deadline)?.code())
    }

    /// The printed function, to be joined with others into a program.
    pub fn decompile_unit(&mut self, addr: u64, deadline: Option<Instant>) -> Result<render::Unit> {
        self.refresh_project(deadline)?;
        let addr = self.program.image().code_address(addr);
        let Some(mut unit) = self.printed_before(addr, deadline)? else {
            return Ok(self.decompile_with_hashes(addr, deadline)?.0);
        };
        self.close(&[addr], &mut [&mut unit], deadline)?;
        Ok(unit)
    }

    /// The function as it was printed for another, where what is asked for has nothing more.
    fn printed_before(
        &mut self,
        addr: u64,
        deadline: Option<Instant>,
    ) -> Result<Option<render::Unit>> {
        let Some(Some(unit)) = self.derived.unsettled.get(&addr) else {
            return Ok(None);
        };
        let unit = unit.clone();
        let plain = !self.printing.instruction_addresses
            && !(self.printing.string_decoding
                && !self.decoded_strings_at(addr, deadline)?.is_empty());
        Ok(plain.then_some(unit))
    }

    /// The printed function line by line, with what each word of it is and the instruction
    /// each line is read from.
    pub fn listing(
        &mut self,
        addr: u64,
        deadline: Option<Instant>,
    ) -> Result<render::listing::Listing> {
        let printing = super::Printing {
            instruction_addresses: true,
            ..self.printing
        };
        let unit = self.print_with(printing, |binary| binary.decompile_unit(addr, deadline))?;
        let addr = self.program.image().code_address(addr);
        let image = self.program.image();
        let mut texts = HashMap::new();
        if let Some(Ok(analysis)) = self.derived.analyses.get(&addr) {
            let references = analysis.references.iter();
            for reference in references.filter(|reference| reference.pointer.is_none()) {
                if let Some(text) = &reference.text {
                    texts.entry(text.clone()).or_insert(reference.addr);
                }
            }
        }
        // One that is copied in parts has lost its address.
        if let Some(function) = image.functions.get(&addr) {
            crate::disasm::references(image, function, &mut |reference| {
                if let Reference::Data(address) = reference
                    && let Some(text) = crate::xrefs::strings::whole_at(image, address)
                {
                    texts.entry(text).or_insert(address);
                }
            });
        }
        let symbols = self
            .annotations()?
            .map_or(&self.symbols, |(_, prepared)| &prepared.symbols);
        Ok(unit.listing(symbols, texts))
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
        let parameters = self.definitions(&callees, deadline)?;
        crate::analysis::sharing::apply(&mut analysis, &parameters);
        let kept = |addr| {
            let analysis = self.derived.analyses.get(&addr)?.as_ref().ok()?;
            Some(analysis.ir.clone())
        };
        let (mut unit, api_hashes) =
            self.render_analysis(analysis, &overrides, &decoded_strings, &kept, deadline)?;
        if decoded_strings.is_empty() && !self.printing.instruction_addresses {
            self.derived.unsettled.insert(addr, Some(unit.clone()));
        }
        self.close(&[addr], &mut [&mut unit], deadline)?;
        Ok((unit, api_hashes))
    }

    /// The parameters of each of `callees` as its definition declares them.
    fn definitions(
        &mut self,
        callees: &[u64],
        deadline: Option<Instant>,
    ) -> Result<FxHashMap<u64, Placed>> {
        if callees.is_empty() {
            return Ok(FxHashMap::default());
        }
        let sharing = self.sharing(deadline)?;
        let program = &self.program;
        let Derived {
            analyses, spill, ..
        } = &mut self.derived;
        let functions = callees
            .iter()
            .filter_map(|callee| program.image().functions.get(callee));
        super::analyze_missing(analyses, program, spill.as_ref(), functions, deadline)?;
        let (alone, shared): (Vec<u64>, Vec<u64>) = callees.iter().partition(|callee| {
            let analysis = self.derived.analyses.get(callee);
            analysis.is_none_or(|analysis| {
                (analysis.as_ref()).map_or(true, |analysis| declared_alone(&analysis.ir))
            })
        });
        self.prepare_analyses(&shared, deadline)?;
        self.program.facts().lifts.clear();
        let program = &self.program;
        let Derived {
            analyses,
            shared_analyses,
            ..
        } = &self.derived;
        let placed = crate::parallel::map(&alone, |callee| {
            let mut ir = analyses.get(callee)?.as_ref().ok()?.ir.clone();
            sharing.apply(&mut ir);
            Some((*callee, definition(program, &ir)?))
        });
        let shared = shared.iter().filter_map(|callee| {
            let analysis = shared_analyses.get(callee)?.as_ref().ok()?;
            Some((*callee, definition(program, &analysis.ir)?))
        });
        Ok(placed.into_iter().flatten().chain(shared).collect())
    }

    /// Settles `units`, the functions printed at `addresses`, by what the rest of the program
    /// shows: the definitions of the functions they call, how others call those that have
    /// none, and what others show of the data they name.
    pub(super) fn close(
        &mut self,
        addresses: &[u64],
        units: &mut [&mut render::Unit],
        deadline: Option<Instant>,
    ) -> Result<()> {
        let program: FxHashSet<u64> = self.code_functions().into_iter().collect();
        let mut known: FxHashSet<u64> = addresses
            .iter()
            .map(|addr| self.program.image().code_address(*addr))
            .collect();
        if program.is_subset(&known) {
            render::close(units, &[]);
            return Ok(());
        }
        let sharing = self.sharing(deadline)?;
        let symbols = self
            .annotations()?
            .map_or(&self.symbols, |(_, prepared)| &prepared.symbols);
        let mut related: BTreeSet<u64> = units
            .iter()
            .flat_map(|unit| unit.called())
            .flat_map(|(name, known)| {
                let addresses = symbols.addresses(name).into_iter();
                addresses.map(move |address| (address, known))
            })
            .flat_map(|(address, known)| {
                let defined = program.contains(&address);
                let callers = (!defined && !known).then(|| sharing.naming(address..address + 1));
                defined
                    .then_some(address)
                    .into_iter()
                    .chain(callers.into_iter().flatten())
            })
            .collect();
        related.retain(|addr| program.contains(addr) && !known.contains(addr));
        let mut others = Vec::new();
        loop {
            known.extend(&related);
            self.print_unsettled(&related, deadline)?;
            others.extend(std::mem::take(&mut related));
            let open: Vec<&render::Unit> = others
                .iter()
                .filter_map(|addr| self.derived.unsettled.get(addr)?.as_ref())
                .collect();
            let shown = render::shown(units, &open);
            let users = shown
                .data
                .into_iter()
                .flat_map(|range| sharing.naming(range));
            related.extend(users);
            let symbols = self
                .annotations()?
                .map_or(&self.symbols, |(_, prepared)| &prepared.symbols);
            let callees = shown
                .callees
                .iter()
                .flat_map(|name| symbols.addresses(name));
            related.extend(callees);
            related.retain(|addr| program.contains(addr) && !known.contains(addr));
            if related.is_empty() {
                render::close(units, &open);
                return Ok(());
            }
        }
    }

    /// Prints the functions at `addresses` for [`Self::close`].
    fn print_unsettled(
        &mut self,
        addresses: &BTreeSet<u64>,
        deadline: Option<Instant>,
    ) -> Result<()> {
        let missing: Vec<u64> = addresses
            .iter()
            .copied()
            .filter(|addr| !self.derived.unsettled.contains_key(addr))
            .collect();
        if missing.is_empty() {
            return Ok(());
        }
        let plain = super::Printing {
            string_decoding: false,
            instruction_addresses: false,
        };
        let units = self.print_with(plain, |binary| {
            binary.render_batch(&missing, false, deadline)
        })?;
        // One not printed for lack of time is no function that cannot be printed.
        passed(deadline)?;
        let units = units.into_iter().map(Result::ok);
        self.derived
            .unsettled
            .extend(missing.into_iter().zip(units));
        Ok(())
    }

    pub(super) fn render_analysis(
        &self,
        analysis: Analysis,
        overrides: &BTreeMap<u64, DeclaredSignature>,
        decoded_strings: &[crate::eval::emulation::DecodedString],
        kept: crate::api_hashes::Kept<'_>,
        deadline: Option<Instant>,
    ) -> Result<(render::Unit, Vec<ApiHash>)> {
        passed(deadline)?;
        let mut ir = analysis.ir;
        let annotations = self.annotations()?;
        let mut symbols = std::borrow::Cow::Borrowed(
            annotations.map_or(&self.symbols, |(_, prepared)| &prepared.symbols),
        );
        let callee_results = crate::analysis::results::multiple_results(&self.program, &ir);
        for (target, results) in callee_results {
            ir.callee_mut(target).results = Some(results);
        }
        let mut missing = Vec::new();
        if let Some((project, prepared)) = annotations {
            missing = project.apply(prepared, &mut ir, &mut symbols)?;
            apply_overrides(&mut ir, overrides)?;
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
        let mut heading = self.heading(&ir, annotations);
        let missing = missing.into_iter();
        heading.extend(missing.map(|entry| crate::project::missing_comment(entry, &ir)));
        let written = annotations.filter(|_| !function_symbols.written.is_empty());
        let written = written.map_or(Vec::new(), |(project, _)| project.write_comments(&ir));
        let mut unit = render::render_owned(
            ir,
            &analysis.references,
            &function_symbols,
            &self.data_ranges,
            deadline,
        )?;
        if let Some((project, _)) = annotations {
            project.validate_names(&unit)?;
        }
        let unprinted = written
            .into_iter()
            .filter(|(write, _)| unit.unprinted.contains(write));
        heading.extend(unprinted.map(|(_, comment)| comment));
        for comment in heading {
            unit.comment(&comment);
        }
        if let Some(declarations) = annotations.and_then(|(_, prepared)| prepared.declarations()) {
            unit.declare(&declarations);
        }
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

    /// The comments ahead of the function `ir`.
    fn heading(
        &self,
        ir: &crate::ir::FunctionIr,
        annotations: Option<(&Project, &Prepared)>,
    ) -> Vec<String> {
        let addr = ir.addr;
        let image = self.program.image();
        let mut comments = vec![
            render::seh::comments(&image.exception_handlers, image.isa, addr),
            render::seh::cpp_comments(&image.exception_regions, addr),
            render::classes::comments(ir, image),
            self.unresolved_comments(ir),
        ];
        comments.extend(self.identified(addr).map(identified_comment));
        comments.extend(annotations.map(|(project, _)| project.comments(ir)));
        comments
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
        if let Some(crate::ir::Call {
            target: Some(target),
            through: None,
            args,
            ..
        }) = stmt.call()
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
