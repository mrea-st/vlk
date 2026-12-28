use std::collections::BTreeMap;
use std::time::Instant;

use super::{Binary, Derived, Identification, Match};
use crate::deadline::passed;
use crate::error::Result;
use crate::loader;
use crate::loader::library::Certainty;
use crate::render;
use crate::sigs::{self, Database, MatchScope, Signatures};

impl Binary {
    /// What the signatures show the function to be, where they leave no doubt.
    pub(super) fn identified(&self, addr: u64) -> Option<&crate::loader::library::Evidence> {
        self.program
            .image()
            .functions
            .get(&addr)?
            .library
            .as_deref()
            .filter(|evidence| evidence.certainty == Certainty::Exact)
    }

    /// Signatures of the named functions; Err once `deadline` passes.
    pub fn build_signatures(&mut self, deadline: Option<Instant>) -> Result<Database> {
        passed(deadline)?;
        if self.options.select_image() {
            let entries = sigs::image_entries(self.program.image(), deadline)?;
            let mut database = Database::new(entries);
            database.sources.push(
                self.path()
                    .file_name()
                    .unwrap_or_default()
                    .to_string_lossy()
                    .into_owned(),
            );
            Ok(database)
        } else {
            sigs::build(&self.source, deadline)
        }
    }

    pub(crate) fn symbolic_identifications(
        &self,
    ) -> Result<&BTreeMap<u64, crate::loader::library::Evidence>> {
        if let Some(matches) = self.symbolic_identifications.get() {
            return Ok(matches);
        }
        let isa = self.program.image().isa;
        let signatures =
            if self.options.signatures.defaults && self.signature_database.entries.is_empty() {
                Signatures::bundled(isa)
            } else {
                Signatures::of(&self.signature_database, isa)
            };
        let matches: BTreeMap<u64, crate::loader::library::Evidence> =
            sigs::identify(self.program.image(), &signatures, None, MatchScope::All)?
                .into_iter()
                .collect();
        let _ = self.symbolic_identifications.set(matches);
        Ok(self
            .symbolic_identifications
            .get()
            .expect("identifications were initialized"))
    }

    /// Matches instruction signatures and names unnamed functions; Err once `deadline` passes.
    pub fn identify(
        &mut self,
        database: &Database,
        deadline: Option<Instant>,
    ) -> Result<Identification> {
        self.cache = None;
        self.derived.similarity = None;
        let mut combined =
            if self.options.signatures.defaults && self.signature_database.entries.is_empty() {
                sigs::bundled(self.program.image().isa)
            } else {
                self.signature_database.clone()
            };
        let source = if database.sources.is_empty() {
            "user database".to_owned()
        } else {
            database.sources.join(", ")
        };
        // A database given again adds nothing.
        let known: rustc_hash::FxHashSet<&sigs::Entry> = combined.entries.iter().collect();
        let added: Vec<sigs::Entry> = database
            .entries
            .iter()
            .map(|entry| {
                let mut entry = entry.clone();
                if entry.set.is_none() {
                    entry.set = Some(source.clone());
                }
                entry
            })
            .filter(|entry| !known.contains(entry))
            .collect();
        combined.entries.extend(added);
        for name in &database.sources {
            if !combined.sources.contains(name) {
                combined.sources.push(name.clone());
            }
        }
        let signatures = Signatures::of(&combined, self.program.image().isa);
        let mut result = self.apply_signatures(&signatures, deadline, MatchScope::All)?;
        let image = self.program.image();
        result.matches.retain(|found| image.in_scope(found.addr));
        result.candidates.retain(|(addr, _)| image.in_scope(*addr));
        self.signature_database = combined;
        Ok(result)
    }

    pub(super) fn apply_signatures(
        &mut self,
        signatures: &Signatures<'_>,
        deadline: Option<Instant>,
        scope: MatchScope,
    ) -> Result<Identification> {
        crate::timing::scope!("service::apply_signatures");
        self.symbolic_identifications = std::sync::OnceLock::new();
        let (result, renamed) = self
            .program
            .rename(|image| name_functions(image, signatures, deadline, scope));
        if renamed {
            self.symbols = render::callee_names(&self.program);
            self.data_ranges = render::data_ranges(self.program.image());
            self.derived = Derived::default();
        }
        result
    }
}

/// Finds the functions `signatures` describe, and names those without a name. An error
/// leaves the image as it was.
fn name_functions(
    image: &mut loader::Image,
    signatures: &Signatures<'_>,
    deadline: Option<Instant>,
    scope: MatchScope,
) -> Result<Identification> {
    let arm_modes = image.arm_modes.clone();
    let discovered = sigs::discover_arm32(image, signatures, deadline)?;
    let identified = match sigs::identify(image, signatures, deadline, scope) {
        Ok(identified) => identified,
        Err(error) => {
            for address in discovered {
                image.functions.remove(&address);
            }
            image.arm_modes = arm_modes;
            return Err(error);
        }
    };
    let mut matches = Vec::new();
    let mut candidates = Vec::new();
    for function in image.functions.values_mut() {
        if function.sources.contains(&loader::NameSource::Signature)
            && function
                .library
                .as_ref()
                .is_some_and(|evidence| evidence.certainty == Certainty::Exact)
        {
            function.name = None;
        }
        function.library = None;
    }
    for (addr, evidence) in identified {
        let Some(function) = image.functions.get_mut(&addr) else {
            continue;
        };
        function.library = Some(Box::new(evidence.clone()));
        if evidence.certainty != Certainty::Exact {
            candidates.push((addr, evidence));
            continue;
        }
        let matched = evidence.candidates[0].name.clone();
        let current = function.name.clone();
        if current.is_none() {
            function.name = Some(matched.clone());
            if !function.sources.contains(&loader::NameSource::Signature) {
                function.sources.push(loader::NameSource::Signature);
            }
        }
        matches.push(Match {
            addr,
            size: function.size,
            current,
            matched,
            evidence,
        });
    }
    Ok(Identification {
        matches,
        candidates,
    })
}
