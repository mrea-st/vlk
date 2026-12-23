use std::collections::BTreeMap;
use std::time::Instant;

use super::{Binary, Identification, Match, SignatureBuild};
use crate::deadline::passed;
use crate::error::Result;
use crate::loader;
use crate::loader::library::Certainty;
use crate::render;
use crate::sigs::{self, Database, MatchScope};
use std::borrow::Cow;

impl Binary {
    pub(super) fn identify_selected(
        &mut self,
        addr: u64,
        signatures: Option<&Database>,
        deadline: Option<Instant>,
    ) -> Result<Option<String>> {
        match signatures {
            Some(database) => Ok(self
                .identify(database, deadline)?
                .matches
                .into_iter()
                .find(|matched| matched.addr == addr)
                .map(|matched| matched.matched)),
            None => Ok(self
                .program
                .image()
                .functions
                .get(&addr)
                .and_then(|function| {
                    let evidence = function.library.as_ref()?;
                    (evidence.certainty == Certainty::Exact)
                        .then(|| evidence.candidates[0].name.clone())
                })),
        }
    }

    /// Signatures of the named functions; Err once `deadline` passes.
    pub fn build_signatures(&mut self, deadline: Option<Instant>) -> Result<SignatureBuild> {
        passed(deadline)?;
        let database = if self.options.arch.is_some() || self.options.raw.is_some() {
            let entries = sigs::image_entries(self.program.image(), deadline)?;
            let mut database = Database::new(entries);
            database.sources.push(
                self.path
                    .file_name()
                    .unwrap_or_default()
                    .to_string_lossy()
                    .into_owned(),
            );
            database
        } else {
            sigs::build(&self.path, deadline)?
        };
        Ok(SignatureBuild {
            database,
            failures: Vec::new(),
        })
    }

    pub(crate) fn symbolic_identifications(
        &self,
    ) -> Result<&BTreeMap<u64, crate::loader::library::Evidence>> {
        if let Some(matches) = self.symbolic_identifications.get() {
            return Ok(matches);
        }
        let database =
            if self.signature_options.defaults && self.signature_database.entries.is_empty() {
                sigs::bundled(self.program.image().isa)
            } else {
                self.signature_database.as_ref()
            };
        let matches: BTreeMap<u64, crate::loader::library::Evidence> =
            sigs::identify(self.program.image(), database, None, MatchScope::All)?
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
        self.similarity = None;
        let mut combined =
            if self.signature_options.defaults && self.signature_database.entries.is_empty() {
                sigs::bundled(self.program.image().isa).clone()
            } else {
                self.signature_database.as_ref().clone()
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
        let result = self.apply_signatures(&combined, deadline, MatchScope::All)?;
        self.signature_database = Cow::Owned(combined);
        Ok(result)
    }

    pub(super) fn apply_signatures(
        &mut self,
        database: &Database,
        deadline: Option<Instant>,
        scope: MatchScope,
    ) -> Result<Identification> {
        crate::timing::scope!("service::apply_signatures");
        let _ = self.symbolic_identifications.take();
        let (result, renamed) = self
            .program
            .rename(|image| name_functions(image, database, deadline, scope));
        if renamed {
            self.navigation = None;
            self.similarity = None;
            self.symbols = render::callee_names(&self.program);
            self.analyses.clear();
            self.shared_analyses.clear();
            self.sharing = None;
            self.summaries = Default::default();
            self.decoded_strings.clear();
            self.data_ranges = render::data_ranges(self.program.image());
            self.analysis_key = None;
        }
        result
    }
}

/// Finds the functions `database` describes, and names those without a name. An error
/// leaves the image as it was.
fn name_functions(
    image: &mut loader::Image,
    database: &Database,
    deadline: Option<Instant>,
    scope: MatchScope,
) -> Result<Identification> {
    let arm_modes = image.arm_modes.clone();
    let discovered = sigs::discover_arm32(image, database, deadline)?;
    let identified = match sigs::identify(image, database, deadline, scope) {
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
        failures: Vec::new(),
    })
}
