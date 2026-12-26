use std::ops::Range;

use super::bundled::Bundled;
use super::{Database, Entry};
use vlk_base::target::Isa;

/// The signatures for one instruction set to match, each at its position in the order of
/// the lengths of the bodies and then of the bodies.
pub struct Signatures<'a>(Source<'a>);

enum Source<'a> {
    Bundled(Bundled),
    Loaded {
        entries: Vec<&'a Entry>,
        /// The set of those that name none.
        sources: String,
    },
}

impl<'a> Signatures<'a> {
    /// Those built into the program.
    #[must_use]
    pub fn bundled(isa: Isa) -> Self {
        Self(Bundled::of(isa).map_or_else(
            || Source::Loaded {
                entries: Vec::new(),
                sources: String::new(),
            },
            Source::Bundled,
        ))
    }

    #[must_use]
    pub fn of(database: &'a Database, isa: Isa) -> Self {
        let mut entries: Vec<_> = database
            .entries
            .iter()
            .filter(|entry| entry.isa == isa)
            .collect();
        entries.sort_by_key(|entry| (entry.bytes.len(), &entry.bytes));
        Self(Source::Loaded {
            entries,
            sources: database.sources.join(", "),
        })
    }

    /// The first position whose body is not `before`, which holds up to there.
    fn first_not(&self, before: impl Fn(&[u8]) -> bool) -> usize {
        match &self.0 {
            Source::Bundled(bundled) => bundled
                .records()
                .partition_point(|record| before(bundled.body(record))),
            Source::Loaded { entries, .. } => entries.partition_point(|entry| before(&entry.bytes)),
        }
    }

    /// Whether a body has one of the lengths `sizes`.
    pub(super) fn has_size(&self, sizes: Range<u64>) -> bool {
        let below = |size: u64| self.first_not(|body| (body.len() as u64) < size);
        below(sizes.start) < below(sizes.end)
    }

    /// The positions of those with this body.
    pub(super) fn with_body(&self, bytes: &[u8]) -> Range<usize> {
        let sought = (bytes.len(), bytes);
        self.first_not(|body| (body.len(), body) < sought)
            ..self.first_not(|body| (body.len(), body) <= sought)
    }

    pub(super) fn bodies(&self) -> impl Iterator<Item = &[u8]> {
        (0..self.first_not(|_| true)).map(|at| match &self.0 {
            Source::Bundled(bundled) => bundled.body(&bundled.records()[at]),
            Source::Loaded { entries, .. } => &entries[at].bytes,
        })
    }

    pub(super) fn name(&self, at: usize) -> &[u8] {
        match &self.0 {
            Source::Bundled(bundled) => bundled.name(&bundled.records()[at]),
            Source::Loaded { entries, .. } => entries[at].name.as_bytes(),
        }
    }

    pub(super) fn set(&self, at: usize) -> &[u8] {
        match &self.0 {
            Source::Bundled(bundled) => bundled.set(&bundled.records()[at]),
            Source::Loaded { entries, sources } => {
                entries[at].set.as_ref().unwrap_or(sources).as_bytes()
            }
        }
    }

    pub(super) fn calls(&self, at: usize) -> Vec<&[u8]> {
        match &self.0 {
            Source::Bundled(bundled) => bundled.calls(&bundled.records()[at]).collect(),
            Source::Loaded { entries, .. } => {
                entries[at].calls.iter().map(String::as_bytes).collect()
            }
        }
    }

    pub(super) fn constants(&self, at: usize) -> Vec<&[u8]> {
        match &self.0 {
            Source::Bundled(bundled) => bundled.constants(&bundled.records()[at]).collect(),
            Source::Loaded { entries, .. } => {
                entries[at].constants.iter().map(Vec::as_slice).collect()
            }
        }
    }
}
