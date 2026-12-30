//! Reading and changing the annotations of an open binary, which a file keeps, or the binary
//! itself where it is held in memory and its options name none.

use super::Binary;
use std::collections::BTreeMap;
use std::time::Instant;

use crate::error::Result;
use crate::project::{Annotation, Project, Target};
use crate::render::listing::Listing;

impl Binary {
    pub fn project(&self) -> Option<&Project> {
        self.project.as_ref()
    }

    /// What annotates each variable of the function at `addr`, by its name in `listing`. One
    /// that no annotation can name is left out.
    pub fn variables(
        &mut self,
        addr: u64,
        listing: &Listing,
        deadline: Option<Instant>,
    ) -> Result<BTreeMap<String, Target>> {
        let addr = self.program.image().code_address(addr);
        let ir = self.annotated_ir(addr, deadline)?;
        Ok(crate::project::targets(&ir, listing))
    }

    /// What the annotations give that the function of `listing` does not follow, each with a
    /// sentence that says why.
    #[must_use]
    pub fn unapplied<'a>(&'a self, listing: &'a Listing) -> Vec<(&'a Target, &'a str)> {
        let entries = self.project.iter().flat_map(|project| &project.annotations);
        let entries: Vec<_> = entries.collect();
        let unapplied = listing.unapplied.iter();
        unapplied
            .map(|(number, sentence)| (&entries[*number].target, &**sentence))
            .collect()
    }

    /// Sets one annotation in place of any other of the same target.
    pub fn annotate(&mut self, annotation: Annotation) -> Result<()> {
        self.update_project(|project| {
            project.set(annotation);
            Ok(())
        })
    }

    /// Removes one annotation; false when there was none.
    pub fn unannotate(&mut self, target: &Target) -> Result<bool> {
        self.update_project(|project| Ok(project.remove(target)))
    }

    /// The annotation document, which is created when there is none.
    pub fn export_project(&mut self) -> Result<Project> {
        match &self.project {
            Some(project) => {
                let mut project = project.clone();
                project.set_raw_mapping(self.options.raw.as_ref())?;
                Ok(project)
            }
            None => self.update_project(|project| Ok(project.clone())),
        }
    }

    /// Replaces the annotations with those of a document for the same file.
    pub fn import_project(&mut self, mut imported: Project) -> Result<()> {
        let raw = self.options.raw.clone();
        if imported.raw.is_some() && imported.raw != raw {
            return Err(crate::project::error(
                "invalid_mapping",
                "imported project uses a different raw mapping",
            ));
        }
        imported.raw = raw;
        self.update_project(|project| {
            *project = imported;
            Ok(())
        })
    }

    pub(crate) fn update_project<T>(
        &mut self,
        change: impl FnOnce(&mut Project) -> Result<T>,
    ) -> Result<T> {
        let raw = self.options.raw.as_ref();
        let change = |project: &mut Project| {
            project.set_raw_mapping(raw)?;
            change(project)
        };
        let digest = &mut self.project_digest;
        if let Some(path) = &self.project_path {
            let result = crate::project::update_cached(&self.source, Some(path), digest, change)?;
            self.refresh_project(None)?;
            return Ok(result);
        }
        let current = self.project.clone();
        let (project, result) = crate::project::changed(current, &self.source, digest, change)?;
        self.replace_project(Some(project), None)?;
        Ok(result)
    }
}
