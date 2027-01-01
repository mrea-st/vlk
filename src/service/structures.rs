//! What is recovered of structures, as the printed functions name it.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, OnceLock};
use std::time::Instant;

use rustc_hash::FxHashMap;

use super::{Binary, Derived, analyzed};
use crate::analysis::shared_structures::Sharing;
use crate::analysis::structures::element_name;
use crate::error::Result;
use crate::ir::FunctionIr;
use crate::loader::Function;
use crate::program::Program;
use crate::project::{Offset, Place, Prepared, Target};
use crate::render::Symbols;
use crate::types::{Origin, Structure, split_element, vacant};

/// A structure that no debug information declares, or the elements of one of its arrays.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Recovered {
    /// Its tag, as the functions print it.
    pub name: String,
    /// What a project file knows it by, where it has a place for that.
    pub place: Option<Place>,
    /// Where the array of these elements is in the structure at that place.
    pub element: Option<Offset>,
    /// The names the project gives its members, by their offsets.
    pub members: BTreeMap<u64, String>,
    /// The functions that have a pointer to the structure or name it.
    pub functions: Vec<u64>,
}

impl Recovered {
    /// The annotation that names it is for this.
    #[must_use]
    pub fn target(&self) -> Option<Target> {
        let (place, element) = (self.place.clone()?, self.element);
        Some(Target::Structure { place, element })
    }

    /// The annotation that names its member `name`, as it is printed, is for this.
    #[must_use]
    pub fn member(&self, name: &str) -> Option<Target> {
        let mut given = self.members.iter();
        let offset = match given.find(|(_, given)| *given == name) {
            Some((offset, _)) => *offset,
            None => u64::from_str_radix(name.strip_prefix("f_")?, 16).ok()?,
        };
        Some(Target::Member {
            place: self.place.clone()?,
            element: self.element,
            offset: Offset(offset),
        })
    }
}

/// The names a project gives recovered structures, by the tags those have before the
/// functions have names.
#[derive(Default)]
pub(super) struct Given {
    tags: FxHashMap<String, String>,
    members: FxHashMap<String, BTreeMap<u64, String>>,
    /// The targets of the annotations that name nothing, each with the reason.
    refused: Vec<(Target, String)>,
}

/// The structures the functions of a binary share, with the names they are printed by.
#[derive(Clone, Copy)]
pub(super) struct Structures<'a> {
    sharing: &'a Sharing,
    given: &'a Given,
    symbols: &'a Symbols,
    functions: &'a BTreeMap<u64, Function>,
}

impl<'a> Structures<'a> {
    /// `prepared` has the names of the project, if there is one, and `symbols` those of the
    /// file.
    pub(super) fn new(
        sharing: &'a Sharing,
        given: &'a Given,
        prepared: &'a OnceLock<Prepared>,
        symbols: &'a Symbols,
        program: &'a Program,
    ) -> Self {
        Self {
            sharing,
            given,
            symbols: prepared.get().map_or(symbols, |prepared| &prepared.symbols),
            functions: &program.image().functions,
        }
    }

    /// Gives `ir` the structures it shares, and all it has the names they are printed by.
    pub(super) fn apply(&self, ir: &mut FunctionIr) {
        self.sharing.apply(ir);
        for structure in &mut ir.types.structures {
            if let Some(names) = self.given.members.get(&structure.name) {
                structure.names.clone_from(names);
            }
        }
        crate::analysis::structures::retag(ir, &|tag| self.printed(tag));
    }

    /// What is printed for `tag`, where that is another: the name the project gives it, or
    /// the tag with that of the function.
    fn printed(&self, tag: &str) -> Option<String> {
        if let Some(name) = self.given.tags.get(tag) {
            return Some(name.clone());
        }
        let (structure, element) = split_element(tag);
        if let Some(name) = self.given.tags.get(structure) {
            let given = |name: &str| self.given.tags.values().any(|known| known == name);
            return Some(vacant(&format!("{name}{element}"), given));
        }
        let name = |addr| self.symbols.functions.get(&addr).map(String::as_str);
        let named = Origin::named(structure, name)?;
        // A name may read as the address of another function.
        let is_address = Origin::read(&named).is_some_and(|(origin, _)| {
            let addr = origin.address();
            self.functions.contains_key(&addr) && name(addr).is_none()
        });
        let given = vacant(&named, |tag| {
            is_address && tag == named || self.sharing.is_defined(tag)
        });
        Some(format!("{given}{element}"))
    }
}

impl Given {
    /// Takes `name` for what `target` stands for in `shown`, a structure and those of the
    /// elements of its arrays, or tells why not.
    fn take(
        &mut self,
        name: &str,
        target: &Target,
        shown: &[Structure],
        pointer: u8,
        declares: impl Fn(&str) -> bool,
        beside: impl FnOnce(&str) -> Result<BTreeSet<String>>,
    ) -> Result<std::result::Result<(), String>> {
        let (Target::Structure { element, .. } | Target::Member { element, .. }) = target else {
            return Ok(Ok(()));
        };
        let [structure, elements @ ..] = shown else {
            return Ok(Err("no recovered structure is there".to_owned()));
        };
        let shared = &structure.name;
        let structure = match element {
            None => structure,
            Some(Offset(offset)) => {
                let tag = element_name(shared, *offset);
                let Some(element) = elements.iter().find(|element| element.name == tag) else {
                    let reason = format!("no array of structures is at 0x{offset:x} in it");
                    return Ok(Err(reason));
                };
                element
            }
        };
        if let Target::Member { offset, .. } = target {
            let cells = crate::types::unions::cells(&structure.fields, pointer);
            if !cells.iter().any(|(start, ..)| *start == offset.0) {
                return Ok(Err(format!("no member is at 0x{:x} in it", offset.0)));
            }
            let names = self.members.entry(structure.name.clone()).or_default();
            if let Some(known) = names.get(&offset.0) {
                return Ok(Err(format!("the member is called `{known}`")));
            }
            if names.values().any(|known| known == name) {
                return Ok(Err(format!("another member is called `{name}`")));
            }
            names.insert(offset.0, name.to_owned());
            return Ok(Ok(()));
        }
        if let Some(known) = self.tags.get(&structure.name) {
            return Ok(Err(format!("the structure is called `{known}`")));
        }
        let beside = beside(shared)?;
        let given = |name: &str| self.tags.values().any(|known| known == name);
        let name = vacant(name, |name| {
            given(name) || declares(name) || beside.contains(name)
        });
        self.tags.insert(structure.name.clone(), name);
        Ok(Ok(()))
    }
}

impl Binary {
    /// The structures that are recovered from the whole program, in the order of the places
    /// their tags tell.
    pub fn structures(&mut self, deadline: Option<Instant>) -> Result<Vec<Recovered>> {
        self.refresh_project(deadline)?;
        let sharing = self.sharing(deadline)?;
        let users: BTreeMap<_, _> = (sharing.users())
            .filter_map(|(tag, users)| Some((Origin::read(tag)?, (tag, users))))
            .collect();
        let given = self.given(deadline)?;
        let tags: Vec<&str> = users.values().map(|(tag, _)| *tag).collect();
        let places = self.places(&sharing, &tags, deadline)?;
        let structures = self.printed_structures(&sharing, &given);
        let found = users
            .into_values()
            .zip(places)
            .map(|((tag, functions), place)| Recovered {
                name: structures.printed(tag).unwrap_or_else(|| tag.to_owned()),
                place,
                element: None,
                members: given.members.get(tag).cloned().unwrap_or_default(),
                functions,
            });
        Ok(found.collect())
    }

    /// Those that the function at `addr` has, with those of the elements of their arrays.
    pub fn structures_of(
        &mut self,
        addr: u64,
        deadline: Option<Instant>,
    ) -> Result<Vec<Recovered>> {
        self.refresh_project(deadline)?;
        let addr = self.program.image().code_address(addr);
        let sharing = self.sharing(deadline)?;
        let given = self.given(deadline)?;
        let Some(ir) = self.recovered(&sharing, addr, deadline)? else {
            return Ok(Vec::new());
        };
        let tags = ir.types.structures.iter();
        let tags: Vec<&str> = tags.map(|structure| structure.name.as_str()).collect();
        let users: BTreeMap<_, _> = sharing.users().collect();
        let places = self.places(&sharing, &tags, deadline)?;
        let structures = self.printed_structures(&sharing, &given);
        let found = tags.into_iter().zip(places).map(|(tag, place)| {
            let (structure, element) = split_element(tag);
            let offset = element.strip_prefix("_e");
            let offset = offset.and_then(|offset| u64::from_str_radix(offset, 16).ok());
            Recovered {
                name: structures.printed(tag).unwrap_or_else(|| tag.to_owned()),
                place,
                element: offset.map(Offset),
                members: given.members.get(tag).cloned().unwrap_or_default(),
                functions: users.get(structure).cloned().unwrap_or_default(),
            }
        });
        Ok(found.collect())
    }

    /// What a project file knows the structures `tags` by, or those with these elements.
    fn places(
        &self,
        sharing: &Sharing,
        tags: &[&str],
        deadline: Option<Instant>,
    ) -> Result<Vec<Option<Place>>> {
        let origins = tags.iter().map(|tag| Some(Origin::read(tag)?.0));
        let origins: Vec<_> = origins.collect();
        let functions = origins.iter().flatten();
        let functions = functions.filter(|origin| !matches!(origin, Origin::Data(_)));
        let functions: BTreeSet<u64> = functions.map(|origin| origin.address()).collect();
        let functions: Vec<u64> = functions.into_iter().collect();
        let found = crate::parallel::map(&functions, |function| {
            let Some(ir) = self.recovered(sharing, *function, deadline)? else {
                return Ok(Vec::new());
            };
            let own = tags.iter().map(|tag| split_element(tag).0);
            let own = own.filter(|tag| {
                Origin::read(tag).is_some_and(|(origin, _)| origin.address() == *function)
            });
            Ok(own.map(|tag| (tag, Place::of(&ir, tag))).collect())
        });
        let found: Result<Vec<Vec<_>>> = found.into_iter().collect();
        let found: FxHashMap<&str, Option<Place>> = found?.into_iter().flatten().collect();
        let places = tags.iter().zip(origins).map(|(tag, origin)| match origin? {
            Origin::Data(address) => Some(Place::Global { address }),
            _ => found.get(split_element(tag).0).cloned().flatten(),
        });
        Ok(places.collect())
    }

    /// What names the structures for printing. The annotations are read before.
    pub(super) fn printed_structures<'a>(
        &'a self,
        sharing: &'a Sharing,
        given: &'a Given,
    ) -> Structures<'a> {
        let prepared = &self.derived.prepared;
        Structures::new(sharing, given, prepared, self.symbols(), &self.program)
    }

    /// What `read` finds in the function at `addr` as analyzed.
    fn read<T>(
        &self,
        addr: u64,
        deadline: Option<Instant>,
        read: impl FnOnce(&FunctionIr) -> T,
    ) -> Result<Option<T>> {
        let Some(function) = self.program.image().functions.get(&addr) else {
            return Ok(None);
        };
        let Derived {
            analyses, spill, ..
        } = &self.derived;
        let analysis = match analyses.get(&addr) {
            Some(analysis) => Cow::Borrowed(analysis),
            None => Cow::Owned(analyzed(&self.program, spill.as_ref(), function, deadline)?),
        };
        let analysis = analysis.as_ref().as_ref().ok();
        Ok(analysis.map(|analysis| read(&analysis.ir)))
    }

    /// The function at `addr` with the structures it shares, under the tags they have before
    /// the functions have names.
    fn recovered(
        &self,
        sharing: &Sharing,
        addr: u64,
        deadline: Option<Instant>,
    ) -> Result<Option<FunctionIr>> {
        self.read(addr, deadline, |ir| {
            let mut ir = ir.clone();
            sharing.apply(&mut ir);
            ir
        })
    }

    /// The tags the debug information declares for the functions that use the structure `tag`.
    fn declared_beside(
        &self,
        sharing: &Sharing,
        tag: &str,
        deadline: Option<Instant>,
    ) -> Result<BTreeSet<String>> {
        let users = sharing.users().find(|(known, _)| *known == tag);
        let users = users.map(|(_, users)| users).unwrap_or_default();
        let users: Vec<u64> = (users.into_iter())
            .filter(|user| sharing.is_declared(*user))
            .collect();
        let found = crate::parallel::map(&users, |user| {
            self.read(*user, deadline, |ir| {
                let definitions = ir.types.definitions.iter();
                let tags =
                    definitions.filter_map(|known| known.name.split_whitespace().next_back());
                tags.map(str::to_owned).collect::<Vec<_>>()
            })
        });
        let found: Result<Vec<_>> = found.into_iter().collect();
        Ok(found?.into_iter().flatten().flatten().collect())
    }

    /// The structure that `place` shows and those of the elements of its arrays, or nothing.
    fn shown_at(
        &self,
        sharing: &Sharing,
        place: &Place,
        deadline: Option<Instant>,
    ) -> Result<Vec<Structure>> {
        if let Place::Global { address } = place {
            let found = sharing.at(*address);
            return Ok(found.map_or_else(Vec::new, |found| found.cloned().collect()));
        }
        let function = place.function().expect("a place in a function");
        let Some(ir) = self.recovered(sharing, function, deadline)? else {
            return Ok(Vec::new());
        };
        let Some(tag) = place.tag(&ir) else {
            return Ok(Vec::new());
        };
        let structures = ir.types.structures.iter();
        let (mut shown, elements): (Vec<_>, Vec<_>) = structures
            .filter(|known| known.name == tag || split_element(&known.name).0 == tag)
            .cloned()
            .partition(|known| known.name == tag);
        shown.extend(elements);
        Ok(shown)
    }

    /// The names the project gives the recovered structures.
    pub(super) fn given(&mut self, deadline: Option<Instant>) -> Result<Arc<Given>> {
        self.annotations()?;
        if let Some(given) = &self.derived.given {
            return Ok(Arc::clone(given));
        }
        let sharing = self.sharing(deadline)?;
        let mut given = Given::default();
        if let Some((project, prepared)) = self.annotations()? {
            let pointer = crate::arch::pointer_bytes(self.program.image().isa);
            for entry in &project.annotations {
                let (Target::Structure { place, .. } | Target::Member { place, .. }) =
                    &entry.target
                else {
                    continue;
                };
                let shown = self.shown_at(&sharing, place, deadline)?;
                let name = entry.name.as_deref().unwrap_or_default();
                let taken = given.take(
                    name,
                    &entry.target,
                    &shown,
                    pointer,
                    |name| prepared.declares(name),
                    |tag| self.declared_beside(&sharing, tag, deadline),
                )?;
                if let Err(reason) = taken {
                    given.refused.push((entry.target.clone(), reason));
                }
            }
        }
        let given = Arc::new(given);
        self.derived.given = Some(Arc::clone(&given));
        Ok(given)
    }

    /// The annotations that name no structure although `ir` has their place, by their
    /// numbers, each with the reason.
    pub(super) fn unnamed_structures(&self, addr: u64) -> Vec<(usize, String)> {
        let (Some(project), Some(given)) = (&self.project, &self.derived.given) else {
            return Vec::new();
        };
        let is_here = |place: &Place| match place {
            Place::Global { address } => (self.derived.sharing.iter()).any(|(sharing, _)| {
                sharing
                    .naming(*address..address + 1)
                    .any(|user| user == addr)
            }),
            place => place.function() == Some(addr),
        };
        let refused = given.refused.iter().filter_map(|(target, reason)| {
            let (Target::Structure { place, .. } | Target::Member { place, .. }) = target else {
                return None;
            };
            let mut entries = project.annotations.iter();
            let number = entries.position(|entry| entry.target == *target)?;
            is_here(place).then(|| (number, reason.clone()))
        });
        refused.collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_name_that_reads_as_the_address_of_another_function_gets_a_suffix() {
        let function = |addr| {
            let function = Function {
                addr,
                size: None,
                size_estimated: true,
                name: None,
                aliases: Vec::new(),
                library: None,
                sources: Vec::new(),
            };
            (addr, function)
        };
        let functions = [function(0xadd), function(0x1000), function(0x2000)].into();
        let mut symbols = Symbols::default();
        symbols.functions.insert(0x1000, "add".to_owned());
        symbols.functions.insert(0x2000, "bad".to_owned());
        let structures = Structures {
            sharing: &Sharing::of(&[]),
            given: &Given::default(),
            symbols: &symbols,
            functions: &functions,
        };
        for (tag, printed) in [
            ("S_add_a0", None),
            ("S_1000_a0", Some("S_add_a0_2")),
            ("S_1000_a0_e8", Some("S_add_a0_2_e8")),
            ("S_2000_a0", Some("S_bad_a0")),
        ] {
            assert_eq!(structures.printed(tag).as_deref(), printed, "{tag}");
        }
    }
}
