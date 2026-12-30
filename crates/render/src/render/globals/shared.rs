//! The data the functions of a program name, declared once for all of them.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::sync::Arc;

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_analysis::analysis::data_accesses::{Access, DataAccesses, Form};
use vlk_ir::ir::ConstantTable;
use vlk_types::types::CType;

use super::super::Global;
use super::super::naming::whole;
use super::super::unit::Definition;
use super::{Base, CLOSE, OPEN, View, object_part, placeholders, table_definition, view_pointer};

/// The data one function names.
#[derive(Clone, Debug, Default)]
pub(in crate::render) struct Uses {
    pub(super) base: Arc<Base>,
    pub(super) objects: BTreeMap<u64, Object>,
    /// Each view by the name its places hold: its address, and how many bytes from there are
    /// known to be used, where it is an array.
    pub(super) views: FxHashMap<String, (u64, View, Option<u64>)>,
    /// The name of each datum viewed, which nothing else in the function has.
    pub(super) names: BTreeMap<u64, String>,
    pub(super) tables: Vec<ConstantTable>,
}

impl Uses {
    /// The addresses it views data at whose type it does not know.
    pub(in crate::render) fn viewed(&self) -> impl Iterator<Item = u64> {
        self.views.values().map(|(address, ..)| *address)
    }

    /// The records its declarations hold by value.
    pub(in crate::render) fn held(&self) -> BTreeSet<String> {
        self.objects
            .values()
            .filter(|object| object.header.is_none())
            .filter_map(|object| object.ty.as_ref())
            .flat_map(super::super::unit::held)
            .collect()
    }
}

/// Data of a known type.
#[derive(Clone, Debug)]
pub(super) struct Object {
    pub(super) name: String,
    pub(super) ty: Option<CType>,
    pub(super) size: u64,
    pub(super) header: Option<&'static str>,
}

impl Object {
    fn pointer(&self) -> String {
        if matches!(self.ty, Some(CType::Array(_))) {
            self.name.clone()
        } else {
            format!("(&{})", self.name)
        }
    }

    /// The array of integers it is, when `table` has all of them.
    fn definition(&self, table: &ConstantTable) -> Option<Definition> {
        let Some(CType::Array(element)) = &self.ty else {
            return None;
        };
        let (bits, signed) = element.integer()?;
        let whole = self.header.is_none()
            && !element.is_volatile()
            && bits == u32::from(table.width) * 8
            && self.size == table.values.len() as u64 * u64::from(table.width);
        whole.then(|| {
            let ty = element.unqualified().to_string();
            Definition::object(None, table_definition(&ty, &self.name, table, signed))
        })
    }

    fn declaration(&self, address: u64) -> Definition {
        if let Some(header) = self.header {
            return Definition::include(header);
        }
        let declared = self.ty.as_ref().map_or_else(
            || self.name.clone(),
            |ty| super::super::declaration(ty, &self.name),
        );
        Definition::object(
            self.ty.as_ref(),
            format!("extern {declared}; /* address: 0x{address:x} */"),
        )
    }
}

fn taken_at(address: u64) -> Access {
    Access {
        address,
        form: Form::Taken,
        array: None,
        step: 0,
        fills: false,
    }
}

/// How a view reads under the declaration of its datum, which is at `datum` among those shared.
struct Written {
    datum: usize,
    pointer: String,
    value: String,
}

/// The data of a program as every function of it declares them: by what all of them do with
/// it, whichever are printed.
pub struct Data {
    base: Arc<Base>,
    accesses: Arc<DataAccesses>,
    /// The data that addresses outside them are written as distances from, which are right only
    /// where the data are in the binary.
    measured: BTreeSet<u64>,
    /// The size of each datum declared with the type the debug information gives it, and a
    /// function that knows it.
    typed: BTreeMap<u64, (u64, u64)>,
    /// In order, each with its first address and the one after its last.
    groups: Vec<(Range<u64>, Group)>,
}

impl Data {
    #[must_use]
    pub fn of(symbols: &super::super::Symbols, accesses: &Arc<DataAccesses>) -> Self {
        let base = symbols.globals();
        let known = accesses.typed.iter();
        let declared: BTreeMap<u64, (u64, u64)> = known
            .filter(|(start, (ty, size, _))| {
                base.declares(**start, ty, *size, accesses.pointer, |_| None)
            })
            .map(|(start, (_, size, function))| (*start, (*size, *function)))
            .collect();
        let measured: BTreeSet<u64> = (accesses.distances.iter())
            .filter(|distance| {
                let code = symbols.code_address(distance.address);
                !symbols.functions.contains_key(&code)
            })
            .map(|distance| distance.start)
            .collect();
        let taken = measured.iter().map(|start| taken_at(*start));
        let symbols: BTreeSet<u64> = base.names.keys().copied().collect();
        let is_typed = |address| base.is_typed(address) || accesses.in_structure(address);
        let given = accesses.given.iter().filter(|(start, bytes)| {
            let from = (accesses.accesses).partition_point(|access| access.address < **start);
            let there = accesses.accesses[from..].iter();
            let mut there = there.take_while(|access| access.address == **start);
            !there.any(|access| View::of(access.form).width() == **bytes)
        });
        let given = given.map(|(start, bytes)| Access {
            array: Some(*bytes),
            ..taken_at(*start)
        });
        let views = (accesses.accesses.iter().copied())
            .chain(given)
            .chain(taken)
            .filter(|access| !is_typed(access.address))
            .map(|access| {
                let view = View::of(access.form);
                // What is copied or filled at once may be several data with names of their own.
                let next = symbols.range(access.address.saturating_add(1)..).next();
                let room = next.map_or(u64::MAX, |next| next - access.address);
                let array = access.array.map(|bytes| bytes.min(room));
                let array = array.filter(|bytes| *bytes == 0 || *bytes > view.width());
                ((access.address, view.key()), (view, array))
            })
            .collect();
        let groups = groups(&base, &is_typed, &|_| true, &views)
            .into_iter()
            .map(|group| {
                let first = group.base.min(group.views[0].0);
                let last = group.views.iter().map(|(address, view, array)| {
                    address.saturating_add(view.width().max(array.unwrap_or(0)))
                });
                (first..last.fold(first + 1, u64::max), group)
            })
            .collect();
        Self {
            base,
            accesses: Arc::clone(accesses),
            measured,
            typed: declared,
            groups,
        }
    }

    /// Whether it is that of `symbols` and `accesses`.
    #[must_use]
    pub fn is_of(&self, symbols: &super::super::Symbols, accesses: &Arc<DataAccesses>) -> bool {
        Arc::ptr_eq(&self.base, &symbols.globals()) && Arc::ptr_eq(&self.accesses, accesses)
    }

    /// The function that knows the type of the datum that holds `address`.
    pub(in crate::render) fn knowing(&self, address: u64) -> Option<u64> {
        let (start, (size, function)) = self.typed.range(..=address).next_back()?;
        (address - start < *size).then_some(*function)
    }

    fn at(&self, address: u64) -> Option<usize> {
        let after = self
            .groups
            .partition_point(|(range, _)| range.start <= address);
        let at = after.checked_sub(1)?;
        self.groups[at].0.contains(&address).then_some(at)
    }
}

/// Views that overlap, or that read parts of one named datum, from its start.
struct Group {
    base: u64,
    views: Vec<(u64, View, Option<u64>)>,
}

/// A datum as every function that names it declares it.
pub(in crate::render) struct Datum {
    pub(in crate::render) declaration: Arc<Definition>,
    pub(in crate::render) global: Global,
    /// Whether its declaration defines it.
    pub(in crate::render) defined: bool,
}

/// The declarations of what several functions name, and how each view is written under
/// them.
#[derive(Default)]
pub(in crate::render) struct Shared {
    pub(in crate::render) data: Vec<Datum>,
    written: FxHashMap<(u64, u8), Written>,
    /// Those of a known type, among `data`.
    objects: FxHashMap<u64, usize>,
}

impl Shared {
    /// Those of functions given each with its code, declared as `data` has them where the
    /// program is known.
    pub(in crate::render) fn of<'u>(
        functions: impl Iterator<Item = (&'u Uses, &'u str)>,
        data: Option<&Data>,
    ) -> Self {
        let functions: Vec<_> = functions
            .filter(|(uses, _)| !uses.objects.is_empty() || !uses.views.is_empty())
            .collect();
        let mut shared = Self::default();
        let Some((first, _)) = functions.first() else {
            return shared;
        };
        let base = &first.base;
        let mut objects: BTreeMap<u64, &Object> = BTreeMap::new();
        let mut views: BTreeMap<(u64, u8), (View, Option<u64>)> = BTreeMap::new();
        let mut viewers: FxHashMap<(u64, u8), Vec<usize>> = FxHashMap::default();
        for (at, (uses, code)) in functions.iter().enumerate() {
            for (address, object) in &uses.objects {
                objects.entry(*address).or_insert(object);
            }
            let places = placeholders(code);
            for (name, (address, view, array)) in &uses.views {
                if !places.contains(name.as_str()) {
                    continue;
                }
                views
                    .entry((*address, view.key()))
                    .and_modify(|(_, known)| *known = (*known).max(*array))
                    .or_insert((*view, *array));
                viewers.entry((*address, view.key())).or_default().push(at);
            }
        }
        shared.objects = objects.keys().copied().zip(0..).collect();
        // What one function knows the type of, another may only view.
        views.retain(|(address, key), (view, _)| {
            let object = objects
                .range(..=*address)
                .next_back()
                .filter(|(start, object)| address - *start < object.size);
            if let Some((start, object)) = object {
                let pointer = object_part(
                    &object.pointer(),
                    object.ty.as_ref(),
                    *view,
                    address - start,
                );
                let written = Written {
                    datum: shared.objects[start],
                    value: format!("*{pointer}"),
                    pointer,
                };
                shared.written.insert((*address, *key), written);
            }
            object.is_none()
        });
        let named: FxHashSet<u64> = functions
            .iter()
            .flat_map(|(uses, _)| uses.names.keys().copied())
            .collect();
        let mut taken: FxHashSet<String> =
            objects.values().map(|object| object.name.clone()).collect();
        for (address, object) in &objects {
            let definition = functions
                .iter()
                .flat_map(|(uses, _)| &uses.tables)
                .filter(|table| table.address == *address && !base.bindings.contains_key(address))
                .find_map(|table| object.definition(table));
            let defined = definition.is_some() || object.header.is_some();
            shared.data.push(Datum {
                declaration: definition
                    .unwrap_or_else(|| object.declaration(*address))
                    .into(),
                global: Global {
                    name: object.name.clone(),
                    address: *address,
                },
                defined,
            });
        }
        if let Some(data) = data {
            shared.declare_as(data, &views);
            return shared;
        }
        let typed = |address: u64| objects.contains_key(&address);
        for group in groups(base, &typed, &|start| named.contains(&start), &views) {
            let users: BTreeSet<usize> = group
                .views
                .iter()
                .flat_map(|(address, view, _)| &viewers[&(*address, view.key())])
                .copied()
                .collect();
            let users: Vec<_> = users.into_iter().map(|at| functions[at]).collect();
            let name = name(group.base, &users, &mut taken);
            // Read-only data every function reads no further than it is known to reach is
            // defined, so that the program compiles and runs without the binary.
            let known = users.iter().map(|(uses, _)| {
                let tables = uses.tables.iter();
                tables.filter(|table| table.address == group.base).collect()
            });
            let known: Vec<Vec<&ConstantTable>> = known.collect();
            let views = group
                .views
                .iter()
                .map(|(address, view, _)| (*address, *view));
            shared.declare(base, &group, &name, &known, views);
        }
        shared
    }

    /// Declares the data `views` are of as `data` does. What no access shows is bytes.
    fn declare_as(&mut self, data: &Data, views: &BTreeMap<(u64, u8), (View, Option<u64>)>) {
        let mut used: BTreeMap<Result<usize, u64>, Vec<(u64, View)>> = BTreeMap::new();
        for ((address, _), (view, _)) in views {
            let group = data.at(*address).ok_or(*address);
            used.entry(group).or_default().push((*address, *view));
        }
        for (at, views) in used {
            let bytes;
            let group = match at {
                Ok(at) => &data.groups[at].1,
                Err(address) => {
                    bytes = Group {
                        base: address,
                        views: vec![(address, View::Address, None)],
                    };
                    &bytes
                }
            };
            let known = data.accesses.tables.get(&group.base);
            let known = known.filter(|_| !data.measured.contains(&group.base));
            let known = [known.into_iter().collect()];
            let name = data.base.settled_name(group.base);
            self.declare(&data.base, group, &name, &known, views.into_iter());
        }
    }

    /// Where the data that a function with `uses` names in `code` stand among those shared.
    pub(in crate::render) fn named(&self, uses: &Uses, code: &str) -> BTreeSet<usize> {
        let places = placeholders(code);
        let viewed = uses
            .views
            .iter()
            .filter(|(name, _)| places.contains(name.as_str()))
            .map(|(_, (address, view, _))| self.written[&(*address, view.key())].datum);
        let objects = uses.objects.keys().map(|address| self.objects[address]);
        viewed.chain(objects).collect()
    }

    /// Declares the datum `group` is of, whose readers each know those `tables` there, and has
    /// `views` written under that.
    fn declare(
        &mut self,
        base: &Base,
        group: &Group,
        name: &str,
        tables: &[Vec<&ConstantTable>],
        views: impl Iterator<Item = (u64, View)>,
    ) {
        let start = group.base;
        let datum = self.data.len();
        let element = group
            .views
            .iter()
            .map(|(_, view, _)| *view)
            .find(|view| !matches!(view, View::Address))
            .unwrap_or(View::Unsigned(1));
        let mut widest: Option<View> = None;
        let mut extent = 0;
        let mut array = false;
        for (address, view, indexed) in &group.views {
            let typed = *address == start && !matches!(view, View::Address);
            if typed && widest.is_none_or(|known| view.width() > known.width()) {
                widest = Some(*view);
            }
            extent = extent.max((address - start).saturating_add(view.width()));
            array |= indexed.is_some();
        }
        // What nothing reads at its start is an array of what is read in it, where that is
        // one width at whole steps.
        let steps = group.views.iter().any(|(address, ..)| *address != start)
            && group.views.iter().all(|(address, view, _)| {
                (matches!(view, View::Address) || view.key() == element.key())
                    && (address - start).is_multiple_of(element.width())
            });
        let within = if steps { element } else { View::Unsigned(1) };
        let mut primary = widest.unwrap_or(within);
        let elements = steps || extent > primary.width();
        array |= elements;
        let fits = |table: &&&ConstantTable| {
            array
                && matches!(primary, View::Unsigned(width) if width == table.width)
                && extent <= u64::from(table.width)
                && !base.bindings.contains_key(&start)
        };
        let table = tables
            .iter()
            .map(|known| known.iter().find(fits).copied())
            .collect::<Option<Vec<_>>>()
            .and_then(|tables| tables.into_iter().max_by_key(|table| table.values.len()));
        // Reading the bits of a float says less of a datum than reading it as one.
        if table.is_none()
            && let Some((_, float, _)) = group.views.iter().find(|(address, view, _)| {
                *address == start
                    && matches!(view, View::Float(_))
                    && view.width() == primary.width()
            })
        {
            primary = *float;
        }
        let ty = primary.ty();
        let pointer = if array {
            name.to_owned()
        } else {
            format!("(&{name})")
        };
        for (address, view) in views {
            let offset = address - start;
            let element = matches!(view, View::Address) || view.key() == primary.key();
            let written = if elements && element && offset.is_multiple_of(primary.width()) {
                let index = offset / primary.width();
                Written {
                    datum,
                    pointer: if index == 0 {
                        name.to_owned()
                    } else {
                        format!("({name} + {index})")
                    },
                    value: format!("{name}[{index}]"),
                }
            } else {
                let pointer = match view {
                    View::Address if offset == 0 => pointer.clone(),
                    _ => view_pointer(&pointer, ty, view.ty(), offset),
                };
                let whole = offset == 0 && view.ty() == ty;
                Written {
                    datum,
                    value: match (whole, array) {
                        (true, false) => name.to_owned(),
                        (true, true) => format!("{name}[0]"),
                        (false, _) => format!("*{pointer}"),
                    },
                    pointer,
                }
            };
            self.written.insert((address, view.key()), written);
        }
        let global = Global {
            name: name.to_owned(),
            address: start,
        };
        if let Some(table) = table {
            let text = table_definition(ty, name, table, /* signed */ false);
            self.data.push(Datum {
                declaration: Definition::object(None, text).into(),
                global,
                defined: true,
            });
            return;
        }
        let suffix = if array { "[]" } else { "" };
        let mut text = format!("extern {ty} {name}{suffix}; /* address: 0x{start:x} */");
        if let Some((symbol, addend)) = base.bindings.get(&start) {
            text.push_str(&format!(
                "\n/* Initial pointer: {symbol}, byte addend {addend}. */"
            ));
        }
        self.data.push(Datum {
            declaration: Definition::object(None, text).into(),
            global,
            defined: false,
        });
    }

    /// `code`, the function that has `uses`, with its places written.
    pub(in crate::render) fn written(&self, uses: &Uses, code: &str) -> String {
        let mut parts = code.split(OPEN);
        let mut output = String::with_capacity(code.len());
        output.push_str(parts.next().unwrap_or(""));
        for part in parts {
            let Some((name, rest)) = part.split_once(CLOSE) else {
                output.push_str(part);
                continue;
            };
            let (address, view, _) = uses.views[name];
            let Written { pointer, value, .. } = &self.written[&(address, view.key())];
            if output.ends_with('*') {
                output.pop();
                output.push_str(value);
            } else if rest.starts_with("->") || rest.starts_with('[') {
                output.push_str(pointer);
            } else {
                output.push_str(&whole(pointer.clone()));
            }
            output.push_str(rest);
        }
        output
    }
}

fn groups(
    base: &Base,
    typed: &dyn Fn(u64) -> bool,
    named: &dyn Fn(u64) -> bool,
    views: &BTreeMap<(u64, u8), (View, Option<u64>)>,
) -> Vec<Group> {
    let datum_of = |address: u64, view: View| {
        let part_of = base
            .extents
            .range(..=address)
            .next_back()
            .filter(|(start, size)| {
                **start != address
                    && named(**start)
                    && !base.names.contains_key(&address)
                    && !typed(**start)
                    && address
                        .checked_add(view.width())
                        .is_some_and(|end| end <= *start + *size)
            })
            .map(|(start, _)| *start);
        part_of.or_else(|| base.extents.contains_key(&address).then_some(address))
    };
    // Only a datum read as one array keeps its parts together: other
    // parts read as themselves, without a cast each. Those of a datum another
    // object defines have no address of their own.
    let mut layouts: FxHashMap<u64, Option<View>> = FxHashMap::default();
    let (addresses, typed): (Vec<_>, Vec<_>) = views
        .iter()
        .map(|((address, _), (view, _))| (*address, *view))
        .partition(|(_, view)| matches!(view, View::Address));
    // An address says no type, only where an element starts.
    for (address, view) in typed.into_iter().chain(addresses) {
        let Some(start) = datum_of(address, view) else {
            continue;
        };
        let layout = layouts.entry(start).or_insert(Some(view));
        *layout = layout.filter(|element| {
            (matches!(view, View::Address) || view.key() == element.key())
                && (address - start).is_multiple_of(element.width())
        });
    }
    let mut groups: Vec<Group> = Vec::new();
    let mut end = 0;
    for ((address, _), (view, array)) in views {
        let datum = datum_of(*address, *view).filter(|start| {
            base.undefined.contains(start) || layouts.get(start).is_some_and(Option::is_some)
        });
        let joins = groups.last().is_some_and(|group| {
            datum == Some(group.base)
                || *address < end
                || group
                    .views
                    .last()
                    .is_some_and(|(previous, ..)| previous == address)
        });
        if !joins {
            groups.push(Group {
                base: datum.unwrap_or(*address),
                views: Vec::new(),
            });
        }
        end = end.max(address.saturating_add(view.width().max(array.unwrap_or(0))));
        let group = groups.last_mut().expect("a group was just inserted");
        group.views.push((*address, *view, *array));
    }
    groups
}

/// The name of the datum at `address`, one of those its `users` have for it that means
/// nothing else in any of them.
fn name(address: u64, users: &[(&Uses, &str)], taken: &mut FxHashSet<String>) -> String {
    let own = |uses: &Uses| uses.names.get(&address).cloned();
    let proposed: BTreeSet<(usize, String)> = users
        .iter()
        .filter_map(|(uses, _)| own(uses))
        .map(|name| (name.len(), name))
        .collect();
    let agreed = proposed.len() == 1 && users.iter().all(|(uses, _)| own(uses).is_some());
    let vacant = |name: &str| {
        !taken.contains(name)
            && (agreed
                || users.iter().all(|(uses, code)| {
                    own(uses).as_deref() == Some(name)
                        || !outside_places(code).any(|word| word == name)
                }))
    };
    let first = &proposed.first().expect("a user names its data").1;
    let numbered = (2..).map(|number| format!("{first}_{address:x}_{number}"));
    let name = proposed
        .iter()
        .map(|(_, name)| name.clone())
        .chain([format!("{first}_{address:x}")])
        .chain(numbered)
        .find(|name| vacant(name))
        .expect("a name nothing has");
    taken.insert(name.clone());
    name
}

/// The names in `code` other than those its places hold.
fn outside_places(code: &str) -> impl Iterator<Item = &str> {
    code.split(OPEN)
        .map(|part| part.split_once(CLOSE).map_or(part, |(_, rest)| rest))
        .flat_map(super::super::function::code_names)
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_types::types::Precision;

    /// A function that reads the datum at 0xb50 as an array of `width`-byte elements,
    /// whose values are known when there are `values`.
    fn reader(width: u8, values: &[u64]) -> Uses {
        let table = ConstantTable {
            address: 0xb50,
            width,
            values: values.to_vec(),
        };
        Uses {
            views: [("g_b50".to_owned(), (0xb50, View::Unsigned(width), Some(0)))]
                .into_iter()
                .collect(),
            names: [(0xb50, "g_b50".to_owned())].into(),
            tables: if values.is_empty() {
                Vec::new()
            } else {
                vec![table]
            },
            ..Uses::default()
        }
    }

    fn declarations(functions: &[&Uses]) -> Vec<String> {
        let code = format!("{OPEN}g_b50{CLOSE}[a0]");
        Shared::of(functions.iter().map(|uses| (*uses, code.as_str())), None)
            .data
            .into_iter()
            .map(|datum| datum.declaration.text().to_owned())
            .collect()
    }

    #[test]
    fn a_table_two_functions_read_is_defined_as_far_as_either_reads() {
        let (short, long) = (reader(1, &[10, 20]), reader(1, &[10, 20, 35]));
        for order in [[&short, &long], [&long, &short], [&long, &long]] {
            assert_eq!(
                declarations(&order),
                ["static const uint8_t g_b50[3] = {10, 20, 35}; /* address: 0xb50 */"]
            );
        }
    }

    #[test]
    fn a_function_that_reads_bytes_writes_them_under_the_words_others_read() {
        let access = |form, array| Access {
            array,
            form,
            ..taken_at(0xb50)
        };
        let accesses = DataAccesses {
            pointer: 8,
            accesses: vec![
                access(Form::Integer(1), Some(0)),
                access(Form::Integer(8), None),
            ],
            ..DataAccesses::default()
        };
        let data = Data::of(&super::super::super::Symbols::default(), &accesses.into());
        let bytes = reader(1, &[]);
        let code = format!("{OPEN}g_b50{CLOSE}");
        let shared = Shared::of([(&bytes, code.as_str())].into_iter(), Some(&data));
        assert_eq!(shared.written(&bytes, &code), "((uint8_t *)g_b50)");
        assert_eq!(
            shared.data[0].declaration.text(),
            "extern uint64_t g_b50[]; /* address: 0xb50 */"
        );
    }

    #[test]
    fn a_datum_read_as_a_float_and_as_its_bits_is_a_float() {
        let read = |view| Uses {
            views: [("g_b50".to_owned(), (0xb50, view, None))]
                .into_iter()
                .collect(),
            tables: Vec::new(),
            ..reader(4, &[])
        };
        let (bits, float) = (
            read(View::Unsigned(4)),
            read(View::Float(Precision::Single)),
        );
        let code = format!("*{OPEN}g_b50{CLOSE}");
        for order in [[&bits, &float], [&float, &bits]] {
            let shared = Shared::of(order.iter().map(|uses| (*uses, code.as_str())), None);
            assert_eq!(shared.written(&float, &code), "g_b50");
            assert_eq!(shared.written(&bits, &code), "*((uint32_t *)&g_b50)");
            assert_eq!(
                declarations(&order),
                ["extern float g_b50; /* address: 0xb50 */"]
            );
        }
    }

    #[test]
    fn an_array_of_a_known_type_is_defined_where_all_of_it_is_known() {
        let words = CType::Array(Box::new(CType::Named("const int".to_owned())));
        let typed = |values: &[u64]| Uses {
            objects: [(
                0xb50,
                Object {
                    name: "words".to_owned(),
                    ty: Some(words.clone()),
                    size: 8,
                    header: None,
                },
            )]
            .into(),
            views: FxHashMap::default(),
            names: BTreeMap::new(),
            ..reader(4, values)
        };
        let (whole, part) = (typed(&[7, 0xffff_fffe]), typed(&[7]));
        let defined = "static const int words[2] = {7, -2}; /* address: 0xb50 */";
        assert_eq!(declarations(&[&whole]), [defined]);
        assert_eq!(declarations(&[&part, &whole]), [defined]);
        let declared = "extern const int words[]; /* address: 0xb50 */";
        assert_eq!(declarations(&[&part]), [declared]);
    }

    #[test]
    fn a_part_of_what_another_object_defines_is_a_place_in_it() {
        let written = |undefined| {
            let base = Base {
                extents: [(0x2000, 0x100)].into(),
                names: [(0x2000, "g0".to_owned())].into_iter().collect(),
                undefined,
                ..Base::default()
            };
            let uses = Uses {
                base: Arc::new(base),
                views: [
                    ("g0".to_owned(), (0x2000, View::Unsigned(8), Some(0))),
                    (
                        "g_2028".to_owned(),
                        (0x2028, View::Float(Precision::Double), None),
                    ),
                ]
                .into_iter()
                .collect(),
                names: [(0x2000, "g0".to_owned()), (0x2028, "g_2028".to_owned())].into(),
                ..Uses::default()
            };
            let code = format!("*{OPEN}g_2028{CLOSE} = {OPEN}g0{CLOSE}[a0];");
            let shared = Shared::of([(&uses, code.as_str())].into_iter(), None);
            (shared.written(&uses, &code), shared.data.len())
        };
        assert_eq!(
            written(0x2000..0x2100),
            ("*((double *)((uint8_t *)g0 + 40)) = g0[a0];".to_owned(), 1)
        );
        assert_eq!(written(0..0), ("g_2028 = g0[a0];".to_owned(), 2));
    }

    #[test]
    fn what_a_copy_reaches_is_part_of_the_datum_it_starts_at() {
        let written = |bytes, width| {
            let uses = Uses {
                views: [
                    (
                        "g_2000".to_owned(),
                        (0x2000, View::Unsigned(4), Some(bytes)),
                    ),
                    ("g_2004".to_owned(), (0x2004, View::Unsigned(width), None)),
                ]
                .into_iter()
                .collect(),
                names: [(0x2000, "g_2000".to_owned()), (0x2004, "g_2004".to_owned())].into(),
                ..Uses::default()
            };
            let code = format!("f({OPEN}g_2000{CLOSE}, *{OPEN}g_2004{CLOSE})");
            Shared::of([(&uses, code.as_str())].into_iter(), None).written(&uses, &code)
        };
        assert_eq!(written(8, 4), "f(g_2000, g_2000[1])");
        assert_eq!(
            written(8, 2),
            "f(g_2000, *((uint16_t *)((uint8_t *)g_2000 + 4)))"
        );
        assert_eq!(written(4, 4), "f(g_2000, g_2004)");
    }

    #[test]
    fn a_table_another_function_reads_without_a_bound_is_declared() {
        let table = reader(1, &[10, 20, 35]);
        for (width, declared) in [
            (1, "extern uint8_t g_b50[]; /* address: 0xb50 */"),
            (4, "extern uint32_t g_b50[]; /* address: 0xb50 */"),
        ] {
            let other = reader(width, &[]);
            for order in [[&table, &other], [&other, &table]] {
                assert_eq!(declarations(&order), [declared]);
            }
        }
    }
}
