use rustc_hash::{FxHashMap, FxHashSet};
use std::cell::RefCell;
use std::collections::BTreeMap;

use vlk_types::types::{CType, Precision};

mod combined;

pub(super) use combined::resolve;

#[derive(Clone, Copy)]
pub(super) enum View {
    Unsigned(u8),
    Float(Precision),
}

impl View {
    pub(super) fn width(self) -> u64 {
        match self {
            Self::Unsigned(width) => u64::from(width),
            Self::Float(precision) => u64::from(precision.bits() / 8),
        }
    }

    fn key(self) -> u8 {
        match self {
            Self::Unsigned(width) => width,
            Self::Float(precision) => 16 + precision.bits() / 8,
        }
    }

    pub(super) fn ty(self) -> &'static str {
        match self {
            Self::Unsigned(width) => vlk_types::types::type_of(width, false),
            Self::Float(Precision::Single) => "float",
            Self::Float(Precision::Double) => "double",
        }
    }

    fn suffix(self) -> String {
        match self {
            Self::Unsigned(width) => format!("u{}", u32::from(width) * 8),
            Self::Float(precision) => format!("f{}", precision.bits()),
        }
    }
}

struct Global {
    name: String,
    view: View,
    array: bool,
}

#[derive(Default)]
struct Used<'shared> {
    objects: BTreeMap<u64, String>,
    view_names: BTreeMap<u64, String>,
    views: BTreeMap<(u64, u8), Global>,
    names: super::names::Names<'shared>,
}

/// What the symbol tables say about the data of the binary: the same for
/// every function, so built once.
#[derive(Default)]
pub struct Base {
    linkable: FxHashSet<u64>,
    types: FxHashMap<u64, CType>,
    sizes: FxHashMap<u64, u64>,
    /// The library variables, with the header that declares each.
    headers: FxHashMap<u64, Option<&'static str>>,
    names: FxHashMap<u64, String>,
    repeated: FxHashSet<String>,
    bindings: FxHashMap<u64, (String, i64)>,
    /// Named data of a known size and no known type: the places inside one
    /// are its parts.
    extents: BTreeMap<u64, u64>,
}

/// The data one function names. `types`, `sizes` and `names` hold what the
/// function adds to, or replaces in, those of `base`.
#[derive(Default)]
pub(super) struct Globals<'shared> {
    base: std::sync::Arc<Base>,
    types: FxHashMap<u64, CType>,
    sizes: FxHashMap<u64, u64>,
    names: FxHashMap<u64, String>,
    tables: Vec<vlk_ir::ir::ConstantTable>,
    used: RefCell<Used<'shared>>,
}

impl Base {
    pub(super) fn new(symbols: &super::Symbols) -> Self {
        let mut names: FxHashMap<_, _> = symbols
            .import_slots
            .iter()
            .chain(&symbols.data)
            .map(|(address, name)| {
                let name = symbols
                    .library_variables
                    .get(address)
                    .map_or_else(|| identifier(name), |variable| variable.name.clone());
                (*address, name)
            })
            .collect();
        for (address, name) in &symbols.constant_names {
            if !symbols.library_variables.contains_key(address) {
                names.insert(*address, identifier(name));
            }
        }
        let mut counts = FxHashMap::<&str, usize>::default();
        for name in names.values() {
            *counts.entry(name).or_default() += 1;
        }
        let repeated: FxHashSet<String> = counts
            .into_iter()
            .filter(|(_, count)| *count > 1)
            .map(|(name, _)| name.to_owned())
            .collect();
        let variables: Vec<_> = symbols
            .library_variables
            .iter()
            .filter(|(address, variable)| {
                names
                    .get(address)
                    .is_some_and(|name| !repeated.contains(name))
                    && variable.size != 0
                    && address.checked_add(variable.size).is_some()
            })
            .collect();
        Self {
            linkable: symbols
                .data
                .iter()
                .filter(|(_, name)| identifier(name) == **name)
                .map(|(address, _)| *address)
                .collect(),
            types: variables
                .iter()
                .map(|(address, variable)| (**address, variable.ty.clone()))
                .collect(),
            sizes: variables
                .iter()
                .map(|(address, variable)| (**address, variable.size))
                .collect(),
            headers: variables
                .iter()
                .map(|(address, variable)| (**address, variable.header))
                .collect(),
            extents: symbols
                .data_sizes
                .iter()
                .filter(|(address, size)| {
                    names.contains_key(address)
                        && !variables.iter().any(|(typed, _)| *typed == *address)
                        && address.checked_add(**size).is_some()
                })
                .map(|(address, size)| (*address, *size))
                .collect(),
            names,
            repeated,
            bindings: symbols
                .import_addends
                .iter()
                .filter_map(|(slot, addend)| {
                    symbols
                        .import_slots
                        .get(slot)
                        .map(|name| (*slot, (vlk_types::types::sanitize(name), *addend)))
                })
                .collect(),
        }
    }
}

impl<'shared> Globals<'shared> {
    pub(super) fn new(
        symbols: &super::Symbols,
        shared: impl IntoIterator<Item = &'shared FxHashSet<String>>,
        reserved: impl IntoIterator<Item = String>,
    ) -> Self {
        Self {
            base: symbols.globals(),
            used: RefCell::new(Used {
                names: super::names::Names::over(shared, reserved),
                ..Used::default()
            }),
            ..Self::default()
        }
    }

    fn name(&self, address: &u64) -> Option<&String> {
        self.names
            .get(address)
            .or_else(|| self.base.names.get(address))
    }

    fn ty(&self, address: &u64) -> Option<&CType> {
        self.types
            .get(address)
            .or_else(|| self.base.types.get(address))
    }

    fn size(&self, address: &u64) -> Option<u64> {
        self.sizes
            .get(address)
            .or_else(|| self.base.sizes.get(address))
            .copied()
    }

    /// The start of the untyped named datum that holds all of `view` at
    /// `address`, when that is not its start and has no name of its own.
    fn part_of(&self, address: u64, view: View) -> Option<u64> {
        let (start, size) = self.base.extents.range(..=address).next_back()?;
        (*start != address
            && self.name(&address).is_none()
            && !self.types.contains_key(start)
            && address
                .checked_add(view.width())
                .is_some_and(|end| end <= start + size))
        .then_some(*start)
    }

    pub(super) fn pointer(&self, address: u64, view: View) -> String {
        if let Some(ty) = self.target(address)
            && match view {
                View::Unsigned(width) if self.base.headers.contains_key(&address) => {
                    self.size(&address) == Some(u64::from(width))
                }
                View::Unsigned(width) => ty
                    .integer()
                    .is_some_and(|(bits, _)| bits == u32::from(width) * 8),
                View::Float(_) => ty.to_string() == view.ty(),
            }
            && let Some(pointer) = self.object_pointer(address)
        {
            return pointer;
        }
        if let Some((base, offset)) = self.containing(address)
            && offset
                .checked_add(view.width())
                .is_some_and(|end| self.size(&base).is_some_and(|size| end <= size))
            && let Some(pointer) = self.object_pointer(base)
        {
            return view_pointer(&pointer, "", view.ty(), offset);
        }
        let key = (address, view.key());
        let part_of = self.part_of(address, view);
        let mut used = self.used.borrow_mut();
        if let Some(global) = used.views.get(&key) {
            return format!("(&{})", global.name);
        }
        // The datum a part belongs to is named, for the part to be written
        // as a place in it.
        if let Some(start) = part_of
            && !used.view_names.contains_key(&start)
            && let Some(base) = self.name(&start).cloned()
        {
            let name = if self.base.repeated.contains(&base) || used.names.contains(&base) {
                format!("{base}_{start:x}")
            } else {
                base
            };
            let name = super::vacant_name(&name, &mut used.names);
            used.view_names.insert(start, name);
        }
        let base = self
            .name(&address)
            .cloned()
            .unwrap_or_else(|| format!("g_{address:x}"));
        let mut name = base.clone();
        let viewed = used
            .views
            .range((address, 0)..=(address, u8::MAX))
            .next()
            .is_some();
        if let Some(name_at_address) = used.view_names.get(&address)
            && !viewed
        {
            // Named for the parts read before it; the name is already vacant.
            let name = name_at_address.clone();
            used.views.insert(
                key,
                Global {
                    name: name.clone(),
                    view,
                    array: false,
                },
            );
            return format!("(&{name})");
        }
        if let Some(name_at_address) = used.view_names.get(&address) {
            name = format!("{name_at_address}_{}", view.suffix());
        } else if self.base.repeated.contains(&base) || used.names.contains(&name) {
            name = format!("{base}_{address:x}");
        }
        let name = super::vacant_name(&name, &mut used.names);
        used.view_names
            .entry(address)
            .or_insert_with(|| name.clone());
        used.views.insert(
            key,
            Global {
                name: name.clone(),
                view,
                array: false,
            },
        );
        format!("(&{name})")
    }

    /// Whether `name` stands for a view of a datum, which the declarations
    /// replace in its printed form `(&name)` once every view is known.
    pub(super) fn is_view(&self, name: &str) -> bool {
        self.used
            .borrow()
            .views
            .values()
            .any(|global| global.name == name)
    }

    pub(super) fn array_pointer(&self, address: u64, view: View) -> String {
        let pointer = self.pointer(address, view);
        if let Some(global) = self.used.borrow_mut().views.get_mut(&(address, view.key())) {
            global.array = true;
            return global.name.clone();
        }
        pointer
    }

    pub(super) fn add_types(
        &mut self,
        ir: &vlk_ir::ir::FunctionIr,
        layouts: &FxHashMap<String, super::naming::Layout>,
    ) {
        self.tables.clone_from(&ir.constant_tables);
        for (address, ty, size) in &ir.debug_globals {
            if self.base.headers.contains_key(address) {
                continue;
            }
            let Some(name) = self.name(address) else {
                continue;
            };
            if !self.base.linkable.contains(address)
                || self.base.repeated.contains(name)
                || self.used.borrow().names.contains(name)
                || !ir
                    .definitions
                    .iter()
                    .all(|definition| !definition.fields.contains(name))
                || ir
                    .debug_globals
                    .iter()
                    .any(|(other, other_ty, other_size)| {
                        other == address && (other_ty != ty || other_size != size)
                    })
            {
                continue;
            }
            let element = match ty {
                CType::Array(element) => element.as_ref(),
                ty => ty,
            };
            if element.is_bool() {
                continue;
            }
            let width = match element {
                CType::Named(name) if name.starts_with("struct ") => {
                    layouts.get(&name[7..]).map(|layout| layout.size)
                }
                ty if ty.integer().is_some() || ty.is_sse_float() => {
                    CType::pointer_to(ty.clone()).pointee_size().map(u64::from)
                }
                CType::Pointer(target) if matches!(**target, CType::Function { .. }) => {
                    Some(u64::from(vlk_arch::arch::pointer_bytes(ir.isa)))
                }
                _ => None,
            };
            if let Some(width) = width.filter(|width| *width != 0)
                && (if matches!(ty, CType::Array(_)) {
                    size.is_multiple_of(width)
                } else {
                    *size == width
                })
                && *size != 0
                && address.checked_add(*size).is_some()
            {
                self.types.insert(*address, ty.clone());
                self.sizes.insert(*address, *size);
            }
        }
        self.used.borrow_mut().names.extend(
            self.base
                .types
                .keys()
                .chain(self.types.keys())
                .filter_map(|address| self.name(address))
                .cloned(),
        );
    }

    pub(super) fn add_guids(&mut self, references: &[vlk_analysis::analysis::refs::Reference]) {
        for reference in references {
            let Some(guid) = &reference.guid else {
                continue;
            };
            let Some(name) = guid.names.first() else {
                continue;
            };
            if self.ty(&reference.addr).is_some() {
                continue;
            }
            if self.name(&reference.addr).is_none_or(|name| {
                self.base.repeated.contains(name) || self.used.borrow().names.contains(name)
            }) {
                let mut used = self.used.borrow_mut();
                used.names
                    .extend(self.base.names.values().chain(self.names.values()).cloned());
                let base = self
                    .name(&reference.addr)
                    .map_or(name.as_str(), String::as_str);
                let name = super::vacant_name(base, &mut used.names);
                self.names.insert(reference.addr, name);
            }
            self.types.insert(
                reference.addr,
                CType::Array(Box::new(CType::Named("const uint8_t".to_owned()))),
            );
            self.sizes.insert(reference.addr, 16);
        }
    }

    pub(super) fn target(&self, address: u64) -> Option<CType> {
        self.ty(&address).map(|ty| match ty {
            CType::Array(element) => element.as_ref().clone(),
            ty => ty.clone(),
        })
    }

    pub(super) fn header_object(&self, address: u64, width: u8) -> Option<(String, CType)> {
        if !self.base.headers.contains_key(&address)
            || self.size(&address) != Some(u64::from(width))
        {
            return None;
        }
        let Some(pointer) = self.object_pointer(address) else {
            return None;
        };
        Some((format!("*{pointer}"), self.ty(&address)?.clone()))
    }

    pub(super) fn containing(&self, address: u64) -> Option<(u64, u64)> {
        let inherited = self
            .base
            .sizes
            .iter()
            .filter(|(start, _)| !self.sizes.contains_key(start));
        let mut found = self
            .sizes
            .iter()
            .chain(inherited)
            .filter(|(start, size)| address >= **start && address - **start < **size);
        let Some((start, _)) = found.next() else {
            return None;
        };
        if found.next().is_some() {
            return None;
        }
        Some((*start, address - *start))
    }

    pub(super) fn object_pointer(&self, address: u64) -> Option<String> {
        let Some(ty) = self.ty(&address) else {
            return None;
        };
        let Some(name) = self.name(&address) else {
            return None;
        };
        self.used.borrow_mut().objects.insert(address, name.clone());
        Some(if matches!(ty, CType::Array(_)) {
            name.clone()
        } else {
            format!("(&{name})")
        })
    }

    pub(super) fn object_declarations(&self, body: &str) -> String {
        let mentions: rustc_hash::FxHashSet<&str> = super::function::code_names(body).collect();
        self.used
            .borrow()
            .objects
            .iter()
            .filter(|(_, name)| mentions.contains(name.as_str()))
            .map(|(address, name)| {
                if let Some(Some(header)) = self.base.headers.get(address) {
                    return format!("#include <{header}>\n\n");
                }
                format!(
                    "extern {}; /* address: 0x{address:x} */\n\n",
                    match self.ty(address) {
                        Some(ty) => super::declaration(ty, name),
                        None => name.clone(),
                    }
                )
            })
            .collect()
    }

    /// The declarations of the global data `body` names, and what each access is written
    /// as under them.
    pub(super) fn finish(&self, body: &str) -> (String, Accesses) {
        let used = self.used.borrow();
        // Views that overlap form one group, and so do the parts of a named
        // datum with its start: the group's base.
        let mentions: rustc_hash::FxHashSet<&str> = super::function::code_names(body).collect();
        let mentioned = || {
            used.views
                .iter()
                .filter(|(_, global)| mentions.contains(global.name.as_str()))
        };
        let datum_of = |address: u64, view: View| {
            self.part_of(address, view)
                .filter(|start| used.view_names.contains_key(start))
                .or_else(|| self.base.extents.contains_key(&address).then_some(address))
        };
        // Only a datum read as one array keeps its parts together: other
        // parts read as themselves, without a cast each.
        let mut layouts: FxHashMap<u64, Option<u8>> = FxHashMap::default();
        for ((address, _), global) in mentioned() {
            if let Some(start) = datum_of(*address, global.view) {
                let key = (address - start)
                    .is_multiple_of(global.view.width())
                    .then_some(global.view.key());
                layouts
                    .entry(start)
                    .and_modify(|layout| {
                        if *layout != key {
                            *layout = None;
                        }
                    })
                    .or_insert(key);
            }
        }
        let mut groups: Vec<(u64, Vec<(u64, &Global)>)> = Vec::new();
        let mut end = 0;
        for ((address, _), global) in mentioned() {
            let datum = datum_of(*address, global.view)
                .filter(|start| layouts.get(start).is_some_and(Option::is_some));
            let joins = groups.last().is_some_and(|(base, group)| {
                datum == Some(*base)
                    || *address < end
                    || group
                        .last()
                        .is_some_and(|(previous, _)| previous == address)
            });
            if !joins {
                groups.push((datum.unwrap_or(*address), Vec::new()));
            }
            end = end.max(address.saturating_add(global.view.width()));
            groups
                .last_mut()
                .expect("a group was just inserted")
                .1
                .push((*address, global));
        }
        let mut declarations = self.object_declarations(body);
        let mut replacements = FxHashMap::default();
        for name in used.objects.values() {
            replacements.insert(format!("*(&{name})"), name.clone());
        }
        for (base, group) in groups {
            let (_, first) = group[0];
            let mut primary = first;
            let mut extent = 0;
            let mut array = false;
            for (address, global) in &group {
                if *address == base && global.view.width() > primary.view.width() {
                    primary = global;
                }
                extent = extent.max((address - base).saturating_add(global.view.width()));
                array |= global.array;
            }
            // A datum read in one width at whole steps is an array of it.
            let elements = self.base.extents.contains_key(&base)
                && group.iter().any(|(address, _)| *address != base)
                && group.iter().all(|(address, global)| {
                    global.view.key() == primary.view.key()
                        && (address - base).is_multiple_of(primary.view.width())
                });
            let ty = if extent > primary.view.width() && !elements {
                "uint8_t"
            } else {
                primary.view.ty()
            };
            array |= extent > primary.view.width() || elements;
            let name = &used.view_names[&base];
            let pointer = if array {
                name.clone()
            } else {
                format!("(&{name})")
            };
            for (address, global) in &group {
                let offset = address - base;
                if elements {
                    let index = offset / primary.view.width();
                    let element_pointer = if index == 0 {
                        name.clone()
                    } else {
                        format!("({name} + {index})")
                    };
                    replacements.insert(format!("*(&{})", global.name), format!("{name}[{index}]"));
                    replacements.insert(format!("(&{})", global.name), element_pointer.clone());
                    if global.array {
                        replacements.insert(global.name.clone(), element_pointer.clone());
                    }
                    replacements.insert(format!("{}[", global.name), format!("{element_pointer}["));
                    continue;
                }
                let view_pointer = view_pointer(&pointer, ty, global.view.ty(), offset);
                if !array && offset == 0 && global.view.ty() == ty {
                    replacements.insert(format!("*(&{})", global.name), name.clone());
                } else if array && offset == 0 && global.view.ty() == ty {
                    replacements.insert(format!("*(&{})", global.name), format!("{name}[0]"));
                } else {
                    replacements.insert(format!("*(&{})", global.name), format!("*{view_pointer}"));
                }
                replacements.insert(format!("(&{})", global.name), view_pointer.clone());
                if global.array {
                    replacements.insert(global.name.clone(), view_pointer.clone());
                }
                // Indexed accesses use the pointer without an address operator.
                replacements.insert(format!("{}[", global.name), format!("{view_pointer}["));
            }
            let suffix = if array { "[]" } else { "" };
            // Read-only data read no further than it is known to reach is defined,
            // so that the function compiles and runs without the binary.
            let table = self.tables.iter().find(|table| {
                table.address == base
                    && array
                    && matches!(primary.view, View::Unsigned(width) if width == table.width)
                    && extent <= u64::from(table.width)
                    && !self.base.bindings.contains_key(&base)
            });
            if let Some(table) = table {
                let values: Vec<String> = table
                    .values
                    .iter()
                    .map(|value| {
                        if *value < 256 {
                            value.to_string()
                        } else {
                            format!("0x{value:x}")
                        }
                    })
                    .collect();
                declarations.push_str(&table_definition(ty, name, &values, base));
                declarations.push_str("\n\n");
                continue;
            }
            declarations.push_str(&format!(
                "extern {ty} {name}{suffix}; /* address: 0x{base:x} */\n\n"
            ));
            if let Some((symbol, addend)) = self.base.bindings.get(&base) {
                declarations.push_str(&format!(
                    "/* Initial pointer: {symbol}, byte addend {addend}. */\n\n"
                ));
            }
        }
        (declarations, Accesses(replacements))
    }
}

pub(super) struct Accesses(FxHashMap<String, String>);

impl Accesses {
    pub(super) fn written(&self, code: &str) -> String {
        replace_expressions(code, &self.0)
    }
}

fn replace_expressions(code: &str, replacements: &FxHashMap<String, String>) -> String {
    let mut output = String::new();
    let bytes = code.as_bytes();
    let mut at = 0;
    let mut copied = 0;
    let mut member = false;
    let mut record_type = false;
    let mut record_tag = false;
    let mut record_braces = 0usize;
    while at < bytes.len() {
        if bytes[at..].starts_with(b"//") {
            while at < bytes.len() && bytes[at] != b'\n' {
                at += 1;
            }
        } else if bytes[at..].starts_with(b"/*") {
            at += 2;
            while at < bytes.len() && !bytes[at..].starts_with(b"*/") {
                at += 1;
            }
            at = at.saturating_add(2).min(bytes.len());
        } else if matches!(bytes[at], b'\'' | b'"') {
            let quote = bytes[at];
            at += 1;
            while at < bytes.len() {
                let next = bytes[at];
                at += 1;
                if next == b'\\' {
                    at = at.saturating_add(1).min(bytes.len());
                } else if next == quote {
                    break;
                }
            }
        } else if (record_type || record_tag) && bytes[at..].starts_with(b"__attribute__(") {
            at += b"__attribute__(".len();
            let mut depth = 1usize;
            while at < bytes.len() && depth != 0 {
                if bytes[at] == b'(' {
                    depth += 1;
                }
                if bytes[at] == b')' {
                    depth -= 1;
                }
                at += 1;
            }
        } else {
            let start = at;
            let was_member = member;
            member = false;
            if bytes[at..].starts_with(b"*(&") || bytes[at..].starts_with(b"(&") {
                let prefix = if bytes[at] == b'*' { 3 } else { 2 };
                at += prefix;
                while at < bytes.len() && (bytes[at].is_ascii_alphanumeric() || bytes[at] == b'_') {
                    at += 1;
                }
                if bytes.get(at) == Some(&b')') {
                    at += 1;
                }
            } else if bytes[at].is_ascii_alphabetic() || bytes[at] == b'_' {
                while at < bytes.len() && (bytes[at].is_ascii_alphanumeric() || bytes[at] == b'_') {
                    at += 1;
                }
                if bytes.get(at) == Some(&b'[') {
                    at += 1;
                }
            } else {
                if bytes[at] == b'{' && (record_type || record_tag || record_braces != 0) {
                    record_braces += 1;
                    record_type = false;
                } else if bytes[at] == b'}' && record_braces != 0 {
                    record_braces -= 1;
                }
                if bytes[at..].starts_with(b"->") {
                    member = true;
                    at += 2;
                    continue;
                }
                member = if bytes[at].is_ascii_whitespace() {
                    was_member
                } else {
                    record_tag = false;
                    bytes[at] == b'.'
                };
                at += 1;
                continue;
            }
            if !was_member
                && !record_type
                && record_braces == 0
                && let Some(to) = replacements.get(&code[start..at])
            {
                output.push_str(&code[copied..start]);
                output.push_str(to);
                copied = at;
            }
            if bytes[start].is_ascii_alphabetic() || bytes[start] == b'_' {
                record_tag = record_type;
                record_type = matches!(&code[start..at], "struct" | "union");
            }
        }
    }
    output.push_str(&code[copied..]);
    output
}

pub(super) fn identifier(name: &str) -> String {
    let name = vlk_types::types::sanitize(name);
    if name.is_empty()
        || name.starts_with(|c: char| c.is_ascii_digit())
        || vlk_types::types::reserved_identifier(&name)
    {
        format!("data_{name}")
    } else {
        name
    }
}

/// The elements on one line where they fit, and on lines of their own otherwise.
fn table_definition(ty: &str, name: &str, values: &[String], address: u64) -> String {
    const COLUMNS: usize = 100;
    let start = format!("static const {ty} {name}[{}] = {{", values.len());
    let end = format!("}}; /* address: 0x{address:x} */");
    let line = values.join(", ");
    if start.len() + line.len() + end.len() <= COLUMNS {
        return format!("{start}{line}{end}");
    }
    let mut definition = start;
    let mut column = COLUMNS;
    for value in values {
        if column + value.len() + 2 > COLUMNS {
            definition.push_str("\n   ");
            column = 3;
        }
        definition.push(' ');
        definition.push_str(value);
        definition.push(',');
        column += value.len() + 2;
    }
    definition.push('\n');
    definition.push_str(&end);
    definition
}

fn view_pointer(pointer: &str, storage_type: &str, view_type: &str, offset: u64) -> String {
    if offset == 0 && view_type == storage_type {
        pointer.to_owned()
    } else if offset == 0 {
        format!("(({view_type} *){pointer})")
    } else if view_type == "uint8_t" {
        format!("((uint8_t *){pointer} + {offset})")
    } else {
        format!("(({view_type} *)((uint8_t *){pointer} + {offset}))")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_byte_view_into_a_global_is_cast_once() {
        assert_eq!(
            view_pointer("g", "uint32_t", "uint8_t", 3),
            "((uint8_t *)g + 3)"
        );
        assert_eq!(
            view_pointer("g", "uint32_t", "uint16_t", 2),
            "((uint16_t *)((uint8_t *)g + 2))"
        );
        assert_eq!(
            view_pointer("g", "uint32_t", "uint8_t", 0),
            "((uint8_t *)g)"
        );
    }

    #[test]
    fn c_keywords_are_not_global_identifiers() {
        assert_eq!(identifier("constexpr"), "data_constexpr");
        assert_eq!(identifier("value"), "value");
    }

    #[test]
    fn views_share_addresses_but_keep_their_storage_types() {
        let symbols = super::super::Symbols {
            data: FxHashMap::from_iter([(0x1000, "value".to_owned())]),
            ..Default::default()
        };
        let globals = Globals::new(&symbols, [], []);
        let wide = globals.pointer(0x1000, View::Unsigned(8));
        let byte = globals.pointer(0x1000, View::Unsigned(1));
        let float = globals.pointer(0x1000, View::Float(Precision::Single));
        let adjacent = globals.pointer(0x1001, View::Unsigned(1));
        assert_eq!(wide, globals.pointer(0x1000, View::Unsigned(8)));
        let body = format!("*{wide}; *{byte}; *{float}; *{adjacent};");
        let mut code = body.clone();
        let (declarations, accesses) = globals.finish(&body);
        code = accesses.written(&code);
        assert_eq!(declarations.matches("extern ").count(), 1);
        assert!(declarations.contains("extern uint64_t value; /* address: 0x1000 */"));
        assert!(code.contains("value;"), "{code}");
        assert!(code.contains("uint8_t *"), "{code}");
        assert!(code.contains("float *"), "{code}");
        assert!(code.contains("+ 1"), "{code}");
    }

    #[test]
    fn an_array_of_pointers_to_functions_is_declared_around_its_name() {
        let symbols = super::super::Symbols {
            data: FxHashMap::from_iter([(0x1000, "handlers".to_owned())]),
            ..Default::default()
        };
        let mut globals = Globals::new(&symbols, [], []);
        let handler = CType::pointer_to(CType::Function {
            params: vec![CType::Named("int".to_owned())],
            ret: Box::new(CType::Named("int".to_owned())),
            variadic: false,
            convention: vlk_types::types::Convention::Cdecl,
        });
        globals
            .types
            .insert(0x1000, CType::Array(Box::new(handler)));
        assert_eq!(globals.object_pointer(0x1000).as_deref(), Some("handlers"));
        assert_eq!(
            globals.object_declarations("handlers[1](2)"),
            "extern int (*handlers[])(int); /* address: 0x1000 */\n\n"
        );
    }

    #[test]
    fn views_do_not_shadow_visible_names_or_each_other() {
        let symbols = super::super::Symbols {
            data: FxHashMap::from_iter([
                (0x10, "value".to_owned()),
                (0x20, "same.name".to_owned()),
                (0x30, "same_name".to_owned()),
                (0x40, "return".to_owned()),
                (0x50, "32bit".to_owned()),
                (0x60, "uint32_t".to_owned()),
            ]),
            ..Default::default()
        };
        let globals = Globals::new(&symbols, [], ["value".to_owned(), "value_10".to_owned()]);
        let view = globals.pointer(0x10, View::Unsigned(4));
        assert_eq!(view, "(&value_10_2)");
        assert_eq!(globals.pointer(0x20, View::Unsigned(4)), "(&same_name_20)");
        assert_eq!(globals.pointer(0x30, View::Unsigned(4)), "(&same_name_30)");
        assert_eq!(globals.pointer(0x40, View::Unsigned(4)), "(&data_return)");
        assert_eq!(globals.pointer(0x50, View::Unsigned(4)), "(&data_32bit)");
        assert_eq!(globals.pointer(0x60, View::Unsigned(4)), "(&data_uint32_t)");
        assert!(globals.finish("value_10_u32_20").0.is_empty());
        assert_eq!(globals.finish(&view).0.matches("extern ").count(), 1);
    }

    #[test]
    fn view_replacement_is_simultaneous_and_leaves_literals_unchanged() {
        let symbols = super::super::Symbols {
            data: FxHashMap::from_iter([(0x1000, "value".to_owned())]),
            ..Default::default()
        };
        let globals = Globals::new(&symbols, [], []);
        let float = globals.pointer(0x1000, View::Float(Precision::Single));
        let wide = globals.pointer(0x1000, View::Unsigned(8));
        let body = format!("*{float}; *{wide}; puts(\"*{wide} λ\"); /* *{float} */");
        let mut code = body.clone();
        let (declarations, accesses) = globals.finish(&body);
        code = accesses.written(&code);
        assert!(
            declarations.contains("extern uint64_t value;"),
            "{declarations}"
        );
        assert!(code.starts_with("*((float *)(&value)); value;"), "{code}");
        assert!(
            code.contains(&format!("puts(\"*{wide} λ\"); /* *{float} */")),
            "{code}"
        );
    }
}
