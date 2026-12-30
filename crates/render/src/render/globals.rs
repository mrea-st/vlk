use rustc_hash::{FxHashMap, FxHashSet};
use std::cell::RefCell;
use std::collections::BTreeMap;

use super::int::{ALL, Int, Printed, Range};
use super::lines::WIDTH;
use vlk_types::types::{CType, Precision};

mod shared;

pub use shared::Data;
pub(super) use shared::{Shared, Uses};

#[derive(Clone, Copy, Debug)]
pub(super) enum View {
    Unsigned(u8),
    Float(Precision),
    /// None: the address is converted, whatever type the datum has.
    Address,
}

impl View {
    pub(super) fn width(self) -> u64 {
        match self {
            Self::Address => 1,
            Self::Unsigned(width) => u64::from(width),
            Self::Float(precision) => u64::from(precision.bits() / 8),
        }
    }

    fn key(self) -> u8 {
        match self {
            Self::Address => 0,
            Self::Unsigned(width) => width,
            Self::Float(precision) => 16 + precision.bits() / 8,
        }
    }

    pub(super) fn ty(self) -> &'static str {
        match self {
            Self::Address => "uint8_t",
            Self::Unsigned(width) => vlk_types::types::type_of(width, false),
            Self::Float(Precision::Single) => "float",
            Self::Float(Precision::Double) => "double",
        }
    }

    /// `text`, which reads memory through the view.
    pub(super) fn printed(self, text: String, precedence: u8) -> Printed {
        match self {
            Self::Address => Self::Unsigned(1).printed(text, precedence),
            Self::Unsigned(width) => {
                let bits = u32::from(width) * 8;
                Printed::new(text, Int::promoted(bits, false), ALL, precedence)
                    .ranging(Range::Unsigned(bits))
            }
            Self::Float(precision) => Printed::float(text, precision, precedence),
        }
    }

    fn of(form: vlk_analysis::analysis::data_accesses::Form) -> Self {
        use vlk_analysis::analysis::data_accesses::Form;
        match form {
            Form::Taken => Self::Address,
            Form::Integer(width) => Self::Unsigned(width),
            Form::Float(precision) => Self::Float(precision),
        }
    }

    fn suffix(self) -> String {
        match self {
            Self::Address => "address".to_owned(),
            Self::Unsigned(width) => format!("u{}", u32::from(width) * 8),
            Self::Float(precision) => format!("f{}", precision.bits()),
        }
    }
}

/// What a view is printed as until every view of its datum is known: its name between two
/// characters no C text has.
const OPEN: char = '\u{1}';
const CLOSE: char = '\u{2}';

fn placeholder(name: &str) -> String {
    format!("{OPEN}{name}{CLOSE}")
}

/// The names of the views `code` holds places for.
fn placeholders(code: &str) -> FxHashSet<&str> {
    code.split(OPEN)
        .skip(1)
        .filter_map(|rest| rest.split_once(CLOSE))
        .map(|(name, _)| name)
        .collect()
}

struct Global {
    name: String,
    view: View,
    /// How many bytes from there are known to be used, where it is an array.
    array: Option<u64>,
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
#[derive(Debug, Default)]
pub struct Base {
    linkable: FxHashSet<u64>,
    types: FxHashMap<u64, CType>,
    sizes: BTreeMap<u64, u64>,
    /// The size of the longest of them.
    longest: u64,
    /// The library variables, with the header that declares each.
    headers: FxHashMap<u64, Option<&'static str>>,
    names: FxHashMap<u64, String>,
    repeated: FxHashSet<String>,
    /// Those whose name for want of one, by the address, something else has.
    misnamed: FxHashSet<u64>,
    /// Those that a function is printed by too.
    also_code: FxHashSet<u64>,
    bindings: FxHashMap<u64, (String, i64)>,
    /// Named data of a known size and no known type: the places inside one
    /// are its parts.
    extents: BTreeMap<u64, u64>,
    undefined: std::ops::Range<u64>,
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
        let misnamed = (names.iter())
            .filter_map(|(at, name)| {
                let named = u64::from_str_radix(name.strip_prefix("g_")?, 16).ok()?;
                (named != *at).then_some(named)
            })
            .collect();
        let code = symbols.code_names();
        let also_code = names
            .iter()
            .filter(|(_, name)| code.iter().any(|code| code.contains(name)))
            .map(|(address, _)| *address)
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
        let typed: FxHashSet<u64> = variables.iter().map(|(address, _)| **address).collect();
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
            longest: variables
                .iter()
                .map(|(_, variable)| variable.size)
                .max()
                .unwrap_or(0),
            headers: variables
                .iter()
                .map(|(address, variable)| (**address, variable.header))
                .collect(),
            extents: symbols
                .data_sizes
                .iter()
                .filter(|(address, size)| {
                    names.contains_key(address)
                        && !typed.contains(address)
                        && address.checked_add(**size).is_some()
                })
                .map(|(address, size)| (*address, *size))
                .collect(),
            undefined: symbols.undefined.clone(),
            names,
            repeated,
            misnamed,
            also_code,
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

impl Base {
    /// What every function calls the datum at `address`: its symbol, or `g_` and the address.
    /// One that has its name with others has the address after it.
    fn settled_name(&self, address: u64) -> String {
        match self.names.get(&address) {
            None if self.misnamed.contains(&address) => format!("g_{address:x}_{address:x}"),
            None => format!("g_{address:x}"),
            Some(name) if self.repeated.contains(name) || self.also_code.contains(&address) => {
                format!("{name}_{address:x}")
            }
            Some(name) => name.clone(),
        }
    }

    /// The names of the data at `address`: its own and that of the datum it is part of.
    pub(super) fn names_at(&self, address: u64) -> impl Iterator<Item = String> {
        let whole = self.extents.range(..=address).next_back();
        let whole = whole.filter(|(start, size)| address - **start < **size);
        let whole = whole
            .map(|(start, _)| *start)
            .filter(|start| *start != address);
        [Some(address), whole]
            .into_iter()
            .flatten()
            .map(|address| self.settled_name(address))
    }

    /// Whether the datum of `size` bytes at `address` is declared with the type `ty`, which the
    /// debug information gives it. `layout` has the size of a structure, where that is known.
    fn declares(
        &self,
        address: u64,
        ty: &CType,
        size: u64,
        pointer: u8,
        layout: impl Fn(&str) -> Option<Option<u64>>,
    ) -> bool {
        let named = self
            .names
            .get(&address)
            .is_some_and(|name| !self.repeated.contains(name));
        if self.headers.contains_key(&address)
            || !named
            || !self.linkable.contains(&address)
            || self.also_code.contains(&address)
        {
            return false;
        }
        let element = match ty {
            CType::Array(element) => element.as_ref(),
            ty => ty,
        };
        if element.is_bool() {
            return false;
        }
        let width = match element {
            ty if let Some(name) = ty.structure() => match layout(name) {
                Some(size) => size,
                None => Some(size),
            },
            ty if ty.integer().is_some() || ty.is_sse_float() => {
                let pointed = CType::pointer_to(ty.clone());
                pointed.pointee_size(pointer).map(u64::from)
            }
            CType::Pointer(target) if matches!(**target, CType::Function { .. }) => {
                Some(u64::from(pointer))
            }
            _ => None,
        };
        width.filter(|width| *width != 0).is_some_and(|width| {
            if matches!(ty, CType::Array(_)) {
                size.is_multiple_of(width)
            } else {
                size == width
            }
        }) && size != 0
            && address.checked_add(size).is_some()
    }

    /// Whether a header or the symbols give the datum that holds `address` a type.
    fn is_typed(&self, address: u64) -> bool {
        let mut near = self
            .sizes
            .range(address.saturating_sub(self.longest)..=address);
        near.any(|(start, size)| address - start < *size)
    }
}

impl<'shared> Globals<'shared> {
    pub(super) fn new(
        symbols: &super::Symbols,
        shared: impl IntoIterator<Item = super::names::Known<'shared>>,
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

    pub(super) fn ty(&self, address: &u64) -> Option<&CType> {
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
                View::Address => true,
                View::Unsigned(width) if self.base.headers.contains_key(&address) => {
                    self.size(&address) == Some(u64::from(width))
                }
                View::Unsigned(width) => ty
                    .integer()
                    .is_some_and(|(bits, _)| bits == u32::from(width) * 8),
                View::Float(_) => ty.unqualified().to_string() == view.ty(),
            }
            && let Some(pointer) = self.object_pointer(address)
        {
            return pointer;
        }
        // Also where it reads on into what follows the object.
        if let Some((base, offset)) = self.containing(address)
            && let Some(pointer) = self.object_pointer(base)
        {
            return object_part(&pointer, self.ty(&base), view, offset);
        }
        let key = (address, view.key());
        let part_of = self.part_of(address, view);
        let mut used = self.used.borrow_mut();
        if let Some(global) = used.views.get(&key) {
            return placeholder(&global.name);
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
        let known = self.name(&address);
        let elsewhere = known.map_or_else(
            || self.base.misnamed.contains(&address),
            |name| self.base.repeated.contains(name),
        );
        let base = known.cloned().unwrap_or_else(|| format!("g_{address:x}"));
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
                    array: None,
                },
            );
            return placeholder(&name);
        }
        if let Some(name_at_address) = used.view_names.get(&address) {
            name = format!("{name_at_address}_{}", view.suffix());
        } else if elsewhere || used.names.contains(&name) {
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
                array: None,
            },
        );
        placeholder(&name)
    }

    /// The array at `address`, of which `bytes` are known to be used.
    pub(super) fn array_pointer(&self, address: u64, view: View, bytes: u64) -> String {
        let pointer = self.pointer(address, view);
        if let Some(global) = self.used.borrow_mut().views.get_mut(&(address, view.key())) {
            global.array = global.array.max(Some(bytes));
        }
        pointer
    }

    /// Whether the program has a name for the datum at `address`.
    pub(super) fn is_named(&self, address: u64) -> bool {
        self.base.names.contains_key(&address)
    }

    pub(super) fn add_types(
        &mut self,
        ir: &vlk_ir::ir::FunctionIr,
        layouts: &FxHashMap<String, super::naming::Layout>,
    ) {
        self.tables.clone_from(&ir.code.constant_tables);
        for (address, ty, size) in &ir.types.debug_globals {
            if self.base.headers.contains_key(address) {
                continue;
            }
            let Some(name) = self.name(address) else {
                continue;
            };
            let conflicts = self.used.borrow().names.contains(name)
                || !ir
                    .types
                    .definitions
                    .iter()
                    .all(|definition| !definition.fields.contains(name))
                || ir
                    .types
                    .debug_globals
                    .iter()
                    .any(|(other, other_ty, other_size)| {
                        other == address
                            && (other_ty.unqualified() != ty.unqualified() || other_size != size)
                    });
            let layout = |name: &str| Some(layouts.get(name).map(|layout| layout.size));
            let pointer = vlk_arch::arch::pointer_bytes(ir.isa);
            if !conflicts && self.base.declares(*address, ty, *size, pointer, layout) {
                self.types.insert(*address, ty.clone());
                self.sizes.insert(*address, *size);
            }
        }
        for (address, ty, size) in &ir.types.data {
            if self.base.is_typed(*address) {
                continue;
            }
            self.names
                .insert(*address, self.base.settled_name(*address));
            self.types.insert(*address, ty.clone());
            self.sizes.insert(*address, *size);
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

    /// The variable of a header or the pointer at `address`, as a pointer to it and its type.
    pub(super) fn whole_object(&self, address: u64, width: u8) -> Option<(String, CType)> {
        let ty = self.ty(&address)?;
        let is_whole = self.size(&address) == Some(u64::from(width))
            && (self.base.headers.contains_key(&address) || ty.is_pointer() && width == 8);
        if !is_whole {
            return None;
        }
        Some((self.object_pointer(address)?, ty.clone()))
    }

    pub(super) fn containing(&self, address: u64) -> Option<(u64, u64)> {
        let holds = |(start, size): &(&u64, &u64)| address - **start < **size;
        let inherited = self
            .base
            .sizes
            .range(address.saturating_sub(self.base.longest)..=address)
            .filter(|(start, _)| !self.sizes.contains_key(start));
        let mut found = self
            .sizes
            .iter()
            .filter(|(start, _)| **start <= address)
            .chain(inherited)
            .filter(holds);
        let (start, _) = found.next()?;
        if found.next().is_some() {
            return None;
        }
        Some((*start, address - *start))
    }

    /// Whether the datum at `start` is declared as an array.
    pub(super) fn is_array(&self, start: u64) -> bool {
        matches!(self.ty(&start), Some(CType::Array(_)))
    }

    /// The address `address` as one in the object that holds all `bytes` from there.
    pub(super) fn bytes_at(&self, address: u64, bytes: u64) -> Option<String> {
        let (start, offset) = self.containing(address)?;
        if self.size(&start)? - offset < bytes {
            return None;
        }
        let object = super::naming::whole(self.object_pointer(start)?);
        Some(if offset == 0 {
            object
        } else {
            format!("(uint8_t *){object} + 0x{offset:x}")
        })
    }

    pub(super) fn object_pointer(&self, address: u64) -> Option<String> {
        let ty = self.ty(&address)?;
        let name = self.name(&address)?;
        self.used.borrow_mut().objects.insert(address, name.clone());
        Some(if matches!(ty, CType::Array(_)) {
            name.clone()
        } else {
            format!("(&{name})")
        })
    }

    /// The data `code` names or holds places for.
    pub(super) fn uses(&self, code: &str) -> Uses {
        let used = self.used.borrow();
        let mentions: FxHashSet<&str> = super::function::code_names(code).collect();
        let places = placeholders(code);
        Uses {
            base: std::sync::Arc::clone(&self.base),
            objects: used
                .objects
                .iter()
                .filter(|(_, name)| mentions.contains(name.as_str()))
                .map(|(address, name)| {
                    let object = shared::Object {
                        name: name.clone(),
                        ty: self.ty(address).cloned(),
                        size: self.size(address).unwrap_or(0),
                        header: self.base.headers.get(address).copied().flatten(),
                    };
                    (*address, object)
                })
                .collect(),
            views: used
                .views
                .iter()
                .filter(|(_, global)| places.contains(global.name.as_str()))
                .map(|((address, _), global)| {
                    (global.name.clone(), (*address, global.view, global.array))
                })
                .collect(),
            names: used.view_names.clone(),
            tables: self.tables.clone(),
        }
    }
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

/// `table` as an array of `ty`, its elements on one line where they fit, and on lines of
/// their own otherwise.
fn table_definition(
    ty: &str,
    name: &str,
    table: &vlk_ir::ir::ConstantTable,
    signed: bool,
) -> String {
    let bits = u32::from(table.width) * 8;
    let values: Vec<String> = table
        .values
        .iter()
        .map(|&value| {
            let number = vlk_ir::ir::semantics::sign_extend(value, bits);
            if signed && bits < 64 && number < 0 {
                number.to_string()
            } else if value < 256 {
                value.to_string()
            } else {
                format!("0x{value:x}")
            }
        })
        .collect();
    let address = table.address;
    let start = format!("static const {ty} {name}[{}] = {{", values.len());
    let end = format!("}}; /* address: 0x{address:x} */");
    let line = values.join(", ");
    if start.len() + line.len() + end.len() <= WIDTH {
        return format!("{start}{line}{end}");
    }
    let mut definition = start;
    let mut column = WIDTH;
    for value in &values {
        if column + value.len() + 2 > WIDTH {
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

/// A pointer to what `view` reads `offset` bytes into the object of type `ty` that `pointer`
/// points to: of a volatile object, each part is volatile.
fn object_part(pointer: &str, ty: Option<&CType>, view: View, offset: u64) -> String {
    if offset == 0 && matches!(view, View::Address) {
        pointer.to_owned()
    } else if ty.is_some_and(CType::is_volatile) {
        view_pointer(pointer, "", &format!("volatile {}", view.ty()), offset)
    } else {
        view_pointer(pointer, "", view.ty(), offset)
    }
}

fn view_pointer(pointer: &str, storage_type: &str, view_type: &str, offset: u64) -> String {
    if offset == 0 && view_type == storage_type {
        return pointer.to_owned();
    }
    let pointer = super::naming::whole(pointer.to_owned());
    if offset == 0 {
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

    /// What declares the data `code` uses, and `code` with it written.
    fn declared(globals: &Globals<'_>, code: &str) -> (String, String) {
        let uses = globals.uses(code);
        let shared = Shared::of([(&uses, code)].into_iter(), None);
        let written = shared.written(&uses, code);
        let declarations: super::super::unit::Definitions = shared
            .data
            .iter()
            .map(|datum| datum.declaration.as_ref().clone())
            .collect();
        (declarations.texts(), written)
    }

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
        let (declarations, code) = declared(&globals, &body);
        assert_eq!(declarations.matches("extern ").count(), 1);
        assert!(declarations.contains("extern uint64_t value; /* address: 0x1000 */"));
        assert!(code.contains("value;"), "{code}");
        assert!(code.contains("uint8_t *"), "{code}");
        assert!(code.contains("float *"), "{code}");
        assert!(code.contains("+ 1"), "{code}");
    }

    #[test]
    fn a_volatile_object_is_volatile_in_every_view() {
        let symbols = super::super::Symbols {
            data: FxHashMap::from_iter([(0x1000, "sink".to_owned())]),
            ..Default::default()
        };
        let mut globals = Globals::new(&symbols, [], []);
        let ty = CType::Named("volatile int".to_owned());
        globals.types.insert(0x1000, ty);
        globals.sizes.insert(0x1000, 4);
        let whole = globals.pointer(0x1000, View::Unsigned(4));
        let byte = globals.pointer(0x1001, View::Unsigned(1));
        assert_eq!(whole, "(&sink)");
        assert_eq!(byte, "((volatile uint8_t *)((uint8_t *)&sink + 1))");
        assert_eq!(
            declared(&globals, &format!("*{whole} + *{byte}")).0,
            "extern volatile int sink; /* address: 0x1000 */\n"
        );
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
            declared(&globals, "handlers[1](2)").0,
            "extern int (*handlers[])(int); /* address: 0x1000 */\n"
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
        assert_eq!(view, placeholder("value_10_2"));
        assert_eq!(
            globals.pointer(0x20, View::Unsigned(4)),
            placeholder("same_name_20")
        );
        assert_eq!(
            globals.pointer(0x30, View::Unsigned(4)),
            placeholder("same_name_30")
        );
        assert_eq!(
            globals.pointer(0x40, View::Unsigned(4)),
            placeholder("data_return")
        );
        assert_eq!(
            globals.pointer(0x50, View::Unsigned(4)),
            placeholder("data_32bit")
        );
        assert_eq!(
            globals.pointer(0x60, View::Unsigned(4)),
            placeholder("data_uint32_t")
        );
        assert!(declared(&globals, "value_10_u32_20").0.is_empty());
        assert_eq!(declared(&globals, &view).0.matches("extern ").count(), 1);
    }

    #[test]
    fn a_datum_without_a_name_takes_none_that_another_has() {
        let symbols = super::super::Symbols {
            data: FxHashMap::from_iter([
                (0x1000, "g_2000".to_owned()),
                (0x3000, "g_3000".to_owned()),
            ]),
            ..Default::default()
        };
        // Alone as beside the other.
        for (address, name) in [
            (0x2000, "g_2000_2000"),
            (0x1000, "g_2000"),
            (0x3000, "g_3000"),
        ] {
            let globals = Globals::new(&symbols, [], []);
            assert_eq!(
                globals.pointer(address, View::Unsigned(4)),
                placeholder(name)
            );
        }
    }

    #[test]
    fn the_address_of_a_datum_is_parenthesized_only_before_a_postfix_operator() {
        let symbols = super::super::Symbols {
            data: FxHashMap::from_iter([(0x1000, "value".to_owned())]),
            ..Default::default()
        };
        let globals = Globals::new(&symbols, [], []);
        let word = globals.pointer(0x1000, View::Unsigned(4));
        let body = format!("f({word}, (uintptr_t){word}); {word}[a0]; {word}->f_0;");
        assert_eq!(
            declared(&globals, &body).1,
            "f(&value, (uintptr_t)&value); (&value)[a0]; (&value)->f_0;"
        );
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
        let literals = "puts(\"*(&value) λ\"); /* *(&value_f32) */";
        let body = format!("*{float}; *{wide}; {literals}");
        let (declarations, code) = declared(&globals, &body);
        assert!(
            declarations.contains("extern uint64_t value;"),
            "{declarations}"
        );
        assert!(code.starts_with("*((float *)&value); value;"), "{code}");
        assert!(code.ends_with(literals), "{code}");
    }
}
