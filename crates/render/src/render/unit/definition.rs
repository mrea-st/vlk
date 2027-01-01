//! What stands before the functions so that their code compiles.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_prototypes::prototypes::headers::{self, Declared, Platform};
use vlk_types::types::{CType, Precision};

const QUAD_DEFINITION: &str = "\
#if !defined(__FLT128_MANT_DIG__)
#if __LDBL_MANT_DIG__ == 113
typedef long double _Float128;
#elif defined(__SIZEOF_FLOAT128__) || defined(__FLOAT128__)
typedef __float128 _Float128;
#else
#error \"this code needs the 128-bit float of IEEE 754: compile it for a target that has one\"
#endif
#endif";

const PAIR_OF_DOUBLES_CHECK: &str = "\
#if !defined(__LONG_DOUBLE_IBM128__) && !defined(__LONG_DOUBLE_IEEE128__)
#error \"this code needs the float made of two doubles: compile it for 64-bit PowerPC\"
#endif";

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Group {
    Include,
    /// A type the compiler may lack or know by another name.
    Builtin,
    Project,
    /// Records named before they are defined.
    Forward,
    Record,
    Object,
    Other,
}

/// A definition or declaration, as printed, with what it declares.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Definition {
    text: Arc<str>,
    group: Group,
    /// The header it includes.
    header: Option<String>,
    /// What a header may declare in its place, and whether it agrees with the
    /// platform's own header.
    library: Option<(Declared, String, bool)>,
    /// What a function takes and returns, where that is known.
    signature: Option<Signature>,
    /// It is a function no call of which returns.
    noreturn: bool,
    /// How it is declared for System V on x86-64, where a function called without a
    /// prototype is told how many vector registers the call uses.
    unspecified: Option<String>,
    /// The records it needs defined before it.
    needs: Names,
    /// The records its parameters are the first to name otherwise: a tag declared
    /// there means another type in every other declaration.
    names: Names,
}

/// A few names in order, each once. A program has many of these.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Names(Vec<Box<str>>);

impl Names {
    fn insert(&mut self, name: &str) {
        if let Err(at) = self.0.binary_search_by(|known| (**known).cmp(name)) {
            self.0.reserve_exact(1);
            self.0.insert(at, name.into());
        }
    }

    fn iter(&self) -> impl Iterator<Item = &str> {
        self.0.iter().map(|name| &**name)
    }
}

/// The types a caller declares a function with.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::render) struct Signature {
    pub(in crate::render) ret: CType,
    /// Those of its parameters, none where the declaration leaves them open.
    pub(in crate::render) params: Vec<CType>,
}

impl Signature {
    pub(in crate::render) fn new<'a>(
        ret: &CType,
        params: impl IntoIterator<Item = &'a CType>,
    ) -> Self {
        Self {
            ret: ret.clone(),
            params: params.into_iter().cloned().collect(),
        }
    }

    /// The parameters of a pointer to call the function through, whose arguments are
    /// converted to those of `prototype`. A `float` is passed as one only where they are
    /// named.
    pub(in crate::render) fn passing(&self, prototype: &super::Prototype) -> String {
        if !self
            .params
            .iter()
            .any(|param| param.precision() == Some(Precision::Single))
        {
            return String::new();
        }
        let word = |ty: &CType| ty.is_pointer() || ty.integer().is_some();
        let params: Vec<String> = self
            .params
            .iter()
            .enumerate()
            .map(|(position, param)| {
                let param = (prototype.params.get(position))
                    .filter(|defined| word(param) && word(defined))
                    .unwrap_or(param);
                param.to_string()
            })
            .collect();
        params.join(", ")
    }
}

/// Where a function returns a value of a type, and of what width a float is there.
#[derive(PartialEq)]
enum Returned {
    Nowhere,
    Integer,
    Float(Precision),
    Other(CType),
}

fn returned(ty: &CType) -> Returned {
    if *ty == CType::Void {
        Returned::Nowhere
    } else if ty.is_pointer() || ty.integer().is_some() {
        Returned::Integer
    } else if let Some(precision) = ty.precision() {
        Returned::Float(precision)
    } else {
        Returned::Other(ty.unqualified())
    }
}

/// Whether a caller that reads a value of type `read` finds it where one of type `ret` is
/// returned.
pub(in crate::render) fn returned_alike(read: &CType, ret: &CType) -> bool {
    returned(read) == returned(ret)
}

impl Definition {
    fn of(group: Group, text: impl Into<String>) -> Self {
        Self {
            text: text.into().into(),
            group,
            header: None,
            library: None,
            signature: None,
            noreturn: false,
            unspecified: None,
            needs: Names::default(),
            names: Names::default(),
        }
    }

    pub(in crate::render) fn include(header: &str) -> Self {
        Self {
            header: Some(header.to_owned()),
            ..Self::of(Group::Include, format!("#include <{header}>"))
        }
    }

    /// What the project a program is printed for declares.
    pub(in crate::render) fn project(declarations: &str) -> Self {
        Self::of(
            Group::Project,
            format!("/* vlk project declarations */\n#include <stdint.h>\n{declarations}"),
        )
    }

    /// A helper the code calls, or a check of the compiler.
    pub(in crate::render) fn helper(text: impl Into<String>) -> Self {
        Self::of(Group::Other, text)
    }

    /// The type of [`CType::vector`].
    pub(in crate::render) fn vector(bytes: u64) -> Self {
        let name = CType::vector(bytes);
        Self::of(
            Group::Builtin,
            format!("typedef uint64_t {name} __attribute__((vector_size({bytes})));"),
        )
    }

    /// `_Float128`, never as a type of another format.
    pub(in crate::render) fn quad() -> Self {
        Self::of(Group::Builtin, QUAD_DEFINITION)
    }

    /// `__ibm128`, which only a compiler for `PowerPC` has.
    pub(in crate::render) fn pair_of_doubles() -> Self {
        Self::of(Group::Builtin, PAIR_OF_DOUBLES_CHECK)
    }

    /// `struct name;`
    pub(in crate::render) fn forward(record: &str) -> Self {
        Self {
            library: Some((Declared::Record, record.to_owned(), false)),
            ..Self::of(Group::Forward, format!("{record};"))
        }
    }

    /// The type `name` of a structure whose members are not known.
    pub(in crate::render) fn incomplete(name: &str) -> Self {
        Self::of(Group::Forward, format!("typedef struct {name} {name};"))
    }

    /// The record `name`, `struct s`, which holds those of `contains` by value.
    pub(in crate::render) fn record(
        name: &str,
        text: impl Into<String>,
        contains: impl IntoIterator<Item = String>,
    ) -> Self {
        let mut needs = Names::default();
        for held in contains.into_iter().filter(|held| held != name) {
            needs.insert(&held);
        }
        Self {
            library: Some((Declared::Record, name.to_owned(), false)),
            needs,
            ..Self::of(Group::Record, text)
        }
    }

    /// The object `text` declares with the type `ty`.
    pub(in crate::render) fn object(ty: Option<&CType>, text: impl Into<String>) -> Self {
        let mut object = Self::of(Group::Object, text);
        if let Some(ty) = ty {
            object.uses(ty);
        }
        object
    }

    /// The function `name`, declared by `text` with `params` where it names them.
    pub(in crate::render) fn function<'a>(
        name: &str,
        text: impl Into<String>,
        ret: Option<&CType>,
        params: impl IntoIterator<Item = &'a CType>,
    ) -> Self {
        let mut function = Self::of(Group::Other, text);
        let params: Vec<&CType> = params.into_iter().collect();
        if let Some(ret) = ret {
            function.uses(ret);
            function.signature = Some(Signature::new(ret, params.iter().copied()));
        }
        function.library = Some((Declared::Function, name.to_owned(), false));
        function.taking(params)
    }

    /// The declaration of a library function as the signature data has it: it agrees with
    /// the platform's header, so it gives way only to one that declares it on both systems.
    pub(in crate::render) fn typed(mut self) -> Self {
        if let Some((_, _, typed)) = &mut self.library {
            *typed = true;
        }
        self
    }

    /// The function, which does not return where `noreturn` says so.
    pub(in crate::render) fn noreturn(mut self, noreturn: bool) -> Self {
        self.noreturn |= noreturn;
        self
    }

    /// The function, declared by `text` for System V on x86-64.
    pub(in crate::render) fn unspecified(mut self, text: String) -> Self {
        self.unspecified = Some(text);
        self
    }

    pub(in crate::render) fn text(&self) -> &str {
        &self.text
    }

    fn printed(&self) -> String {
        let specifier = if self.noreturn { "_Noreturn " } else { "" };
        let text = format!("{specifier}{}", self.text);
        match &self.unspecified {
            Some(unspecified) => format!(
                "#if defined(__x86_64__) && !defined(_WIN32)\n{specifier}{unspecified}\n#else\n{text}\n#endif"
            ),
            None => text,
        }
    }

    /// The function `name`, which an included header means another one by, declared under a
    /// name of its own that stands for it in the code.
    fn printed_as_alias(&self, name: &str) -> String {
        let alias = format!("vlk_{name}");
        let declared = self.text.replacen(name, &alias, 1);
        let declared = declared.trim_end_matches(';');
        format!("{declared} __asm__(\"{name}\");\n#undef {name}\n#define {name} {alias}")
    }

    /// The same, which holds values of `types`.
    pub(in crate::render) fn holding<'a>(
        mut self,
        types: impl IntoIterator<Item = &'a CType>,
    ) -> Self {
        for ty in types {
            self.uses(ty);
        }
        self
    }

    /// The same, with parameters of `types`.
    pub(in crate::render) fn taking<'a>(
        mut self,
        types: impl IntoIterator<Item = &'a CType>,
    ) -> Self {
        for ty in types {
            records(ty, Named::Held, &mut |record, _| {
                self.names.insert(record);
            });
        }
        self
    }

    fn uses(&mut self, ty: &CType) {
        records(ty, Named::Held, &mut |record, named| match named {
            Named::Held => {
                self.needs.insert(record);
            }
            Named::Pointed => {}
            Named::Passed => {
                self.names.insert(record);
            }
        });
    }

    /// The record it defines, not only names.
    fn defines(&self) -> Option<&str> {
        let record = self.declares(Declared::Record)?;
        self.text.contains('{').then_some(record)
    }

    fn declares(&self, kind: Declared) -> Option<&str> {
        self.library
            .as_ref()
            .filter(|(known, ..)| *known == kind)
            .map(|(_, name, _)| name.as_str())
    }
}

/// How a type names a record.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Named {
    /// It holds one, so the record has to be defined.
    Held,
    Pointed,
    /// A function it points to takes or returns one.
    Passed,
}

fn records(ty: &CType, named: Named, visit: &mut dyn FnMut(&str, Named)) {
    match ty {
        CType::Pointer(_) if ty.library_name().is_some() => {}
        CType::Pointer(target) => {
            let named = if named == Named::Held {
                Named::Pointed
            } else {
                named
            };
            records(target, named, visit);
        }
        CType::Array(element) => records(element, named, visit),
        CType::Function { params, ret, .. } => {
            for ty in params.iter().chain([ret.as_ref()]) {
                records(ty, Named::Passed, visit);
            }
        }
        CType::Named(_) => {
            if let Some(record) = ty.record() {
                visit(record, named);
            }
        }
        CType::Void | CType::Int { .. } => {}
    }
}

/// The records a value of type `ty` holds.
pub(in crate::render) fn held(ty: &CType) -> BTreeSet<String> {
    let mut held = BTreeSet::new();
    records(ty, Named::Held, &mut |record, named| {
        if named == Named::Held {
            held.insert(record.to_owned());
        }
    });
    held
}

/// A definition by its group and text, the order they are printed in where none needs
/// another.
#[derive(Clone, Debug)]
struct Known(Arc<Definition>);

impl Ord for Known {
    fn cmp(&self, other: &Self) -> Ordering {
        let (own, other) = (&self.0, &other.0);
        if Arc::ptr_eq(own, other) {
            return Ordering::Equal;
        }
        (own.group.cmp(&other.group)).then_with(|| own.text.cmp(&other.text))
    }
}

impl PartialOrd for Known {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl PartialEq for Known {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}

impl Eq for Known {}

/// The definitions of a program, each once, in an order C takes.
#[derive(Clone, Debug, Default)]
pub(in crate::render) struct Definitions {
    known: BTreeSet<Known>,
    /// The records the parameters of the functions themselves name.
    named: Names,
}

/// The definitions of records, by what they define.
pub(in crate::render) struct Records(FxHashMap<String, Vec<Arc<Definition>>>);

impl FromIterator<Definition> for Definitions {
    fn from_iter<T: IntoIterator<Item = Definition>>(definitions: T) -> Self {
        let mut all = Self::default();
        all.extend(definitions);
        all
    }
}

impl Extend<Definition> for Definitions {
    fn extend<T: IntoIterator<Item = Definition>>(&mut self, definitions: T) {
        for definition in definitions {
            self.add(definition);
        }
    }
}

impl Definitions {
    pub(in crate::render) fn add(&mut self, definition: Definition) {
        self.insert(Arc::new(definition));
    }

    pub(in crate::render) fn insert(&mut self, definition: Arc<Definition>) {
        let definition = Known(definition);
        match self.known.get(&definition) {
            None => {
                self.known.insert(definition);
            }
            Some(known) if definition.0.noreturn && !known.0.noreturn => {
                let mut known = Arc::clone(&known.0);
                Arc::make_mut(&mut known).noreturn = true;
                self.known.replace(Known(known));
            }
            Some(_) => {}
        }
    }

    fn all(&self) -> impl Iterator<Item = &Arc<Definition>> {
        self.known.iter().map(|known| &known.0)
    }

    /// Keeps those that `common` has as well only once in memory, and adds the others to it.
    pub(in crate::render) fn share(&mut self, common: &mut Self) {
        self.known = std::mem::take(&mut self.known)
            .into_iter()
            .map(|own| match common.known.get(&own) {
                Some(known) if known.0 == own.0 => known.clone(),
                Some(_) => own,
                None => {
                    common.known.insert(own.clone());
                    own
                }
            })
            .collect();
    }

    /// Whether what one of them prints passes `test`.
    pub(in crate::render) fn any_text(&self, test: impl Fn(&str) -> bool) -> bool {
        self.all()
            .any(|known| test(&known.text) || known.unspecified.as_deref().is_some_and(&test))
    }

    pub(in crate::render) fn texts(&self) -> String {
        let mut texts = String::new();
        for definition in self.all() {
            texts.push_str(&definition.printed());
            texts.push('\n');
        }
        texts
    }

    pub(in crate::render) fn join(&mut self, other: &Self) {
        for definition in other.all() {
            self.insert(Arc::clone(definition));
        }
        for record in other.named.iter() {
            self.named.insert(record);
        }
    }

    /// Whether one defines `struct tag` or `union tag`.
    pub(in crate::render) fn defines(&self, tag: &str) -> bool {
        self.all().any(|definition| {
            definition
                .defines()
                .and_then(|record| record.split_once(' '))
                .is_some_and(|(_, name)| name == tag)
        })
    }

    /// Declares each function of `prototypes` that a caller declares as its definition
    /// does. One that a caller knows not to return is declared so.
    pub(in crate::render) fn declare_as(&mut self, prototypes: &super::Prototypes) {
        let mut called = Vec::new();
        self.known.retain(|Known(definition)| {
            let own = definition
                .declares(Declared::Function)
                .and_then(|name| prototypes.get(name));
            called.extend(own.map(|own| {
                let mut declared = Arc::clone(&own.definition);
                if definition.noreturn && !declared.noreturn {
                    Arc::make_mut(&mut declared).noreturn = true;
                }
                declared
            }));
            own.is_none()
        });
        for definition in called {
            self.insert(definition);
        }
    }

    /// The functions it declares, and whether by a known prototype.
    pub(in crate::render) fn called(&self) -> impl Iterator<Item = (&str, bool)> {
        self.all().filter_map(|definition| {
            let known = matches!(definition.library, Some((_, _, true)));
            Some((definition.declares(Declared::Function)?, known))
        })
    }

    /// Adds from `all` the records that those here hold by value and lack.
    pub(in crate::render) fn complete(&mut self, all: &Records) {
        let mut missing: Vec<String> = self
            .all()
            .flat_map(|definition| definition.needs.iter())
            .map(str::to_owned)
            .collect();
        let mut known: BTreeSet<String> = self
            .all()
            .filter_map(|definition| Some(definition.defines()?.to_owned()))
            .collect();
        while let Some(record) = missing.pop() {
            if !known.insert(record.clone()) {
                continue;
            }
            for definition in all.0.get(&record).into_iter().flatten() {
                missing.extend(definition.needs.iter().map(str::to_owned));
                self.insert(Arc::clone(definition));
            }
        }
    }

    pub(in crate::render) fn records(&self) -> Records {
        let mut records: FxHashMap<String, Vec<Arc<Definition>>> = FxHashMap::default();
        for definition in self.all() {
            if let Some(record) = definition.defines() {
                let same = records.entry(record.to_owned()).or_default();
                same.push(Arc::clone(definition));
            }
        }
        Records(records)
    }

    /// How it declares each function.
    pub(in crate::render) fn signatures(&self) -> FxHashMap<&str, &Signature> {
        self.all()
            .filter_map(|definition| {
                let name = definition.declares(Declared::Function)?;
                Some((name, definition.signature.as_ref()?))
            })
            .collect()
    }

    /// One declaration of each function of no known definition that its callers declare
    /// differently: the library's own, or the one that returns the most, of which each
    /// caller takes the part it reads. A caller that reads a value returned elsewhere, as a
    /// float is apart from the integers, calls it through a pointer.
    pub(in crate::render) fn reconciled(
        &self,
        defined: &super::Prototypes,
    ) -> Vec<(Arc<str>, Arc<super::Prototype>)> {
        let mut declared: BTreeMap<&str, Vec<(&Definition, &CType)>> = BTreeMap::new();
        for definition in self.all() {
            if let (Some(name), Some(Signature { ret, .. })) = (
                definition.declares(Declared::Function),
                &definition.signature,
            ) && !defined.contains_key(name)
            {
                declared.entry(name).or_default().push((definition, ret));
            }
        }
        declared
            .into_iter()
            .filter(|(_, declared)| declared.len() > 1)
            .filter_map(|(name, declared)| {
                let (definition, ret) = declared.into_iter().max_by_key(|(definition, ret)| {
                    let typed = matches!(definition.library, Some((_, _, true)));
                    let (kind, bits) = match returned(ret) {
                        Returned::Nowhere => (0, 0),
                        Returned::Integer => (1, ret.integer().map_or(64, |(bits, _)| bits)),
                        Returned::Float(Precision::Single) => (2, 32),
                        Returned::Float(Precision::Double) => (2, 64),
                        Returned::Other(_) => (3, 0),
                    };
                    (typed, kind, bits)
                })?;
                Some((
                    name.into(),
                    Arc::new(super::Prototype {
                        definition: Arc::new(definition.clone()),
                        params: Vec::new(),
                        takes: None,
                        ret: ret.clone(),
                    }),
                ))
            })
            .collect()
    }

    /// Notes `types` as those of a function's parameters.
    pub(in crate::render) fn name<'a>(&mut self, types: impl IntoIterator<Item = &'a CType>) {
        for ty in types {
            records(ty, Named::Held, &mut |record, _| {
                self.named.insert(record);
            });
        }
    }

    /// The headers included so far.
    pub(in crate::render) fn headers(&self) -> impl Iterator<Item = &str> {
        self.all()
            .filter_map(|definition| definition.header.as_deref())
    }

    /// Leaves out what the included headers declare themselves, and declares each record
    /// that the parameters of a function would be the first to name.
    fn settled(mut self, platform: Platform) -> Self {
        let mut included: Vec<String> = self.headers().map(str::to_owned).collect();
        loop {
            let mut added = Vec::new();
            self.known.retain(|Known(definition)| {
                let Some((kind, name, typed)) = &definition.library else {
                    return true;
                };
                let names = || included.iter().map(String::as_str);
                let declared = if *typed {
                    headers::declared_on_both(platform, *kind, name, names())
                } else {
                    headers::declared(platform, *kind, name, names())
                };
                if declared
                    && let Some(header) = headers::needed(platform, *kind, name, names())
                    && !added.contains(&header)
                {
                    added.push(header);
                }
                !declared
            });
            if added.is_empty() {
                break;
            }
            for header in added {
                included.push(header.to_owned());
                self.add(Definition::include(header));
            }
        }
        let known: FxHashSet<&str> = self
            .all()
            .filter_map(|definition| definition.declares(Declared::Record))
            .collect();
        // The functions come after every record, but a record may come before one it names.
        let missing: BTreeSet<String> = self
            .all()
            .flat_map(|definition| {
                let after = definition.group == Group::Other;
                definition.names.iter().map(move |record| (record, after))
            })
            .chain(self.named.iter().map(|record| (record, true)))
            .filter(|(record, after)| {
                !(*after && known.contains(record))
                    && !headers::declared_on_both(
                        platform,
                        Declared::Record,
                        record,
                        included.iter().map(String::as_str),
                    )
            })
            .map(|(record, _)| record.to_owned())
            .collect();
        for record in missing {
            self.add(Definition::forward(&record));
        }
        self
    }

    /// The definitions on `platform`, a record after those it holds by value.
    pub(in crate::render) fn print(self, platform: Platform) -> String {
        let settled = self.settled(platform);
        let definitions: Vec<&Definition> = settled.all().map(Arc::as_ref).collect();
        let mut records: FxHashMap<&str, Vec<usize>> = FxHashMap::default();
        for (at, definition) in definitions.iter().enumerate() {
            if let Some(record) = definition.defines() {
                records.entry(record).or_default().push(at);
            }
        }
        let mut waits = vec![0usize; definitions.len()];
        let mut dependents = vec![Vec::new(); definitions.len()];
        for (at, definition) in definitions.iter().enumerate() {
            for &record in definition
                .needs
                .iter()
                .filter_map(|record| records.get(record))
                .flatten()
            {
                waits[at] += 1;
                dependents[record].push(at);
            }
        }
        let mut ready: BTreeSet<usize> = (0..definitions.len())
            .filter(|at| waits[*at] == 0)
            .collect();
        let mut left: BTreeSet<usize> = (0..definitions.len()).collect();
        let size = definitions.iter().map(|known| known.text.len() + 2).sum();
        let mut output = String::with_capacity(size);
        let mut previous = None;
        // Records that hold each other have no order.
        while let Some(at) = ready.pop_first().or_else(|| left.first().copied()) {
            left.remove(&at);
            let definition = definitions[at];
            let group = match definition.group {
                Group::Forward => Group::Record,
                group => group,
            };
            if previous.is_some_and(|previous| previous != group || group == Group::Project) {
                output.push('\n');
            }
            let another = definition
                .declares(Declared::Function)
                .filter(|name| headers::means_another(platform, name, settled.headers()));
            output.push_str(&match another {
                Some(name) => definition.printed_as_alias(name),
                None => definition.printed(),
            });
            output.push('\n');
            previous = Some(group);
            for &dependent in &dependents[at] {
                waits[dependent] -= 1;
                if waits[dependent] == 0 && left.contains(&dependent) {
                    ready.insert(dependent);
                }
            }
        }
        output
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn printed(definitions: impl IntoIterator<Item = Definition>, platform: Platform) -> String {
        definitions
            .into_iter()
            .collect::<Definitions>()
            .print(platform)
    }

    fn named(name: &str) -> CType {
        CType::Named(name.to_owned())
    }

    #[test]
    fn the_quad_type_precedes_the_records_that_hold_one() {
        let record = Definition::record("struct s", "struct s { _Float128 x; };", []);
        let text = printed([record, Definition::quad()], Platform::Linux);
        assert!(
            text.starts_with("#if !defined(__FLT128_MANT_DIG__)"),
            "{text}"
        );
        assert!(
            text.ends_with("#endif\n\nstruct s { _Float128 x; };\n"),
            "{text}"
        );
    }

    #[test]
    fn a_record_follows_those_it_holds_and_precedes_the_functions() {
        let inner = named("struct z_inner");
        let outer = Definition::record("struct outer", "struct outer { struct z_inner a; };", [])
            .holding([&inner]);
        let callee = Definition::function("take", "void take(struct outer);", None, [&inner]);
        let inner = Definition::record("struct z_inner", "struct z_inner { int x; };", []);
        assert_eq!(
            printed([callee, outer, inner], Platform::Linux),
            "struct z_inner { int x; };\nstruct outer { struct z_inner a; };\n\nvoid take(struct outer);\n"
        );
    }

    #[test]
    fn records_that_hold_each_other_are_printed() {
        let record = |name: &str, held: &str| {
            let text = format!("{name} {{ {held} a; }};");
            Definition::record(name, text, [held.to_owned()])
        };
        let records = [
            record("struct a", "struct b"),
            record("struct b", "struct a"),
            record("struct c", "struct a"),
        ];
        let code = printed(records, Platform::Linux);
        for name in ["struct a {", "struct b {", "struct c {"] {
            assert_eq!(code.matches(name).count(), 1, "{code}");
        }
    }

    #[test]
    fn a_record_only_a_parameter_names_is_declared_first() {
        let pointer = CType::pointer_to(named("const struct unknown"));
        let callee = Definition::function("f", "void f(const struct unknown *);", None, [&pointer]);
        assert_eq!(
            printed([callee], Platform::Linux),
            "struct unknown;\n\nvoid f(const struct unknown *);\n"
        );
    }

    #[test]
    fn a_pointer_that_differs_between_libraries_has_the_name_all_give_it() {
        let thread = CType::pointer_to(named("struct _opaque_pthread_t"));
        assert_eq!(thread.declaration("t"), "pthread_t t");
        let threads = CType::pointer_to(thread.clone());
        assert_eq!(threads.to_string(), "pthread_t *");
        assert_eq!(threads.declaration("t"), "pthread_t *t");
        let callee = Definition::function("f", "void f(pthread_t);", None, [&thread]);
        assert_eq!(printed([callee], Platform::MacOs), "void f(pthread_t);\n");
    }

    #[test]
    fn a_record_named_by_a_member_before_its_definition_is_declared_first() {
        let callback = CType::pointer_to(CType::Function {
            params: vec![CType::pointer_to(named("struct later"))],
            ret: Box::new(CType::Void),
            variadic: false,
            convention: vlk_types::types::Convention::SysV,
        });
        let first = Definition::record("struct a", "struct a { void (*f)(struct later *); };", [])
            .holding([&callback]);
        let later = Definition::record("struct later", "struct later { int x; };", []);
        let code = printed([first, later], Platform::Linux);
        assert!(code.starts_with("struct later;\n"), "{code}");
    }

    #[test]
    fn declarations_an_included_header_makes_give_way_to_it() {
        let stat = || Definition::record("struct stat", "struct stat { uint64_t st_dev; };", []);
        let execl = || Definition::function("execl", "uint64_t execl();", None, []);
        let alone = printed([stat(), execl()], Platform::Linux);
        assert!(alone.contains("struct stat {"), "{alone}");
        assert!(alone.contains("execl"), "{alone}");
        let headers = ["sys/stat.h", "unistd.h"].map(Definition::include);
        let included = printed(
            headers.into_iter().chain([stat(), execl()]),
            Platform::Linux,
        );
        assert_eq!(included, "#include <sys/stat.h>\n#include <unistd.h>\n");
        // <fcntl.h> defines it on Linux only; <sys/stat.h> does on either.
        let linux = printed([Definition::include("fcntl.h"), stat()], Platform::Linux);
        assert_eq!(linux, "#include <fcntl.h>\n#include <sys/stat.h>\n");
        let time = Definition::record("struct timeval", "struct timeval { long tv_sec; };", []);
        for platform in [Platform::Linux, Platform::MacOs] {
            let code = printed([Definition::include("stdlib.h"), time.clone()], platform);
            assert_eq!(code, "#include <stdlib.h>\n");
        }
    }

    #[test]
    fn a_function_declared_differently_by_its_callers_is_declared_once() {
        let double = named("double");
        let function = |text: &str, ret: &CType| Definition::function("f", text, Some(ret), []);
        let unused = function("void f();", &CType::Void);
        let half = function("uint32_t f();", &CType::U32);
        let whole = function("uint64_t f();", &CType::U64);
        let library = function("int (f)(void);", &CType::I32).typed();
        let float = function("double f();", &double);
        for (declared, chosen) in [
            (vec![&unused, &half], Some("uint32_t f();")),
            (vec![&unused, &half, &whole], Some("uint64_t f();")),
            (vec![&whole, &library], Some("int (f)(void);")),
            (vec![&whole, &float], Some("double f();")),
            (vec![&whole], None),
        ] {
            let definitions: Definitions = declared.into_iter().cloned().collect();
            let reconciled = definitions.reconciled(&FxHashMap::default());
            let texts: Vec<_> = reconciled
                .iter()
                .map(|(_, prototype)| prototype.definition.text())
                .collect();
            assert_eq!(texts, chosen.as_slice());
        }
    }

    #[test]
    fn a_function_known_not_to_return_is_declared_so_once() {
        let declared = |text: &str| Definition::function("stop", text, Some(&CType::Void), []);
        let caller: Definitions = [declared("void stop();").noreturn(true)]
            .into_iter()
            .collect();
        assert_eq!(
            caller.clone().print(Platform::Linux),
            "_Noreturn void stop();\n"
        );
        let own = super::super::Prototype::new("void stop(int code)", &CType::Void, [&CType::I32]);
        let prototypes: super::super::Prototypes =
            [("stop".into(), own.into())].into_iter().collect();
        let mut program = Definitions::default();
        program.join(&[declared("void stop();")].into_iter().collect());
        program.join(&caller);
        program.declare_as(&prototypes);
        assert_eq!(
            program.print(Platform::Linux),
            "_Noreturn void stop(int code);\n"
        );
        let import = declared("void stop(int);")
            .unspecified("void stop();".into())
            .noreturn(true);
        assert_eq!(
            printed([import], Platform::Linux),
            "#if defined(__x86_64__) && !defined(_WIN32)\n_Noreturn void stop();\n#else\n_Noreturn void stop(int);\n#endif\n"
        );
    }

    #[test]
    fn a_function_whose_name_a_header_gives_to_another_is_declared_by_an_alias() {
        let base = || {
            let text = "char *(basename)(char *);";
            Definition::function("basename", text, None, []).typed()
        };
        let plain = [Definition::include("string.h"), base()];
        let plain = printed(plain, Platform::Linux);
        assert_eq!(plain, "#include <string.h>\n\nchar *(basename)(char *);\n");
        let given = [Definition::include("libgen.h"), base()];
        assert_eq!(
            printed(given, Platform::Linux),
            "#include <libgen.h>\n\nchar *(vlk_basename)(char *) __asm__(\"basename\");\n\
             #undef basename\n#define basename vlk_basename\n"
        );
    }

    #[test]
    fn a_declaration_from_the_signature_data_stays_where_one_system_lacks_it() {
        let name = "__ctype_get_mb_cur_max";
        let typed = Definition::function(name, format!("size_t ({name})(void);"), None, []).typed();
        let kept = printed([Definition::include("stdlib.h"), typed], Platform::Linux);
        assert!(kept.contains(name), "{kept}");
    }
}
