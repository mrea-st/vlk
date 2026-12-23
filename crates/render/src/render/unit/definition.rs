//! What stands before the functions so that their code compiles.

use std::collections::{BTreeMap, BTreeSet};

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_prototypes::prototypes::headers::{self, Declared, Platform};
use vlk_types::types::CType;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Group {
    Include,
    Project,
    /// Records named before they are defined, and those every program of a
    /// language shares.
    Forward,
    Record,
    Object,
    Other,
}

/// A definition or declaration, as printed, with what it declares.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Definition {
    text: String,
    group: Group,
    /// The header it includes.
    header: Option<String>,
    /// What a header may declare in its place, and whether it agrees with the
    /// platform's own header.
    library: Option<(Declared, String, bool)>,
    /// What a function returns, where that is known.
    ret: Option<CType>,
    /// The records it needs defined before it.
    needs: BTreeSet<String>,
    /// The records its parameters are the first to name otherwise: a tag declared
    /// there means another type in every other declaration.
    names: BTreeSet<String>,
}

impl Definition {
    fn of(group: Group, text: impl Into<String>) -> Self {
        Self {
            text: text.into(),
            group,
            header: None,
            library: None,
            ret: None,
            needs: BTreeSet::new(),
            names: BTreeSet::new(),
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

    /// `struct name;`
    pub(in crate::render) fn forward(record: &str) -> Self {
        Self {
            library: Some((Declared::Record, record.to_owned(), false)),
            ..Self::of(Group::Forward, format!("{record};"))
        }
    }

    /// The record `name`, `struct s`, which holds those of `contains` by value.
    pub(in crate::render) fn record(
        name: &str,
        text: impl Into<String>,
        contains: impl IntoIterator<Item = String>,
    ) -> Self {
        Self {
            library: Some((Declared::Record, name.to_owned(), false)),
            needs: contains.into_iter().filter(|held| held != name).collect(),
            ..Self::of(Group::Record, text)
        }
    }

    /// A record every program of a language shares, before the others.
    pub(in crate::render) fn shared_record(name: &str, text: impl Into<String>) -> Self {
        Self {
            group: Group::Forward,
            ..Self::record(name, text, [])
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
        if let Some(ret) = ret {
            function.uses(ret);
            function.ret = Some(ret.clone());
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

    pub(in crate::render) fn text(&self) -> &str {
        &self.text
    }

    /// The header that declares this function, with every record its type names, on both
    /// systems. Any other would keep the code from compiling on one of them.
    pub(in crate::render) fn portable_header(&self, platform: Platform) -> Option<&'static str> {
        let shared = |kind, name: &str| {
            headers::header(platform, kind, name).filter(|header| {
                headers::declared_on_both(platform, kind, name, [*header].into_iter())
            })
        };
        let header = shared(Declared::Function, self.declares(Declared::Function)?)?;
        let mut portable = self
            .names
            .iter()
            .all(|record| shared(Declared::Record, record).is_some());
        if let Some(ret) = &self.ret {
            records(ret, Named::Held, &mut |record, _| {
                portable &= shared(Declared::Record, record).is_some();
            });
        }
        portable.then_some(header)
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
                self.names.insert(record.to_owned());
            });
        }
        self
    }

    fn uses(&mut self, ty: &CType) {
        records(ty, Named::Held, &mut |record, named| match named {
            Named::Held => {
                self.needs.insert(record.to_owned());
            }
            Named::Pointed => {}
            Named::Passed => {
                self.names.insert(record.to_owned());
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

/// The definitions of a program, each once, in an order C takes.
#[derive(Clone, Debug, Default)]
pub(in crate::render) struct Definitions {
    /// By group and text, the order they are printed in where none needs another.
    known: BTreeMap<(Group, String), Definition>,
    /// The records the parameters of the functions themselves name.
    named: BTreeSet<String>,
}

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
        self.known
            .entry((definition.group, definition.text.clone()))
            .or_insert(definition);
    }

    pub(in crate::render) fn texts(&self) -> String {
        self.known
            .values()
            .flat_map(|definition| [definition.text.as_str(), "\n"])
            .collect()
    }

    pub(in crate::render) fn join(&mut self, other: &Self) {
        for (key, definition) in &other.known {
            if !self.known.contains_key(key) {
                self.known.insert(key.clone(), definition.clone());
            }
        }
        self.named.extend(other.named.iter().cloned());
    }

    /// Whether one defines `struct tag` or `union tag`.
    pub(in crate::render) fn defines(&self, tag: &str) -> bool {
        self.known.values().any(|definition| {
            definition
                .defines()
                .and_then(|record| record.split_once(' '))
                .is_some_and(|(_, name)| name == tag)
        })
    }

    /// Declares each function of `prototypes` that a caller declares as its definition
    /// does.
    pub(in crate::render) fn declare_as(
        &mut self,
        prototypes: &FxHashMap<&str, &super::Prototype>,
    ) {
        let mut called = Vec::new();
        self.known.retain(|_, definition| {
            let own = definition
                .declares(Declared::Function)
                .and_then(|name| prototypes.get(name));
            called.extend(own.map(|own| own.definition.clone()));
            own.is_none()
        });
        self.extend(called);
    }

    /// One declaration of each function of no known definition that its callers declare
    /// differently: the library's own, or the one that returns the most, of which each
    /// caller takes the part it reads. A float is returned apart from the integers, so
    /// declarations that disagree on that stay as they are.
    pub(in crate::render) fn reconciled(
        &self,
        defined: &FxHashMap<&str, &super::Prototype>,
    ) -> Vec<(String, super::Prototype)> {
        let mut declared: BTreeMap<&str, Vec<(&Definition, &CType)>> = BTreeMap::new();
        for definition in self.known.values() {
            if let (Some(name), Some(ret)) =
                (definition.declares(Declared::Function), &definition.ret)
                && !defined.contains_key(name)
            {
                declared.entry(name).or_default().push((definition, ret));
            }
        }
        declared
            .into_iter()
            .filter(|(_, declared)| declared.len() > 1)
            .filter_map(|(name, declared)| {
                let ranked: Option<Vec<_>> = declared
                    .iter()
                    .map(|(definition, ret)| {
                        let bits = match ret {
                            CType::Void => 0,
                            CType::Pointer(_) => 64,
                            ret => ret.integer()?.0,
                        };
                        let typed = matches!(definition.library, Some((_, _, true)));
                        Some(((typed, bits), *definition, *ret))
                    })
                    .collect();
                let (_, definition, ret) = ranked?.into_iter().max_by_key(|(rank, ..)| *rank)?;
                Some((
                    name.to_owned(),
                    super::Prototype {
                        definition: definition.clone(),
                        params: Vec::new(),
                        ret: ret.clone(),
                    },
                ))
            })
            .collect()
    }

    /// Notes `types` as those of a function's parameters.
    pub(in crate::render) fn name<'a>(&mut self, types: impl IntoIterator<Item = &'a CType>) {
        for ty in types {
            records(ty, Named::Held, &mut |record, _| {
                self.named.insert(record.to_owned());
            });
        }
    }

    /// The headers included so far.
    pub(in crate::render) fn headers(&self) -> impl Iterator<Item = &str> {
        self.known
            .values()
            .filter_map(|definition| definition.header.as_deref())
    }

    /// Leaves out what the included headers declare themselves, and declares each record
    /// that the parameters of a function would be the first to name.
    fn settled(mut self, platform: Platform) -> Self {
        let mut included: Vec<String> = self.headers().map(str::to_owned).collect();
        loop {
            let mut added = Vec::new();
            self.known.retain(|_, definition| {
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
            .known
            .values()
            .filter_map(|definition| definition.declares(Declared::Record))
            .collect();
        // The functions come after every record, but a record may come before one it names.
        let missing: BTreeSet<String> = self
            .known
            .values()
            .flat_map(|definition| {
                let after = definition.group == Group::Other;
                definition.names.iter().map(move |record| (record, after))
            })
            .chain(self.named.iter().map(|record| (record, true)))
            .filter(|(record, after)| {
                !(*after && known.contains(record.as_str()))
                    && !headers::declared(
                        platform,
                        Declared::Record,
                        record,
                        included.iter().map(String::as_str),
                    )
            })
            .map(|(record, _)| record.clone())
            .collect();
        for record in missing {
            self.add(Definition::forward(&record));
        }
        self
    }

    /// The definitions on `platform`, a record after those it holds by value.
    pub(in crate::render) fn print(self, platform: Platform) -> String {
        let settled = self.settled(platform);
        let definitions: Vec<&Definition> = settled.known.values().collect();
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
                .filter_map(|record| records.get(record.as_str()))
                .flatten()
            {
                waits[at] += 1;
                dependents[record].push(at);
            }
        }
        let mut ready: BTreeSet<usize> = (0..definitions.len())
            .filter(|at| waits[*at] == 0)
            .collect();
        let mut output = String::new();
        let mut previous = None;
        while let Some(at) = ready.pop_first() {
            let definition = definitions[at];
            let group = match definition.group {
                Group::Forward => Group::Record,
                group => group,
            };
            if previous.is_some_and(|previous| previous != group || group == Group::Project) {
                output.push('\n');
            }
            output.push_str(&definition.text);
            output.push('\n');
            previous = Some(group);
            for &dependent in &dependents[at] {
                waits[dependent] -= 1;
                if waits[dependent] == 0 {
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
    fn a_record_only_a_parameter_names_is_declared_first() {
        let pointer = CType::pointer_to(named("const struct unknown"));
        let callee = Definition::function("f", "void f(const struct unknown *);", None, [&pointer]);
        assert_eq!(
            printed([callee], Platform::Linux),
            "struct unknown;\n\nvoid f(const struct unknown *);\n"
        );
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
            (vec![&whole, &float], None),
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
    fn a_declaration_from_the_signature_data_stays_where_one_system_lacks_it() {
        let name = "__ctype_get_mb_cur_max";
        let typed = Definition::function(name, format!("size_t ({name})(void);"), None, []).typed();
        let kept = printed([Definition::include("stdlib.h"), typed], Platform::Linux);
        assert!(kept.contains(name), "{kept}");
    }
}
