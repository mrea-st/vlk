use rustc_hash::FxHashMap;
use std::collections::BTreeSet;
use vlk_prototypes::prototypes::headers;

mod calls;
mod structures;

const START: &str = "/* vlk prelude */\n";
const END: &str = "/* end vlk prelude */\n";
const PROJECT: &str = "/* vlk project declarations */\n";
/// Marks a prelude whose declarations give way to the macOS headers'.
const MACOS: &str = "/* vlk prelude for the macOS headers */";

#[derive(Default)]
pub struct Prelude {
    definitions: BTreeSet<String>,
    structures: structures::StructureTagNames,
    platform: headers::Platform,
}

/// The line that marks a prelude for `platform`'s headers, as its own
/// definition.
pub(super) fn platform_mark(platform: headers::Platform) -> String {
    match platform {
        headers::Platform::Linux => String::new(),
        headers::Platform::MacOs => format!("{MACOS}\n\n"),
    }
}

impl Prelude {
    /// Remove marked support sections, retaining their unique definitions.
    pub fn extract(&mut self, code: &str) -> String {
        self.extract_from(code)
    }

    /// The same; text passed as a `String` is freed as soon as it is read.
    fn extract_from(&mut self, code: impl AsRef<str>) -> String {
        let resolved = self.structures.resolve(code.as_ref());
        drop(code);
        let code = resolved.as_str();
        let mut rest = code;
        let mut body = String::with_capacity(code.len());
        while let Some((before, after)) = rest.split_once(START) {
            let Some((definitions, remaining)) = after.split_once(END) else {
                break;
            };
            body.push_str(before);
            for definition in definitions.split("\n\n") {
                let definition = definition.trim_matches('\n');
                if definition.starts_with(PROJECT) {
                    self.definitions.insert(definition.trim_end().to_owned());
                    continue;
                }
                let mut current = String::new();
                let mut conditional_depth = 0usize;
                for line in definition.lines() {
                    if line == MACOS {
                        self.platform = headers::Platform::MacOs;
                        continue;
                    }
                    if line.starts_with("#if") {
                        conditional_depth += 1;
                    } else if line.starts_with("#endif") {
                        conditional_depth = conditional_depth.saturating_sub(1);
                    }
                    current.push_str(line);
                    current.push('\n');
                    let declaration = line.split_once(" /*").map_or(line, |(text, _)| text);
                    if conditional_depth == 0
                        && !line.starts_with(char::is_whitespace)
                        && (declaration.ends_with(';')
                            || declaration.ends_with('}')
                            || line.starts_with("#include ")
                            || line.starts_with("#endif")
                            || line.starts_with("extern "))
                    {
                        self.definitions.insert(current.trim_end().to_owned());
                        current.clear();
                    }
                }
                if !current.trim().is_empty() {
                    self.definitions.insert(current.trim_end().to_owned());
                }
            }
            rest = remaining;
        }
        body.push_str(rest);
        body
    }

    fn bind_definitions(&mut self, body: &str) {
        fn declared(definition: &str) -> Option<&str> {
            if !definition.ends_with(';') || definition.starts_with('#') || definition.contains('{')
            {
                return None;
            }
            let Some((before, _)) = definition.split_once('(') else {
                return None;
            };
            before
                .rsplit(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                .next()
        }
        let mut prototypes = FxHashMap::<String, Vec<String>>::default();
        for definition in &self.definitions {
            if let Some(name) = declared(definition) {
                prototypes
                    .entry(name.to_owned())
                    .or_default()
                    .push(definition.clone());
            }
        }
        for line in body.lines() {
            if line.starts_with(char::is_whitespace) {
                continue;
            }
            let Some((signature, _)) = line.split_once(" {") else {
                continue;
            };
            if !signature.ends_with(')') {
                continue;
            }
            let Some(open) = signature.find('(') else {
                continue;
            };
            let before = &signature[..open];
            let name = before
                .rsplit(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                .next()
                .unwrap_or("");
            if name.is_empty() || name == "__attribute__" {
                continue;
            }
            let Some(replaced) = prototypes.remove(name) else {
                continue;
            };
            for definition in &replaced {
                self.definitions.remove(definition);
            }
            let words: Vec<_> = signature
                .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                .filter(|word| !word.is_empty())
                .collect();
            let mut records = BTreeSet::new();
            for pair in words.windows(2) {
                // The structures of several results are defined whole.
                if matches!(pair[0], "struct" | "union") && !pair[1].starts_with("vlk_results") {
                    records.insert(format!("{} {}; ", pair[0], pair[1]));
                }
            }
            let declaration = format!("{}{signature};", records.into_iter().collect::<String>());
            if let Some(name) = declared(&declaration) {
                prototypes
                    .entry(name.to_owned())
                    .or_default()
                    .push(declaration.clone());
            }
            self.definitions.insert(declaration);
        }
    }

    #[must_use]
    pub fn render(&self) -> String {
        if self.definitions.is_empty() {
            return String::new();
        }
        let mut included: Vec<&str> = self
            .definitions
            .iter()
            .filter_map(|definition| definition.strip_prefix("#include <")?.strip_suffix('>'))
            .collect();
        let known = included.len();
        let mut replaced = rustc_hash::FxHashSet::default();
        loop {
            let mut added = Vec::new();
            for definition in &self.definitions {
                if let Some((kind, name, typed)) = library_declaration(definition)
                    && !replaced.contains(definition)
                    && if typed {
                        headers::declared_on_both(
                            self.platform,
                            kind,
                            name,
                            included.iter().copied(),
                        )
                    } else {
                        headers::declared(self.platform, kind, name, included.iter().copied())
                    }
                {
                    replaced.insert(definition);
                    if let Some(header) =
                        headers::needed(self.platform, kind, name, included.iter().copied())
                        && !added.contains(&header)
                    {
                        added.push(header);
                    }
                }
            }
            if added.is_empty() {
                break;
            }
            included.extend(added);
        }
        let added: Vec<String> = included[known..]
            .iter()
            .map(|header| format!("#include <{header}>"))
            .collect();
        let mut definitions: Vec<_> = self
            .definitions
            .iter()
            .filter(|definition| !replaced.contains(definition))
            .chain(&added)
            .collect();
        definitions.sort_by_key(|definition| definition_order(definition));
        let mut dependencies = vec![0usize; definitions.len()];
        let mut dependents = vec![Vec::new(); definitions.len()];
        let mut records = rustc_hash::FxHashMap::default();
        let mut unusual = Vec::new();
        for (record, other) in definitions.iter().enumerate() {
            let Some((name, _)) = other.split_once(" {") else {
                continue;
            };
            let Some(tag) = name
                .strip_prefix("struct ")
                .or_else(|| name.strip_prefix("union "))
            else {
                continue;
            };
            if tag.is_empty() || tag.contains(' ') {
                unusual.push((record, format!("{name} ")));
            } else {
                records.entry(name).or_insert_with(Vec::new).push(record);
            }
        }
        for (index, definition) in definitions.iter().enumerate() {
            let mut found = rustc_hash::FxHashSet::default();
            for keyword in ["struct ", "union "] {
                for (at, _) in definition.match_indices(keyword) {
                    let tag_start = at + keyword.len();
                    let Some(end) = definition[tag_start..].find(' ') else {
                        continue;
                    };
                    let end = tag_start + end;
                    let Some(matching) = records.get(&definition[at..end]) else {
                        continue;
                    };
                    if !definition[end + 1..].trim_start().starts_with('*') {
                        for &record in matching {
                            if index != record {
                                found.insert(record);
                            }
                        }
                    }
                }
            }
            for (record, prefix) in &unusual {
                if index != *record
                    && definition.match_indices(prefix).any(|(at, _)| {
                        !definition[at + prefix.len()..]
                            .trim_start()
                            .starts_with('*')
                    })
                {
                    found.insert(*record);
                }
            }
            for record in found {
                dependencies[index] += 1;
                dependents[record].push(index);
            }
        }
        let mut ready: BTreeSet<usize> = dependencies
            .iter()
            .enumerate()
            .filter(|(_, count)| **count == 0)
            .map(|(index, _)| index)
            .collect();
        let mut ordered = Vec::new();
        while let Some(index) = ready.pop_first() {
            ordered.push(definitions[index].as_str());
            for dependent in &dependents[index] {
                dependencies[*dependent] -= 1;
                if dependencies[*dependent] == 0 {
                    ready.insert(*dependent);
                }
            }
        }
        for (index, definition) in definitions.iter().enumerate() {
            if dependencies[index] != 0 {
                ordered.push(definition);
            }
        }
        let mut output = START.to_owned();
        if self.platform == headers::Platform::MacOs {
            output.push_str(MACOS);
            output.push_str("\n\n");
        }
        let mut previous: Option<(u8, bool)> = None;
        for definition in ordered {
            let group = match definition_order(definition) {
                1 | 2 => 1,
                group => group,
            };
            if previous.is_some_and(|(previous, project)| {
                previous != group || project || definition.starts_with(PROJECT)
            }) {
                output.push('\n');
            }
            output.push_str(definition);
            output.push('\n');
            previous = Some((group, definition.starts_with(PROJECT)));
        }
        output.push_str(END);
        output
    }
}

/// The record `definition` defines or declares, or the function it declares, either
/// from the signature data as `int (name)(int);`, which it marks, or
/// without parameters. Where a header the code includes declares it, the
/// declaration gives way to that header's, which it could conflict with.
/// One from the signature data agrees with the platform's header, so it
/// gives way only to a header that declares it on both systems.
fn library_declaration(definition: &str) -> Option<(headers::Declared, &str, bool)> {
    let forward = definition
        .strip_suffix(';')
        .filter(|record| !record.contains(['(', '{', ';']));
    if let Some(record) = definition
        .split_once(" {")
        .map(|(record, _)| record)
        .or(forward)
        && (record.starts_with("struct ") || record.starts_with("union "))
    {
        return Some((headers::Declared::Record, record, false));
    }
    if !definition.contains(['{', '#'])
        && let Some((before, _)) = definition.trim_end().split_once(")(")
        && let Some((_, name)) = before.rsplit_once('(')
        && !name.is_empty()
        && name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
    {
        return Some((headers::Declared::Function, name, true));
    }
    let declaration = definition
        .lines()
        // The first branch of a declaration made for each calling convention.
        .nth(usize::from(definition.starts_with("#if ")))?
        .strip_suffix("();")
        .filter(|declaration| !declaration.contains(['{', '#']))?;
    let name = declaration
        .rsplit(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .next()?;
    Some((headers::Declared::Function, name, false))
}

fn definition_order(definition: &str) -> u8 {
    if definition.starts_with(PROJECT) || definition.starts_with("#include ") {
        0
    } else if [
        "struct go_string {",
        "struct go_slice {",
        "struct go_iface {",
    ]
    .iter()
    .any(|prefix| definition.starts_with(prefix))
        || ((definition.starts_with("struct ") || definition.starts_with("union "))
            && definition.ends_with(';')
            && !definition.contains(['{', '(']))
    {
        1
    } else if definition.starts_with("typedef ")
        || ((definition.starts_with("struct ") || definition.starts_with("union "))
            && (definition.contains(" {") || !definition.contains('(')))
    {
        2
    } else if (definition.starts_with("extern ")
        && (!definition.contains('(') || definition.contains("/* address:")))
        || (definition.starts_with("static const ") && definition.contains("/* address:"))
    {
        3
    } else {
        4
    }
}

pub(super) fn section(definitions: &str) -> String {
    if definitions.is_empty() {
        String::new()
    } else {
        format!("{START}{definitions}{END}")
    }
}

pub fn project_section(declarations: &str) -> String {
    section(&format!("{PROJECT}#include <stdint.h>\n{declarations}\n"))
}

/// Combine standalone outputs with their support definitions printed once.
#[must_use]
pub fn combine(code: &str) -> String {
    combine_from(code)
}

/// The same, freeing the outputs as soon as they are read.
#[must_use]
pub fn combine_owned(code: String) -> String {
    combine_from(code)
}

/// `support` and `code` after it, whose calls pass what its functions take.
pub(super) fn conform(support: &str, code: &str) -> String {
    calls::conform_after(support, code)
}

fn combine_from(code: impl AsRef<str>) -> String {
    // Each step's text is dropped once the next is made: the output of
    // every function of a large binary is combined in one piece.
    let named = structures::StructureTagNames::default().resolve(code.as_ref());
    drop(code);
    let resolved = super::globals::resolve(&named);
    drop(named);
    let mut prelude = Prelude::default();
    let body = prelude.extract_from(resolved);
    let body = repeated_definitions_removed(&body, &prelude.definitions);
    prelude.bind_definitions(&body);
    let mut support = prelude.render();
    let tags = undeclared_tags(&support, &body);
    if !tags.is_empty() {
        prelude.definitions.extend(tags);
        support = prelude.render();
    }
    calls::conform_after(&support, &body)
}

/// A declaration of each structure or union that the parameters of a
/// function are the first to name: a tag declared there means another type
/// in every other declaration.
fn undeclared_tags(support: &str, body: &str) -> BTreeSet<String> {
    fn tags(text: &str) -> impl Iterator<Item = String> + '_ {
        let mut words = text
            .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .filter(|word| !word.is_empty());
        std::iter::from_fn(move || {
            let kind = words.find(|word| matches!(*word, "struct" | "union"))?;
            Some(format!("{kind} {};", words.next()?))
        })
    }
    let mut declared = rustc_hash::FxHashSet::default();
    let mut found = BTreeSet::new();
    let support = support.lines().map(|line| (line, true));
    // What a script prints around the code is not code.
    let body = body.lines().map(|line| (line, line.contains(") {")));
    for (line, prototype) in support.chain(body) {
        if !line.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') {
            continue;
        }
        let line = without_attributes(line);
        let (before, parameters) = line.split_once('(').unwrap_or((&line, ""));
        let parameters = parameters.split('{').next().unwrap_or("");
        declared.extend(tags(before));
        if prototype {
            found.extend(tags(parameters).filter(|tag| !declared.contains(tag)));
        }
    }
    found
}

fn without_attributes(line: &str) -> std::borrow::Cow<'_, str> {
    const ATTRIBUTE: &str = "__attribute__";
    let mut rest = line;
    let mut kept = String::new();
    while let Some(start) = rest.find(ATTRIBUTE) {
        kept.push_str(&rest[..start]);
        rest = &rest[start + ATTRIBUTE.len()..];
        let mut depth = 0;
        let end = rest.find(|c| {
            depth += i32::from(c == '(') - i32::from(c == ')');
            depth == 0
        });
        rest = end.map_or("", |end| &rest[end + 1..]);
    }
    if kept.is_empty() && rest.len() == line.len() {
        return line.into();
    }
    kept.push_str(rest);
    kept.into()
}

/// The end of the definition of a packed structure.
pub(super) const PACKED_END: &str = "} __attribute__((packed));";

/// Whether `text` ends with the end of a structure's definition.
fn ends_definition(text: &str) -> bool {
    let text = text.trim_end();
    text.ends_with("};") || text.ends_with(PACKED_END)
}

/// The code without the second and later copies of a structure or union
/// that several functions define alike before themselves, or that a
/// caller's prelude already defines.
fn repeated_definitions_removed(body: &str, prelude: &BTreeSet<String>) -> String {
    let mut seen = rustc_hash::FxHashSet::default();
    let mut kept = String::with_capacity(body.len());
    let mut lines = body.split_inclusive('\n');
    while let Some(line) = lines.next() {
        let tag = line
            .strip_prefix("struct ")
            .or_else(|| line.strip_prefix("union "))
            .and_then(|rest| rest.split_once(" {"));
        let opens = tag.is_some_and(|(name, rest)| {
            !name.is_empty()
                && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                && (rest.trim_end().is_empty() || ends_definition(rest))
        });
        if !opens {
            kept.push_str(line);
            continue;
        }
        let mut definition = line.to_owned();
        while !ends_definition(&definition) {
            let Some(next) = lines.next() else { break };
            definition.push_str(next);
        }
        if !prelude.contains(definition.trim_end()) && seen.insert(definition.clone()) {
            kept.push_str(&definition);
        }
    }
    kept
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn declarations_an_included_header_makes_give_way_to_it() {
        let record = "struct stat {\n    uint64_t st_dev;\n};\n\nuint64_t execle();\n\nstruct stat; int (fstat)(int, struct stat *);\n\n#if defined(__x86_64__) && !defined(_WIN32)\nuint64_t execl();\n#else\nuint64_t execl(int64_t);\n#endif\n";
        let code = section(&format!("#include <stdint.h>\n\n{record}"));
        let alone = combine(&format!("{code}int f(void) {{ return 0; }}\n"));
        assert!(alone.contains("struct stat {"), "{alone}");
        assert!(alone.contains("uint64_t execle();"), "{alone}");
        assert!(
            alone.contains("int (fstat)(int, struct stat *);"),
            "{alone}"
        );
        assert!(alone.contains("uint64_t execl(int64_t);"), "{alone}");
        let headers = section("#include <sys/stat.h>\n#include <unistd.h>\n");
        let included = combine(&format!("{code}{headers}int f(void) {{ return 0; }}\n"));
        assert!(!included.contains("struct stat {"), "{included}");
        assert!(!included.contains("execl"), "{included}");
        assert!(!included.contains("fstat"), "{included}");
        // <fcntl.h> defines it on Linux only; <sys/stat.h> does on either.
        let linux = section("#include <fcntl.h>\n");
        let linux = combine(&format!("{code}{linux}int f(void) {{ return 0; }}\n"));
        assert!(!linux.contains("struct stat {"), "{linux}");
        assert!(linux.contains("#include <sys/stat.h>"), "{linux}");
        // A declaration from the signature data agrees with the Linux
        // header's; it stays for systems whose header lacks it.
        let typed = section("#include <stdint.h>\n\nsize_t (__ctype_get_mb_cur_max)(void);\n");
        let stdlib = section("#include <stdlib.h>\n");
        let kept = combine(&format!("{typed}{stdlib}int f(void) {{ return 0; }}\n"));
        assert!(kept.contains("(__ctype_get_mb_cur_max)(void);"), "{kept}");
        // Only the declarations a header makes give way.
        let own = section("struct vlk_state {\n    uint64_t n;\n};\n\nuint64_t helper();\n");
        let kept = combine(&format!("{own}{headers}int f(void) {{ return 0; }}\n"));
        assert!(kept.contains("struct vlk_state {"), "{kept}");
        assert!(kept.contains("uint64_t helper();"), "{kept}");
    }

    #[test]
    fn a_prelude_for_macos_gives_way_to_the_macos_headers() {
        // <err.h> declares errc and <wchar.h> defines struct tm on macOS
        // only.
        let own = "uint64_t errc();\n\nstruct tm {\n    int tm_sec;\n};\n";
        let headers = section("#include <err.h>\n#include <wchar.h>\n");
        let code = |platform| {
            let own = section(&format!("{}{own}", platform_mark(platform)));
            combine(&format!("{own}{headers}int f(void) {{ return 0; }}\n"))
        };
        let linux = code(headers::Platform::Linux);
        assert!(linux.contains("uint64_t errc();"), "{linux}");
        assert!(linux.contains("struct tm {"), "{linux}");
        let macos = code(headers::Platform::MacOs);
        assert!(!macos.contains("errc"), "{macos}");
        assert!(!macos.contains("struct tm {"), "{macos}");
        // The mark stays, for the output to be combined again.
        let again = combine(&format!("{own}{macos}", own = section(own)));
        assert!(!again.contains("errc"), "{again}");
    }

    #[test]
    fn a_packed_structure_is_defined_once() {
        let packed = "struct p { char a; int b; } __attribute__((packed));\n";
        let code = format!(
            "{packed}int f(struct p *x) {{\n    return x->b;\n}}\n\
             {packed}struct q {{ int c; }};\nint g(struct p *x, struct q *y) {{\n    return y->c;\n}}\n"
        );
        let combined = combine(&code);
        assert_eq!(combined.matches("struct p {").count(), 1, "{combined}");
        assert_eq!(combined.matches("struct q {").count(), 1, "{combined}");
    }

    #[test]
    fn a_definition_several_functions_print_alike_is_kept_once() {
        let code = "struct v2 { float x; float y; };\nfloat f(struct v2 p) {\n    return p.x;\n}\nstruct v2 { float x; float y; };\nfloat g(struct v2 p) {\n    return p.y;\n}\nstruct w {\n    int a;\n};\nint h(struct w w) {\n    return w.a;\n}\nstruct w {\n    int a;\n};\n";
        let combined = combine(code);
        assert_eq!(combined.matches("struct v2 {").count(), 1, "{combined}");
        assert_eq!(combined.matches("struct w {").count(), 1, "{combined}");
        assert!(combined.contains("float g(struct v2 p)"), "{combined}");
        // A caller's prelude defines the structure its callee returns.
        let code = format!(
            "{}float g(void) {{\n    return f().x;\n}}\nstruct v2 {{ float x; float y; }};\nstruct v2 f(void) {{\n    struct v2 result = {{0}};\n    return result;\n}}\n",
            section("struct v2 { float x; float y; };\n\nstruct v2 f(void);\n")
        );
        let combined = combine(&code);
        assert_eq!(combined.matches("struct v2 {").count(), 1, "{combined}");
        assert!(combined.contains("struct v2 f(void) {"), "{combined}");
    }

    #[test]
    fn recovered_declarations_use_the_definition_prototype() {
        let code = format!(
            "{}uint32_t invoke(void) {{\n    return read_value(7);\n}}\nstruct item *read_value(uint64_t address) {{\n    return (void *)address;\n}}\n",
            section("uint64_t read_value();\n")
        );
        let combined = combine(&code);
        assert!(
            combined.contains("struct item *read_value(uint64_t address);"),
            "{combined}"
        );
        assert!(combined.contains("struct item *read_value(uint64_t address) {"));
        assert_eq!(combine(&combined), combined);
    }

    #[test]
    fn a_tag_the_parameters_name_first_is_declared_before_them() {
        let user = "void set(struct flags *f, union u *u) {\n    f = 0;\n}\n";
        let combined = combine(user);
        for tag in ["struct flags;", "union u;"] {
            assert!(
                combined.find(tag).unwrap() < combined.find("void set(").unwrap(),
                "{combined}"
            );
        }
        assert_eq!(combine(&combined), combined);
        // A header the prelude names may declare it.
        let file = format!(
            "{}int size(struct stat *s) {{\n    return 0;\n}}\n",
            section("#include <sys/stat.h>\n")
        );
        assert!(!combine(&file).contains("struct stat;"));
        // The header may come with another function printed alone before.
        let alone = combine("int mode(struct stat *s) {\n    return 0;\n}\n");
        assert!(alone.contains("struct stat;"));
        assert!(!combine(&format!("{alone}{file}")).contains("struct stat;\n"));
        // The definition the body gives after a prototype comes too late.
        let late = format!(
            "{}struct flags {{ int x; }};\n{user}",
            section("void get(struct flags *);\n")
        );
        assert!(combine(&late).contains("struct flags;\n"));
        for text in [
            "{\"type\":\"void (*)(struct flags *)\"}",
            "void get(struct flags *)\n",
        ] {
            assert_eq!(combine(text), text);
        }
        // One defined or named outside the parameters first needs none.
        for before in [
            "struct s { int x; };\n",
            "struct s *p;\n",
            "struct __attribute__((packed, aligned(4))) s { int x; };\n",
        ] {
            let code = format!("{before}void set(struct s *f) {{\n    f = 0;\n}}\n");
            assert!(!combine(&code).contains("struct s;"), "{code}");
        }
        let code =
            "int f(void) { struct __attribute__((packed)) s { int x; } s = {1}; return s.x; }\n";
        assert_eq!(combine(code), code);
    }

    #[test]
    fn fixed_declarations_keep_parameter_types() {
        for signature in ["int known(int value)", "int main(int argc, char **argv)"] {
            let code = format!(
                "{}{signature} {{\n    return 0;\n}}\n",
                section(&format!("{signature};\n"))
            );
            let combined = combine(&code);
            assert!(combined.contains(&format!("{signature};")), "{combined}");
        }
    }

    #[test]
    fn records_follow_the_records_they_contain() {
        for (name, definitions, order) in [
            (
                "a tag precedes a function pointer parameter naming it",
                "struct Z;\nstruct A { int (*Method)(struct Z *); };\n",
                &[("struct Z;", "struct A {")][..],
            ),
            (
                "a member type is found inside a longer word, and a pointer member needs no definition",
                "struct Z { int x; };\n\nstruct A { int xstruct Z value; };\n\nstruct B { struct Z *pointer; };\n",
                &[("struct Z {", "struct A {"), ("struct B {", "struct Z {")],
            ),
        ] {
            let output = combine(&section(definitions));
            for (first, second) in order {
                assert!(
                    output.find(first).unwrap() < output.find(second).unwrap(),
                    "{name}: {first} before {second}: {output}"
                );
            }
        }
    }

    #[test]
    fn conflicting_numbered_tags_are_renamed_with_their_uses() {
        let first = format!(
            "{}struct S1 *first(struct S1 *p) {{ return p; }}\n",
            section("struct S1 { int a; };\n\nunion S2 { int b; };\n")
        );
        let second = format!(
            "{}struct S1 *second(struct S1 *p) {{ int S1 = 0; puts(\"struct S1\"); /* struct S1 */ return p + S1; }}\n",
            section("struct S1 { long a; };\n")
        );
        let mut prelude = Prelude::default();
        let body = prelude.extract(&format!("{first}{second}{second}"));
        let combined = format!("{}{body}", prelude.render());
        assert!(combined.contains("struct S3 { long a; };"), "{combined}");
        assert!(combined.contains("union S2 { int b; };"), "{combined}");
        assert!(
            combined.contains("struct S3 *second(struct S3 *p)"),
            "{combined}"
        );
        assert!(
            combined.contains("int S1 = 0; puts(\"struct S1\"); /* struct S1 */ return p + S1;")
        );
        assert_eq!(combined.matches("struct S3 { long a; };").count(), 1);
        assert_eq!(combine(&combined), combined);
        assert!(
            prelude
                .extract(&second)
                .contains("struct S3 *second(struct S3 *p)")
        );
        let combined = combine(&format!("{first}{}", section("union S1 { char c; };\n")));
        assert!(combined.contains("union S1 { char c; };"), "{combined}");
        assert!(
            combined.contains("struct S3 *first(struct S3 *p)"),
            "{combined}"
        );
    }

    #[test]
    fn declarations_are_grouped_and_remain_deduplicated() {
        let definitions = "struct item {\n    int value;\n};\n\nextern int a;\n\nextern int b;\n\nint f(void);\n\nint g(void);\n";
        let output = combine(&section(definitions));
        assert_eq!(
            output,
            format!(
                "{START}struct item {{\n    int value;\n}};\n\nextern int a;\nextern int b;\n\nint f(void);\nint g(void);\n{END}"
            )
        );
        assert_eq!(combine(&format!("{output}{output}")), output);
    }

    #[test]
    fn grouped_multiline_definitions_keep_their_boundaries() {
        let first = section("#include <stdint.h>\n\nstruct first {\n    int n;\n};\n\n");
        let second = section(
            "#include <stdbool.h>\n\nstruct second {\n    struct first value;\n};\n\n#ifndef HELPER\n#define HELPER\nstatic inline int helper(void) { return 1; }\n#endif\n",
        );
        let combined = combine(&format!("{first}{second}"));
        assert_eq!(combine(&format!("{combined}{first}{second}")), combined);
        assert!(
            combined.find("struct first {").unwrap() < combined.find("struct second {").unwrap()
        );
        assert!(
            combined.find("#include <stdint.h>").unwrap()
                < combined.find("#ifndef HELPER").unwrap()
        );
    }

    #[test]
    fn shared_definitions_precede_all_bodies() {
        let first = format!("{}void f(void) {{}}\n", section("\n#include <cpuid.h>\n\n"));
        let second = format!(
            "{}int g(void) {{ return helper(); }}\n",
            section("#include <cpuid.h>\n\nstatic inline int helper(void) { return 1; }\n\n")
        );
        let combined = combine(&format!("{first}{second}"));
        assert_eq!(combined.matches("#include <cpuid.h>").count(), 1);
        assert_eq!(combined.matches(START).count(), 1);
        assert!(combined.find("static inline").unwrap() < combined.find("void f").unwrap());
        assert_eq!(combine(&combined), combined);
        let mut prelude = Prelude::default();
        assert_eq!(
            prelude.extract(&combined),
            "void f(void) {}\nint g(void) { return helper(); }\n"
        );
    }
}
