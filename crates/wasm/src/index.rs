//! What the page shows of a program before any C is there, in the shapes `web/engine.js`
//! reads.

use std::collections::{BTreeMap, HashMap};

use serde_json::{Value, json};
use vlk::loader::language::Language;
use vlk::loader::names::{NameParts, parts};
use vlk::loader::origin::Origin;
use vlk::loader::{Function, Image};
use vlk::service::Binary;
use vlk::target::{Format, Isa};

/// The characters of a text that the list shows.
const LONGEST: usize = 1000;
const LARGEST: usize = 10;
/// The names shown of what is taken from a library.
const NAMES: usize = 6;

pub(crate) fn hex(address: u64) -> String {
    format!("{address:#x}")
}

/// The name of a symbol that has no C++ or Rust scheme is that of C, which has no underscore
/// that a Mach-O file puts before it.
pub(crate) fn split(image: &Image, name: &str, language: Option<Language>) -> NameParts {
    let mut parts = parts(name, language);
    if image.format == Format::MachO && parts.scope.is_empty() && parts.rest.is_empty() {
        parts.own = parts.own.strip_prefix('_').unwrap_or(&parts.own).to_owned();
    }
    parts
}

pub(crate) fn joined(parts: &NameParts) -> String {
    if parts.scope.is_empty() {
        parts.own.clone()
    } else {
        format!("{}::{}", parts.scope, parts.own)
    }
}

struct Listed {
    address: u64,
    parts: NameParts,
    size: u64,
    group: Origin,
    users: usize,
}

pub(crate) fn of(binary: &Binary) -> Value {
    let image = binary.image();
    let users = binary.users();
    let count = |address| users.of(address).len();
    let origins = image.origins();
    let functions = binary.functions();
    let start = start(image, &functions, &origins);
    let mut functions: Vec<Listed> = functions
        .into_iter()
        .filter(|function| !function.is_import_stub() && image.has_code(function.addr))
        .map(|function| {
            let address = function.addr;
            let name = function.name.unwrap_or_else(|| format!("sub_{address:x}"));
            Listed {
                address,
                parts: split(image, &name, image.language_of(address)),
                size: function.size.unwrap_or(0),
                group: origins.get(&address).copied().unwrap_or(Origin::Own),
                users: count(address),
            }
        })
        .collect();
    functions.sort_by_cached_key(|function| {
        let NameParts { scope, own, .. } = &function.parts;
        (
            function.group,
            scope.starts_with(['(', '[']),
            scope.to_lowercase(),
            own.trim_start_matches(['_', '~']).to_lowercase(),
            function.address,
        )
    });
    let mut largest: Vec<&Listed> = functions
        .iter()
        .filter(|function| function.group == Origin::Own)
        .collect();
    largest.sort_by_key(|function| std::cmp::Reverse(function.size));
    let exports = functions
        .iter()
        .filter(|function| image.exports.contains(&function.address));

    let mut texts: Vec<_> = users.texts.iter().collect();
    texts.sort_by_key(|text| users.of(text.address).is_empty());
    let texts = texts.into_iter().map(|text| {
        let shown: String = text.text.chars().take(LONGEST).collect();
        let users = users.of(text.address);
        let first = users.first().map(|(user, _)| hex(*user));
        json!([
            json!(shown).to_string(),
            hex(text.address),
            users.len(),
            first
        ])
    });

    let mut imports: Vec<_> = users
        .imports
        .iter()
        .map(|import| {
            let library = import.library.as_deref().unwrap_or_default();
            let language = image.language_of(import.address);
            let parts = split(image, &import.name, language);
            (library, parts, import.address, count(import.address))
        })
        .collect();
    imports.sort_by_cached_key(|(library, parts, ..)| {
        let own = parts.own.trim_start_matches('_').to_lowercase();
        (library.to_lowercase(), parts.scope.clone(), own)
    });
    json!({
        "name": binary.path(),
        "format": format(image),
        "start": start.map(hex),
        "functions": functions.iter().map(|function| {
            let NameParts { scope, own, rest } = &function.parts;
            let Listed { address, size, group, users, .. } = function;
            json!([hex(*address), scope, own, rest, size, *group as u8, users])
        }).collect::<Value>(),
        "texts": texts.collect::<Value>(),
        "libraries": libraries(&imports),
        "imports": imports.iter().map(|(library, parts, address, users)| {
            json!([parts.scope, parts.own, library, hex(*address), users])
        }).collect::<Value>(),
        "exports": exports.map(|function| hex(function.address)).collect::<Value>(),
        "largest": largest.iter().take(LARGEST).map(|it| hex(it.address)).collect::<Value>(),
        "globals": globals(image),
    })
}

/// The data that the file names.
fn globals(image: &Image) -> Value {
    let named = image.data_symbols.iter().map(|(address, name)| {
        let parts = split(image, &vlk::loader::demangle_name(name), None);
        json!([hex(*address), parts.scope, parts.own])
    });
    named.collect()
}

/// Each library with how many names are taken from it and those most used.
fn libraries(imports: &[(&str, NameParts, u64, usize)]) -> Value {
    let mut libraries: BTreeMap<&str, Vec<_>> = BTreeMap::new();
    for (library, parts, _, users) in imports {
        libraries.entry(library).or_default().push((parts, users));
    }
    let mut libraries: Vec<_> = libraries.into_iter().collect();
    libraries.sort_by_key(|(_, names)| std::cmp::Reverse(names.len()));
    let shown = |(library, mut names): (&str, Vec<(&NameParts, &usize)>)| {
        names.sort_by_key(|(_, users)| std::cmp::Reverse(*users));
        let first: Vec<String> = names
            .iter()
            .take(NAMES)
            .map(|(parts, _)| joined(parts))
            .collect();
        json!([library, names.len(), first])
    };
    libraries.into_iter().map(shown).collect()
}

fn format(image: &Image) -> String {
    let format = match image.format {
        Format::Wasm => return "WebAssembly".to_owned(),
        Format::Elf => "ELF",
        Format::Pe => "PE",
        Format::Coff => "COFF",
        Format::MachO => "Mach-O",
        Format::Other | Format::Raw => "Code",
    };
    let isa = match image.isa {
        Isa::AArch64 => "arm64".to_owned(),
        isa => isa.to_string(),
    };
    format!("{format} {isa}")
}

/// Where the program's own code begins, or else where the system starts the file.
fn start(image: &Image, functions: &[Function], origins: &BTreeMap<u64, Origin>) -> Option<u64> {
    let mut named: HashMap<&str, u64> = HashMap::new();
    let mut of_crate = None;
    for function in functions
        .iter()
        .filter(|function| !function.is_import_stub())
    {
        let Some(name) = function.name.as_deref() else {
            continue;
        };
        named.entry(name).or_insert(function.addr);
        if image.language_of(function.addr) == Some(Language::Rust)
            && name.contains("::main")
            && origins.get(&function.addr) == Some(&Origin::Own)
        {
            let parts = parts(name, Some(Language::Rust));
            if parts.own == "main" && !parts.scope.contains("::") {
                of_crate = Some(function.addr);
            }
        }
    }
    let names = ["main.main", "main", "_main", "wmain", "WinMain", "wWinMain"];
    let main = names.iter().find_map(|name| named.get(name).copied());
    of_crate.or(main).or(image.entry)
}

/// The instructions of the function at `address`, each with its operation, its operands and
/// what they name.
pub(crate) fn assembly(binary: &Binary, address: u64) -> vlk::error::Result<Value> {
    let image = binary.image();
    let own = image.functions.get(&image.code_address(address));
    let lines = binary.disasm(address, usize::MAX)?.into_iter().map(|line| {
        let text = line.instruction.as_str();
        let (operation, operands) = text.split_once([' ', '\t']).unwrap_or((text, ""));
        let comment = line.comment.map(|comment| named(image, own, comment));
        json!([hex(line.addr), operation, operands.trim(), comment])
    });
    Ok(lines.collect())
}

/// `comment` with a place in the function `own` by its address, and any other name short.
fn named(image: &Image, own: Option<&Function>, comment: String) -> String {
    let offset = own.and_then(|own| {
        let offset = comment
            .strip_prefix(own.name.as_deref()?)?
            .strip_prefix("+0x")?;
        Some(own.addr + u64::from_str_radix(offset, 16).ok()?)
    });
    match offset {
        Some(address) => format!("to {address:x}"),
        None if comment.starts_with('"') => comment,
        None => {
            let language = own.and_then(|own| image.language_of(own.addr));
            joined(&split(image, &comment, language))
        }
    }
}
