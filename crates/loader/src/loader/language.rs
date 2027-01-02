use object::{Object, ObjectSymbol};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::loader::{Image, NameSource, dwarf, relocate, symbols};

/// Codes the DWARF committee has added since version 5.
const DW_LANG_C_PLUS_PLUS_23: gimli::DwLang = gimli::DwLang(0x003a);
pub(super) const DW_LANG_C23: gimli::DwLang = gimli::DwLang(0x003e);

/// The source language of a piece of code.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Language {
    C,
    Cpp,
    ObjC,
    ObjCpp,
    Rust,
    Go,
    /// A language whose string conventions vlk does not know, such as assembly.
    Other,
}

impl Language {
    /// The language passes a string as a pointer and a length, and its
    /// literals have no zero byte after their text.
    #[must_use]
    pub fn sized_strings(self) -> bool {
        matches!(self, Language::Rust | Language::Go)
    }

    /// The language's string literals end at a zero byte, which is where
    /// code reading them stops.
    #[must_use]
    pub fn terminated_strings(self) -> bool {
        matches!(
            self,
            Language::C | Language::Cpp | Language::ObjC | Language::ObjCpp
        )
    }

    pub(super) fn from_dwarf(language: gimli::DwLang) -> Language {
        match language {
            gimli::DW_LANG_C89
            | gimli::DW_LANG_C
            | gimli::DW_LANG_C99
            | gimli::DW_LANG_C11
            | gimli::DW_LANG_C17
            | DW_LANG_C23 => Language::C,
            gimli::DW_LANG_C_plus_plus
            | gimli::DW_LANG_C_plus_plus_03
            | gimli::DW_LANG_C_plus_plus_11
            | gimli::DW_LANG_C_plus_plus_14
            | gimli::DW_LANG_C_plus_plus_17
            | gimli::DW_LANG_C_plus_plus_20
            | DW_LANG_C_PLUS_PLUS_23 => Language::Cpp,
            gimli::DW_LANG_ObjC => Language::ObjC,
            gimli::DW_LANG_ObjC_plus_plus => Language::ObjCpp,
            gimli::DW_LANG_Rust => Language::Rust,
            gimli::DW_LANG_Go => Language::Go,
            _ => Language::Other,
        }
    }

    /// The language a compile unit's producer string names, for a unit
    /// without a language attribute.
    fn from_producer(producer: &str) -> Option<Language> {
        if producer.contains("rustc version") {
            return Some(Language::Rust);
        }
        if producer.starts_with("Go cmd/compile") {
            return Some(Language::Go);
        }
        let gnu = producer.strip_prefix("GNU ")?;
        // The front end's name, then its standard: "GNU C17 14.2.0 ...".
        let front = gnu.split(' ').next()?;
        let front = front.trim_end_matches(|c: char| c.is_ascii_digit());
        match front {
            "C" => Some(Language::C),
            "C++" => Some(Language::Cpp),
            "Objective-C" => Some(Language::ObjC),
            "Objective-C++" => Some(Language::ObjCpp),
            "Go" => Some(Language::Go),
            "Rust" => Some(Language::Rust),
            "AS" => Some(Language::Other),
            _ => None,
        }
    }
}

/// What an image tells of the languages of its code.
#[derive(Debug, Default)]
pub struct Languages {
    /// The address ranges of the debug-information compile units, in
    /// address order, each with its unit's language.
    units: Vec<(u64, u64, Language)>,
    /// The functions whose symbols a language's own scheme mangles, by
    /// address.
    symbols: FxHashMap<u64, Language>,
    /// Where the functions that a Go function table lists start.
    listed: FxHashSet<u64>,
    /// The language of code no finer evidence covers.
    image: Option<Language>,
}

impl Languages {
    pub(crate) fn read(image: &Image) -> Languages {
        let units = unit_languages(image);
        let symbols = symbol_languages(image);
        let unanimous = || {
            let mut known = units
                .iter()
                .map(|(_, _, language)| *language)
                .filter(|language| *language != Language::Other);
            let first = known.next()?;
            known.all(|language| language == first).then_some(first)
        };
        let image_language = if go_image(image) {
            Some(Language::Go)
        } else if units.iter().any(|unit| unit.2 == Language::Rust)
            || symbols.values().any(|language| *language == Language::Rust)
            || rust_runtime(image)
        {
            Some(Language::Rust)
        } else {
            unanimous()
        };
        let listed = image.functions.iter();
        let listed = listed
            .filter(|(_, function)| function.sources.contains(&NameSource::Pclntab))
            .map(|(addr, _)| *addr)
            .collect();
        Languages {
            units,
            symbols,
            listed,
            image: image_language,
        }
    }

    /// The language of the function at `addr`: what itself shows, else the
    /// image's. In an image with a Go function table, code that the table
    /// does not list is not Go.
    pub(crate) fn of_function(&self, image: &Image, addr: u64) -> Option<Language> {
        let known = self.shown(image, addr);
        known.or(if image.go { None } else { self.image })
    }

    /// The language that the function at `addr` itself shows: that of the
    /// compile unit holding it, else that of its symbol's mangling. In an
    /// image with a Go function table, code within a function the table
    /// lists is Go, as an entry into the middle of one is.
    fn shown(&self, image: &Image, addr: u64) -> Option<Language> {
        let addr = image.code_address(addr);
        let start = self.units.partition_point(|unit| unit.0 <= addr);
        if let Some(unit) = self.units[..start].iter().rev().find(|unit| addr < unit.1) {
            return Some(unit.2);
        }
        if image.go
            && (self.listed.contains(&addr)
                || image
                    .functions
                    .range(..addr)
                    .rev()
                    .find(|(start, _)| self.listed.contains(start))
                    .is_some_and(|(start, function)| {
                        function.size.is_some_and(|size| addr - start < size)
                    }))
        {
            return Some(Language::Go);
        }
        self.symbols.get(&addr).copied()
    }
}

impl Image {
    /// Has all code be in `language`.
    pub fn set_language(&mut self, language: Language) {
        self.languages = Languages {
            units: vec![(0, u64::MAX, language)],
            image: Some(language),
            ..Languages::default()
        }
        .into();
    }

    /// The source language of the function at `addr`, where the image gives
    /// evidence of it.
    pub fn language_of(&self, addr: u64) -> Option<Language> {
        self.languages
            .get_or_init(|| Languages::read(self))
            .of_function(self, addr)
    }

    /// Whether the function at `addr` itself shows its language, rather than only the rest
    /// of the image.
    pub fn shows_language(&self, addr: u64) -> bool {
        self.languages
            .get_or_init(|| Languages::read(self))
            .shown(self, addr)
            .is_some()
    }

    /// Whether the function at `addr` is Go built by Go's own toolchain,
    /// which calls with Go's conventions. Code of another language linked
    /// into the same image, as C is through cgo, keeps the platform's.
    pub fn go_code(&self, addr: u64) -> bool {
        self.go && self.language_of(addr) == Some(Language::Go)
    }
}

fn unit_languages(image: &Image) -> Vec<(u64, u64, Language)> {
    let dwarf = dwarf::load(image);
    let mut found = Vec::new();
    for unit in dwarf::units(&dwarf) {
        let mut entries = unit.entries();
        let Ok(Some(root)) = entries.next_dfs() else {
            continue;
        };
        let language = match root.attr_value(gimli::DW_AT_language) {
            Some(gimli::AttributeValue::Language(language)) => Some(Language::from_dwarf(language)),
            _ => root
                .attr_value(gimli::DW_AT_producer)
                .and_then(|producer| dwarf.attr_string(&unit, producer).ok())
                .and_then(|producer| Language::from_producer(&producer.to_string_lossy())),
        };
        let Some(language) = language else {
            continue;
        };
        let Some(mut ranges) = super::dwarf::unit_ranges(&dwarf, &unit) else {
            continue;
        };
        while let Ok(Some(range)) = ranges.next() {
            if range.begin != 0 && range.begin < range.end {
                found.push((range.begin, range.end, language));
            }
        }
    }
    found.sort_unstable_by_key(|unit| (unit.0, unit.1));
    found
}

fn symbol_languages(image: &Image) -> FxHashMap<u64, Language> {
    let mut found = FxHashMap::default();
    let Ok(file) = object::File::parse(image.bytes.as_slice()) else {
        return found;
    };
    let bases = relocate::layout(&file);
    let symbols = file
        .symbols()
        .map(|symbol| (relocate::symbol_address(&file, &symbol, &bases), symbol))
        .chain(
            file.dynamic_symbols()
                .map(|symbol| (symbol.address(), symbol)),
        );
    for (address, symbol) in symbols {
        if !relocate::defines_function(&file, &symbol) {
            continue;
        }
        if let Some(language) = symbol.name().ok().and_then(symbols::language) {
            found.insert(image.code_address(address), language);
        }
    }
    found
}

fn go_image(image: &Image) -> bool {
    image.go
        || image.sections.iter().any(|section| {
            matches!(
                section.name.as_str(),
                ".go.buildinfo" | "__go_buildinfo" | ".gopclntab" | "__gopclntab"
            )
        })
}

/// Whether the image holds what the Rust standard library leaves in any
/// program that uses it, stripped or not: the section of a Rust library's
/// metadata, or the source paths its panic locations name, which start
/// with the compiler's commit.
fn rust_runtime(image: &Image) -> bool {
    if image
        .sections
        .iter()
        .any(|section| section.name == ".rustc")
    {
        return true;
    }
    image.sections.iter().any(|section| {
        if section.executable || !section.loaded {
            return false;
        }
        let Some(start) = section.file_offset else {
            return false;
        };
        let Some(bytes) = image.read(start, image.section_file_size(section)) else {
            return false;
        };
        memchr::memmem::find_iter(bytes, b"/rustc/").any(|at| {
            bytes.get(at + 7..at + 48).is_some_and(|commit| {
                commit[..40].iter().all(u8::is_ascii_hexdigit) && commit[40] == b'/'
            })
        })
    })
}

#[cfg(test)]
mod tests;
