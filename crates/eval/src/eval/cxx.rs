//! Models of the C++ standard library: strings, the standard streams and
//! what inlined code needs of them.

mod names;
mod streams;
mod strings;

use super::domain::Domain;
use std::cell::RefCell;
use std::collections::BTreeMap;
use vlk_base::target::Format;
use vlk_ir::ir::Cond;
use vlk_loader::loader::Image;

/// How a library lays out its strings.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::eval) enum Layout {
    Gnu,
    GnuCow,
    Llvm,
    LlvmAlternate,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Call {
    Ignore,
    Allocate,
    Guard(Guard),
    Locale(LocaleCall),
    String(Layout, strings::Operation),
    Stream(streams::Operation),
    Unsupported,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::eval) enum Guard {
    Acquire,
    Release,
    Abort,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::eval) enum LocaleCall {
    Get,
    Facet,
    Release,
    Widen,
    Narrow,
}

/// What a program uses of the library.
#[derive(Default)]
pub(super) struct Library {
    locale: Option<Locale>,
    /// By the address of the object.
    streams: BTreeMap<u64, streams::Stream>,
    /// The symbols of imports by their demangled form; none where two
    /// share it.
    imported: BTreeMap<String, Option<String>>,
    calls: RefCell<BTreeMap<String, Option<Call>>>,
}

impl Library {
    /// The model of the function that a symbol or its demangled form names.
    pub(super) fn find(&self, symbol: &str) -> Option<Call> {
        if let Some(call) = self.calls.borrow().get(symbol) {
            return *call;
        }
        let call = names::find(symbol);
        self.calls.borrow_mut().insert(symbol.to_owned(), call);
        call
    }

    /// The import that the stub at `address` jumps to. A linker may name the
    /// stub itself, and the import is then a further name of it.
    pub(super) fn stub<'a>(&'a self, image: &'a Image, address: u64) -> Option<&'a str> {
        let function = image
            .functions
            .get(&address)
            .filter(|function| function.is_import_stub())?;
        function
            .name
            .iter()
            .chain(&function.aliases)
            .find_map(|name| self.imported(name))
            .or(function.name.as_deref())
    }

    /// The import that a demangled name stands for.
    pub(super) fn imported(&self, display: &str) -> Option<&str> {
        self.imported.get(display)?.as_deref()
    }

    /// The name of a function of the program whose model replaces its code:
    /// the code needs objects of the library that only the models know.
    pub(super) fn local_name<'image>(
        &self,
        image: &'image Image,
        target: u64,
    ) -> Option<&'image str> {
        let name = image.functions.get(&target)?.name.as_deref()?;
        (name.contains("std::")
            && names::of_streams(name)
            && matches!(self.find(name), Some(Call::Stream(_) | Call::Locale(_))))
        .then_some(name)
    }

    /// The name of a virtual function of the locale.
    pub(super) fn method(&self, target: u64) -> Option<&'static str> {
        let locale = self.locale?;
        if target == locale.widen {
            Some("_ZNKSt3__15ctypeIcE8do_widenEc")
        } else if target == locale.narrow {
            Some("_ZNKSt3__15ctypeIcE9do_narrowEcc")
        } else {
            None
        }
    }

    fn manipulator(&self, image: &Image, address: u64) -> Option<Call> {
        let name = image
            .imports
            .get(&address)
            .or_else(|| image.functions.get(&address)?.name.as_ref())?;
        self.find(name)
    }
}

#[derive(Clone, Copy)]
struct Locale {
    id: u64,
    facet: u64,
    widen: u64,
    narrow: u64,
}

fn address<D: Domain>(domain: &D, base: u64, offset: u64) -> Result<u64, D::Error> {
    base.checked_add(offset)
        .ok_or_else(|| domain.error("C++ object address overflows"))
}

fn field<D: Domain>(domain: &mut D, object: u64, offset: u64) -> Result<u64, D::Error> {
    domain.word(address(domain, object, offset)?)
}

fn set_field<D: Domain>(
    domain: &mut D,
    object: u64,
    offset: u64,
    value: u64,
) -> Result<(), D::Error> {
    domain.store_word(address(domain, object, offset)?, value)
}

/// Index of the first ordinary argument of a function that returns a class
/// object through a hidden pointer.
fn indirect_result_argument_offset<D: Domain>(domain: &D) -> usize {
    let image = domain.image();
    usize::from(
        vlk_types::types::Convention::of(image.isa, image.format, false)
            .indirect_result()
            .is_none(),
    )
}

fn character<D: Domain>(domain: &mut D, index: usize) -> Result<D::Value, D::Error> {
    domain.parameter(index, 8)
}

/// Whether the image's C functions follow Apple's `AArch64` convention.
pub(super) fn follows_apple(image: &vlk_loader::loader::Image) -> bool {
    use vlk_types::types::Convention;
    Convention::of(image.isa, image.format, false) == Convention::AppleArm64
}

/// A `char` as the function returns it: Apple's `AArch64` extends it.
fn character_result<D: Domain>(domain: &mut D, byte: &D::Value) -> Result<D::Value, D::Error> {
    if follows_apple(domain.image()) {
        let extended = domain.sign_extend(byte, 8)?;
        domain.low(&extended, 32)
    } else {
        Ok(byte.clone())
    }
}

/// An `int` as the function returns it: some conventions extend it.
fn int_result<D: Domain>(domain: &mut D, value: &D::Value) -> Result<D::Value, D::Error> {
    let image = domain.image();
    let convention = vlk_types::types::Convention::of(image.isa, image.format, false);
    if convention
        .result_extension(&vlk_types::types::CType::int(4, true))
        .is_some()
    {
        domain.sign_extend(value, 32)
    } else {
        Ok(value.clone())
    }
}

pub(super) fn execute<D: Domain>(
    domain: &mut D,
    library: &Library,
    call: Call,
) -> Result<D::Value, D::Error> {
    let image = domain.image();
    if vlk_arch::arch::pointer_bytes(image.isa) != 8
        || !matches!(image.format, Format::Elf | Format::MachO)
    {
        return Err(domain.error("unsupported C++ ABI: requires 64-bit ELF or Mach-O"));
    }
    match call {
        Call::Ignore => return Ok(domain.constant(0)),
        Call::Unsupported => return Err(domain.error("unsupported C++ import")),
        _ => {}
    }
    let first = domain.argument(0)?;
    match call {
        Call::Allocate => {
            if first > domain.bound() as u64 {
                return Err(domain.error("C++ allocation exceeds model bound"));
            }
            let pointer = domain.allocate(first)?;
            Ok(domain.constant(pointer))
        }
        Call::Guard(call) => {
            let acquired = match call {
                Guard::Acquire => domain.byte(first)? == 0,
                Guard::Release | Guard::Abort => false,
            };
            if acquired || !matches!(call, Guard::Acquire) {
                let initialized = domain.constant(u64::from(!matches!(call, Guard::Abort)));
                domain.write(first, &[initialized])?;
            }
            Ok(domain.constant(acquired.into()))
        }
        Call::Locale(call) => locale(domain, library, call, first),
        Call::String(layout, operation) => strings::execute(domain, layout, operation, first),
        Call::Stream(operation) => streams::execute(domain, library, operation, first),
        Call::Ignore | Call::Unsupported => unreachable!(),
    }
}

fn locale<D: Domain>(
    domain: &mut D,
    library: &Library,
    call: LocaleCall,
    first: u64,
) -> Result<D::Value, D::Error> {
    if matches!(call, LocaleCall::Widen | LocaleCall::Narrow) {
        let mut byte = character(domain, 1)?;
        let end = domain.constant(128);
        if matches!(call, LocaleCall::Narrow) && !domain.decide((Cond::Cc, &byte, &end), false)? {
            byte = character(domain, 2)?;
        }
        return character_result(domain, &byte);
    }
    let Some(locale) = library.locale else {
        return Err(domain.error("unsupported C++ locale ABI"));
    };
    let result = match call {
        LocaleCall::Get => {
            let destination = domain.indirect_result()?;
            domain.store_word(destination, locale.facet)?;
            destination
        }
        LocaleCall::Facet => {
            let id = domain.argument(1)?;
            if domain.word(first)? != locale.facet || id != locale.id {
                return Err(domain.error("unsupported C++ locale facet"));
            }
            locale.facet
        }
        LocaleCall::Release | LocaleCall::Widen | LocaleCall::Narrow => 0,
    };
    Ok(domain.constant(result))
}

/// Makes the objects of the library that the program refers to.
pub(super) fn initialize<D: Domain>(domain: &mut D, image: &Image) -> Result<Library, D::Error> {
    let mut library = Library::default();
    for symbol in image.imports.values() {
        let display = vlk_loader::loader::demangle_name(symbol);
        library
            .imported
            .entry(display)
            .and_modify(|known| {
                if known.as_ref() != Some(symbol) {
                    *known = None;
                }
            })
            .or_insert_with(|| Some(symbol.clone()));
    }
    let mut objects = Vec::new();
    for (&address, symbol) in &image.data_symbols {
        if let Some((standard, layout)) = names::stream(symbol) {
            objects.push((address, standard, layout));
        }
    }
    let wide = vlk_arch::arch::pointer_bytes(image.isa) == 8;
    for (&slot, symbol) in &image.imports {
        // A pointer to an import is the address of its slot.
        if matches!(
            library.find(symbol),
            Some(Call::Stream(
                streams::Operation::Endl
                    | streams::Operation::Flush
                    | streams::Operation::Format { .. }
            ))
        ) {
            domain.relocate(slot, slot)?;
        }
        if names::is_empty_string(symbol) && wide {
            let object = domain.allocate(32)?;
            domain.relocate(slot, object)?;
        }
        if objects.iter().any(|&(address, ..)| address == slot) {
            continue;
        }
        if let Some((standard, layout)) = names::stream(symbol) {
            if wide {
                let object = domain.allocate(512)?;
                domain.relocate(slot, object)?;
                objects.push((object, standard, layout));
            } else {
                objects.push((slot, standard, layout));
            }
        }
    }
    if !wide && !objects.is_empty() {
        return Err(domain.error("unsupported C++ ABI: requires 64-bit pointers"));
    }
    for (object, standard, layout) in objects {
        let stream = streams::initialize(domain, object, standard, layout)?;
        library.streams.insert(object, stream);
    }
    library.locale = initialize_locale(domain, image, &library)?;
    Ok(library)
}

/// Builds the character classification facet that Mach-O programs reach
/// through the locale calls. Returns `None` when the program does not
/// import them.
fn initialize_locale<D: Domain>(
    domain: &mut D,
    image: &Image,
    library: &Library,
) -> Result<Option<Locale>, D::Error> {
    if image.format != Format::MachO
        || !image
            .imports
            .values()
            .any(|symbol| matches!(library.find(symbol), Some(Call::Locale(_))))
    {
        return Ok(None);
    }
    let id = domain.allocate(8)?;
    for (&slot, symbol) in &image.imports {
        if names::is_ctype_id(symbol) {
            domain.relocate(slot, id)?;
        }
    }
    let facet = domain.allocate(32)?;
    let vtable = domain.allocate(80)?;
    domain.store_word(facet, vtable)?;
    // Darwin's ctype<char> stores a uint32_t classification table after locale::facet.
    let table = domain.allocate(256 * 4)?;
    set_field(domain, facet, 16, table)?;
    let mut bytes = Vec::new();
    for byte in 0u8..=255 {
        let classes = [
            byte.is_ascii_alphabetic(),
            byte.is_ascii_control(),
            byte.is_ascii_digit(),
            byte.is_ascii_graphic(),
            byte.is_ascii_lowercase(),
            byte.is_ascii_punctuation(),
            matches!(byte, b' ' | b'\t'..=b'\r'),
            byte.is_ascii_uppercase(),
            byte.is_ascii_hexdigit(),
            matches!(byte, b' ' | b'\t'),
            byte.is_ascii_graphic() || byte == b' ',
        ];
        let mut mask = 0u32;
        for (index, class) in classes.into_iter().enumerate() {
            if class {
                mask |= 1 << (index + 8);
            }
        }
        bytes.extend(
            mask.to_le_bytes()
                .map(|byte| domain.constant(u64::from(byte))),
        );
    }
    domain.write(table, &bytes)?;
    let widen = domain.allocate(1)?;
    let narrow = domain.allocate(1)?;
    set_field(domain, vtable, 56, widen)?;
    set_field(domain, vtable, 72, narrow)?;
    Ok(Some(Locale {
        id,
        facet,
        widen,
        narrow,
    }))
}
