use rustc_hash::FxHashMap;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::path::Path;

use serde::{Deserialize, Serialize};
use vlk_base::error::{Error, Result};
use vlk_base::target::{Format, Isa};

use super::image_reads::{self, read_range};
use super::symbols::demangle;
use super::{Slice, bytes, classes, codeview, container, dwarf, go, library, packed, seh, unwind};

#[derive(Debug, Clone, Serialize)]
pub struct Section {
    pub name: String,
    #[serde(rename = "addr", serialize_with = "vlk_base::addr::serialize")]
    pub vaddr: u64,
    pub size: u64,
    #[serde(skip)]
    pub file_offset: Option<u64>,
    /// Bytes backed by file data; the remaining loaded bytes are zero-filled.
    #[serde(skip)]
    pub file_size: u64,
    pub executable: bool,
    #[serde(skip)]
    pub loaded: bool,
    /// Data the program does not write once loaded, relocated data included.
    #[serde(skip)]
    pub read_only: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum NameSource {
    Symtab,
    Dynamic,
    Entry,
    Pclntab,
    Dwarf,
    CodeView,
    Unwind,
    #[serde(rename = "function-starts")]
    FunctionStarts,
    Objc,
    Swift,
    Plt,
    Prologue,
    /// A reachable call targets this address directly or through runtime startup.
    Call,
    Signature,
    /// A method or adjustment target found through C++ runtime type information.
    Rtti,
}

impl fmt::Display for NameSource {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            NameSource::Symtab => "symtab",
            NameSource::Dynamic => "dynamic",
            NameSource::Entry => "entry",
            NameSource::Pclntab => "pclntab",
            NameSource::Dwarf => "dwarf",
            NameSource::CodeView => "codeview",
            NameSource::Unwind => "unwind",
            NameSource::FunctionStarts => "function-starts",
            NameSource::Objc => "objc",
            NameSource::Swift => "swift",
            NameSource::Plt => "plt",
            NameSource::Prologue => "prologue",
            NameSource::Call => "call",
            NameSource::Signature => "signature",
            NameSource::Rtti => "rtti",
        })
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Function {
    #[serde(
        serialize_with = "vlk_base::addr::serialize",
        deserialize_with = "vlk_base::addr::deserialize"
    )]
    pub addr: u64,
    pub size: Option<u64>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub size_estimated: bool,
    pub name: Option<String>,
    /// Further names other symbols give the same address.
    pub aliases: Vec<String>,
    #[serde(rename = "nameSources")]
    pub sources: Vec<NameSource>,
    /// Library signature evidence, including candidates that remain unnamed.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub library: Option<Box<library::Evidence>>,
}

impl Function {
    pub(super) fn merge(&mut self, name: Option<String>, size: Option<u64>, source: NameSource) {
        if let Some(name) = name {
            let name = demangle(&name).unwrap_or(name);
            match &self.name {
                None => self.name = Some(name),
                Some(current) if *current != name && !self.aliases.contains(&name) => {
                    self.aliases.push(name)
                }
                Some(_) => {}
            }
        }
        if self.size.is_none() {
            self.size = size;
        }
        if !self.sources.contains(&source) {
            self.sources.push(source);
        }
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Summary {
    /// How many integer argument registers it reads, when known.
    pub arity: Option<usize>,
    /// How many floating-point argument registers it reads, when known.
    pub floats: Option<usize>,
    /// The incoming registers the body uses, excluding unused argument positions.
    pub inputs: Option<vlk_types::types::Registers>,
    /// The registers its declaration places parameters in, whether or not
    /// the body uses them, where one is known that takes no structure.
    #[serde(default)]
    pub declared: Option<vlk_types::types::Registers>,
    /// How many 8-byte arguments it reads past the registers.
    pub stack: usize,
    /// Whether the function is declared to take a structure in them.
    pub stack_structure: bool,
    /// How many bytes it reads of each of its first stack arguments, where
    /// fewer than eight; zero where it reads all eight.
    pub stack_widths: [u8; 16],
    /// The results it writes past its stack arguments under Go's assembly
    /// ABI, in order: offset from the first argument, and width in bytes.
    /// A zero width ends them.
    pub stack_results: [(u16, u8); 9],
    /// It reads `AArch64`'s indirect result register: it returns through
    /// memory the caller points it at.
    pub indirect_result: bool,
    /// Every value it returns is 32 bits wide: a call to it writes only
    /// the low half of the return register.
    pub narrow_return: bool,
    /// The bytes of the float it returns in the float return register: 4
    /// or 8, or 0 when it returns none there or that is not known. On x86, 10
    /// for a `long double` on the x87 stack.
    #[serde(default)]
    pub float_return: u8,
    /// The registers it may return with changed, when every way out of it
    /// is known; the ones it saves and restores are not among them.
    pub clobbers: Option<vlk_types::types::Registers>,
    /// How many integer arguments it names before the further ones it
    /// takes, when its code shows that it takes further ones; else zero. Of
    /// an import nothing declares, how many every call of it passes.
    #[serde(default)]
    pub further_from: u8,
    /// The argument positions, from the lowest bit, an import nothing declares takes
    /// floats at, under a convention that counts both kinds together.
    #[serde(default)]
    pub float_positions: u16,

    pub noreturn: bool,
}

/// What the types of a function's parameters tell the analysis of a caller
/// about the arguments it passes. Unlike a summary, nothing lifted or
/// summarized reads these.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParameterKinds {
    /// Whether recovered parameter types may change under C's default argument promotions.
    pub promoted: Option<bool>,
    /// The integer arguments it takes as pointers, one bit for each.
    pub pointers: u32,
    /// The integer arguments it reads as C strings, one bit for each.
    pub strings: u32,
    /// The integer arguments it takes as 64-bit integers, one bit for each.
    #[serde(default)]
    pub wide: u32,
}

/// What the code of an i386 function shows of its convention.
#[derive(Debug, Clone, Copy, Default)]
pub struct I386Scan {
    /// The bytes of ecx, in the low four bits, and of edx it reads before
    /// writing them.
    pub inputs: u8,
    /// The bytes its returns pop, when they all agree.
    pub cleanup: Option<u16>,
}

/// A part of an image built of several, such as a kext of a kernel
/// collection: its name and the address ranges of its segments.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Module {
    pub name: String,
    pub ranges: Vec<std::ops::Range<u64>>,
}

/// The arm64e key a pointer is signed with.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum PointerKey {
    Ia,
    Ib,
    Da,
    Db,
}

impl PointerKey {
    /// The key the two-bit field of a signed pointer selects.
    pub(super) fn from_bits(bits: u8) -> Self {
        match bits & 3 {
            0 => PointerKey::Ia,
            1 => PointerKey::Ib,
            2 => PointerKey::Da,
            _ => PointerKey::Db,
        }
    }
}

/// How the loader signs an arm64e pointer it writes: the key, the constant
/// discriminator, and whether the pointer's own address is blended into it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Authentication {
    pub key: PointerKey,
    pub diversity: u16,
    pub address_diversity: bool,
}

#[derive(Debug)]
pub struct Image {
    /// Architectures and byte ranges in a universal Mach-O file.
    pub slices: Vec<Slice>,
    /// Offset of the selected Mach-O slice in the input file.
    pub slice_offset: u64,
    pub codeview: codeview::CodeViewData,
    pub format: Format,
    /// Successful recovery of a packed input, when applicable.
    pub packing: Option<packed::Report>,
    pub(super) recovered: Option<Vec<u8>>,
    /// The archive the input was taken from, when it was.
    pub container: Option<container::Container>,
    pub isa: Isa,
    /// The address RISC-V code keeps in gp, when the image names it.
    pub global_pointer: Option<u64>,
    /// ARM mapping symbols and function entry modes, keyed by physical address.
    pub arm_modes: BTreeMap<u64, ArmMode>,
    /// Code sections of ARM images that the program cannot write, which also hold literal pools.
    pub literal_sections: Vec<std::ops::Range<u64>>,
    /// The addresses in them that the loader may write, or that hold a relocation not applied.
    pub literal_relocations: std::collections::BTreeSet<u64>,
    /// Read-only data of a linked image whose bytes neither relocations nor
    /// the dynamic loader change, such as `.rodata` or `__TEXT,__const`:
    /// what code reads there is the same on every run.
    pub constant_sections: Vec<std::ops::Range<u64>>,
    /// The byte order of the file's data, which its debug information
    /// is read in; None when unknown.
    pub(super) byte_order: Option<object::Endianness>,
    /// Big-endian ARM code whose instructions are little-endian (`BE8`), as
    /// on version 6 and later of the architecture; code that stores them
    /// big-endian (`BE32`), as objects do, is turned so where its mapping
    /// symbols tell instructions from data.
    pub arm_be8: bool,
    pub float_abi: vlk_base::target::FloatAbi,
    /// MIPS code for the IEEE 754-2008 NaN mode, which release 6 always
    /// uses: a NaN converts to zero and other invalid values to the nearest
    /// limit, where legacy code gets the greatest value for all of them.
    pub mips_nan2008: bool,
    /// MIPS release 6 code, whose encodings reuse those of instructions
    /// the release removed, and whose float registers each hold a double.
    pub mips_r6: bool,
    /// The bits x87 arithmetic keeps when a function starts, where the image tells.
    pub x87_precision: Option<super::x87::X87Precision>,
    pub entry: Option<u64>,
    /// The regular symbol table has no named, defined code symbols.
    pub stripped: bool,
    pub bytes: bytes::Bytes,
    pub input_digest: [u8; 32],
    pub debug_path: Option<std::path::PathBuf>,
    pub sections: Vec<Section>,
    pub load_segments: Vec<Section>,
    pub functions: super::Functions,
    pub data_symbols: BTreeMap<u64, String>,
    /// The size of each named datum whose size is known.
    pub data_sizes: BTreeMap<u64, u64>,
    pub objc_selectors: BTreeMap<u64, String>,
    /// The signing data of the arm64e pointers the loader writes, by the
    /// address of each. Decoded values hold the plain target: a signed
    /// pointer authenticates to it.
    pub authenticated_pointers: BTreeMap<u64, Authentication>,
    /// The address the Objective-C method lists of a dyld shared cache
    /// image give their selectors as offsets from.
    pub objc_selector_base: Option<u64>,
    /// The entries of a kernel collection: the kernel and each kext.
    pub modules: Vec<Module>,
    /// The module of `modules` that listings and work on every function
    /// keep to, when one is chosen.
    pub scope: Option<usize>,
    /// Code split off a function, such as its cold part, by start and size:
    /// it belongs to the functions that branch into it.
    pub fragments: BTreeMap<u64, u64>,
    /// The debug-information declarations of callees, read on demand.
    pub call_declarations: dwarf::calls::Declarations,
    /// The debug-information subprograms by entry address, each as the
    /// offsets of its unit and of its entry, in the order the units list
    /// them. Built on first use.
    pub(crate) subprograms: std::sync::OnceLock<dwarf::Subprograms>,
    /// The debug-information types of functions by address, read on first
    /// use. They depend on the function's name, so renaming one clears them.
    pub function_types:
        std::sync::Mutex<FxHashMap<u64, Option<std::sync::Arc<dwarf::FunctionTypes>>>>,
    /// The direct calls and jumps of a MIPS object file to symbols it does
    /// not define: the address of each, and the table entry that stands
    /// for its symbol.
    pub outside_calls: FxHashMap<u64, u64>,
    /// The functions of the image itself that its linkage stubs reach, by the address of
    /// the stub, unless another module replaces them.
    pub local_stubs: FxHashMap<u64, u64>,
    /// Go functions called through the assembly ABI: their callers zero
    /// xmm15 again right after each call. Built on first use.
    pub go_abi0: std::sync::OnceLock<rustc_hash::FxHashSet<u64>>,
    /// For i386 functions by address and size. Filled on use.
    pub i386_scans: std::sync::Mutex<FxHashMap<(u64, u64), I386Scan>>,
    /// The i386 functions that take their first argument in eax. Built on
    /// first use.
    pub i386_register_callees: std::sync::OnceLock<rustc_hash::FxHashSet<u64>>,
    /// The registers debug information has the parameters of i386 functions
    /// in on entry. Built on first use.
    pub i386_declared_registers: std::sync::OnceLock<FxHashMap<u64, u32>>,
    /// The functions of a relocatable object that other modules can call.
    pub global_functions: rustc_hash::FxHashSet<u64>,
    /// The unwind table's rows, by address. Built on first use.
    pub(super) stack_rows: std::sync::OnceLock<Vec<unwind::StackRow>>,
    /// The call ranges of `landing_pads` in address order, each with the
    /// furthest end among the ranges up to it. Built on first use.
    pub(super) landing_sites: std::sync::OnceLock<Vec<LandingSite>>,
    /// Resolved targets from branch relocations and local linkage stubs,
    /// keyed by instruction address.
    pub relocations: BTreeMap<u64, u64>,
    /// Names from relocations in executable sections, keyed by the relocated field.
    pub relocation_symbols: BTreeMap<u64, String>,
    /// The addresses, but for those of branches, that relocations put into the code of an
    /// object, keyed by the relocated field. The sections of an object start low, where the
    /// value alone does not tell an address from a number. Those of MIPS and PowerPC start
    /// higher, and their relocations are not listed.
    pub relocated_addresses: BTreeMap<u64, u64>,
    /// Every field in the code of an object that a relocation fills, branches and those of
    /// MIPS and PowerPC included.
    pub relocated_fields: BTreeSet<u64>,
    /// The words beside the ARM code of an object that relocations make the distance to an
    /// address from an instruction that adds its own.
    pub relocated_distances: BTreeSet<u64>,
    /// The file is a relocatable object, whose branches to other modules
    /// stay unresolved.
    pub relocatable: bool,
    /// The slots the dynamic linker fills with another module's function or
    /// object, by its name: calls through them call it.
    pub imports: BTreeMap<u64, String>,
    /// Byte addends for imported pointers, keyed by the slots that hold them.
    pub import_addends: BTreeMap<u64, i64>,
    /// DLL-qualified names of PE imports, keyed by their slots.
    pub qualified_imports: FxHashMap<u64, String>,
    /// The entries of a MIPS global offset table that hold local addresses,
    /// as the dynamic tags give them.
    pub local_table: Option<std::ops::Range<u64>>,
    pub exception_regions: Vec<unwind::Region>,
    /// The landing pads of the exception tables, each with the code ranges
    /// whose calls unwind into it. Changed through `set_landing_pad` once
    /// functions have been analyzed.
    pub landing_pads: BTreeMap<u64, Vec<(u64, u64)>>,
    pub exception_handlers: Vec<seh::Handler>,
    /// The image carries a Go pclntab, so its functions follow the Go ABI.
    pub go: bool,
    pub go_types: std::sync::OnceLock<go::types::Types>,
    /// The evidence of the source languages of the image's code. Built on
    /// first use.
    pub languages: std::sync::OnceLock<super::language::Languages>,
    /// The contents of the sections the file keeps compressed, as Go's
    /// linker does its debug information, by name. Built on first use.
    pub(crate) uncompressed: std::sync::OnceLock<FxHashMap<String, Vec<u8>>>,
    pub(crate) go_stack_spills: std::sync::OnceLock<FxHashMap<u64, (i64, i64)>>,
    pub(crate) go_argument_registers: std::sync::OnceLock<FxHashMap<u64, usize>>,
    /// The integer registers the results of each Go function its debug
    /// information describes fill. Built on first use.
    pub(crate) go_results: std::sync::OnceLock<FxHashMap<u64, usize>>,
    /// The stack argument byte sizes stored in Go's pclntab, by function entry.
    pub go_argument_sizes: std::sync::OnceLock<FxHashMap<u64, u32>>,
    pub classes: std::sync::OnceLock<Vec<classes::Class>>,
    /// The types, globals and tables of a WebAssembly module.
    pub wasm: Option<std::sync::Arc<super::wasm::Module>>,
}

/// The instruction mode or data selected by ARM mapping symbols.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ArmMode {
    Arm,
    Thumb,
    Data,
}

/// A loaded pointer, including a symbolic address supplied by another image.
#[derive(Debug, PartialEq, Eq)]
pub enum Pointer<'image> {
    /// An address in the image's preferred address space.
    Address(u64),
    /// An imported symbol address plus a byte displacement.
    Import { name: &'image str, addend: i64 },
}

#[derive(Debug)]
pub(super) struct LandingSite {
    from: u64,
    to: u64,
    pad: u64,
    /// The furthest end among this range and those that start before it.
    furthest: u64,
}

impl Image {
    /// The module whose segments hold `address`.
    pub fn module_at(&self, address: u64) -> Option<&Module> {
        self.modules
            .iter()
            .find(|module| module.ranges.iter().any(|range| range.contains(&address)))
    }

    /// Whether `address` lies in the module listings keep to, or no module
    /// is chosen.
    pub fn in_scope(&self, address: u64) -> bool {
        self.scope.is_none_or(|scope| {
            self.modules[scope]
                .ranges
                .iter()
                .any(|range| range.contains(&address))
        })
    }

    pub fn code_address(&self, address: u64) -> u64 {
        vlk_arch::arch::code_address(self.isa, address)
    }

    /// The ARM instruction mode at an address, including its Thumb bit.
    pub fn arm_mode(&self, address: u64) -> ArmMode {
        if address & 1 != 0 {
            return ArmMode::Thumb;
        }
        self.arm_modes
            .range(..=address)
            .next_back()
            .map_or(ArmMode::Arm, |(_, mode)| *mode)
    }

    pub fn section_file_size(&self, section: &Section) -> u64 {
        section.file_size.min(section.size)
    }

    pub fn byte_order(&self) -> Option<object::Endianness> {
        self.byte_order
    }

    /// The address a MIPS or PowerPC image keeps in the entry of its global
    /// offset table at `address`: fixed before the image runs, unless the
    /// entry names an import or holds the zero a linker gives a symbol it
    /// leaves to the loader; a local entry is fixed, zero too. 32-bit
    /// PowerPC code also reads the table's offset from a word its code
    /// holds, and 64-bit PowerPC code reads addresses from its TOC.
    pub fn fixed_table_entry(&self, address: u64) -> Option<u64> {
        if self.imports.contains_key(&address)
            || !self
                .section_at(address)
                .is_some_and(|section| self.fixed_table(section))
        {
            return None;
        }
        let bytes = u64::from(vlk_arch::arch::pointer_bytes(self.isa));
        let Some(bytes) = self.read_vaddr(address, bytes) else {
            return None;
        };
        Some(self.value(bytes)).filter(|value| *value != 0 || self.local_entry(address))
    }

    fn local_entry(&self, address: u64) -> bool {
        self.local_table
            .as_ref()
            .is_some_and(|entries| entries.contains(&address))
    }

    /// Whether `section` holds a table whose entries [`Self::fixed_table_entry`] reads.
    fn fixed_table(&self, section: &Section) -> bool {
        match self.isa {
            Isa::PowerPc => matches!(section.name.as_str(), ".got" | ".got2") || section.executable,
            Isa::PowerPc64 => matches!(section.name.as_str(), ".got" | ".toc"),
            _ => self.isa.mips() && section.name == ".got",
        }
    }

    /// An image holding only little-endian `code`, mapped executable at
    /// `addr`.
    pub(super) fn code_image(isa: Isa, addr: u64, code: bytes::Bytes) -> Self {
        Self {
            input_digest: code.digest(),
            debug_path: None,
            slices: Vec::new(),
            slice_offset: 0,
            codeview: Default::default(),
            format: Format::Elf,
            packing: None,
            recovered: None,
            container: None,
            isa,
            global_pointer: None,
            arm_modes: BTreeMap::new(),
            literal_sections: Vec::new(),
            literal_relocations: Default::default(),
            constant_sections: Vec::new(),
            arm_be8: false,
            float_abi: vlk_base::target::FloatAbi::default(),
            mips_nan2008: false,
            mips_r6: false,
            x87_precision: matches!(isa, Isa::I386 | Isa::X86_64)
                .then_some(super::x87::X87Precision::Extended),
            byte_order: match isa {
                Isa::I386
                | Isa::X86_64
                | Isa::AArch64
                | Isa::Arm32
                | Isa::RiscV32
                | Isa::RiscV64
                | Isa::Mips32
                | Isa::Mips64
                | Isa::PowerPc64
                | Isa::Wasm32 => Some(object::Endianness::Little),
                Isa::PowerPc => Some(object::Endianness::Big),
                Isa::Unsupported => None,
            },
            entry: None,
            stripped: false,
            load_segments: Vec::new(),
            sections: vec![Section {
                name: ".text".to_owned(),
                vaddr: addr,
                size: code.len() as u64,
                file_offset: Some(0),
                file_size: code.len() as u64,
                executable: true,
                loaded: true,
                read_only: false,
            }],
            bytes: code,
            functions: Default::default(),
            data_symbols: BTreeMap::new(),
            data_sizes: BTreeMap::new(),
            objc_selectors: BTreeMap::new(),
            authenticated_pointers: BTreeMap::new(),
            objc_selector_base: None,
            modules: Vec::new(),
            scope: None,
            fragments: BTreeMap::new(),
            call_declarations: Default::default(),
            subprograms: Default::default(),
            function_types: Default::default(),
            outside_calls: Default::default(),
            local_stubs: Default::default(),
            go_types: Default::default(),
            go_stack_spills: Default::default(),
            go_argument_registers: Default::default(),
            go_results: Default::default(),
            go_argument_sizes: Default::default(),
            go_abi0: Default::default(),
            i386_scans: Default::default(),
            i386_register_callees: Default::default(),
            i386_declared_registers: Default::default(),
            global_functions: Default::default(),
            stack_rows: Default::default(),
            landing_sites: Default::default(),
            imports: BTreeMap::new(),
            import_addends: BTreeMap::new(),
            qualified_imports: FxHashMap::default(),
            local_table: None,
            landing_pads: BTreeMap::new(),
            exception_regions: Vec::new(),
            exception_handlers: Vec::new(),
            relocations: BTreeMap::new(),
            relocation_symbols: BTreeMap::new(),
            relocated_addresses: BTreeMap::new(),
            relocated_fields: BTreeSet::new(),
            relocated_distances: BTreeSet::new(),
            relocatable: false,
            go: false,
            languages: Default::default(),
            uncompressed: Default::default(),
            classes: Default::default(),
            wasm: None,
        }
    }

    pub fn from_code(isa: Isa, addr: u64, code: Vec<u8>) -> Self {
        Self::code_image(isa, addr, bytes::Bytes::Owned(code))
    }

    /// Saves the complete recovered file, refusing to overwrite an existing path.
    pub fn save_unpacked(&self, path: &Path) -> Result<()> {
        use std::io::Write;
        let Some(bytes) = &self.recovered else {
            return Err(Error::Packed("the input was not unpacked".to_owned()));
        };
        let mut output = match std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(path)
        {
            Ok(output) => output,
            Err(source) => {
                return Err(Error::Io {
                    path: path.to_owned(),
                    source,
                });
            }
        };
        if let Err(source) = output.write_all(bytes) {
            let _ = std::fs::remove_file(path);
            return Err(Error::Io {
                path: path.to_owned(),
                source,
            });
        }
        Ok(())
    }

    pub fn section_at(&self, vaddr: u64) -> Option<&Section> {
        let section = section_holding(&self.sections, vaddr);
        if section.is_some()
            || self.format != Format::Elf
            || self.sections.iter().any(|section| section.loaded)
        {
            return section;
        }
        // Program headers remain available when an ELF has no section table.
        section_holding(&self.load_segments, vaddr)
    }

    /// Whether the file holds code for the function at `address`. An imported
    /// function, such as a WebAssembly import or the call stub an object
    /// file's relocation stands for, has none here.
    pub fn has_code(&self, address: u64) -> bool {
        self.section_at(address)
            .is_some_and(|section| section.file_offset.is_some())
    }

    pub fn virtual_offset(&self, vaddr: u64) -> Option<u64> {
        let Some(section) = self.section_at(vaddr) else {
            return None;
        };
        let Some(start) = section.file_offset else {
            return None;
        };
        let Some(offset) = start.checked_add(vaddr - section.vaddr) else {
            return None;
        };
        let Some(relative) = offset.checked_sub(self.slice_offset) else {
            return None;
        };
        (relative < self.bytes.len() as u64).then_some(offset)
    }

    /// The addresses of branch instructions the linker has not bound yet.
    pub fn relocated_branches(&self) -> rustc_hash::FxHashSet<u64> {
        self.relocations.keys().copied().collect()
    }

    /// The addresses of code that read-only data holds, as a table of a
    /// switch holds those of its cases.
    pub fn code_addresses_in_data(&self) -> rustc_hash::FxHashSet<u64> {
        let code = |address: u64| {
            address.is_multiple_of(4)
                && self
                    .section_at(address)
                    .is_some_and(|section| section.executable)
        };
        let mut found = rustc_hash::FxHashSet::default();
        for section in &self.sections {
            if section.executable || !section.loaded || !section.read_only {
                continue;
            }
            let Some(bytes) = self.read_vaddr(section.vaddr, section.file_size) else {
                continue;
            };
            found.extend(
                bytes
                    .as_chunks::<4>()
                    .0
                    .iter()
                    .map(|word| self.value(word))
                    .filter(|address| code(*address)),
            );
        }
        found
    }

    pub fn section_data(&self, name: &str) -> Option<&[u8]> {
        if let Some(data) = self
            .uncompressed
            .get_or_init(|| uncompressed_sections(&self.bytes))
            .get(name)
        {
            return Some(data);
        }
        let Some(section) = self.sections.iter().find(|section| section.name == name) else {
            return None;
        };
        let Some(start) = section.file_offset else {
            return None;
        };
        let Some(end) = start.checked_add(section.size) else {
            return None;
        };
        self.read(start, end - start)
    }

    pub fn input(&self) -> &[u8] {
        &self.bytes
    }

    pub fn read(&self, offset: u64, len: u64) -> Option<&[u8]> {
        read_range(&self.bytes, self.slice_offset, offset, len)
    }

    /// The value of up to eight bytes of the image, in its byte order.
    pub fn value(&self, bytes: &[u8]) -> u64 {
        image_reads::unsigned(
            &bytes[..bytes.len().min(8)],
            self.byte_order != Some(object::Endianness::Big),
        )
    }

    /// The bytes that hold the same values on every run, by start address:
    /// the constant data less the import slots the loader fills, the
    /// literal sections less the words their dynamic relocations write, and
    /// the tables of fixed addresses less their import slots and the entries
    /// that hold zero outside the local ones, as [`Self::fixed_table_entry`]
    /// reads them.
    pub fn fixed_data(&self) -> Vec<(u64, &[u8])> {
        let pointer = u64::from(vlk_arch::arch::pointer_bytes(self.isa));
        let imports: std::collections::BTreeSet<u64> = self.imports.keys().copied().collect();
        let tables: Vec<std::ops::Range<u64>> = self
            .sections
            .iter()
            .filter(|section| self.fixed_table(section))
            .map(|section| section.vaddr..section.vaddr + section.file_size.min(section.size))
            .collect();
        let unfixed: std::collections::BTreeSet<u64> = tables
            .iter()
            .flat_map(|table| table.clone().step_by(pointer as usize))
            .filter(|&entry| {
                imports.contains(&entry)
                    || (!self.local_entry(entry)
                        && self
                            .read_vaddr(entry, pointer)
                            .is_some_and(|bytes| self.value(bytes) == 0))
            })
            .collect();
        let sections = self
            .constant_sections
            .iter()
            .map(|section| (section, &imports))
            .chain(
                self.literal_sections
                    .iter()
                    .map(|section| (section, &self.literal_relocations)),
            )
            .chain(tables.iter().map(|table| (table, &unfixed)));
        let mut ranges = Vec::new();
        for (section, written) in sections {
            let mut start = section.start;
            let slots = written
                .range(section.start.saturating_sub(pointer - 1)..section.end)
                .copied();
            for end in slots.chain([section.end]) {
                if let Some(bytes) = (start < end)
                    .then(|| self.read_vaddr(start, end - start))
                    .flatten()
                {
                    ranges.push((start, bytes));
                }
                start = start.max(end.saturating_add(pointer));
            }
        }
        ranges
    }

    /// Relocated image bytes at a virtual address; absent for unbacked data.
    /// Chained rebases contain addresses. Unresolved chained imports contain zero;
    /// use `read_pointer` to retain their symbol names and byte addends.
    pub fn read_vaddr(&self, vaddr: u64, len: u64) -> Option<&[u8]> {
        self.virtual_offset(vaddr)
            .and_then(|offset| self.read(offset, len))
    }

    /// Reads an image-sized pointer, retaining unresolved imports and their addends.
    pub fn read_pointer(&self, address: u64) -> Option<Pointer<'_>> {
        if let Some(name) = self.imports.get(&address) {
            return Some(Pointer::Import {
                name,
                addend: self.import_addends.get(&address).copied().unwrap_or(0),
            });
        }
        let width = u64::from(vlk_arch::arch::pointer_bytes(self.isa));
        let Some(section) = self.section_at(address) else {
            return None;
        };
        let (Some(end), Some(section_end)) = (
            address.checked_add(width),
            section.vaddr.checked_add(section.size),
        ) else {
            return None;
        };
        if end > section_end {
            return None;
        }
        let Some(bytes) = self.read_vaddr(address, width) else {
            return None;
        };
        let little = match self.byte_order {
            Some(object::Endianness::Little) => true,
            Some(object::Endianness::Big) => false,
            None => return None,
        };
        Some(Pointer::Address(image_reads::unsigned(bytes, little)))
    }

    /// The landing pads inside `extent` or reached from calls in it, in
    /// address order, each with all its call ranges.
    pub fn landing_pads_of(&self, extent: std::ops::Range<u64>) -> Vec<(u64, Vec<(u64, u64)>)> {
        let sites = self.landing_sites.get_or_init(|| {
            let mut sites: Vec<_> = self
                .landing_pads
                .iter()
                .flat_map(|(&pad, sites)| sites.iter().map(move |&(from, to)| (from, to, pad)))
                .filter(|(from, to, _)| from < to)
                .collect();
            sites.sort_unstable();
            let mut furthest = 0;
            sites
                .into_iter()
                .map(|(from, to, pad)| {
                    furthest = furthest.max(to);
                    LandingSite {
                        from,
                        to,
                        pad,
                        furthest,
                    }
                })
                .collect()
        });
        let mut pads: std::collections::BTreeSet<u64> = self
            .landing_pads
            .range(extent.clone())
            .map(|(&pad, _)| pad)
            .collect();
        let before = sites.partition_point(|site| site.from < extent.end);
        pads.extend(
            sites[..before]
                .iter()
                .rev()
                .take_while(|site| extent.start < site.furthest)
                .filter(|site| extent.start < site.to)
                .map(|site| site.pad),
        );
        pads.into_iter()
            .map(|pad| (pad, self.landing_pads[&pad].clone()))
            .collect()
    }

    pub fn set_landing_pad(&mut self, pad: u64, sites: Vec<(u64, u64)>) {
        self.landing_pads.insert(pad, sites);
        self.landing_sites = Default::default();
    }

    /// Whether the unwind table has the stack pointer where it was on the
    /// function's entry at `pc`; `None` where no table covers `pc`.
    pub fn stack_at_entry(&self, pc: u64) -> Option<bool> {
        let rows = self.stack_rows.get_or_init(|| unwind::stack_rows(self));
        let Some(index) = rows.partition_point(|row| row.start <= pc).checked_sub(1) else {
            return None;
        };
        let row = rows[index];
        (pc < row.end).then_some(row.at_entry)
    }

    /// The bytes of arguments pushed for a call at `pc` that unwinding into a
    /// landing pad takes off the stack: none where no table covers `pc`.
    pub fn arguments_pushed_at(&self, pc: u64) -> u64 {
        let rows = self.stack_rows.get_or_init(|| unwind::stack_rows(self));
        rows.partition_point(|row| row.start <= pc)
            .checked_sub(1)
            .map(|index| rows[index])
            .filter(|row| pc < row.end)
            .map_or(0, |row| row.args_size)
    }

    pub fn fragment_at(&self, address: u64) -> Option<(u64, u64)> {
        self.fragments
            .range(..=address)
            .next_back()
            .filter(|(start, size)| address < start.saturating_add(**size))
            .map(|(start, size)| (*start, *size))
    }
}

/// The loaded section among `sections` that holds `vaddr`: an executable
/// one before others, and the smallest of those.
fn section_holding(sections: &[Section], vaddr: u64) -> Option<&Section> {
    sections
        .iter()
        .filter(|s| s.loaded && vaddr >= s.vaddr && vaddr < s.vaddr.saturating_add(s.size))
        .min_by_key(|s| (!s.executable, s.size))
}

pub fn upsert(
    functions: &mut BTreeMap<u64, Function>,
    addr: u64,
    name: Option<String>,
    size: Option<u64>,
    source: NameSource,
) {
    functions
        .entry(addr)
        .or_insert_with(|| Function {
            addr,
            size: None,
            size_estimated: false,
            name: None,
            aliases: Vec::new(),
            library: None,
            sources: Vec::new(),
        })
        .merge(name, size, source);
}

/// The sections `bytes` stores compressed, as ELF allows for those not
/// loaded, by name, each with its contents uncompressed.
fn uncompressed_sections(bytes: &[u8]) -> FxHashMap<String, Vec<u8>> {
    use object::{Object, ObjectSection};
    let mut found = FxHashMap::default();
    let Ok(file) = object::File::parse(bytes) else {
        return found;
    };
    for section in file.sections() {
        let Ok(compressed) = section.compressed_data() else {
            continue;
        };
        if !expands_to(
            compressed.format,
            compressed.data.len(),
            compressed.uncompressed_size,
        ) {
            continue;
        }
        if let (Ok(name), Ok(data)) = (section.name(), compressed.decompress()) {
            found.insert(name.to_owned(), data.into_owned());
        }
    }
    found
}

/// Whether `len` compressed bytes can expand to `size`. A header claiming
/// more than the format's largest ratio cannot be valid, and reserving that
/// much would only fail. A deflate stream writes at most 258 bytes for each
/// two bits; a zstd block of 4 bytes repeats one byte up to 128 KiB.
fn expands_to(format: object::CompressionFormat, len: usize, size: u64) -> bool {
    let ratio = match format {
        object::CompressionFormat::Zlib => 1032,
        object::CompressionFormat::Zstandard => 32 * 1024,
        _ => return false,
    };
    size <= (len as u64).saturating_mul(ratio)
}

#[cfg(test)]
mod tests;
