use std::collections::{BTreeMap, BTreeSet};

use vlk_base::target::{Format, Isa};
use vlk_loader::loader::Image;
use vlk_loader::loader::pe::{self, Headers};

use super::{Export, Module, Process, Runner, apis, crt, module_name};

/// The headers of the program's file, which must describe an image that can
/// be loaded.
fn headers(image: &Image) -> Result<Headers, String> {
    let headers = Headers::parse(image.input())?;
    if headers.width() != usize::from(vlk_arch::arch::pointer_bytes(image.isa)) {
        return Err("PE optional header does not match the architecture".to_owned());
    }
    let limit = if headers.wide { u64::MAX } else { 1 << 32 };
    let size = u64::from(headers.size);
    if headers.headers_size == 0
        || headers.headers_size > headers.size
        || u64::from(headers.headers_size) > super::super::HEAP_SIZE
        || headers.base.checked_add(size).is_none_or(|end| end > limit)
    {
        return Err("invalid PE image or header size".to_owned());
    }
    for (index, (address, length)) in headers.tables.iter().enumerate() {
        // Signatures are not loaded: theirs is a place in the file.
        if index != pe::SIGNATURES
            && *address != 0
            && u64::from(*address) + u64::from(*length) > size
        {
            return Err(format!("PE data directory {index} exceeds the image"));
        }
    }
    Ok(headers)
}

/// The bytes of the file from a relative address to the end of its section.
fn mapped(image: &Image, base: u64, address: u32) -> Option<&[u8]> {
    image.bytes_from(base.checked_add(address.into())?, u64::MAX)
}

fn put(bytes: &mut [u8], offset: usize, value: u64, width: usize) {
    bytes[offset..offset + width].copy_from_slice(&value.to_le_bytes()[..width]);
}

/// The size of an entry point of a modeled library.
pub const ENTRY: u64 = 16;

pub(crate) struct Layout {
    size: usize,
    entries: usize,
    addresses: usize,
    names: usize,
    ordinals: usize,
    library: usize,
    strings: usize,
}

/// The layout for `names`, with room for more entry points than they need.
fn layout(names: &BTreeSet<String>) -> Layout {
    let text: usize = names.iter().map(|name| name.len() + 1).sum();
    let addresses = 0x1100;
    let list = names.len().max(0x200);
    let ordinals = addresses + list * 8;
    let library = ordinals + list * 2;
    let strings = library + 0x100;
    let entries = (strings + text).next_multiple_of(0x1000).max(0x8000);
    Layout {
        size: (entries + (names.len() * 2).max(0x800) * ENTRY as usize).next_multiple_of(0x10000),
        entries,
        addresses,
        names: addresses + list * 4,
        ordinals,
        library,
        strings,
    }
}

fn synthetic_image(
    dll: &str,
    names: &BTreeSet<String>,
    width: usize,
) -> Result<(Vec<u8>, Layout), String> {
    if names.len() > usize::from(u16::MAX) {
        return Err("modeled DLL has more than 65535 exports".to_owned());
    }
    if dll.len() > 255 {
        return Err("modeled DLL name exceeds 255 bytes".to_owned());
    }
    let layout = layout(names);
    let mut bytes = vec![0; layout.size];
    bytes[..2].copy_from_slice(b"MZ");
    put(&mut bytes, 0x3c, 0x80, 4);
    bytes[0x80..0x84].copy_from_slice(b"PE\0\0");
    put(&mut bytes, 0x84, if width == 8 { 0x8664 } else { 0x14c }, 2);
    put(&mut bytes, 0x86, 1, 2);
    let optional_size = if width == 8 { 240 } else { 224 };
    put(&mut bytes, 0x94, optional_size, 2);
    put(&mut bytes, 0x96, 0x2002, 2);
    let optional = 0x98;
    put(
        &mut bytes,
        optional,
        if width == 8 { 0x20b } else { 0x10b },
        2,
    );
    put(&mut bytes, optional + 32, 0x1000, 4);
    put(&mut bytes, optional + 36, 0x200, 4);
    put(&mut bytes, optional + 56, layout.size as u64, 4);
    put(&mut bytes, optional + 60, 0x400, 4);
    put(&mut bytes, optional + 68, 3, 2);
    let directories = optional + if width == 8 { 112 } else { 96 };
    put(&mut bytes, directories - 4, 16, 4);
    put(&mut bytes, directories, 0x1000, 4);
    put(
        &mut bytes,
        directories + 4,
        (layout.entries - 0x1000) as u64,
        4,
    );
    let section = optional + optional_size as usize;
    bytes[section..section + 5].copy_from_slice(b".text");
    put(&mut bytes, section + 8, (layout.size - 0x1000) as u64, 4);
    put(&mut bytes, section + 12, 0x1000, 4);
    put(&mut bytes, section + 36, 0x6000_0020, 4);
    put(&mut bytes, 0x1010, 1, 4);
    put(&mut bytes, 0x100c, layout.library as u64, 4);
    bytes[layout.library..layout.library + dll.len()].copy_from_slice(dll.as_bytes());
    put(&mut bytes, 0x1014, names.len() as u64, 4);
    put(&mut bytes, 0x1018, names.len() as u64, 4);
    put(&mut bytes, 0x101c, layout.addresses as u64, 4);
    put(&mut bytes, 0x1020, layout.names as u64, 4);
    put(&mut bytes, 0x1024, layout.ordinals as u64, 4);
    let mut string = layout.strings;
    for (index, name) in names.iter().enumerate() {
        let end = string + name.len() + 1;
        put(
            &mut bytes,
            layout.addresses + index * 4,
            (layout.entries + index * ENTRY as usize) as u64,
            4,
        );
        put(&mut bytes, layout.names + index * 4, string as u64, 4);
        put(&mut bytes, layout.ordinals + index * 2, index as u64, 2);
        bytes[string..end - 1].copy_from_slice(name.as_bytes());
        bytes[layout.entries + index * ENTRY as usize] = 0xc3;
        string = end;
    }
    Ok((bytes, layout))
}

/// The image of a library that exports `names`, where its entry points begin and which one is at
/// the distance behind that.
pub fn library_of(names: &BTreeSet<String>, width: u8) -> Result<(Vec<u8>, u64), String> {
    let (bytes, layout) = synthetic_image("library.dll", names, usize::from(width))?;
    Ok((bytes, layout.entries as u64))
}

impl Runner<'_> {
    fn setup_store(&mut self, address: u64, value: u64, width: u8) {
        let bytes = &value.to_le_bytes()[..usize::from(width)];
        self.machine.memory.insert_all(address, bytes);
    }

    fn setup_bytes(&mut self, bytes: &[u8]) -> Result<u64, String> {
        let pointer = self.allocate(bytes.len() as u64);
        if pointer == 0 {
            return Err("Windows process state exceeds the heap capacity".to_owned());
        }
        self.machine.memory.insert_all(pointer, bytes);
        Ok(pointer)
    }

    fn setup_wide(&mut self, text: &str) -> Result<(u64, u16), String> {
        if text.contains('\0') {
            return Err("Windows process parameter contains NUL".to_owned());
        }
        let mut bytes = Vec::new();
        for unit in text.encode_utf16() {
            bytes.extend_from_slice(&unit.to_le_bytes());
            if bytes.len() > u16::MAX as usize - 2 {
                return Err("Windows process parameter exceeds UNICODE_STRING capacity".to_owned());
            }
        }
        let length = bytes.len() as u16;
        bytes.extend_from_slice(&[0, 0]);
        Ok((self.setup_bytes(&bytes)?, length))
    }

    fn setup_unicode(&mut self, address: u64, text: &str) -> Result<u64, String> {
        let (pointer, length) = self.setup_wide(text)?;
        let width = vlk_arch::arch::pointer_bytes(self.program.image().isa);
        self.setup_store(address, u64::from(length), 2);
        self.setup_store(address + 2, u64::from(length) + 2, 2);
        self.setup_store(address + u64::from(width), pointer, width);
        Ok(pointer)
    }

    /// Adds every function known of `dll` when calls without a model are
    /// passed over or none is expected: a program that finds its imports by
    /// walking the export names of a library then finds each of them.
    fn list_known_functions(&self, dll: &str, functions: &mut BTreeSet<String>) {
        if self.options.skip_calls || self.options.all_libraries {
            let known = vlk_prototypes::prototypes::exports::windows_exports(dll);
            functions.extend(known.map(str::to_owned));
        }
    }

    fn map_module(
        &mut self,
        dll: &str,
        functions: BTreeSet<String>,
        width: u8,
    ) -> Result<Module, String> {
        let (mut bytes, layout) = synthetic_image(dll, &functions, width as usize)?;
        let base = self.machine.space.map_zeroed(bytes.len() as u64, true)?;
        put(
            &mut bytes,
            0x98 + if width == 8 { 24 } else { 28 },
            base,
            width as usize,
        );
        for (offset, bytes) in (0u64..).step_by(64).zip(bytes.chunks(64)) {
            if bytes.iter().any(|byte| *byte != 0) {
                self.machine.memory.insert_all(base + offset, bytes);
            }
        }
        let mut module = Module {
            name: dll.to_owned(),
            path: format!("C:\\Windows\\System32\\{dll}"),
            base,
            size: layout.size as u64,
            entries: layout.entries as u64,
            exports: BTreeMap::new(),
        };
        for (index, name) in functions.into_iter().enumerate() {
            let address = base + module.entries + index as u64 * ENTRY;
            module.exports.insert(name, (address, index as u32 + 1));
        }
        Ok(module)
    }

    /// The base of a modeled image of `dll`, mapped now: a packed program
    /// loads the libraries of the program it holds by name.
    pub(in super::super) fn load_library(&mut self, dll: &str) -> Result<u64, String> {
        if self.windows_state().modules.len() >= 64 {
            return Err("more than 64 DLLs are loaded".to_owned());
        }
        let mut functions = apis(dll)
            .iter()
            .map(|(name, _)| (*name).to_owned())
            .collect();
        self.list_known_functions(dll, &mut functions);
        let width = vlk_arch::arch::pointer_bytes(self.machine.isa);
        let module = self.map_module(dll, functions, width)?;
        let base = module.base;
        let process = self
            .windows
            .as_mut()
            .expect("Windows setup precedes API calls");
        for (name, (address, _)) in &module.exports {
            process.exports.insert(
                *address,
                Export {
                    dll: dll.to_owned(),
                    name: name.clone(),
                },
            );
        }
        process.modules.push(module);
        Ok(base)
    }

    /// An address for the export `name` of the module at `index`, which
    /// its modeled image does not list: the image has room for more
    /// entry points than its export directory names.
    pub(in super::super) fn add_export(&mut self, index: usize, name: &str) -> Option<u64> {
        let process = self
            .windows
            .as_mut()
            .expect("Windows setup precedes API calls");
        let module = &mut process.modules[index];
        let position = module.exports.len() as u64;
        if position >= (module.size - module.entries) / ENTRY || name.is_empty() || name.len() > 255
        {
            return None;
        }
        let address = module.base + module.entries + position * ENTRY;
        module
            .exports
            .insert(name.to_owned(), (address, position as u32 + 1));
        process.exports.insert(
            address,
            Export {
                dll: module.name.clone(),
                name: name.to_owned(),
            },
        );
        self.machine.memory.insert(address, 0xc3);
        Some(address)
    }

    pub(in super::super) fn initialize_windows(&mut self) -> Result<(), String> {
        if self.program.image().format != Format::Pe
            || !matches!(self.program.image().isa, Isa::X86_64 | Isa::I386)
            || self.recovery.is_some()
        {
            return Ok(());
        }
        let header = headers(self.program.image())?;
        let tls = header
            .table(pe::THREAD_STORAGE)
            .map_or((0, 0), |(address, size)| {
                (header.base + u64::from(address), size.into())
            });
        let width = vlk_arch::arch::pointer_bytes(self.program.image().isa);
        self.machine
            .space
            .map(header.base, header.headers_size.into(), true)?;
        let bytes = self
            .program
            .image()
            .read(0, header.headers_size.into())
            .expect("validated PE headers");
        self.machine.memory.insert_all(header.base, bytes);
        let (modules, exports) = self.load_modules(&header, width)?;
        let peb = self.allocate(0x400);
        let ldr = self.allocate(0x80);
        let parameters = self.allocate(0x100);
        if peb == 0 || ldr == 0 || parameters == 0 {
            return Err("Windows process state allocation failed".to_owned());
        }
        self.setup_store(parameters, 0x100, 4);
        self.setup_store(parameters + 4, 0x100, 4);
        self.setup_store(parameters + 8, 1, 4);
        for (index, handle) in super::io::STANDARD.into_iter().enumerate() {
            let offset = if width == 8 { 0x20 } else { 0x18 };
            self.setup_store(
                parameters + offset + index as u64 * u64::from(width),
                handle,
                width,
            );
        }
        let teb = self.machine.space.tls_base;
        let stack_end = crate::eval::stack_top(self.program.image().isa) + 0x1000;
        for (address, value) in [
            (teb, if width == 4 { u64::from(u32::MAX) } else { 0 }),
            (teb + u64::from(width), stack_end),
            (teb + u64::from(width) * 2, stack_end - (1 << 20)),
            (teb + u64::from(width) * 6, teb),
            (teb + u64::from(width) * 12, peb),
            (teb + u64::from(width) * 8, 1000),
            (teb + u64::from(width) * 9, 1001),
            (peb + u64::from(width) * 2, header.base),
            (peb + u64::from(width) * 3, ldr),
            (peb + u64::from(width) * 4, parameters),
            (peb + u64::from(width) * 6, self.heap.base),
        ] {
            self.setup_store(address, value, width);
        }
        self.setup_store(
            peb + 2,
            u64::from(self.options.anti_analysis.debugger_present),
            1,
        );
        let flags = peb + if width == 8 { 0xbc } else { 0x68 };
        self.setup_store(flags, 0, 4);
        let memory = &mut self.machine.space;
        memory.watch_read(peb + 2, 1, "PEB.BeingDebugged");
        memory.watch_read(flags, 4, "PEB.NtGlobalFlag");
        self.setup_store(ldr, if width == 8 { 0x58 } else { 0x30 }, 4);
        self.setup_store(ldr + 4, 1, 1);
        self.setup_module_list(ldr, &modules, width)?;
        let image_name = parameters + if width == 8 { 0x60 } else { 0x38 };
        self.setup_unicode(image_name, &self.options.windows.image_path)?;
        let command_wide = self.setup_unicode(
            image_name + u64::from(width) * 2,
            &self.options.windows.command_line,
        )?;
        let command_ansi = if self.options.windows.command_line.is_ascii() {
            let mut bytes = self.options.windows.command_line.as_bytes().to_vec();
            bytes.push(0);
            self.setup_bytes(&bytes)?
        } else {
            0
        };
        let environment = self.setup_environment(parameters, width)?;
        let callbacks = self.setup_static_tls(tls, teb)?;
        let heap = self.setup_bytes(&[0; 64])?;
        self.setup_store(peb + if width == 8 { 0x30 } else { 0x18 }, heap, width);
        let registry = super::registry::contents(&self.options.windows.registry)?;
        self.windows = Some(Process {
            modules,
            exports,
            callbacks,
            detaching: false,
            crt_closed: false,
            crt_exiting: false,
            exit_handlers: Vec::new(),
            exception_active: false,
            overwritten: Vec::new(),
            protections: BTreeMap::new(),
            tls_directory: tls,
            threads: BTreeMap::new(),
            active_thread: None,
            teb,
            next_thread_id: 1002,
            command_line: [command_ansi, command_wide],
            environment_bytes: environment,
            environment_blocks: BTreeSet::new(),
            tls_used: [false; 64],
            heap,
            heap_blocks: BTreeMap::new(),
            virtual_allocations: BTreeMap::new(),
            file_handles: BTreeMap::new(),
            standard_handles: [true; 3],
            crt_output: [Vec::new(), Vec::new()],
            crt_buffering: [None, None],
            registry,
            registry_handles: BTreeMap::new(),
        });
        Ok(())
    }

    /// Maps a modelled module for each imported library and for the three
    /// system libraries, and points every import slot at its function. Returns
    /// the modules, the program first, and the functions by address.
    fn load_modules(
        &mut self,
        header: &Headers,
        width: u8,
    ) -> Result<(Vec<Module>, BTreeMap<u64, Export>), String> {
        let mut modules = vec![Module {
            name: module_name(&self.options.windows.image_path),
            path: self.options.windows.image_path.clone(),
            base: header.base,
            size: header.size.into(),
            // The program is no modeled image with entry points to add.
            entries: header.size.into(),
            exports: BTreeMap::new(),
        }];
        let mut names: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for dll in ["ntdll.dll", "kernel32.dll", "kernelbase.dll"] {
            names.insert(dll.to_owned(), BTreeSet::new());
        }
        let mut imports = BTreeMap::new();
        for (&slot, qualified) in &self.program.image().qualified_imports {
            let Some((dll, name)) = qualified.split_once('!') else {
                return Err(format!("invalid qualified import at 0x{slot:x}"));
            };
            let dll = module_name(dll);
            names
                .entry(dll.clone())
                .or_default()
                .insert(name.to_owned());
            imports.insert(slot, (dll, name.to_owned()));
        }
        if names.len() > 64 {
            return Err("PE imports more than 64 DLLs".to_owned());
        }
        if self.options.all_libraries {
            for (dll, _) in vlk_prototypes::prototypes::exports::windows_libraries() {
                names.entry(dll.to_owned()).or_default();
            }
        }
        let mut dlls = vec![
            "ntdll.dll".to_owned(),
            "kernel32.dll".to_owned(),
            "kernelbase.dll".to_owned(),
        ];
        for name in names.keys() {
            if !dlls.contains(name) {
                dlls.push(name.clone());
            }
        }
        let mut exports = BTreeMap::new();
        for dll in dlls {
            let mut functions = names.remove(&dll).expect("DLL import names");
            let table = apis(&dll);
            if crt(&dll) && dll != "msvcrt.dll" {
                for name in &functions {
                    // rand is exported but has no deterministic model.
                    if name != "rand" && !table.iter().any(|(export, _)| export == name) {
                        return Err(format!("unavailable Windows export {dll}!{name}"));
                    }
                }
            }
            for &(name, _) in table {
                functions.insert(name.to_owned());
            }
            self.list_known_functions(&dll, &mut functions);
            let module = self.map_module(&dll, functions, width)?;
            for (name, (address, _)) in &module.exports {
                exports.insert(
                    *address,
                    Export {
                        dll: dll.clone(),
                        name: name.clone(),
                    },
                );
            }
            modules.push(module);
        }
        for (slot, (dll, name)) in imports {
            let module = modules
                .iter()
                .find(|module| module.name == dll)
                .expect("created imported DLL");
            let address = module.exports[&name].0;
            if !self.machine.space.check(slot, u64::from(width), false) {
                return Err(format!("invalid IAT slot at 0x{slot:x}"));
            }
            self.setup_store(slot, address, width);
        }
        let main_exports = self.main_exports(header)?;
        modules[0].exports = main_exports;
        Ok((modules, exports))
    }

    fn setup_module_list(&mut self, ldr: u64, modules: &[Module], width: u8) -> Result<(), String> {
        let mut entries = Vec::new();
        for module in modules {
            let entry = self.allocate(0x100);
            if entry == 0 {
                return Err("Windows loader entry allocation failed".to_owned());
            }
            self.setup_store(entry + u64::from(width) * 6, module.base, width);
            self.setup_store(entry + u64::from(width) * 8, module.size, 4);
            let full = entry + if width == 8 { 0x48 } else { 0x24 };
            self.setup_unicode(full, &module.path)?;
            let basename = module
                .path
                .rsplit(['\\', '/'])
                .next()
                .unwrap_or(&module.path);
            self.setup_unicode(full + u64::from(width) * 2, basename)?;
            entries.push(entry);
        }
        // The program is not in the list by order of initialization, where a
        // library follows the ones it needs.
        let mut initialized: Vec<usize> = (1..modules.len()).collect();
        initialized.sort_by_key(|&index| match modules[index].name.as_str() {
            "ntdll.dll" => 0,
            "kernelbase.dll" => 1,
            "kernel32.dll" => 2,
            _ => 3,
        });
        let loaded: Vec<usize> = (0..modules.len()).collect();
        for (list, order) in (0u64..).zip([&loaded, &loaded, &initialized]) {
            let head = ldr + if width == 8 { 0x10 } else { 0xc } + list * u64::from(width) * 2;
            let links: Vec<u64> = order
                .iter()
                .map(|&index| entries[index] + list * u64::from(width) * 2)
                .collect();
            self.setup_store(head, links[0], width);
            self.setup_store(
                head + u64::from(width),
                *links.last().expect("system libraries"),
                width,
            );
            for (index, &link) in links.iter().enumerate() {
                self.setup_store(link, links.get(index + 1).copied().unwrap_or(head), width);
                self.setup_store(
                    link + u64::from(width),
                    if index == 0 { head } else { links[index - 1] },
                    width,
                );
            }
        }
        Ok(())
    }

    fn setup_environment(&mut self, parameters: u64, width: u8) -> Result<Vec<u8>, String> {
        let mut environment = Vec::new();
        let mut variables = BTreeMap::new();
        for (name, value) in &self.options.windows.environment {
            if name.is_empty() || name.contains(['\0', '=']) || value.contains('\0') {
                return Err("invalid Windows environment variable".to_owned());
            }
            if variables
                .insert(name.to_uppercase(), (name, value))
                .is_some()
            {
                return Err("duplicate case-insensitive Windows environment variable".to_owned());
            }
        }
        for (_, (name, value)) in variables {
            for unit in format!("{name}={value}").encode_utf16().chain([0]) {
                environment.extend_from_slice(&unit.to_le_bytes());
                if environment.len() as u64 > super::super::HEAP_SIZE {
                    return Err("Windows environment exceeds 16 MiB".to_owned());
                }
            }
        }
        if environment.is_empty() {
            environment.extend_from_slice(&[0, 0]);
        }
        environment.extend_from_slice(&[0, 0]);
        let environment_pointer = self.setup_bytes(&environment)?;
        self.setup_store(
            parameters + if width == 8 { 0x80 } else { 0x48 },
            environment_pointer,
            width,
        );
        Ok(environment)
    }

    fn image_word(&self, address: u64, width: u8) -> Result<u64, String> {
        let Some(bytes) = self.program.image().read_vaddr(address, u64::from(width)) else {
            return Err(format!("missing PE data at 0x{address:x}"));
        };
        Ok(self.program.image().value(bytes))
    }

    fn main_exports(&self, header: &Headers) -> Result<BTreeMap<String, (u64, u32)>, String> {
        let image = self.program.image();
        let bytes = |address| mapped(image, header.base, address);
        // A packed program has restored its directory only once it runs.
        let table = header.table(pe::EXPORTS);
        let Some(table) = table.filter(|(start, _)| bytes(*start).is_some()) else {
            return Ok(BTreeMap::new());
        };
        let exports = pe::exports(&bytes, table)?;
        Ok(exports
            .into_iter()
            .filter(|export| export.address < header.size)
            .map(|export| {
                let address = header.base + u64::from(export.address);
                (export.name, (address, export.ordinal))
            })
            .collect())
    }

    pub(super) fn setup_static_tls(
        &mut self,
        tls: (u64, u64),
        teb: u64,
    ) -> Result<Vec<u64>, String> {
        let (directory, size) = tls;
        if directory == 0 {
            return Ok(Vec::new());
        }
        let width = vlk_arch::arch::pointer_bytes(self.program.image().isa);
        if size < u64::from(width) * 4 + 8 {
            return Err("truncated PE TLS directory".to_owned());
        }
        let start = self.image_word(directory, width)?;
        let end = self.image_word(directory + u64::from(width), width)?;
        let index = self.image_word(directory + u64::from(width) * 2, width)?;
        let callbacks = self.image_word(directory + u64::from(width) * 3, width)?;
        let zero = self.image_word(directory + u64::from(width) * 4, 4)?;
        let Some(length) = end.checked_sub(start) else {
            return Err("PE TLS template ends before its start".to_owned());
        };
        let Some(size) = length
            .checked_add(zero)
            .filter(|size| *size <= super::super::HEAP_SIZE)
        else {
            return Err("PE TLS data exceeds 16 MiB".to_owned());
        };
        let flags = self.image_word(directory + u64::from(width) * 4 + 4, 4)?;
        let alignment = (flags >> 20) & 15;
        if alignment == 15 {
            return Err("invalid PE TLS alignment".to_owned());
        }
        let alignment = if alignment == 0 {
            16
        } else {
            1u64 << (alignment - 1)
        };
        let Some(aligned) = self.heap.next.checked_add(alignment - 1) else {
            return Err("PE TLS alignment overflows".to_owned());
        };
        self.heap.next = aligned & !(alignment - 1);
        let data = self.allocate(size);
        let vector = self.allocate(64 * u64::from(width));
        if data == 0 || vector == 0 {
            return Err("PE TLS allocation failed".to_owned());
        }
        if length != 0 {
            let Some(bytes) = self.program.image().read_vaddr(start, length) else {
                return Err("PE TLS template is not mapped".to_owned());
            };
            for (offset, &byte) in bytes.iter().enumerate() {
                self.machine.memory.insert(data + offset as u64, byte);
            }
        }
        if !self.machine.space.check(index, 4, true) {
            return Err(format!("invalid PE TLS index at 0x{index:x}"));
        }
        if self.windows.is_none() {
            self.setup_store(index, 0, 4);
        }
        self.setup_store(vector, data, width);
        self.setup_store(teb + u64::from(width) * 11, vector, width);
        let mut addresses = Vec::new();
        if callbacks == 0 {
            return Ok(addresses);
        }
        for offset in 0..128u64 {
            let Some(at) = callbacks.checked_add(offset * u64::from(width)) else {
                return Err("PE TLS callback table overflows".to_owned());
            };
            let address = self.image_word(at, width)?;
            if address == 0 {
                return Ok(addresses);
            }
            if !self.program.image().is_code(address) {
                return Err(format!(
                    "PE TLS callback at 0x{address:x} is not executable"
                ));
            }
            addresses.push(address);
        }
        Err("PE TLS callback table exceeds 128 entries".to_owned())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_library_keeps_its_name_beside_all_its_exports() {
        for count in [1, 384, 385, 512, 513, 4096] {
            let names: BTreeSet<String> = (0..count).map(|index| format!("f{index}")).collect();
            let (bytes, layout) = synthetic_image("library.dll", &names, 8).expect("an image");
            let text = |start: usize| {
                let length = bytes[start..].iter().position(|byte| *byte == 0);
                std::str::from_utf8(&bytes[start..start + length.expect("an end")]).expect("a name")
            };
            assert_eq!(text(layout.library), "library.dll", "{count}");
            for (index, name) in names.iter().enumerate() {
                let entry = layout.names + index * 4;
                let start = u32::from_le_bytes(bytes[entry..entry + 4].try_into().expect("a word"));
                assert_eq!(text(start as usize), name, "{count}");
                let ordinal = layout.ordinals + index * 2;
                assert_eq!(bytes[ordinal..ordinal + 2], (index as u16).to_le_bytes());
            }
        }
    }
}
