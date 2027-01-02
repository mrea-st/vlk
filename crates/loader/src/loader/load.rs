use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeMap;
use std::ops::Bound;
use std::path::Path;

use object::read::{File as ObjFile, Object, ObjectSection, ObjectSegment, ObjectSymbol};
use vlk_base::error::{Error, Result};
use vlk_base::target::{Format, Isa};

use super::discover::{self, Scan, estimate_sizes};
use super::float_abi;
use super::image::{Mips, Relocated, compressed_sections};
use super::sections::CodeSections;
use super::{
    Architecture, ArmMode, Function, Image, NameSource, RawOptions, Section, Source, Unread, upsert,
};
use super::{
    argument_stubs, bytes, classes, codeview, container, dyld_cache, img4, input, linkage, macho,
    objc, packed, pe, plt, relocate, seh, swift, symbols, universal, unwind,
};

pub(crate) fn limited_exports<T>(exports: impl Iterator<Item = T>) -> impl Iterator<Item = T> {
    exports.take(MAX_EXPORTS)
}

/// Upper bound on export entries read from one file; a cyclic or self-sharing export trie
/// would otherwise be walked for ever.
pub(crate) const MAX_EXPORTS: usize = 1 << 20;

/// Loads a normal or explicitly described raw image. `restore` may put back what an
/// earlier load found and return true, and the rest of loading is then left out.
pub fn load(
    source: &Source,
    arch: Option<Architecture>,
    member: Option<&str>,
    raw: Option<&RawOptions>,
    scan: &dyn Fn(Isa) -> Option<&'static dyn Scan>,
    restore: impl FnOnce(&mut Image) -> bool,
) -> Result<Image> {
    if let Some(raw) = raw {
        if arch.is_some() {
            return Err(Error::Raw(
                "raw and Mach-O architecture options conflict".to_owned(),
            ));
        }
        if member.is_some() {
            return Err(Error::Raw(
                "raw and archive member options conflict".to_owned(),
            ));
        }
        return input::load_raw(source, raw, scan, restore);
    }
    let input = Input::read(source, member, packed::Fallback::Refuse, scan)?;
    load_input(source, input, arch, scan, restore)
}

/// Loads what was taken out of `source`, as [`load`] does.
pub fn load_input(
    source: &Source,
    file: Input,
    arch: Option<Architecture>,
    scan: &dyn Fn(Isa) -> Option<&'static dyn Scan>,
    restore: impl FnOnce(&mut Image) -> bool,
) -> Result<Image> {
    let Input {
        input,
        digest: input_digest,
        packing,
        recovered,
        container,
        outside,
        fileset,
    } = file;
    if super::wasm::is_module(&input) {
        if arch.is_some() {
            return Err(Error::Architecture(
                "a WebAssembly module has no architectures to select".to_owned(),
            ));
        }
        let mut image = super::wasm::load(source.name(), &input, input_digest, restore)?;
        image.container = container;
        return Ok(image);
    }
    let input = match super::segments::with_sections(&input, scan) {
        Some(rebuilt) => bytes::Bytes::from(rebuilt),
        None => input,
    };
    let (bytes, slices, slice_offset) = universal::select(&input, arch)?;
    let Some(mut slice) = input.slice(slice_offset, bytes.len()) else {
        return Err(Error::Architecture(
            "selected slice is outside the input".to_owned(),
        ));
    };
    // The slice alone can be changed where it is.
    drop(input);
    let object_error = |cause| Error::Object {
        path: source.name().to_owned(),
        source: cause,
    };
    let kind = match object::FileKind::parse(&*slice) {
        Ok(kind) => kind,
        Err(source) => return Err(object_error(source)),
    };
    let mut unread = Unread::default();
    let mut chained = macho::fixups::Resolved::default();
    if kind == object::FileKind::MachO64 {
        chained = match ObjFile::parse(&*slice) {
            Ok(file) => macho::fixups::resolve(&file, &mut unread),
            Err(source) => return Err(object_error(source)),
        };
        if !chained.pointers.is_empty() {
            chained.write(&mut slice);
        }
    }
    let bytes: &[u8] = &slice;
    let file = match ObjFile::parse(bytes) {
        Ok(file) => file,
        Err(source) => return Err(object_error(source)),
    };
    if elf_v1(&file) {
        return Err(Error::Architecture(
            "64-bit PowerPC code under the ELF v1 ABI is not supported".to_owned(),
        ));
    }
    let bases = relocate::layout(&file);
    let externals = externals(&file, &bases, bytes);
    // The table past the places of what other modules define.
    let got = relocate::got::build(
        &file,
        &bases,
        &externals,
        externals
            .end()
            .checked_next_multiple_of(16)
            .unwrap_or(u64::MAX),
    );
    let mut relocated = std::borrow::Cow::Borrowed(bytes);
    let arm_be32 = relocate::arm_be32(&file);
    if arm_be32 {
        relocate::arm_be32_to_be8(&file, &mut relocated);
    }
    let relocate::Applied {
        addresses: mut relocated_addresses,
        mut unresolved,
    } = relocate::apply(
        &file,
        &bases,
        &externals,
        &got,
        |section, offset, relocation| branch_or_table(&file, bytes, section, offset, relocation),
        &mut relocated,
    );
    relocated_addresses.extend(&got.places);
    let filled = relocate::fill_pointers(
        &file,
        &bases,
        plt::pointers_to_fill(&file),
        &mut relocated,
        &mut relocated_addresses,
    );
    // A MIPS object: its table follows the file's bytes.
    let mips_table = relocate::apply_mips(
        &file,
        &bases,
        &externals,
        &mut relocated_addresses,
        &mut unresolved,
        &mut relocated,
    );
    let thread_functions = relocate::thread::fill_descriptors(&file, &bases, &mut relocated);
    let thread_descriptors = relocate::thread::descriptors(&file, &externals);
    let mips_table_offset = relocated.len() as u64;
    if let Some(table) = &mips_table {
        relocated.to_mut().extend_from_slice(&table.bytes);
    }
    let got_offset = relocated.len() as u64;
    if !got.bytes.is_empty() {
        relocated.to_mut().extend_from_slice(&got.bytes);
    }
    let unknown_places = relocate::apply_dynamic(&file, &mut relocated);
    // Packing hides the relocations of the code it packs.
    let complete = packing.is_none() && moves(&file);

    let mut sections = Vec::new();
    let load_segments = elf_load_segments(&file, bytes, slice_offset);
    sections.extend(file_sections(&file, &bases, slice_offset));
    sections.extend(outside.sections);
    sections.extend(outside.copies);

    if !got.bytes.is_empty() {
        sections.push(Section {
            name: ".got".to_owned(),
            vaddr: got.start,
            size: got.bytes.len() as u64,
            file_offset: got_offset.checked_add(slice_offset),
            file_size: got.bytes.len() as u64,
            executable: false,
            loaded: true,
            read_only: true,
        });
    }
    if let Some(table) = &mips_table {
        sections.push(Section {
            name: ".got".to_owned(),
            vaddr: table.address,
            size: table.bytes.len() as u64,
            file_offset: mips_table_offset.checked_add(slice_offset),
            file_size: table.bytes.len() as u64,
            executable: false,
            loaded: true,
            read_only: true,
        });
    }

    let BranchRelocations {
        fields: relocated_fields,
        mut relocations,
        relocation_symbols,
        outside: outside_symbols,
        unplaced,
    } = branch_relocations(&file, &bases, &got, bytes, &mut unresolved, &mut sections);
    let decoder = scan(isa_of(file.architecture())).and_then(Scan::decoder);
    let stubs = plt::stubs(&file, decoder);
    let local_stubs = plt::local_stubs(&file, &stubs);
    relocations.extend(plt::local_branches(&file, &local_stubs, decoder));

    let (mut data_symbols, mut data_sizes) = data_symbols(&file, &bases);
    if let Some((first, _)) = externals.named.first() {
        sections.push(Section {
            name: ".extern".to_owned(),
            vaddr: *first,
            size: externals.named.len() as u64 * externals.size,
            file_offset: None,
            file_size: 0,
            executable: false,
            loaded: true,
            read_only: false,
        });
    }
    let mut import_slots = Vec::new();
    for (place, name) in &externals.named {
        // The word through which a Windows object reaches what a library exports.
        if file.format() == object::BinaryFormat::Coff
            && let Some(name) = name.strip_prefix("__imp_")
        {
            import_slots.push((*place, c_name(&file, name).unwrap_or(name).to_owned()));
            continue;
        }
        data_symbols
            .entry(*place)
            .or_insert_with(|| c_name(&file, name).unwrap_or(name).to_owned());
        data_sizes.entry(*place).or_insert(externals.extent());
    }

    let end = sections
        .iter()
        .map(|section| section.vaddr.saturating_add(section.size));
    if let Some(start) = end
        .max()
        .and_then(|end| end.checked_next_multiple_of(0x1000))
        && !unplaced.is_empty()
    {
        let size = unplaced.len() as u64 * 16;
        for (place, (name, fields)) in (start..).step_by(16).zip(unplaced) {
            relocations.extend(fields.into_iter().map(|field| (field, place)));
            data_symbols.insert(place, name);
        }
        sections.push(Section {
            name: ".unresolved".to_owned(),
            vaddr: start,
            size,
            file_offset: None,
            file_size: 0,
            executable: false,
            loaded: true,
            read_only: false,
        });
    }

    let arm = isa_of(file.architecture()) == Isa::Arm32;
    let thumb_only = arm && float_abi::thumb_only(&file);
    let mut arm_modes = if arm {
        arm_modes(&file, &bases, thumb_only)
    } else {
        BTreeMap::new()
    };
    let mut functions = symbol_functions(&file, &bases, arm, stubs, outside_symbols);
    for (address, name) in outside.data {
        data_symbols.entry(address).or_insert(name);
    }
    for (address, name, size) in outside.functions {
        upsert(&mut functions, address, Some(name), size, NameSource::Plt);
    }
    let (modules, scope) = match fileset {
        Some(fileset) => {
            for symbol in fileset.symbols {
                if symbol.code {
                    upsert(
                        &mut functions,
                        symbol.address,
                        Some(symbol.name),
                        None,
                        NameSource::Symtab,
                    );
                } else {
                    data_symbols.entry(symbol.address).or_insert(symbol.name);
                }
            }
            (fileset.modules, fileset.scope)
        }
        None => (Vec::new(), None),
    };
    let entry = entry_point(&file, kind, arm, &mut functions);
    if let Some(entry) = entry.filter(|_| arm && !thumb_only) {
        arm_modes.entry(entry).or_insert(if file.entry() & 1 == 0 {
            ArmMode::Arm
        } else {
            ArmMode::Thumb
        });
    }

    retain_code_functions(&sections, &mut functions);
    estimate_sizes(&sections, &mut functions);

    let codeview = codeview::read(source.file(), &file, &bases, &mut unread);
    // A public symbol in code that is no function is a label.
    let code = CodeSections::of(&sections);
    for symbol in codeview.symbols() {
        if !symbol.function && code.at(symbol.address).is_none() {
            data_symbols
                .entry(symbol.address)
                .or_insert_with(|| symbol.name.clone());
        }
    }
    let configuration = load_configuration(&file);
    if let Some(cookie) = configuration.as_ref().and_then(|found| found.cookie) {
        data_symbols
            .entry(cookie)
            .or_insert_with(|| "__security_cookie".to_owned());
    }
    let stripped = !functions
        .values()
        .any(|function| function.name.is_some() && function.sources.contains(&NameSource::Symtab));
    let (literal_sections, literal_relocations) = literal_regions(&file, &bases, &unresolved);
    let mut constant_sections = constant_regions(&file, &bases);
    constant_sections.extend(filled);
    // What the table holds is known: nothing writes it.
    if !got.bytes.is_empty() {
        constant_sections.push(got.start..got.start.saturating_add(got.bytes.len() as u64));
    }
    let uncompressed = compressed_sections(&file, &mut unread);
    let mut image = Image {
        uncompressed,
        input_digest,
        debug_path: source.file().and_then(|path| debug_path(path, bytes)),
        slices,
        slice_offset,
        codeview,
        format: format_of(kind),
        packing,
        recovered,
        container,
        isa: isa_of(file.architecture()),
        global_pointer: relocate::toc_base(&file, &bases).or_else(|| {
            file.symbols()
                .find(|symbol| matches!(symbol.name(), Ok("__global_pointer$" | "_gp" | ".TOC.")))
                .map(|symbol| symbol.address())
                .or_else(|| plt::powerpc_table(&file))
                .or_else(|| {
                    let powerpc = file.architecture() == object::Architecture::PowerPc;
                    (powerpc && !got.bytes.is_empty()).then_some(got.address)
                })
        }),
        arm_modes,
        thumb_only,
        android: file.section_by_name(".note.android.ident").is_some(),
        literal_sections,
        literal_relocations,
        constant_sections,
        byte_order: Some(if file.is_little_endian() {
            object::Endianness::Little
        } else {
            object::Endianness::Big
        }),
        arm_be8: arm
            && (arm_be32
                || matches!(file.flags(), object::FileFlags::Elf { e_flags, .. }
                    if e_flags.contains(object::elf::EF_ARM_BE8))),
        powerpc_elfv2: file.architecture() == object::Architecture::PowerPc64
            && (file.is_little_endian()
                || matches!(file.flags(), object::FileFlags::Elf { e_flags, .. }
                    if e_flags.ppc64_abi() == 2)),
        float_abi: float_abi::of(&file),
        long_double: float_abi::long_double(&file, isa_of(file.architecture()), format_of(kind)),
        mips: mips(&file),
        x87_precision: None,
        entry,
        base: relative_base(&file),
        exception_directory: seh::directory(&file),
        stripped,
        bytes: match relocated {
            std::borrow::Cow::Owned(bytes) => bytes::Bytes::from(bytes),
            std::borrow::Cow::Borrowed(_) => slice.clone(),
        },
        sections: sections.into(),
        load_segments: load_segments.into(),
        functions,
        data_symbols,
        data_sizes,
        undefined: externals.start..externals.end(),
        objc_selector_base: outside.selector_base,
        modules,
        scope,
        local_stubs: local_stubs
            .into_iter()
            .map(|(stub, target)| (stub, physical(target, arm)))
            .collect(),
        global_functions: global_functions(&file, &bases, arm),
        relocations,
        relocation_symbols,
        relocated: Relocated {
            addresses: relocated_addresses,
            complete,
            fields: relocated_fields,
            ..Relocated::default()
        },
        unresolved_relocations: unresolved,
        unread,
        relocatable: file.kind() == object::ObjectKind::Relocatable,
        imports: plt::imports(&file).into_iter().collect(),
        qualified_imports: plt::qualified_imports(&file),
        import_names: std::sync::OnceLock::new(),
        local_table: plt::mips_local_entries(&file),
        unknown_places,
        ..Image::code_image(Isa::Unsupported, 0, bytes::Bytes::from(Vec::new()))
    };

    let pointers = chained.pointers.iter().map(|(_, value)| *value);
    let mut pointed: Vec<u64> = pointers
        .chain(image.relocated.addresses.values().copied())
        .collect();
    for field in loader_relocations(&file) {
        if let Some(bytes) =
            image.read_vaddr(field, u64::from(vlk_arch::arch::pointer_bytes(image.isa)))
        {
            let address = image.value(bytes);
            if image.is_code(field) {
                image.relocated.addresses.insert(field, address);
            }
            pointed.push(address);
        }
    }
    image.relocated.pointed = pointed.into_iter().collect();
    image.imports.extend(import_slots);
    image.imports.extend(got.imports);
    image.fill_at_load(got.open);
    image.imports.extend(thread_functions);
    image.add_thread_descriptors(thread_descriptors);
    image.imports.extend(outside.pointers);
    if let Some(table) = mips_table {
        image.global_pointer = Some(table.global_pointer);
        image.imports.extend(table.imports);
        image.outside_calls.extend(table.outside_calls);
        image.fill_at_load(table.open);
    }
    // Instructions show what their fields hold; data does not.
    for &place in image.unresolved_relocations.keys() {
        if image
            .sections
            .at(place)
            .is_some_and(|section| !section.executable)
        {
            image.unread.hide(place..place.saturating_add(1));
        }
    }
    if let Some(configuration) = &configuration {
        for &(slot, guard) in &configuration.guards {
            // Only x64 code hands its target over in `rax`.
            let known = guard == pe::Guard::Check || image.isa == Isa::X86_64;
            if known
                && let Some(super::Pointer::Address(routine)) = image.read_pointer(slot)
                && image.is_code(physical(routine, arm))
            {
                image.guards.push((slot, routine, guard));
            }
        }
    }
    find_global_pointer(&mut image, scan);
    if let Some(scan) = scan(image.isa) {
        let mut codeview = std::mem::take(&mut image.codeview);
        codeview.find_frame_registers(&image, scan);
        image.codeview = codeview;
    }
    image.x87_precision = super::x87::on_entry(
        &image,
        file.kind() == object::ObjectKind::Executable,
        scan(image.isa).map(|scan| scan as &dyn Scan),
    );
    for (address, (name, addend)) in plt::macho_bindings(&file) {
        if let std::collections::btree_map::Entry::Vacant(slot) = image.imports.entry(address) {
            slot.insert(name);
            image.import_addends.insert(address, addend);
        }
    }
    for (address, binding) in chained.bindings {
        image.imports.insert(address, binding.name);
        image.import_addends.insert(address, binding.addend);
    }
    for (stub, target) in plt::bound_stubs(&file, &image) {
        image.local_stubs.entry(stub).or_insert(target);
    }
    let mut messages = argument_stubs::of_file(&file, &image);
    messages.extend(outside.messages);
    argument_stubs::add(&mut image, messages);
    argument_stubs::find_variants(&mut image);
    image.import_libraries = linkage::libraries(&file, &image.imports, &image.qualified_imports);
    image.exports = linkage::exports(&file)
        .into_iter()
        .map(|address| physical(address, arm))
        .collect();
    if restore(&mut image) {
        return Ok(image);
    }
    let scan = scan(image.isa);
    discover(&mut image, &file, scan);
    if let Some(scan) = scan
        && !got.outside.is_empty()
    {
        for entry in scan.called_entries(&mut image, &got.outside) {
            if let Some(name) = got.outside.get(&entry) {
                image.imports.insert(entry, name.clone());
            }
        }
    }
    Ok(image)
}

/// What was taken out of a file to load.
pub struct Input {
    input: bytes::Bytes,
    digest: bytes::Digest,
    packing: Option<packed::Report>,
    recovered: Option<Vec<u8>>,
    container: Option<container::Container>,
    /// What a dyld shared cache image reaches in the cache's other images.
    outside: dyld_cache::Outside,
    /// What a kernel collection's entries hold beside the rebuilt file.
    fileset: Option<Fileset>,
}

struct Fileset {
    symbols: Vec<macho::fileset::Symbol>,
    modules: Vec<super::Module>,
    scope: Option<usize>,
}

impl Input {
    /// Reads `source`, takes the member out of an archive or a dyld
    /// shared cache and, when it is packed, unpacks it. The digest is of the
    /// file's bytes as read, or for a cache of the image taken out of it.
    pub fn read(
        source: &Source,
        member: Option<&str>,
        fallback: packed::Fallback,
        scan: &dyn Fn(Isa) -> Option<&'static dyn Scan>,
    ) -> Result<Self> {
        if dyld_cache::is_cache(source) {
            let rebuilt = dyld_cache::open(source, member, scan)?;
            return Ok(Self {
                input: bytes::Bytes::from(rebuilt.bytes),
                digest: rebuilt.digest.into(),
                packing: None,
                recovered: None,
                container: Some(rebuilt.container),
                outside: rebuilt.outside,
                fileset: None,
            });
        }
        let input = source.read()?;
        let digest = match source {
            // The bytes would stay in memory for it alone.
            Source::File(_) => input.digest().get().into(),
            Source::Memory { .. } => input.digest(),
        };
        select_input(input, digest, member, fallback)
    }

    /// The name of the slice loading takes for `arch`, when this is a universal
    /// Mach-O file.
    #[must_use]
    pub fn slice_name(&self, arch: Option<Architecture>) -> Option<String> {
        let (_, slices, offset) = universal::select(&self.input, arch).ok()?;
        slices
            .into_iter()
            .find(|slice| slice.offset == offset)
            .map(|slice| slice.arch)
    }
}

/// Takes the member out of an archive in memory, and unpacks it.
fn select_input(
    mut input: bytes::Bytes,
    input_digest: bytes::Digest,
    member: Option<&str>,
    fallback: packed::Fallback,
) -> Result<Input> {
    let mut image4 = None;
    if let Some((bytes, container)) = img4::payload(&input)? {
        input = bytes::Bytes::from(bytes);
        image4 = Some(container);
    }
    if macho::fileset::is_fileset(&input) {
        let mut file = read_fileset(&input, input_digest, member)?;
        file.container = file.container.or(image4);
        return Ok(file);
    }
    let (input, container) = match container::select(&input, member)? {
        Some((bytes, container)) => (bytes::Bytes::from(bytes), Some(container)),
        None => (input, image4),
    };
    let mut packing = packed::detect(&input);
    let recovered = match &mut packing {
        Some(report) => packed::unpack(&input, report, fallback)?,
        None => None,
    };
    let input = match &recovered {
        Some(recovered) => bytes::Bytes::from(recovered.clone()),
        None => {
            packing = None;
            input
        }
    };
    Ok(Input {
        input,
        digest: input_digest,
        packing,
        recovered,
        container,
        outside: dyld_cache::Outside::default(),
        fileset: None,
    })
}

/// A kernel collection rebuilt as one image. `member`, the id of one of
/// its entries, limits listings to that entry.
fn read_fileset(input: &[u8], digest: bytes::Digest, member: Option<&str>) -> Result<Input> {
    let rebuilt = macho::fileset::rebuild(input).map_err(Error::KernelCollection)?;
    let modules: Vec<super::Module> = rebuilt
        .entries
        .into_iter()
        .map(|entry| super::Module {
            name: entry.id,
            ranges: entry.ranges,
        })
        .collect();
    let names: Vec<String> = modules.iter().map(|module| module.name.clone()).collect();
    let (scope, container) = match member {
        None => (None, None),
        Some(member) => {
            let Some(scope) = names.iter().position(|name| name == member) else {
                return Err(Error::Member(format!(
                    "no entry \"{member}\" in the kernel collection; entries: {}",
                    names.join(", ")
                )));
            };
            let container = container::Container {
                format: "kernel collection",
                member: member.to_owned(),
                members: names,
                notes: vec![
                    "the whole collection is loaded; listings keep to the entry".to_owned(),
                ],
            };
            (Some(scope), Some(container))
        }
    };
    Ok(Input {
        input: bytes::Bytes::from(rebuilt.bytes),
        digest,
        packing: None,
        recovered: None,
        container,
        outside: dyld_cache::Outside::default(),
        fileset: Some(Fileset {
            symbols: rebuilt.symbols,
            modules,
            scope,
        }),
    })
}

/// Makes a section for each loadable segment of an ELF file. A loader maps whole pages, so
/// it is rounded out to them unless the segment has another place in its page than in that
/// of the file: then only a copy can put it there. Other formats have none.
fn elf_load_segments(file: &ObjFile, bytes: &[u8], slice_offset: u64) -> Vec<Section> {
    let mut load_segments = Vec::new();
    if file.format() == object::BinaryFormat::Elf {
        for segment in file.segments() {
            let object::SegmentFlags::Elf { p_flags, .. } = segment.flags() else {
                continue;
            };
            let start = segment.address();
            if segment.size() == 0 {
                continue;
            }
            let Some(end) = start.checked_add(segment.size()) else {
                continue;
            };
            let Some(page_end) = end.checked_add(4095).map(|end| end & !4095) else {
                continue;
            };
            let (offset, size) = segment.file_range();
            if size > segment.size() {
                continue;
            }
            let paged = offset & 4095 == start & 4095;
            let (prefix, page_end) = if paged {
                (start & 4095, page_end)
            } else {
                (0, end)
            };
            let offset = offset - prefix;
            let Some(file_size) = size.checked_add(prefix) else {
                continue;
            };
            let Some(file_offset) = offset.checked_add(slice_offset) else {
                continue;
            };
            let page_start = start - prefix;
            // BSS clears the file tail; without BSS the remaining file-page bytes
            // are still visible, up to the end of the file.
            let file_size = if paged && size == segment.size() {
                (bytes.len() as u64)
                    .saturating_sub(offset)
                    .min(page_end - page_start)
            } else {
                file_size
            };
            load_segments.push(Section {
                name: "PT_LOAD".to_owned(),
                vaddr: page_start,
                size: page_end - page_start,
                file_offset: Some(file_offset),
                file_size,
                executable: p_flags & object::elf::PF_X == object::elf::PF_X,
                loaded: true,
                read_only: p_flags & object::elf::PF_W != object::elf::PF_W,
            });
        }
    }
    load_segments
}

/// Makes a section for each section of the file, placed where `bases` puts
/// it, leaving out those that would run past the end of the address space.
fn file_sections(file: &ObjFile, bases: &relocate::Bases, slice_offset: u64) -> Vec<Section> {
    let relocated = read_only_once_relocated(file);
    let mut sections = Vec::new();
    for section in file.sections() {
        // The other fields of such a header have no meaning.
        if let object::SectionFlags::Elf { sh_type, .. } = section.flags()
            && sh_type == object::elf::SHT_NULL
        {
            continue;
        }
        let vaddr = relocate::section_base(bases, &section);
        // A damaged header can place a section past the end of the address
        // space; nothing in it is reachable.
        if vaddr.checked_add(section.size()).is_none() {
            continue;
        }
        let file_range = section.file_range();
        let file_offset = file_range.and_then(|(offset, _)| offset.checked_add(slice_offset));
        sections.push(Section {
            name: section.name().unwrap_or("<unnamed>").to_owned(),
            vaddr,
            size: section.size(),
            file_offset,
            file_size: file_range.map_or(0, |(_, size)| size),
            executable: is_executable(section.kind()),
            loaded: relocate::allocated(&section),
            read_only: is_read_only(&section)
                || relocated
                    .iter()
                    .any(|range| range.start <= vaddr && vaddr + section.size() <= range.end),
        });
    }
    if let Some(common) = bases.common() {
        sections.push(Section {
            name: "COMMON".to_owned(),
            vaddr: common.start,
            size: common.end - common.start,
            file_offset: None,
            file_size: 0,
            executable: false,
            loaded: true,
            read_only: false,
        });
    }

    sections
}

struct BranchRelocations {
    fields: std::collections::BTreeSet<u64>,
    relocations: BTreeMap<u64, u64>,
    relocation_symbols: BTreeMap<u64, String>,
    outside: Vec<(String, u64)>,
    /// The fields that no address could be put into, by what stands for it.
    unplaced: BTreeMap<String, Vec<u64>>,
}

/// The branches a relocatable object leaves to its relocations, and the places given
/// to symbols it does not define, held in a `.plt` section added to `sections`. The
/// branches no target is known for join `unresolved`, and go to a place that is named so.
fn branch_relocations(
    file: &ObjFile,
    bases: &relocate::Bases,
    got: &relocate::got::Got,
    bytes: &[u8],
    unresolved: &mut BTreeMap<u64, String>,
    sections: &mut Vec<Section>,
) -> BranchRelocations {
    let isa = isa_of(file.architecture());
    let x86 = matches!(isa, Isa::I386 | Isa::X86_64);
    let mut relocations = BTreeMap::new();
    let mut relocation_symbols = BTreeMap::new();
    let mut fields = std::collections::BTreeSet::new();
    // A symbol the object calls and does not define gets a place past the
    // laid-out sections to stand for it, as a linkage stub of a linked
    // program does: the place of each, by name.
    let outside_base = relocate::end_of_sections(file, bases, 0x1000);
    let mut outside: Vec<(String, u64)> = Vec::new();
    let mut unplaced: BTreeMap<String, Vec<u64>> = BTreeMap::new();
    let mut typed = std::collections::BTreeSet::new();
    let mut places: FxHashMap<String, u64> = FxHashMap::default();
    let mut place_of = |name: String| {
        let base = outside_base?;
        Some(*places.entry(name).or_insert_with_key(|name| {
            let place = base.saturating_add(outside.len() as u64 * 16);
            outside.push((name.clone(), place));
            place
        }))
    };
    for section in file.sections() {
        // Data sections such as `.eh_frame` also hold PC-relative relocations;
        // since every section of an object starts at zero, their offsets would
        // collide with instruction addresses.
        if !is_executable(section.kind()) {
            continue;
        }
        let base = relocate::section_base(bases, &section);
        for (offset, relocation) in section.relocations() {
            let field = base.wrapping_add(offset);
            fields.insert(field);
            let object::RelocationTarget::Symbol(index) = relocation.target() else {
                continue;
            };
            let Ok(symbol) = file.symbol_by_index(index) else {
                continue;
            };
            if let Some(name) = symbol_name(&symbol) {
                relocation_symbols.entry(field).or_insert(name);
            }
            let typed_branch = has_branch_type(isa, file, &relocation);
            if typed_branch {
                typed.insert(field);
            }
            if matches!(isa, Isa::RiscV32 | Isa::RiscV64) && !typed_branch {
                continue;
            }
            if !typed_branch && !relocate::from_place(file.architecture(), &relocation) {
                continue;
            }
            // Whether the relocation is of a call or a jump: on x86 the
            // opcode before the field says so.
            let imported = relocate::placed_at_load(file, &symbol);
            if imported && !typed_branch && !x86 {
                continue;
            }
            let address = if x86 {
                match relocate::x86_branch_address(&section, base, offset, bytes) {
                    Some(address) => address,
                    None => continue,
                }
            } else {
                field
            };
            let place = section
                .file_range()
                .and_then(|(start, _)| usize::try_from(start.checked_add(offset)?).ok());
            let added = place
                .and_then(|place| relocate::branch_addend(file, &relocation, bytes, place, field));
            let target = match added {
                Some(added) if relocate::got::names_table(file, &symbol) => {
                    Some(got.address.wrapping_add_signed(added))
                }
                Some(0) if imported => symbol_name(&symbol).and_then(&mut place_of),
                Some(added) if !imported => Some(physical(
                    relocate::symbol_address(file, &symbol, bases).wrapping_add_signed(added),
                    isa == Isa::Arm32,
                )),
                _ => None,
            };
            if let Some(target) = target {
                relocations.insert(address, target);
            } else if typed_branch || x86 {
                unresolved.insert(field, relocate::described(file, &relocation));
            }
        }
        for (&field, _) in unresolved.range(base..base.saturating_add(section.size())) {
            let branch = x86
                .then(|| relocate::x86_branch_address(&section, base, field - base, bytes))
                .flatten();
            let name = relocation_symbols.get(&field);
            let name = name.map_or("target", |name| name.trim_start_matches('_'));
            let name = format!("unresolved_{name}");
            if branch.is_none() && !typed.contains(&field) {
                if outside_base.is_some() {
                    unplaced.entry(name).or_default().push(field);
                }
            } else if let Some(place) = place_of(name) {
                relocations.entry(branch.unwrap_or(field)).or_insert(place);
            }
        }
    }
    if let (Some(base), false) = (outside_base, outside.is_empty()) {
        sections.push(Section {
            name: ".plt".to_owned(),
            vaddr: base,
            size: outside.len() as u64 * 16,
            file_offset: None,
            file_size: 0,
            executable: true,
            loaded: true,
            read_only: true,
        });
    }

    BranchRelocations {
        fields,
        relocations,
        relocation_symbols,
        outside,
        unplaced,
    }
}

/// Places for what a relocatable object refers to and another module defines: past
/// the stand-ins for the symbols it calls, or for MIPS where gp reaches.
fn externals(file: &ObjFile, bases: &relocate::Bases, bytes: &[u8]) -> relocate::Externals {
    let branch =
        |section: &object::Section<'_, '_>, offset: u64, relocation: &object::Relocation| {
            branch_or_table(file, bytes, section, offset, relocation)
        };
    let empty = relocate::Externals {
        places: FxHashMap::default(),
        named: Vec::new(),
        size: 0,
        start: 0,
    };
    let Some(end) = relocate::end_of_sections(file, bases, 16) else {
        return empty;
    };
    let placement = match file.architecture() {
        // gp is at the start of the table that follows the sections, and
        // reaches 32 KiB past it: the table's entries come first.
        object::Architecture::Mips | object::Architecture::Mips64 => {
            end.checked_add(0x4000).map(|start| (start, Some(0x3ff0)))
        }
        _ => {
            let undefined = file
                .symbols()
                .filter(|symbol| relocate::placed_at_load(file, symbol))
                .count() as u64;
            relocate::end_of_sections(file, bases, 0x1000)
                .and_then(|end| end.checked_add((undefined * 16).next_multiple_of(0x1000)))
                .map(|start| (start, None))
        }
    };
    let Some((start, room)) = placement else {
        return empty;
    };
    relocate::externals(file, bases, start, room, branch)
}

/// Whether a relocation is of a branch, or of a reference through a table of
/// addresses, rather than one that holds its symbol's address.
fn branch_or_table(
    file: &ObjFile,
    bytes: &[u8],
    section: &object::Section<'_, '_>,
    offset: u64,
    relocation: &object::Relocation,
) -> bool {
    let isa = isa_of(file.architecture());
    // What is reached through the table needs a place, unless it is called
    // or jumped to through its entry.
    if relocate::got::reaches_through(file.architecture(), relocation) {
        return matches!(isa, Isa::I386 | Isa::X86_64)
            && section.file_range().is_some_and(|(start, _)| {
                let at = usize::try_from(start.saturating_add(offset)).unwrap_or(usize::MAX);
                at >= 2 && bytes.get(at - 2..at) == Some(&[0xff, 0x15])
                    || bytes.get(at.saturating_sub(2)..at) == Some(&[0xff, 0x25])
            });
    }
    if matches!(
        relocation.kind(),
        object::RelocationKind::PltRelative
            | object::RelocationKind::Got
            | object::RelocationKind::GotRelative
            | object::RelocationKind::GotBaseRelative
            | object::RelocationKind::GotBaseOffset
    ) || has_branch_type(isa, file, relocation)
    {
        return true;
    }
    if matches!(isa, Isa::I386 | Isa::X86_64) {
        return relocate::from_place(file.architecture(), relocation)
            && relocate::x86_branch_address(section, 0, offset, bytes).is_some();
    }
    let object::RelocationFlags::Elf { r_type } = relocation.flags() else {
        return false;
    };
    match isa {
        Isa::Mips32 | Isa::Mips64 => [0, 8, 16]
            .map(|shift| object::elf::RelocationType(r_type.0 >> shift & 0xff))
            .iter()
            .any(|kind| {
                relocate::mips_branch(*kind)
                    || matches!(
                        *kind,
                        object::elf::R_MIPS_26
                            | object::elf::R_MIPS_JALR
                            | object::elf::R_MIPS_CALL16
                            | object::elf::R_MIPS_GOT16
                            | object::elf::R_MIPS_GOT_DISP
                            | object::elf::R_MIPS_GOT_PAGE
                            | object::elf::R_MIPS_GOT_OFST
                    )
            }),
        _ => false,
    }
}

/// Whether the type of a relocation says it is of a branch: the 32-bit ARM
/// and RISC-V branch types, and a RISC-V call of a symbol the object does not
/// define.
fn has_branch_type(isa: Isa, file: &ObjFile, relocation: &object::Relocation) -> bool {
    let Some(r_type) = relocate::elf_type(file.architecture(), relocation, || None) else {
        return false;
    };
    match isa {
        Isa::Arm32 => matches!(
            r_type,
            object::elf::R_ARM_CALL
                | object::elf::R_ARM_JUMP24
                | object::elf::R_ARM_THM_PC22
                | object::elf::R_ARM_THM_JUMP24
                | object::elf::R_ARM_PC24
                | object::elf::R_ARM_PLT32
                | object::elf::R_ARM_XPC25
                | object::elf::R_ARM_THM_XPC22
                | object::elf::R_ARM_THM_JUMP19
                | object::elf::R_ARM_THM_PC11
                | object::elf::R_ARM_THM_PC9
        ),
        Isa::AArch64 => matches!(
            r_type,
            object::elf::R_AARCH64_CALL26
                | object::elf::R_AARCH64_JUMP26
                | object::elf::R_AARCH64_CONDBR19
                | object::elf::R_AARCH64_TSTBR14
        ),
        Isa::RiscV32 | Isa::RiscV64 => match r_type {
            object::elf::R_RISCV_JAL
            | object::elf::R_RISCV_RVC_JUMP
            | object::elf::R_RISCV_BRANCH
            | object::elf::R_RISCV_RVC_BRANCH => true,
            // A RISC-V call is two instructions with one relocation at the first: applied for a
            // symbol the object defines; otherwise the first gets the symbol's place.
            object::elf::R_RISCV_CALL | object::elf::R_RISCV_CALL_PLT => {
                matches!(relocation.target(), object::RelocationTarget::Symbol(index)
                    if file.symbol_by_index(index).is_ok_and(|symbol| relocate::placed_at_load(file, &symbol)))
            }
            _ => false,
        },
        Isa::PowerPc => matches!(
            r_type,
            object::elf::R_PPC_REL24
                | object::elf::R_PPC_PLTREL24
                | object::elf::R_PPC_LOCAL24PC
                | object::elf::R_PPC_REL14
                | object::elf::R_PPC_REL14_BRTAKEN
                | object::elf::R_PPC_REL14_BRNTAKEN
        ),
        Isa::PowerPc64 => matches!(
            r_type,
            object::elf::R_PPC64_REL24
                | object::elf::R_PPC64_REL14
                | object::elf::R_PPC64_REL14_BRTAKEN
                | object::elf::R_PPC64_REL14_BRNTAKEN
        ),
        _ => false,
    }
}

/// The named data, and the size of each the symbol table gives one.
fn data_symbols(
    file: &ObjFile,
    bases: &relocate::Bases,
) -> (BTreeMap<u64, String>, BTreeMap<u64, u64>) {
    let mut data_symbols = BTreeMap::new();
    let mut sizes = BTreeMap::new();
    for sym in file.symbols().chain(file.dynamic_symbols()) {
        if sym.kind() == object::SymbolKind::Data
            && !relocate::undefined(file, &sym)
            && !relocate::defines_function(file, &sym)
            && let Some(name) = symbol_name(&sym)
        {
            let address = relocate::symbol_address(file, &sym, bases);
            let name = c_name(file, &name).map(str::to_owned).unwrap_or(name);
            data_symbols.entry(address).or_insert(name);
            if sym.size() != 0 {
                sizes.entry(address).or_insert(sym.size());
            }
        }
    }
    (data_symbols, sizes)
}

/// Finds the instruction set mode of the code at each address of a 32-bit ARM
/// file, from the low bit or the Mach-O Thumb flag of its function symbols and
/// from its mapping symbols.
fn arm_modes(file: &ObjFile, bases: &relocate::Bases, thumb_only: bool) -> BTreeMap<u64, ArmMode> {
    let mut arm_modes = BTreeMap::new();
    if thumb_only {
        arm_modes.insert(0, ArmMode::Thumb);
    }
    for sym in file.symbols().chain(file.dynamic_symbols()) {
        let address = relocate::symbol_address(file, &sym, bases);
        if relocate::defines_function(file, &sym) {
            let thumb = thumb_only || address & 1 != 0 || relocate::thumb(file, &sym);
            arm_modes.insert(
                address & !1,
                if thumb { ArmMode::Thumb } else { ArmMode::Arm },
            );
        }
    }
    for sym in file.symbols() {
        let address = relocate::symbol_address(file, &sym, bases);
        if let Some(mode) = relocate::mapping_mode(&sym) {
            arm_modes.insert(address & !1, mode);
        }
    }
    arm_modes
}

/// The address the code at `address` is at: on ARM the low bit tells the mode
/// and is not part of it.
pub(super) fn physical(address: u64, arm: bool) -> u64 {
    if arm { address & !1 } else { address }
}

/// The addresses of the functions of a relocatable object that its symbols
/// let other modules call.
fn global_functions(file: &ObjFile, bases: &relocate::Bases, arm: bool) -> FxHashSet<u64> {
    if file.kind() != object::ObjectKind::Relocatable {
        return FxHashSet::default();
    }
    file.symbols()
        .filter(|sym| relocate::defines_function(file, sym) && !sym.is_local())
        .map(|sym| physical(relocate::symbol_address(file, &sym, bases), arm))
        .collect()
}

/// The name C gives what `symbol` names, where the file is an object whose symbols are
/// written otherwise. What a linked file exports or imports has the name of the library.
fn c_name<'name>(file: &ObjFile, symbol: &'name str) -> Option<&'name str> {
    (file.format() == object::BinaryFormat::Coff
        && file.architecture() == object::Architecture::I386)
        .then(|| symbols::i386_windows(symbol))
        .flatten()
}

/// The name of the function at a symbol's address. An indirect function's symbol is at the
/// function that picks it, which compilers name so where they write it themselves.
fn function_name<'data>(symbol: &impl ObjectSymbol<'data>) -> Option<String> {
    let name = symbol_name(symbol)?;
    Some(if relocate::indirect(symbol) {
        format!("{name}.resolver")
    } else {
        name
    })
}

fn symbol_functions(
    file: &ObjFile,
    bases: &relocate::Bases,
    arm: bool,
    stubs: Vec<(u64, String)>,
    outside: Vec<(String, u64)>,
) -> BTreeMap<u64, Function> {
    let mut functions = BTreeMap::new();
    // The tables name most functions more than once: a name a function has
    // already taken is not demangled again.
    let mut named = FxHashSet::default();
    let mut add = |functions: &mut BTreeMap<u64, Function>,
                   address: u64,
                   name: Option<String>,
                   size: Option<u64>,
                   source: NameSource| {
        let name = name.filter(|name| named.insert((address, name.clone())));
        if let Some(name) = name.as_deref().and_then(|name| c_name(file, name)) {
            upsert(functions, address, Some(name.to_owned()), size, source);
        }
        upsert(functions, address, name, size, source);
    };
    // A linker may give a stub a symbol of its own; its name is the import's.
    for (address, name) in stubs {
        add(&mut functions, address, Some(name), None, NameSource::Plt);
    }
    // Compilers name the default of a weak external after it.
    let coff = file.format() == object::BinaryFormat::Coff;
    for sym in file.symbols() {
        if !relocate::defines_function(file, &sym) {
            continue;
        }
        add(
            &mut functions,
            physical(relocate::symbol_address(file, &sym, bases), arm),
            function_name(&sym).filter(|name| !(coff && name.starts_with(".weak."))),
            (sym.size() > 0).then_some(sym.size()),
            NameSource::Symtab,
        );
    }
    for (name, address) in outside {
        add(&mut functions, address, Some(name), None, NameSource::Plt);
    }
    for sym in file.dynamic_symbols() {
        if !relocate::defines_function(file, &sym) {
            continue;
        }
        add(
            &mut functions,
            physical(sym.address(), arm),
            function_name(&sym),
            (sym.size() > 0).then_some(sym.size()),
            NameSource::Dynamic,
        );
    }

    let indirect: FxHashSet<&[u8]> = file
        .dynamic_symbols()
        .filter(relocate::indirect)
        .filter_map(|symbol| symbol.name_bytes().ok())
        .collect();
    if let Ok(exports) = file.exports() {
        for export in limited_exports(exports.into_iter()).flatten() {
            let object::read::ExportTarget::Address { address } = export.target() else {
                continue;
            };
            let name = match export.name() {
                object::read::NameOrOrdinal::Name(bytes) if indirect.contains(bytes) => continue,
                object::read::NameOrOrdinal::Name(bytes) => {
                    Some(String::from_utf8_lossy(bytes).into_owned())
                }
                object::read::NameOrOrdinal::Ordinal(_) => None,
            };
            add(
                &mut functions,
                physical(address, arm),
                name,
                None,
                NameSource::Dynamic,
            );
        }
    }
    functions
}

/// Adds the entry of the file to `functions` and returns its address, unless
/// the file has none.
fn entry_point(
    file: &ObjFile,
    kind: object::FileKind,
    arm: bool,
    functions: &mut BTreeMap<u64, Function>,
) -> Option<u64> {
    let address = physical(file.entry(), arm);
    let entry = (file.entry() != 0
        && !(format_of(kind) == Format::Pe && address == file.relative_address_base()))
    .then_some(address);
    if let Some(entry) = entry {
        upsert(functions, entry, None, None, NameSource::Entry);
    }
    entry
}

/// Finds, in a 32-bit ARM file, the read-only code sections that may hold
/// literals and the addresses its loader's relocations apply to.
fn literal_regions(
    file: &ObjFile,
    bases: &relocate::Bases,
    unresolved: &BTreeMap<u64, String>,
) -> (Vec<std::ops::Range<u64>>, std::collections::BTreeSet<u64>) {
    let mut literal_sections = Vec::new();
    let mut literal_relocations = std::collections::BTreeSet::new();
    // An object's words hold what its relocations put there, but for those
    // that are not applied.
    if file.architecture() == object::Architecture::Arm
        && file.kind() == object::ObjectKind::Relocatable
    {
        for section in file.sections() {
            let Some(base) = bases.sections.get(&section.index()).copied() else {
                continue;
            };
            let object::SectionFlags::Elf { sh_flags, .. } = section.flags() else {
                continue;
            };
            if section.kind() != object::SectionKind::Text
                || sh_flags.contains(object::elf::SHF_WRITE)
            {
                continue;
            }
            if let Some(end) = base.checked_add(section.size()) {
                literal_sections.push(base..end);
                literal_relocations.extend(unresolved.range(base..end).map(|(place, _)| *place));
            }
        }
    }
    if file.architecture() == object::Architecture::Arm
        && matches!(
            file.kind(),
            object::ObjectKind::Executable | object::ObjectKind::Dynamic
        )
    {
        for section in file.sections() {
            if section.kind() != object::SectionKind::Text {
                continue;
            }
            let fixed = match section.flags() {
                object::SectionFlags::Elf { sh_flags, .. } => {
                    !sh_flags.contains(object::elf::SHF_WRITE)
                }
                // The loader writes code only where the section says so.
                object::SectionFlags::MachO { flags, .. } => {
                    section.segment_name().ok().flatten() == Some("__TEXT")
                        && !flags.intersects(
                            object::macho::S_ATTR_EXT_RELOC | object::macho::S_ATTR_LOC_RELOC,
                        )
                }
                object::SectionFlags::Coff { characteristics } => {
                    !characteristics.contains(object::pe::IMAGE_SCN_MEM_WRITE)
                }
                _ => false,
            };
            if !fixed {
                continue;
            }
            if let Some(end) = section.address().checked_add(section.size()) {
                literal_sections.push(section.address()..end);
            }
        }
        if let Some(relocations) = file.dynamic_relocations() {
            // What only moves with the image is the same address in it on every run.
            let written = relocations.filter(|(_, relocation)| {
                !matches!(relocation.flags(), object::RelocationFlags::Elf { r_type, .. }
                    if relocate::moves_address(file.architecture(), r_type.0))
            });
            literal_relocations.extend(written.map(|(address, _)| address));
        }
        if let object::File::Pe32(pe) = file {
            match base_relocations(pe) {
                Ok(addresses) => literal_relocations.extend(addresses),
                Err(_) => literal_sections.clear(),
            }
        }
    }
    (literal_sections, literal_relocations)
}

/// Whether the image may lie at any address.
fn moves(file: &ObjFile) -> bool {
    match (file.kind(), file.flags()) {
        (object::ObjectKind::Relocatable, _) => true,
        (_, object::FileFlags::Coff { characteristics }) => {
            !characteristics.contains(object::pe::IMAGE_FILE_RELOCS_STRIPPED)
                && !loader_relocations(file).is_empty()
        }
        (object::ObjectKind::Executable, object::FileFlags::MachO { flags }) => {
            flags.contains(object::macho::MH_PIE)
        }
        // The relocations of a 32-bit x86 library are not read.
        (object::ObjectKind::Dynamic, object::FileFlags::MachO { .. }) => file.is_64(),
        (kind, _) => kind == object::ObjectKind::Dynamic,
    }
}

/// The words of a linked image the loader makes addresses, but for the chained pointers of a
/// Mach-O image.
fn loader_relocations(file: &ObjFile) -> Vec<u64> {
    let based = match file {
        object::File::Pe32(pe) => base_relocations(pe),
        object::File::Pe64(pe) => base_relocations(pe),
        object::File::MachO64(macho) => rebased(macho),
        _ => {
            return file
                .dynamic_relocations()
                .into_iter()
                .flatten()
                .map(|(place, _)| place)
                .collect();
        }
    };
    based.unwrap_or_default()
}

/// The addresses whose words the loader changes when it moves a PE image.
fn base_relocations<Pe: object::read::pe::ImageNtHeaders>(
    pe: &object::read::pe::PeFile<'_, Pe>,
) -> object::Result<Vec<u64>> {
    let mut addresses = Vec::new();
    let blocks = pe
        .data_directories()
        .relocation_blocks(pe.data(), &pe.section_table())?;
    if let Some(mut blocks) = blocks {
        while let Some(block) = blocks.next()? {
            addresses.extend(
                block
                    .filter(|relocation| relocation.typ != object::pe::IMAGE_REL_BASED_ABSOLUTE)
                    .map(|relocation| {
                        pe.relative_address_base() + u64::from(relocation.virtual_address)
                    }),
            );
        }
    }
    Ok(addresses)
}

/// The addresses whose words the loader changes when it moves a Mach-O image.
fn rebased(
    macho: &object::read::macho::MachOFile64<'_, object::Endianness>,
) -> object::Result<Vec<u64>> {
    let segments: Vec<_> = macho
        .segments()
        .map(|segment| (segment.address(), segment.size()))
        .collect();
    let mut addresses = Vec::new();
    let mut commands = macho.macho_load_commands()?;
    while let Some(command) = commands.next()? {
        let Some(info) = command.dyld_info()? else {
            continue;
        };
        let mut rebases = info.rebases(macho.endian(), macho.data(), 8)?;
        // A malformed repeat opcode must not cause unbounded work.
        for _ in 0..macho.data().len() {
            let Some(rebase) = rebases.next()? else {
                break;
            };
            let segment = segments.get(usize::from(rebase.segment_index));
            addresses.extend(
                segment
                    .filter(|(_, size)| rebase.segment_offset < *size)
                    .and_then(|(base, _)| base.checked_add(rebase.segment_offset)),
            );
        }
    }
    Ok(addresses)
}

/// Finds the file-backed read-only data sections of a linked image that no
/// relocation, fixup or binding writes.
fn constant_regions(file: &ObjFile, bases: &relocate::Bases) -> Vec<std::ops::Range<u64>> {
    use object::SectionKind;
    let mut relocated: std::collections::BTreeSet<u64> = file
        .dynamic_relocations()
        .map(|relocations| relocations.map(|(address, _)| address).collect())
        .unwrap_or_default();
    // An object file's relocations still change the bytes they apply to.
    if file.kind() == object::ObjectKind::Relocatable {
        for section in file.sections() {
            // Those of a section that is not loaded, such as debug
            // information, apply to no address.
            let Some(base) = bases.sections.get(&section.index()) else {
                continue;
            };
            relocated.extend(
                section
                    .relocations()
                    .map(|(offset, _)| base.wrapping_add(offset)),
            );
        }
    }
    let mut regions = Vec::new();
    for section in file.sections() {
        if !matches!(
            section.kind(),
            SectionKind::ReadOnlyData | SectionKind::ReadOnlyString
        ) {
            continue;
        }
        // The dynamic loader binds and rebases pointers in every Mach-O
        // segment but the one that holds the code.
        if file.format() == object::BinaryFormat::MachO
            && section.segment_name().ok().flatten() != Some("__TEXT")
        {
            continue;
        }
        let Some((_, file_size)) = section.file_range() else {
            continue;
        };
        let start = relocate::section_base(bases, &section);
        let Some(end) = start.checked_add(file_size.min(section.size())) else {
            continue;
        };
        // A relocation writes a pointer, which may start before the section.
        let reach = if file.is_64() { 7 } else { 3 };
        if relocated
            .range(start.saturating_sub(reach)..end)
            .next()
            .is_none()
        {
            regions.push(start..end);
        }
    }
    regions
}

/// Whether the file is 64-bit `PowerPC` code under the first ELF ABI, whose
/// function symbols name descriptors in data: big-endian code that does not
/// say it follows version 2.
fn elf_v1(file: &ObjFile) -> bool {
    file.architecture() == object::Architecture::PowerPc64
        && !file.is_little_endian()
        && !matches!(file.flags(), object::FileFlags::Elf { e_flags, .. }
            if e_flags.ppc64_abi() == 2)
}

/// Finds the global pointer when the symbols did not give it: from the
/// register information of a MIPS file, then from the code.
fn find_global_pointer(image: &mut Image, scan: &dyn Fn(Isa) -> Option<&'static dyn Scan>) {
    // Without the linker's symbol, the register information the linker
    // writes still gives gp: its last word.
    if image.isa == Isa::Mips32
        && image.global_pointer.is_none()
        && let Some(section) = image
            .sections
            .iter()
            .find(|section| section.name == ".reginfo" && section.size == 24)
        && let Some(bytes) = image.read_vaddr(section.vaddr.wrapping_add(20), 4)
    {
        image.global_pointer = Some(image.value(bytes)).filter(|gp| *gp != 0);
    }
    // A 64-bit file keeps it in the options, in the doubleword that ends the
    // register information.
    if image.isa == Isa::Mips64
        && image.global_pointer.is_none()
        && let Some(section) = image
            .sections
            .iter()
            .find(|section| section.name == ".MIPS.options")
    {
        const REGISTER_INFORMATION: u8 = 1;
        let mut at = section.vaddr;
        let end = section.vaddr.saturating_add(section.size);
        while at < end
            && let Some(header) = image.read_vaddr(at, 8)
            && header[1] != 0
        {
            if header[0] == REGISTER_INFORMATION
                && header[1] == 40
                && let Some(bytes) = image.read_vaddr(at.wrapping_add(32), 8)
            {
                image.global_pointer = Some(image.value(bytes)).filter(|gp| *gp != 0);
                break;
            }
            at = at.saturating_add(u64::from(header[1]));
        }
    }
    if image.global_pointer.is_none()
        && let Some(scan) = scan(image.isa)
    {
        image.global_pointer = scan.global_pointer(image);
    }
}

/// Adds to a parsed image the functions that its debug information, unwind
/// tables, language runtimes and code give beyond its symbols, with the
/// exception data that goes with them, and settles their sizes.
fn discover(image: &mut Image, file: &ObjFile, scan: Option<&'static dyn Scan>) {
    image.add_go_functions();
    image.add_dwarf_functions();
    for function in image.codeview.functions() {
        upsert_authoritative(
            &mut image.functions,
            function.addr,
            Some(function.name),
            Some(function.size),
            NameSource::CodeView,
        );
    }
    let public = image.codeview.symbols().filter(|symbol| symbol.function);
    for symbol in public {
        upsert(
            &mut image.functions,
            symbol.address,
            Some(symbol.name.clone()),
            None,
            NameSource::CodeView,
        );
    }
    let frames = unwind::frames(image);
    image.add_unwind_functions(&frames);
    if let Some(configuration) = load_configuration(file) {
        image.add_configured_functions(&configuration);
    }
    let mapped = file
        .symbols()
        .any(|symbol| relocate::mapping_mode(&symbol).is_some());
    image.add_arm_exception_index_functions(mapped);
    image.mark_arm_stubs();
    macho::add_functions(file, image);
    objc::read(image);
    swift::read(image);
    let mut rows = unwind::lsda::Rows::of(image);
    image.exception_handlers = seh::read(image, &frames, &mut rows);
    seh::discover(image, &frames);
    image.exception_regions = unwind::exception_regions(image, &mut rows);
    if rows.exceeded {
        let cause = "functions share tables so often that not all of them were read";
        image.unread.note("exception tables", cause.to_owned());
    }
    for handler in &image.exception_handlers {
        image
            .exception_regions
            .extend(handler.regions.iter().cloned());
    }
    for region in &image.exception_regions {
        if image.format == Format::Pe {
            continue;
        }
        image
            .landing_pads
            .entry(region.landing_pad)
            .or_default()
            .push((region.start, region.end));
    }
    image
        .exception_regions
        .sort_by_key(|region| region.function);
    // Only an image without symbols, debug info or a Go pclntab needs the
    // prologue scan, and only for the code no unwind entry covers.
    let exported = scan.is_some_and(Scan::scans_beside_exports);
    if image.functions.values().all(|function| {
        function.sources.iter().all(|source| {
            matches!(
                source,
                NameSource::Entry
                    | NameSource::Unwind
                    | NameSource::LoadConfiguration
                    | NameSource::Plt
                    | NameSource::Objc
                    | NameSource::Swift
            ) || (exported && *source == NameSource::Dynamic)
        })
    }) && let Some(scan) = scan
    {
        image.scan_prologues(scan);
    }
    settle_functions(image, scan);
}

/// Adds the linkage stubs of the image's own functions, each under the name of the function it
/// reaches, and those functions.
fn add_stubs(image: &mut Image) {
    for (&stub, &target) in &image.local_stubs {
        if image.functions.contains_key(&stub) || image.fragment_at(target).is_some() {
            continue;
        }
        if !image.functions.contains_key(&target) {
            upsert(&mut image.functions, target, None, None, NameSource::Call);
        }
        let name = image.functions[&target].name.clone();
        upsert(&mut image.functions, stub, name, None, NameSource::Plt);
    }
}

/// Adds the functions that those known call and settles the extents of all of them.
pub(super) fn settle_functions(image: &mut Image, scan: Option<&'static dyn Scan>) {
    let decode = scan.and_then(Scan::decoder);
    add_stubs(image);
    if let Some(decode) = decode {
        discover::direct_calls(image, decode);
    }
    image.retain_code_functions();
    classes::discover(image);
    // An estimated size may cover starts found later; cut it at the next start.
    let starts: Vec<u64> = image.functions.keys().copied().collect();
    for (index, function) in image.functions.values_mut().enumerate() {
        if !function.size_estimated {
            continue;
        }
        let end = function.addr.saturating_add(function.size.unwrap_or(0));
        if end <= function.addr {
            continue;
        }
        let next_start = starts.get(index + 1).copied().filter(|start| *start < end);
        let next_fragment = image
            .fragments
            .range((Bound::Excluded(function.addr), Bound::Excluded(end)))
            .next()
            .map(|(&start, _)| start);
        if let Some(next) = next_start.into_iter().chain(next_fragment).min() {
            function.size = Some(next - function.addr);
        }
    }
    estimate_sizes(&image.sections, &mut image.functions);
    if let Some(decode) = decode {
        discover::refine_sizes(image, decode);
    }
    if let Some(scan) = scan {
        discover::separate_data(image, scan);
    }
}

impl Image {
    /// Adds function starts recognized by their prologues, which follow the
    /// padding that ends the previous function.
    pub(super) fn scan_prologues(&mut self, scan: &dyn discover::Scan) {
        let mut found: Vec<u64> = Vec::new();
        for section in &self.sections {
            if !section.executable || section.holds_stubs() {
                continue;
            }
            let Some(bytes) = self.bytes_from(section.vaddr, section.size) else {
                continue;
            };
            let mut starts = scan.function_starts(self, bytes, section.vaddr);
            // Code begins with a function unless padding opens the section.
            if scan.opens(bytes) {
                starts.insert(0, section.vaddr);
            }
            found.extend(starts);
        }
        for address in found {
            // A 32-bit ARM scan marks Thumb starts by their lowest bit.
            let address = if self.isa == Isa::Arm32 {
                self.note_arm_mode(address);
                address & !1
            } else {
                address
            };
            // An address inside a function of known size is not a new start;
            // an estimated size may be too long to trust.
            if self
                .functions
                .range(..=address)
                .next_back()
                .is_some_and(|(start, function)| {
                    let size = function.size.unwrap_or(0);
                    *start != address
                        && !function.size_estimated
                        && size != 0
                        && address < start.saturating_add(size)
                })
                || self.fragment_at(address).is_some()
            {
                continue;
            }
            upsert(
                &mut self.functions,
                address,
                None,
                None,
                NameSource::Prologue,
            );
        }
    }

    /// Removes the given starts where only the prologue scan found them, and
    /// estimates again the sizes they cut short. Returns whether any went.
    pub fn drop_scanned_starts(
        &mut self,
        starts: &rustc_hash::FxHashSet<u64>,
        scan: Option<&dyn Scan>,
    ) -> bool {
        let before = self.functions.len();
        self.functions.retain(|address, function| {
            !(starts.contains(address)
                && function
                    .sources
                    .iter()
                    .all(|source| *source == NameSource::Prologue))
        });
        if self.functions.len() == before {
            return false;
        }
        for function in self.functions.values_mut() {
            if function.size_estimated {
                function.size = None;
                function.size_estimated = false;
            }
        }
        estimate_sizes(&self.sections, &mut self.functions);
        if let Some(decode) = scan.and_then(Scan::decoder) {
            discover::refine_sizes(self, decode);
        }
        true
    }

    /// Drops functions outside executable sections, such as data symbols.
    fn retain_code_functions(&mut self) {
        retain_code_functions(&self.sections, &mut self.functions);
    }

    pub(super) fn add_go_functions(&mut self) {
        let discovered = crate::loader::go::functions(self);
        self.go = !discovered.is_empty();
        self.go_argument_sizes = discovered
            .iter()
            .filter_map(|function| Some((function.addr, function.args?)))
            .collect();
        for function in discovered {
            upsert(
                &mut self.functions,
                function.addr,
                function.name,
                function.size,
                NameSource::Pclntab,
            );
        }
        if self.go {
            self.functions.retain(|_, function| {
                !function
                    .name
                    .as_deref()
                    .is_some_and(crate::loader::go::is_linker_mark)
            });
        }
    }

    fn add_unwind_functions(&mut self, frames: &[unwind::Frame]) {
        for frame in frames {
            // Linkage stubs are found from their slots, one by one.
            if self
                .section_at(frame.start)
                .is_some_and(|section| section.holds_stubs())
            {
                continue;
            }
            if frame.kind == unwind::FrameKind::Entry {
                upsert_authoritative(
                    &mut self.functions,
                    frame.start,
                    None,
                    Some(frame.size),
                    NameSource::Unwind,
                );
            } else if frame.kind == unwind::FrameKind::Fragment {
                // Code that starts inside a frame is no function, even when
                // a symbol names it.
                self.functions.remove(&frame.start);
                self.fragments.insert(frame.start, frame.size);
            }
        }
    }

    fn add_configured_functions(&mut self, configuration: &pe::LoadConfiguration) {
        // Windows runs only Thumb code on 32-bit ARM.
        let thumb = u64::from(self.isa == Isa::Arm32);
        for &function in &configuration.functions {
            let address = self.base.saturating_add(function.into()) | thumb;
            if let Some(start) = self.code_start(address) {
                let source = NameSource::LoadConfiguration;
                upsert(&mut self.functions, start, None, None, source);
            }
        }
    }

    /// Marks the sections of ELF linkage stubs as ARM code, which known ones are made of,
    /// also where the code before them is Thumb and nothing marks them.
    pub(super) fn mark_arm_stubs(&mut self) {
        if self.isa != Isa::Arm32 || self.format != Format::Elf || self.thumb_only {
            return;
        }
        for section in self.sections.iter().filter(|section| section.holds_stubs()) {
            let end = section.vaddr.saturating_add(section.size);
            let mut functions = self.functions.range(section.vaddr..end);
            if functions.any(|(_, function)| function.is_import_stub()) {
                self.arm_modes.entry(section.vaddr).or_insert(ArmMode::Arm);
            }
        }
    }

    /// Adds the functions the ARM exception index lists and the personality
    /// routines their entries name. The index does not tell the instruction set, which
    /// is found for those without a symbol unless mapping symbols tell it, as `mapped`
    /// states.
    pub(super) fn add_arm_exception_index_functions(&mut self, mapped: bool) {
        let entries = unwind::ehabi::index(self);
        let mut starts: Vec<u64> = entries.iter().map(|entry| entry.function).collect();
        starts.sort_unstable();
        starts.dedup();
        if !mapped && !self.thumb_only {
            self.find_arm_modes(&starts);
        }
        let mut personalities: Vec<u64> = entries
            .iter()
            .filter_map(|entry| unwind::ehabi::personality(self, entry.table?))
            .collect();
        personalities.sort_unstable();
        personalities.dedup();
        for personality in personalities {
            starts.extend(self.code_start(personality));
        }
        for start in starts {
            upsert(&mut self.functions, start, None, None, NameSource::Unwind);
        }
    }

    /// Finds the instruction set of the functions at `starts` that no symbol tells. One
    /// that starts or ends within a word is Thumb. Others are ARM by the share of their
    /// words that carry the condition "always", which nearly every ARM instruction does and
    /// Thumb code read as words seldom does: over three quarters is ARM, under a fifth
    /// Thumb. A share between, as literal pools and conditional code leave, and one of
    /// under four words go by the function before, or by the share over all functions.
    pub(super) fn find_arm_modes(&mut self, starts: &[u64]) {
        let shares: Vec<(u64, usize, usize)> = starts
            .iter()
            .enumerate()
            .map(|(position, &start)| {
                let end = starts.get(position + 1).copied().unwrap_or_else(|| {
                    self.section_at(start)
                        .map_or(start, |section| section.vaddr.saturating_add(section.size))
                });
                let code = self.bytes_from(start, end - start).unwrap_or_default();
                let (always, _) = discover::arm_instructions(self, code);
                (end, always, code.len() / 4)
            })
            .collect();
        let (always, words) = shares
            .iter()
            .fold((0, 0), |(a, w), (_, always, words)| (a + always, w + words));
        let mut before = if discover::mostly_arm(always, words) {
            ArmMode::Arm
        } else {
            ArmMode::Thumb
        };
        for (&start, &(end, always, words)) in starts.iter().zip(&shares) {
            let within = !start.is_multiple_of(4) || !end.is_multiple_of(4);
            let mode = if within || words >= 4 && always * 5 < words {
                ArmMode::Thumb
            } else if words >= 4 && always * 4 > words * 3 {
                ArmMode::Arm
            } else {
                before
            };
            before = *self.arm_modes.entry(start).or_insert(mode);
        }
    }

    fn add_dwarf_functions(&mut self) {
        let (discovered, unread) = crate::loader::dwarf::functions(self);
        for cause in unread {
            self.unread.note("debug information", cause);
        }
        for function in discovered {
            upsert_authoritative(
                &mut self.functions,
                function.addr,
                Some(function.name),
                Some(function.size),
                NameSource::Dwarf,
            );
        }
    }
}

fn load_configuration(file: &ObjFile) -> Option<pe::LoadConfiguration> {
    fn read<Pe: object::read::pe::ImageNtHeaders>(
        file: &object::read::pe::PeFile<'_, Pe>,
    ) -> Option<pe::LoadConfiguration> {
        let mapped = |address: u32| file.section_table().pe_data_at(file.data(), address);
        let (address, _) = file.data_directory(pe::LOAD_CONFIGURATION)?.address_range();
        pe::load_configuration(&mapped, address, file.relative_address_base(), file.is_64())
    }
    match file {
        ObjFile::Pe32(file) => read(file),
        ObjFile::Pe64(file) => read(file),
        _ => None,
    }
}

fn retain_code_functions(sections: &[Section], functions: &mut BTreeMap<u64, Function>) {
    let code = CodeSections::of(sections);
    functions.retain(|address, _| code.at(*address).is_some());
}

/// The instruction set of an object-file architecture; `Isa::Unsupported`
/// for one that has none here.
pub fn isa_of(arch: object::Architecture) -> Isa {
    match arch {
        object::Architecture::X86_64 => Isa::X86_64,
        object::Architecture::I386 => Isa::I386,
        object::Architecture::Aarch64 => Isa::AArch64,
        object::Architecture::Arm => Isa::Arm32,
        object::Architecture::Riscv32 => Isa::RiscV32,
        object::Architecture::Riscv64 => Isa::RiscV64,
        object::Architecture::Mips => Isa::Mips32,
        object::Architecture::Mips64 => Isa::Mips64,
        object::Architecture::PowerPc => Isa::PowerPc,
        object::Architecture::PowerPc64 => Isa::PowerPc64,
        _ => Isa::Unsupported,
    }
}

fn format_of(kind: object::FileKind) -> Format {
    use object::FileKind as K;
    match kind {
        K::Elf32 | K::Elf64 => Format::Elf,
        K::Pe32 | K::Pe64 => Format::Pe,
        K::Coff | K::CoffBig => Format::Coff,
        K::MachO32 | K::MachO64 | K::MachOFat32 | K::MachOFat64 => Format::MachO,
        _ => Format::Other,
    }
}

fn is_executable(kind: object::SectionKind) -> bool {
    matches!(kind, object::SectionKind::Text)
}

/// Whether the program writes nothing to a section once its relocations are
/// applied. Compilers keep constants that hold addresses in `.data.rel.ro`, and
/// the global offset table is the linker's, also in a file that asks its loader
/// for no protection.
fn is_read_only(section: &object::Section<'_, '_>) -> bool {
    use object::SectionKind;
    matches!(
        section.kind(),
        SectionKind::ReadOnlyData | SectionKind::ReadOnlyDataWithRel | SectionKind::ReadOnlyString
    ) || section
        .name()
        .is_ok_and(|name| name.starts_with(".data.rel.ro") || name == ".got")
}

/// What the loader of an ELF file makes read-only once it has applied the
/// relocations there.
fn read_only_once_relocated(file: &ObjFile) -> Vec<std::ops::Range<u64>> {
    use object::read::elf::{ElfFile, FileHeader, ProgramHeader};
    fn ranges<Elf: FileHeader>(elf: &ElfFile<'_, Elf>) -> Vec<std::ops::Range<u64>> {
        let endian = elf.endian();
        elf.elf_program_headers()
            .iter()
            .filter(|segment| segment.p_type(endian) == object::elf::PT_GNU_RELRO)
            .filter_map(|segment| {
                let start = segment.p_vaddr(endian).into();
                Some(start..start.checked_add(segment.p_memsz(endian).into())?)
            })
            .collect()
    }
    match file {
        ObjFile::Elf32(elf) => ranges(elf),
        ObjFile::Elf64(elf) => ranges(elf),
        _ => Vec::new(),
    }
}

fn upsert_authoritative(
    functions: &mut BTreeMap<u64, Function>,
    addr: u64,
    name: Option<String>,
    size: Option<u64>,
    source: NameSource,
) {
    if let Some(existing) = functions.get_mut(&addr)
        && existing.size_estimated
    {
        existing.size = None;
        existing.size_estimated = false;
    }
    upsert(functions, addr, name, size, source);
}

fn symbol_name<'data, S: ObjectSymbol<'data>>(symbol: &S) -> Option<String> {
    symbol
        .name()
        .ok()
        .filter(|n| !n.is_empty())
        .map(str::to_owned)
}

fn mips(file: &ObjFile) -> Mips {
    let object::FileFlags::Elf { e_flags, .. } = file.flags() else {
        return Mips::default();
    };
    if !matches!(isa_of(file.architecture()), Isa::Mips32 | Isa::Mips64) {
        return Mips::default();
    }
    let r6 = matches!(e_flags.0 & 0xf000_0000, 0x9000_0000 | 0xa000_0000);
    Mips {
        nan2008: r6 || e_flags.contains(object::elf::EF_MIPS_NAN2008),
        r6,
        wide_floats: float_abi::mips_wide_registers(file),
    }
}

fn relative_base(file: &ObjFile) -> u64 {
    match file {
        ObjFile::MachO32(_) | ObjFile::MachO64(_) => file
            .segments()
            .find(|segment| segment.name() == Ok(Some("__TEXT")))
            .map_or(0, |segment| segment.address()),
        _ => file.relative_address_base(),
    }
}

/// Where the debug information of a PE file is kept: the file its debug
/// directory names, beside the binary.
pub fn debug_path(binary: &Path, bytes: &[u8]) -> Option<std::path::PathBuf> {
    let Ok(file) = object::File::parse(bytes) else {
        return None;
    };
    let Ok(Some(pdb_info)) = file.pdb_info() else {
        return None;
    };
    let filename = pdb_info
        .path()
        .rsplit(|byte| matches!(byte, b'/' | b'\\'))
        .next()
        .unwrap_or_default();
    let Ok(filename) = std::str::from_utf8(filename) else {
        return None;
    };
    if matches!(filename, "" | "." | "..") {
        return None;
    }
    Some(binary.with_file_name(filename))
}

pub fn load_unpacked(
    packed: &Image,
    recovered: Vec<u8>,
    scan: &dyn Fn(Isa) -> Option<&'static dyn Scan>,
) -> Result<Image> {
    let source = Source::Memory {
        name: "unpacked image".into(),
        bytes: recovered.clone().into(),
    };
    let input = Input::read(&source, None, packed::Fallback::Emulation, scan)?;
    let mut unpacked = load_input(&source, input, None, scan, |_| false)?;
    unpacked.input_digest = packed.input_digest.clone();
    unpacked.debug_path = packed.debug_path.clone();
    unpacked.packing = packed.packing.clone();
    unpacked.relocated.complete = false;
    unpacked.recovered = Some(recovered);
    Ok(unpacked)
}

#[cfg(test)]
pub(crate) fn named<'a>(image: &'a Image, name: &str) -> &'a Function {
    image
        .functions
        .values()
        .find(|function| {
            let mut names = function.name.iter().chain(&function.aliases);
            names.any(|known| known == name)
        })
        .expect("function")
}

/// Loads a file as the tests of this crate need it: nothing scans its code.
#[cfg(test)]
pub(crate) fn load_file(path: &Path) -> Result<Image> {
    load(&path.into(), None, None, None, &|_| None, |_| false)
}
