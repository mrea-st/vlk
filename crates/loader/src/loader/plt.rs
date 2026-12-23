mod pe;

use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

use object::read::{
    File as ObjFile, Object, ObjectSection, ObjectSegment, ObjectSymbol, ObjectSymbolTable,
};
use object::{RelocationTarget, SymbolIndex};

use super::relocate::{indirect, placed_at_load};

/// Whether a section holds linkage stubs, whose code no prologue scan
/// should split.
pub(super) fn is_stub_section(name: &str) -> bool {
    matches!(
        name,
        ".plt" | ".plt.sec" | ".plt.got" | ".iplt" | ".glink" | "__stubs" | "__auth_stubs"
    )
}

/// The slots dynamic relocations, or Mach-O's indirect symbol table, fill
/// with the address of a symbol another module defines, by the symbol's
/// name.
pub(super) fn imports(file: &ObjFile) -> FxHashMap<u64, String> {
    if let ObjFile::Pe32(pe) = file {
        return self::pe::imports(pe);
    }
    if let ObjFile::Pe64(pe) = file {
        return self::pe::imports(pe);
    }
    if matches!(
        file.architecture(),
        object::Architecture::Mips | object::Architecture::Mips64
    ) {
        return mips_imports(file);
    }
    named_slots(file, true).unwrap_or_else(|| macho_entries(file, false).into_iter().collect())
}

/// The slots dynamic relocations fill with the address of a symbol, by its name:
/// of any, or only of those whose place loading the program tells.
fn named_slots(file: &ObjFile, outside: bool) -> Option<FxHashMap<u64, String>> {
    let relocations = file.dynamic_relocations()?;
    let mut slots = indirect_slots(file);
    let Some(symbols) = file.dynamic_symbol_table() else {
        return Some(slots);
    };
    slots.extend(relocations.filter_map(|(slot, relocation)| {
        let RelocationTarget::Symbol(index) = relocation.target() else {
            return None;
        };
        let symbol = symbols.symbol_by_index(index).ok()?;
        let name = symbol.name().ok()?;
        (!name.is_empty() && (placed_at_load(&symbol) || !outside)).then(|| (slot, name.to_owned()))
    }));
    Some(slots)
}

/// The slots of the indirect functions the file calls itself, whose relocations give the
/// resolver's address alone, by the name of the symbol there.
fn indirect_slots(file: &ObjFile) -> FxHashMap<u64, String> {
    let mut names: BTreeMap<u64, String> = BTreeMap::new();
    for symbol in file.symbols().chain(file.dynamic_symbols()) {
        if indirect(&symbol)
            && let Ok(name) = symbol.name()
            && !name.is_empty()
        {
            names
                .entry(symbol.address())
                .or_insert_with(|| name.to_owned());
        }
    }
    if names.is_empty() {
        return FxHashMap::default();
    }
    super::relocate::resolvers(file)
        .into_iter()
        .filter_map(|(slot, resolver)| Some((slot, names.get(&resolver)?.clone())))
        .collect()
}

/// The MIPS global offset table's address, its number of local entries, the
/// first dynamic symbol with an entry, and the bytes of an entry, from the
/// dynamic tags.
fn mips_table(file: &ObjFile) -> Option<(u64, u64, u64, usize)> {
    const TABLE: u32 = 3;
    const LOCAL_ENTRIES: u32 = 0x7000_000a;
    const FIRST_SYMBOL: u32 = 0x7000_0013;
    let dynamic = file
        .section_by_name(".dynamic")
        .and_then(|section| section.data().ok())?;
    // A 64-bit file's tags and values are doublewords, as are the entries.
    let size: usize = if file.is_64() { 8 } else { 4 };
    let number = |bytes: &[u8]| super::image_reads::unsigned(bytes, file.is_little_endian());
    let tag = |wanted: u32| {
        dynamic.chunks_exact(2 * size).find_map(|entry| {
            let (tag, value) = entry.split_at(size);
            (number(tag) == u64::from(wanted)).then(|| number(value))
        })
    };
    Some((tag(TABLE)?, tag(LOCAL_ENTRIES)?, tag(FIRST_SYMBOL)?, size))
}

/// The local entries of the MIPS global offset table: those after the two
/// the ABI reserves for the dynamic loader, up to the number of local ones.
pub(super) fn mips_local_entries(file: &ObjFile) -> Option<std::ops::Range<u64>> {
    let (table, local, _, size) = mips_table(file)?;
    let size = size as u64;
    Some(table.checked_add(2 * size)?..table.checked_add(local.checked_mul(size)?)?)
}

/// The MIPS global offset table has no relocations: its dynamic tags give the number of
/// local entries and the first dynamic symbol with an entry, and the rest pair off in order.
fn mips_imports(file: &ObjFile) -> FxHashMap<u64, String> {
    let mut imports = FxHashMap::default();
    let Some((table, local, first, size)) = mips_table(file) else {
        return imports;
    };
    let Some(symbols) = file.dynamic_symbol_table() else {
        return imports;
    };
    for symbol in symbols.symbols() {
        let Some(position) = (symbol.index().0 as u64).checked_sub(first) else {
            continue;
        };
        let Ok(name) = symbol.name() else {
            continue;
        };
        if name.is_empty() || !placed_at_load(&symbol) {
            continue;
        }
        let Some(slot) = local
            .checked_add(position)
            .and_then(|entry| entry.checked_mul(size as u64))
            .and_then(|offset| table.checked_add(offset))
        else {
            continue;
        };
        imports.insert(slot, name.to_owned());
    }
    imports
}

pub(super) fn qualified_imports(file: &ObjFile) -> FxHashMap<u64, String> {
    match file {
        ObjFile::Pe32(pe) => self::pe::qualified_imports(pe),
        ObjFile::Pe64(pe) => self::pe::qualified_imports(pe),
        _ => FxHashMap::default(),
    }
}

/// `(stub address, imported name)` for every stub that jumps through a slot
/// a dynamic relocation names, or that Mach-O's indirect symbol table names.
pub(super) fn stubs(file: &ObjFile) -> Vec<(u64, String)> {
    if let ObjFile::Pe32(pe) = file {
        return self::pe::stubs(pe);
    }
    if let ObjFile::Pe64(pe) = file {
        return self::pe::stubs(pe);
    }
    let Some(slots) = named_slots(file, false) else {
        return macho_entries(file, true);
    };
    let got = file
        .symbols()
        .find(|symbol| symbol.name() == Ok("_GLOBAL_OFFSET_TABLE_"))
        .map(|symbol| symbol.address())
        .or_else(|| {
            // Without a section of its own the table for the stubs begins `.got`.
            file.section_by_name(".got.plt")
                .or_else(|| file.section_by_name(".got"))
                .map(|section| section.address())
        });
    let mut stubs = Vec::new();
    if file.architecture() == object::Architecture::PowerPc {
        stubs = powerpc_stubs(file, &slots);
    }
    if file.architecture() == object::Architecture::PowerPc64 {
        stubs = powerpc64_stubs(file, &slots);
    }
    for section in file.sections() {
        let Ok(name) = section.name() else {
            continue;
        };
        if !is_stub_section(name) {
            continue;
        }
        let Ok(bytes) = section.data() else {
            continue;
        };
        // `.plt.got` holds 8-byte stubs; the others 16-byte ones. Those of
        // AArch64 may take 24 bytes, and are found by their first instruction.
        let stride = match file.architecture() {
            object::Architecture::Aarch64 => 4,
            _ if name == ".plt.got" => 8,
            _ => 16,
        };
        let found = match file.architecture() {
            object::Architecture::I386 => x86_slots_mode(bytes, section.address(), 32, got),
            object::Architecture::X86_64 => x86_slots(bytes, section.address()),
            object::Architecture::Aarch64 => aarch64_slots(bytes, section.address()),
            object::Architecture::Riscv32 | object::Architecture::Riscv64 => {
                riscv_slots(bytes, section.address(), file.is_64())
            }
            object::Architecture::Arm if file.is_little_endian() => {
                for (at, slot) in arm_slots(bytes, section.address()) {
                    if let Some(import) = slots.get(&slot) {
                        stubs.push((at, import.clone()));
                    }
                }
                continue;
            }
            _ => Vec::new(),
        };
        for (at, slot) in found {
            if let Some(import) = slots.get(&slot) {
                stubs.push((at - (at - section.address()) % stride, import.clone()));
            }
        }
    }
    stubs.sort();
    stubs.dedup_by_key(|(address, _)| *address);
    stubs
}

/// The sections of linkage stubs in `code` at `base`, by the names linkers give them: runs
/// of stubs that jump through `slots`, with the code before them that binds a slot when
/// its stub is first called. `table` is where i386 stubs count their slots from.
pub(super) fn stub_runs(
    architecture: object::Architecture,
    code: &[u8],
    base: u64,
    slots: &BTreeSet<u64>,
    table: Option<u64>,
) -> Vec<(&'static str, Range<u64>)> {
    const FILLER: u64 = 16;
    // The places after the last stub are looked at too.
    if base.checked_add(code.len() as u64 + 2 * FILLER).is_none() {
        return Vec::new();
    }
    let found: Vec<(u64, u64)> = match architecture {
        object::Architecture::I386 => return x86_stub_runs(code, base, false, slots, table),
        object::Architecture::X86_64 => return x86_stub_runs(code, base, true, slots, table),
        object::Architecture::Aarch64 => aarch64_slots(code, base),
        object::Architecture::Arm => arm_slots(code, base),
        object::Architecture::Riscv32 => riscv_slots(code, base, false),
        object::Architecture::Riscv64 => riscv_slots(code, base, true),
        _ => Vec::new(),
    };
    let word = |address: u64| {
        let at = usize::try_from(address.checked_sub(base)?).ok()?;
        super::discover::read_word(code, at)
    };
    let length = if architecture == object::Architecture::Arm {
        12
    } else {
        16
    };
    let mut runs: Vec<Range<u64>> = Vec::new();
    for (start, slot) in found {
        if !slots.contains(&slot) {
            continue;
        }
        let mut end = start + length;
        // A trap or no-operation instructions fill a stub up.
        while !end.is_multiple_of(FILLER)
            && matches!(word(end), Some(0xd4d4_d4d4 | 0xd503_201f | 0x0000_0013))
        {
            end += 4;
        }
        match runs.last_mut() {
            Some(run) if start <= run.end + FILLER => run.end = end,
            _ => runs.push(start..end),
        }
    }
    for run in &mut runs {
        let binds = |word: u32| match architecture {
            object::Architecture::Aarch64 => word == 0xa9bf_7bf0, // stp x16, x30, [sp, #-16]!
            object::Architecture::Arm => word == 0xe52d_e004,     // push {lr}
            _ => word & 0xfff == 0x397,                           // auipc t2
        };
        let before = (1..=9).map_while(|words| run.start.checked_sub(words * 4));
        if let Some(start) = before.into_iter().find(|at| word(*at).is_some_and(binds)) {
            let guard = start.wrapping_sub(4);
            run.start = if word(guard) == Some(0xd503_245f) {
                guard
            } else {
                start
            };
        }
    }
    runs.into_iter().map(|run| (".plt", run)).collect()
}

/// The section of the stub that `code` at `address` begins with, its length, and its slot
/// unless it only leads to the code that binds one.
fn x86_stub(
    code: &[u8],
    address: u64,
    wide: bool,
    table: Option<u64>,
) -> Option<(&'static str, u64, Option<u64>)> {
    let guarded = matches!(code, [0xf3, 0x0f, 0x1e, 0xfa | 0xfb, ..]);
    let start = if guarded { 4 } else { 0 };
    let bound = |code: &[u8]| usize::from(code.first() == Some(&0xf2));
    let jump = code.get(start..)?;
    if guarded && jump.first() == Some(&0x68) {
        let after = jump.get(5..)?;
        return (after.get(bound(after)) == Some(&0xe9)).then_some((".plt", 16, None));
    }
    let start = start + bound(jump);
    let &[0xff, form @ (0x25 | 0xa3), a, b, c, d, ref after @ ..] = code.get(start..)? else {
        return None;
    };
    let field = i32::from_le_bytes([a, b, c, d]);
    let slot = match (form, wide) {
        (0x25, true) => (address + start as u64 + 6).wrapping_add_signed(field.into()),
        (0x25, false) => u64::from(field as u32),
        (_, false) => u64::from((table? as u32).wrapping_add_signed(field)),
        _ => return None,
    };
    match after {
        _ if guarded => Some((".plt.sec", 16, Some(slot))),
        [0x68, _, _, _, _, 0xe9, ..] => Some((".plt", 16, Some(slot))),
        [0x66, 0x90, ..] => Some((".plt.got", 8, Some(slot))),
        _ => None,
    }
}

fn x86_stub_runs(
    code: &[u8],
    base: u64,
    wide: bool,
    slots: &BTreeSet<u64>,
    table: Option<u64>,
) -> Vec<(&'static str, Range<u64>)> {
    let mut runs: Vec<(&'static str, Range<u64>)> = Vec::new();
    let mut address = base.next_multiple_of(8);
    while let Some(code) = code.get((address - base) as usize..)
        && !code.is_empty()
    {
        let stub = x86_stub(code, address, wide, table).filter(|(_, length, slot)| {
            address.is_multiple_of(*length) && slot.is_none_or(|slot| slots.contains(&slot))
        });
        let Some((name, length, _)) = stub else {
            address += 8;
            continue;
        };
        let end = address + length;
        match runs.last_mut() {
            Some((last, run)) if *last == name && run.end == address => run.end = end,
            _ => runs.push((name, address..end)),
        }
        address = end;
    }
    // A function may end in a jump through a slot and the same padding as a short stub: one
    // alone tells nothing unless other stubs come right before it.
    let near = |run: &Range<u64>| {
        runs.iter()
            .any(|(_, other)| other.end <= run.start && run.start - other.end < 16)
    };
    let certain: Vec<bool> = runs
        .iter()
        .map(|(name, run)| *name != ".plt.got" || run.end - run.start > 8 || near(run))
        .collect();
    let mut certain = certain.into_iter();
    runs.retain(|_| certain.next() == Some(true));
    for (name, run) in &mut runs {
        // push and jmp through the second and third entry of the table.
        if *name == ".plt"
            && let Some(start) = run.start.checked_sub(16).filter(|start| *start >= base)
            && matches!(code[(start - base) as usize..], [0xff, 0x35 | 0xb3, ..])
        {
            run.start = start;
        }
    }
    runs
}

/// `(stub address, imported name)` for each call stub the linker puts among
/// the code: it loads a slot's address into r11, absolute or from r30,
/// which holds the address of the global offset table, or of the middle
/// of `.got2`.
fn powerpc_stubs(file: &ObjFile, slots: &FxHashMap<u64, String>) -> Vec<(u64, String)> {
    const LOAD: u32 = 0x816b_0000;
    const TAIL: [u32; 2] = [0x7d69_03a6, 0x4e80_0420];
    let section = |name| file.section_by_name(name).map(|section| section.address());
    let bases: Vec<u64> = [
        section(".got"),
        section(".got2").map(|got2| got2.wrapping_add(0x8000)),
    ]
    .into_iter()
    .flatten()
    .collect();
    let mut stubs = Vec::new();
    for section in file.sections() {
        if section.kind() != object::SectionKind::Text {
            continue;
        }
        let Ok(bytes) = section.data() else {
            continue;
        };
        let words: Vec<u32> = bytes
            .as_chunks::<4>()
            .0
            .iter()
            .map(|word| u32::from_be_bytes(*word))
            .collect();
        for (index, window) in words.windows(4).enumerate() {
            let [upper, load, move_to, jump] = *window else {
                continue;
            };
            if load & 0xffff_0000 != LOAD || [move_to, jump] != TAIL {
                continue;
            }
            let offset = ((upper & 0xffff) << 16).wrapping_add(load as u16 as i16 as u32);
            let candidates: Vec<u64> = match upper & 0xffff_0000 {
                // addis r11, r30
                0x3d7e_0000 => bases
                    .iter()
                    .map(|base| base.wrapping_add(u64::from(offset)))
                    .collect(),
                // lis r11
                0x3d60_0000 => vec![u64::from(offset)],
                _ => continue,
            };
            let address = section.address().wrapping_add(index as u64 * 4);
            if let Some(name) = candidates
                .into_iter()
                .find_map(|slot| slots.get(&(slot & 0xffff_ffff)))
            {
                stubs.push((address, name.clone()));
            }
        }
    }
    stubs
}

/// `(stub address, imported name)` for each call stub of 64-bit PowerPC code:
/// it saves the TOC pointer at 24(r1) unless the caller does, loads the
/// slot's address into r12 from the TOC, and jumps there through ctr. The
/// TOC pointer is 0x8000 past the start of `.got`, as linkers set it.
fn powerpc64_stubs(file: &ObjFile, slots: &FxHashMap<u64, String>) -> Vec<(u64, String)> {
    const SAVE: u32 = 0xf841_0018;
    const TAIL: [u32; 2] = [0x7d89_03a6, 0x4e80_0420];
    let Some(toc) = file
        .symbols()
        .find(|symbol| symbol.name() == Ok(".TOC."))
        .map(|symbol| symbol.address())
        .or_else(|| {
            file.section_by_name(".got")
                .map(|section| section.address().wrapping_add(0x8000))
        })
    else {
        return Vec::new();
    };
    let mut stubs = Vec::new();
    for section in file.sections() {
        if section.kind() != object::SectionKind::Text {
            continue;
        }
        let Ok(bytes) = section.data() else {
            continue;
        };
        let words: Vec<u32> = bytes
            .as_chunks::<4>()
            .0
            .iter()
            .map(|word| {
                if file.is_little_endian() {
                    u32::from_le_bytes(*word)
                } else {
                    u32::from_be_bytes(*word)
                }
            })
            .collect();
        let at = |index: usize| section.address().wrapping_add(index as u64 * 4);
        let low = |word: u32| i64::from(word as u16 as i16);
        for index in 0..words.len() {
            let found = match words[index..] {
                // addis r12, r2, high; ld r12, low(r12)
                [upper, load, move_to, jump, ..]
                    if upper & 0xffff_0000 == 0x3d82_0000
                        && load & 0xffff_0003 == 0xe98c_0000
                        && [move_to, jump] == TAIL =>
                {
                    Some(toc.wrapping_add_signed((low(upper) << 16) + low(load)))
                }
                // ld r12, low(r2)
                [load, move_to, jump, ..]
                    if load & 0xffff_0003 == 0xe982_0000 && [move_to, jump] == TAIL =>
                {
                    Some(toc.wrapping_add_signed(low(load)))
                }
                _ => None,
            };
            let Some(name) = found.and_then(|slot| slots.get(&slot)) else {
                continue;
            };
            let start = if index > 0 && words[index - 1] == SAVE {
                index - 1
            } else {
                index
            };
            stubs.push((at(start), name.clone()));
        }
    }
    stubs
}

/// `(stub address, slot)` for each `auipc t3` followed by the `ld t3`, or on
/// RV32 the `lw t3`, that reads the slot and the `jalr t1, t3` through it.
fn riscv_slots(bytes: &[u8], base: u64, wide: bool) -> Vec<(u64, u64)> {
    let load_bits = if wide { 0xe_3e03 } else { 0xe_2e03 };
    let words: Vec<u32> = bytes
        .as_chunks::<4>()
        .0
        .iter()
        .map(|word| u32::from_le_bytes(*word))
        .collect();
    let mut slots = Vec::new();
    for (index, instructions) in words.windows(3).enumerate() {
        let [upper, load, jump] = instructions else {
            continue;
        };
        if upper & 0xfff != 0xe17 || load & 0xf_ffff != load_bits || *jump != 0x000e_0367 {
            continue;
        }
        let pc = base.wrapping_add(index as u64 * 4);
        let page = i64::from((upper & 0xffff_f000) as i32);
        let offset = i64::from(*load as i32 >> 20);
        slots.push((pc, pc.wrapping_add(page.wrapping_add(offset) as u64)));
    }
    slots
}

fn arm_slots(bytes: &[u8], base: u64) -> Vec<(u64, u64)> {
    let words: Vec<u32> = bytes
        .as_chunks::<4>()
        .0
        .iter()
        .map(|word| u32::from_le_bytes(*word))
        .collect();
    let mut slots = Vec::new();
    for (index, instructions) in words.windows(3).enumerate() {
        let [first, second, third] = instructions else {
            continue;
        };
        let Some(pc) = (index as u64)
            .checked_mul(4)
            .and_then(|offset| base.checked_add(offset))
            .filter(|pc| *pc <= u64::from(u32::MAX) - 8)
        else {
            continue;
        };
        let Some(slot) = super::arm_linkage::slot([*first, *second, *third], pc as u32) else {
            continue;
        };
        slots.push((pc, u64::from(slot)));
    }
    slots
}

/// The slots a Mach-O image's binding opcodes fill with what other modules
/// define, each with the name and what is added to its address.
pub(super) fn macho_bindings(file: &ObjFile) -> BTreeMap<u64, (String, i64)> {
    let mut found = BTreeMap::new();
    let ObjFile::MachO64(macho) = file else {
        return found;
    };
    let segments: Vec<_> = macho
        .segments()
        .map(|segment| (segment.address(), segment.size()))
        .collect();
    let Ok(mut commands) = macho.macho_load_commands() else {
        return found;
    };
    let defined: FxHashSet<&[u8]> = file
        .symbols()
        .filter(|symbol| !symbol.is_undefined())
        .filter_map(|symbol| symbol.name_bytes().ok())
        .collect();
    while let Ok(Some(command)) = commands.next() {
        let Ok(Some(info)) = command.dyld_info() else {
            continue;
        };
        for binds in [
            info.binds(macho.endian(), macho.data(), 8),
            info.lazy_binds(macho.endian(), macho.data(), 8),
            info.weak_binds(macho.endian(), macho.data(), 8),
        ] {
            let Ok(mut binds) = binds else {
                continue;
            };
            // A malformed repeat opcode must not cause unbounded work.
            for _ in 0..macho.data().len() {
                let Ok(Some(bind)) = binds.next() else {
                    break;
                };
                let Some((base, size)) = segments.get(usize::from(bind.segment_index)) else {
                    continue;
                };
                if bind.segment_offset >= *size || defined.contains(bind.symbol) {
                    continue;
                }
                let (Some(address), Ok(name)) = (
                    base.checked_add(bind.segment_offset),
                    std::str::from_utf8(bind.symbol),
                ) else {
                    continue;
                };
                found
                    .entry(address)
                    .or_insert_with(|| (name.to_owned(), bind.addend));
            }
        }
    }
    found
}

/// `(address, imported name)` for each entry of a Mach-O image's sections
/// that the indirect symbol table names: the stubs when `stubs`, else the
/// slots the dynamic linker fills.
fn macho_entries(file: &ObjFile, stubs: bool) -> Vec<(u64, String)> {
    use object::read::macho::Section as _;
    let ObjFile::MachO64(macho) = file else {
        return Vec::new();
    };
    let endian = macho.endian();
    let Ok(mut commands) = macho.macho_load_commands() else {
        return Vec::new();
    };
    let mut table = None;
    while let Ok(Some(command)) = commands.next() {
        if let Ok(Some(dysymtab)) = command.dysymtab() {
            table = dysymtab.indirect_symbols(endian, macho.data()).ok();
            break;
        }
    }
    let Some(table) = table else {
        return Vec::new();
    };
    let mut entries = Vec::new();
    for section in macho.sections() {
        let header = section.macho_section();
        if (header.section_type(endian) == object::macho::S_SYMBOL_STUBS) != stubs {
            continue;
        }
        let Ok(indices) = header.indirect_symbols(endian, table) else {
            continue;
        };
        let stride = if stubs {
            u64::from(header.symbol_stub_size(endian))
        } else {
            8
        };
        for (position, entry) in indices.iter().enumerate() {
            // A slot the linker bound to a local definition names no import, but a stub
            // may reach a weak definition of this file.
            let Some(index) = entry.get(endian).index() else {
                continue;
            };
            let Ok(symbol) = file.symbol_by_index(SymbolIndex(index as usize)) else {
                continue;
            };
            let Ok(name) = symbol.name() else {
                continue;
            };
            if name.is_empty() || !stubs && !symbol.is_undefined() {
                continue;
            }
            let Some(address) = (position as u64)
                .checked_mul(stride)
                .and_then(|offset| header.addr(endian).checked_add(offset))
            else {
                continue;
            };
            entries.push((address, name.to_owned()));
        }
    }
    entries
}

/// `(instruction address, slot)` for each `jmp [rip + displacement]`.
fn x86_slots(bytes: &[u8], base: u64) -> Vec<(u64, u64)> {
    x86_slots_mode(bytes, base, 64, None)
}

fn x86_slots_mode(bytes: &[u8], base: u64, bitness: u32, got: Option<u64>) -> Vec<(u64, u64)> {
    use iced_x86::{Decoder, DecoderOptions, Mnemonic, OpKind, Register};
    let mut decoder = Decoder::with_ip(bitness, bytes, base, DecoderOptions::NONE);
    let mut slots = Vec::new();
    while decoder.can_decode() {
        let instruction = decoder.decode();
        if instruction.mnemonic() == Mnemonic::Jmp
            && instruction.op0_kind() == OpKind::Memory
            && (instruction.memory_base() == Register::RIP
                || (bitness == 32
                    && instruction.memory_base() == Register::None
                    && instruction.memory_index() == Register::None)
                || (bitness == 32
                    && got.is_some()
                    && instruction.memory_base() == Register::EBX
                    && instruction.memory_index() == Register::None))
        {
            slots.push((
                instruction.ip(),
                if bitness == 32 && instruction.memory_base() == Register::EBX {
                    got.unwrap_or(0)
                        .wrapping_add_signed(i64::from(instruction.memory_displacement32() as i32))
                        & 0xffff_ffff
                } else if bitness == 32 {
                    instruction.memory_displacement64()
                } else {
                    instruction.ip_rel_memory_address()
                },
            ));
        }
    }
    slots
}

/// `(stub address, slot)` for each `adrp x16, page; ldr x17, [x16, #offset]`,
/// with the `bti c` before it.
fn aarch64_slots(bytes: &[u8], base: u64) -> Vec<(u64, u64)> {
    let words: Vec<u32> = bytes
        .as_chunks::<4>()
        .0
        .iter()
        .map(|word| u32::from_le_bytes(*word))
        .collect();
    let mut slots = Vec::new();
    for (index, pair) in words.windows(2).enumerate() {
        let (adrp, ldr) = (pair[0], pair[1]);
        // Into x16, and ldr x17, [x16, #imm] scaled by 8.
        if adrp & 0x1f != 16 || ldr & 0xffc0_03ff != 0xf940_0211 {
            continue;
        }
        let pc = base.wrapping_add(4 * index as u64);
        let Some(page) = vlk_arch::arch::aarch64::page(adrp, pc) else {
            continue;
        };
        let offset = u64::from((ldr >> 10) & 0xfff) * 8;
        let guarded = index > 0 && words[index - 1] == 0xd503_245f;
        let start = if guarded { pc.wrapping_sub(4) } else { pc };
        slots.push((start, page.wrapping_add(offset)));
    }
    slots
}

/// `(stub address, function address)` for each stub of a function the file defines.
pub(super) fn local_stubs(file: &ObjFile) -> FxHashMap<u64, u64> {
    let definitions = |symbols: object::SymbolIterator<'_, '_>| -> FxHashMap<String, u64> {
        symbols
            .filter(|symbol| !placed_at_load(symbol) && symbol.kind() == object::SymbolKind::Text)
            .filter_map(|symbol| Some((symbol.name().ok()?.to_owned(), symbol.address())))
            .collect()
    };
    let definitions = if file.format() == object::BinaryFormat::MachO {
        definitions(file.symbols())
    } else {
        definitions(file.dynamic_symbols())
    };
    stubs(file)
        .into_iter()
        .filter_map(|(stub, name)| definitions.get(&name).map(|target| (stub, *target)))
        .collect()
}

/// The calls and jumps of i386 code to one of the stubs `targets`, and the stubs
/// themselves, with the function each reaches.
pub(super) fn local_branches(file: &ObjFile, targets: &FxHashMap<u64, u64>) -> BTreeMap<u64, u64> {
    if file.architecture() != object::Architecture::I386 {
        return Default::default();
    }
    let mut branches: BTreeMap<_, _> = targets
        .iter()
        .map(|(stub, target)| (*stub, *target))
        .collect();
    for section in file
        .sections()
        .filter(|section| section.kind() == object::SectionKind::Text)
    {
        let Ok(bytes) = section.data() else { continue };
        let decoder = iced_x86::Decoder::with_ip(
            32,
            bytes,
            section.address(),
            iced_x86::DecoderOptions::NONE,
        );
        for instruction in decoder {
            if matches!(
                instruction.flow_control(),
                iced_x86::FlowControl::Call | iced_x86::FlowControl::UnconditionalBranch
            ) && instruction.op0_kind() == iced_x86::OpKind::NearBranch32
                && let Some(target) = targets.get(&instruction.near_branch_target())
            {
                branches.insert(instruction.ip(), *target);
            }
        }
    }
    branches
}

#[cfg(test)]
mod tests {
    use super::{aarch64_slots, x86_slots};

    #[test]
    fn i386_stubs_reach_slots_in_a_table_without_a_section_of_its_own() {
        let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
            .join("tests/fixtures/metrics/relocations.i386.O2.stripped.elf");
        let mut bytes = std::fs::read(path).unwrap();
        let stubs = |bytes: &[u8]| super::stubs(&object::File::parse(bytes).unwrap());
        let expected = stubs(&bytes);
        assert!(!expected.is_empty());
        // The section that holds the slots is then called `.got`.
        let name = b".got.plt\0";
        let at = bytes
            .windows(name.len())
            .position(|window| window == name)
            .unwrap();
        bytes[at + 4] = 0;
        assert_eq!(stubs(&bytes), expected);
    }

    #[test]
    fn code_at_the_last_addresses_holds_no_stubs() {
        for architecture in [
            object::Architecture::X86_64,
            object::Architecture::I386,
            object::Architecture::Aarch64,
        ] {
            // jmp [rip - 6], whose slot is the stub itself.
            let code = [0xff, 0x25, 0xfa, 0xff, 0xff, 0xff, 0x66, 0x90];
            let base = u64::MAX - 7;
            let slots = [base].into();
            assert!(super::stub_runs(architecture, &code, base, &slots, None).is_empty());
        }
    }

    #[test]
    fn stubs_jump_through_their_slots() {
        // jmp [rip + 0x10] at 0x1000: the slot is 0x1016.
        assert_eq!(
            x86_slots(&[0xff, 0x25, 0x10, 0x00, 0x00, 0x00], 0x1000),
            vec![(0x1000, 0x1016)]
        );
        // adrp x16, +1 page; ldr x17, [x16, #0x18] at 0x2000: slot 0x3018.
        let code: Vec<u8> = [0xb000_0010u32, 0xf940_0e11]
            .iter()
            .flat_map(|word| word.to_le_bytes())
            .collect();
        assert_eq!(aarch64_slots(&code, 0x2000), vec![(0x2000, 0x3018)]);
        let mut guarded = 0xd503_245f_u32.to_le_bytes().to_vec();
        guarded.extend(code);
        assert_eq!(aarch64_slots(&guarded, 0x1ffc), vec![(0x1ffc, 0x3018)]);
        let words = [0xe28f_c600u32, 0xe28c_ca01, 0xe5bc_f024];
        let code: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
        for base in [0x1000, u64::from(u32::MAX) - 11] {
            let expected = (base as u32)
                .wrapping_add(8)
                .wrapping_add(0x1000)
                .wrapping_add(0x24);
            assert_eq!(
                super::arm_slots(&code, base),
                vec![(base, u64::from(expected))]
            );
            assert_eq!(super::arm_slots(&code[..11], base), Vec::new());
        }
        assert!(super::arm_slots(&code, u64::from(u32::MAX) - 7).is_empty());
        assert!(super::arm_slots(&code, u64::MAX).is_empty());
        for index in 0..3 {
            let mut invalid = words;
            invalid[index] ^= 1 << 16;
            let code: Vec<u8> = invalid.iter().flat_map(|word| word.to_le_bytes()).collect();
            assert!(super::arm_slots(&code, 0x1000).is_empty());
        }
    }
}

#[cfg(kani)]
mod proofs {
    /// Each matched pair gives the slot the Arm definition of ADRP and of
    /// LDR (unsigned offset, 64-bit) names, written here from the bit
    /// fields rather than from `aarch64_slots`; other pairs give nothing.
    #[kani::proof]
    #[kani::unwind(4)]
    fn aarch64_slots_follow_adrp_and_ldr() {
        let adrp: u32 = kani::any();
        let ldr: u32 = kani::any();
        let base: u64 = kani::any();
        let mut bytes = [0; 8];
        bytes[..4].copy_from_slice(&adrp.to_le_bytes());
        bytes[4..].copy_from_slice(&ldr.to_le_bytes());
        let slots = super::aarch64_slots(&bytes, base);
        // ADRP: op=1, Rd=x16. LDR: size=11, opc=01, Rn=x16, Rt=x17.
        let is_adrp = adrp >> 31 == 1 && (adrp >> 24) & 0x1f == 0x10 && adrp & 0x1f == 16;
        let is_ldr = ldr >> 22 == 0x3e5 && (ldr >> 5) & 0x1f == 16 && ldr & 0x1f == 17;
        if is_adrp && is_ldr {
            let immediate = ((adrp >> 29) & 0x3) | ((adrp >> 3) & 0x1f_fffc);
            let signed = if immediate & (1 << 20) != 0 {
                i128::from(immediate) - (1 << 21)
            } else {
                i128::from(immediate)
            };
            let page = i128::from(base & !0xfff) + signed * 4096;
            let slot = page + i128::from((ldr >> 10) & 0xfff) * 8;
            assert_eq!(slots, [(base, slot.rem_euclid(1 << 64) as u64)]);
            kani::cover!(signed < 0 && base < 0x1000, "the page wraps below zero");
        } else {
            assert!(slots.is_empty());
        }
    }
}
