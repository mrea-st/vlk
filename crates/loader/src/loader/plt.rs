mod pe;

use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

use object::read::{
    File as ObjFile, Object, ObjectSection, ObjectSegment, ObjectSymbol, ObjectSymbolTable,
};
use object::{RelocationFlags, RelocationTarget, SymbolIndex};

use super::argument_stubs::{ArgumentStub, Held};
use super::discover::{Decode, Transfer, sweep};
use super::relocate::{fills_pointer, indirect, placed_at_load, thread};
use super::{Image, Pointer};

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
        // The function a descriptor holds is not the variable it is of.
        if thread::fills_descriptor(file.architecture(), &relocation) {
            return None;
        }
        let symbol = symbols.symbol_by_index(index).ok()?;
        let name = symbol.name().ok()?;
        (!name.is_empty() && (placed_at_load(file, &symbol) || !outside))
            .then(|| (slot, name.to_owned()))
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
/// The slots of the linkage stubs, which a program at a fixed address has, and the pointers in
/// its data have some.
fn mips_imports(file: &ObjFile) -> FxHashMap<u64, String> {
    let mut imports = named_slots(file, true).unwrap_or_default();
    let relocations = file.dynamic_relocations().into_iter().flatten();
    let linked: FxHashSet<u64> = relocations
        .filter(|(_, relocation)| {
            matches!(relocation.flags(), RelocationFlags::Elf { r_type }
                if fills_pointer(file.architecture(), r_type.0))
        })
        .map(|(slot, _)| slot)
        .collect();
    imports.retain(|slot, _| linked.contains(slot));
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
        if name.is_empty() || !placed_at_load(file, &symbol) {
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
pub(super) fn stubs(file: &ObjFile, decoder: Option<&dyn Decode>) -> Vec<(u64, String)> {
    if let ObjFile::Pe32(pe) = file {
        return self::pe::stubs(pe, decoder);
    }
    if let ObjFile::Pe64(pe) = file {
        return self::pe::stubs(pe, decoder);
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
            object::Architecture::I386 => x86_slots(bytes, section.address(), false, got).collect(),
            object::Architecture::X86_64 => {
                x86_slots(bytes, section.address(), true, None).collect()
            }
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
            object::Architecture::Mips | object::Architecture::Mips64 => {
                mips_slots(bytes, section.address(), file.is_little_endian())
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
    let jump = code.get(start..)?;
    let slot = x86_jump(jump, address + start as u64, wide, table)?;
    match &jump[6..] {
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
/// the code: it loads what a slot holds into r11 and jumps there. The slot's
/// address is absolute or counted from r30, which holds the address of the
/// global offset table, or 0x8000 past the start of the `.got2` that the object of
/// its callers brought; a slot within reach of one displacement needs no upper half.
fn powerpc_stubs(file: &ObjFile, slots: &FxHashMap<u64, String>) -> Vec<(u64, String)> {
    const TAIL: [u32; 2] = [0x7d69_03a6, 0x4e80_0420];
    let table = powerpc_table(file);
    let second = file.section_by_name(".got2");
    let bases: Vec<u64> = table
        .into_iter()
        .chain(second.map(|section| section.address().wrapping_add(0x8000)))
        .collect();
    let callers = powerpc_callers(file, table);
    let low = |word: u32| word as u16 as i16 as u32;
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
        for index in 0..words.len() {
            let (offset, absolute) = match words[index..] {
                // lis r11, high or addis r11, r30, high; lwz r11, low(r11)
                [upper, load, move_to, jump, ..]
                    if matches!(upper & 0xffff_0000, 0x3d60_0000 | 0x3d7e_0000)
                        && load & 0xffff_0000 == 0x816b_0000
                        && [move_to, jump] == TAIL =>
                {
                    let offset = (upper << 16).wrapping_add(low(load));
                    (offset, upper & 0xffff_0000 == 0x3d60_0000)
                }
                // lwz r11, low(r30)
                [load, move_to, jump, ..]
                    if load & 0xffff_0000 == 0x817e_0000 && [move_to, jump] == TAIL =>
                {
                    (low(load), false)
                }
                _ => continue,
            };
            let address = section.address().wrapping_add(index as u64 * 4);
            // A linker counts from the table as well where the callers were not compiled for that.
            let (first, others) = if absolute {
                (None, &[0][..])
            } else {
                (callers.get(&address), &bases[..])
            };
            if let Some(name) = first.into_iter().flatten().chain(others).find_map(|base| {
                let slot = base.wrapping_add(u64::from(offset)) & 0xffff_ffff;
                slots.get(&slot)
            }) {
                stubs.push((address, name.clone()));
            }
        }
    }
    stubs
}

/// The address of `_GLOBAL_OFFSET_TABLE_` in a linked 32-bit PowerPC file. A table that code
/// finds by calling it begins with the `blrl` before that address.
pub(super) fn powerpc_table(file: &ObjFile) -> Option<u64> {
    const BLRL: [u8; 4] = [0x4e, 0x80, 0, 0x21];
    if file.architecture() != object::Architecture::PowerPc
        || file.kind() == object::ObjectKind::Relocatable
    {
        return None;
    }
    file.symbols()
        .find(|symbol| symbol.name() == Ok("_GLOBAL_OFFSET_TABLE_"))
        .map(|symbol| symbol.address())
        .or_else(|| {
            let table = file.section_by_name(".got")?;
            let called = table.data().is_ok_and(|data| data.starts_with(&BLRL));
            Some(table.address().wrapping_add(if called { 4 } else { 0 }))
        })
}

/// What r30 holds at the calls of 32-bit PowerPC code, by the address called. A function
/// sets it from its own address, or to `table` by a call to the word before that.
fn powerpc_callers(file: &ObjFile, table: Option<u64>) -> FxHashMap<u64, Vec<u64>> {
    use super::segments::{POWERPC_LINK, POWERPC_WINDOW, powerpc_distance};
    const TAKE: u32 = 0x7fc8_02a6; // mflr r30
    let held = |at: u64| {
        let section = file
            .sections()
            .filter(super::relocate::allocated)
            .find(|section| at.wrapping_sub(section.address()) < section.size())?;
        let bytes = section.data_range(at, 4).ok()??;
        Some(u32::from_be_bytes(bytes.try_into().ok()?))
    };
    let mut found: FxHashMap<u64, Vec<u64>> = FxHashMap::default();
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
        let mut pointer = None;
        // What the link register holds, but for the return addresses of calls.
        let mut link = None;
        for (index, &word) in words.iter().enumerate() {
            let at = section.address().wrapping_add(index as u64 * 4);
            if word >> 16 == 0x9421 {
                pointer = None; // stwu r1, a new frame
            } else if word == POWERPC_LINK {
                link = Some(at.wrapping_add(4));
            } else if word == TAKE
                && let Some(address) = link
            {
                let after = &words[index + 1..words.len().min(index + 1 + POWERPC_WINDOW)];
                pointer = if link == table {
                    table
                } else {
                    powerpc_distance(after, 30, address, held)
                        .map(|distance| address.wrapping_add_signed(distance) & 0xffff_ffff)
                };
            } else if word & 0xfc00_0003 == 0x4800_0001 {
                let distance = ((word & 0x03ff_fffc) << 6) as i32 >> 6;
                let target = at.wrapping_add_signed(distance.into()) & 0xffff_ffff;
                link = table.filter(|table| target == table.wrapping_sub(4));
                if let (Some(pointer), None) = (pointer, link) {
                    let bases = found.entry(target).or_default();
                    if !bases.contains(&pointer) {
                        bases.push(pointer);
                    }
                }
            }
        }
    }
    found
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

/// `(stub address, slot)` for each `lui $15, %hi(slot)` followed by the `lw $25, %lo(slot)($15)`
/// or `ld` and, in either order, the jump to `$25` and the `addiu $24, $15, %lo(slot)`.
fn mips_slots(bytes: &[u8], base: u64, little_endian: bool) -> Vec<(u64, u64)> {
    let word = |bytes: &[u8; 4]| {
        if little_endian {
            u32::from_le_bytes(*bytes)
        } else {
            u32::from_be_bytes(*bytes)
        }
    };
    let words: Vec<u32> = bytes.as_chunks::<4>().0.iter().map(word).collect();
    let mut slots = Vec::new();
    for (index, instructions) in words.windows(4).enumerate() {
        let [upper, load, third, fourth] = *instructions else {
            continue;
        };
        // `jr $25`, which release 6 writes as `jalr $0, $25`.
        let jumps = |word: u32| matches!(word, 0x0320_0008 | 0x0320_0009);
        let adds = |word: u32| matches!(word >> 16, 0x25f8 | 0x65f8) && word as u16 == load as u16;
        if upper >> 16 != 0x3c0f
            || !matches!(load >> 16, 0x8df9 | 0xddf9)
            || !(jumps(third) && adds(fourth) || adds(third) && jumps(fourth))
        {
            continue;
        }
        let high = i64::from((upper << 16) as i32);
        let slot = high.wrapping_add(i64::from(load as i16)) as u64;
        let narrow = load >> 16 == 0x8df9;
        slots.push((
            base.wrapping_add(index as u64 * 4),
            if narrow { slot & 0xffff_ffff } else { slot },
        ));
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
    match file {
        ObjFile::MachO32(macho) => indirect_entries(macho, stubs),
        ObjFile::MachO64(macho) => indirect_entries(macho, stubs),
        _ => Vec::new(),
    }
}

fn indirect_entries<Mach>(
    macho: &object::read::macho::MachOFile<'_, Mach>,
    stubs: bool,
) -> Vec<(u64, String)>
where
    Mach: object::read::macho::MachHeader<Endian = object::Endianness>,
{
    let stub = |kind| kind == object::macho::S_SYMBOL_STUBS;
    let entries = indirect_symbols(macho, |kind| stub(kind) == stubs);
    let named = entries.into_iter().filter_map(|(address, index)| {
        // A slot the linker bound to a local definition names no import, but a stub
        // may reach a weak definition of this file.
        let symbol = macho.symbol_by_index(index).ok()?;
        let name = symbol.name().ok()?;
        (!name.is_empty() && (stubs || symbol.is_undefined())).then(|| (address, name.to_owned()))
    });
    named.collect()
}

/// `(address, symbol)` for each pointer of a Mach-O object that a linker fills with the
/// address of a symbol.
pub(super) fn pointers_to_fill(file: &ObjFile) -> Vec<(u64, SymbolIndex)> {
    if file.kind() != object::ObjectKind::Relocatable {
        return Vec::new();
    }
    let pointers = |kind| kind == object::macho::S_NON_LAZY_SYMBOL_POINTERS;
    match file {
        ObjFile::MachO32(macho) => indirect_symbols(macho, pointers),
        ObjFile::MachO64(macho) => indirect_symbols(macho, pointers),
        _ => Vec::new(),
    }
}

/// `(address, symbol)` for each entry of the sections of the types `wanted` that the
/// indirect symbol table gives a symbol.
fn indirect_symbols<Mach>(
    macho: &object::read::macho::MachOFile<'_, Mach>,
    wanted: impl Fn(object::macho::SectionType) -> bool,
) -> Vec<(u64, SymbolIndex)>
where
    Mach: object::read::macho::MachHeader<Endian = object::Endianness>,
{
    use object::read::macho::Section as _;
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
        let kind = header.section_type(endian);
        if !wanted(kind) {
            continue;
        }
        let Ok(indices) = header.indirect_symbols(endian, table) else {
            continue;
        };
        let stride = if kind == object::macho::S_SYMBOL_STUBS {
            u64::from(header.symbol_stub_size(endian))
        } else if macho.is_64() {
            8
        } else {
            4
        };
        for (position, entry) in indices.iter().enumerate() {
            let address = (position as u64)
                .checked_mul(stride)
                .and_then(|offset| header.addr(endian).into().checked_add(offset));
            if let (Some(address), Some(index)) = (address, entry.get(endian).index()) {
                entries.push((address, SymbolIndex(index as usize)));
            }
        }
    }
    entries
}

/// The slot that the `jmp` at `address`, which `code` begins with, goes through: `table`
/// is what ebx holds in i386 code.
fn x86_jump(code: &[u8], address: u64, wide: bool, table: Option<u64>) -> Option<u64> {
    let &[0xff, form @ (0x25 | 0xa3), a, b, c, d, ..] = code else {
        return None;
    };
    let field = i32::from_le_bytes([a, b, c, d]);
    match (form, wide) {
        (0x25, true) => Some(address.wrapping_add(6).wrapping_add_signed(field.into())),
        (0x25, false) => Some(u64::from(field as u32)),
        (_, false) => Some(u64::from((table? as u32).wrapping_add_signed(field))),
        _ => None,
    }
}

/// `(address, slot)` wherever `bytes` read as a jump through memory. Those that are part of
/// other instructions give addresses where no slot is.
fn x86_slots(
    bytes: &[u8],
    base: u64,
    wide: bool,
    table: Option<u64>,
) -> impl Iterator<Item = (u64, u64)> {
    bytes.windows(6).zip(0..).filter_map(move |(code, at)| {
        let address = base.wrapping_add(at);
        Some((address, x86_jump(code, address, wide, table)?))
    })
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

/// `(stub address, function address)` for each of `stubs` of a function the file defines.
pub(super) fn local_stubs(file: &ObjFile, stubs: &[(u64, String)]) -> FxHashMap<u64, u64> {
    let definitions = |symbols: object::SymbolIterator<'_, '_>| -> FxHashMap<String, u64> {
        symbols
            .filter(|symbol| {
                !placed_at_load(file, symbol) && symbol.kind() == object::SymbolKind::Text
            })
            .filter_map(|symbol| Some((symbol.name().ok()?.to_owned(), symbol.address())))
            .collect()
    };
    let definitions = if file.format() == object::BinaryFormat::MachO {
        definitions(file.symbols())
    } else {
        definitions(file.dynamic_symbols())
    };
    stubs
        .iter()
        .filter_map(|(stub, name)| definitions.get(name).map(|target| (*stub, *target)))
        .collect()
}

/// The same for the stubs of a Mach-O image that no symbol names: what the slot of each holds
/// once the image is loaded, unless the program can write there later.
pub(super) fn bound_stubs(file: &ObjFile, image: &Image) -> Vec<(u64, u64)> {
    if file.format() != object::BinaryFormat::MachO {
        return Vec::new();
    }
    let fixed: Vec<Range<u64>> = file
        .segments()
        .filter(|segment| {
            matches!(segment.flags(), object::SegmentFlags::MachO { flags, initprot, .. }
                if flags.contains(object::macho::SG_READ_ONLY)
                    || !initprot.contains(object::macho::VM_PROT_WRITE))
        })
        .map(|segment| segment.address()..segment.address().saturating_add(segment.size()))
        .collect();
    let mut stubs = Vec::new();
    for section in file.sections() {
        let (Ok(name), Ok(bytes)) = (section.name(), section.data()) else {
            continue;
        };
        if !is_stub_section(name) {
            continue;
        }
        match file.architecture() {
            object::Architecture::Aarch64 => {
                stubs.extend(macho_aarch64_slots(bytes, section.address()));
            }
            object::Architecture::X86_64 => {
                stubs.extend(x86_slots(bytes, section.address(), true, None));
            }
            _ => {}
        }
    }
    stubs.retain_mut(|(_, slot)| {
        let Some(Pointer::Address(target)) = image.read_pointer(*slot) else {
            return false;
        };
        let held = fixed.iter().any(|segment| segment.contains(slot));
        *slot = target;
        held && image
            .section_at(target)
            .is_some_and(|section| section.executable && !section.holds_stubs())
    });
    stubs
}

/// `(stub address, slot)` for each stub of Mach-O code for `AArch64`, whose pointer may be
/// signed.
fn macho_aarch64_slots(bytes: &[u8], base: u64) -> Vec<(u64, u64)> {
    let words = bytes.as_chunks::<4>().0;
    let mut slots = Vec::new();
    let mut at = 0;
    while at < words.len() {
        let address = base.wrapping_add(4 * at as u64);
        let code = words[at..].iter().map(|word| u32::from_le_bytes(*word));
        let Some((stub, size)) = ArgumentStub::any(code, address) else {
            at += 1;
            continue;
        };
        if let (Held::Pointer(slot), []) = (stub.function, &stub.arguments[..]) {
            slots.push((address, slot));
        }
        at += size as usize / 4;
    }
    slots
}

/// The calls and jumps of i386 code to one of the stubs `targets`, and the stubs
/// themselves, with the function each reaches.
pub(super) fn local_branches(
    file: &ObjFile,
    targets: &FxHashMap<u64, u64>,
    decoder: Option<&dyn Decode>,
) -> BTreeMap<u64, u64> {
    let mut branches = BTreeMap::new();
    if file.architecture() != object::Architecture::I386 || targets.is_empty() {
        return branches;
    }
    branches.extend(targets);
    for section in file
        .sections()
        .filter(|section| section.kind() == object::SectionKind::Text)
    {
        let (Ok(bytes), Some(decoder)) = (section.data(), decoder) else {
            continue;
        };
        for (address, step) in sweep(decoder, bytes, section.address()) {
            if let Transfer::Call(reached) | Transfer::Jump(reached) = step.transfer
                && let Some(target) = targets.get(&reached)
            {
                branches.insert(address, *target);
            }
        }
    }
    branches
}

#[cfg(test)]
mod tests {
    use super::{aarch64_slots, x86_slots};

    #[test]
    fn powerpc_stubs_count_from_the_table_of_the_object_that_calls_them() {
        use object::write::{Object, StandardSegment};
        let mut object = Object::new(
            object::BinaryFormat::Elf,
            object::Architecture::PowerPc,
            object::Endianness::Big,
        );
        // Each of two functions: stwu 1, -16(1); bcl 20, 31, .+4; mflr 30;
        // addis 30, 30, 1; addi 30, 30, low; bl stub; blr; nop
        let caller = |low: u32, call: u32| {
            [
                0x9421_fff0,
                0x429f_0005,
                0x7fc8_02a6,
                0x3fde_0001,
                0x3bde_0000 | low & 0xffff,
                0x4800_0001 | call,
                0x4e80_0020,
                0x6000_0000,
            ]
        };
        // lwz 11, low(30); mtctr 11; bctr; nop
        let stub = |low: u32| [0x817e_0000 | low, 0x7d69_03a6, 0x4e80_0420, 0x6000_0000];
        // The functions are at 0x1000 and 0x1020, the stubs at 0x1040 and 0x1050, and the
        // tables 0x8000 before 0xa000 and 0xa010.
        let first = 0xa000u32.wrapping_sub(0x1008 + 0x10000);
        let second = 0xa010u32.wrapping_sub(0x1028 + 0x10000);
        let words = [
            &caller(first, 0x1040 - 0x1014)[..],
            &caller(second, 0x1050 - 0x1034),
            &stub(0xf000),
            &stub(0xeff4),
        ]
        .concat();
        let bytes: Vec<u8> = words.iter().flat_map(|word| word.to_be_bytes()).collect();
        let sections = [
            (
                ".text",
                StandardSegment::Text,
                object::SectionKind::Text,
                bytes,
            ),
            (
                ".got2",
                StandardSegment::Data,
                object::SectionKind::Data,
                vec![0; 32],
            ),
        ];
        for (name, segment, kind, bytes) in sections {
            let segment = object.segment_name(segment).to_vec();
            let section = object.add_section(segment, name.into(), kind);
            object.append_section_data(section, &bytes, 16);
        }
        let mut bytes = object.write().unwrap();
        // The file is a shared object, and its sections have addresses.
        bytes[17] = 3;
        let table = u32::from_be_bytes(bytes[32..36].try_into().unwrap()) as usize;
        for (at, address) in [(1, 0x1000u32), (2, 0x2000)] {
            bytes[table + at * 40 + 12..][..4].copy_from_slice(&address.to_be_bytes());
        }
        let file = object::File::parse(bytes.as_slice()).unwrap();
        let slots = [(0x9000, "one".to_owned()), (0x9004, "two".to_owned())];
        assert_eq!(
            super::powerpc_stubs(&file, &slots.into_iter().collect()),
            [(0x1040, "one".to_owned()), (0x1050, "two".to_owned())]
        );
        // Where r30 leads the callers of the second stub to no slot, it counts from `.got2`.
        let slots = [(0x9000, "one".to_owned()), (0x8ff4, "two".to_owned())];
        assert_eq!(
            super::powerpc_stubs(&file, &slots.into_iter().collect()),
            [(0x1040, "one".to_owned()), (0x1050, "two".to_owned())]
        );
    }

    /// A 64-bit Mach-O command.
    fn command(kind: u32, body: &[u8]) -> Vec<u8> {
        let length = 8 + body.len() as u32;
        [&kind.to_le_bytes(), &length.to_le_bytes(), body].concat()
    }

    #[test]
    fn mach_o_stubs_lead_to_the_functions_their_fixed_slots_hold() {
        use object::macho::{LC_SEGMENT_64, LC_SYMTAB, SG_READ_ONLY};
        const BASE: u64 = 0x1_0000_0000;
        const CODE: u32 = 0x8000_0400;
        let name = |name: &str| {
            let mut bytes = [0; 16];
            bytes[..name.len()].copy_from_slice(name.as_bytes());
            bytes
        };
        let words = |words: &[u32]| -> Vec<u8> {
            words.iter().flat_map(|word| word.to_le_bytes()).collect()
        };
        let addresses = |values: &[u64]| -> Vec<u8> {
            values
                .iter()
                .flat_map(|value| value.to_le_bytes())
                .collect()
        };
        let segment =
            |of: &str, start: u64, access: u32, flags: u32, sections: &[(&str, u64, u64, u32)]| {
                let mut body = name(of).to_vec();
                body.extend(addresses(&[BASE + start, 0x4000, start, 0x4000]));
                body.extend(words(&[access, access, sections.len() as u32, flags]));
                for (section, at, size, flags) in sections {
                    body.extend([name(section), name(of)].concat());
                    body.extend(addresses(&[BASE + at, *size]));
                    body.extend(words(&[*at as u32, 4, 0, 0, *flags, 0, 16, 0]));
                }
                command(LC_SEGMENT_64.0, &body)
            };
        let text = [
            ("__text", 0x1000, 0x20, CODE),
            ("__auth_stubs", 0x2000, 0x40, CODE | 8),
        ];
        let commands = [
            segment("__TEXT", 0, 5, 0, &text),
            segment(
                "__DATA_CONST",
                0x4000,
                3,
                SG_READ_ONLY.0,
                &[("__auth_got", 0x4000, 0x18, 6)],
            ),
            segment("__DATA", 0x8000, 3, 0, &[("__got", 0x8000, 8, 6)]),
            command(LC_SYMTAB.0, &words(&[0xc000, 1, 0xc010, 6])),
        ];
        // MH_EXECUTE for arm64
        let size: usize = commands.iter().map(Vec::len).sum();
        let mut file = words(&[
            0xfeed_facf,
            0x0100_000c,
            0,
            2,
            commands.len() as u32,
            size as u32,
            0,
            0,
        ]);
        file.extend(commands.concat());
        file.resize(0xc016, 0);
        let mut put = |at: usize, bytes: &[u8]| file[at..at + bytes.len()].copy_from_slice(bytes);
        put(0x1000, &words(&[0xd65f_03c0; 8])); // ret
        put(
            0x2000,
            &words(&[
                // adrp x17; add x17, x17, #0; ldr x16, [x17]; braa x16, x17
                0xd000_0011,
                0x9100_0231,
                0xf940_0230,
                0xd71f_0a11,
                // through the slot in the segment that is written
                0xd000_0031,
                0x9100_0231,
                0xf940_0230,
                0xd71f_0a11,
                // through a slot that holds no address of code
                0xd000_0011,
                0x9100_2231,
                0xf940_0230,
                0xd71f_0a11,
                // adrp x16; ldr x16, [x16, #0x10]; br x16; nop
                0xd000_0010,
                0xf940_0a10,
                0xd61f_0200,
                0xd503_201f,
            ]),
        );
        let function = BASE + 0x1010;
        put(0x4000, &addresses(&[function, BASE + 0x8000, function]));
        put(0x8000, &addresses(&[function]));
        put(0xc000, &words(&[1, 0x010f])); // in the first section, external
        put(0xc008, &addresses(&[function]));
        put(0xc010, b"\0_own\0");

        let source = crate::loader::Source::Memory {
            name: "stubs".into(),
            bytes: file.into(),
        };
        let image = crate::loader::load(&source, None, None, None, &|_| None, |_| false).unwrap();
        let stubs = [BASE + 0x2000, BASE + 0x2030];
        assert_eq!(
            image.local_stubs,
            stubs.iter().map(|stub| (*stub, function)).collect()
        );
        for stub in stubs {
            assert!(image.functions[&stub].is_import_stub());
            assert_eq!(image.functions[&stub].name.as_deref(), Some("_own"));
        }
        assert!(!image.functions.contains_key(&(BASE + 0x2010)));
    }

    #[test]
    fn i386_stubs_reach_slots_in_a_table_without_a_section_of_its_own() {
        let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
            .join("tests/fixtures/metrics/relocations.i386.O2.stripped.elf");
        let mut bytes = std::fs::read(path).unwrap();
        let stubs = |bytes: &[u8]| super::stubs(&object::File::parse(bytes).unwrap(), None);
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
            x86_slots(&[0xff, 0x25, 0x10, 0, 0, 0], 0x1000, true, None).collect::<Vec<_>>(),
            [(0x1000, 0x1016)]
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
        // lui t7, 3; lw t9, -0x7cd4(t7); jr t9; addiu t8, t7, -0x7cd4, and with the last two
        // the other way round.
        let words = [0x3c0f_0003u32, 0x8df9_832c, 0x0320_0008, 0x25f8_832c];
        let swapped = [words[0], words[1], words[3], words[2]];
        for words in [words, swapped] {
            let little: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
            let big: Vec<u8> = words.iter().flat_map(|word| word.to_be_bytes()).collect();
            let slot = vec![(0x2_0310, 0x2_832c)];
            assert_eq!(super::mips_slots(&little, 0x2_0310, true), slot);
            assert_eq!(super::mips_slots(&big, 0x2_0310, false), slot);
            assert!(super::mips_slots(&big, 0x2_0310, true).is_empty());
            assert!(super::mips_slots(&little[..12], 0x2_0310, true).is_empty());
        }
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
