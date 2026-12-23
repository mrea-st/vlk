use object::read::macho::{LoadCommandVariant, MachHeader, MachOFile};
use vlk_base::target::Isa;

pub(super) mod fileset;
pub(super) mod fixups;

use super::{ArmMode, Image, NameSource, upsert};

/// The linker records leaf functions too, including ones without unwind rows.
pub(super) fn add_functions(file: &object::File<'_>, image: &mut Image) {
    match file {
        object::File::MachO32(file) => add_functions_of(file, image),
        object::File::MachO64(file) => add_functions_of(file, image),
        _ => {}
    }
}

/// The addresses the table of function starts gives, each a distance from the
/// one before, the first from the start of the text segment.
pub(super) fn function_starts(
    table: &[u8],
    base: u64,
) -> object::Result<object::read::macho::FunctionStartsIterator<'_>> {
    let endian = object::LittleEndian;
    object::macho::LinkeditDataCommand {
        cmd: object::U32::new(endian, object::macho::LC_FUNCTION_STARTS),
        cmdsize: object::U32::new(endian, 16),
        dataoff: object::U32::new(endian, 0),
        datasize: object::U32::new(endian, table.len() as u32),
    }
    .function_starts(endian, table, base)
}

fn add_functions_of<'data, Mach: MachHeader<Endian = object::Endianness>>(
    file: &MachOFile<'data, Mach>,
    image: &mut Image,
) {
    let endian = file.endian();
    let Ok(mut commands) = file.macho_load_commands() else {
        return;
    };
    let mut text = None;
    let mut entry = None;
    let mut function_starts_command = None;
    while let Ok(Some(command)) = commands.next() {
        match command.variant() {
            Ok(LoadCommandVariant::Segment32(segment, _))
                if segment.segname.starts_with(b"__TEXT\0") =>
            {
                text = Some((
                    u64::from(segment.vmaddr.get(endian)),
                    u64::from(segment.fileoff.get(endian)),
                ));
            }
            Ok(LoadCommandVariant::Segment64(segment, _))
                if segment.segname.starts_with(b"__TEXT\0") =>
            {
                text = Some((segment.vmaddr.get(endian), segment.fileoff.get(endian)));
            }
            Ok(LoadCommandVariant::LinkeditData(command))
                if command.cmd.get(endian) == object::macho::LC_FUNCTION_STARTS =>
            {
                function_starts_command = Some(command);
            }
            Ok(LoadCommandVariant::EntryPoint(command)) => {
                entry = Some(command.entryoff.get(endian));
            }
            _ => {}
        }
    }
    let Some((base, file_offset)) = text else {
        return;
    };
    // The lowest bit of a 32-bit ARM address marks Thumb code.
    let code_at = |image: &mut Image, address: u64| {
        let start = if image.isa == Isa::Arm32 {
            address & !1
        } else {
            address
        };
        let code = image
            .section_at(start)
            .is_some_and(|section| section.executable);
        if code && image.isa == Isa::Arm32 {
            image.arm_modes.entry(start).or_insert(if address & 1 != 0 {
                ArmMode::Thumb
            } else {
                ArmMode::Arm
            });
        }
        code.then_some(start)
    };
    if let Some(address) = entry
        .and_then(|entry| entry.checked_sub(file_offset))
        .and_then(|offset| base.checked_add(offset))
        .and_then(|address| code_at(image, address))
    {
        image.entry = Some(address);
        upsert(&mut image.functions, address, None, None, NameSource::Entry);
        if let Some(function) = image.functions.get_mut(&address) {
            function.merge(Some("main".to_owned()), None, NameSource::Entry);
        }
    }
    let Some(function_starts_command) = function_starts_command else {
        return;
    };
    let mut starts = Vec::new();
    let mut after = None;
    let mut read = || -> Result<(), String> {
        let mut addresses = function_starts_command
            .function_starts(endian, file.data(), base)
            .map_err(|error| error.to_string())?;
        while let Some(address) = addresses.next().map_err(|error| error.to_string())? {
            // Each start depends on those before it, so none after a wrong
            // one is right.
            let start =
                code_at(image, address).ok_or_else(|| format!("{address:#x} is not in code"))?;
            starts.push(start);
        }
        Ok(())
    };
    let cause = read().err();
    if let Some(cause) = cause {
        image.unread.note("function starts", cause);
        // The last one ends where the next would have begun.
        if let Some(last) = starts.last() {
            upsert(
                &mut image.functions,
                *last,
                None,
                None,
                NameSource::FunctionStarts,
            );
        }
        after = starts.pop();
    }
    for (index, &address) in starts.iter().enumerate() {
        let Some(section) = image.section_at(address) else {
            continue;
        };
        let Some(end) = section.vaddr.checked_add(section.size) else {
            continue;
        };
        let next = starts.get(index + 1).or(after.as_ref()).copied();
        let end = next.unwrap_or(end).min(end);
        let Some(size) = end.checked_sub(address).filter(|size| *size != 0) else {
            continue;
        };
        image.fragments.remove(&address);
        upsert(
            &mut image.functions,
            address,
            None,
            Some(size),
            NameSource::FunctionStarts,
        );
        if let Some(function) = image.functions.get_mut(&address) {
            function.size = Some(size);
            function.size_estimated = false;
        }
    }
}

#[cfg(kani)]
mod proofs;

#[cfg(test)]
mod tests {
    #[test]
    fn function_starts_are_kept_as_far_as_the_table_can_be_read() {
        let starts = |table: &[u8]| {
            let mut starts = super::function_starts(table, 0x1000).unwrap();
            let mut found = Vec::new();
            loop {
                match starts.next() {
                    Ok(Some(start)) => found.push(start),
                    Ok(None) => return (found, true),
                    Err(_) => return (found, false),
                }
            }
        };
        assert_eq!(starts(&[0x80, 8, 0x10, 0, 4]), (vec![0x1400, 0x1410], true));
        assert_eq!(starts(&[0x10, 0x80]), (vec![0x1010], false));
    }

    #[test]
    fn a_start_outside_code_ends_the_list_and_is_recorded() {
        let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
            .join("tests/fixtures");
        let Some((bytes, table)) = std::fs::read_dir(path).unwrap().find_map(|entry| {
            let bytes = std::fs::read(entry.ok()?.path()).ok()?;
            let table = starts_table(&bytes)?;
            (table.len() > 8).then_some((bytes, table))
        }) else {
            panic!("a Mach-O fixture with function starts");
        };
        let load = |bytes: &[u8]| {
            let input = tempfile(bytes);
            let image = crate::loader::load_file(&input).unwrap();
            std::fs::remove_file(input).unwrap();
            image
        };
        let whole = load(&bytes);
        assert!(whole.unread.is_empty());
        let mut damaged = bytes;
        damaged[table.start + 2..table.end].fill(0xff);
        let damaged = load(&damaged);
        let (part, count, _) = damaged.unread.parts().next().unwrap();
        assert_eq!((part, count), ("function starts", 1));
        assert!(damaged.functions.values().any(|function| {
            function
                .sources
                .contains(&crate::loader::NameSource::FunctionStarts)
        }));
    }

    fn starts_table(bytes: &[u8]) -> Option<std::ops::Range<usize>> {
        let object::File::MachO64(file) = object::File::parse(bytes).ok()? else {
            return None;
        };
        let mut commands = file.macho_load_commands().ok()?;
        while let Some(command) = commands.next().ok()? {
            if let Ok(super::LoadCommandVariant::LinkeditData(command)) = command.variant()
                && command.cmd.get(file.endian()) == object::macho::LC_FUNCTION_STARTS
            {
                let start = command.dataoff.get(file.endian()) as usize;
                return Some(start..start + command.datasize.get(file.endian()) as usize);
            }
        }
        None
    }

    fn tempfile(bytes: &[u8]) -> std::path::PathBuf {
        static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let number = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "vlk-function-starts-{}-{number}",
            std::process::id()
        ));
        std::fs::write(&path, bytes).unwrap();
        path
    }
}
