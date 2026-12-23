use super::{Region, lsda};
use crate::loader::Image;

pub(super) fn regions(image: &Image, rows: &mut lsda::Rows) -> Vec<Region> {
    let mut regions = Vec::new();
    let Some(section) = image
        .sections
        .iter()
        .find(|section| section.name == "__unwind_info")
    else {
        return regions;
    };
    let base = image.base;
    let bytes = image.held_bytes(section);
    let field = |at: usize| Some(image.value(bytes.get(at..at.checked_add(4)?)?) as usize);
    let (Some(1), Some(index), Some(count)) = (field(0), field(20), field(24)) else {
        return regions;
    };
    let index = bytes.get(index..).unwrap_or_default().as_chunks::<12>().0;
    // The entries of each row follow those of the row before it.
    let mut read = 0;
    for rows_beside in index[..index.len().min(count)].windows(2) {
        let [start, end] =
            [&rows_beside[0], &rows_beside[1]].map(|row| image.value(&row[8..]) as usize);
        if start < read || end < start || (end - start) % 8 != 0 {
            continue;
        }
        let Some(entries) = bytes.get(start..end) else {
            continue;
        };
        read = end;
        for entry in entries.as_chunks::<8>().0 {
            let [function, table] =
                [&entry[..4], &entry[4..]].map(|field| base.checked_add(image.value(field)));
            let (Some(function), Some(table)) = (function, table) else {
                continue;
            };
            if !image.functions.contains_key(&function) {
                continue;
            }
            regions.extend(lsda::read(image, table, function, rows));
        }
    }
    regions
}

#[cfg(test)]
mod tests {
    use crate::loader::{Image, NameSource, Section, upsert};

    #[test]
    fn entries_are_read_once_and_end_with_the_file() {
        let mut bytes = vec![0; 0x158];
        // One call at the start of the function, with its landing pad at 8.
        bytes[0x80..0x88].copy_from_slice(&[0xff, 0xff, 1, 4, 0, 4, 8, 0]);
        let mut put = |at: usize, value: u32| {
            bytes[0x100 + at..][..4].copy_from_slice(&value.to_le_bytes());
        };
        put(0, 1);
        put(20, 28);
        put(24, 4);
        // The rows lead to the same entry again and again.
        for (row, entries) in [80, 88, 80, 88].into_iter().enumerate() {
            put(28 + row * 12 + 8, entries);
        }
        put(84, 0x80);
        let mut image = Image::from_code(vlk_base::target::Isa::AArch64, 0x1000, bytes);
        image.base = 0x1000;
        image.sections = [("__text", 0, 0x100), ("__unwind_info", 0x100, 1 << 40)]
            .map(|(name, offset, size)| Section {
                name: name.to_owned(),
                vaddr: 0x1000 + offset,
                size,
                file_offset: Some(offset),
                file_size: size,
                executable: name == "__text",
                loaded: true,
                read_only: true,
            })
            .to_vec()
            .into();
        upsert(&mut image.functions, 0x1000, None, None, NameSource::Unwind);
        let regions = super::regions(&image, &mut super::lsda::Rows::new(64));
        let found: Vec<_> = regions
            .iter()
            .map(|region| (region.start, region.end, region.landing_pad))
            .collect();
        assert_eq!(found, [(0x1000, 0x1004, 0x1008)]);
    }
}
