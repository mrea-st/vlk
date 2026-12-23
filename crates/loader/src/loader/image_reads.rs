use super::Image;

pub(super) fn read_range(bytes: &[u8], slice_offset: u64, offset: u64, len: u64) -> Option<&[u8]> {
    let offset = offset.checked_sub(slice_offset)?;
    let end = offset.checked_add(len)?;
    let (Ok(start), Ok(end)) = (usize::try_from(offset), usize::try_from(end)) else {
        return None;
    };
    bytes.get(start..end)
}

pub fn bounded_bytes(image: &Image, address: u64, size: u64) -> Option<&[u8]> {
    let section = image.section_at(address)?;
    if address
        .checked_add(size)
        .is_none_or(|end| end > section.vaddr.saturating_add(section.size))
    {
        return None;
    }
    image.read_vaddr(address, size)
}

/// The `size`-byte unsigned value at `address` in the image's byte order,
/// when one section holds all of it.
pub fn word(image: &Image, address: u64, size: u64) -> Option<u64> {
    if size > 8 {
        return None;
    }
    let bytes = bounded_bytes(image, address, size)?;
    Some(unsigned(
        bytes,
        image.byte_order() != Some(object::Endianness::Big),
    ))
}

/// The text at `address` up to a zero byte in its section.
pub(crate) fn text(image: &Image, address: u64) -> Option<&str> {
    const MOST: u64 = 4096;
    let section = image.section_at(address)?;
    let size = section
        .vaddr
        .saturating_add(section.size)
        .saturating_sub(address)
        .min(MOST);
    let bytes = image.read_vaddr(address, size)?;
    let end = bytes.iter().position(|byte| *byte == 0)?;
    std::str::from_utf8(&bytes[..end]).ok()
}

/// The `width`-byte unsigned value `at` bytes into `bytes`.
pub(crate) fn field(bytes: &[u8], at: usize, width: usize, little: bool) -> Option<u64> {
    let end = at.checked_add(width)?;
    Some(unsigned(bytes.get(at..end)?, little))
}

pub(crate) fn unsigned(bytes: &[u8], little: bool) -> u64 {
    let mut value = 0u64;
    if little {
        for byte in bytes.iter().rev() {
            value = (value << 8) | u64::from(*byte);
        }
    } else {
        for byte in bytes {
            value = (value << 8) | u64::from(*byte);
        }
    }
    value
}
