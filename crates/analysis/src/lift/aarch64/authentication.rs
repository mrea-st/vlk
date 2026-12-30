//! The checks compilers add after a pointer is authenticated, for processors on which a
//! failed authentication leaves an unusable pointer instead of a fault: they compare the
//! pointer with what it would be without a code and trap with a number for the key.

use vlk_arch::arch::aarch64::LR;
use vlk_loader::loader::Image;

/// `brk #0xc470` for the first of the keys IA, IB, DA and DB, which follow in order.
const TRAP: u32 = 0xd438_8e00;
const PAST_TRAP: u32 = 8;

/// Whether the branch at `pc` is the end of such a check: it passes over the trap whenever
/// authentication succeeded.
pub(super) fn ends_check(image: &Image, pc: u64) -> bool {
    let word = |offset: i64| {
        let bytes = image.read_vaddr(pc.checked_add_signed(offset * 4)?, 4)?;
        Some(u32::from_le_bytes(bytes.try_into().ok()?))
    };
    let (Some(branch), Some(trap)) = (word(0), word(1)) else {
        return false;
    };
    let key = trap.wrapping_sub(TRAP) >> 5;
    if key > 3 || trap & 0x1f != 0 {
        return false;
    }
    let authenticated = |offset: i64, register: u32| {
        word(offset).is_some_and(|word| authenticates(word, key, register))
    };
    let register = branch & 0x1f;
    // tbz register, #62
    if branch & !0x1f == 0xb6f0_0000 | PAST_TRAP / 4 << 5 {
        if authenticated(-1, register) {
            return true;
        }
        // eor register, pointer, pointer, lsl #1
        let Some(compared) = word(-1) else {
            return false;
        };
        let pointer = compared >> 5 & 0x1f;
        return compared == 0xca00_0400 | pointer << 16 | pointer << 5 | register
            && (authenticated(-2, pointer) || key < 2 && pointer == u32::from(LR));
    }
    // b.eq, after: mov stripped, pointer; xpaci or xpacd stripped; cmp pointer, stripped
    let Some(compared) = word(-1).filter(|_| branch == 0x5400_0000 | PAST_TRAP / 4 << 5) else {
        return false;
    };
    let (pointer, stripped) = (compared >> 5 & 0x1f, compared >> 16 & 0x1f);
    compared == 0xeb00_001f | stripped << 16 | pointer << 5
        && word(-2) == Some(0xdac1_43e0 | key >> 1 << 10 | stripped)
        && word(-3) == Some(0xaa00_03e0 | pointer << 16 | stripped)
        && authenticated(-4, pointer)
}

/// Whether `word` authenticates `register` with the key numbered `key`.
fn authenticates(word: u32, key: u32, register: u32) -> bool {
    let general = 0xdac1_1000 | key << 10 | register;
    let zero = 0xdac1_33e0 | key << 10 | register;
    let stack = 0xd503_23bf | key << 6;
    word & !(0x1f << 5) == general
        || word == zero
        || key < 2 && register == u32::from(LR) && word == stack
}
