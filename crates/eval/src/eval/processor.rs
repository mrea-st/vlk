//! The x86 processor that a program finds when it asks what it can run on.

/// The bits set of a word.
const fn bits<const N: usize>(set: [u32; N]) -> u32 {
    let mut word = 0;
    let mut index = 0;
    while index < N {
        word |= 1 << set[index];
        index += 1;
    }
    word
}

/// What `cpuid` leaves in the registers a, b, c and d for the question `leaf`: a processor of
/// 2010 on no hypervisor, without the wider vectors, whose state the system would have to keep.
pub(super) fn identify(leaf: u32) -> [u32; 4] {
    match leaf {
        0 => [
            7,
            u32::from_le_bytes(*b"Genu"),
            u32::from_le_bytes(*b"ntel"),
            u32::from_le_bytes(*b"ineI"),
        ],
        1 => [
            // The family, model and stepping.
            0x206c2,
            // The size of a cache line in words of 8 bytes, and the number of processors.
            8 << 8 | 1 << 16,
            // SSE3, PCLMULQDQ, SSSE3, CMPXCHG16B, SSE4.1, SSE4.2, POPCNT, AES.
            bits([0, 1, 9, 13, 19, 20, 23, 25]),
            // x87, TSC, CMPXCHG8B, SYSENTER, CMOV, CLFLUSH, MMX, FXSAVE, SSE, SSE2.
            bits([0, 4, 8, 11, 15, 19, 23, 24, 25, 26]),
        ],
        0x8000_0000 => [0x8000_0008, 0, 0, 0],
        // LAHF in 64-bit code; SYSCALL, no-execute pages, RDTSCP, 64-bit code.
        0x8000_0001 => [0, 0, bits([0]), bits([11, 20, 27, 29])],
        // How many bits physical and virtual addresses have.
        0x8000_0008 => [40 | 48 << 8, 0, 0, 0],
        _ => [0; 4],
    }
}
