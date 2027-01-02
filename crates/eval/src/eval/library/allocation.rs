use super::Hook;
use crate::eval::domain::Domain;

/// Flags of the heap functions of Windows.
const ZERO_MEMORY: u64 = 8;
const IN_PLACE_ONLY: u64 = 16;

pub(super) fn call<D: Domain>(domain: &mut D, hook: Hook) -> Result<Option<D::Value>, D::Error> {
    let result = match hook {
        Hook::Allocate => {
            let size = domain.argument(0)?;
            domain.request(size, 0)?
        }
        Hook::AllocateZero => {
            let count = domain.argument(0)?;
            let size = domain.argument(1)?;
            match count.checked_mul(size) {
                Some(size) => zeroed(domain, size)?,
                None => 0,
            }
        }
        Hook::Reallocate => {
            let block = domain.argument(0)?;
            let size = domain.argument(1)?;
            reallocate(domain, block, size)?
        }
        Hook::ReallocateArray => {
            let block = domain.argument(0)?;
            let count = domain.argument(1)?;
            match count.checked_mul(domain.argument(2)?) {
                Some(size) => reallocate(domain, block, size)?,
                None => 0,
            }
        }
        Hook::Free => {
            let block = domain.argument(0)?;
            release(domain, block)?;
            0
        }
        Hook::HeapAllocate => {
            let flags = domain.argument(1)?;
            let size = domain.argument(2)?;
            match flags & ZERO_MEMORY {
                0 => domain.request(size, 0)?,
                _ => zeroed(domain, size)?,
            }
        }
        Hook::HeapReallocate => {
            let flags = domain.argument(1)?;
            let block = domain.argument(2)?;
            let size = domain.argument(3)?;
            if flags & (ZERO_MEMORY | IN_PLACE_ONLY) != 0 || block == 0 || size == 0 {
                return Err(domain.error("unsupported arguments of HeapReAlloc"));
            }
            reallocate(domain, block, size)?
        }
        Hook::HeapFree => {
            let block = domain.argument(2)?;
            release(domain, block)?;
            1
        }
        _ => return Ok(None),
    };
    Ok(Some(domain.constant(result)))
}

/// A block whose bytes are all zero.
fn zeroed<D: Domain>(domain: &mut D, size: u64) -> Result<u64, D::Error> {
    let block = domain.request(size, size)?;
    if block != 0 {
        let zeros = vec![domain.constant(0); size as usize];
        for _ in &zeros {
            domain.tick()?;
        }
        domain.write(block, &zeros)?;
    }
    Ok(block)
}

fn release<D: Domain>(domain: &mut D, block: u64) -> Result<(), D::Error> {
    if block != 0 && domain.allocations().remove(&block).is_none() {
        return Err(domain.error(&format!("free of unallocated pointer 0x{block:x}")));
    }
    Ok(())
}

fn reallocate<D: Domain>(domain: &mut D, block: u64, size: u64) -> Result<u64, D::Error> {
    if block == 0 {
        return domain.request(size, 0);
    }
    let Some(held) = domain.allocations().get(&block).copied() else {
        return Err(domain.error(&format!("realloc of unallocated pointer 0x{block:x}")));
    };
    let moved = if size == 0 {
        0
    } else {
        let moved = domain.request(size, 0)?;
        if moved == 0 {
            return Ok(0);
        }
        domain.move_block(block, moved, held.min(size))?;
        moved
    };
    domain.allocations().remove(&block);
    Ok(moved)
}
