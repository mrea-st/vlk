use super::Hook;
use crate::eval::domain::Domain;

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
                Some(size) => {
                    let block = domain.request(size, size)?;
                    if block != 0 {
                        let zeros = vec![domain.constant(0); size as usize];
                        for _ in &zeros {
                            domain.tick()?;
                        }
                        domain.write(block, &zeros)?;
                    }
                    block
                }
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
            if block != 0 && domain.allocations().remove(&block).is_none() {
                return Err(domain.error(&format!("free of unallocated pointer 0x{block:x}")));
            }
            0
        }
        _ => return Ok(None),
    };
    Ok(Some(domain.constant(result)))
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
