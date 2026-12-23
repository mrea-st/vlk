//! Atomic operations on memory, for both runs.

use super::domain::Domain;
use vlk_ir::ir::{AtomicOp, BinOp, Cond};

/// Carries out `op` on `width` bytes of memory with the inputs `args`: the
/// address, then an operand and an expected value for each of `parts` equal
/// parts. Returns what each part of memory held.
pub(super) fn execute<D: Domain>(
    domain: &mut D,
    op: AtomicOp,
    width: u8,
    args: &[D::Value],
    parts: usize,
) -> Result<Vec<D::Value>, D::Error> {
    let part = width / parts as u8;
    let bits = u32::from(part) * 8;
    let Some((address, inputs)) = args.split_first().filter(|_| part != 0) else {
        return Err(domain.error("invalid atomic operands"));
    };
    let address = domain.resolve(address)?;
    let mut places = Vec::new();
    for index in 0..parts {
        let Some(at) = address.checked_add(index as u64 * u64::from(part)) else {
            return Err(domain.error("atomic memory address overflows"));
        };
        places.push((at, domain.load(at, part)?));
    }
    let old = places.iter().map(|(_, old)| old.clone()).collect();
    let input = |domain: &mut D, index: usize| match inputs.get(index) {
        Some(value) => domain.low(value, bits),
        None => Err(domain.error("missing atomic operand")),
    };
    match op {
        AtomicOp::Load => {}
        AtomicOp::CompareExchange => {
            let mut expected = Vec::new();
            for (index, (_, held)) in places.iter().enumerate() {
                let value = input(domain, index * 2 + 1)?;
                let known = domain.known(held).zip(domain.known(&value));
                if known.is_some_and(|(held, value)| held != value) {
                    return Ok(old);
                }
                expected.push(value);
            }
            for (index, (at, held)) in places.iter().enumerate() {
                let mut value = input(domain, index * 2)?;
                for ((_, held_there), expected) in places.iter().zip(&expected) {
                    value = domain.choose((Cond::Eq, held_there, expected), &value, held)?;
                }
                domain.store(*at, &value, part)?;
            }
        }
        _ => {
            let operand = input(domain, 0)?;
            for (at, held) in &places {
                let value = stored(domain, op, held, &operand, bits)?;
                domain.store(*at, &value, part)?;
            }
        }
    }
    Ok(old)
}

/// What memory that holds `held` holds after an operation without a
/// condition.
fn stored<D: Domain>(
    domain: &mut D,
    op: AtomicOp,
    held: &D::Value,
    operand: &D::Value,
    bits: u32,
) -> Result<D::Value, D::Error> {
    let binary = match op {
        AtomicOp::Add => BinOp::Add,
        AtomicOp::Sub => BinOp::Sub,
        AtomicOp::And => BinOp::And,
        AtomicOp::Or => BinOp::Or,
        AtomicOp::Xor => BinOp::Xor,
        AtomicOp::Min | AtomicOp::Max => {
            let cond = if op == AtomicOp::Min {
                Cond::Le
            } else {
                Cond::Ge
            };
            let left = domain.sign_extend(held, bits)?;
            let right = domain.sign_extend(operand, bits)?;
            return domain.choose((cond, &left, &right), held, operand);
        }
        AtomicOp::MinUnsigned => {
            return domain.choose((Cond::Ls, held, operand), held, operand);
        }
        AtomicOp::MaxUnsigned => {
            return domain.choose((Cond::Cs, held, operand), held, operand);
        }
        AtomicOp::Exchange | AtomicOp::Store | AtomicOp::Load | AtomicOp::CompareExchange => {
            return Ok(operand.clone());
        }
    };
    let value = domain.binary(binary, held, operand)?;
    domain.low(&value, bits)
}
