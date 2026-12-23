//! Loads and stores of the lanes a mask selects.

use super::domain::Values;
use vlk_ir::ir::{BinOp, Cond};

/// The place of lane `index` of `bits` in memory at `address`, when bit `index` of `mask`
/// is set.
fn selected<D: Values>(
    domain: &mut D,
    (address, mask): (&D::Value, &D::Value),
    index: u8,
    bits: u8,
) -> Result<Option<u64>, D::Error> {
    let (place, one, zero) = (
        domain.constant(index.into()),
        domain.constant(1),
        domain.constant(0),
    );
    let bit = domain.binary(BinOp::Shr, mask, &place)?;
    let bit = domain.binary(BinOp::And, &bit, &one)?;
    if !domain.decide((Cond::Ne, &bit, &zero), true)? {
        return Ok(None);
    }
    let address = domain.resolve(address)?;
    Ok(Some(
        address.wrapping_add(u64::from(index) * u64::from(bits / 8)),
    ))
}

fn shift<D: Values>(domain: &D, index: u8, bits: u8) -> D::Value {
    domain.constant(u64::from(index % (64 / bits)) * u64::from(bits))
}

/// The slots `lanes` lanes of `bits` fill, those the mask leaves out zero. The inputs are
/// the address and the mask.
pub(super) fn load<D: Values>(
    domain: &mut D,
    (lanes, bits): (u8, u8),
    args: &[D::Value],
) -> Result<Vec<D::Value>, D::Error> {
    let [address, mask] = args else {
        return Err(D::invalid("invalid operands of a masked load"));
    };
    let mut slots = Vec::new();
    for index in 0..lanes {
        if index % (64 / bits) == 0 {
            slots.push(domain.constant(0));
        }
        let Some(at) = selected(domain, (address, mask), index, bits)? else {
            continue;
        };
        let value = domain.load(at, bits / 8)?;
        let by = shift(domain, index, bits);
        let value = domain.binary(BinOp::Shl, &value, &by)?;
        if let Some(slot) = slots.last_mut() {
            *slot = domain.binary(BinOp::Or, slot, &value)?;
        }
    }
    Ok(slots)
}

/// Stores the lanes the mask selects. The inputs are the address, the mask and the slots.
pub(super) fn store<D: Values>(
    domain: &mut D,
    (lanes, bits): (u8, u8),
    args: &[D::Value],
) -> Result<(), D::Error> {
    let [address, mask, slots @ ..] = args else {
        return Err(D::invalid("invalid operands of a masked store"));
    };
    for index in 0..lanes {
        let Some(slot) = slots.get(usize::from(index / (64 / bits))) else {
            return Err(D::invalid("a masked store lacks lanes"));
        };
        let Some(at) = selected(domain, (address, mask), index, bits)? else {
            continue;
        };
        let by = shift(domain, index, bits);
        let value = domain.binary(BinOp::Shr, slot, &by)?;
        let value = domain.low(&value, bits.into())?;
        domain.store(at, &value, bits / 8)?;
    }
    Ok(())
}
