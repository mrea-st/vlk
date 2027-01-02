//! Loads and stores at one of several addresses, without splitting execution paths.

use std::rc::Rc;

use super::{State, Term};
use vlk_base::error::Result;
use vlk_smt::smt;

/// The addresses from the lowest to the highest that one load may choose among.
const LARGEST_SPAN: u64 = 1024;

impl State {
    /// What a load gives at `address`, one of `candidates` or, where these are only some,
    /// any from the lowest to the highest it may be. None where one of them gives no value.
    pub(super) fn load_any(
        &self,
        binary: &dyn crate::emulation::Executable,
        address: &Term,
        (candidates, limited): (&[u64], bool),
        (width, signed): (u8, bool),
    ) -> Result<Option<Term>> {
        let places: Vec<u64> = if limited {
            let (Some(&low), Some(&high)) = (candidates.first(), candidates.last()) else {
                return Ok(None);
            };
            match self.range(address, (low, high), LARGEST_SPAN)? {
                Some((lowest, highest)) => (lowest..=highest).collect(),
                None => return Ok(None),
            }
        } else {
            candidates.to_vec()
        };
        let mut entries = Vec::new();
        let mut defined = u64::MAX;
        for at in places {
            let Ok(value) = self.load_at(binary, at, (width, signed)) else {
                return Ok(None);
            };
            defined &= value.defined;
            entries.push((at, value.text));
        }
        let mut value = self.bind(chosen(&address.text, &entries))?;
        value.defined = defined;
        if !signed {
            value.bits = u32::from(width) * 8;
        }
        Ok(Some(value))
    }

    /// Stores `value` at `address`, which is one of `candidates`. False where one of them
    /// cannot be written, and nothing is stored.
    pub(super) fn store_any(
        &mut self,
        binary: &dyn crate::emulation::Executable,
        address: &Term,
        candidates: &[u64],
        (value, width): (&Term, u8),
    ) -> Result<bool> {
        let memory = self.mapped_memory(binary.image());
        let writable = |at: &u64| memory.check(*at, u64::from(width), /* write */ true);
        if !candidates.iter().all(writable) {
            return Ok(false);
        }
        let bytes = (0..width).map(|byte| self.byte_of(value, byte));
        let bytes = bytes.collect::<Result<Vec<_>>>()?;
        for &at in candidates {
            let here = format!("(= {} {})", address.text, smt::constant(at));
            let held = self.stored_bytes(binary, at, usize::from(width))?;
            for (offset, (byte, held)) in bytes.iter().zip(held).enumerate() {
                let mut chosen = self.bind(format!("(ite {here} {} {})", byte.text, held.text))?;
                chosen.defined = byte.defined & held.defined;
                chosen.bits = 8;
                Rc::make_mut(&mut self.memory).insert(at + offset as u64, chosen);
            }
        }
        Ok(true)
    }
}

/// The value beside the address that `address` is.
fn chosen(address: &str, entries: &[(u64, String)]) -> String {
    let mut entries = entries.iter().rev();
    let last = entries
        .next()
        .map_or_else(|| smt::constant(0), |(_, value)| value.clone());
    entries.fold(last, |others, (at, value)| {
        format!(
            "(ite (= {address} {}) {value} {others})",
            smt::constant(*at)
        )
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn smt_table_selection_matches_array_reads() {
        if !smt::Proofs::available() {
            return;
        }
        let mut proofs = smt::Proofs::default();
        for base in [0, 0x400000, u64::MAX - 255] {
            for count in [1, 8, 16, 32] {
                let mut entries = Vec::new();
                let held = |index: u64| {
                    smt::constant(index.wrapping_mul(0x123456789abcdef).wrapping_sub(128))
                };
                let mut reference = format!(
                    "((as const (Array (_ BitVec 64) (_ BitVec 64))) {})",
                    held(count - 1)
                );
                for index in 0..count {
                    let at = base + index;
                    entries.push((at, held(index)));
                    reference =
                        format!("(store {reference} {} {})", smt::constant(at), held(index));
                }
                proofs.predicate(
                    format!("table {base:x} {count}"),
                    &chosen("r0", &entries),
                    &format!("(select {reference} r0)"),
                );
            }
        }
        proofs.counterexample(
            "nonzero table byte is retained",
            &chosen("r0", &[(42, smt::constant(255))]),
            &smt::constant(0),
        );
        proofs.check();
    }
}
