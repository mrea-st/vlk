//! Conservative A32 normalization; Thumb and PC-relative data are not accepted.

use rustc_hash::FxHashSet;

use vlk_analysis::lift::arm32_instruction;
use vlk_loader::loader::ArmMode;

use super::super::{Body, DirectCall};

pub(super) fn normalize(
    body: &mut Body,
    addr: u64,
    end: u64,
    relocated: &FxHashSet<usize>,
    information: &mut usize,
) -> Option<()> {
    if !body.bytes.len().is_multiple_of(4) || end > u64::from(u32::MAX) {
        return None;
    }
    let mut last_end = 0;
    let mut terminal = false;
    let mut local_targets = Vec::new();
    for offset in (0..body.bytes.len()).step_by(4) {
        let chunk: [u8; 4] = body.bytes[offset..offset + 4]
            .try_into()
            .expect("four-byte word");
        let word = u32::from_le_bytes(chunk);
        if word == 0xe320_f000 || word == 0xe1a0_0000 || word == 0 {
            continue;
        }
        *information += 4;
        last_end = offset + 4;
        let Some(instruction) = arm32_instruction(&chunk, ArmMode::Arm, false) else {
            return None;
        };
        terminal = instruction.ends();
        let target = addr
            .checked_add(offset as u64)
            .and_then(|pc| instruction.target(pc))
            .filter(|_| !instruction.exchanges());
        let Some(target) = target else {
            if instruction.uses_counter() {
                return None;
            }
            continue;
        };
        let external = !(addr..end).contains(&target) || relocated.contains(&offset);
        if instruction.calls() || external {
            body.bytes[offset..offset + 4].copy_from_slice(&(word & 0xff00_0000).to_le_bytes());
            body.calls.push(DirectCall {
                offset,
                width: 4,
                target,
            });
        } else {
            local_targets.push(target);
        }
    }
    if local_targets
        .iter()
        .any(|target| !(target - addr).is_multiple_of(4))
    {
        return None;
    }
    if terminal {
        if local_targets
            .iter()
            .any(|target| *target >= addr + last_end as u64)
        {
            return None;
        }
        body.bytes.truncate(last_end);
    }
    Some(())
}
