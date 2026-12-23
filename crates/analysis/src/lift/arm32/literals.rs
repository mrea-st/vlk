use rustc_hash::FxHashSet;

use super::decode::Step;
use super::instruction::decode;
use crate::lift::Decoded;
use vlk_ir::ir::{Block, Stmt, StmtKind};
use vlk_loader::loader::{ArmMode, Image};
use vlk_program::program::Program;

/// Makes branches of the jumps to addresses the block itself computes, where the
/// function has an instruction there in the mode the address selects; gives those
/// addresses.
pub(super) fn resolve_jumps(
    program: &Program,
    blocks: &mut [Block],
    decoded: &[Decoded<Step>],
) -> Vec<u64> {
    let jumps = |stmt: &Stmt| matches!(stmt.kind, StmtKind::BrIndirect { .. });
    if !blocks
        .iter()
        .any(|block| block.stmts.last().is_some_and(jumps))
    {
        return Vec::new();
    }
    let proven = crate::analysis::constant_branch_targets(blocks, program);
    let starts: FxHashSet<u64> = decoded.iter().map(|step| step.pc).collect();
    let mut targets = Vec::new();
    for block in blocks {
        let (Some(last), Some(&value)) = (block.stmts.last_mut(), proven.get(&block.start)) else {
            continue;
        };
        let target = value & !1;
        let mode = if value & 1 != 0 {
            ArmMode::Thumb
        } else {
            ArmMode::Arm
        };
        if program.image().arm_mode(target) == mode && starts.contains(&target) {
            last.kind = StmtKind::Br { target };
            targets.push(target);
        }
    }
    targets
}

/// The address of the word that the instruction at `pc` loads into a register from beside
/// the code.
pub fn literal_address(image: &Image, pc: u64) -> Option<u64> {
    let bytes = image
        .read_vaddr(pc, 4)
        .or_else(|| image.read_vaddr(pc, 2))?;
    decode(bytes, image.arm_mode(pc), false)?.literal_word(pc)
}
