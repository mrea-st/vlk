use super::decode::{Alu, Instruction, Op, Xlen};
use super::{Step, decode_steps, destination};
use crate::lift::Decoded;
use crate::lift::scan::starts::{Flow, Unit};

/// The address the startup code at the image's entry leaves in gp: the
/// sum of the `auipc gp` and `addi gp, gp` it begins with.
pub(crate) fn global_pointer_at_entry(image: &vlk_loader::loader::Image) -> Option<u64> {
    let entry = image.entry?;
    let section = image.section_at(entry)?;
    let available = section.vaddr.saturating_add(section.size) - entry;
    let bytes = image.read_vaddr(entry, available.min(64))?;
    let mut upper = None;
    for step in decode_steps(bytes, entry, Xlen::of(image.isa)).0 {
        let Instruction {
            op, rd, rs1, imm, ..
        } = step.instruction.instruction;
        match op {
            Op::Auipc if rd == 3 => upper = Some(step.pc.wrapping_add(imm as u64)),
            Op::Immediate {
                op: Alu::Add,
                word: false,
            } if rd == 3 && rs1 == 3 => {
                return upper.map(|upper| upper.wrapping_add(imm as u64));
            }
            _ => {}
        }
    }
    None
}

/// The instructions of `bytes` taken one after another; where one does not
/// decode, two bytes are skipped and None stands for the gap.
pub(super) fn sweep(bytes: &[u8], base: u64, xlen: Xlen) -> Vec<Option<Decoded<Step>>> {
    let mut out = Vec::new();
    let mut offset = 0;
    while offset + 1 < bytes.len() {
        let (decoded, stop) =
            decode_steps(&bytes[offset..], base.wrapping_add(offset as u64), xlen);
        for step in decoded {
            offset += usize::from(step.instruction.instruction.length);
            out.push(Some(step));
        }
        if stop.is_none() {
            break;
        }
        out.push(None);
        offset += 2;
    }
    out
}

/// The instructions of `bytes` as the search for function starts sees them.
pub(in crate::lift) fn units(bytes: &[u8], base: u64, xlen: Xlen) -> Vec<Unit> {
    let mut previous: Option<Instruction> = None;
    let mut units = Vec::new();
    for step in sweep(bytes, base, xlen).into_iter().flatten() {
        let instruction = step.instruction.instruction;
        let Instruction {
            op, rd, rs1, imm, ..
        } = instruction;
        let before = previous.replace(instruction);
        // The sum before a jump through a register chose a jump table's case.
        let chosen = before.is_some_and(|before| {
            matches!(
                before.op,
                Op::Register {
                    op: Alu::Add,
                    word: false
                }
            ) && before.rd == rs1
        });
        let target = match op {
            Op::Jal => Some(destination(xlen, step.pc, imm)),
            _ => step.instruction.far,
        };
        let flow = match op {
            Op::Unknown => continue,
            Op::Jal | Op::Jalr if rd != 0 => Flow::Call(target),
            Op::Jalr if target.is_none() && chosen => Flow::Next,
            Op::Jal | Op::Jalr => Flow::Jump(target),
            Op::Branch(_) => Flow::Branch(destination(xlen, step.pc, imm)),
            _ if instruction.always_traps() => Flow::Trap,
            _ => Flow::Next,
        };
        let adds = matches!(
            op,
            Op::Immediate {
                op: Alu::Add,
                word: false
            }
        );
        units.push(Unit {
            at: step.pc,
            next: step.next,
            flow,
            padding: op == Op::Illegal || (adds && rd == 0),
            opens: adds && rd == 2 && rs1 == 2 && imm < 0,
            enters: false,
        });
    }
    units
}

/// Whether code begins at the start of `bytes`: neither zeros nor a no-op.
pub(crate) fn opens(bytes: &[u8]) -> bool {
    !matches!(
        bytes,
        [] | [_] | [0, 0, ..] | [1, 0, ..] | [0x13, 0, 0, 0, ..]
    )
}
