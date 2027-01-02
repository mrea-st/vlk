//! The instructions that access memory in other ways than a load or a store, or the state
//! of the processor, for every engine.

use super::arm::{self, Arm};
use super::domain::Values;
use super::{atomics, lanes, processor};
use vlk_ir::ir::{Expr, MachineInstruction, RegRef};

/// The registers of an engine beside its memory.
pub(super) trait Registers: Values {
    /// The value of an operand of which the instruction uses the low `bits` bits.
    fn operand(&mut self, operand: &Expr, bits: u32) -> Result<Self::Value, Self::Error>;
    fn assign(&mut self, register: RegRef, value: Self::Value) -> Result<(), Self::Error>;
    /// The state of an ARM processor, in an engine that keeps it.
    fn arm(&mut self) -> Option<&mut Arm<Self::Value>> {
        None
    }
}

/// Carries out an instruction on memory, its order or the state of the processor.
/// Returns false for any other, which it leaves to the engine.
pub(super) fn execute<E: Registers>(
    engine: &mut E,
    instruction: &MachineInstruction,
    inputs: &[Expr],
    outputs: &[RegRef],
) -> Result<bool, E::Error> {
    let held = match *instruction {
        MachineInstruction::Fence(_)
        | MachineInstruction::X86Fence { .. }
        | MachineInstruction::Kept { .. } => return Ok(true),
        MachineInstruction::ArmHint { .. } if outputs.is_empty() => return Ok(true),
        MachineInstruction::Atomic { op, width, .. } => {
            let parts = outputs.len().max(1);
            let args = operands(engine, inputs, u32::from(width) * 8 / parts as u32)?;
            atomics::execute(engine, op, width, &args, parts)?
        }
        MachineInstruction::LoadLanes { lanes, bits } => {
            let args = operands(engine, inputs, 64)?;
            lanes::load(engine, (lanes, bits), &args)?
        }
        MachineInstruction::StoreLanes { lanes, bits } => {
            let args = operands(engine, inputs, 64)?;
            lanes::store(engine, (lanes, bits), &args)?;
            return Ok(true);
        }
        MachineInstruction::ArmUnprivileged { width, write } => {
            let mut inputs = inputs.to_vec();
            inputs.insert(1, Expr::number(1));
            let (args, lane) = (operands(engine, &inputs, 64)?, (1, 8 * width));
            if write {
                lanes::store(engine, lane, &args)?;
                return Ok(true);
            }
            lanes::load(engine, lane, &args)?
        }
        MachineInstruction::Cpuid => {
            let leaf = engine.operand(&inputs[0], 32)?;
            let leaf = engine.resolve(&leaf)?;
            let answer = processor::identify(leaf as u32);
            let answer = answer.map(|word| engine.constant(word.into()));
            answer.to_vec()
        }
        _ => match arm::execute(engine, instruction, inputs)? {
            Some(values) => values,
            None => return Ok(false),
        },
    };
    for (&output, value) in outputs.iter().zip(held) {
        engine.assign(output, value)?;
    }
    Ok(true)
}

/// The address, then the operands of which the instruction uses `bits` bits.
fn operands<E: Registers>(
    engine: &mut E,
    inputs: &[Expr],
    bits: u32,
) -> Result<Vec<E::Value>, E::Error> {
    let mut values = Vec::with_capacity(inputs.len());
    for (index, input) in inputs.iter().enumerate() {
        values.push(engine.operand(input, if index == 0 { 64 } else { bits })?);
    }
    Ok(values)
}

#[cfg(test)]
mod tests {
    use crate::eval::{Setup, state_after};
    use vlk_ir::ir::{AtomicOp, Expr, FunctionIr, MachineInstruction, Ordering, RegRef, Stmt};

    /// What memory of `width` bytes that held `old` holds after the operation;
    /// none where it was not written.
    fn stored(op: AtomicOp, width: u8, old: u64, operands: &[u64]) -> Option<u64> {
        const PLACE: u64 = 0x5000;
        let inputs = [PLACE]
            .iter()
            .chain(operands)
            .map(|value| Expr::number(*value));
        let instruction = MachineInstruction::Atomic {
            op,
            width,
            ordering: Ordering::SeqCst,
        };
        let output = RegRef::new(0, 64);
        let ir = FunctionIr::single_block(
            vlk_base::target::Isa::X86_64,
            vec![
                Stmt::machine(instruction, inputs.collect(), vec![output]),
                Stmt::ret(Expr::reg(0, 64)),
            ],
        );
        let setup = Setup {
            memory: &[(PLACE, old)],
            ..Setup::default()
        };
        let (registers, memory) = state_after(&ir, &setup).expect("runs");
        let bits = u32::from(width) * 8;
        assert_eq!(registers[&0], old & vlk_ir::ir::semantics::mask(bits));
        let after: [u8; 8] = std::array::from_fn(|byte| memory[&(PLACE + byte as u64)]);
        let after = u64::from_le_bytes(after);
        assert_eq!(after >> bits, old >> bits);
        (after != old).then_some(after & vlk_ir::ir::semantics::mask(bits))
    }

    #[test]
    fn a_program_learns_what_the_processor_can_do() {
        let ask = |leaf: u64| {
            let inputs = vec![Expr::number(leaf), Expr::number(0)];
            let outputs = (0..4).map(|register| RegRef::new(register, 64)).collect();
            let ir = FunctionIr::single_block(
                vlk_base::target::Isa::X86_64,
                vec![
                    Stmt::machine(MachineInstruction::Cpuid, inputs, outputs),
                    Stmt::ret(Expr::reg(0, 64)),
                ],
            );
            let (registers, _) = state_after(&ir, &Setup::default()).expect("runs");
            [0, 1, 2, 3].map(|register| registers[&register] as u32)
        };
        let [leaves, b, c, d] = ask(0);
        let vendor = [b, d, c].map(u32::to_le_bytes).concat();
        assert_eq!((leaves, &*vendor), (7, b"GenuineIntel".as_slice()));
        let [_, _, c, d] = ask(1);
        // AES and SSE2, but neither XSAVE nor the vectors of 256 bits.
        assert_eq!((c >> 25 & 1, d >> 26 & 1), (1, 1));
        assert_eq!((c >> 26 & 1, c >> 28 & 1), (0, 0));
        assert_eq!(ask(0x4000_0000), [0; 4]);
    }

    #[test]
    fn an_atomic_operation_leaves_its_result_in_memory() {
        assert_eq!(stored(AtomicOp::Add, 1, 0x7ff, &[1]), Some(0));
        assert_eq!(stored(AtomicOp::Sub, 2, 0x7_0000, &[1]), Some(0xffff));
        assert_eq!(stored(AtomicOp::Exchange, 4, 5, &[9]), Some(9));
        assert_eq!(stored(AtomicOp::Load, 4, 5, &[]), None);
        // 0x80 is the least signed value of 8 bits.
        assert_eq!(stored(AtomicOp::Min, 1, 0x80, &[1]), None);
        assert_eq!(stored(AtomicOp::Max, 1, 0x80, &[1]), Some(1));
        assert_eq!(stored(AtomicOp::MinUnsigned, 1, 0x80, &[1]), Some(1));
        assert_eq!(stored(AtomicOp::MaxUnsigned, 1, 0x80, &[1]), None);
        // What is expected counts as far as the width reaches.
        assert_eq!(stored(AtomicOp::CompareExchange, 4, 5, &[9, 5]), Some(9));
        let wide = [9, 0x1_0000_0005];
        assert_eq!(stored(AtomicOp::CompareExchange, 4, 5, &wide), Some(9));
        assert_eq!(stored(AtomicOp::CompareExchange, 4, 5, &[9, 6]), None);
    }
}
