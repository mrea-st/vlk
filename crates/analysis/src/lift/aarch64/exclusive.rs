use super::{
    Expr, Instruction, Lifter, Operand, RegRef, Stmt, Write, a64, destination, memory,
    register_width,
};
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::MachineInstruction;

pub(super) struct Exclusive {
    load: bool,
    /// The bytes accessed, or none for as many as the register has.
    bytes: Option<u8>,
    pair: bool,
    ordered: bool,
}

pub(super) fn exclusive(opcode: a64::Opcode) -> Option<Exclusive> {
    use a64::Opcode as O;
    let (load, bytes, pair, ordered) = match opcode {
        O::LDXR => (true, None, false, false),
        O::LDAXR => (true, None, false, true),
        O::LDXRB => (true, Some(1), false, false),
        O::LDAXRB => (true, Some(1), false, true),
        O::LDXRH => (true, Some(2), false, false),
        O::LDAXRH => (true, Some(2), false, true),
        O::LDXP => (true, None, true, false),
        O::LDAXP => (true, None, true, true),
        O::STXR => (false, None, false, false),
        O::STLXR => (false, None, false, true),
        O::STXRB => (false, Some(1), false, false),
        O::STLXRB => (false, Some(1), false, true),
        O::STXRH => (false, Some(2), false, false),
        O::STLXRH => (false, Some(2), false, true),
        O::STXP => (false, None, true, false),
        O::STLXP => (false, None, true, true),
        _ => return None,
    };
    Some(Exclusive {
        load,
        bytes,
        pair,
        ordered,
    })
}

pub(super) fn lift(lifter: &mut Lifter, ins: &Instruction, form: Exclusive) -> Option<()> {
    let Exclusive {
        load,
        bytes,
        pair,
        ordered,
    } = form;
    let ops = ins.operands;
    let first = usize::from(!load);
    // Two registers loaded that are one, or a status that is an operand of the
    // store, leave the result to the processor.
    if load && pair && ops[0] == ops[1] {
        return None;
    }
    let bits = register_width(ops[first])?;
    let address_operand = first + 1 + usize::from(pair);
    if !load && let Some(status) = destination(ops[0]) {
        let is_value = ops[first..address_operand].iter().any(
            |operand| matches!(operand, Operand::Register(_, index) if status.index == RegisterIndex::from(*index)),
        );
        let is_base = matches!(ops[address_operand],
            Operand::RegPreIndex(index, ..) if index != 31 && status.index == RegisterIndex::from(index));
        if is_value || is_base {
            return None;
        }
    }
    let mut inputs = vec![memory::memory(ops[address_operand])?.address];
    if !load {
        for operand in &ops[first..address_operand] {
            inputs.push(lifter.operand(*operand, bits)?);
        }
    }
    let count = if load && pair { 2 } else { 1 };
    let outputs: Vec<_> = (0..count)
        .map(|offset| RegRef {
            index: vlk_ir::ir::temporaries::AARCH64_OUTPUTS + offset,
            width: 64,
        })
        .collect();
    lifter.out.preserve(Write::Memory);
    for output in &outputs {
        lifter.out.preserve(Write::Register(output.index, None));
    }
    lifter.out.stmts.push(Stmt::machine(
        MachineInstruction::ArmExclusive {
            load,
            width: bytes.unwrap_or(bits / 8),
            pair,
            ordered,
        },
        inputs,
        outputs.clone(),
    ));
    for (operand, output) in ops.into_iter().zip(outputs) {
        lifter.put(operand, Expr::reg(output.index, 64))?;
    }
    Some(())
}
