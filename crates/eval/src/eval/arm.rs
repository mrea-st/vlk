//! The state of an ARM processor that its instructions read and change: the monitor of
//! exclusive accesses and, for the M profile, the registers that mask interrupts.

use super::access::Registers;
use std::collections::BTreeMap;
use vlk_base::target::Isa;
use vlk_ir::ir::{Cond, Expr, MachineInstruction, RegRef, arm32};

/// What a program changed of the state after a reset: interrupts are taken and none is handled.
#[derive(Clone)]
pub(super) struct Arm<V> {
    special: BTreeMap<u8, V>,
    /// Whether an exclusive load has no exclusive store after it.
    monitored: bool,
}

impl<V> Default for Arm<V> {
    fn default() -> Self {
        Self {
            special: BTreeMap::new(),
            monitored: false,
        }
    }
}

const MAIN_STACK: u8 = 8;
const PRIORITY_MASK: u8 = 16;
const BASE_PRIORITY: u8 = 17;
const BASE_PRIORITY_RAISED: u8 = 18;
const FAULT_MASK: u8 = 19;

/// Carries out an instruction on this state, which `engine` keeps. None where it has no model.
pub(super) fn execute<E: Registers>(
    engine: &mut E,
    instruction: &MachineInstruction,
    inputs: &[Expr],
) -> Result<Option<Vec<E::Value>>, E::Error> {
    if engine.arm().is_none() {
        return Ok(None);
    }
    Ok(match *instruction {
        // No other processor sees in which order this one works.
        MachineInstruction::ArmBarrier { .. } => Some(Vec::new()),
        MachineInstruction::ArmStateChange(change) if change.mode.is_none() => {
            let masked = engine.constant((change.enable == Some(false)).into());
            for (bit, register) in [(2, PRIORITY_MASK), (1, FAULT_MASK)] {
                if change.mask & bit != 0 {
                    set(engine, register, masked.clone());
                }
            }
            Some(Vec::new())
        }
        MachineInstruction::ArmSpecial {
            register: arm32::Special::System { number, .. },
            write,
        } => {
            if write {
                let value = engine.operand(&inputs[0], 32)?;
                write_special(engine, number, value)?.then(Vec::new)
            } else {
                read_special(engine, number)?.map(|value| vec![value])
            }
        }
        MachineInstruction::ArmExclusive {
            load, width, pair, ..
        } => Some(exclusive(engine, (load, width, pair), inputs)?),
        _ => None,
    })
}

fn set<E: Registers>(engine: &mut E, register: u8, value: E::Value) {
    if let Some(state) = engine.arm() {
        state.special.insert(register, value);
    }
}

fn held<E: Registers>(engine: &mut E, register: u8) -> E::Value {
    let held = engine.arm().and_then(|state| state.special.get(&register));
    held.cloned().unwrap_or_else(|| engine.constant(0))
}

fn stack() -> RegRef {
    RegRef::new(vlk_arch::arch::stack_pointer(Isa::Arm32), 32)
}

fn read_special<E: Registers>(engine: &mut E, number: u8) -> Result<Option<E::Value>, E::Error> {
    Ok(Some(match number {
        // The flags have registers of their own, and no exception is handled.
        0..=3 | 5..=7 => engine.constant(0),
        // The stack in use, as the other is chosen by a register that is not written.
        MAIN_STACK => engine.operand(&Expr::reg(stack().index, 32), 32)?,
        PRIORITY_MASK | BASE_PRIORITY | FAULT_MASK => held(engine, number),
        BASE_PRIORITY_RAISED => held(engine, BASE_PRIORITY),
        _ => return Ok(None),
    }))
}

fn write_special<E: Registers>(
    engine: &mut E,
    number: u8,
    value: E::Value,
) -> Result<bool, E::Error> {
    match number {
        MAIN_STACK => engine.assign(stack(), value)?,
        PRIORITY_MASK | FAULT_MASK => {
            let value = engine.low(&value, 1)?;
            set(engine, number, value);
        }
        BASE_PRIORITY => {
            let value = engine.low(&value, 8)?;
            set(engine, number, value);
        }
        // Only to a higher priority, which a lower number is, where zero is none.
        BASE_PRIORITY_RAISED => {
            let value = engine.low(&value, 8)?;
            let old = held(engine, BASE_PRIORITY);
            let zero = engine.constant(0);
            let raised = engine.choose((Cond::Cc, &value, &old), &value, &old)?;
            let raised = engine.choose((Cond::Eq, &old, &zero), &value, &raised)?;
            let raised = engine.choose((Cond::Eq, &value, &zero), &old, &raised)?;
            set(engine, BASE_PRIORITY, raised);
        }
        _ => return Ok(false),
    }
    Ok(true)
}

/// A store succeeds after a load, as nothing else accesses memory between the two.
fn exclusive<E: Registers>(
    engine: &mut E,
    (load, width, pair): (bool, u8, bool),
    inputs: &[Expr],
) -> Result<Vec<E::Value>, E::Error> {
    let bits = u32::from(width) * 8;
    let address = engine.operand(&inputs[0], 64)?;
    let address = engine.resolve(&address)?;
    let places = (0..1 + u64::from(pair)).map(|part| address.wrapping_add(part * u64::from(width)));
    if load {
        let values = places.map(|at| engine.load(at, width));
        let values = values.collect::<Result<_, _>>()?;
        if let Some(state) = engine.arm() {
            state.monitored = true;
        }
        return Ok(values);
    }
    let monitored = engine
        .arm()
        .map(|state| std::mem::take(&mut state.monitored));
    if monitored == Some(true) {
        for (at, input) in places.zip(&inputs[1..]) {
            let value = engine.operand(input, bits)?;
            engine.store(at, &value, width)?;
        }
    }
    Ok(vec![engine.constant((monitored != Some(true)).into())])
}
