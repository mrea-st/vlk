use vlk_base::target::Isa;
use vlk_ir::ir::{Expr, ReturnInstruction};

use super::super::{Runner, Stop};

pub(super) struct ReturnAddress {
    stack: u64,
    target: u64,
}

impl Runner<'_> {
    pub(in super::super) fn recovery_control_store(&mut self, address: u64, width: u8) {
        if let Some(recovery) = &mut self.recovery {
            for offset in 0..u64::from(width) {
                if let Some(at) = address.checked_add(offset) {
                    recovery.memory.remove(at);
                }
            }
        }
    }

    pub(in super::super) fn recovery_entry(&mut self, depth: usize) -> Result<(), Stop> {
        if self.recovery.is_none() {
            return Ok(());
        }
        let isa = self.program.image().isa;
        let stack = self.eval(&stack_pointer(isa))?;
        let Some(target) = self.value_fact(&return_place(isa))?.singleton() else {
            return Err(Stop::Error("unknown return address".to_owned()));
        };
        self.recovery
            .as_mut()
            .expect("automatic execution state")
            .returns
            .insert(depth, ReturnAddress { stack, target });
        Ok(())
    }

    pub(in super::super) fn check_recovery_return(
        &self,
        instruction: Option<&ReturnInstruction>,
        depth: usize,
    ) -> Result<(), Stop> {
        let Some(recovery) = &self.recovery else {
            return Ok(());
        };
        let Some(expected) = recovery.returns.get(&depth) else {
            return Err(Stop::Error("missing return address".to_owned()));
        };
        let isa = self.program.image().isa;
        let place = match instruction {
            Some(instruction) => instruction
                .target
                .clone()
                .ok_or_else(|| Stop::Error("unsupported return".to_owned()))?,
            None => return_place(isa),
        };
        let moved = vlk_arch::arch::link_register(isa).is_none()
            && self.eval(&stack_pointer(isa))? != expected.stack;
        let target = self.value_fact(&place)?.singleton();
        // What the function searched calls may have written over its own return address.
        let known = target == Some(expected.target) || target.is_none() && depth == 0;
        if moved || !known {
            return Err(Stop::Error("changed or unknown return address".to_owned()));
        }
        Ok(())
    }
}

fn stack_pointer(isa: Isa) -> Expr {
    let bits = vlk_arch::arch::pointer_bits(isa);
    Expr::reg(vlk_arch::arch::stack_pointer(isa), bits)
}

/// Where a function finds the address to go back to when it is entered.
fn return_place(isa: Isa) -> Expr {
    match vlk_arch::arch::link_register(isa) {
        Some(link) => Expr::reg(link, 64),
        None => Expr::Load {
            addr: Box::new(stack_pointer(isa)),
            width: vlk_arch::arch::pointer_bytes(isa),
            signed: false,
        },
    }
}
