use super::{Evaluation, State};
use crate::eval::library::Hook;
use crate::eval::library::process::unsupported_system_call;
use crate::eval::library::streams::Operation;
use crate::symbolic::invalid;
use vlk_prototypes::prototypes::syscalls;
use vlk_types::types::Convention;

impl State {
    pub(super) fn syscall(
        &mut self,
        binary: &dyn crate::emulation::Executable,
        convention: Convention,
        outputs: &[vlk_ir::ir::CallOutput],
    ) -> Evaluation<bool> {
        if binary.image().format != vlk_base::target::Format::Elf {
            return Err(invalid("Linux syscalls require ELF").into());
        }
        let term = self.read_register(convention.arguments()[0])?;
        let number = self.resolve(term)?;
        let hook =
            match syscalls::called(binary.image().isa, convention, number).map(|call| call.name) {
                Some("exit" | "exit_group") => return Ok(true),
                Some("read") => Hook::Io(Operation::Read),
                Some("write") => Hook::Io(Operation::Write),
                Some("mprotect") => {
                    return Err(invalid("mprotect is not modeled for symbolic execution").into());
                }
                name => return Err(invalid(unsupported_system_call(name, number)).into()),
            };
        let Some(result) = self.library(binary, hook, convention)? else {
            return Err(invalid(format!("unsupported Linux syscall {number}")).into());
        };
        for &register in convention.clobbered() {
            self.registers.remove(&register);
        }
        self.registers.insert(0, result.clone());
        for output in outputs {
            if output.register == 0 {
                let value = self.low(&result, u32::from(output.dest.width))?;
                self.registers.insert(output.dest.index, value);
            }
        }
        Ok(false)
    }
}
