use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;
use vlk_types::types::{CallKind, Convention};

/// Where a function finds an argument that fills a word.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Argument {
    Register(RegisterIndex),
    Stack(u64),
}

/// The place of argument `index` of a function entered with the stack
/// pointer `entry`.
pub(super) fn on_entry(
    isa: Isa,
    convention: Convention,
    index: usize,
    entry: u64,
) -> Result<Argument, &'static str> {
    let registers = convention.arguments();
    if let Some(&register) = registers.get(index) {
        return Ok(Argument::Register(register));
    }
    let base = convention
        .stack_arguments()
        .ok_or("calling convention has no stack arguments")?;
    let width = u64::from(vlk_arch::arch::pointer_bytes(isa));
    ((index - registers.len()) as u64)
        .checked_mul(width)
        .and_then(|position| entry.checked_add_signed(base)?.checked_add(position))
        .map(Argument::Stack)
        .ok_or("argument address overflows")
}

/// The place of argument `index` before a call of `kind` with the stack
/// pointer `stack`.
pub(super) fn at_call(
    isa: Isa,
    convention: Convention,
    kind: CallKind,
    index: usize,
    stack: u64,
) -> Result<Argument, &'static str> {
    if let Some(&register) = convention.arguments().get(index) {
        return Ok(Argument::Register(register));
    }
    let entry = kind
        .stack_offset(isa, convention, 0)
        .and_then(|offset| stack.checked_add_signed(offset))
        .ok_or("call has no stack arguments")?;
    on_entry(isa, convention, index, entry)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn arguments_follow_the_registers_on_the_stack() {
        for (isa, convention, index, expected) in [
            (Isa::X86_64, Convention::SysV, 5, Argument::Register(9)),
            (Isa::X86_64, Convention::SysV, 7, Argument::Stack(0x1008)),
            // Past the space for the register arguments.
            (Isa::X86_64, Convention::Win64, 5, Argument::Stack(0x1028)),
            (Isa::I386, Convention::Cdecl, 1, Argument::Stack(0x1004)),
            (
                Isa::AArch64,
                Convention::Aapcs64,
                9,
                Argument::Stack(0x1008),
            ),
        ] {
            assert_eq!(
                at_call(isa, convention, CallKind::Invoke, index, 0x1000),
                Ok(expected),
                "{convention:?} {index}"
            );
        }
        assert!(
            at_call(
                Isa::X86_64,
                Convention::SyscallX86,
                CallKind::Syscall,
                9,
                0x1000
            )
            .is_err()
        );
    }
}
