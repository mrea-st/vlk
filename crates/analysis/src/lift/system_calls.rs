//! The arguments of system calls, which their numbers tell.

use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::Expr;
use vlk_types::types::{CallKind, Convention};

/// Whether how many arguments the call of `number` takes depends on the second.
fn asks_operation(isa: vlk_base::target::Isa, convention: Convention, number: u64) -> bool {
    vlk_prototypes::prototypes::syscalls::called(isa, convention, number)
        .is_some_and(|call| call.name == "futex")
}

/// How many arguments, in registers or on the stack, the call of `number` takes.
/// `operation` is the second when it is a known constant: some calls take fewer
/// arguments for some operations.
fn system_call_arity(
    isa: vlk_base::target::Isa,
    convention: Convention,
    number: u64,
    operation: Option<u64>,
) -> Option<usize> {
    let call = vlk_prototypes::prototypes::syscalls::called(isa, convention, number);
    Some(match call {
        // futex(address, operation, value): waking takes no more, and
        // waiting takes a timeout. The operation's low bits say which.
        Some(call) if call.name == "futex" && operation.map(|op| op & 0x7f) == Some(1) => 3,
        Some(call) if call.name == "futex" && operation.map(|op| op & 0x7f) == Some(0) => 4,
        Some(call) => call.arguments,
        // A MIPS system call that is not known is given every register,
        // so that a function that only makes the call keeps its parameters.
        None if matches!(
            convention,
            Convention::SyscallMips | Convention::SyscallMips64
        ) =>
        {
            convention.arguments().len() - 1
        }
        None => return None,
    })
}

/// The registers with the arguments of the call of `number`.
pub(crate) fn system_call_arguments(
    isa: vlk_base::target::Isa,
    convention: Convention,
    number: u64,
    operation: Option<u64>,
) -> Option<&'static [RegisterIndex]> {
    let registers = convention.arguments();
    let arity = system_call_arity(isa, convention, number, operation)?;
    registers.get(1..(arity + 1).min(registers.len()))
}

/// As [`system_call`], where the constants `known` before it tell the number and how
/// many arguments the call takes.
pub(crate) fn system_call_with(
    isa: vlk_base::target::Isa,
    convention: Convention,
    known: impl Fn(RegisterIndex) -> Option<u64>,
) -> Option<Vec<Expr>> {
    let registers = convention.arguments();
    let number = known(*registers.first()?)?;
    let operation = registers.get(2).and_then(|second| known(*second));
    if operation.is_none() && asks_operation(isa, convention, number) {
        return None;
    }
    system_call(isa, convention, number, operation)
}

/// The number of a system call and its arguments, as it reads them.
pub(crate) fn system_call(
    isa: vlk_base::target::Isa,
    convention: Convention,
    number: u64,
    operation: Option<u64>,
) -> Option<Vec<Expr>> {
    let registers = convention.arguments();
    let arity = system_call_arity(isa, convention, number, operation)?;
    let named = &registers[..(arity + 1).min(registers.len())];
    let words = (registers.len()..=arity).filter_map(|place| {
        let at = i64::try_from(place - registers.len()).ok()? * convention.stack_slot_bytes();
        crate::lift::stack_argument(CallKind::Syscall, convention, isa, at)
    });
    Some(
        named
            .iter()
            .map(|register| Expr::reg(*register, vlk_arch::arch::register_bits(isa, *register)))
            .chain(words)
            .collect(),
    )
}
