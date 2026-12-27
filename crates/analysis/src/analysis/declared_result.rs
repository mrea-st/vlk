//! What a function returns where something outside its registers tells: a
//! declaration, or else the x87 stack or a float register.

use vlk_base::target::Isa;
use vlk_ir::ir::Block;
use vlk_program::program::Program;
use vlk_types::types::CType;

use super::float_result::float_result_of;
use super::x87_result::{X87Result, x87_result};
use crate::analysis::word_calls;

/// The type the function at `addr` returns by its debug information, its
/// WebAssembly type, what a 32-bit function's code and callers show, or, for
/// a runtime function, its known declaration.
pub(crate) fn declared_result(program: &Program, addr: u64) -> Option<CType> {
    let image = program.image();
    let types = word_calls::function_types(program, addr);
    let debugged = types.is_some();
    let typed = || {
        let module = image.wasm.as_ref()?;
        crate::lift::wasm::result_type(module.type_at(addr)?)
    };
    types
        .and_then(|types| crate::conventions::declared::result_type(&types))
        .or_else(typed)
        .or_else(|| {
            if debugged {
                return None;
            }
            word_calls::definition_types(program, addr).map(|(_, ret)| ret)
        })
        .or_else(|| super::runtime::declaration(program, addr).map(|known| known.ret.clone()))
}

/// Whether the function at `addr` is declared to return `void *`, as an allocator is: a
/// pointer of another type at each call.
#[must_use]
pub fn returns_any_pointer(program: &Program, addr: u64) -> bool {
    declared_result(program, addr).is_some_and(|ty| vlk_prototypes::prototypes::void_pointer(&ty))
}

/// Whether a `long double` is returned on the x87 stack.
fn returns_on_x87(image: &vlk_loader::loader::Image) -> bool {
    matches!(image.isa, Isa::I386 | Isa::X86_64)
        && vlk_arch::arch::DataModel::of(image.isa, image.format).long_double > 8
}

/// The float the function at `addr` returns in a float register or on the
/// x87 stack. One the convention returns as its bits is none.
pub(super) fn float_result(
    program: &Program,
    addr: u64,
    blocks: &[Block],
    declared: Option<&CType>,
    abi: vlk_base::target::FloatAbi,
    callee_float: &dyn Fn(u64) -> u8,
) -> Option<X87Result> {
    match declared {
        Some(ty) if ty.is_long_double() => {
            returns_on_x87(program.image()).then_some(X87Result::Extended)
        }
        Some(ty) => crate::conventions::words::passed_as(ty, abi)
            .precision()
            .map(X87Result::Float),
        None => x87_result(program, addr, blocks)
            .or_else(|| float_result_of(blocks, program, addr, callee_float).map(X87Result::Float)),
    }
}
