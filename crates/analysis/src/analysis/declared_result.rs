//! What a function returns where something outside its registers tells: a
//! declaration, or else the x87 stack or a float register.

use vlk_ir::ir::Block;
use vlk_program::program::Program;
use vlk_types::types::{CType, Precision};

use super::float_result::float_result_of;
use super::x87_result::{X87Result, x87_result};
use crate::lift::pairs32;

/// The type the function at `addr` returns by its debug information, its
/// WebAssembly type, what a 32-bit function's code and callers show, or, for
/// a runtime function, its known declaration, Go's as the runtime of the
/// image passes it.
pub(crate) fn declared_result(program: &Program, addr: u64) -> Option<CType> {
    let image = program.image();
    let types = pairs32::function_types(program, addr);
    let debugged = types.is_some();
    let typed = || {
        let module = image.wasm.as_ref()?;
        crate::lift::wasm::result_type(module.type_at(addr)?)
    };
    let runtime = || {
        if image.go_code(addr) {
            return super::go_types::runtime(program, addr);
        }
        let function = image.functions.get(&addr)?;
        if debugged || function.is_import_stub() {
            return None;
        }
        vlk_prototypes::prototypes::runtime(function.name.as_deref()?)
    };
    types
        .and_then(|types| types.ret.clone())
        .or_else(typed)
        .or_else(|| {
            if debugged {
                return None;
            }
            pairs32::definition_types(program, addr).map(|(_, ret)| ret)
        })
        .or_else(|| runtime().map(|prototype| prototype.ret.clone()))
}

/// The float the function at `addr` returns in a float register or on the
/// x87 stack, in the precision the register holds it in. One the convention
/// returns as its bits is none.
pub(super) fn float_result(
    program: &Program,
    addr: u64,
    blocks: &[Block],
    declared: Option<&CType>,
    abi: vlk_base::target::FloatAbi,
    callee_float: &dyn Fn(u64) -> u8,
) -> Option<X87Result> {
    let isa = program.image().isa;
    let held = |precision: Precision| X87Result::Float(precision.held(isa, abi));
    match declared {
        Some(ty) => pairs32::passed_as(ty, abi).precision().map(held),
        None => x87_result(program, addr, blocks)
            .or_else(|| float_result_of(blocks, program, addr, callee_float).map(held)),
    }
}
