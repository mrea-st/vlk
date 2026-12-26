//! What the unit tests of the lifters share.

use rustc_hash::FxHashSet;
use vlk_arch::arch::RegisterIndex;

use vlk_base::target::Isa;
use vlk_eval::eval;
use vlk_ir::ir::FunctionIr;
use vlk_loader::loader::{Function, Image};
use vlk_program::program::Program;

/// The code of `isa` in `bytes`, at 0x1000, lifted as one function.
pub(super) fn lifted(isa: Isa, bytes: Vec<u8>) -> FunctionIr {
    lifted_image(Image::from_code(isa, 0x1000, bytes))
}

pub(super) fn lifted_image(image: Image) -> FunctionIr {
    let mut ir = FunctionIr::single_block(image.isa, Vec::new());
    ir.big_endian = image.byte_order() == Some(object::Endianness::Big);
    let size = image.sections[0].size;
    *ir.code.blocks =
        crate::analysis::lifts::lift(&Program::new(image), 0x1000, size, &FxHashSet::default())
            .unwrap();
    ir
}

pub(super) fn setup(registers: &[(RegisterIndex, u64)]) -> eval::Setup<'_> {
    eval::Setup {
        seed: 0,
        convention: eval::Convention {
            arguments: &[],
            clobbered: vlk_types::types::Registers::default(),
        },
        registers,
        memory: &[],
        // A wide vector instruction lifts to a statement for each slot it
        // holds and writes.
        step_limit: 1000,
    }
}

/// A function of which only the address is known.
pub(super) fn function(addr: u64) -> Function {
    Function {
        addr,
        size: None,
        size_estimated: false,
        name: None,
        aliases: Vec::new(),
        library: None,
        sources: Vec::new(),
    }
}
