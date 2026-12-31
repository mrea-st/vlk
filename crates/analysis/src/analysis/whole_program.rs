use std::sync::Arc;
use vlk_arch::arch::RegisterIndex;

use rustc_hash::FxHashMap;

use vlk_ir::ir::cfg::LandingPads;
use vlk_ir::ir::{Block, Stmt};
use vlk_program::program::{Arguments, Program};
use vlk_types::types::{Convention, Registers};

use super::{call_arguments, import_arguments, indirect, summary};
use crate::lift::WholeProgram;

impl WholeProgram for Program {
    fn constant_branch_targets(&self, blocks: &[Block]) -> FxHashMap<u64, u64> {
        indirect::constant_branch_targets(blocks, self)
    }

    fn declared_registers(&self, addr: u64) -> Option<Registers> {
        summary::declared_registers(self, addr)
    }

    fn register_parameters(
        &self,
        function: u64,
        blocks: &[Block],
    ) -> FxHashMap<RegisterIndex, bool> {
        import_arguments::register_parameters(self, function, blocks)
    }

    fn passed_of(&self, at: Option<u64>) -> Option<&Arc<Arguments>> {
        import_arguments::passed_of(self, at)
    }

    fn set_for_call(&self, caller: u64, callee: u64, at: Option<u64>) -> Option<[Registers; 2]> {
        import_arguments::set_for_call(self, caller, callee, at?)
    }

    fn set_by_some_caller(&self, callee: u64, register: RegisterIndex) -> bool {
        import_arguments::set_by_some_caller(self, callee, register)
    }

    fn integers_at(&self, at: Option<u64>) -> Option<usize> {
        import_arguments::integers_at(self, at)
    }

    fn passes_pairs(&self, at: Option<u64>) -> bool {
        import_arguments::passes_pairs(self, at)
    }

    fn join_doubles(&self, call: &mut Stmt) {
        import_arguments::join_doubles(self, call);
    }

    fn place_stacked(
        &self,
        convention: Convention,
        landing_pads: &LandingPads,
        named: &dyn Fn(Option<u64>) -> Option<usize>,
        own: Option<usize>,
        blocks: &mut [Block],
    ) {
        let isa = self.image().isa;
        call_arguments::place_stacked(isa, convention, landing_pads, named, own, blocks);
    }
}
