use std::sync::Arc;
use vlk_arch::arch::RegisterIndex;

use rustc_hash::FxHashMap;

use vlk_ir::ir::cfg::LandingPads;
use vlk_ir::ir::{Block, Stmt};
use vlk_program::program::Arguments;
use vlk_types::types::{Convention, Registers};

/// What the lifter asks of the whole program, which takes the analysis of other functions.
pub(crate) trait WholeProgram {
    /// Where the indirect branches that end `blocks` go, as far as it is constant.
    fn constant_branch_targets(&self, blocks: &[Block]) -> FxHashMap<u64, u64>;

    /// The registers the declaration of the function at `addr` places its parameters in.
    fn declared_registers(&self, addr: u64) -> Option<Registers>;

    /// Which argument registers hold parameters of `function`, whose code is `blocks`.
    fn register_parameters(
        &self,
        function: u64,
        blocks: &[Block],
    ) -> FxHashMap<RegisterIndex, bool>;

    /// What the call at `at` of an import passes, where the calls of that differ in it.
    fn passed_of(&self, at: Option<u64>) -> Option<&Arc<Arguments>>;

    /// How many integer registers the call at `at` of an import passes, where its calls tell.
    fn integers_at(&self, at: Option<u64>) -> Option<usize>;

    /// The argument registers that `caller` writes for its call of `callee` at `at` alone, and
    /// those it writes for the call but uses besides; none where that is not known.
    fn set_for_call(&self, caller: u64, callee: u64, at: Option<u64>) -> Option<[Registers; 2]>;

    /// Whether some call of `callee` has something put in `register`, an integer argument
    /// register, for it alone.
    fn set_by_some_caller(&self, callee: u64, register: RegisterIndex) -> bool;

    /// Whether the call at `at` of an import passes a value in two integer registers.
    fn passes_pairs(&self, at: Option<u64>) -> bool;

    /// Joins the registers that hold a value of two words in the arguments of `call`.
    fn join_doubles(&self, call: &mut Stmt);

    /// Gives the calls of `blocks` that name no arguments those stored for them on the
    /// stack, and no fewer than `named` tells of the callee.
    fn place_stacked(
        &self,
        convention: Convention,
        landing_pads: &LandingPads,
        named: &dyn Fn(Option<u64>) -> Option<usize>,
        own: Option<usize>,
        blocks: &mut [Block],
    );
}
