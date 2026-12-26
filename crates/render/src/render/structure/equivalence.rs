//! Evaluation of structured code on every combination of the values its tests read.

use crate::render::structure::{Node, lower};
use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;
use vlk_eval::eval;
use vlk_ir::ir::FunctionIr;

/// Lowers `before` and `after` and runs both on every combination of the values listed
/// for each input register, with two memory seeds, requiring the same known outcome.
/// When the tests of the nodes read only these registers and the values decide every
/// test both ways, this covers every path, so a moved, lost or repeated statement shows
/// as a different result, call list or written memory.
pub(super) fn assert_equivalent(
    name: &str,
    before: &[Node],
    after: &[Node],
    inputs: &[(RegisterIndex, &[u64])],
) {
    let ir = FunctionIr::single_block(Isa::X86_64, Vec::new());
    assert_same_runs(
        name,
        &lower::lower(&ir, before),
        &lower::lower(&ir, after),
        inputs,
    );
}

/// Runs `before` and `after` as [`assert_equivalent`] runs lowered nodes.
pub(super) fn assert_same_runs(
    name: &str,
    before: &FunctionIr,
    after: &FunctionIr,
    inputs: &[(RegisterIndex, &[u64])],
) {
    let arguments: Vec<RegisterIndex> = inputs.iter().map(|(register, _)| *register).collect();
    let combinations: usize = inputs.iter().map(|(_, values)| values.len()).product();
    for combination in 0..combinations {
        let mut rest = combination;
        let registers: Vec<(RegisterIndex, u64)> = inputs
            .iter()
            .map(|(register, values)| {
                let value = values[rest % values.len()];
                rest /= values.len();
                (*register, value)
            })
            .collect();
        for seed in [1, 2] {
            let setup = eval::Setup {
                seed,
                convention: eval::Convention {
                    arguments: &arguments,
                    clobbered: vlk_types::types::Registers::default(),
                },
                registers: &registers,
                step_limit: 10_000,
                ..Default::default()
            };
            let expected = eval::run(before, &setup);
            assert!(
                !matches!(expected, eval::Outcome::Unknown(_)),
                "{name} {registers:?}: {expected:?}"
            );
            assert_eq!(
                eval::run(after, &setup),
                expected,
                "{name} {registers:?} seed {seed}\nbefore {before:#?}\nafter {after:#?}"
            );
        }
    }
}
