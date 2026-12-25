//! Lifts used for navigation, before rendering passes discard machine accesses.

use vlk_base::error::LiftError;
use vlk_ir::ir::Block;
use vlk_loader::loader::Function;
use vlk_program::program::{Program, Summary};

pub fn blocks(program: &Program, function: &Function) -> Result<Vec<Block>, LiftError> {
    let image = program.image();
    let size = super::size_of(image, function);
    let extent = function.addr..function.addr.saturating_add(size);
    let pads = image.landing_pads_of(extent.clone());
    let targets = super::exceptions::exception_starts(&pads, extent.clone());
    // Navigation needs no inferred argument or return types from other functions.
    let summaries = |_| Summary::default();
    let (mut blocks, _) =
        match super::lifted::lift_with_tables(program, extent, targets, &summaries, |targets| {
            crate::analysis::lifts::lift_shared_with_targets(
                program,
                function.addr,
                size,
                targets,
                &summaries,
            )
            .map(|blocks| (*blocks).clone())
        }) {
            Ok(lifted) => lifted,
            Err(error) => return Err(error),
        };
    super::lifted::tail_calls_through_pointers(&mut blocks, image, function.addr);
    super::indirect::resolve(&mut blocks, &pads, program);
    Ok(blocks)
}
