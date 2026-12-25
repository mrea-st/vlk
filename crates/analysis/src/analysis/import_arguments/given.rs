//! What a call leaves in the register that passes the first float, for the next call.

use std::collections::BTreeSet;

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_ir::ir::{Block, Call, Stmt, StmtKind};
use vlk_program::program::Program;
use vlk_types::types::{CType, CallKind, Convention};

use super::{Source, entries, lifted, pass, undeclared};

/// How many calls in a row may each return the float of the next.
const PASSED_ON: u8 = 2;

type At = (usize, usize);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Left {
    /// A float it returns, as far as is known.
    Float,
    /// What was there before.
    Unchanged,
    Nothing,
}

/// What `stmt`, a call, leaves in that register, by what its callee is declared to return or
/// else by the code of that.
pub(super) fn left(program: &Program, stmt: &Stmt) -> Left {
    left_within(program, stmt, PASSED_ON)
}

fn left_within(program: &Program, stmt: &Stmt, passes: u8) -> Left {
    let image = program.image();
    if let Some(prototype) = vlk_prototypes::prototypes::called(image, stmt) {
        return declared(&prototype.ret);
    }
    let Some(target) = crate::lift::called(image, stmt) else {
        return Left::Float;
    };
    if undeclared(image, target) {
        return Left::Float;
    }
    if let Ok(Some(declaration)) = crate::analysis::calls::declaration(image, target) {
        return declared(&declaration.signature.ret);
    }
    let Some(passes) = passes.checked_sub(1) else {
        return Left::Float;
    };
    let convention = crate::lift::convention_of(program, target);
    let (Some(blocks), Some(&register)) = (
        // The pairs a full lift makes are inferred from what this is asked for.
        lifted(program, target),
        convention.float_arguments().first(),
    ) else {
        return Left::Float;
    };
    let mut returned = BTreeSet::new();
    for (index, (block, entry)) in blocks
        .iter()
        .zip(entries(image, &blocks, &[register]))
        .enumerate()
    {
        let Some(mut sources) = entry else {
            continue;
        };
        for (position, stmt) in block.stmts.iter().enumerate() {
            pass(image, &[register], &mut sources, stmt, (index, position));
            let leaves = match &stmt.kind {
                StmtKind::Ret { .. } => true,
                StmtKind::Call(Call { kind, .. }) => *kind == CallKind::Tail,
                _ => false,
            };
            if leaves {
                returned.extend(sources[0].iter().copied());
            }
        }
    }
    let mut float = false;
    let mut unchanged = false;
    for source in returned {
        match source {
            // A float it returned would be there on every way out.
            Source::Lost => return Left::Nothing,
            Source::Entered => unchanged = true,
            Source::Given(Some((block, position))) => {
                match left_within(program, &blocks[block].stmts[position], passes) {
                    Left::Nothing => return Left::Nothing,
                    Left::Float | Left::Unchanged => float = true,
                }
            }
            Source::Given(None) | Source::Write(..) => float = true,
        }
    }
    match (float, unchanged) {
        (true, _) => Left::Float,
        (false, true) => Left::Unchanged,
        (false, false) => Left::Nothing,
    }
}

/// By the type a function is declared to return: a structure may hold a float.
fn declared(ty: &CType) -> Left {
    if *ty == CType::Void || ty.is_pointer() || ty.integer().is_some() {
        Left::Nothing
    } else {
        Left::Float
    }
}

/// The calls of a function that may leave a float.
#[derive(Default)]
pub(super) struct Floats {
    /// Those whose integer result is read before anything else is there.
    pub(super) integer_read: FxHashSet<At>,
    /// Where the register comes from before each.
    pub(super) before: FxHashMap<At, BTreeSet<Source>>,
}

impl Floats {
    /// `sources` of the register at a call, where those that are calls may have returned a float
    /// there: one whose integer result is read returned none, but where a structure of both
    /// comes back in a register of either kind.
    pub(super) fn settled(
        &self,
        sources: &BTreeSet<Source>,
        blocks: &[Block],
        convention: Convention,
        leaves: &dyn Fn(&Stmt) -> Left,
    ) -> BTreeSet<Source> {
        let mut found = BTreeSet::new();
        let mut seen = FxHashSet::default();
        let mut open: Vec<Source> = sources.iter().copied().collect();
        while let Some(source) = open.pop() {
            let Source::Given(Some(call)) = source else {
                found.insert(source);
                continue;
            };
            if !seen.insert(call) {
                continue;
            }
            let left = if !convention.mixed_results() && self.integer_read.contains(&call) {
                Left::Nothing
            } else {
                leaves(&blocks[call.0].stmts[call.1])
            };
            let before = self.before.get(&call);
            match (left, before) {
                (Left::Nothing, _) => {
                    found.insert(Source::Lost);
                }
                // One it was passed may be a member of what it returns.
                (Left::Unchanged, Some(before))
                    if !before
                        .iter()
                        .any(|source| matches!(source, Source::Write(..))) =>
                {
                    open.extend(before);
                }
                _ => {
                    found.insert(source);
                }
            }
        }
        found
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_base::target::Isa;
    use vlk_loader::loader::{Function, Image};

    /// What a call of the function at 0 of x86-64 `code`, which has others at `starts`, leaves.
    fn left_by(code: &[u8], starts: &[u64]) -> Left {
        let mut image = Image::from_code(Isa::X86_64, 0, code.to_vec());
        let ends = starts.iter().skip(1).copied().chain([code.len() as u64]);
        for (&addr, end) in starts.iter().zip(ends) {
            let function = Function {
                addr,
                size: Some(end - addr),
                size_estimated: false,
                name: None,
                aliases: Vec::new(),
                library: None,
                sources: Vec::new(),
            };
            image.functions.insert(addr, function);
        }
        let program = Program::new(image);
        let call = crate::lift::call(
            CallKind::Invoke,
            &program,
            &|_| Default::default(),
            Some(0),
            0,
        );
        left(&program, &call)
    }

    #[test]
    fn the_code_of_a_function_tells_whether_it_may_return_a_float() {
        // cvtsi2sd xmm0, rdi; lea rax, [rdi + 1]; ret: a structure of both
        let both = [0xf2, 0x48, 0x0f, 0x2a, 0xc7, 0x48, 0x8d, 0x47, 0x01, 0xc3];
        assert_eq!(left_by(&both, &[0]), Left::Float);
        // lea rax, [rdi + 1]; ret
        assert_eq!(left_by(&both[5..], &[0]), Left::Unchanged);
        // jmp to the one, and to the other
        let to = |code: &[u8]| [&[0xe9, 0, 0, 0, 0], code].concat();
        assert_eq!(left_by(&to(&both), &[0, 5]), Left::Float);
        // test edi, edi; je +4; cvtsi2sd xmm0, edi; ret: set on one way only
        let some = [0x85, 0xff, 0x74, 0x04, 0xf2, 0x0f, 0x2a, 0xc7, 0xc3];
        assert_eq!(left_by(&some, &[0]), Left::Float);
    }
}
