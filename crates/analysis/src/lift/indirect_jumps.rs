//! Which functions may go on to a jump to a computed address, told from their instructions
//! alone: a lift of any other shows none, however much code it takes in.

use rustc_hash::{FxHashMap, FxHashSet};
use std::time::Instant;

use vlk_ir::ir::{Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_program::program::Program;

use super::exits::code_after;
use super::machine::Machine;
use super::{WithLifter, build, with_lifter};

/// Code from an address on, and its length.
type Piece = (u64, u64);

struct Exits {
    jumps: bool,
    targets: FxHashSet<u64>,
}

struct Read<'a> {
    start: u64,
    bytes: &'a [u8],
}

impl WithLifter for Read<'_> {
    type Found = Exits;

    fn run<M: Machine>(
        &self,
        machine: impl Fn() -> M,
        decode: build::Decoder<'_, M::Instruction>,
    ) -> Exits {
        let mut machine = machine();
        let (decoded, _) = decode(self.bytes, self.start);
        machine.prepare(&decoded, &FxHashSet::default(), &|_| true);
        let mut exits = Exits {
            jumps: false,
            targets: FxHashSet::default(),
        };
        let jump = |stmt: &Stmt| matches!(stmt.kind, StmtKind::BrIndirect { .. });
        for decoded in &decoded {
            // What the block before it shows may only make a branch or call of a jump.
            let out = machine.out();
            out.stmts.clear();
            out.flags = super::flags::State::default();
            machine.enter_block();
            machine.step(&decoded.instruction, decoded.pc);
            let extra = machine.take_extra_blocks();
            let mut stmts = extra.iter().flat_map(|(block, _)| &block.stmts);
            exits.jumps |= stmts.any(jump) || machine.out().stmts.iter().any(jump);
            let target = machine.branch_target(&decoded.instruction, decoded.pc);
            exits.targets.extend(target);
        }
        exits
    }
}

/// The pieces a branch to `target` may go on in.
fn after(image: &Image, target: u64) -> impl Iterator<Item = Piece> {
    let fragment = image.fragment_at(target);
    fragment.into_iter().chain(code_after(image, target))
}

/// Those of `functions`, each with its size, that may go on to a jump to a computed address.
pub(crate) fn reaching(
    program: &Program,
    functions: &[Piece],
    deadline: Option<Instant>,
) -> vlk_base::error::Result<Vec<Piece>> {
    let image = program.image();
    let mut known: FxHashSet<Piece> = functions.iter().copied().collect();
    let mut from: FxHashMap<Piece, Vec<Piece>> = FxHashMap::default();
    let mut jumping: Vec<Piece> = Vec::new();
    // Pieces overlap where branches lead to many places in one function. Those past what any
    // program needs count as jumping, which only has more code lifted.
    let code = (functions.iter()).fold(0_u64, |code, (_, size)| code.saturating_add(*size));
    let mut allowed = code.saturating_mul(16).saturating_add(1 << 24);
    let mut unread: Vec<Piece> = known.iter().copied().collect();
    while !unread.is_empty() {
        let read = vlk_base::parallel::map(&unread, |&(start, size)| {
            vlk_base::deadline::passed(deadline)?;
            let start = image.code_address(start);
            let bytes = image.read_vaddr(start, size);
            Ok(bytes.and_then(|bytes| with_lifter(program, start, bytes, &Read { start, bytes })))
        });
        let mut next = Vec::new();
        for (piece, exits) in std::mem::take(&mut unread).into_iter().zip(read) {
            let exits = exits?.filter(|exits| {
                let guarded = |target: &u64| image.guard(*target).is_some();
                !exits.jumps && !exits.targets.iter().any(guarded)
            });
            let Some(exits) = exits else {
                jumping.push(piece);
                continue;
            };
            let start = image.code_address(piece.0);
            let within = start..start.saturating_add(piece.1);
            let left = exits.targets.into_iter();
            for target in left.filter(|target| !within.contains(target)) {
                for to in after(image, target) {
                    from.entry(to).or_default().push(piece);
                    if known.insert(to) {
                        if to.1 <= allowed {
                            allowed -= to.1;
                            next.push(to);
                        } else {
                            jumping.push(to);
                        }
                    }
                }
            }
        }
        unread = next;
    }
    let mut reaching: FxHashSet<Piece> = jumping.iter().copied().collect();
    while let Some(piece) = jumping.pop() {
        let before = from.get(&piece).into_iter().flatten();
        jumping.extend(before.copied().filter(|before| reaching.insert(*before)));
    }
    let functions = functions.iter().copied();
    Ok(functions
        .filter(|function| reaching.contains(function))
        .collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_base::target::Isa;
    use vlk_loader::loader::{NameSource, upsert};

    #[test]
    fn a_jump_counts_for_all_functions_that_go_on_to_it() {
        // 0x1000: b 0x100c; 0x1004: b 0x1014; 0x1008: bx lr; bx r3; 0x1010: bx lr; bx lr
        let words: [u32; 6] = [
            0xea00_0001,
            0xea00_0002,
            0xe12f_ff1e,
            0xe12f_ff13,
            0xe12f_ff1e,
            0xe12f_ff1e,
        ];
        let code = words.iter().flat_map(|word| word.to_le_bytes()).collect();
        let mut image = Image::from_code(Isa::Arm32, 0x1000, code);
        image.functions.clear();
        let functions = [(0x1000, 4), (0x1004, 4), (0x1008, 8), (0x1010, 8)];
        for (addr, size) in functions {
            upsert(
                &mut image.functions,
                addr,
                None,
                Some(size),
                NameSource::Prologue,
            );
        }
        let program = Program::new(image);
        let found = reaching(&program, &functions, None).expect("no deadline");
        assert_eq!(found, [functions[0], functions[2]]);
    }

    #[test]
    fn branches_all_over_a_function_are_read_in_bounded_time() {
        // One function branches to each instruction of another, which only returns.
        let (branches, size) = (20_000_u32, 40_000_u32);
        let words = (0..branches + size).map(|at| {
            // b .+4*(branches+1), or ret
            let branch = 0x1400_0000 | (branches + 1);
            if at < branches { branch } else { 0xd65f_03c0 }
        });
        let code = words.flat_map(u32::to_le_bytes).collect();
        let mut image = Image::from_code(Isa::AArch64, 0x1000, code);
        image.functions.clear();
        let first = u64::from(branches) * 4;
        let functions = [(0x1000, first), (0x1000 + first, u64::from(size) * 4)];
        for (addr, size) in functions {
            let source = NameSource::Prologue;
            upsert(&mut image.functions, addr, None, Some(size), source);
        }
        let program = Program::new(image);
        // More than any program has to be read counts as a jump.
        assert_eq!(
            reaching(&program, &functions, None).unwrap(),
            [functions[0]]
        );
    }
}
