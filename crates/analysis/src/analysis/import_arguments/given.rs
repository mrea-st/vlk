//! What a call leaves in the register that passes the first float, for the next call, and in
//! which argument registers it may leave a result.

use std::cell::LazyCell;
use std::collections::BTreeSet;
use vlk_arch::arch::RegisterIndex;

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_ir::ir::cfg::Cfg;
use vlk_ir::ir::visit::{for_each_expr_read, statement_reads_register, statement_writes_register};
use vlk_ir::ir::{Block, Stmt, StmtKind};
use vlk_program::program::{FloatLeft, Program};
use vlk_types::types::{CType, CallKind, Convention};

use super::entries::{Entries, Places};
use super::{Register, Site, Source, for_each_source, lifted, pass, undeclared};

/// How many calls in a row may each return the float of the next.
const PASSED_ON: u8 = 2;

type At = (usize, usize);

/// What `stmt`, a call, leaves in that register, by what its callee is declared to return or
/// else by the code of that.
pub(super) fn left(program: &Program, stmt: &Stmt) -> FloatLeft {
    left_within(program, stmt, PASSED_ON)
}

fn left_within(program: &Program, stmt: &Stmt, passes: u8) -> FloatLeft {
    let image = program.image();
    if let Some(prototype) = vlk_prototypes::prototypes::called(image, stmt) {
        return declared(&prototype.ret);
    }
    let Some(target) = crate::lift::called(image, stmt) else {
        return FloatLeft::Open;
    };
    if undeclared(image, target) {
        // ARM returns a structure of an integer and a float in memory, and the lift that shows
        // the callers asks there for the arguments of imports, which this is asked for.
        if image.isa == vlk_base::target::Isa::Arm32 {
            return FloatLeft::Open;
        }
        let read = || {
            if crate::analysis::results::registers::first_float_read(program, target) {
                FloatLeft::Float
            } else {
                FloatLeft::Open
            }
        };
        return program.facts().float_left.get_or((target, passes), read);
    }
    if let Ok(Some(declaration)) = crate::analysis::calls::declaration(image, target) {
        return declared(&declaration.signature.ret);
    }
    let Some(passes) = passes.checked_sub(1) else {
        return FloatLeft::Open;
    };
    let left = &program.facts().float_left;
    left.get_or((target, passes), || left_by(program, target, passes))
}

/// The registers of a function's calls in which another call may have returned a value, whose
/// declaration or code does not tell otherwise.
pub(super) struct Results<'a> {
    program: &'a Program,
    convention: Convention,
    blocks: &'a [Block],
    cfg: Lazy<'a, Cfg>,
    /// Where the calls of each address are, for every way the code is laid out.
    calls: Lazy<'a, FxHashMap<Option<u64>, Vec<At>>>,
}

type Lazy<'a, T> = LazyCell<T, Box<dyn FnOnce() -> T + 'a>>;

impl<'a> Results<'a> {
    pub(super) fn of(program: &'a Program, convention: Convention, blocks: &'a [Block]) -> Self {
        let calls = || {
            let mut calls: FxHashMap<Option<u64>, Vec<At>> = FxHashMap::default();
            for (index, block) in blocks.iter().enumerate() {
                for (position, stmt) in block.stmts.iter().enumerate() {
                    if stmt.call().is_some() {
                        let places = calls.entry(stmt.at).or_default();
                        if places.last().is_none_or(|(last, _)| *last != index) {
                            places.push((index, position));
                        }
                    }
                }
            }
            calls
        };
        Self {
            program,
            convention,
            blocks,
            cfg: LazyCell::new(Box::new(|| Cfg::normal(blocks))),
            calls: LazyCell::new(Box::new(calls)),
        }
    }

    /// The registers for integers that another call left changed before `site` but may have
    /// returned a value in, by their place from the lowest bit. Where `shown`, an import that
    /// nothing declares returns a second word only if a caller reads one, and pairs of
    /// registers are left alone: they are inferred from what this finds.
    pub(super) fn at(&self, site: &Site, shown: bool) -> u16 {
        let registers = self.convention.arguments().iter().zip(&site.integers);
        registers
            .enumerate()
            .filter(|(_, (register, state))| {
                matches!(state, Register::Lost | Register::Held)
                    && self.convention.integer_results().contains(register)
                    && self.may_return_in(site, **register, shown)
            })
            .fold(0, |found, (place, _)| found | 1 << place)
    }

    /// `site` with those registers told apart from what is only left there.
    pub(super) fn holding(&self, mut site: Site, shown: bool) -> Site {
        let found = self.at(&site, shown);
        // Only the first registers return anything.
        for (place, state) in site.integers.iter_mut().take(16).enumerate() {
            if found >> place & 1 != 0 {
                *state = Register::Given;
            }
        }
        site
    }

    /// Whether what `register` holds at `site` may be a result of another call.
    fn may_return_in(&self, site: &Site, register: RegisterIndex, shown: bool) -> bool {
        let Self {
            program, blocks, ..
        } = *self;
        let image = program.image();
        let mut pending = self.calls.get(&site.at).cloned().unwrap_or_default();
        let mut seen = FxHashSet::default();
        while let Some((index, end)) = pending.pop() {
            let changes = |stmt: &&Stmt| {
                let mut changed = false;
                for_each_source(image, &[register], stmt, (0, 0), |_, _| changed = true);
                changed
            };
            let before = &blocks[index].stmts[..end];
            if let Some(stmt) = before.iter().rev().find(changes) {
                if let Some(call) = stmt.call() {
                    let results = call.convention.integer_results();
                    let place = results.iter().position(|result| *result == register);
                    let returned = |place| match returned_words(program, stmt) {
                        Some(words) => place < words,
                        None => place != 1 || leaves_second(program, stmt, shown),
                    };
                    if place.is_some_and(returned) {
                        return true;
                    }
                }
                continue;
            }
            let before = self.cfg.predecessors[index].iter().copied();
            pending.extend(
                before
                    .filter(|index| seen.insert(*index))
                    .map(|index| (index, blocks[index].stmts.len())),
            );
        }
        false
    }
}

/// Whether the function that `stmt` calls may leave a second integer result, as far as its
/// code tells.
fn leaves_second(program: &Program, stmt: &Stmt, shown: bool) -> bool {
    let image = program.image();
    crate::lift::called(image, stmt).is_none_or(|target| {
        !shown && undeclared(image, target)
            || image.go_code(target)
            || crate::analysis::results::registers::second_left(program, target, shown)
    })
}

/// How many registers the integer that `stmt`, a call, is declared to return fills.
fn returned_words(program: &Program, stmt: &Stmt) -> Option<usize> {
    let image = program.image();
    let ret = match vlk_prototypes::prototypes::called(image, stmt) {
        Some(prototype) => prototype.ret.clone(),
        None => {
            let target = crate::lift::called(image, stmt)?;
            let declaration = crate::analysis::calls::declaration(image, target).ok()??;
            declaration.signature.ret.clone()
        }
    };
    let word = vlk_arch::arch::pointer_bits(image.isa);
    match ret {
        CType::Void => Some(0),
        _ if ret.is_pointer() => Some(1),
        _ => (ret.integer()).map(|(bits, _)| bits.div_ceil(u32::from(word)) as usize),
    }
}

/// What the function at `target` leaves in that register, by its code.
fn left_by(program: &Program, target: u64, passes: u8) -> FloatLeft {
    let image = program.image();
    let convention = crate::lift::convention_of(program, target);
    let (Some(blocks), Some(&register)) = (
        // The pairs a full lift makes are inferred from what this is asked for.
        lifted(program, target),
        convention.float_arguments().first(),
    ) else {
        return FloatLeft::Open;
    };
    let mut returned = BTreeSet::new();
    let mut integer_read = FxHashSet::default();
    let integer = convention.results().first().copied();
    let entries = Entries::of(image, &blocks, &[register], Places::Each);
    for (index, block) in blocks.iter().enumerate() {
        let Some(mut sources) = entries.sources(index) else {
            continue;
        };
        let mut last = None;
        for (position, stmt) in block.stmts.iter().enumerate() {
            if let (Some(call), Some(integer)) = (last, integer)
                && !matches!(stmt.kind, StmtKind::Ret { .. })
            {
                if reads_itself(stmt, integer) {
                    integer_read.insert(call);
                }
                if statement_writes_register(stmt, integer) {
                    last = None;
                }
            }
            if stmt.call().is_some() {
                last = Some((index, position));
            }
            pass(image, &[register], &mut sources, stmt, (index, position));
            let leaves = match &stmt.kind {
                StmtKind::Ret { .. } => true,
                StmtKind::Call(call) => call.kind == CallKind::Tail,
                _ => false,
            };
            if leaves {
                returned.extend(sources[0].iter().copied());
            }
        }
    }
    let mut float = false;
    let mut open = false;
    let mut unchanged = false;
    for source in returned {
        match source {
            // A float it returned would be there on every way out.
            Source::Lost => return FloatLeft::Nothing,
            Source::Entered => unchanged = true,
            Source::Given(Some(call)) => {
                match left_within(program, &blocks[call.0].stmts[call.1], passes) {
                    FloatLeft::Nothing => return FloatLeft::Nothing,
                    FloatLeft::Open if integer_read.contains(&call) => return FloatLeft::Nothing,
                    FloatLeft::Open => open = true,
                    FloatLeft::Float | FloatLeft::Unchanged => float = true,
                }
            }
            Source::Given(None) | Source::Write(..) => float = true,
        }
    }
    match (float, open, unchanged) {
        (true, ..) => FloatLeft::Float,
        (false, true, _) => FloatLeft::Open,
        (false, false, true) => FloatLeft::Unchanged,
        (false, false, false) => FloatLeft::Nothing,
    }
}

/// Whether `stmt` reads `register` otherwise than as the argument of a call.
pub(super) fn reads_itself(stmt: &Stmt, register: RegisterIndex) -> bool {
    match &stmt.kind {
        StmtKind::Call(call) => {
            let mut found = false;
            if let Some(through) = &call.through {
                for_each_expr_read(through, &mut |read| found |= read == register);
            }
            found
        }
        _ => statement_reads_register(stmt, register),
    }
}

/// By the type a function is declared to return: a structure may hold a float.
fn declared(ty: &CType) -> FloatLeft {
    if *ty == CType::Void || ty.is_pointer() || ty.integer().is_some() {
        FloatLeft::Nothing
    } else {
        FloatLeft::Float
    }
}

/// The calls of a function that may leave a float.
#[derive(Default)]
pub(super) struct Floats {
    /// Those whose integer result is read before anything else is there, but where it is only
    /// moved to an argument register.
    pub(super) integer_read: FxHashSet<At>,
    /// Those where it is, with the places of the moves and the registers.
    pub(super) moved: FxHashMap<At, Vec<(At, RegisterIndex)>>,
    /// Where the register comes from before each.
    pub(super) before: FxHashMap<At, Vec<Source>>,
}

impl Floats {
    /// `sources` of the register at a call, where those that are calls may have returned a float
    /// there: one whose integer result is read returned none. Where a structure of both comes
    /// back in a register of either kind, one known to return a float may have, and so may one
    /// whose integer result the call `passes`, as a write of an argument register tells.
    pub(super) fn settled(
        &self,
        sources: &[Source],
        blocks: &[Block],
        convention: Convention,
        leaves: &dyn Fn(&Stmt) -> FloatLeft,
        passes: &dyn Fn(At, RegisterIndex) -> bool,
    ) -> Vec<Source> {
        let mut found = BTreeSet::new();
        let mut seen = FxHashSet::default();
        let mut open = sources.to_vec();
        while let Some(source) = open.pop() {
            let Source::Given(Some(call)) = source else {
                found.insert(source);
                continue;
            };
            if !seen.insert(call) {
                continue;
            }
            let moved = self.moved.get(&call).into_iter().flatten();
            let handed = moved
                .clone()
                .any(|(write, register)| passes(*write, *register));
            let read = self.integer_read.contains(&call) || moved.count() != 0 && !handed;
            let left = if !convention.mixed_results() && (read || handed) {
                FloatLeft::Nothing
            } else {
                match leaves(&blocks[call.0].stmts[call.1]) {
                    FloatLeft::Open if read => FloatLeft::Nothing,
                    left => left,
                }
            };
            let before = self.before.get(&call);
            match (left, before) {
                (FloatLeft::Nothing, _) => {
                    found.insert(Source::Lost);
                }
                // One it was passed may be a member of what it returns.
                (FloatLeft::Unchanged, Some(before))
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
        found.into_iter().collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_base::target::Isa;
    use vlk_loader::loader::{Function, Image};

    /// What a call of the function at 0 of x86-64 `code`, which has others at `starts`, leaves.
    fn left_by(code: &[u8], starts: &[u64]) -> FloatLeft {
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
        assert_eq!(left_by(&both, &[0]), FloatLeft::Float);
        // lea rax, [rdi + 1]; ret
        assert_eq!(left_by(&both[5..], &[0]), FloatLeft::Unchanged);
        // jmp to the one, and to the other
        let to = |code: &[u8]| [&[0xe9, 0, 0, 0, 0], code].concat();
        assert_eq!(left_by(&to(&both), &[0, 5]), FloatLeft::Float);
        // test edi, edi; je +4; cvtsi2sd xmm0, edi; ret: set on one way only
        let some = [0x85, 0xff, 0x74, 0x04, 0xf2, 0x0f, 0x2a, 0xc7, 0xc3];
        assert_eq!(left_by(&some, &[0]), FloatLeft::Float);
        // movsd xmm0, [rdi]; movsd [rsi], xmm0; ret: stored, too
        let stored = [0xf2, 0x0f, 0x10, 0x07, 0xf2, 0x0f, 0x11, 0x06, 0xc3];
        assert_eq!(left_by(&stored, &[0]), FloatLeft::Float);
    }

    #[test]
    fn a_call_whose_integer_result_the_function_reads_leaves_no_float() {
        // sub rsp, 8; call [rdi]; test al, al; sete al; add rsp, 8; ret
        let tested = [
            0x48, 0x83, 0xec, 0x08, 0xff, 0x17, 0x84, 0xc0, 0x0f, 0x94, 0xc0, 0x48, 0x83, 0xc4,
            0x08, 0xc3,
        ];
        assert_eq!(left_by(&tested, &[0]), FloatLeft::Nothing);
        // The same without a look at the result
        let kept = [&tested[..6], &tested[11..]].concat();
        assert_eq!(left_by(&kept, &[0]), FloatLeft::Open);
    }
}
