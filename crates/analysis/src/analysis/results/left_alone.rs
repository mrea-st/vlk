//! Functions with neither a parameter nor a result in the register that is both the first
//! argument and the first result. One that returns with it as it was on entry shows neither.
//! What its callers do tells, and as they and the functions it calls may be of the same kind,
//! all that depend on each other are settled together.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RETURN;
use vlk_ir::ir::visit::{statement_reads_register, statement_writes_register, unsupported_reads};
use vlk_ir::ir::{Block, Stmt, StmtKind, cfg};
use vlk_loader::loader::Image;
use vlk_program::program::{BodyShown, EnteredFirst, FirstRegister, Program, ResultFate as Fate};

use super::super::{body_shown, import_arguments};
use super::kept::values_used;
use crate::lift::transfers::callers;

/// What `blocks`, the code of the function at `addr`, do with the first argument register as it
/// was on entry; none where they use it or no result comes back in it.
pub(in crate::analysis) fn entered_first(
    image: &Image,
    addr: u64,
    blocks: &[Block],
) -> Option<EnteredFirst> {
    let convention = crate::lift::language_convention(image, addr);
    if convention.go_registers() || convention.arguments().first() != Some(&RETURN) {
        return None;
    }
    let mut found = Entered::default();
    let successors = cfg::Cfg::normal(blocks).successors;
    let mut seen = FxHashSet::default();
    let mut work = vec![0];
    while let Some(index) = work.pop() {
        if index >= blocks.len() || !seen.insert(index) {
            continue;
        }
        let ends = blocks[index]
            .stmts
            .iter()
            .any(|stmt| pass(&mut found, image, stmt));
        if found.used || !ends && successors[index].is_empty() {
            return None;
        }
        if !ends {
            work.extend(successors[index].iter().copied());
        }
    }
    Some(EnteredFirst {
        returned: found.returned,
        handed: found.handed.into(),
    })
}

#[derive(Default)]
struct Entered {
    used: bool,
    returned: bool,
    handed: Vec<u64>,
}

/// Takes in what `stmt` does with the register, and tells whether that ends there.
fn pass(found: &mut Entered, image: &Image, stmt: &Stmt) -> bool {
    match &stmt.kind {
        StmtKind::Ret { .. } => {
            found.returned = true;
            return true;
        }
        StmtKind::Call(call) if call.args.is_none() => {
            match crate::lift::called(image, stmt) {
                Some(target) => found.handed.push(target),
                None => found.used = true,
            }
            return true;
        }
        StmtKind::Call(_) => found.used |= statement_reads_register(stmt, RETURN),
        StmtKind::Unsupported { .. } => {
            found.used |= unsupported_reads(stmt, RETURN) == Some(true);
        }
        _ => found.used |= values_used(stmt).contains(&RETURN),
    }
    found.used || statement_writes_register(stmt, RETURN)
}

/// Whether the function at `addr` neither takes nor returns anything in the register that is
/// both its first argument and its first result, although it returns with it as it was on
/// entry or hands it so to functions of the same kind: it never sets it for its return, no
/// call puts anything there for it, and no caller computes with what is there after a call.
/// A caller that returns it in turn reads it where one of its own callers does.
pub(crate) fn passes_nothing(program: &Program, addr: u64) -> bool {
    // Most functions show by themselves that they are of another kind.
    body_shown::of_code(program, addr).is_some_and(|shown| leaves_alone(&shown))
        && !super::declared(program.image(), addr)
        && settled(program, addr).nothing
}

/// Whether a function returns or hands on the register as it was on entry and never uses or
/// sets it.
fn leaves_alone(shown: &BodyShown) -> bool {
    let first = shown.first.as_ref();
    !shown.returns_value && first.is_some_and(|first| first.returned || !first.handed.is_empty())
}

/// The functions an answer depends on.
#[derive(Default)]
struct Depends {
    /// Whether the register is returned as it was on entry.
    returned: bool,
    handed: Box<[u64]>,
    /// The callers that return what is there after a call.
    returned_by: Vec<u64>,
}

fn settled(program: &Program, addr: u64) -> FirstRegister {
    let facts = &program.facts().first_registers;
    let mut answers: FxHashMap<u64, FirstRegister> = FxHashMap::default();
    let mut open = Vec::new();
    let mut work = vec![addr];
    while let Some(addr) = work.pop() {
        if answers.contains_key(&addr) {
            continue;
        }
        if let Some(known) = facts.get(addr) {
            answers.insert(addr, known);
            continue;
        }
        let (first, depends) = by_itself(program, addr);
        work.extend(depends.handed.iter().chain(&depends.returned_by));
        answers.insert(addr, first);
        open.push((addr, depends));
    }
    // Each answer changes one way only, so the order makes no difference. What the calls set
    // costs the most to find and is only asked where nothing else decides.
    let mut asked = FxHashSet::default();
    let mut changed = true;
    while changed {
        changed = false;
        for (addr, depends) in &open {
            let before = answers[addr];
            let handed = depends.handed.iter().any(|callee| answers[callee].taken);
            let read = before.read || depends.returned_by.iter().any(|by| answers[by].read);
            let nothing = before.nothing && !read && !handed;
            let taken = before.taken || handed || depends.returned && !nothing;
            let now = FirstRegister {
                nothing,
                read,
                taken,
            };
            changed |= now != before;
            answers.insert(*addr, now);
        }
        if changed {
            continue;
        }
        for (addr, _) in &open {
            let answer = answers.get_mut(addr).expect("each open function has one");
            if answer.nothing
                && asked.insert(*addr)
                && import_arguments::set_by_some(program, *addr, RETURN)
            {
                answer.nothing = false;
                changed = true;
            }
        }
    }
    facts.extend(open.iter().map(|(addr, _)| (*addr, answers[addr])));
    answers[&addr]
}

/// The answer for `addr` as far as it depends on no other.
fn by_itself(program: &Program, addr: u64) -> (FirstRegister, Depends) {
    let image = program.image();
    let mut depends = Depends::default();
    let mut read = false;
    let mut called = false;
    for &caller in callers(program, addr).iter() {
        let Some(shown) = body_shown::of_code(program, caller) else {
            read = true;
            break;
        };
        // One that only takes the address of the function calls nothing.
        let Some((fate, _)) = shown.results.get(addr).copied() else {
            continue;
        };
        called = true;
        match (fate, super::declares_result(image, caller, RETURN)) {
            (Fate::Read, _) | (Fate::Returned, Some(true)) => {
                read = true;
                break;
            }
            (Fate::Returned, None) => depends.returned_by.push(caller),
            (Fate::Returned, Some(false)) | (Fate::Unused, _) => {}
        }
    }
    if read {
        depends.returned_by.clear();
    }
    let shown = body_shown::of_code(program, addr);
    let nothing = called
        && !read
        && shown.as_ref().is_some_and(|shown| leaves_alone(shown))
        && !super::declared(image, addr);
    let first = shown.as_ref().and_then(|shown| shown.first.as_ref());
    let taken = first.is_none_or(|first| first.returned && !nothing);
    if let Some(first) = first.filter(|_| !taken) {
        depends.returned = first.returned;
        depends.handed.clone_from(&first.handed);
    }
    let first = FirstRegister {
        nothing,
        read,
        taken,
    };
    (first, depends)
}
