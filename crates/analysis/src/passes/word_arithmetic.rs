//! A 32-bit target computes a 64-bit sum, difference or shift on the two
//! words of its operands, carrying from the low word into the high one. A
//! value joined from two such words, `low | high << 32`, is that operation
//! on the 64-bit operands, and reads as one, as do the two words stored one
//! after the other.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::memory::{disjoint, loads_avoid};
use vlk_ir::ir::{BinOp, Cond, Expr, FunctionIr, Select, Stmt, StmtKind, WordPair};

const WORD: u64 = 0xffff_ffff;

/// The most steps the search for one joined value takes.
const BUDGET: usize = 4096;

/// The words each call, by the start of its block and its address, passes as one value.
type Joined = std::collections::BTreeMap<(u64, u64), Vec<WordPair>>;

/// Rewrites each value joined from the words of a 64-bit sum, difference
/// or shift into that operation on 64-bit values, and passes the two words of
/// one value to a call as that value. Of the words that may be one value those
/// stay noted that a later step may put where the call can read it.
pub fn join(ir: &mut FunctionIr) -> bool {
    if !vlk_arch::arch::register_pairs(ir.isa) {
        return false;
    }
    retain_computed_words(ir);
    let found = joined(ir);
    ir.calls.word_pairs.clear();
    let Some(Found {
        ssa,
        joined,
        changed,
        later,
    }) = found
    else {
        return false;
    };
    if !changed {
        ir.calls.word_pairs = later;
        return false;
    }
    let callees = crate::observer::Callees {
        joined_arguments: joined,
        ..Default::default()
    };
    crate::observer::checked_assuming(
        "passes::word_arithmetic::join",
        ir,
        |_| callees,
        |ir| *ir = crate::ssa::lower(ssa),
    );
    ir.calls.word_pairs = later;
    true
}

/// Forgets the pairs of words with a constant among them, or a load of anything but the stack:
/// they may be two values.
fn retain_computed_words(ir: &mut FunctionIr) {
    let pairs = &mut ir.calls.word_pairs;
    if pairs.is_empty() {
        return;
    }
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let may_be_two = |word: &Expr| match word {
        Expr::Const(..) => true,
        Expr::Load { addr, .. } => vlk_ir::ir::memory::sp_offset(addr, sp).is_none(),
        _ => false,
    };
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        let args = stmt.call().and_then(|call| call.args.as_deref());
        if let Some(pairs) = stmt.at.and_then(|at| pairs.get_mut(&at)) {
            pairs.retain(|pair| {
                let words = args.and_then(|args| args.get(pair.first..pair.first + 2));
                words.is_some_and(|words| !words.iter().any(may_be_two))
            });
        }
    }
    pairs.retain(|_, pairs| !pairs.is_empty());
}

struct Found {
    ssa: crate::ssa::Ssa,
    joined: Joined,
    changed: bool,
    /// The words that are one value which the call cannot read yet.
    later: std::collections::BTreeMap<u64, Vec<WordPair>>,
}

fn joined(ir: &FunctionIr) -> Option<Found> {
    fn joins(expr: &Expr) -> bool {
        vlk_ir::ir::visit::halves(expr).is_some()
            || vlk_ir::ir::visit::children(expr).into_iter().any(joins)
    }
    let mut stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
    if ir.calls.word_pairs.is_empty()
        && !stmts.any(|stmt| {
            matches!(&stmt.kind, StmtKind::Store { width: 4, .. })
                || stmt.operands().into_iter().any(joins)
        })
    {
        return None;
    }
    let mut kept = FxHashSet::default();
    loop {
        let joined = join_keeping(ir, &kept)?;
        if !joined.changed {
            return Some(joined);
        }
        let again = read_again(&joined.ssa);
        let known = kept.len();
        kept.extend(again);
        if kept.len() == known {
            return Some(joined);
        }
    }
}

/// The values loaded as words that something still reads after a load of the 64 bits they are
/// words of. Those of the function's own frame may be.
fn read_again(ssa: &crate::ssa::Ssa) -> Vec<RegisterIndex> {
    let mut again = Vec::new();
    let mut live = None;
    let stack = entry_stack_pointer(ssa);
    for block in &ssa.ir.code.blocks {
        for (at, stmt) in block.stmts.iter().enumerate() {
            let StmtKind::Assign { dest, value, .. } = &stmt.kind else {
                continue;
            };
            let Expr::Load { addr, width: 4, .. } = value else {
                continue;
            };
            let (base, offset) = vlk_ir::ir::memory::split_offset(address(addr));
            if matches!(base, Expr::Reg { index, .. } if *index == stack) {
                continue;
            }
            let covers = |(access, width): &(&Expr, u8)| {
                let (whole, start) = vlk_ir::ir::memory::split_offset(address(access));
                *width == 8 && whole == base && [0, 4].contains(&offset.wrapping_sub(start))
            };
            let read = block.stmts[at + 1..].iter().any(|stmt| {
                let operands = stmt.operands();
                let mut loads = operands.into_iter().flat_map(vlk_ir::ir::visit::loads);
                loads.any(|load| covers(&load))
            });
            if read
                && live
                    .get_or_insert_with(|| live_values(ssa))
                    .contains(&dest.index)
            {
                again.push(dest.index);
            }
        }
    }
    again
}

fn entry_stack_pointer(ssa: &crate::ssa::Ssa) -> RegisterIndex {
    let stack = vlk_arch::arch::stack_pointer(ssa.ir.isa);
    ssa.entry.get(&stack).copied().unwrap_or(stack)
}

/// The values that a statement other than an unread assignment reads, through others too.
fn live_values(ssa: &crate::ssa::Ssa) -> FxHashSet<RegisterIndex> {
    let mut sources: FxHashMap<RegisterIndex, Vec<RegisterIndex>> = FxHashMap::default();
    for phi in ssa.phis.iter().flatten() {
        sources.insert(phi.value, phi.args.clone());
    }
    let implicit = ssa.implicit_reads.values().flatten();
    let mut pending: Vec<RegisterIndex> = implicit.map(|(_, value)| *value).collect();
    for stmt in ssa.ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        let reads = vlk_ir::ir::visit::statement_reads(stmt);
        match &stmt.kind {
            StmtKind::Assign { dest, .. } if crate::ssa::Ssa::is_value(dest.index) => {
                sources.insert(dest.index, reads.into_iter().collect());
            }
            _ => pending.extend(reads),
        }
    }
    let mut live = FxHashSet::default();
    while let Some(value) = pending.pop() {
        if live.insert(value) {
            pending.extend(sources.get(&value).into_iter().flatten());
        }
    }
    live
}

/// The function with its words joined. A value of `kept` stays in use as
/// a word, and is not loaded again as part of a longer one.
fn join_keeping(ir: &FunctionIr, kept: &FxHashSet<RegisterIndex>) -> Option<Found> {
    let mut assignments: FxHashMap<RegisterIndex, usize> = FxHashMap::default();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        for register in vlk_ir::ir::visit::statement_writes(stmt) {
            *assignments.entry(register).or_default() += 1;
        }
    }
    let mut ssa = crate::ssa::build(ir)?;
    let mut definitions = FxHashMap::default();
    let mut widths = FxHashMap::default();
    for stmt in ssa.ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        if let StmtKind::Assign { dest, value, .. } = &stmt.kind {
            definitions.insert(dest.index, (dest.width, value.clone()));
            let width =
                vlk_ir::ir::semantics::value_width_in(value, &widths).min(u32::from(dest.width));
            if width < 64 {
                widths.insert(dest.index, width);
            }
        }
    }
    // A value read where its word is joined must still be in its register
    // there once the function leaves SSA form: the register is assigned
    // only that value.
    let entry: FxHashSet<RegisterIndex> = ssa.entry.values().copied().collect();
    let held = |value: RegisterIndex| {
        let register = if crate::ssa::Ssa::is_value(value) {
            ssa.register_of(value)
        } else {
            value
        };
        match assignments.get(&register).copied().unwrap_or(0) {
            0 => true,
            1 => !entry.contains(&value),
            _ => false,
        }
    };
    let held: FxHashSet<RegisterIndex> = definitions
        .keys()
        .copied()
        .chain(entry.iter().copied())
        .filter(|value| held(*value))
        .collect();
    let mut defined = FxHashMap::default();
    let stack = entry_stack_pointer(&ssa);
    // The stack arguments are objects of this function: where it uses the
    // stack pointer only to access memory, and calls nothing, only accesses
    // through the stack pointer reach them.
    let private_frame = ssa
        .ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .all(|stmt| {
            matches!(
                &stmt.kind,
                StmtKind::Assign { .. }
                    | StmtKind::Store { .. }
                    | StmtKind::Brif { .. }
                    | StmtKind::BrifFlags { .. }
                    | StmtKind::Br { .. }
                    | StmtKind::Switch { .. }
                    | StmtKind::Ret { .. }
            ) && match &stmt.kind {
                StmtKind::Store { addr, value, .. } => {
                    !in_address(addr, stack) && !escapes(value, stack)
                }
                _ => stmt
                    .operands()
                    .into_iter()
                    .all(|operand| !escapes(operand, stack)),
            }
        });
    let mut writes = Vec::new();
    for (block, stmts) in ssa.ir.code.blocks.iter().enumerate() {
        let mut written = Vec::new();
        for (index, stmt) in stmts.stmts.iter().enumerate() {
            if let StmtKind::Assign { dest, .. } = &stmt.kind {
                defined.insert(dest.index, (block, index));
            }
            if writes_memory(stmt) {
                let frame = match &stmt.kind {
                    StmtKind::Store { addr, .. } => {
                        !private_frame || vlk_ir::ir::visit::reads_register(addr, stack)
                    }
                    _ => true,
                };
                written.push((index, frame));
            }
        }
        writes.push(written);
    }
    let mut words = Words {
        definitions,
        widths,
        held,
        kept,
        layout: crate::passes::simplify::Layout::new(&ssa.ir, stack),
        stack,
        private_frame,
        arguments: ssa
            .ir
            .declaration
            .stack_params
            .iter()
            .map(|param| (param.offset, param.size))
            .collect(),
        parameters: (ssa.ir.declaration.params.iter())
            .filter(|param| {
                !crate::conventions::words::wide(&param.ty)
                    && param.ty.precision() != Some(vlk_types::types::Precision::Double)
            })
            .filter_map(|param| ssa.entry.get(&param.index).copied())
            .collect(),
        defined,
        writes,
        at: std::cell::Cell::new((0, 0)),
        numbers: FxHashMap::default(),
        known: std::cell::RefCell::default(),
    };
    words.number_definitions(&ssa.ir);
    let in_place = in_place(&ssa);
    let mut changed = false;
    let mut joined = Joined::new();
    let mut later = std::collections::BTreeMap::new();
    let calls = &mut ssa.ir.calls;
    for (index, block) in ssa.ir.code.blocks.iter_mut().enumerate() {
        for (at, stmt) in block.stmts.iter_mut().enumerate() {
            words.at.set((index, at));
            for operand in stmt.operands_mut() {
                changed |= words.rewrite(operand);
            }
            if let Some(in_place) = in_place.get(&(index, at))
                && let Some(at) = stmt.at
                && let Some(pairs) = calls.word_pairs.get(&at)
                && let Some(call) = stmt.call_mut()
            {
                let doubles = calls.double_arguments.entry(at).or_default();
                let (pairs, left) =
                    words.join_arguments(call, pairs, doubles, in_place, ir.big_endian);
                if !pairs.is_empty() {
                    joined.insert((block.start, at), pairs);
                }
                if !left.is_empty() {
                    later.insert(at, left);
                }
            }
        }
        changed |= words.join_stores(index, &mut block.stmts);
    }
    calls
        .double_arguments
        .retain(|_, doubles| !doubles.is_empty());
    calls.word_pairs.clear();
    changed |= !joined.is_empty();
    Some(Found {
        ssa,
        joined,
        changed,
        later,
    })
}

/// The values that the registers written since the start of the block hold at each call with
/// words that may be one value, by its block and position, and at one in the first block those
/// they held on entry.
fn in_place(ssa: &crate::ssa::Ssa) -> FxHashMap<(usize, usize), FxHashSet<RegisterIndex>> {
    let mut found = FxHashMap::default();
    if ssa.ir.calls.word_pairs.is_empty() {
        return found;
    }
    for (index, block) in ssa.ir.code.blocks.iter().enumerate() {
        let pairs =
            |stmt: &Stmt| (stmt.at).is_some_and(|at| ssa.ir.calls.word_pairs.contains_key(&at));
        if !block.stmts.iter().any(pairs) {
            continue;
        }
        let mut values = if index == 0 {
            ssa.entry.clone()
        } else {
            FxHashMap::default()
        };
        for (at, stmt) in block.stmts.iter().enumerate() {
            if pairs(stmt) {
                found.insert((index, at), values.values().copied().collect());
            }
            for value in ssa.defined((index, at)) {
                values.insert(ssa.register_of(value), value);
            }
        }
    }
    found
}

struct Words<'k> {
    /// Each value an assignment gives, with the width it is assigned at.
    definitions: FxHashMap<RegisterIndex, (u8, Expr)>,
    /// The values assigned narrower than 64 bits, by their width.
    widths: FxHashMap<RegisterIndex, u32>,
    /// The values their register holds wherever they are read.
    held: FxHashSet<RegisterIndex>,
    /// The loaded words that stay in use, and so are not loaded again.
    kept: &'k FxHashSet<RegisterIndex>,
    layout: crate::passes::simplify::Layout<'static>,
    /// The block and statement that assign each value.
    defined: FxHashMap<RegisterIndex, (usize, usize)>,
    /// The statements of each block that may change memory, and whether
    /// each may change the stack arguments.
    writes: Vec<Vec<(usize, bool)>>,
    /// The stack pointer's value on entry.
    stack: RegisterIndex,
    /// Whether only accesses through the stack pointer reach the stack
    /// arguments.
    private_frame: bool,
    /// Where each stack argument lies from the stack pointer on entry, and
    /// its size.
    arguments: Vec<(i64, u64)>,
    /// The registers that hold a parameter of one word each on entry.
    parameters: FxHashSet<RegisterIndex>,
    /// The block and statement a joined value is computed at.
    at: std::cell::Cell<(usize, usize)>,
    /// The number of the low word of each value assigned at 32 bits or more.
    numbers: FxHashMap<RegisterIndex, u32>,
    known: std::cell::RefCell<FxHashMap<LowWord, u32>>,
}

/// What a low word is, so that equal ones have one number.
#[derive(PartialEq, Eq, Hash)]
enum LowWord {
    Operation(BinOp, u32, u32),
    /// Any other value; one that loads, with the state of memory it reads.
    Value(Expr, Option<Memory>),
}

/// Memory between two writes: the block, the writes before in it, and
/// whether only those count that may change a stack argument.
type Memory = (usize, usize, bool);

/// The address `expr` computes, without its wrap to 32 bits: an object
/// does not wrap around the end of memory. A register may hold more than
/// the 32 bits read as an address.
fn address(expr: &Expr) -> &Expr {
    match expr {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if **rhs == Expr::number(WORD) && !matches!(lhs.as_ref(), Expr::Reg { .. }) => lhs,
        _ => expr,
    }
}

/// Whether `expr` reads the value `value` other than to compute the
/// address of a load.
fn escapes(expr: &Expr, value: RegisterIndex) -> bool {
    match expr {
        Expr::Load { addr, .. } => in_address(addr, value),
        Expr::Reg { index, .. } => *index == value,
        _ => vlk_ir::ir::visit::children(expr)
            .into_iter()
            .any(|child| escapes(child, value)),
    }
}

/// Whether the address `addr` lets `value` escape through what a load in
/// it reads.
fn in_address(addr: &Expr, value: RegisterIndex) -> bool {
    match addr {
        Expr::Load { .. } => escapes(addr, value),
        _ => vlk_ir::ir::visit::children(addr)
            .into_iter()
            .any(|child| in_address(child, value)),
    }
}

/// Whether `stmt` leaves the `bytes` bytes at `addr` as they are.
fn leaves(stmt: &Stmt, addr: &Expr, bytes: u8) -> bool {
    match &stmt.kind {
        StmtKind::Store {
            addr: stored,
            width,
            ..
        } => disjoint(stored, *width, addr, bytes),
        _ => !writes_memory(stmt),
    }
}

/// Whether `stmt` neither reads nor writes the `bytes` bytes at `addr`.
fn apart(stmt: &Stmt, addr: &Expr, bytes: u8) -> bool {
    leaves(stmt, addr, bytes)
        && stmt
            .operands()
            .into_iter()
            .all(|operand| loads_avoid(operand, addr, bytes))
}

/// Whether `stmt` may change memory or not go on to the next statement:
/// anything but an assignment, a branch or a return, so a call or an
/// unknown statement too.
fn writes_memory(stmt: &Stmt) -> bool {
    !matches!(
        &stmt.kind,
        StmtKind::Assign { .. }
            | StmtKind::Brif { .. }
            | StmtKind::BrifFlags { .. }
            | StmtKind::Br { .. }
            | StmtKind::BrIndirect { .. }
            | StmtKind::Switch { .. }
            | StmtKind::Ret { .. }
    )
}

#[derive(Clone, PartialEq, Eq, Debug)]
struct Term {
    negative: bool,
    expr: Expr,
}

/// What an operand of a comparison is, among the operands of a sum or
/// difference `result` of the words `first` and `second`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Part {
    First,
    Second,
    Result,
    NotFirst,
    NotSecond,
}

impl Words<'_> {
    fn rewrite(&self, expr: &mut Expr) -> bool {
        let mut changed = false;
        for child in vlk_ir::ir::visit::children_mut(expr) {
            changed |= self.rewrite(child);
        }
        if let Some((low, high)) = vlk_ir::ir::visit::halves(expr)
            && let Some(whole) = self.whole_of(low, high)
        {
            *expr = whole;
            changed = true;
        }
        changed
    }

    /// The 64-bit value whose low word is `low` and whose high word is
    /// `high`, where both are the words of an operation the search joins.
    fn whole_of(&self, low: &Expr, high: &Expr) -> Option<Expr> {
        self.operation_of(low, high)
            .filter(|whole| self.reads_only(whole, |value| self.held.contains(&value)))
    }

    fn reads_only(&self, expr: &Expr, held: impl Fn(RegisterIndex) -> bool) -> bool {
        let mut reads = FxHashSet::default();
        vlk_ir::ir::visit::collect_reads(expr, &mut reads);
        reads.into_iter().all(held)
    }

    /// [`Self::whole_of`], whether or not the values it reads are still in their registers.
    fn operation_of(&self, low: &Expr, high: &Expr) -> Option<Expr> {
        if vlk_ir::ir::semantics::value_width_in(low, &self.widths) > 32 {
            return None;
        }
        let mut search = Search {
            words: self,
            steps: 0,
        };
        let terms = search.terms(high, false);
        let (whole, joined) = search.whole(low, &terms).or_else(|| {
            let terms = search.borrowing(&terms)?;
            search.whole(low, &terms)
        })?;
        joined.then_some(whole)
    }

    /// Joins those of `pairs` among the arguments of `call` that are the words of one value,
    /// and gives them, and those that are the words of a value not in its registers there, by
    /// where they come to be listed. `doubles` are the positions of its doubles, and
    /// `in_place` the values their registers hold there.
    fn join_arguments(
        &self,
        call: &mut vlk_ir::ir::Call,
        pairs: &[WordPair],
        doubles: &mut [usize],
        in_place: &FxHashSet<RegisterIndex>,
        high_first: bool,
    ) -> (Vec<WordPair>, Vec<WordPair>) {
        let Some(args) = &mut call.args else {
            return Default::default();
        };
        let held = |value| self.held.contains(&value) || in_place.contains(&value);
        let mut found: Vec<(WordPair, Expr)> = Vec::new();
        let mut open = false;
        let mut left = Vec::new();
        let (mut end, mut gone) = (0, 0);
        for pair in pairs.iter().filter(|pair| pair.first + 1 < args.len()) {
            let places = [pair.first, pair.first + 1];
            if pair.first < end || places.iter().any(|place| doubles.contains(place)) {
                continue;
            }
            let [low, high] = if high_first {
                [places[1], places[0]]
            } else {
                places
            };
            let Some(value) = self.one_value(&args[low], &args[high]) else {
                continue;
            };
            // A parameter is more likely handed on.
            let left_out =
                pair.left_out && pair.first > end && !self.is_parameter(&args[pair.first - 1]);
            if self.reads_only(&value, held) {
                // Only the words before the pair tell the checker that it is aligned.
                let shown = crate::conventions::words::aligned_words(&args[..pair.first]) % 2 == 0;
                open |= left_out;
                let left_out = left_out && shown;
                found.push((WordPair { left_out, ..*pair }, value));
                gone += 1 + usize::from(left_out);
            } else {
                let first = pair.first - gone;
                left.push(WordPair { first, left_out });
            }
            end = pair.first + 2;
        }
        for (pair, value) in found.iter().rev() {
            let gone = 1 + usize::from(pair.left_out);
            let start = pair.first - usize::from(pair.left_out);
            args.splice(start..pair.first + 2, [value.clone()]);
            for double in doubles.iter_mut().filter(|double| **double > pair.first) {
                *double -= gone;
            }
        }
        call.undecided |= open;
        (found.into_iter().map(|(pair, _)| pair).collect(), left)
    }

    fn is_parameter(&self, word: &Expr) -> bool {
        matches!(self.view(word), Expr::Reg { index, .. } if self.parameters.contains(index))
    }

    /// The value the words `low` and `high` are the halves of, where the code shows that they
    /// are: two constants, or two words from memory, may be two values.
    fn one_value(&self, low: &Expr, high: &Expr) -> Option<Expr> {
        let constant = |word: &Expr| matches!(self.view(word), Expr::Const(..));
        if constant(low) || constant(high) {
            return None;
        }
        let value = self.operation_of(low, high).or_else(|| {
            let search = Search {
                words: self,
                steps: 0,
            };
            search.high_of(low, high)
        })?;
        let from_memory = matches!(&value, Expr::Load { addr, .. } if {
            let (base, offset) = self.layout.place(addr);
            !matches!(base, Expr::Reg { index, .. } if *index == self.stack)
                || !self.arguments.contains(&(offset, 8))
        });
        (!from_memory).then_some(value)
    }

    /// `expr` as a word: without a mask to 32 bits, and as the value a
    /// register of at least 32 bits was assigned, where that value reads no
    /// memory or memory does not change before the joined value.
    fn view<'e>(&'e self, mut expr: &'e Expr) -> &'e Expr {
        loop {
            match expr {
                Expr::Bin {
                    op: BinOp::And,
                    lhs,
                    rhs,
                    ..
                } if **rhs == Expr::number(WORD) => expr = lhs,
                Expr::Bin {
                    op: BinOp::And,
                    lhs,
                    rhs,
                    ..
                } if **lhs == Expr::number(WORD) => expr = rhs,
                // A truth value is the same at any width.
                Expr::Reg { index, width } => match self.definitions.get(index) {
                    Some((assigned, value))
                        if (!vlk_ir::ir::visit::reads_memory(value)
                            || self.unchanged_since(*index))
                            && ((*width >= 32 && *assigned >= 32) || truth(value)) =>
                    {
                        expr = value;
                    }
                    _ => return expr,
                },
                _ => return expr,
            }
        }
    }

    /// The address `expr` loads a word from, directly or as the value of a
    /// register.
    /// Where the value is an assigned load, memory must not change between
    /// it and where the joined value is computed.
    fn loaded<'e>(&'e self, expr: &'e Expr) -> Option<&'e Expr> {
        let expr = match self.view(expr) {
            Expr::Reg { index, .. } => match self.definitions.get(index) {
                Some((32.., value)) if self.unchanged_since(*index) => value,
                _ => return None,
            },
            expr => expr,
        };
        match expr {
            Expr::Load {
                addr,
                width: 4,
                signed: false,
            } => Some(addr),
            _ => None,
        }
    }

    /// The value the load of the word `expr` was assigned to.
    fn loaded_into<'e>(&'e self, mut expr: &'e Expr) -> Option<RegisterIndex> {
        let mut last = None;
        loop {
            match expr {
                Expr::Bin {
                    op: BinOp::And,
                    lhs,
                    rhs,
                    ..
                } if **rhs == Expr::number(WORD) => expr = lhs,
                Expr::Bin {
                    op: BinOp::And,
                    lhs,
                    rhs,
                    ..
                } if **lhs == Expr::number(WORD) => expr = rhs,
                Expr::Reg { index, .. } => {
                    last = Some(*index);
                    match self.definitions.get(index) {
                        Some((_, value)) => expr = value,
                        None => return last,
                    }
                }
                _ => return last,
            }
        }
    }

    /// Whether nothing changes memory from the assignment of `value` to
    /// where the joined value is computed, in one block.
    fn unchanged_since(&self, value: RegisterIndex) -> bool {
        let (block, at) = self.at.get();
        let argument = self
            .definitions
            .get(&value)
            .is_some_and(|(_, value)| self.loads_argument(value));
        self.defined.get(&value).is_some_and(|&(defined, index)| {
            defined == block
                && index < at
                && !self.writes[block]
                    .iter()
                    .any(|&(write, frame)| (index..at).contains(&write) && (frame || !argument))
        })
    }

    /// Whether `value` is a load from the stack pointer on entry.
    fn loads_argument(&self, value: &Expr) -> bool {
        matches!(value, Expr::Load { addr, .. } if matches!(
            vlk_ir::ir::memory::split_offset(address(addr)).0,
            Expr::Reg { index, .. } if *index == self.stack
        ))
    }

    /// The memory a load in `value` reads where the joined value is computed.
    fn memory(&self, value: &Expr) -> Memory {
        let (block, at) = self.at.get();
        let argument = self.loads_argument(value);
        let before = self.writes[block]
            .iter()
            .filter(|(write, frame)| *write < at && (*frame || !argument))
            .count();
        (block, before, argument)
    }

    /// Whether `value` is assigned before the statement `at` of `block`, or
    /// on entry.
    fn defined_before(&self, value: RegisterIndex, block: usize, at: usize) -> bool {
        self.defined
            .get(&value)
            .is_none_or(|&(defined, index)| defined != block || index < at)
    }

    /// Joins the stores of the two words of a 64-bit value to the words
    /// after one another into one store of the value, where the first is,
    /// when nothing between the two reads or changes memory.
    fn join_stores(&self, block: usize, stmts: &mut Vec<Stmt>) -> bool {
        let word = |stmt: &Stmt| match &stmt.kind {
            StmtKind::Store {
                addr,
                value,
                width: 4,
                ..
            } => Some((addr.clone(), value.clone())),
            _ => None,
        };
        let mut removed = Vec::new();
        for first in 0..stmts.len() {
            if removed.contains(&first) {
                continue;
            }
            let Some((first_addr, first_value)) = word(&stmts[first]) else {
                continue;
            };
            let mut joined = None;
            for (second, stmt) in stmts.iter().enumerate().skip(first + 1) {
                if removed.contains(&second) {
                    continue;
                }
                if let Some((second_addr, second_value)) = word(stmt) {
                    // The joined store writes both words where the first is,
                    // and computes the second value and address there: nothing
                    // between may touch the bytes it writes, nor change what
                    // those load, the first store included.
                    let between = &stmts[first + 1..second];
                    let moves = |addr: &Expr| {
                        between.iter().all(|stmt| apart(stmt, addr, 8))
                            && vlk_ir::ir::visit::loads(&second_value)
                                .iter()
                                .chain(&vlk_ir::ir::visit::loads(&second_addr))
                                .all(|(access, width)| {
                                    stmts[first..second]
                                        .iter()
                                        .all(|stmt| self.leaves(stmt, access, *width))
                                })
                    };
                    let ordered = [
                        (&first_addr, &first_value, &second_addr, &second_value),
                        (&second_addr, &second_value, &first_addr, &first_value),
                    ];
                    joined = ordered
                        .into_iter()
                        .find_map(|(low_addr, low, high_addr, high)| {
                            let addr = self
                                .layout
                                .whole(address(low_addr), address(high_addr))?
                                .clone();
                            self.at.set((block, first));
                            // The store keeps only the low word.
                            let low =
                                if vlk_ir::ir::semantics::value_width_in(low, &self.widths) > 32 {
                                    Expr::bin(BinOp::And, low.clone(), Expr::number(WORD))
                                } else {
                                    low.clone()
                                };
                            let value = self.whole_of(&low, high)?;
                            let mut reads = FxHashSet::default();
                            vlk_ir::ir::visit::collect_reads(&value, &mut reads);
                            vlk_ir::ir::visit::collect_reads(&addr, &mut reads);
                            (reads
                                .iter()
                                .all(|read| self.defined_before(*read, block, first))
                                && moves(&addr))
                            .then_some((second, addr, value))
                        });
                    if joined.is_some() {
                        break;
                    }
                }
                if !apart(stmt, &first_addr, 4) {
                    break;
                }
            }
            if let Some((second, addr, value)) = joined {
                let at = stmts[first].at;
                stmts[first] = Stmt {
                    at,
                    kind: StmtKind::Store {
                        addr,
                        value,
                        width: 8,
                    },
                };
                removed.push(second);
            }
        }
        removed.sort_unstable();
        for second in removed.iter().rev() {
            stmts.remove(*second);
        }
        !removed.is_empty()
    }

    /// Whether `stmt` leaves the `width` bytes at `addr` as they are, as
    /// it accesses other bytes from the same base, or as they are stack
    /// arguments it cannot reach.
    fn leaves(&self, stmt: &Stmt, addr: &Expr, width: u8) -> bool {
        let argument = matches!(
            vlk_ir::ir::memory::split_offset(address(addr)).0,
            Expr::Reg { index, .. } if *index == self.stack
        );
        leaves(stmt, addr, width)
            || (argument
                && self.private_frame
                && matches!(&stmt.kind, StmtKind::Store { addr, .. } if !vlk_ir::ir::visit::reads_register(addr, self.stack)))
    }

    /// Whether the eight bytes at `addr` may be read as one value: they are
    /// not stack arguments, or one stack argument of their size, rather than
    /// parts of others.
    fn one_argument(&self, addr: &Expr) -> bool {
        let (base, offset) = self.layout.place(addr);
        !matches!(base, Expr::Reg { index, .. } if *index == self.stack)
            || self
                .arguments
                .iter()
                .filter(|&&(start, size)| {
                    start < offset + 8 && offset < start.saturating_add_unsigned(size)
                })
                .all(|&(start, size)| start == offset && size == 8)
    }

    fn number_definitions(&mut self, ir: &FunctionIr) {
        for (block, stmts) in ir.code.blocks.iter().enumerate() {
            for (at, stmt) in stmts.stmts.iter().enumerate() {
                if let StmtKind::Assign { dest, value, .. } = &stmt.kind
                    && (dest.width >= 32 || truth(value))
                {
                    self.at.set((block, at));
                    let number = self.number(value);
                    self.numbers.insert(dest.index, number);
                }
            }
        }
    }

    /// The number of the low word of `expr`, the same for equal words.
    fn number(&self, mut expr: &Expr) -> u32 {
        while let Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } = expr
        {
            expr = match (lhs.as_ref(), rhs.as_ref()) {
                (_, Expr::Const(WORD, _)) => lhs,
                (Expr::Const(WORD, _), _) => rhs,
                _ => break,
            };
        }
        let word = match expr {
            Expr::Reg { index, width } => match self.numbers.get(index) {
                Some(number) if *width >= 32 || self.definitions[index].0 < 32 => return *number,
                _ => LowWord::Value(
                    Expr::reg(*index, if *width >= 32 { 64 } else { *width }),
                    None,
                ),
            },
            Expr::Const(..) => LowWord::Value(expr.clone().low(32), None),
            Expr::Bin { op, lhs, rhs, .. } if word_operation(*op) => {
                let (first, second) = (self.number(lhs), self.number(rhs));
                if commutative(*op) && second < first {
                    LowWord::Operation(*op, second, first)
                } else {
                    LowWord::Operation(*op, first, second)
                }
            }
            _ => LowWord::Value(
                expr.clone(),
                vlk_ir::ir::visit::reads_memory(expr).then(|| self.memory(expr)),
            ),
        };
        let mut known = self.known.borrow_mut();
        let next = known.len() as u32;
        *known.entry(word).or_insert(next)
    }

    /// Whether `a` and `b` have the same low word.
    fn same(&self, a: &Expr, b: &Expr) -> bool {
        self.number(a) == self.number(b)
    }
}

struct Search<'w> {
    words: &'w Words<'w>,
    steps: usize,
}

/// The 64-bit value a low word is the low word of, as the operations that
/// compute it; each word it starts from is a slot, filled once the high
/// word tells what that word's own high word is.
enum Tree {
    Op(BinOp, Box<Tree>, Box<Tree>),
    Shl(Box<Tree>, u64),
    Word(usize),
}

/// A word the high word must add, or subtract where `negative`.
struct Want {
    negative: bool,
    kind: Kind,
}

enum Kind {
    /// The carry out of `first + second` into the high word, or the borrow
    /// of `first - second`, whose low word is `result`.
    Carry {
        first: Expr,
        second: Expr,
        result: Expr,
        difference: bool,
    },
    /// The bits `shifted << amount` moves into the high word, with the
    /// high word of `shifted`, which is `inner`, shifted up.
    Shifted {
        shifted: Expr,
        amount: u64,
        inner: Vec<Want>,
    },
    /// The high word of the word in a slot, which may be none.
    High(usize),
}

impl Search<'_> {
    fn spent(&mut self) -> bool {
        self.steps += 1;
        self.steps > BUDGET
    }

    /// The words a word is the sum of, with their signs.
    fn terms(&mut self, expr: &Expr, negative: bool) -> Vec<Term> {
        if self.spent() {
            return vec![Term {
                negative,
                expr: expr.clone(),
            }];
        }
        match self.words.view(expr) {
            Expr::Bin {
                op: BinOp::Add,
                lhs,
                rhs,
                ..
            } => {
                let mut terms = self.terms(lhs, negative);
                terms.extend(self.terms(rhs, negative));
                terms
            }
            Expr::Bin {
                op: BinOp::Sub,
                lhs,
                rhs,
                ..
            } => {
                let mut terms = self.terms(lhs, negative);
                terms.extend(self.terms(rhs, !negative));
                terms
            }
            Expr::Const(0, _) => Vec::new(),
            _ => vec![Term {
                negative,
                expr: expr.clone(),
            }],
        }
    }

    /// `terms` with each word added inverted and each carry set where a
    /// subtraction does not borrow as the word subtracted and the borrow
    /// subtracted: `!b` is `-b - 1`, and `x >= y` is `1 - (x < y)`. None
    /// unless the ones cancel.
    fn borrowing(&mut self, terms: &[Term]) -> Option<Vec<Term>> {
        let words = self.words;
        let mut ones = 0;
        let mut subtracted = Vec::new();
        for term in terms {
            let one = if term.negative { -1 } else { 1 };
            match words.view(&term.expr) {
                Expr::Bin {
                    op: BinOp::Xor,
                    lhs,
                    rhs,
                    ..
                } if **rhs == Expr::number(WORD) => {
                    ones -= one;
                    subtracted.extend(self.terms(lhs, !term.negative));
                }
                Expr::Select(select)
                    if let Select {
                        cond: cond @ (Cond::Cs | Cond::Ls),
                        width,
                        lhs,
                        rhs,
                        then,
                        els,
                        ..
                    } = &**select
                        && (then, els) == (&Expr::number(1), &Expr::number(0)) =>
                {
                    ones += one;
                    subtracted.push(Term {
                        negative: !term.negative,
                        expr: Expr::select(
                            cond.invert(),
                            *width,
                            lhs.clone(),
                            rhs.clone(),
                            then.clone(),
                            els.clone(),
                        ),
                    });
                }
                _ => subtracted.push(term.clone()),
            }
        }
        (ones == 0 && subtracted != terms).then_some(subtracted)
    }

    /// The 64-bit value with the low word `low` and the high word the sum
    /// of `terms`, and whether it joins an operation rather than only
    /// extends a word.
    fn whole(&mut self, low: &Expr, terms: &[Term]) -> Option<(Expr, bool)> {
        let mut words = Vec::new();
        let mut wants = Vec::new();
        let tree = self.derive(low, false, &mut words, &mut wants)?;
        let mut highs = vec![None; words.len()];
        let mut used = vec![false; terms.len()];
        if !self.matched(&wants, terms, &mut used, &words, &mut highs) || used.contains(&false) {
            return None;
        }
        let joined = !matches!(tree, Tree::Word(_));
        Some((self.build(&tree, &words, &highs), joined))
    }

    /// The operations that compute `low`, the words they start from, and
    /// what each adds to the high word.
    fn derive(
        &mut self,
        low: &Expr,
        negative: bool,
        words: &mut Vec<Expr>,
        wants: &mut Vec<Want>,
    ) -> Option<Tree> {
        if self.spent() {
            return None;
        }
        match self.words.view(low) {
            Expr::Bin {
                op: op @ (BinOp::Add | BinOp::Sub),
                lhs,
                rhs,
                ..
            } => {
                let difference = *op == BinOp::Sub;
                let first = self.derive(lhs, negative, words, wants)?;
                let second = self.derive(rhs, negative != difference, words, wants)?;
                wants.push(Want {
                    negative: negative != difference,
                    kind: Kind::Carry {
                        first: lhs.as_ref().clone(),
                        second: rhs.as_ref().clone(),
                        result: low.clone(),
                        difference,
                    },
                });
                Some(Tree::Op(*op, Box::new(first), Box::new(second)))
            }
            Expr::Bin {
                op: BinOp::Shl,
                lhs,
                rhs,
                ..
            } if matches!(rhs.as_ref(), Expr::Const(1..=31, _)) => {
                let Expr::Const(amount, _) = rhs.as_ref() else {
                    return None;
                };
                let mut inner = Vec::new();
                let shifted = self.derive(lhs, false, words, &mut inner)?;
                wants.push(Want {
                    negative,
                    kind: Kind::Shifted {
                        shifted: lhs.as_ref().clone(),
                        amount: *amount,
                        inner,
                    },
                });
                Some(Tree::Shl(Box::new(shifted), *amount))
            }
            _ => {
                words.push(low.clone());
                wants.push(Want {
                    negative,
                    kind: Kind::High(words.len() - 1),
                });
                Some(Tree::Word(words.len() - 1))
            }
        }
    }

    /// Whether the unused `terms` hold every word `wants` needs, marking
    /// those it takes; a word's own high word may be absent, and the high
    /// words found fill `highs`.
    fn matched(
        &mut self,
        wants: &[Want],
        terms: &[Term],
        used: &mut [bool],
        words: &[Expr],
        highs: &mut [Option<Expr>],
    ) -> bool {
        // Carries and shifts first: a word's high word is only taken from
        // what they leave.
        for want in wants
            .iter()
            .filter(|want| !matches!(want.kind, Kind::High(_)))
        {
            if self.spent() {
                return false;
            }
            let found = match &want.kind {
                Kind::Carry {
                    first,
                    second,
                    result,
                    difference,
                } => terms.iter().enumerate().position(|(index, term)| {
                    !used[index]
                        && term.negative == want.negative
                        && self.carries(&term.expr, first, second, result, *difference)
                }),
                Kind::Shifted {
                    shifted,
                    amount,
                    inner,
                } => {
                    if !self.shifted(
                        want.negative,
                        shifted,
                        *amount,
                        inner,
                        terms,
                        used,
                        words,
                        highs,
                    ) {
                        return false;
                    }
                    continue;
                }
                Kind::High(_) => None,
            };
            let Some(found) = found else {
                return false;
            };
            used[found] = true;
        }
        for want in wants {
            let Kind::High(slot) = want.kind else {
                continue;
            };
            let found = terms.iter().enumerate().find_map(|(index, term)| {
                (!used[index] && term.negative == want.negative)
                    .then(|| {
                        self.high_of(&words[slot], &term.expr)
                            .map(|whole| (index, whole))
                    })
                    .flatten()
            });
            if let Some((index, whole)) = found {
                used[index] = true;
                highs[slot] = Some(whole);
            }
        }
        true
    }

    /// Whether `term` is 1 exactly when the sum of the words `first` and
    /// `second`, `result`, carries out of 32 bits, or for a difference when
    /// it borrows.
    fn carries(
        &self,
        term: &Expr,
        first: &Expr,
        second: &Expr,
        result: &Expr,
        difference: bool,
    ) -> bool {
        let Some(Select {
            cond,
            width,
            lhs,
            rhs,
            then,
            els,
            ..
        }) = self.words.view(term).as_select()
        else {
            return false;
        };
        // Words compare the same at any width that holds them.
        let word =
            |expr: &Expr| vlk_ir::ir::semantics::value_width_in(expr, &self.words.widths) <= 32;
        let width = u32::from(*width);
        if width < 32
            || (width > 32 && !(word(lhs) && word(rhs)))
            || (then, els) != (&Expr::number(1), &Expr::number(0))
        {
            return false;
        }
        // The term is whether `less < more`, unsigned.
        let (less, more) = match cond {
            Cond::Cc => (lhs, rhs),
            Cond::Hi => (rhs, lhs),
            _ => return false,
        };
        let part = |expr: &Expr| self.part(expr, first, second, result, difference);
        let parts = (part(less), part(more));
        if difference {
            // `a - b` borrows when `a < b`, and then exactly when the
            // difference exceeds `a`.
            matches!(
                parts,
                (Some(Part::First), Some(Part::Second | Part::Result))
            )
        } else {
            // `a + b` carries when the sum is below either operand, and
            // when `b` exceeds `~a`.
            matches!(
                parts,
                (Some(Part::Result), Some(Part::First | Part::Second))
                    | (Some(Part::NotFirst), Some(Part::Second))
                    | (Some(Part::NotSecond), Some(Part::First))
            )
        }
    }

    /// Which word of the sum or difference `result = first op second` the
    /// word `expr` is, including through the other two.
    fn part(
        &self,
        expr: &Expr,
        first: &Expr,
        second: &Expr,
        result: &Expr,
        difference: bool,
    ) -> Option<Part> {
        let words = self.words;
        let simple = |expr: &Expr| {
            if words.same(expr, result) {
                Some(Part::Result)
            } else if words.same(expr, first) {
                Some(Part::First)
            } else if words.same(expr, second) {
                Some(Part::Second)
            } else {
                None
            }
        };
        if let Some(part) = simple(expr) {
            return Some(part);
        }
        let Expr::Bin { op, lhs, rhs, .. } = words.view(expr) else {
            return None;
        };
        let pair = (simple(lhs), simple(rhs));
        match (op, difference) {
            (BinOp::Xor, _) => {
                let inverted = if words.view(rhs) == &Expr::number(WORD) {
                    pair.0
                } else if words.view(lhs) == &Expr::number(WORD) {
                    pair.1
                } else {
                    None
                };
                match inverted {
                    Some(Part::First) => Some(Part::NotFirst),
                    Some(Part::Second) => Some(Part::NotSecond),
                    _ => None,
                }
            }
            // The sum less one operand is the other.
            (BinOp::Sub, false) => match pair {
                (Some(Part::Result), Some(Part::Second)) => Some(Part::First),
                (Some(Part::Result), Some(Part::First)) => Some(Part::Second),
                _ => None,
            },
            // The difference plus what was subtracted is what it was
            // subtracted from, and that less the difference is the other.
            (BinOp::Add, true) => match pair {
                (Some(Part::Result), Some(Part::Second))
                | (Some(Part::Second), Some(Part::Result)) => Some(Part::First),
                _ => None,
            },
            (BinOp::Sub, true) => match pair {
                (Some(Part::First), Some(Part::Result)) => Some(Part::Second),
                _ => None,
            },
            _ => None,
        }
    }

    /// Takes the words `shifted << amount` adds to the high word: one term
    /// `high << amount | shifted >> (32 - amount)`, or the two parts as
    /// terms of their own, where `high` holds the words `inner` needs.
    #[expect(
        clippy::too_many_arguments,
        reason = "the search state the shifted words are matched against"
    )]
    fn shifted(
        &mut self,
        negative: bool,
        shifted: &Expr,
        amount: u64,
        inner: &[Want],
        terms: &[Term],
        used: &mut [bool],
        words: &[Expr],
        highs: &mut [Option<Expr>],
    ) -> bool {
        let words_of = self.words;
        let up = |expr: &Expr| match words_of.view(expr) {
            Expr::Bin {
                op: BinOp::Shl,
                lhs,
                rhs,
                ..
            } if **rhs == Expr::number(amount) => Some(lhs.as_ref().clone()),
            _ => None,
        };
        let down = |expr: &Expr| match words_of.view(expr) {
            Expr::Bin {
                op: BinOp::Shr,
                lhs,
                rhs,
                ..
            } => {
                **rhs == Expr::number(32 - amount)
                    && vlk_ir::ir::semantics::value_width_in(lhs, &words_of.widths) <= 32
                    && words_of.same(lhs, shifted)
            }
            _ => false,
        };
        let inner_matches = |search: &mut Self, high: &Expr, highs: &mut [Option<Expr>]| {
            let saved = highs.to_vec();
            let terms = search.terms(high, false);
            let mut inner_used = vec![false; terms.len()];
            let found = search.matched(inner, &terms, &mut inner_used, words, highs)
                && !inner_used.contains(&false);
            if !found {
                highs.clone_from_slice(&saved);
            }
            found
        };
        for index in 0..terms.len() {
            if used[index] || terms[index].negative != negative {
                continue;
            }
            if let Expr::Bin {
                op: BinOp::Or,
                lhs,
                rhs,
                ..
            } = words_of.view(&terms[index].expr)
            {
                let parts = [(lhs, rhs), (rhs, lhs)];
                for (high, out) in parts {
                    if down(out)
                        && let Some(high) = up(high)
                        && inner_matches(self, &high, highs)
                    {
                        used[index] = true;
                        return true;
                    }
                }
            }
        }
        let Some(out) = (0..terms.len()).find(|&index| {
            !used[index] && terms[index].negative == negative && down(&terms[index].expr)
        }) else {
            return false;
        };
        used[out] = true;
        for index in 0..terms.len() {
            if !used[index]
                && terms[index].negative == negative
                && let Some(high) = up(&terms[index].expr)
                && inner_matches(self, &high, highs)
            {
                used[index] = true;
                return true;
            }
        }
        // The shifted word has no high word of its own.
        inner_matches(self, &Expr::number(0), highs)
    }

    /// The 64-bit value whose low word is `low` and whose high word is
    /// `high`: the two words of one load, the 64-bit value the low word was
    /// cut from, or the low word extended with its sign.
    fn high_of(&self, low: &Expr, high: &Expr) -> Option<Expr> {
        let words = self.words;
        let (low_word, high_word) = (low, high);
        if let (Some(low), Some(high)) = (words.loaded(low), words.loaded(high))
            && let Some(whole) = words.layout.whole(address(low), address(high))
            && words.one_argument(whole)
        {
            let registers = [low_word, high_word].map(|word| words.loaded_into(word));
            if registers
                .iter()
                .flatten()
                .any(|value| words.kept.contains(value))
            {
                let word = |at: usize, addr: &Expr| {
                    registers[at].map_or_else(
                        || Expr::Load {
                            addr: Box::new(addr.clone()),
                            width: 4,
                            signed: false,
                        },
                        |value| Expr::reg(value, 32),
                    )
                };
                let high = Expr::bin(BinOp::Shl, word(1, high), Expr::number(32));
                return Some(Expr::bin(BinOp::Or, word(0, low), high));
            }
            return Some(Expr::Load {
                addr: Box::new(whole.clone()),
                width: 8,
                signed: false,
            });
        }
        let view = words.view(low);
        let whole = match view {
            Expr::Reg { index, width: 32 } => Expr::reg(*index, 64),
            _ => view.clone(),
        };
        match words.view(high) {
            Expr::Bin {
                op: BinOp::Shr,
                lhs,
                rhs,
                ..
            } if **rhs == Expr::number(32) && **lhs == whole => Some(whole),
            high if sign_word(high).is_some_and(|value| words.same(value, low)) => {
                Some(Expr::SignExtend {
                    value: Box::new(low.clone()),
                    width: 4,
                })
            }
            Expr::Const(word, _) => match view {
                Expr::Const(value, _) => Some(Expr::number(value & WORD | (word & WORD) << 32)),
                _ => None,
            },
            _ => None,
        }
    }

    /// The 64-bit value `tree` computes, each word extended with the high
    /// word found for it, or with zeros.
    fn build(&self, tree: &Tree, words: &[Expr], highs: &[Option<Expr>]) -> Expr {
        match tree {
            Tree::Op(op, first, second) => Expr::op(
                *op,
                64,
                self.build(first, words, highs),
                self.build(second, words, highs),
            ),
            Tree::Shl(shifted, amount) => Expr::bin(
                BinOp::Shl,
                self.build(shifted, words, highs),
                Expr::number(*amount),
            ),
            Tree::Word(slot) => highs[*slot].clone().unwrap_or_else(|| {
                let low = &words[*slot];
                match self.words.view(low) {
                    constant @ Expr::Const(..) => constant.clone().low(32),
                    _ if vlk_ir::ir::semantics::value_width_in(low, &self.words.widths) <= 32 => {
                        low.clone()
                    }
                    _ => Expr::bin(BinOp::And, low.clone(), Expr::number(WORD)),
                }
            }),
        }
    }
}

/// The word whose sign fills the word `high`.
fn sign_word(high: &Expr) -> Option<&Expr> {
    match high {
        Expr::Bin {
            op: BinOp::Sar,
            width: 64,
            lhs,
            rhs,
        } if matches!(rhs.as_ref(), Expr::Const(31 | 32, _)) => match lhs.as_ref() {
            Expr::SignExtend { value, width: 4 } => Some(value),
            _ => None,
        },
        _ => super::simplify::sign_copied(high, 32),
    }
}

fn truth(expr: &Expr) -> bool {
    expr.as_select().is_some_and(|select| {
        matches!(
            (&select.then, &select.els),
            (Expr::Const(0 | 1, _), Expr::Const(0 | 1, _))
        )
    })
}

/// Whether the low word of the operation's result depends only on the low
/// words of its operands.
fn word_operation(op: BinOp) -> bool {
    matches!(
        op,
        BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::And | BinOp::Or | BinOp::Xor
    )
}

fn commutative(op: BinOp) -> bool {
    matches!(
        op,
        BinOp::Add | BinOp::Mul | BinOp::And | BinOp::Or | BinOp::Xor
    )
}

#[cfg(test)]
mod tests;
