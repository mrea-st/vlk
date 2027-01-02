use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeSet;
use std::sync::{Arc, LazyLock, Mutex, OnceLock};
use std::time::Instant;
use vlk_arch::arch::RegisterIndex;

use serde::Serialize;

use crate::emulation::{ENTRY, Options, Repeated, library_of};
use crate::ir::{BinOp, Call, Cond, Expr, FunctionIr, Stmt, StmtKind};
use crate::program::Program;

use crate::types::CType;

/// A hash comparison that selects an address the function calls, stores or returns.
/// Names are candidates, not proof of the module present at runtime.
#[derive(Clone, Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ApiHash {
    #[serde(serialize_with = "crate::addr::serialize")]
    pub block: u64,
    /// Statement within the optimized block, not a machine address.
    pub statement: usize,
    /// What the caller does with the address; the statement is the indirect call where it
    /// calls it, and otherwise the call of the resolver.
    #[serde(rename = "use")]
    pub usage: Usage,
    /// Function returning the address.
    #[serde(serialize_with = "crate::addr::serialize")]
    pub resolver: u64,
    /// Function evaluated for each name, or the resolver when vlk emulates the lookup.
    #[serde(serialize_with = "crate::addr::serialize")]
    pub routine: u64,
    /// Compared constant, in hexadecimal.
    pub hash: String,
    /// Names found by evaluation; resolver emulation reports the export it returned.
    pub candidates: Vec<String>,
    /// Whether every name was compared: those of the bundled list, or those of the tables
    /// an emulated resolver walks, which stops at the first match.
    pub complete: bool,
}

/// What a caller does with an address it looked up, the most telling first.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "camelCase")]
pub enum Usage {
    Called,
    Stored,
    Returned,
}

struct Flow<'a> {
    assignments: FxHashMap<RegisterIndex, (&'a Expr, u8)>,
    calls: FxHashMap<RegisterIndex, (u64, &'a [Expr])>,
    /// What the frame slots written once hold, by their offset from the stack pointer.
    slots: FxHashMap<i64, (&'a Expr, u8)>,
    stack_pointer: RegisterIndex,
}

impl<'a> Flow<'a> {
    fn new(ir: &'a FunctionIr) -> Self {
        let mut flow = Self {
            assignments: FxHashMap::default(),
            calls: FxHashMap::default(),
            slots: FxHashMap::default(),
            stack_pointer: crate::arch::stack_pointer(ir.isa),
        };
        let mut stores: FxHashMap<i64, Vec<(&Expr, u8)>> = FxHashMap::default();
        for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
            match &stmt.kind {
                StmtKind::Assign { dest, value, .. } => {
                    flow.assignments.insert(dest.index, (value, dest.width));
                }
                StmtKind::Call(call)
                    if let Call {
                        target: Some(target),
                        args: Some(args),
                        outputs,
                        through: None,
                        ..
                    } = &**call =>
                {
                    for output in outputs {
                        if output.register == crate::arch::RETURN {
                            flow.calls.insert(output.dest.index, (*target, args));
                        }
                    }
                }
                StmtKind::Store {
                    addr, value, width, ..
                } => {
                    if let Some(slot) = flow.frame_slot(addr) {
                        stores.entry(slot).or_default().push((value, *width));
                    }
                }
                _ => {}
            }
        }
        flow.slots = stores
            .into_iter()
            .filter_map(|(slot, stored)| match stored.as_slice() {
                [once] => Some((slot, *once)),
                _ => None,
            })
            .collect();
        flow
    }

    fn frame_slot(&self, addr: &Expr) -> Option<i64> {
        vlk_ir::ir::frame::frame_slot(addr, 0, self.stack_pointer)
    }

    fn root<'e>(&'e self, mut value: &'e Expr) -> &'e Expr {
        for _ in 0..64 {
            match value {
                Expr::Reg { index, .. } => match self.assignments.get(index) {
                    Some((assigned, 64)) => value = assigned,
                    _ => return value,
                },
                _ => return value,
            }
        }
        value
    }

    fn call(&self, value: &Expr) -> Option<(u64, &'a [Expr])> {
        let Expr::Reg { index, .. } = self.root(value) else {
            return None;
        };
        self.calls.get(index).copied()
    }

    /// The direct call whose result `value` is, with every bit of an address kept.
    fn address_from_call(
        &self,
        value: &Expr,
        isa: crate::target::Isa,
    ) -> Option<(u64, &'a [Expr])> {
        let address = if crate::arch::pointer_bytes(isa) == 4 {
            u64::from(u32::MAX)
        } else {
            u64::MAX
        };
        let (value, mask) = self.comparison_source_and_mask(value);
        if mask & address != address {
            return None;
        }
        self.call(value)
    }

    /// What the function does with the addresses its direct calls return, by where the
    /// arguments of each call are.
    fn usages(&self, ir: &FunctionIr) -> FxHashMap<*const Expr, Usage> {
        let mut usages = FxHashMap::default();
        for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
            let (value, usage) = match &stmt.kind {
                StmtKind::Call(call)
                    if let Call {
                        target: None,
                        through: Some(through),
                        ..
                    } = &**call =>
                {
                    (through, Usage::Called)
                }
                StmtKind::Store { value, width, .. }
                    if usize::from(*width) == usize::from(crate::arch::pointer_bytes(ir.isa)) =>
                {
                    (value, Usage::Stored)
                }
                StmtKind::Ret { value, .. } => (value, Usage::Returned),
                _ => continue,
            };
            if let Some((_, arguments)) = self.address_from_call(value, ir.isa) {
                let known = usages.entry(arguments.as_ptr()).or_insert(usage);
                *known = usage.min(*known);
            }
        }
        usages
    }

    /// The value two operands of a comparison for equality come from, and the bits of it
    /// that are compared.
    fn comparison_source_and_mask<'e>(&'e self, mut value: &'e Expr) -> (&'e Expr, u64) {
        let mut mask = u64::MAX;
        for _ in 0..64 {
            match value {
                Expr::Reg { index, width } => {
                    if *width < 64 {
                        mask &= (1u64 << width) - 1;
                    }
                    match self.assignments.get(index) {
                        Some((assigned, written)) => {
                            if *written < 32 && *width > *written {
                                return (value, mask);
                            }
                            if *written < 64 {
                                mask &= (1u64 << written) - 1;
                            }
                            value = assigned;
                        }
                        None => return (value, mask),
                    }
                }
                Expr::Bin {
                    op: BinOp::And,
                    lhs,
                    rhs,
                    ..
                } => {
                    let Expr::Const(bits, _) = rhs.as_ref() else {
                        return (value, mask);
                    };
                    mask &= bits;
                    value = lhs;
                }
                Expr::SignExtend {
                    value: narrow,
                    width,
                } => {
                    mask &= low_bytes(*width);
                    value = narrow;
                }
                Expr::Load { addr, width, .. } => {
                    mask &= low_bytes(*width);
                    let stored = self
                        .frame_slot(addr)
                        .and_then(|slot| self.slots.get(&slot))
                        .filter(|(_, stored)| stored == width);
                    match stored {
                        Some((stored, _)) => value = stored,
                        None => return (value, mask),
                    }
                }
                _ => return (value, mask),
            }
        }
        (value, mask)
    }

    fn constant(&self, value: &Expr, remaining: &mut usize) -> Option<u64> {
        if *remaining == 0 {
            return None;
        }
        *remaining -= 1;
        if let Expr::SignExtend { value, width } = self.root(value) {
            let value = self.constant(value, remaining)?;
            let unused = 64 - 8 * u32::from((*width).clamp(1, 8));
            return Some((((value << unused) as i64) >> unused) as u64);
        }
        let (value, mask) = self.comparison_source_and_mask(value);
        match value {
            Expr::Const(value, _) => Some(*value & mask),
            Expr::Bin {
                op,
                width,
                lhs,
                rhs,
                ..
            } => {
                let lhs = self.constant(lhs, remaining)?;
                let rhs = self.constant(rhs, remaining)?;
                match Expr::op(*op, *width, Expr::number(lhs), Expr::number(rhs)) {
                    Expr::Const(value, _) => Some(value & mask),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn loaded(&self, value: &Expr, node_limit: usize) -> bool {
        let mut pending = vec![value];
        let mut visited = FxHashSet::default();
        for _ in 0..node_limit {
            let Some(value) = pending.pop() else {
                return false;
            };
            match value {
                Expr::Reg { index, .. } => {
                    if visited.insert(*index)
                        && let Some((assigned, _)) = self.assignments.get(index)
                    {
                        pending.push(assigned);
                    }
                }
                Expr::Load { .. } => return true,
                _ => pending.extend(crate::ir::visit::children(value)),
            }
        }
        false
    }
}

/// The functions so far whose results are used as addresses, with the prepared code of
/// those that may look them up by a hash: none where no loop compares anything with a
/// parameter.
#[derive(Default)]
pub(crate) struct Resolvers {
    code: Once<u64, Option<Arc<Prepared>>>,
    /// What each hash routine gives for every name.
    hashes: Once<HashCall, Arc<Hashes>>,
    /// The names of the addresses that resolvers return.
    found: Once<(u64, Vec<Option<u64>>), Found>,
}

/// Results worked out once for each key. Threads that ask for one at once wait for the first.
type Once<K, V> = Mutex<FxHashMap<K, Arc<OnceLock<V>>>>;

fn once<K: std::hash::Hash + Eq, V>(results: &Once<K, V>, key: K) -> Arc<OnceLock<V>> {
    let mut results = results.lock().expect("results lock");
    Arc::clone(results.entry(key).or_default())
}

/// The name of the address a resolver returned, none where that is null; nothing where the run
/// says nothing about names.
type Found = Option<Option<String>>;

impl Resolvers {
    fn get(&self, addr: u64) -> Option<Option<Arc<Prepared>>> {
        once(&self.code, addr).get().cloned()
    }

    /// Prepares the code of the function at `addr`, where it may look an address up by a
    /// hash.
    fn remember(&self, addr: u64, ir: FunctionIr) -> Option<Arc<Prepared>> {
        let known = once(&self.code, addr);
        known.get_or_init(|| resolver(addr, ir)).clone()
    }
}

/// The code of a function as analyzed before, where that is kept.
pub(crate) type Kept<'a> = &'a dyn Fn(u64) -> Option<FunctionIr>;

/// The hashed imports `ir` resolves, or an error when `deadline` passed
/// before the search finished: a search the deadline cut short would miss
/// candidates without saying so.
pub(crate) fn recover(
    program: &Program,
    resolvers: &Resolvers,
    kept: Kept<'_>,
    ir: &FunctionIr,
    deadline: Option<Instant>,
) -> crate::error::Result<Vec<ApiHash>> {
    let hashes = search(program, resolvers, kept, ir, deadline);
    // The deadline only moves closer, so if it has not passed now, it
    // stopped nothing during the search.
    crate::deadline::passed(deadline)?;
    Ok(hashes)
}

fn search(
    program: &Program,
    resolvers: &Resolvers,
    kept: Kept<'_>,
    ir: &FunctionIr,
    deadline: Option<Instant>,
) -> Vec<ApiHash> {
    let image = program.image();
    if image.go_code(ir.addr) {
        return Vec::new();
    }
    // Comparing the hashes of names takes a loop.
    let may_resolve =
        |target| repeats(program, target) && !matches!(resolvers.get(target), Some(None));
    let mut called = results_used_whole(ir);
    called.retain(|target| may_resolve(*target));
    if called.is_empty() {
        return Vec::new();
    }
    // Asked first where that takes less than preparing the caller.
    let unknown = (called.iter()).filter(|target| resolvers.get(**target).is_none());
    let sizes = unknown.map(|target| image.functions.get(target)?.size);
    if (sizes.sum::<Option<u64>>()).is_some_and(|size| size < ir.size)
        && !(called.iter()).any(|target| may_look_up(resolvers, kept, *target))
    {
        return Vec::new();
    }
    let Some(prepared) = prepare(ir.clone()) else {
        return Vec::new();
    };
    let flow = Flow::new(&prepared.ir);
    let usages = flow.usages(&prepared.ir);
    let mut search = Search {
        program,
        resolvers,
        kept,
        caller: ir,
        flow: &flow,
        deadline,
        raw_arguments: FxHashMap::default(),
        runs: FxHashMap::default(),
        results: Vec::new(),
    };
    for block in &prepared.ir.code.blocks {
        let Some(original) = ir
            .code
            .blocks
            .iter()
            .find(|original| original.start == block.start)
        else {
            continue;
        };
        let is_call = |stmt: &&Stmt| matches!(stmt.kind, StmtKind::Call(_));
        let positions = original
            .stmts
            .iter()
            .enumerate()
            .filter(|(_, stmt)| is_call(stmt))
            .map(|(position, _)| position);
        for (stmt, statement) in block.stmts.iter().filter(is_call).zip(positions) {
            let (resolver, arguments, usage) = match &stmt.kind {
                StmtKind::Call(call)
                    if let Call {
                        target: None,
                        through: Some(through),
                        ..
                    } = &**call =>
                {
                    let Some((resolver, arguments)) = flow.address_from_call(through, ir.isa)
                    else {
                        continue;
                    };
                    (resolver, arguments, Usage::Called)
                }
                StmtKind::Call(call)
                    if let Call {
                        target: Some(target),
                        args: Some(args),
                        ..
                    } = &**call =>
                {
                    match usages.get(&args.as_ptr()) {
                        Some(usage) if *usage != Usage::Called => {
                            (*target, args.as_slice(), *usage)
                        }
                        _ => continue,
                    }
                }
                _ => continue,
            };
            if crate::deadline::passed(deadline).is_err() {
                return search.results;
            }
            search.resolve(&LookupCall {
                resolver,
                arguments,
                block: block.start,
                statement,
                usage,
            });
        }
    }
    search.results
}

/// The functions `ir` calls directly with arguments whose results it may use as addresses:
/// it calls, stores or returns what may be all bits of one.
fn results_used_whole(ir: &FunctionIr) -> FxHashSet<u64> {
    let statements = || ir.code.blocks.iter().flat_map(|block| &block.stmts);
    let mut results: Vec<(RegisterIndex, u64)> = Vec::new();
    for call in statements().filter_map(Stmt::call) {
        if let (Some(target), Some(args)) = (call.target, &call.args)
            && !args.is_empty()
        {
            let returned = call.outputs.iter();
            let returned = returned.filter(|output| output.register == crate::arch::RETURN);
            results.extend(returned.map(|output| (output.dest.index, target)));
        }
    }
    if results.is_empty() {
        return FxHashSet::default();
    }
    let bits = crate::arch::pointer_bits(ir.isa);
    let mut used: FxHashSet<RegisterIndex> = FxHashSet::default();
    for stmt in statements() {
        let value = match &stmt.kind {
            StmtKind::Store { value, .. } | StmtKind::Ret { value, .. } => Some(value),
            StmtKind::Call(call) => call.through.as_ref(),
            _ => None,
        };
        if let Some(value) = value {
            for_each_whole(value, bits, &mut |register| {
                used.insert(register);
            });
        }
    }
    // And what those registers are given.
    let mut changed = true;
    while changed {
        changed = false;
        for block in ir.code.blocks.iter().rev() {
            for stmt in block.stmts.iter().rev() {
                if let StmtKind::Assign { dest, value } = &stmt.kind
                    && used.contains(&dest.index)
                {
                    for_each_whole(value, bits, &mut |register| {
                        changed |= used.insert(register);
                    });
                }
                for (output, source) in stmt.preserved_output_sources() {
                    if used.contains(&stmt.call_outputs()[output].dest.index) {
                        changed |= used.insert(source);
                    }
                }
            }
        }
    }
    results.retain(|(register, _)| used.contains(register));
    results.into_iter().map(|(_, target)| target).collect()
}

/// Visits the registers of which `value` may hold all of `bits` bits or more.
fn for_each_whole(value: &Expr, bits: u8, visit: &mut impl FnMut(RegisterIndex)) {
    match value {
        Expr::Reg { index, width } if *width >= bits => visit(*index),
        // What is loaded from an address is not that address.
        Expr::Load { .. } => {}
        _ => {
            for child in crate::ir::visit::children(value) {
                for_each_whole(child, bits, visit);
            }
        }
    }
}

/// The bits of a value of `width` bytes.
fn low_bytes(width: u8) -> u64 {
    u64::MAX >> (64 - 8 * u32::from(width.clamp(1, 8)))
}

/// A resolver ready to be run.
struct Lookup<'a> {
    run: Repeated<'a>,
    /// Where the library is that stands for one not known, how far behind that its entry points
    /// begin, and its functions.
    library: Option<(u64, u64, Vec<String>)>,
}

struct Search<'a> {
    program: &'a Program,
    resolvers: &'a Resolvers,
    kept: Kept<'a>,
    caller: &'a FunctionIr,
    flow: &'a Flow<'a>,
    deadline: Option<Instant>,
    /// What the only call of each resolver passes it, as the code tells before it is optimized.
    raw_arguments: FxHashMap<u64, Option<Vec<Option<u64>>>>,
    runs: FxHashMap<u64, Option<Lookup<'a>>>,
    results: Vec<ApiHash>,
}

/// Whether the function at `addr` may look an address up by a hash, as far as its code is
/// known.
fn may_look_up(resolvers: &Resolvers, kept: Kept<'_>, addr: u64) -> bool {
    match resolvers.get(addr) {
        Some(known) => known.is_some(),
        None => kept(addr).is_none_or(|ir| resolvers.remember(addr, ir).is_some()),
    }
}

/// The prepared code of the function at `addr`, where it may look an address up by a hash.
fn resolver(addr: u64, ir: FunctionIr) -> Option<Arc<Prepared>> {
    let prepared = prepare(ir)?;
    let flow = Flow::new(&prepared.ir);
    let resolver = Resolver {
        addr,
        prepared: &prepared,
        flow: &flow,
    };
    let looks_up = !comparisons(&resolver).is_empty();
    drop(flow);
    looks_up.then(|| Arc::new(prepared))
}

/// A direct call whose result is used as an address, and where that use is reported.
struct LookupCall<'a> {
    resolver: u64,
    arguments: &'a [Expr],
    block: u64,
    statement: usize,
    usage: Usage,
}

/// The function a call asks for an address.
struct Resolver<'a> {
    addr: u64,
    prepared: &'a Prepared,
    flow: &'a Flow<'a>,
}

/// A comparison of a hash with what the caller passed.
struct Comparison<'a> {
    hashed: &'a Expr,
    /// The parameter holding the hash to find.
    parameter: usize,
    mask: u64,
}

/// The comparisons for equality in the loops of `resolver` of something with a parameter.
fn comparisons<'a>(resolver: &Resolver<'a>) -> Vec<Comparison<'a>> {
    let Resolver { prepared, flow, .. } = *resolver;
    let ir = &prepared.ir;
    let cfg = crate::ir::cfg::Cfg::normal(&ir.code.blocks);
    let repeated = std::iter::zip(&ir.code.blocks, cfg.loops())
        .filter(|(_, header)| header.is_some())
        .flat_map(|(block, _)| &block.stmts);
    let mut found = Vec::new();
    for stmt in repeated {
        let StmtKind::Brif {
            cond: Cond::Eq | Cond::Ne,
            lhs,
            rhs,
            ..
        } = &stmt.kind
        else {
            continue;
        };
        for (hashed, wanted) in [(lhs, rhs), (rhs, lhs)] {
            let (hashed, hashed_mask) = flow.comparison_source_and_mask(hashed);
            let (wanted, wanted_mask) = flow.comparison_source_and_mask(wanted);
            let Some(parameter) =
                parameter_position(wanted, resolver).filter(|_| !matches!(hashed, Expr::Const(..)))
            else {
                continue;
            };
            let declared = ir
                .declaration
                .params
                .get(parameter)
                .and_then(|param| param.ty.integer())
                .map_or(u64::MAX, |(bits, _)| u64::MAX >> (64 - bits.clamp(1, 64)));
            let mask = hashed_mask & wanted_mask & declared;
            if mask != 0 {
                found.push(Comparison {
                    hashed,
                    parameter,
                    mask,
                });
            }
        }
    }
    found
}

impl Search<'_> {
    fn resolve(&mut self, call: &LookupCall<'_>) {
        let Some(prepared) = self.resolver(call.resolver) else {
            return;
        };
        let flow = Flow::new(&prepared.ir);
        let resolver = Resolver {
            addr: call.resolver,
            prepared: &prepared,
            flow: &flow,
        };
        for comparison in comparisons(&resolver) {
            let found = match flow.call(comparison.hashed) {
                Some((routine, arguments)) => {
                    self.hashed_by(call, &resolver, &comparison, routine, arguments)
                }
                None => self.emulated(call, &resolver, &comparison),
            };
            self.results.extend(found);
        }
    }

    /// The prepared code of the function at `addr`, where it may look an address up by a hash.
    fn resolver(&self, addr: u64) -> Option<Arc<Prepared>> {
        if let Some(known) = self.resolvers.get(addr) {
            return known;
        }
        let function = self.program.image().functions.get(&addr)?;
        if !repeats(self.program, addr) {
            return None;
        }
        let analyzed = || {
            let analysis = crate::analysis::analyze(self.program, function, self.deadline);
            Some(analysis.ok()?.ir)
        };
        self.resolvers
            .remember(addr, (self.kept)(addr).or_else(analyzed)?)
    }

    /// The names whose hashes, as `routine` computes them, are the one looked for.
    fn hashed_by(
        &mut self,
        call: &LookupCall<'_>,
        resolver: &Resolver<'_>,
        comparison: &Comparison<'_>,
        routine: u64,
        routine_arguments: &[Expr],
    ) -> Option<ApiHash> {
        let passed = |position: usize| {
            let argument = call.arguments.get(position)?;
            self.flow.constant(argument, &mut 128)
        };
        let hash = passed(comparison.parameter)? & comparison.mask;
        let mut name = None;
        let mut arguments = Vec::with_capacity(routine_arguments.len());
        for (position, argument) in routine_arguments.iter().enumerate() {
            if resolver.flow.loaded(argument, 32) {
                if name.replace(position).is_some() {
                    return None;
                }
                arguments.push(0);
                continue;
            }
            let value = resolver
                .flow
                .constant(argument, &mut 128)
                .or_else(|| passed(parameter_position(argument, resolver)?))?;
            arguments.push(value);
        }
        let key = HashCall {
            routine,
            arguments,
            name: name?,
            wide: wide_routine(self.program, routine, self.deadline),
        };
        let known = once(&self.resolvers.hashes, key.clone());
        let hashes = known.get_or_init(|| Arc::new(key.hashes(self.program)));
        let named = (hashes.values.iter()).filter(|(value, _)| value & comparison.mask == hash);
        Some(ApiHash {
            block: call.block,
            statement: call.statement,
            usage: call.usage,
            resolver: call.resolver,
            routine,
            hash: crate::addr::format(hash),
            candidates: named.map(|(_, name)| (*name).to_owned()).collect(),
            complete: hashes.complete,
        })
    }

    /// The name of the address the resolver returns, for one that hashes names itself.
    fn emulated(
        &mut self,
        call: &LookupCall<'_>,
        resolver: &Resolver<'_>,
        comparison: &Comparison<'_>,
    ) -> Option<ApiHash> {
        if !has_load(&resolver.prepared.ir) {
            return None;
        }
        let constant = constant_call_arguments(call.arguments, &resolver.prepared.ir, self.flow);
        let arguments = Some(constant)
            .filter(|values| matches!(values.get(comparison.parameter), Some(Some(_))))
            .or_else(|| {
                let raw = || {
                    raw_call_arguments(
                        self.program,
                        self.caller,
                        resolver.addr,
                        &resolver.prepared.ir,
                        self.deadline,
                    )
                };
                let known = self.raw_arguments.entry(resolver.addr);
                known.or_insert_with(raw).clone()
            })?;
        let hash = (*arguments.get(comparison.parameter)?)?;
        let known = once(&self.resolvers.found, (resolver.addr, arguments.clone()));
        let found = known
            .get_or_init(|| {
                let run = self.runs.entry(resolver.addr);
                let lookup = run.or_insert_with(|| Lookup::new(self.program, resolver));
                lookup.as_mut()?.find(self.program, &arguments)
            })
            .clone()?;
        // A key stored beside each entry is no hash of a name; a search for one that
        // finds nothing says nothing about names.
        let stored_key = matches!(comparison.hashed, Expr::Load { addr, .. }
            if resolver.flow.frame_slot(addr).is_none());
        if found.is_none() && stored_key {
            return None;
        }
        Some(ApiHash {
            block: call.block,
            statement: call.statement,
            usage: call.usage,
            resolver: call.resolver,
            routine: resolver.addr,
            hash: crate::addr::format(hash & comparison.mask),
            complete: found.is_none(),
            candidates: found.into_iter().collect(),
        })
    }
}

/// Whether the code of the function at `addr` repeats, read from its lifted blocks
/// alone, or its size is not known.
fn repeats(program: &Program, addr: u64) -> bool {
    let Some(function) = program.image().functions.get(&addr) else {
        return false;
    };
    let Some(size) = function.size else {
        return true;
    };
    crate::analysis::lifts::repeats(program, addr, size)
}

fn parameter_position(value: &Expr, resolver: &Resolver<'_>) -> Option<usize> {
    let Resolver { prepared, flow, .. } = resolver;
    let declaration = &prepared.ir.declaration;
    match flow.root(value) {
        Expr::Reg { index, .. } => declaration.params.iter().position(|param| {
            param.index == *index || prepared.entry.get(&param.index) == Some(index)
        }),
        Expr::Load { addr, .. } => {
            let offset = flow.frame_slot(addr);
            declaration
                .stack_params
                .iter()
                .find(|param| Some(param.offset) == offset)
                .map(|param| param.position)
        }
        _ => None,
    }
}

/// The values of the arguments, none for one that is not constant.
fn constant_call_arguments(
    arguments: &[Expr],
    callee: &FunctionIr,
    caller: &Flow<'_>,
) -> Vec<Option<u64>> {
    let count = arguments.len().max(callee.declaration.params.len());
    let value = |position| caller.constant(arguments.get(position)?, &mut 128);
    (0..count).map(value).collect()
}

fn raw_call_arguments(
    program: &Program,
    caller: &FunctionIr,
    target: u64,
    callee: &FunctionIr,
    deadline: Option<Instant>,
) -> Option<Vec<Option<u64>>> {
    let image = program.image();
    if crate::deadline::passed(deadline).is_err() {
        return None;
    }
    let function = image.functions.get(&caller.addr)?;
    let stack_count = callee
        .declaration
        .stack_params
        .iter()
        .filter_map(|parameter| parameter.position.checked_add(1))
        .max()
        .unwrap_or(callee.declaration.params.len())
        .saturating_sub(callee.declaration.params.len());
    let summaries = |called| {
        if called == target {
            let summary = crate::analysis::summary(program, called);
            crate::program::Summary {
                arguments: summary.arguments.map(|known| {
                    let convention = callee.declaration.convention;
                    let floats: Vec<RegisterIndex> = known
                        .registers()
                        .filter(|register| convention.float_arguments().contains(register))
                        .collect();
                    let count = callee
                        .declaration
                        .params
                        .len()
                        .min(convention.arguments().len());
                    let all = crate::program::Arguments::leading(convention, count, stack_count);
                    std::sync::Arc::new(crate::program::Arguments {
                        source: known.source,
                        read: known.read,
                        further: known.further,
                        ..all.with_floats(&floats)
                    })
                }),
                ..summary
            }
        } else {
            crate::analysis::summary(program, called)
        }
    };
    let blocks = crate::analysis::lifts::lift_with(
        program,
        caller.addr,
        function.size.unwrap_or(caller.size),
        &FxHashSet::default(),
        &summaries,
    )
    .ok()?;
    let mut found = None;
    for block in &blocks {
        for (position, stmt) in block.stmts.iter().enumerate() {
            let Some(Call {
                target: Some(called),
                args: Some(arguments),
                ..
            }) = stmt.call()
            else {
                continue;
            };
            if *called != target {
                continue;
            }
            if found.is_some() {
                return None;
            }
            let mut assignments = FxHashMap::default();
            let mut stores: FxHashMap<i64, (u8, Option<u64>)> = FxHashMap::default();
            let sp = crate::arch::stack_pointer(caller.isa);
            for earlier in &block.stmts[..position] {
                match &earlier.kind {
                    StmtKind::Assign { dest, value, .. } => {
                        assignments.insert(dest.index, (value, dest.width));
                    }
                    StmtKind::Store {
                        addr, value, width, ..
                    } => {
                        if let Some(offset) = vlk_ir::ir::frame::frame_slot(addr, 0, sp) {
                            let flow = Flow {
                                assignments: assignments.clone(),
                                calls: FxHashMap::default(),
                                slots: FxHashMap::default(),
                                stack_pointer: sp,
                            };
                            let constant = flow.constant(value, &mut 128);
                            stores.insert(offset, (*width, constant));
                        }
                    }
                    _ => {}
                }
            }
            let flow = Flow {
                assignments,
                calls: FxHashMap::default(),
                slots: FxHashMap::default(),
                stack_pointer: sp,
            };
            let mut values = Vec::with_capacity(arguments.len());
            for (argument_index, argument) in arguments.iter().enumerate() {
                let value = match argument {
                    Expr::Load { addr, .. } => {
                        let offset = vlk_ir::ir::frame::frame_slot(addr, 0, sp);
                        offset.and_then(|offset| {
                            constant_stack_argument(offset, argument_index, callee, &stores)
                        })
                    }
                    _ => flow.constant(argument, &mut 128),
                };
                values.push(value);
            }
            found = Some(values);
        }
    }
    found
}

fn constant_stack_argument(
    offset: i64,
    position: usize,
    callee: &FunctionIr,
    stores: &FxHashMap<i64, (u8, Option<u64>)>,
) -> Option<u64> {
    let parameter = callee
        .declaration
        .stack_params
        .iter()
        .find(|parameter| parameter.position == position)?;
    let bytes = u8::try_from(parameter.size).ok()?;
    if !matches!(bytes, 1 | 2 | 4 | 8) {
        return None;
    }
    let Some((stored_bytes, Some(value))) = stores.get(&offset).copied() else {
        return None;
    };
    if stored_bytes < bytes {
        return None;
    }
    let bits = u32::from(bytes) * 8;
    let mask = if bits == 64 {
        u64::MAX
    } else {
        (1u64 << bits) - 1
    };
    let value = value & mask;
    let signed = matches!(&parameter.ty, CType::Int { signed: true, .. });
    if signed && bits < 64 && value & (1u64 << (bits - 1)) != 0 {
        return Some(value | !mask);
    }
    Some(value)
}

fn has_load(ir: &FunctionIr) -> bool {
    ir.code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .flat_map(|stmt| stmt.operands())
        .any(crate::ir::visit::reads_memory)
}

fn wide_routine(program: &Program, routine: u64, deadline: Option<Instant>) -> bool {
    let image = program.image();
    let Some(function) = image.functions.get(&routine) else {
        return false;
    };
    let Ok(analysis) = crate::analysis::analyze(program, function, deadline) else {
        return false;
    };
    analysis
        .ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| {
            stmt.operands().into_iter().any(|operand| {
                crate::ir::visit::loads(operand)
                    .iter()
                    .any(|(_, width)| *width == 2)
            })
        })
}

/// The code of a function in SSA form, with what its frame keeps read from where it was set.
pub(crate) struct Prepared {
    ir: FunctionIr,
    /// The value each register has on entry.
    entry: FxHashMap<RegisterIndex, RegisterIndex>,
}

fn prepare(mut ir: FunctionIr) -> Option<Prepared> {
    crate::passes::frame::drop_dead_frame_stores(&mut ir);
    crate::passes::memory::promote_frame_slots(&mut ir);
    crate::passes::memory::forward_stored_values(&mut ir);
    let mut ssa = crate::ssa::own(ir)?;
    let sp = crate::arch::stack_pointer(ssa.ir.isa);
    if let Some(entry) = ssa.entry.get(&sp).copied() {
        let values = [(entry, Expr::reg(sp, 64))];
        for block in &mut ssa.ir.code.blocks {
            for stmt in &mut block.stmts {
                crate::ir::visit::replace_reads(stmt, &values);
            }
        }
    }
    let mut inputs = Vec::new();
    for param in &ssa.ir.declaration.params {
        if let Some(entry) = ssa.entry.get(&param.index).copied() {
            inputs.push(Stmt::assign(
                crate::ir::RegRef {
                    index: entry,
                    width: 64,
                },
                Expr::reg(param.index, 64),
            ));
        }
    }
    if let Some(block) = ssa.ir.code.blocks.first_mut() {
        inputs.append(&mut block.stmts);
        block.stmts = inputs;
    }
    crate::passes::memory::forward_stored_values(&mut ssa.ir);
    Some(Prepared {
        ir: ssa.ir,
        entry: ssa.entry,
    })
}

/// The steps of a resolver that walks a library, where one not known can have all functions.
const WALK_STEPS: usize = 50_000_000;

/// The steps of any other resolver.
const LOOKUP_STEPS: usize = 2_000_000;

impl<'a> Lookup<'a> {
    fn new(program: &'a Program, resolver: &Resolver<'_>) -> Option<Self> {
        static OPTIONS: LazyLock<Options> = LazyLock::new(|| Options {
            all_libraries: true,
            ..Options::default()
        });
        let image = program.image();
        let mut run = Repeated::new(program, resolver.addr, &OPTIONS, None).ok()?;
        let library = walks_library(&resolver.prepared.ir).then(|| {
            let names = crate::prototypes::exports::known_functions(image);
            let names: BTreeSet<String> = names.into_iter().map(str::to_owned).collect();
            let (bytes, entries) =
                library_of(&names, crate::arch::pointer_bytes(image.isa)).ok()?;
            let address = run.room();
            run.write(address, &bytes);
            Some((address, entries, names.into_iter().collect()))
        });
        Some(Self {
            run,
            library: library.flatten(),
        })
    }

    /// The name of the address the resolver returns for `arguments`: one not known is taken to
    /// be a library.
    fn find(&mut self, program: &Program, arguments: &[Option<u64>]) -> Found {
        let library = self.library.as_ref();
        let unknown = library.map(|(address, ..)| *address);
        let arguments: Vec<u64> = (arguments.iter())
            .map(|argument| argument.or(unknown))
            .collect::<Option<_>>()?;
        let limit = if unknown.is_some() {
            WALK_STEPS
        } else {
            LOOKUP_STEPS
        };
        let (Some(address), _) = self.run.run(&arguments, limit) else {
            return None;
        };
        if address == 0 {
            return Some(None);
        }
        let stands_for = || {
            let (library, entries, names) = library?;
            let place = address.checked_sub(library + entries)? / ENTRY;
            names.get(usize::try_from(place).ok()?).cloned()
        };
        let name = (self.run.export(address).map(str::to_owned))
            .or_else(stands_for)
            .or_else(|| program.image().functions.get(&address)?.name.clone());
        name.map(Some)
    }
}

/// Whether a function computes the place from which a library of Windows tells where its headers
/// are.
fn walks_library(ir: &FunctionIr) -> bool {
    fn contains(value: &Expr) -> bool {
        matches!(value, Expr::Bin { op: BinOp::Add, rhs, .. } if matches!(**rhs, Expr::Const(0x3c, _)))
            || crate::ir::visit::children(value).into_iter().any(contains)
    }
    (ir.code.blocks.iter().flat_map(|block| &block.stmts))
        .flat_map(Stmt::operands)
        .any(contains)
}

/// A call of a hash routine with the address of a name.
#[derive(Clone, PartialEq, Eq, Hash)]
struct HashCall {
    routine: u64,
    arguments: Vec<u64>,
    /// The argument that points to the name.
    name: usize,
    /// Whether the routine reads 16-bit characters.
    wide: bool,
}

struct Hashes {
    values: Vec<(u64, &'static str)>,
    /// Whether the routine gave a value for every name.
    complete: bool,
}

/// The steps one name may take.
const NAME_STEPS: usize = 10_000;

/// The steps all names may take.
const NAMES_STEPS: usize = 200_000_000;

/// A routine that fails for that many names before it gave a value hashes none.
const FAILURES: usize = 8;

impl HashCall {
    fn hashes(mut self, program: &Program) -> Hashes {
        static OPTIONS: LazyLock<Options> = LazyLock::new(Options::default);
        let mut hashes = Hashes {
            values: Vec::new(),
            complete: false,
        };
        let Ok(mut run) = Repeated::new(program, self.routine, &OPTIONS, None) else {
            return hashes;
        };
        let address = run.room();
        self.arguments[self.name] = address;
        let names = crate::prototypes::exports::known_functions(program.image());
        let mut budget = NAMES_STEPS;
        let mut failed = 0;
        for name in names {
            let mut bytes: Vec<u8> = if self.wide {
                name.encode_utf16().flat_map(u16::to_le_bytes).collect()
            } else {
                name.as_bytes().to_vec()
            };
            bytes.extend([0, 0]);
            run.write(address, &bytes);
            let (value, steps) = run.run(&self.arguments, budget.min(NAME_STEPS));
            budget -= steps;
            match value {
                Some(value) => hashes.values.push((value, name)),
                None => failed += 1,
            }
            if budget == 0 || failed == FAILURES && hashes.values.is_empty() {
                return hashes;
            }
        }
        hashes.complete = failed == 0;
        hashes
    }
}

/// The instruction whose call `hash` resolves, with the names it may stand for.
pub(crate) fn comment(hash: &ApiHash, ir: &FunctionIr) -> Option<(u64, String)> {
    if hash.candidates.is_empty() {
        return None;
    }
    let at = ir
        .code
        .blocks
        .iter()
        .find(|block| block.start == hash.block)
        .and_then(|block| block.stmts.get(hash.statement))
        .and_then(|stmt| stmt.at)
        .unwrap_or(hash.block);
    let text = format!(
        "API hash {} at block 0x{:x}, statement {}: candidates {}{}",
        hash.hash,
        hash.block,
        hash.statement,
        hash.candidates.join(", "),
        if hash.complete {
            ""
        } else {
            " (incomplete search)"
        },
    );
    Some((at, text))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn constant_arguments_keep_read_widths_and_masks() {
        let value = Expr::number(0x1234_5678_9abc_def0);
        let flow = Flow {
            assignments: FxHashMap::from_iter([(1, (&value, 64))]),
            calls: FxHashMap::default(),
            slots: FxHashMap::default(),
            stack_pointer: crate::arch::stack_pointer(crate::target::Isa::X86_64),
        };
        for (width, expected) in [
            (8, 0xf0),
            (16, 0xdef0),
            (32, 0x9abc_def0),
            (64, 0x1234_5678_9abc_def0),
        ] {
            assert_eq!(
                flow.constant(&Expr::reg(1, width), &mut 128),
                Some(expected)
            );
        }
        let masked = Expr::bin(BinOp::And, Expr::reg(1, 64), Expr::number(0xff));
        assert_eq!(flow.constant(&masked, &mut 128), Some(0xf0));
        assert_eq!(flow.constant(&masked, &mut 0), None);
        let flow = Flow {
            assignments: FxHashMap::from_iter([(1, (&value, 32))]),
            calls: FxHashMap::default(),
            slots: FxHashMap::default(),
            stack_pointer: crate::arch::stack_pointer(crate::target::Isa::X86_64),
        };
        assert_eq!(
            flow.constant(&Expr::reg(1, 64), &mut 128),
            Some(0x9abc_def0)
        );
        let flow = Flow {
            assignments: FxHashMap::from_iter([(1, (&value, 16))]),
            calls: FxHashMap::default(),
            slots: FxHashMap::default(),
            stack_pointer: crate::arch::stack_pointer(crate::target::Isa::X86_64),
        };
        assert_eq!(flow.constant(&Expr::reg(1, 64), &mut 128), None);
        assert_eq!(flow.constant(&Expr::reg(1, 16), &mut 128), Some(0xdef0));
    }

    #[test]
    fn cyclic_assignments_do_not_produce_a_constant_or_load() {
        let value = Expr::reg(1, 64);
        let flow = Flow {
            assignments: FxHashMap::from_iter([(1, (&value, 64))]),
            calls: FxHashMap::default(),
            slots: FxHashMap::default(),
            stack_pointer: crate::arch::stack_pointer(crate::target::Isa::X86_64),
        };
        assert_eq!(flow.constant(&value, &mut 128), None);
        assert!(!flow.loaded(&value, 128));
    }

    #[test]
    fn stack_arguments_accept_narrow_constant_stores() {
        let mut callee = FunctionIr::single_block(crate::target::Isa::X86_64, Vec::new());
        callee
            .declaration
            .stack_params
            .push(crate::types::StackParam {
                offset: 8,
                size: 4,
                name: "a6".to_owned(),
                ty: CType::U32,
                position: 6,
            });
        let stores = FxHashMap::from_iter([(0, (4, Some(0x7c9c_7b11)))]);
        assert_eq!(
            constant_stack_argument(0, 6, &callee, &stores),
            Some(0x7c9c_7b11)
        );

        callee.declaration.stack_params[0].ty = CType::I32;
        let stores = FxHashMap::from_iter([(0, (4, Some(0x8000_0000)))]);
        assert_eq!(
            constant_stack_argument(0, 6, &callee, &stores),
            Some(0xffff_ffff_8000_0000)
        );

        let stores = FxHashMap::from_iter([(0, (2, Some(0x7b11)))]);
        assert_eq!(constant_stack_argument(0, 6, &callee, &stores), None);
    }
}
