//! What a function takes and returns, from sources outside the analysis
//! whose output the oracle checks: its declaration in debug information, a
//! library's prototype or a mangled name, and where there is none, what its
//! machine code is seen to read and what its callers are seen to use.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Mutex;
use vlk_arch::arch::RegisterIndex;

use vlk::eval::{self, Data, Outcome, trials};
use vlk::ir::{Call, Expr, FunctionIr, Stmt, StmtKind};
use vlk::types::{AbiLocation, CType, Convention};
use vlk_arch::arch::DataModel;
use vlk_base::target::Isa;

use super::{Kind, mangled_widths, mask, result_place, stack_word};

/// How many of the trials the observed interface of a function is taken
/// from.
const OBSERVED: usize = 6;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Returned {
    Nothing,
    Scalar(Kind),
    /// A structure or a type the oracle does not read.
    Other,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Declaration {
    /// The scalars it takes, none where they are not known or one is a
    /// structure.
    pub params: Option<Vec<Kind>>,
    pub variadic: bool,
    pub ret: Option<Returned>,
}

fn returned(ty: &CType, model: DataModel) -> Returned {
    if *ty == CType::Void {
        return Returned::Nothing;
    }
    Kind::of(ty, model).map_or(Returned::Other, Returned::Scalar)
}

impl Declaration {
    pub fn of_prototype(prototype: &vlk::prototypes::Prototype, model: DataModel) -> Self {
        let mut integers = prototype.integer_params();
        Self {
            params: prototype
                .params
                .iter()
                .map(|ty| {
                    if ty.is_sse_float() {
                        Kind::of(ty, model)
                    } else {
                        Kind::of(integers.next()?, model)
                    }
                })
                .collect(),
            variadic: prototype.variadic,
            ret: Some(returned(&prototype.ret, model)),
        }
    }

    /// What the debug information, or else the mangled name, of the
    /// function at `address` says.
    pub fn of_function(image: &vlk::loader::Image, address: u64, name: &str) -> Self {
        let model = DataModel::of(image.isa, image.format);
        if let Some(types) = vlk::loader::dwarf::function_types(image, address) {
            let aggregates = types.param_aggregate_sizes.iter().any(Option::is_some);
            let ret = if types.ret_aggregate_size.is_some() {
                Some(Returned::Other)
            } else {
                types.ret.as_ref().map(|ty| returned(ty, model))
            };
            return Self {
                params: types
                    .params
                    .iter()
                    .map(|(_, ty)| Kind::of(ty.as_ref()?, model))
                    .collect::<Option<_>>()
                    // The address of a structure it returns may come first.
                    .filter(|_| !aggregates && ret != Some(Returned::Other)),
                variadic: types.variadic,
                ret,
            };
        }
        let widths = mangled_widths(name);
        Self {
            params: (!widths.is_empty()).then(|| {
                widths
                    .into_iter()
                    .map(|bits| Kind::Integer {
                        bits,
                        signed: false,
                    })
                    .collect()
            }),
            variadic: false,
            ret: None,
        }
    }
}

/// Where `convention` has a call leave scalars of these kinds, stack places
/// from the stack pointer as the callee finds it. `packed`: a scalar on the
/// stack takes its own size alone.
pub fn places(convention: Convention, packed: bool, kinds: &[Kind]) -> Vec<AbiLocation> {
    let positional = convention == Convention::Win64;
    let (mut integers, mut floats) = (0, 0);
    let mut stack = convention.stack_arguments().unwrap_or(0);
    kinds
        .iter()
        .enumerate()
        .map(|(position, kind)| {
            let (registers, next) = match kind {
                Kind::Float { .. } => (convention.float_arguments(), &mut floats),
                _ => (convention.arguments(), &mut integers),
            };
            let at = if positional { position } else { *next };
            *next += 1;
            if let Some(register) = registers.get(at) {
                return AbiLocation::Register(*register);
            }
            let word = i64::from(stack_word(convention));
            let own = i64::from(kind.width(convention).max(8) / 8);
            let (bytes, alignment) = if packed {
                (own, own)
            } else {
                (own.max(word), word)
            };
            let offset = (stack + alignment - 1) / alignment * alignment;
            stack = offset + bytes;
            AbiLocation::Stack(offset)
        })
        .collect()
}

/// The registers a function's machine code was seen to depend on, and how
/// many of the low bits of each.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Read {
    pub registers: BTreeMap<RegisterIndex, u32>,
}

/// A run as far as anything outside the function can tell.
struct Seen {
    trapped: bool,
    /// Its integer and its float result, whether or not it has one.
    results: [u64; 2],
    memory: BTreeMap<u64, u8>,
    calls: Vec<(Option<u64>, Vec<u64>)>,
}

/// The program's functions as lifted, by address, with what declares them.
pub struct Program {
    pub convention: Convention,
    pub clobbered: &'static [RegisterIndex],
    lifted: BTreeMap<u64, FunctionIr>,
    /// By the address a call goes to, imports too.
    pub declared: BTreeMap<u64, Declaration>,
    rows: Vec<Vec<(RegisterIndex, u64)>>,
    entry: Vec<(RegisterIndex, u64)>,
    callers: BTreeMap<u64, BTreeSet<u64>>,
    reads: Mutex<BTreeMap<u64, Read>>,
    uses: Mutex<BTreeMap<(u64, bool), Option<Use>>>,
}

/// How many of the low bits of a result a caller was seen to use, and which.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Use {
    pub bits: u32,
    pub caller: u64,
}

/// What a run changes from the plain one: bits of a register on entry, or
/// of a register the calls to a function leave its result in.
#[derive(Clone, Copy)]
enum Change {
    Nothing,
    Entry(RegisterIndex, u64),
    Result(u64, RegisterIndex, u64),
}

struct Watch<'a> {
    program: &'a Program,
    isa: Isa,
    change: Change,
    calls: Vec<(Option<u64>, Vec<u64>)>,
}

impl eval::Observer for Watch<'_> {
    fn call(&mut self, call: &eval::Call, _: Option<u64>, state: &dyn eval::CallState) {
        let declared = call
            .target
            .and_then(|target| self.program.declared.get(&target));
        let arguments = declared
            .and_then(|declared| declared.params.as_ref())
            .map(|kinds| {
                let convention = self.program.convention;
                let stack = state
                    .register(vlk::arch::stack_pointer(self.isa))
                    .wrapping_add_signed(-convention.pushed_by_call());
                places(convention, convention == Convention::AppleArm64, kinds)
                    .into_iter()
                    .zip(kinds)
                    .map(|(place, kind)| {
                        let value = match place {
                            AbiLocation::Register(register) => state.register(register),
                            AbiLocation::Stack(offset) => (0..8).fold(0, |value, at| {
                                let address = stack.wrapping_add_signed(offset + at);
                                value | u64::from(state.byte(address)) << (8 * at)
                            }),
                        };
                        value & mask(kind.width(convention))
                    })
                    .collect()
            })
            .unwrap_or_default();
        self.calls.push((call.target, arguments));
    }

    fn result(&mut self, target: Option<u64>, register: RegisterIndex, value: u64) -> u64 {
        match self.change {
            Change::Result(callee, changed, bits)
                if target == Some(callee) && register == changed =>
            {
                value ^ bits
            }
            _ => value,
        }
    }
}

/// The widths a value may have, with the bits that lie above the next
/// narrower one.
const WIDTHS: [(u32, u64); 4] = [
    (64, 0xffff_ffff_0000_0000),
    (32, 0xffff_0000),
    (16, 0xff00),
    (8, 0xff),
];

impl Program {
    pub fn new(
        convention: Convention,
        mut lifted: BTreeMap<u64, FunctionIr>,
        declared: BTreeMap<u64, Declaration>,
        rows: Vec<Vec<(RegisterIndex, u64)>>,
        entry: Vec<(RegisterIndex, u64)>,
    ) -> Self {
        let mut callers: BTreeMap<u64, BTreeSet<u64>> = BTreeMap::new();
        for (address, ir) in &lifted {
            for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
                if let StmtKind::Call(Call {
                    target: Some(target),
                    ..
                }) = &stmt.kind
                    && target != address
                {
                    callers.entry(*target).or_default().insert(*address);
                }
            }
        }
        for ir in lifted.values_mut() {
            show_results(ir, convention);
        }
        Self {
            convention,
            clobbered: convention.clobbered(),
            lifted,
            declared,
            rows,
            entry,
            callers,
            reads: Mutex::default(),
            uses: Mutex::default(),
        }
    }

    fn run(&self, address: u64, data: &Data, trial: usize, change: Change) -> Option<Seen> {
        let ir = self.lifted.get(&address)?;
        let mut registers = self.rows[trial].clone();
        // As the interpreter would fill them, so that a change of one shows.
        for register in self.convention.float_arguments().iter().copied().chain(
            self.convention
                .indirect_result()
                .into_iter()
                .chain(self.convention.arguments().iter().copied()),
        ) {
            if !registers.iter().any(|(index, _)| *index == register) {
                registers.push((
                    register,
                    eval::hash(trial as u64, 0x1_0000 + u64::from(register)),
                ));
            }
        }
        registers.extend_from_slice(&self.entry);
        if let Change::Entry(changed, bits) = change
            && let Some((_, value)) = registers.iter_mut().find(|(index, _)| *index == changed)
        {
            *value ^= bits;
        }
        let setup = eval::Setup {
            seed: trial as u64,
            convention: eval::Convention {
                arguments: self.convention.arguments(),
                clobbered: self.clobbered,
            },
            registers: &registers,
            step_limit: trials::STEP_LIMIT / 4,
            ..Default::default()
        };
        let mut watch = Watch {
            program: self,
            isa: ir.isa,
            change,
            calls: Vec::new(),
        };
        let outcome = eval::run_with_data(ir, &setup, data, &mut watch);
        let (trapped, mut memory) = match outcome {
            Outcome::Return { memory, .. } => (false, memory),
            Outcome::Trap { memory, .. } => (true, memory),
            Outcome::Unknown(_) => return None,
        };
        let place = result_place(ir.isa);
        let results = [place, place + 8].map(|start| {
            (0..8).fold(0, |value, at| {
                value | u64::from(memory.remove(&(start + at)).unwrap_or(0)) << (8 * at)
            })
        });
        Some(Seen {
            trapped,
            results,
            memory,
            calls: watch.calls,
        })
    }

    /// Whether anything outside the function at `address` can tell the runs
    /// apart. A result counts where it is declared; where nothing declares
    /// it, only what an argument changes counts, unless the argument was
    /// left in the register it came in.
    fn differs(&self, address: u64, plain: &Seen, changed: &Seen, change: Change) -> bool {
        if plain.trapped != changed.trapped
            || plain.memory != changed.memory
            || plain.calls != changed.calls
        {
            return true;
        }
        let differing: [u64; 2] = std::array::from_fn(|at| plain.results[at] ^ changed.results[at]);
        match self.declared.get(&address).and_then(|known| known.ret) {
            Some(Returned::Nothing) => false,
            Some(Returned::Scalar(kind)) => {
                let at = usize::from(matches!(kind, Kind::Float { .. }));
                differing[at] & mask(kind.bits()) != 0
            }
            _ => match change {
                Change::Entry(register, bits) => {
                    let stays = self.convention.results().contains(&register);
                    differing
                        .iter()
                        .any(|differing| *differing != 0 && !(stays && *differing == bits))
                }
                _ => false,
            },
        }
    }

    /// How many of the low bits the changes `change` makes show, 0 for none.
    fn shown(&self, address: u64, data: &Data, change: impl Fn(u64) -> Change) -> u32 {
        let mut shown = 0;
        for trial in 0..OBSERVED {
            let Some(plain) = self.run(address, data, trial, Change::Nothing) else {
                continue;
            };
            for (bits, above) in WIDTHS {
                let change = change(above);
                if bits > shown
                    && self
                        .run(address, data, trial, change)
                        .is_some_and(|changed| self.differs(address, &plain, &changed, change))
                {
                    shown = bits;
                    break;
                }
            }
        }
        shown
    }

    /// Whether the machine code at `address` is at hand.
    pub fn has_code(&self, address: u64) -> bool {
        self.lifted.contains_key(&address)
    }

    /// The argument registers the machine code at `address` depends on.
    pub fn reads(&self, address: u64, data: &Data) -> Read {
        if let Some(read) = self.reads.lock().expect("the reads").get(&address) {
            return read.clone();
        }
        let mut read = Read::default();
        if let Some(ir) = self.lifted.get(&address) {
            let named = vlk::ir::visit::statements_registers(
                ir.code.blocks.iter().flat_map(|block| &block.stmts),
            );
            for register in self
                .convention
                .arguments()
                .iter()
                .chain(self.convention.float_arguments())
            {
                if named.contains(register) {
                    let bits = self.shown(address, data, |bits| Change::Entry(*register, bits));
                    if bits > 0 {
                        read.registers.insert(*register, bits);
                    }
                }
            }
        }
        self.reads
            .lock()
            .expect("the reads")
            .insert(address, read.clone());
        read
    }

    /// The most of the result of the function at `address` that a caller
    /// uses, of its integer or its float result.
    pub fn result_use(&self, address: u64, data: &Data, float: bool) -> Option<Use> {
        if let Some(known) = self.uses.lock().expect("the uses").get(&(address, float)) {
            return *known;
        }
        let floats = self.convention.float_arguments();
        let register = self
            .convention
            .results()
            .iter()
            .find(|register| floats.contains(register) == float);
        let mut found: Option<Use> = None;
        for caller in self.callers.get(&address).into_iter().flatten() {
            let Some(register) = register else { break };
            let bits = self.shown(*caller, data, |bits| {
                // The upper half of a wide integer is in the next register.
                match self.convention.results().get(1) {
                    Some(upper) if stack_word(self.convention) == 4 && bits >> 32 != 0 => {
                        Change::Result(address, *upper, bits >> 32)
                    }
                    _ => Change::Result(address, *register, bits),
                }
            });
            if bits > found.map_or(0, |found| found.bits) {
                found = Some(Use {
                    bits,
                    caller: *caller,
                });
            }
            if bits == 64 {
                break;
            }
        }
        self.uses
            .lock()
            .expect("the uses")
            .insert((address, float), found);
        found
    }
}

/// Has every return of `ir` leave the integer and the float result of the
/// convention in memory, where a run shows them.
fn show_results(ir: &mut FunctionIr, convention: Convention) {
    let floats = convention.float_arguments();
    let place = result_place(ir.isa);
    let store = |at: u64, register: RegisterIndex, bytes: u8| {
        Stmt::store(Expr::number(place + at), Expr::reg(register, 64), bytes)
    };
    let stores: Vec<Stmt> = if stack_word(convention) == 4 {
        // The two halves of a wide integer.
        let halves = convention.results().iter().zip([0, 4]);
        halves
            .map(|(register, at)| store(at, *register, 4))
            .collect()
    } else {
        [false, true]
            .into_iter()
            .zip([0, 8])
            .filter_map(|(float, at)| {
                let register = convention
                    .results()
                    .iter()
                    .find(|register| floats.contains(register) == float)?;
                Some(store(at, *register, 8))
            })
            .collect()
    };
    for block in &mut ir.code.blocks {
        if let Some(Stmt {
            kind: StmtKind::Ret { .. },
            ..
        }) = block.stmts.last()
        {
            let at = block.stmts.len() - 1;
            block.stmts.splice(at..at, stores.iter().cloned());
        }
    }
}
