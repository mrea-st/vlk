use rustc_hash::{FxHashMap, FxHashSet};

use iced_x86::{
    Decoder, DecoderOptions, FlowControl, Instruction, InstructionInfoFactory, Mnemonic, OpAccess,
    OpKind, Register,
};

use vlk_loader::loader::{I386Scan, Image, NameSource};
use vlk_types::types::Convention;

/// The four bytes of eax, of ecx and of edx, one bit each.
const EAX: u16 = 0xf;
const ECX: u16 = 0xf0;
const EDX: u16 = 0xf00;

pub(super) fn properties(image: &Image, addr: u64) -> (Convention, Option<u16>) {
    let Some(function) = image.functions.get(&addr) else {
        return (Convention::Cdecl, None);
    };
    if function.sources.contains(&NameSource::Plt)
        && let Some(properties) = function
            .name
            .as_deref()
            .and_then(|name| vlk_prototypes::prototypes::i386_import(image, name))
    {
        return (properties.0, Some(properties.1));
    }
    let named = named_convention(function);
    let Some(size) = function.size else {
        return (named.unwrap_or(Convention::Cdecl), None);
    };
    let registers = || {
        image
            .i386_register_callees
            .get_or_init(|| register_callees(image))
            .contains(&addr)
    };
    let scanned = image
        .i386_scans
        .lock()
        .expect("scan lock")
        .get(&(addr, size))
        .copied();
    let Some(I386Scan { inputs, cleanup }) = scanned.or_else(|| {
        let scanned = flow(image, addr, size)?.scan();
        image
            .i386_scans
            .lock()
            .expect("scan lock")
            .insert((addr, size), scanned);
        Some(scanned)
    }) else {
        return (named.unwrap_or(Convention::Cdecl), None);
    };
    // The code may read or push a register that holds no parameter.
    let inputs = declared_registers(image)
        .get(&addr)
        .map_or(inputs, |registers| {
            let bits = |dwarf: u32, bits: u16| if registers >> dwarf & 1 != 0 { bits } else { 0 };
            ((bits(1, ECX) | bits(2, EDX)) >> 4) as u8
        });
    let convention = named.unwrap_or_else(|| match inputs {
        _ if registers() => Convention::Regparm,
        mask if mask & 0xf0 != 0 => Convention::Fastcall,
        mask if mask & 15 != 0 => Convention::Thiscall,
        _ if cleanup.is_some_and(|bytes| bytes > 0) => Convention::Stdcall,
        _ => Convention::Cdecl,
    });
    (convention, cleanup)
}

fn declared_registers(image: &Image) -> &FxHashMap<u64, u32> {
    image
        .i386_declared_registers
        .get_or_init(|| vlk_loader::loader::dwarf::entry_registers(image))
}

/// The convention a decorated name tells.
fn named_convention(function: &vlk_loader::loader::Function) -> Option<Convention> {
    function
        .name
        .iter()
        .chain(&function.aliases)
        .find_map(|name| {
            let Some((prefix, bytes)) = name.rsplit_once('@') else {
                return None;
            };
            if bytes.parse::<u16>().is_err() {
                return None;
            }
            if prefix.starts_with('@') {
                Some(Convention::Fastcall)
            } else if prefix.starts_with('_') {
                Some(Convention::Stdcall)
            } else {
                None
            }
        })
}

/// What the code of a function does with eax, ecx and edx, by the bytes of
/// the constants above.
#[derive(Default)]
struct Flow {
    /// The bytes some instruction but a push reads as the caller left them.
    reads: u16,
    /// Those pushed as the caller left them, as an argument or only to move
    /// the stack pointer.
    pushed: u16,
    cleanup: Option<u16>,
    calls: Vec<Site>,
}

/// A direct call, or a jump out of the function.
struct Site {
    target: u64,
    state: State,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct State {
    /// The bytes that may be as the function's caller left them.
    entry: u16,
    /// The registers whose value was written for what follows: nothing has
    /// read it yet.
    unread: u16,
}

impl State {
    const ENTRY: Self = Self {
        entry: EAX | ECX | EDX,
        unread: 0,
    };

    fn merge(self, other: Self) -> Self {
        Self {
            entry: self.entry | other.entry,
            unread: self.unread & other.unread,
        }
    }
}

impl Flow {
    fn scan(&self) -> I386Scan {
        I386Scan {
            inputs: ((self.reads | self.pushed) >> 4) as u8,
            cleanup: self.cleanup,
        }
    }
}

/// The register's four bits.
fn whole(register: Register) -> u16 {
    match register.full_register() {
        Register::RAX => EAX,
        Register::RCX => ECX,
        Register::RDX => EDX,
        _ => 0,
    }
}

fn bytes_of(register: Register) -> u16 {
    let bytes = match register {
        Register::AH | Register::CH | Register::DH => 0x222,
        register => ((1u16 << register.size().min(4)) - 1) * 0x111,
    };
    bytes & whole(register)
}

/// Whether the instruction gives its first operand a value that does not
/// depend on what the operand held, though it reads it.
fn sets_constant(instruction: &Instruction) -> bool {
    match instruction.mnemonic() {
        Mnemonic::And => {
            matches!(
                instruction.op1_kind(),
                OpKind::Immediate8to32 | OpKind::Immediate32
            ) && instruction.immediate(1) as u32 == 0
        }
        Mnemonic::Or => {
            matches!(
                instruction.op1_kind(),
                OpKind::Immediate8to32 | OpKind::Immediate32
            ) && instruction.immediate(1) as u32 == u32::MAX
        }
        Mnemonic::Sbb => {
            instruction.op1_kind() == OpKind::Register
                && instruction.op0_register() == instruction.op1_register()
        }
        _ => false,
    }
}

fn flow(image: &Image, addr: u64, size: u64) -> Option<Flow> {
    let bytes = image.read_vaddr(addr, size)?;
    Some(flow_in(bytes, addr, |site| {
        image.relocations.get(&site).copied()
    }))
}

/// `relocated` gives the target a relocation tells for the branch at an
/// address.
fn flow_in(bytes: &[u8], addr: u64, relocated: impl Fn(u64) -> Option<u64>) -> Flow {
    let instructions: Vec<_> = Decoder::with_ip(32, bytes, addr, DecoderOptions::NONE)
        .into_iter()
        .collect();
    let mut flow = Flow::default();
    if instructions.is_empty() {
        return flow;
    }
    let index_of = |target: u64| {
        instructions
            .binary_search_by_key(&target, Instruction::ip)
            .ok()
    };
    let mut factory = InstructionInfoFactory::new();
    let mut accesses = Vec::with_capacity(instructions.len());
    let mut conflicting = false;
    for instruction in &instructions {
        let (mut reads, mut writes) = (0, 0);
        for used in factory.info(instruction).used_registers() {
            let bits = bytes_of(used.register());
            if matches!(
                used.access(),
                OpAccess::Read | OpAccess::CondRead | OpAccess::ReadWrite | OpAccess::ReadCondWrite
            ) {
                reads |= bits;
            }
            if matches!(used.access(), OpAccess::Write | OpAccess::ReadWrite) {
                writes |= bits;
            }
        }
        if sets_constant(instruction) {
            reads &= !whole(instruction.op0_register());
        }
        accesses.push((reads, writes));
        if instruction.flow_control() == FlowControl::Return {
            let value = if instruction.op_count() == 0 {
                0
            } else {
                instruction.immediate16()
            };
            conflicting |= flow.cleanup.is_some_and(|previous| previous != value);
            flow.cleanup = Some(value);
        }
    }
    if conflicting {
        flow.cleanup = None;
    }

    let mut states: Vec<Option<State>> = vec![None; instructions.len()];
    states[0] = Some(State::ENTRY);
    let mut pending = vec![0];
    while let Some(index) = pending.pop() {
        let Some(mut state) = states[index] else {
            continue;
        };
        let instruction = &instructions[index];
        let (reads, writes) = accesses[index];
        if instruction.mnemonic() == Mnemonic::Push {
            flow.pushed |= reads & state.entry;
        } else {
            flow.reads |= reads & state.entry;
        }
        state.entry &= !writes;
        state.unread &= !(reads | writes);
        // Other instructions write registers they do not name.
        if instruction.op0_kind() == OpKind::Register && instruction.mnemonic() != Mnemonic::Pop {
            state.unread |= writes & whole(instruction.op0_register());
        }
        let branches = matches!(
            instruction.flow_control(),
            FlowControl::UnconditionalBranch | FlowControl::ConditionalBranch
        );
        let taken = branches
            .then(|| index_of(instruction.near_branch_target()))
            .flatten();
        if matches!(
            instruction.flow_control(),
            FlowControl::Call | FlowControl::IndirectCall
        ) {
            state = State {
                entry: 0,
                unread: 0,
            };
        }
        let falls_through = !matches!(
            instruction.flow_control(),
            FlowControl::Return
                | FlowControl::UnconditionalBranch
                | FlowControl::IndirectBranch
                | FlowControl::Exception
        );
        let next = falls_through
            .then_some(index + 1)
            .filter(|next| *next < instructions.len());
        for successor in taken.into_iter().chain(next) {
            let merged = states[successor].map_or(state, |known| known.merge(state));
            if states[successor] != Some(merged) {
                states[successor] = Some(merged);
                pending.push(successor);
            }
        }
    }
    for (instruction, state) in instructions.iter().zip(&states) {
        let Some(state) = state else { continue };
        let leaves = match instruction.flow_control() {
            FlowControl::Call => true,
            FlowControl::UnconditionalBranch | FlowControl::ConditionalBranch => {
                index_of(instruction.near_branch_target()).is_none()
            }
            _ => false,
        };
        if leaves {
            flow.calls.push(Site {
                target: relocated(instruction.ip())
                    .unwrap_or_else(|| instruction.near_branch_target()),
                state: *state,
            });
        }
    }
    flow
}

/// The functions that take their first argument in eax. The debug
/// information tells it of a parameter in a register on entry. Without it,
/// the function reads eax as its caller left it, and each caller known sets
/// eax, or takes it from its own caller in turn. A push may only move the
/// stack pointer: it counts as reading eax where no other module can call the
/// function and a caller sets eax and has no other use for the value.
fn register_callees(image: &Image) -> FxHashSet<u64> {
    let flows: FxHashMap<u64, Flow> = image
        .functions
        .values()
        .filter(|function| {
            !function.sources.contains(&NameSource::Plt)
                && !image.fragments.contains_key(&function.addr)
        })
        .filter_map(|function| Some((function.addr, flow(image, function.addr, function.size?)?)))
        .collect();
    let undecided = |addr| {
        image.entry != Some(addr)
            && image
                .functions
                .get(&addr)
                .is_some_and(|function| named_convention(function).is_none())
    };
    solve(
        &flows,
        undecided,
        |addr| {
            image.functions.get(&addr).is_some_and(|function| {
                !function
                    .sources
                    .iter()
                    .any(|source| matches!(source, NameSource::Entry | NameSource::Dynamic))
                    && !image.global_functions.contains(&addr)
            })
        },
        declared_registers(image),
    )
}

/// `undecided` tells whether nothing but its code says how a function is
/// called, `only_known_callers` whether all its callers are in `flows`,
/// `declared` the registers debug information has parameters in on entry, by
/// the DWARF numbers, of which eax's is zero.
fn solve(
    flows: &FxHashMap<u64, Flow>,
    undecided: impl Fn(u64) -> bool,
    only_known_callers: impl Fn(u64) -> bool,
    declared: &FxHashMap<u64, u32>,
) -> FxHashSet<u64> {
    let mut callers: FxHashMap<u64, Vec<(u64, State)>> = FxHashMap::default();
    for (caller, flow) in flows {
        for site in &flow.calls {
            callers
                .entry(site.target)
                .or_default()
                .push((*caller, site.state));
        }
    }
    let local = |addr| undecided(addr) && only_known_callers(addr);
    let seed = |addr: u64, flow: &Flow| {
        if let Some(registers) = declared.get(&addr) {
            return registers & 1 != 0;
        }
        let set_for_it = || {
            local(addr)
                && callers
                    .get(&addr)
                    .is_some_and(|callers| callers.iter().any(|(_, state)| state.unread & EAX != 0))
        };
        undecided(addr) && (flow.reads & EAX != 0 || flow.pushed & EAX != 0 && set_for_it())
    };
    let seeds: Vec<u64> = flows
        .iter()
        .filter(|(addr, flow)| seed(**addr, flow))
        .map(|(addr, _)| *addr)
        .collect();
    let mut refused = FxHashSet::default();
    loop {
        // The bytes each function takes, with those it passes on.
        let mut taken: FxHashMap<u64, u16> = seeds
            .iter()
            .filter(|addr| !refused.contains(*addr))
            .map(|addr| (*addr, flows[addr].reads | flows[addr].pushed))
            .collect();
        let mut pending: Vec<u64> = taken.keys().copied().collect();
        let mut unset = Vec::new();
        while let Some(addr) = pending.pop() {
            for (caller, state) in callers.get(&addr).into_iter().flatten() {
                let passed = state.entry & taken[&addr];
                if passed == 0 {
                    continue;
                }
                let takes = match declared.get(caller) {
                    Some(registers) => registers & 1 != 0,
                    None => {
                        local(*caller) && callers.contains_key(caller) && !refused.contains(caller)
                    }
                };
                if takes {
                    let known = taken.get(caller).copied();
                    let all = known.unwrap_or(flows[caller].reads | flows[caller].pushed) | passed;
                    if known != Some(all) {
                        taken.insert(*caller, all);
                        pending.push(*caller);
                    }
                } else if passed & EAX != 0 && !declared.contains_key(&addr) {
                    unset.push(addr);
                }
            }
        }
        if unset.is_empty() {
            return taken.into_keys().collect();
        }
        refused.extend(unset);
    }
}

#[cfg(test)]
mod tests;
