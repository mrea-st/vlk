//! Objective-C messages: calls of `objc_msgSend` and its variants. The selector is a name, not
//! a function: what one message passes and returns says nothing of the next.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::cfg::{self, Cfg};
use vlk_ir::ir::visit::statement_writes;
use vlk_ir::ir::{Block, Call, Expr, Message, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_prototypes::prototypes::Prototype;
use vlk_prototypes::prototypes::optional::takes_format;
use vlk_types::types::{CType, CallKind};

use super::constants::{self, Rules};

/// Where the address in a register comes from.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Held {
    /// The selector whose name is at this address, or that the pointer there refers to.
    Selector(u64),
    /// The function that the slot at this address holds.
    Function(u64),
}

type Registers = FxHashMap<RegisterIndex, Held>;

/// The message a call of the function `name` sends, whose selector is not known yet.
fn sent_by(name: &str) -> Option<Message> {
    let variant = name.strip_prefix('_').unwrap_or(name);
    let variant = variant.strip_prefix("objc_msgSend")?;
    let returns_in_memory = variant.ends_with("_stret");
    matches!(
        variant,
        "" | "_stret" | "_fpret" | "_fp2ret" | "Super" | "Super2" | "Super_stret" | "Super2_stret"
    )
    .then_some(Message {
        selector: None,
        returns_in_memory,
    })
}

/// Marks the calls in `blocks` that send a message, each as one through the slot of the
/// function that sends it.
pub(super) fn mark(
    image: &Image,
    rules: &Rules,
    extra_targets: &FxHashSet<u64>,
    blocks: &mut [Block],
) {
    if image.objc_selectors.is_empty() {
        return;
    }
    let name = |call: &Call| {
        vlk_prototypes::prototypes::called_name(image, call.target, call.through.as_ref())
    };
    let may_send = |stmt: &Stmt| match &stmt.kind {
        StmtKind::BrIndirect { target } => matches!(target, Expr::Reg { .. }),
        StmtKind::Call(call) => {
            matches!(call.through, Some(Expr::Reg { .. })) || name(call).and_then(sent_by).is_some()
        }
        _ => false,
    };
    if !(blocks.iter()).flat_map(|block| &block.stmts).any(may_send) {
        return;
    }
    let known = held(image, rules, extra_targets, blocks);
    if known.is_empty() {
        return;
    }
    let cfg = Cfg::normal(blocks);
    let step = |registers: &mut Registers, at: cfg::Place, stmt: &Stmt| {
        let held = known.get(&(at.block, at.position)).copied();
        pass(registers, stmt, held);
    };
    let mut analysis = cfg::analysis(step, |registers: &mut Registers, other: &Registers| {
        let before = registers.len();
        registers.retain(|register, held| other.get(register) == Some(held));
        registers.len() != before
    });
    let starts = std::iter::once((0, Registers::default()));
    let entries = cfg::forward(&mut analysis, blocks, &cfg, starts);
    for (block, (body, entry)) in blocks.iter_mut().zip(entries).enumerate() {
        let mut registers = entry.unwrap_or_default();
        for (position, stmt) in body.stmts.iter_mut().enumerate() {
            let held = known.get(&(block, position)).copied();
            if let Some(call) = stmt.call_mut() {
                mark_call(image, &registers, call);
            } else if let StmtKind::Assign { value, .. } = &mut stmt.kind
                && let Some(Held::Function(slot)) = held
            {
                *value = loaded(image, slot);
            }
            pass(&mut registers, stmt, held);
        }
        leave(image, &registers, body);
    }
}

/// Ends `block` with a call where it jumps to a function that sends messages.
fn leave(image: &Image, registers: &Registers, block: &mut Block) {
    let Some(last) = block.stmts.last() else {
        return;
    };
    let StmtKind::BrIndirect { target } = &last.kind else {
        return;
    };
    let Expr::Reg { index, .. } = target else {
        return;
    };
    if !matches!(registers.get(index), Some(Held::Function(_))) {
        return;
    }
    let mut stmt = super::call_through(CallKind::Tail, image, target.clone()).with_origin(last.at);
    if let Some(call) = stmt.call_mut() {
        mark_call(image, registers, call);
    }
    let returned = Stmt::ret(super::calls::returned(image.isa));
    block
        .stmts
        .splice(block.stmts.len() - 1.., [stmt, returned]);
}

/// What each statement that puts a selector or a function that sends messages in a register
/// puts there, by the block and the position of the statement.
fn held(
    image: &Image,
    rules: &Rules,
    extra_targets: &FxHashSet<u64>,
    blocks: &[Block],
) -> FxHashMap<(usize, usize), Held> {
    let mut found = FxHashMap::default();
    let begins = constants::entries_with_cases(image, blocks, extra_targets, rules);
    for (index, block) in blocks.iter().enumerate() {
        let mut known = begins.get(&block.start).cloned().unwrap_or_default();
        for (position, stmt) in block.stmts.iter().enumerate() {
            let place = |expr: &Expr| {
                let (address, _) = constants::value(&known, expr, image, rules)?;
                (image.objc_selectors.contains_key(&address)).then_some(Held::Selector(address))
            };
            let held = match &stmt.kind {
                StmtKind::Assign {
                    value: Expr::Load { addr, width: 8, .. },
                    ..
                } => place(addr).or_else(|| {
                    let (slot, _) = constants::value(&known, addr, image, rules)?;
                    sent_by(image.imports.get(&slot)?)?;
                    Some(Held::Function(slot))
                }),
                StmtKind::Assign { value, .. } => place(value),
                _ => None,
            };
            found.extend(held.map(|held| ((index, position), held)));
            constants::apply(&mut known, stmt, image, rules);
        }
    }
    found
}

/// Follows `stmt`, which puts `held` in the register it assigns where that is known.
fn pass(registers: &mut Registers, stmt: &Stmt, held: Option<Held>) {
    let assigned = match &stmt.kind {
        StmtKind::Assign { dest, value } => {
            let copied = match value {
                Expr::Reg { index, width: 64 } => registers.get(index).copied(),
                _ => None,
            };
            held.or(copied).map(|held| (dest.index, held))
        }
        _ => None,
    };
    for register in statement_writes(stmt) {
        registers.remove(&register);
    }
    registers.extend(assigned);
}

/// What the slot at `slot` holds.
fn loaded(image: &Image, slot: u64) -> Expr {
    Expr::load(
        Expr::address(slot),
        vlk_arch::arch::pointer_bytes(image.isa),
    )
}

fn mark_call(image: &Image, registers: &Registers, call: &mut Call) {
    let slot = match &call.through {
        Some(Expr::Reg { index, .. }) => match registers.get(index) {
            Some(Held::Function(slot)) => Some(*slot),
            _ => None,
        },
        _ => call.target.and_then(|target| {
            let name = image.functions.get(&target)?.name.as_deref()?;
            sent_by(name)?;
            image.import_slot(name)
        }),
    };
    if let Some(slot) = slot {
        call.target = None;
        call.through = Some(loaded(image, slot));
    }
    let name = vlk_prototypes::prototypes::called_name(image, call.target, call.through.as_ref());
    let Some(message) = name.and_then(sent_by) else {
        return;
    };
    let register = call.convention.arguments().get(message.selector_position());
    let selector = match register.and_then(|register| registers.get(register)) {
        Some(Held::Selector(selector)) => Some(*selector),
        _ => None,
    };
    let message = Message {
        selector,
        ..message
    };
    call.message = Some(message);
    if call.args.is_none()
        && let Some(count) = arguments(image, message)
        && count == message.selector_position() + 1
    {
        call.args = super::arguments(call.kind, call.convention, image.isa, Some(count), 0);
        call.floats_named = call.args.is_some();
    }
}

fn selector(image: &Image, message: Message) -> Option<&str> {
    Some(image.objc_selectors.get(&message.selector?)?)
}

/// How many arguments `message` has by its selector: the address of a result in memory where
/// the caller passes one first, the receiver, the selector and one for each colon.
pub(crate) fn arguments(image: &Image, message: Message) -> Option<usize> {
    let selector = selector(image, message)?;
    Some(message.selector_position() + 1 + selector.matches(':').count())
}

/// The prototype of a message that takes a format, after which further arguments follow.
pub(crate) fn with_format(image: &Image, call: &Call) -> Option<Prototype> {
    let message = call.message?;
    let named = arguments(image, message)?;
    takes_format(selector(image, message)?).then(|| Prototype {
        params: vec![CType::pointer_to(CType::Void); named],
        parameter_names: Vec::new(),
        ret: CType::pointer_to(CType::Void),
        variadic: true,
        format: Some(named - 1),
        scans: false,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_base::target::{Format, Isa};
    use vlk_program::program::Program;

    const SEND: u64 = 0x2000;
    const COUNT: u64 = 0x3000;
    const SET: u64 = 0x3008;

    /// The messages the calls in `code` send, and how many arguments each lists.
    fn sent(code: &[u32]) -> Vec<(Option<Message>, Option<usize>)> {
        let bytes = code.iter().flat_map(|word| word.to_le_bytes()).collect();
        let mut image = Image::from_code(Isa::AArch64, 0x1000, bytes);
        image.format = Format::MachO;
        image.imports.insert(SEND, "_objc_msgSend".to_owned());
        image.objc_selectors.insert(COUNT, "count".to_owned());
        image.objc_selectors.insert(SET, "set:of:".to_owned());
        let size = 4 * code.len() as u64;
        let program = Program::new(image);
        let blocks = {
            let summaries = |_| vlk_program::program::Summary::default();
            crate::lift::lift_unpaired(&program, 0x1000, size, &Default::default(), &summaries)
        };
        let blocks = blocks.unwrap();
        let calls = blocks.iter().flat_map(|block| &block.stmts);
        calls
            .filter_map(Stmt::call)
            .filter(|call| call.kind != CallKind::Syscall)
            .map(|call| (call.message, call.args.as_ref().map(Vec::len)))
            .collect()
    }

    const ADRP_X8_SEND: u32 = 0xb000_0008; // adrp x8, #0x1000
    const LDR_X8: u32 = 0xf940_0108; // ldr x8, [x8]
    const ADRP_X19_SELECTORS: u32 = 0xd000_0013; // adrp x19, #0x2000
    const LDR_X19_COUNT: u32 = 0xf940_0273; // ldr x19, [x19]
    const LDR_X19_SET: u32 = 0xf940_0673; // ldr x19, [x19, #8]
    const MOV_X1_X19: u32 = 0xaa13_03e1;
    const BLR_X8: u32 = 0xd63f_0100;
    const RET: u32 = 0xd65f_03c0;

    fn message(selector: Option<u64>) -> Option<Message> {
        Some(Message {
            selector,
            returns_in_memory: false,
        })
    }

    #[test]
    fn a_selector_reaches_a_message_through_registers_and_branches() {
        let code = [
            ADRP_X8_SEND,
            LDR_X8,
            ADRP_X19_SELECTORS,
            LDR_X19_COUNT,
            0xb400_0040, // cbz x0, #8
            0xaa02_03e0, // mov x0, x2
            MOV_X1_X19,
            BLR_X8,
            RET,
        ];
        assert_eq!(sent(&code), [(message(Some(COUNT)), Some(2))]);
        let mut code = code;
        code[3] = LDR_X19_SET;
        assert_eq!(sent(&code), [(message(Some(SET)), None)]);
        // mov x1, x2
        code[6] = 0xaa02_03e1;
        assert_eq!(sent(&code), [(message(None), None)]);
        // br x8
        code[6] = MOV_X1_X19;
        code[7] = 0xd61f_0100;
        assert_eq!(sent(&code[..8]), [(message(Some(SET)), None)]);
    }

    #[test]
    fn a_message_is_told_by_the_function_that_sends_it() {
        for (name, returns_in_memory) in [
            ("_objc_msgSend", false),
            ("_objc_msgSendSuper2", false),
            ("_objc_msgSend_stret", true),
            ("_objc_msgSendSuper2_stret", true),
        ] {
            let message = sent_by(name).unwrap();
            assert_eq!(message.returns_in_memory, returns_in_memory, "{name}");
        }
        for name in ["_objc_msgSend_noarg", "_objc_msgLookup", "_objc_retain"] {
            assert_eq!(sent_by(name), None, "{name}");
        }
    }
}
