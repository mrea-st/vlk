//! What holds of the registers when a function starts.

use std::collections::BTreeSet;

use vlk_smt::smt::constant;
use vlk_types::types::{EntryAlignment, Extension};

use super::{Application, Assumption, NARROW_STACK};

pub(super) enum Fact {
    /// The register holds at most 32 bits.
    Narrow(u16),
    /// The caller extends the parameter the register carries.
    Extended(u16, Extension),
    /// The stack pointer is clear of both ends of a 32-bit address space.
    StackPlace(u16),
    Aligned(u16, EntryAlignment),
    /// A parameter in two registers is their low halves joined, the low one first.
    Joined(u16, [u16; 2]),
    /// A parameter is the 32 bits of a register from a bit on.
    Half(u16, (u16, u32)),
}

/// The facts about `registers`, and about those they are given by, which come first.
pub(super) fn facts(application: &Application, registers: &BTreeSet<u16>) -> Vec<Fact> {
    let mut wanted = registers.clone();
    let mut derived = Vec::new();
    for &register in registers {
        if let Some(&(low, high)) = application.entry_pairs.get(&register) {
            wanted.extend([low, high]);
            derived.push(Fact::Joined(register, [low, high]));
        }
        if let Some(&whole) = application.entry_halves.get(&register) {
            wanted.insert(whole.0);
            derived.push(Fact::Half(register, whole));
        }
    }
    let mut facts = Vec::new();
    for register in wanted {
        if application.narrow_registers.contains(&register) {
            facts.push(Fact::Narrow(register));
        }
        if let Some(&extension) = application.entry_extensions.get(&register) {
            facts.push(Fact::Extended(register, extension));
        }
        facts.extend(stack_facts(application, register));
    }
    facts.extend(derived);
    facts
}

/// What holds of the value `register` has on entry when it is the stack pointer.
pub(super) fn stack_facts(application: &Application, register: u16) -> Vec<Fact> {
    let place = application
        .narrow_stack
        .filter(|&sp| sp == register)
        .map(Fact::StackPlace);
    let aligned = application
        .entry_alignment
        .filter(|&(sp, _)| sp == register)
        .map(|(sp, alignment)| Fact::Aligned(sp, alignment));
    place.into_iter().chain(aligned).collect()
}

impl Fact {
    pub(super) fn registers(&self) -> Vec<u16> {
        match *self {
            Self::Narrow(register)
            | Self::Extended(register, _)
            | Self::StackPlace(register)
            | Self::Aligned(register, _) => vec![register],
            Self::Joined(register, [low, high]) => vec![register, low, high],
            Self::Half(register, (whole, _)) => vec![register, whole],
        }
    }

    /// The fact, `name` giving the term of each register.
    pub(super) fn term(&self, mut name: impl FnMut(u16) -> String) -> String {
        match *self {
            Self::Narrow(register) => format!("(bvult {} {})", name(register), constant(1 << 32)),
            Self::Extended(register, extension) => {
                let register = name(register);
                format!("(= {register} {})", extended(&register, extension))
            }
            Self::StackPlace(sp) => {
                let sp = name(sp);
                format!(
                    "(and (bvuge {sp} {}) (bvule {sp} {}))",
                    constant(NARROW_STACK.0),
                    constant(NARROW_STACK.1)
                )
            }
            Self::Aligned(sp, alignment) => format!(
                "(= (bvand {} {}) {})",
                name(sp),
                constant(alignment.modulus - 1),
                constant(alignment.residue)
            ),
            Self::Joined(register, [low, high]) => format!(
                "(= {} (bvor (bvshl {} {}) (bvand {} {})))",
                name(register),
                name(high),
                constant(32),
                name(low),
                constant(0xffff_ffff)
            ),
            Self::Half(register, (whole, shift)) => format!(
                "(= {} (bvand (bvlshr {} {}) {}))",
                name(register),
                name(whole),
                constant(u64::from(shift)),
                constant(0xffff_ffff)
            ),
        }
    }

    pub(super) fn assumption(&self, application: &Application) -> Option<Assumption> {
        match *self {
            Self::Narrow(_) | Self::Joined(..) | Self::Half(..) => None,
            Self::Extended(register, _) => {
                Some(if application.typed_parameters.contains(&register) {
                    Assumption::TypedParameter
                } else {
                    Assumption::ExtendedArgument
                })
            }
            Self::StackPlace(_) => Some(Assumption::StackPlace),
            Self::Aligned(_, alignment) => Some(application.alignment_assumed(alignment)),
        }
    }

    /// The value that makes the fact hold of the register it is about, nearest to the one
    /// `value` gives, which gives those of the others.
    pub(super) fn settle(&self, value: impl Fn(u16) -> u64) -> (u16, u64) {
        match *self {
            Self::Narrow(register) => (register, value(register) & 0xffff_ffff),
            Self::Extended(register, extension) => (register, extension.apply(value(register))),
            Self::StackPlace(sp) => {
                let within = value(sp) % (NARROW_STACK.1 - NARROW_STACK.0);
                (sp, NARROW_STACK.0 + within)
            }
            Self::Aligned(sp, alignment) => {
                let value = value(sp) & !(alignment.modulus - 1);
                (sp, value | alignment.residue)
            }
            Self::Joined(register, [low, high]) => {
                (register, value(high) << 32 | value(low) & 0xffff_ffff)
            }
            Self::Half(register, (whole, shift)) => (register, value(whole) >> shift & 0xffff_ffff),
        }
    }

    pub(super) fn holds(&self, value: impl Fn(u16) -> u64) -> bool {
        let (register, settled) = self.settle(&value);
        match self {
            Self::StackPlace(sp) => (NARROW_STACK.0..=NARROW_STACK.1).contains(&value(*sp)),
            _ => value(register) == settled,
        }
    }
}

/// The 64-bit term of `value` with its low bits extended as `extension`
/// says, and the bits above the extension's width kept.
pub(super) fn extended(value: &str, extension: Extension) -> String {
    let (bits, width) = (u32::from(extension.bits), u32::from(extension.width));
    let low = format!(
        "((_ {} {}) ((_ extract {} 0) {value}))",
        if extension.signed {
            "sign_extend"
        } else {
            "zero_extend"
        },
        width - bits,
        bits - 1
    );
    if width == 64 {
        low
    } else {
        format!("(concat ((_ extract 63 {width}) {value}) {low})")
    }
}
