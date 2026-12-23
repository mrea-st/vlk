//! The text of an instruction in the unified assembler language.

use std::fmt::{self, Display, Formatter};

use super::{
    Accumulate, Address, Alu, Amount, Barrier, Cond, Coprocessor, Direction, Index, Instruction,
    Offset, Op, Operand, PC, Reversal, SP, Shift, Special, media,
};

const REGISTERS: [&str; 16] = [
    "r0", "r1", "r2", "r3", "r4", "r5", "r6", "r7", "r8", "r9", "r10", "r11", "r12", "sp", "lr",
    "pc",
];

/// A general register by its name.
pub(in crate::lift::arm32) struct Name(pub(in crate::lift::arm32) u8);

impl Display for Name {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str(REGISTERS[usize::from(self.0 & 15)])
    }
}

/// The registers of a list in braces.
struct List(u16);

impl Display for List {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let names: Vec<&str> = (0..16)
            .filter(|index| self.0 >> index & 1 != 0)
            .map(|index| REGISTERS[index])
            .collect();
        write!(f, "{{{}}}", names.join(", "))
    }
}

impl Shift {
    fn name(self) -> &'static str {
        match self {
            Self::Left => "lsl",
            Self::Right => "lsr",
            Self::ArithmeticRight => "asr",
            Self::Rotate => "ror",
            Self::RotateExtend => "rrx",
        }
    }
}

/// A register shifted by a constant or by a register.
struct Shifted(u8, Shift, Amount);

impl Display for Shifted {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let Self(register, shift, amount) = self;
        write!(f, "{}", Name(*register))?;
        match (shift, amount) {
            (Shift::Left, Amount::Constant(0)) => Ok(()),
            (Shift::RotateExtend, _) => write!(f, ", rrx"),
            (_, Amount::Constant(amount)) => write!(f, ", {} {amount}", shift.name()),
            (_, Amount::Register(count)) => write!(f, ", {} {}", shift.name(), Name(*count)),
        }
    }
}

impl Display for Operand {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Immediate { value, .. } => write!(f, "{value:#x}"),
            Self::Register {
                register,
                shift,
                amount,
            } => Shifted(register, shift, amount).fmt(f),
        }
    }
}

impl Display for Address {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let sign = if self.add { "" } else { "-" };
        let offset = match self.offset {
            Offset::Immediate(0) if self.index != Index::Post => String::new(),
            Offset::Immediate(value) => format!(", {sign}{value:#x}"),
            Offset::Register {
                register,
                shift,
                amount,
            } => format!(
                ", {sign}{}",
                Shifted(register, shift, Amount::Constant(amount))
            ),
        };
        let base = Name(self.base);
        match self.index {
            Index::Offset => write!(f, "[{base}{offset}]"),
            Index::Pre => write!(f, "[{base}{offset}]!"),
            Index::Post => write!(f, "[{base}]{offset}"),
        }
    }
}

impl Alu {
    fn name(self, compares: bool) -> &'static str {
        match self {
            Self::And if compares => "tst",
            Self::ExclusiveOr if compares => "teq",
            Self::Subtract if compares => "cmp",
            Self::Add if compares => "cmn",
            Self::And => "and",
            Self::ExclusiveOr => "eor",
            Self::Subtract => "sub",
            Self::ReverseSubtract => "rsb",
            Self::Add => "add",
            Self::AddCarry => "adc",
            Self::SubtractCarry => "sbc",
            Self::ReverseSubtractCarry => "rsc",
            Self::Or => "orr",
            Self::BitClear => "bic",
            Self::OrNot => "orn",
        }
    }
}

impl Direction {
    /// The suffix of a multiple transfer, which leaves out going up from
    /// the base itself.
    fn name(self) -> &'static str {
        match (self.up, self.before) {
            (true, false) => "",
            (true, true) => "ib",
            (false, true) => "db",
            (false, false) => "da",
        }
    }
}

/// The suffix of an access of `width` bytes.
fn size(width: u8, signed: bool) -> &'static str {
    match (width, signed) {
        (1, false) => "b",
        (1, true) => "sb",
        (2, false) => "h",
        (2, true) => "sh",
        (8, _) => "d",
        _ => "",
    }
}

fn status_fields(saved: bool, fields: u8) -> String {
    match (saved, fields) {
        (false, 0b1000) => "apsr_nzcvq".to_owned(),
        (false, 0b0100) => "apsr_g".to_owned(),
        (false, 0b1100) => "apsr_nzcvqg".to_owned(),
        _ => {
            let named: String = [(8, 'f'), (4, 's'), (2, 'x'), (1, 'c')]
                .into_iter()
                .filter(|(bit, _)| fields & bit != 0)
                .map(|(_, name)| name)
                .collect();
            format!("{}_{named}", if saved { "spsr" } else { "cpsr" })
        }
    }
}

/// The special registers of the M profile.
/// The name of a special register of the M profile.
pub(super) fn system_register(number: u8) -> Option<&'static str> {
    Some(match number {
        0 => "apsr",
        1 => "iapsr",
        2 => "eapsr",
        3 => "xpsr",
        5 => "ipsr",
        6 => "epsr",
        7 => "iepsr",
        8 => "msp",
        9 => "psp",
        10 => "msplim",
        11 => "psplim",
        16 => "primask",
        17 => "basepri",
        18 => "basepri_max",
        19 => "faultmask",
        20 => "control",
        0x88 => "msp_ns",
        0x89 => "psp_ns",
        0x8a => "msplim_ns",
        0x8b => "psplim_ns",
        0x90 => "primask_ns",
        0x91 => "basepri_ns",
        0x93 => "faultmask_ns",
        0x94 => "control_ns",
        0x98 => "sp_ns",
        _ => return None,
    })
}

fn banked_register(saved: bool, encoding: u8) -> String {
    let mode = |code: u8| match code {
        0 => "irq",
        1 => "svc",
        2 => "abt",
        _ => "und",
    };
    if saved {
        return match encoding {
            0b01110 => "spsr_fiq".to_owned(),
            0b11100 => "spsr_mon".to_owned(),
            0b11110 => "spsr_hyp".to_owned(),
            _ => format!("spsr_{}", mode(encoding >> 1 & 3)),
        };
    }
    match encoding {
        0b00000..=0b00110 => format!("{}_usr", Name(8 + encoding)),
        0b01000..=0b01110 => format!("{}_fiq", Name(encoding)),
        0b11100 | 0b11101 => format!("{}_mon", Name(14 - (encoding & 1))),
        0b11110 => "elr_hyp".to_owned(),
        0b11111 => "sp_hyp".to_owned(),
        _ => format!("{}_{}", Name(14 - (encoding & 1)), mode(encoding >> 1 & 3)),
    }
}

impl Display for Special {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str(&match *self {
            Self::Status { saved, fields } => status_fields(saved, fields),
            Self::Banked { saved, encoding } => banked_register(saved, encoding),
            Self::System { number, mask } => {
                let part = match (number, mask) {
                    (0..=3, 1) => "_g",
                    (0..=3, 2) => "_nzcvq",
                    (0..=3, 3) => "_nzcvqg",
                    _ => "",
                };
                format!("{}{part}", system_register(number).unwrap_or_default())
            }
        })
    }
}

impl Display for media::Status {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::Register(register) => Name(*register).fmt(f),
            Self::Immediate(value) => write!(f, "{value:#x}"),
        }
    }
}

/// The interrupts a CPS names.
fn interrupts(mask: u8) -> String {
    [(4, 'a'), (2, 'i'), (1, 'f')]
        .into_iter()
        .filter(|(bit, _)| mask & bit != 0)
        .map(|(_, name)| name)
        .collect()
}

impl Coprocessor {
    fn name(&self) -> &'static str {
        match self {
            Self::Operation { .. } => "cdp",
            Self::Transfer { load: true, .. } => "mrc",
            Self::Transfer { load: false, .. } => "mcr",
            Self::TransferPair { load: true, .. } => "mrrc",
            Self::TransferPair { load: false, .. } => "mcrr",
            Self::Memory { load: true, .. } => "ldc",
            Self::Memory { load: false, .. } => "stc",
        }
    }
}

impl Display for Coprocessor {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Operation {
                opc1,
                d,
                n,
                m,
                opc2,
            } => write!(f, "{opc1}, c{d}, c{n}, c{m}, {opc2}"),
            Self::Transfer {
                opc1,
                t,
                n,
                m,
                opc2,
                ..
            } => {
                let t = if t == PC {
                    "apsr_nzcv"
                } else {
                    REGISTERS[usize::from(t)]
                };
                write!(f, "{opc1}, {t}, c{n}, c{m}, {opc2}")
            }
            Self::TransferPair { opc1, t, t2, m, .. } => {
                write!(f, "{opc1}, {}, {}, c{m}", Name(t), Name(t2))
            }
            Self::Memory {
                d,
                address,
                option: Some(option),
                ..
            } => write!(f, "c{d}, [{}], {{{option:#x}}}", Name(address.base)),
            Self::Memory { d, address, .. } => write!(f, "c{d}, {address}"),
        }
    }
}

impl Instruction {
    /// The mnemonic without its condition, and the operands, at `pc`.
    fn parts(&self, pc: u64) -> (String, String) {
        let name = |register: u8| Name(register);
        let suffix = |flags: bool| if flags { "s" } else { "" };
        let sign = |signed: bool| if signed { "s" } else { "u" };
        let destination = || format!("{:#x}", self.target(pc).unwrap_or(pc));
        let three = |d, n, m| format!("{}, {}, {}", Name(d), Name(n), Name(m));
        let four = |d, n, m, a| format!("{}, {}", three(d, n, m), Name(a));
        match self.op {
            Op::Alu {
                op,
                d,
                n,
                operand,
                flags,
            } => match d {
                Some(d) => (
                    format!("{}{}", op.name(false), suffix(flags)),
                    format!("{}, {}, {operand}", name(d), name(n)),
                ),
                None => (op.name(true).to_owned(), format!("{}, {operand}", name(n))),
            },
            Op::Move {
                inverted: false,
                d,
                operand:
                    Operand::Register {
                        register,
                        shift,
                        amount,
                    },
                flags,
            } if (shift, amount) != (Shift::Left, Amount::Constant(0)) => {
                let mnemonic = format!("{}{}", shift.name(), suffix(flags));
                let operands = format!("{}, {}", name(d), name(register));
                match amount {
                    _ if shift == Shift::RotateExtend => (mnemonic, operands),
                    Amount::Constant(amount) => (mnemonic, format!("{operands}, {amount:#x}")),
                    Amount::Register(count) => (mnemonic, format!("{operands}, {}", name(count))),
                }
            }
            Op::Move {
                inverted,
                d,
                operand,
                flags,
            } => (
                format!("{}{}", if inverted { "mvn" } else { "mov" }, suffix(flags)),
                format!("{}, {operand}", name(d)),
            ),
            Op::MoveHalf { d, value, top } => (
                if top { "movt" } else { "movw" }.to_owned(),
                format!("{}, {value:#x}", name(d)),
            ),
            Op::ProgramAddress { d, offset } if !self.thumb => (
                if offset < 0 { "sub" } else { "add" }.to_owned(),
                format!("{}, pc, {:#x}", name(d), offset.unsigned_abs()),
            ),
            Op::ProgramAddress { d, offset } => (
                "adr".to_owned(),
                format!(
                    "{}, pc, {}{:#x}",
                    name(d),
                    if offset < 0 { "-" } else { "" },
                    offset.unsigned_abs()
                ),
            ),
            Op::Multiply {
                d,
                n,
                m,
                a,
                subtract,
                flags,
            } => match a {
                None => (format!("mul{}", suffix(flags)), three(d, n, m)),
                Some(a) => (
                    format!("{}{}", if subtract { "mls" } else { "mla" }, suffix(flags)),
                    four(d, n, m, a),
                ),
            },
            Op::MultiplyLong {
                low,
                high,
                n,
                m,
                signed,
                accumulate,
                flags,
            } => {
                let kind = match accumulate {
                    Accumulate::Nothing => "mull",
                    Accumulate::Doubleword => "mlal",
                    Accumulate::Words => "maal",
                };
                (
                    format!("{}{kind}{}", sign(signed), suffix(flags)),
                    four(low, high, n, m),
                )
            }
            Op::HighMultiply {
                d,
                n,
                m,
                a,
                subtract,
                round,
            } => {
                let round = if round { "r" } else { "" };
                match a {
                    None => (format!("smmul{round}"), three(d, n, m)),
                    Some(a) => (
                        format!("smml{}{round}", if subtract { "s" } else { "a" }),
                        four(d, n, m, a),
                    ),
                }
            }
            Op::Divide { d, n, m, signed } => (format!("{}div", sign(signed)), three(d, n, m)),
            Op::Extend {
                d,
                n,
                m,
                rotation,
                width,
                signed,
            } => extension(d, n, m, rotation, size(width, false), signed),
            Op::ExtendPair {
                d,
                n,
                m,
                rotation,
                signed,
            } => extension(d, n, m, rotation, "b16", signed),
            Op::Extract {
                d,
                n,
                start,
                width,
                signed,
            } => (
                format!("{}bfx", sign(signed)),
                format!("{}, {}, {start:#x}, {width:#x}", name(d), name(n)),
            ),
            Op::Insert { d, n, start, width } => match n {
                Some(n) => (
                    "bfi".to_owned(),
                    format!("{}, {}, {start:#x}, {width:#x}", name(d), name(n)),
                ),
                None => (
                    "bfc".to_owned(),
                    format!("{}, {start:#x}, {width:#x}", name(d)),
                ),
            },
            Op::Pack {
                d,
                n,
                m,
                amount,
                top,
            } => {
                let shift = if top {
                    Shift::ArithmeticRight
                } else {
                    Shift::Left
                };
                (
                    if top { "pkhtb" } else { "pkhbt" }.to_owned(),
                    format!(
                        "{}, {}, {}",
                        name(d),
                        name(n),
                        Shifted(m, shift, Amount::Constant(amount))
                    ),
                )
            }
            Op::Reverse { d, m, kind } => (
                match kind {
                    Reversal::Bytes => "rev",
                    Reversal::HalfwordBytes => "rev16",
                    Reversal::SignedHalfword => "revsh",
                    Reversal::Bits => "rbit",
                }
                .to_owned(),
                format!("{}, {}", name(d), name(m)),
            ),
            Op::CountLeadingZeros { d, m } => {
                ("clz".to_owned(), format!("{}, {}", name(d), name(m)))
            }
            Op::Checksum {
                d,
                n,
                m,
                width,
                castagnoli,
            } => (
                format!(
                    "crc32{}{}",
                    if castagnoli { "c" } else { "" },
                    if width == 4 { "w" } else { size(width, false) }
                ),
                three(d, n, m),
            ),
            Op::Transfer {
                load,
                width,
                signed,
                user,
                t,
                address,
            } => {
                let single = matches!(
                    address,
                    Address {
                        base: SP,
                        offset: Offset::Immediate(4),
                        ..
                    }
                ) && width == 4
                    && !user
                    && (load, address.add, address.index)
                        == (load, load, if load { Index::Post } else { Index::Pre });
                if single {
                    return (
                        if load { "pop" } else { "push" }.to_owned(),
                        List(1 << t).to_string(),
                    );
                }
                (
                    format!(
                        "{}{}{}",
                        if load { "ldr" } else { "str" },
                        size(width, signed),
                        if user { "t" } else { "" }
                    ),
                    format!("{}, {address}", name(t)),
                )
            }
            Op::TransferPair {
                load,
                t,
                t2,
                address,
            } => (
                if load { "ldrd" } else { "strd" }.to_owned(),
                format!("{}, {}, {address}", name(t), name(t2)),
            ),
            Op::TransferMultiple {
                load,
                n,
                list,
                direction,
                writeback,
                user,
            } => {
                let user = if user { " ^" } else { "" };
                if n == SP && writeback && (direction.up, direction.before) == (load, !load) {
                    return (
                        if load { "pop" } else { "push" }.to_owned(),
                        format!("{}{user}", List(list)),
                    );
                }
                (
                    format!("{}{}", if load { "ldm" } else { "stm" }, direction.name()),
                    format!(
                        "{}{}, {}{user}",
                        name(n),
                        if writeback { "!" } else { "" },
                        List(list)
                    ),
                )
            }
            Op::Synchronize {
                load,
                exclusive,
                ordered,
                width,
                status,
                t,
                t2,
                n,
                offset,
            } => {
                let mnemonic = format!(
                    "{}{}{}",
                    match (load, ordered) {
                        (true, true) => "lda",
                        (true, false) => "ldr",
                        (false, true) => "stl",
                        (false, false) => "str",
                    },
                    if exclusive { "ex" } else { "" },
                    size(width, false)
                );
                let mut operands = String::new();
                for register in status.into_iter().chain([t]).chain(t2) {
                    operands.push_str(&format!("{}, ", name(register)));
                }
                let offset = if offset == 0 {
                    String::new()
                } else {
                    format!(", {offset:#x}")
                };
                (mnemonic, format!("{operands}[{}{offset}]", name(n)))
            }
            Op::Swap { byte, d, m, n } => (
                if byte { "swpb" } else { "swp" }.to_owned(),
                format!("{}, {}, [{}]", name(d), name(m), name(n)),
            ),
            Op::Branch { .. } => ("b".to_owned(), destination()),
            Op::Call { exchange, .. } => (
                if exchange { "blx" } else { "bl" }.to_owned(),
                destination(),
            ),
            Op::BranchZero { n, nonzero, .. } => (
                if nonzero { "cbnz" } else { "cbz" }.to_owned(),
                format!("{}, {}", name(n), destination()),
            ),
            Op::BranchRegister { m } => ("bx".to_owned(), name(m).to_string()),
            Op::BranchJazelle { m } => ("bxj".to_owned(), name(m).to_string()),
            Op::CallRegister { m } => ("blx".to_owned(), name(m).to_string()),
            Op::BranchTable { n, m, halfwords } => (
                if halfwords { "tbh" } else { "tbb" }.to_owned(),
                format!(
                    "[{}, {}]",
                    name(n),
                    Shifted(m, Shift::Left, Amount::Constant(halfwords.into()))
                ),
            ),
            Op::IfThen { condition, mask } => {
                let last = mask.trailing_zeros();
                let rest: String = (last + 1..4)
                    .rev()
                    .map(|bit| {
                        if mask >> bit & 1 == condition & 1 {
                            't'
                        } else {
                            'e'
                        }
                    })
                    .collect();
                (
                    format!("it{rest}"),
                    Cond::from_code(condition)
                        .map_or("al", condition_name)
                        .to_owned(),
                )
            }
            Op::Hint(kind) => match kind {
                0 => ("nop".to_owned(), String::new()),
                1 => ("yield".to_owned(), String::new()),
                2 => ("wfe".to_owned(), String::new()),
                3 => ("wfi".to_owned(), String::new()),
                4 => ("sev".to_owned(), String::new()),
                5 => ("sevl".to_owned(), String::new()),
                16 => ("esb".to_owned(), String::new()),
                20 => ("csdb".to_owned(), String::new()),
                0xf0.. => ("dbg".to_owned(), format!("{:#x}", kind & 15)),
                _ => ("hint".to_owned(), format!("{kind:#x}")),
            },
            Op::Preload {
                code,
                write,
                address,
            } => (
                match (code, write) {
                    (true, _) => "pli",
                    (_, true) => "pldw",
                    _ => "pld",
                }
                .to_owned(),
                address.to_string(),
            ),
            Op::Barrier { kind, option } => {
                let mnemonic = match kind {
                    Barrier::Memory => "dmb",
                    Barrier::Synchronization => "dsb",
                    Barrier::Instruction => "isb",
                };
                let domain = ["osh", "nsh", "ish", "sy"][usize::from(option >> 2)];
                let operand = match option & 3 {
                    _ if kind == Barrier::Instruction && option != 15 => format!("{option:#x}"),
                    0 => format!("{option:#x}"),
                    1 if option == 13 => "ld".to_owned(),
                    1 => format!("{domain}ld"),
                    2 if option == 14 => "st".to_owned(),
                    2 => format!("{domain}st"),
                    _ => domain.to_owned(),
                };
                (mnemonic.to_owned(), operand)
            }
            Op::ClearExclusive => ("clrex".to_owned(), String::new()),
            Op::Breakpoint(value) => ("bkpt".to_owned(), format!("{value:#x}")),
            Op::Undefined(value) => ("udf".to_owned(), format!("{value:#x}")),
            Op::SupervisorCall(value) => ("svc".to_owned(), format!("{value:#x}")),
            Op::HypervisorCall(value) => ("hvc".to_owned(), format!("{value:#x}")),
            Op::MonitorCall(value) => ("smc".to_owned(), format!("{value:#x}")),
            Op::ExceptionReturn { offset: 0 } => ("eret".to_owned(), String::new()),
            Op::ExceptionReturn { offset } => ("subs".to_owned(), format!("pc, lr, {offset:#x}")),
            Op::ReturnFromException {
                n,
                direction,
                writeback,
            } => (
                format!("rfe{}", direction.name()),
                format!("{}{}", name(n), if writeback { "!" } else { "" }),
            ),
            Op::StoreReturnState {
                mode,
                direction,
                writeback,
            } => (
                format!("srs{}", direction.name()),
                format!("sp{}, {mode:#x}", if writeback { "!" } else { "" }),
            ),
            Op::SetEndian { big } => (
                "setend".to_owned(),
                if big { "be" } else { "le" }.to_owned(),
            ),
            Op::ChangeState { enable, mask, mode } => {
                let mnemonic = match enable {
                    Some(true) => "cpsie",
                    Some(false) => "cpsid",
                    None => "cps",
                };
                let mode = mode.map(|mode| format!("{mode:#x}"));
                let operands: Vec<String> = enable
                    .map(|_| interrupts(mask))
                    .into_iter()
                    .chain(mode)
                    .collect();
                (mnemonic.to_owned(), operands.join(", "))
            }
            Op::ReadSpecial { d, source } => {
                let source = match source {
                    Special::Status { saved: false, .. } => "cpsr".to_owned(),
                    Special::Status { saved: true, .. } => "spsr".to_owned(),
                    other => other.to_string(),
                };
                ("mrs".to_owned(), format!("{}, {source}", name(d)))
            }
            Op::WriteSpecial { to, source } => ("msr".to_owned(), format!("{to}, {source}")),
            Op::Coprocessor {
                number,
                second,
                operation,
            } => {
                let long = matches!(operation, Coprocessor::Memory { long: true, .. });
                (
                    format!(
                        "{}{}{}",
                        operation.name(),
                        if second { "2" } else { "" },
                        if long { "l" } else { "" }
                    ),
                    format!("p{number}, {operation}"),
                )
            }
            Op::Media(instruction) => split(&instruction),
            Op::Float(instruction) => split(&instruction),
            Op::Simd(instruction) => split(&instruction),
        }
    }

    /// Whether the assembler marks the instruction as the 32-bit form of
    /// one that also has 16 bits.
    fn wide(&self) -> bool {
        self.thumb
            && self.size == 4
            && match &self.op {
                Op::Alu {
                    op,
                    d,
                    operand: Operand::Immediate { .. },
                    ..
                } => {
                    matches!(op, Alu::Subtract)
                        || (d.is_some() && matches!(op, Alu::Add | Alu::ReverseSubtract))
                }
                Op::Alu { op, d, .. } => {
                    !matches!(op, Alu::OrNot | Alu::ReverseSubtract)
                        && (d.is_some() || *op != Alu::ExclusiveOr)
                }
                Op::Move {
                    inverted,
                    operand: Operand::Immediate { .. },
                    ..
                } => !inverted,
                Op::Move {
                    operand: Operand::Register { shift, .. },
                    ..
                } => *shift != Shift::RotateExtend,
                Op::Branch { .. }
                | Op::Extend { n: None, .. }
                | Op::ProgramAddress { .. }
                | Op::Hint(0..=4)
                | Op::Undefined(_)
                | Op::TransferMultiple { .. } => true,
                Op::Reverse { kind, .. } => *kind != Reversal::Bits,
                // The 16-bit forms take no index away and change no base.
                Op::Transfer { user, address, .. } => {
                    !user
                        && matches!(address.index, Index::Offset)
                        && address.constant().is_none_or(|offset| offset >= 0)
                }
                _ => false,
            }
    }
}

fn extension(
    d: u8,
    n: Option<u8>,
    m: u8,
    rotation: u8,
    kind: &str,
    signed: bool,
) -> (String, String) {
    let signed = if signed { "s" } else { "u" };
    let rotated = Shifted(m, Shift::Rotate, Amount::Constant(rotation));
    let source = if rotation == 0 {
        Name(m).to_string()
    } else {
        rotated.to_string()
    };
    match n {
        Some(n) => (
            format!("{signed}xta{kind}"),
            format!("{}, {}, {source}", Name(d), Name(n)),
        ),
        None => (
            format!("{signed}xt{kind}"),
            format!("{}, {source}", Name(d)),
        ),
    }
}

fn split(instruction: &impl Display) -> (String, String) {
    let text = instruction.to_string();
    match text.split_once(' ') {
        Some((mnemonic, operands)) => (mnemonic.to_owned(), operands.to_owned()),
        None => (text, String::new()),
    }
}

fn condition_name(condition: Cond) -> &'static str {
    match condition {
        Cond::Eq => "eq",
        Cond::Ne => "ne",
        Cond::Cs => "hs",
        Cond::Cc => "lo",
        Cond::Mi => "mi",
        Cond::Pl => "pl",
        Cond::Vs => "vs",
        Cond::Vc => "vc",
        Cond::Hi => "hi",
        Cond::Ls => "ls",
        Cond::Ge => "ge",
        Cond::Lt => "lt",
        Cond::Gt => "gt",
        Cond::Le => "le",
    }
}

impl Instruction {
    /// The instruction as the assembler takes it, at `pc`.
    pub fn text(&self, pc: u64) -> String {
        let (mnemonic, operands) = self.parts(pc);
        let condition = self.condition.map_or("", condition_name);
        // The type of a vector instruction's elements follows the condition.
        let (name, elements) = match mnemonic.split_once('.') {
            Some((name, elements)) => (name, format!(".{elements}")),
            None => (mnemonic.as_str(), String::new()),
        };
        let wide = if self.wide() { ".w" } else { "" };
        let separator = if operands.is_empty() { "" } else { " " };
        format!("{name}{condition}{wide}{elements}{separator}{operands}")
    }
}
