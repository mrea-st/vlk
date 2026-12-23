//! The A32 encodings.

use super::{
    Accumulate, Address, Alu, Amount, Direction, Index, Offset, Op, Operand, PC, Reversal, Shift,
    Special, barrier, bit, change_state, coprocessor, float, immediate_shift, media, register,
    signed, simd,
};

pub(super) fn decode(word: u32) -> Option<Op> {
    if word >> 28 == 15 {
        return unconditional(word);
    }
    match word >> 25 & 7 {
        0b000 if bit(word, 4) && bit(word, 7) => {
            if word >> 5 & 3 != 0 {
                extra_transfer(word)
            } else if bit(word, 24) {
                synchronize(word)
            } else {
                multiply(word)
            }
        }
        0b000 if word >> 23 & 3 == 0b10 && !bit(word, 20) => media::decode(word, false)
            .map(Op::Media)
            .or_else(|| miscellaneous(word)),
        0b000 => data_processing(word, register_operand(word)?),
        0b001 if word >> 23 & 3 == 0b10 && !bit(word, 20) => wide_immediate(word),
        0b001 => data_processing(word, immediate_operand(word)),
        0b010 => transfer(word, Offset::Immediate(word as u16 & 0xfff)),
        0b011 if !bit(word, 4) => {
            let (shift, amount) = immediate_shift(word >> 5, word >> 7 & 31);
            let register = register(word, 0);
            (register != PC).then_some(())?;
            transfer(
                word,
                Offset::Register {
                    register,
                    shift,
                    amount,
                },
            )
        }
        0b011 => media::decode(word, false)
            .map(Op::Media)
            .or_else(|| packed(word)),
        0b100 => transfer_multiple(word),
        0b101 => {
            let offset = signed(word << 2, 26);
            Some(if bit(word, 24) {
                Op::Call {
                    offset,
                    exchange: false,
                }
            } else {
                Op::Branch { offset }
            })
        }
        0b111 if bit(word, 24) => Some(Op::SupervisorCall(word & 0xff_ffff)),
        _ => simd::decode(word, false)
            .map(Op::Simd)
            .or_else(|| float::decode(word, false).map(Op::Float))
            .or_else(|| coprocessor(word, false)),
    }
}

fn register_operand(word: u32) -> Option<Operand> {
    let m = register(word, 0);
    if !bit(word, 4) {
        let (shift, amount) = immediate_shift(word >> 5, word >> 7 & 31);
        return Some(Operand::shifted(m, shift, amount));
    }
    let count = register(word, 8);
    let shift = match word >> 5 & 3 {
        0 => Shift::Left,
        1 => Shift::Right,
        2 => Shift::ArithmeticRight,
        _ => Shift::Rotate,
    };
    // No operand of a shift by a register may be the program counter.
    let fields = [register(word, 12), register(word, 16), m, count];
    (!fields.contains(&PC)).then_some(Operand::Register {
        register: m,
        shift,
        amount: Amount::Register(count),
    })
}

/// An eight-bit value rotated right by twice a four-bit count.
fn expanded(word: u32) -> (u32, Option<bool>) {
    let rotation = (word >> 8 & 15) * 2;
    let value = (word & 0xff).rotate_right(rotation);
    (value, (rotation != 0).then_some(bit(value, 31)))
}

fn immediate_operand(word: u32) -> Operand {
    let (value, carry) = expanded(word);
    Operand::Immediate { value, carry }
}

fn data_processing(word: u32, operand: Operand) -> Option<Op> {
    let (n, d, flags) = (register(word, 16), register(word, 12), bit(word, 20));
    let code = word >> 21 & 15;
    let op = match code {
        0 | 8 => Alu::And,
        1 | 9 => Alu::ExclusiveOr,
        2 | 10 => Alu::Subtract,
        3 => Alu::ReverseSubtract,
        4 | 11 => Alu::Add,
        5 => Alu::AddCarry,
        6 => Alu::SubtractCarry,
        7 => Alu::ReverseSubtractCarry,
        12 => Alu::Or,
        14 => Alu::BitClear,
        // MOV and MVN, whose first operand field is zero.
        _ => {
            return (n == 0).then_some(Op::Move {
                inverted: code == 15,
                d,
                operand,
                flags,
            });
        }
    };
    if matches!(code, 8..=11) {
        return (d == 0).then_some(Op::Alu {
            op,
            d: None,
            n,
            operand,
            flags,
        });
    }
    if let Operand::Immediate { value, .. } = operand
        && n == PC
        && !flags
        && matches!(op, Alu::Add | Alu::Subtract)
    {
        return Some(Op::ProgramAddress {
            d,
            offset: if op == Alu::Add {
                value as i32
            } else {
                (value as i32).wrapping_neg()
            },
        });
    }
    Some(Op::Alu {
        op,
        d: Some(d),
        n,
        operand,
        flags,
    })
}

/// MOVW, MOVT, MSR of an immediate and the hints, in place of the compares
/// that would not set the flags.
fn wide_immediate(word: u32) -> Option<Op> {
    let d = register(word, 12);
    let value = (word >> 4 & 0xf000 | word & 0xfff) as u16;
    match word >> 20 & 15 {
        code @ (0b0000 | 0b0100) => (d != PC).then_some(Op::MoveHalf {
            d,
            value,
            top: code != 0,
        }),
        code => {
            if d != PC {
                return None;
            }
            let (saved, fields) = (code == 0b0110, register(word, 16));
            if fields == 0 {
                return (!saved && word & 0xf00 == 0).then_some(Op::Hint(word as u8));
            }
            media::decode(word, false)
                .map(Op::Media)
                .or(Some(Op::WriteSpecial {
                    to: Special::Status { saved, fields },
                    source: media::Status::Immediate(expanded(word).0),
                }))
        }
    }
}

fn miscellaneous(word: u32) -> Option<Op> {
    let (d, m) = (register(word, 12), register(word, 0));
    let kind = word >> 21 & 3;
    let always = word >> 28 == 14;
    let immediate = (word >> 4 & 0xfff0 | word & 15) as u16;
    match word >> 4 & 15 {
        0 => {
            let saved = bit(word, 22);
            let fields = register(word, 16);
            let special = match word >> 8 & 15 {
                0 => (fields != 0).then_some(Special::Status { saved, fields }),
                2 | 3 => Special::banked(saved, (word >> 4 & 0x10) as u8 | fields),
                _ => None,
            }?;
            if kind & 1 == 0 {
                let whole = !matches!(special, Special::Status { .. }) || fields == 15;
                (d != PC && m == 0 && whole).then_some(Op::ReadSpecial { d, source: special })
            } else {
                (m != PC && d == PC).then_some(Op::WriteSpecial {
                    to: special,
                    source: media::Status::Register(m),
                })
            }
        }
        1 if kind == 1 && word & 0xf_ff00 == 0xf_ff00 => Some(Op::BranchRegister { m }),
        1 if kind == 3 && word & 0xf_0f00 == 0xf_0f00 => {
            (d != PC && m != PC).then_some(Op::CountLeadingZeros { d, m })
        }
        2 if kind == 1 && word & 0xf_ff00 == 0xf_ff00 => {
            (m != PC).then_some(Op::BranchJazelle { m })
        }
        3 if kind == 1 && word & 0xf_ff00 == 0xf_ff00 => {
            (m != PC).then_some(Op::CallRegister { m })
        }
        4 if kind != 3 && word & 0xd00 == 0 && always => {
            let n = register(word, 16);
            (![d, n, m].contains(&PC)).then_some(Op::Checksum {
                d,
                n,
                m,
                width: 1 << kind,
                castagnoli: bit(word, 9),
            })
        }
        6 if kind == 3 && word & 0xf_ff0f == 0xe => Some(Op::ExceptionReturn { offset: 0 }),
        7 => match kind {
            1 if always => Some(Op::Breakpoint(immediate)),
            2 if always => Some(Op::HypervisorCall(immediate)),
            3 if word & 0xf_ff00 == 0 => Some(Op::MonitorCall(m)),
            _ => None,
        },
        _ => None,
    }
}

fn multiply(word: u32) -> Option<Op> {
    // The destination or high word is in bits 19 to 16, the addend or low
    // word in bits 15 to 12.
    let (d, a, m, n) = (
        register(word, 16),
        register(word, 12),
        register(word, 8),
        register(word, 0),
    );
    let flags = bit(word, 20);
    let code = word >> 21 & 7;
    if [d, a, m, n].contains(&PC) {
        return None;
    }
    let long = |signed, accumulate| {
        (d != a).then_some(Op::MultiplyLong {
            low: a,
            high: d,
            n,
            m,
            signed,
            accumulate,
            flags,
        })
    };
    match code {
        0 if a == 0 => Some(Op::Multiply {
            d,
            n,
            m,
            a: None,
            subtract: false,
            flags,
        }),
        1 => Some(Op::Multiply {
            d,
            n,
            m,
            a: Some(a),
            subtract: false,
            flags,
        }),
        2 if !flags => long(false, Accumulate::Words),
        3 if !flags => Some(Op::Multiply {
            d,
            n,
            m,
            a: Some(a),
            subtract: true,
            flags,
        }),
        4 => long(false, Accumulate::Nothing),
        5 => long(false, Accumulate::Doubleword),
        6 => long(true, Accumulate::Nothing),
        7 => long(true, Accumulate::Doubleword),
        _ => None,
    }
}

/// SWP, the exclusive accesses, and the acquiring and releasing ones.
fn synchronize(word: u32) -> Option<Op> {
    let (n, high, low) = (register(word, 16), register(word, 12), register(word, 0));
    if !bit(word, 23) {
        return (word >> 20 & 3 == 0
            && word & 0xf00 == 0
            && ![n, high, low].contains(&PC)
            && n != high
            && n != low)
            .then_some(Op::Swap {
                byte: bit(word, 22),
                d: high,
                m: low,
                n,
            });
    }
    let load = bit(word, 20);
    let (exclusive, ordered) = match word >> 8 & 15 {
        0b1100 => (false, true),
        0b1110 => (true, true),
        0b1111 => (true, false),
        _ => return None,
    };
    let (width, pair) = match word >> 21 & 3 {
        0 => (4, false),
        1 => (8, true),
        2 => (1, false),
        _ => (2, false),
    };
    if pair && !exclusive {
        return None;
    }
    let t = if load { high } else { low };
    let status = match (load, exclusive) {
        (true, _) if low != PC => return None,
        (false, false) if high != PC => return None,
        (false, true) => Some(high),
        _ => None,
    };
    let t2 = pair.then_some(t + 1);
    ((t2.is_none() || t & 1 == 0) && accessible(t, t2, n, status)).then_some(Op::Synchronize {
        load,
        exclusive,
        ordered,
        width,
        status,
        t,
        t2,
        n,
        offset: 0,
    })
}

/// Transfers of halfwords, signed bytes and doublewords.
fn extra_transfer(word: u32) -> Option<Op> {
    let t = register(word, 12);
    let offset = if bit(word, 22) {
        Offset::Immediate((word >> 4 & 0xf0 | word & 15) as u16)
    } else {
        let register = register(word, 0);
        if word & 0xf00 != 0 || register == PC {
            return None;
        }
        Offset::Register {
            register,
            shift: Shift::Left,
            amount: 0,
        }
    };
    let (address, user) = address(word, offset);
    let wback = address.writes_back();
    let load = bit(word, 20);
    let kind = word >> 5 & 3;
    if !load && kind != 1 {
        let load = kind == 2;
        let t2 = t + 1;
        let index = match offset {
            Offset::Register { register, .. } => Some(register),
            Offset::Immediate(_) => None,
        };
        if t & 1 != 0
            || t2 == PC
            || user
            || (wback && [t, t2, PC].contains(&address.base))
            || (load && index.is_some_and(|m| m == t || m == t2))
        {
            return None;
        }
        return Some(Op::TransferPair {
            load,
            t,
            t2,
            address,
        });
    }
    if t == PC || (wback && [t, PC].contains(&address.base)) {
        return None;
    }
    Some(Op::Transfer {
        load,
        width: if kind == 2 { 1 } else { 2 },
        signed: kind != 1,
        user,
        t,
        address,
    })
}

/// The address form the P, U and W bits give, and whether the access is
/// one of user mode.
fn address(word: u32, offset: Offset) -> (Address, bool) {
    let (before, writeback) = (bit(word, 24), bit(word, 21));
    (
        Address {
            base: register(word, 16),
            offset,
            add: bit(word, 23),
            index: Index::of([before, writeback]),
        },
        !before && writeback,
    )
}

fn transfer(word: u32, offset: Offset) -> Option<Op> {
    let t = register(word, 12);
    let (address, user) = address(word, offset);
    let byte = bit(word, 22);
    let unpredictable = (address.writes_back() && [t, PC].contains(&address.base))
        || (t == PC && (byte || (user && bit(word, 20))));
    (!unpredictable).then_some(Op::Transfer {
        load: bit(word, 20),
        width: if byte { 1 } else { 4 },
        signed: false,
        user,
        t,
        address,
    })
}

fn transfer_multiple(word: u32) -> Option<Op> {
    let n = register(word, 16);
    let list = word as u16;
    let (load, writeback, user) = (bit(word, 20), bit(word, 21), bit(word, 22));
    // The registers of user mode come without writeback, unless the load
    // also returns from an exception.
    let unpredictable = n == PC
        || list == 0
        || (writeback && load && list >> n & 1 != 0)
        || (user && writeback && !(load && list >> PC & 1 != 0));
    (!unpredictable).then_some(Op::TransferMultiple {
        load,
        n,
        list,
        direction: direction(word),
        writeback,
        user,
    })
}

fn direction(word: u32) -> Direction {
    Direction {
        up: bit(word, 23),
        before: bit(word, 24),
    }
}

/// The media instructions that only move, extend, reverse, divide or
/// multiply whole registers.
fn packed(word: u32) -> Option<Op> {
    let (n, d, s, m) = (
        register(word, 16),
        register(word, 12),
        register(word, 8),
        register(word, 0),
    );
    let some = |register: u8| (register != PC).then_some(register);
    match word >> 20 & 0x1f {
        0b01000 if !bit(word, 5) => {
            let top = bit(word, 6);
            let amount = (word >> 7 & 31) as u8;
            (![d, n, m].contains(&PC)).then_some(Op::Pack {
                d,
                n,
                m,
                amount: if top && amount == 0 { 32 } else { amount },
                top,
            })
        }
        code @ 0b01000..=0b01111 if word & 0x3f0 == 0x070 => {
            if d == PC || m == PC {
                return None;
            }
            let rotation = (word >> 10 & 3) as u8 * 8;
            let signed = code & 4 == 0;
            match code & 3 {
                0 => Some(Op::ExtendPair {
                    d,
                    n: some(n),
                    m,
                    rotation,
                    signed,
                }),
                1 => None,
                width => Some(Op::Extend {
                    d,
                    n: some(n),
                    m,
                    rotation,
                    width: width as u8 - 1,
                    signed,
                }),
            }
        }
        code @ (0b01011 | 0b01111) if word & 0xf_0f70 == 0xf_0f30 => {
            if d == PC || m == PC {
                return None;
            }
            let kind = match (code & 4 != 0, bit(word, 7)) {
                (false, false) => Reversal::Bytes,
                (false, true) => Reversal::HalfwordBytes,
                (true, false) => Reversal::Bits,
                (true, true) => Reversal::SignedHalfword,
            };
            Some(Op::Reverse { d, m, kind })
        }
        // Here the destination is in bits 19 to 16.
        code @ (0b10001 | 0b10011) if word & 0xf0f0 == 0xf010 => (![n, s, m].contains(&PC))
            .then_some(Op::Divide {
                d: n,
                n: m,
                m: s,
                signed: code & 2 == 0,
            }),
        0b10101 if matches!(word >> 6 & 3, 0 | 3) => {
            let subtract = bit(word, 6);
            if [n, s, m].contains(&PC) || (subtract && d == PC) {
                return None;
            }
            Some(Op::HighMultiply {
                d: n,
                n: m,
                m: s,
                a: some(d),
                subtract,
                round: bit(word, 5),
            })
        }
        code @ (0b11010 | 0b11011 | 0b11110 | 0b11111) if word >> 5 & 3 == 2 => {
            let (start, width) = ((word >> 7 & 31) as u8, (word >> 16 & 31) as u8 + 1);
            (d != PC && m != PC && start + width <= 32).then_some(Op::Extract {
                d,
                n: m,
                start,
                width,
                signed: code & 4 == 0,
            })
        }
        0b11100 | 0b11101 if word >> 5 & 3 == 0 => {
            let (start, end) = (word >> 7 & 31, word >> 16 & 31);
            (d != PC && end >= start).then(|| Op::Insert {
                d,
                n: some(m),
                start: start as u8,
                width: (end - start + 1) as u8,
            })
        }
        0b11111 if word >> 5 & 7 == 7 && word >> 28 == 14 => {
            Some(Op::Undefined((word >> 4 & 0xfff0 | word & 15) as u16))
        }
        _ => None,
    }
}

fn unconditional(word: u32) -> Option<Op> {
    let vector = || {
        simd::decode(word, false)
            .map(Op::Simd)
            .or_else(|| float::decode(word, false).map(Op::Float))
    };
    let n = register(word, 16);
    match word >> 24 & 15 {
        0b0000 => return privileged(word),
        0b0101 if word & 0x0fff_ff00 == 0x057f_f000 => {
            let option = (word & 15) as u8;
            return match word >> 4 & 15 {
                1 => (option == 15).then_some(Op::ClearExclusive),
                kind => barrier(kind, option),
            };
        }
        0b0100..=0b0111 if word & 0x0030_f000 == 0x0010_f000 => {
            let offset = if !bit(word, 25) {
                Offset::Immediate(word as u16 & 0xfff)
            } else if bit(word, 4) || register(word, 0) == PC {
                return None;
            } else {
                let (shift, amount) = immediate_shift(word >> 5, word >> 7 & 31);
                Offset::Register {
                    register: register(word, 0),
                    shift,
                    amount,
                }
            };
            let code = !bit(word, 24);
            let read = bit(word, 22);
            if (code && !read) || (n == PC && (bit(word, 25) || !read)) {
                return None;
            }
            return Some(Op::Preload {
                code,
                write: !read,
                address: Address {
                    base: n,
                    offset,
                    add: bit(word, 23),
                    index: Index::Offset,
                },
            });
        }
        0b1000 | 0b1001 => {
            let (direction, writeback) = (direction(word), bit(word, 21));
            if bit(word, 22) && !bit(word, 20) && word & 0xf_ffe0 == 0xd_0500 {
                return Some(Op::StoreReturnState {
                    mode: (word & 31) as u8,
                    direction,
                    writeback,
                });
            }
            return (!bit(word, 22) && bit(word, 20) && word & 0xffff == 0x0a00 && n != PC)
                .then_some(Op::ReturnFromException {
                    n,
                    direction,
                    writeback,
                });
        }
        0b1010 | 0b1011 => {
            return Some(Op::Call {
                offset: signed(word << 2, 26) | (word >> 23 & 2) as i32,
                exchange: true,
            });
        }
        _ => {}
    }
    vector().or_else(|| coprocessor(word, true))
}

/// CPS and SETEND.
fn privileged(word: u32) -> Option<Op> {
    if word & 0x0fff_fdff == 0x0101_0000 {
        return Some(Op::SetEndian { big: bit(word, 9) });
    }
    if word & 0x0ff1_fe20 != 0x0100_0000 {
        return None;
    }
    let (enable, mask, mode) = (word >> 18 & 3, (word >> 6 & 7) as u8, (word & 31) as u8);
    change_state(enable, mask, mode, bit(word, 17))
}

/// Whether an exclusive or ordered access may use its registers.
pub(super) fn accessible(t: u8, t2: Option<u8>, n: u8, status: Option<u8>) -> bool {
    ![Some(t), t2, Some(n), status].contains(&Some(PC))
        && status.is_none_or(|status| ![Some(t), t2, Some(n)].contains(&Some(status)))
}
