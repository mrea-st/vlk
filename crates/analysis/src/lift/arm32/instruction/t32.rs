//! The T32 encodings, of 16 bits and of 32 with the first halfword on top.

use super::{
    Accumulate, Address, Alu, Amount, Cond, Direction, Index, Offset, Op, Operand, PC, Reversal,
    SP, Shift, Special, StateChange, a32, barrier, bit, change_state, coprocessor, float,
    immediate_shift, media, register, signed, simd,
};

fn low(word: u32, shift: u32) -> u8 {
    (word >> shift & 7) as u8
}

fn transfer(load: bool, (width, signed): (u8, bool), t: u8, base: u8, offset: Offset) -> Op {
    Op::Transfer {
        load,
        width,
        signed,
        user: false,
        t,
        address: Address {
            base,
            offset,
            add: true,
            index: Index::Offset,
        },
    }
}

/// A 16-bit instruction; `flags` is what those that set the flags only
/// outside an IT block do here.
pub(super) fn narrow(half: u16, flags: bool) -> Option<Op> {
    let word = u32::from(half);
    let (d, n, m) = (low(word, 0), low(word, 3), low(word, 6));
    let imm5 = (word >> 6 & 31) as u8;
    let imm8 = word & 0xff;
    let high = low(word, 8);
    let alu = |op, d, n, operand, flags| Op::Alu {
        op,
        d,
        n,
        operand,
        flags,
    };
    let set = |d, operand| Op::Move {
        inverted: false,
        d,
        operand,
        flags,
    };
    let scaled = |scale: u8| Offset::Immediate(u16::from(imm5) * u16::from(scale));
    Some(match word >> 11 {
        kind @ 0b00000..=0b00010 => {
            let (shift, amount) = immediate_shift(kind, word >> 6 & 31);
            // MOVS of a register is not allowed in an IT block.
            if (shift, amount) == (Shift::Left, 0) && !flags {
                return None;
            }
            set(d, Operand::shifted(n, shift, amount))
        }
        0b00011 => {
            let operand = if bit(word, 10) {
                Operand::immediate(u32::from(m))
            } else {
                Operand::register(m)
            };
            let op = if bit(word, 9) {
                Alu::Subtract
            } else {
                Alu::Add
            };
            alu(op, Some(d), n, operand, flags)
        }
        0b00100 => set(high, Operand::immediate(imm8)),
        0b00101 => alu(Alu::Subtract, None, high, Operand::immediate(imm8), true),
        0b00110 => alu(Alu::Add, Some(high), high, Operand::immediate(imm8), flags),
        0b00111 => alu(
            Alu::Subtract,
            Some(high),
            high,
            Operand::immediate(imm8),
            flags,
        ),
        0b01000 if !bit(word, 10) => {
            let m = n;
            let operand = Operand::register(m);
            let shifted = |shift| {
                set(
                    d,
                    Operand::Register {
                        register: d,
                        shift,
                        amount: Amount::Register(m),
                    },
                )
            };
            match word >> 6 & 15 {
                0 => alu(Alu::And, Some(d), d, operand, flags),
                1 => alu(Alu::ExclusiveOr, Some(d), d, operand, flags),
                2 => shifted(Shift::Left),
                3 => shifted(Shift::Right),
                4 => shifted(Shift::ArithmeticRight),
                5 => alu(Alu::AddCarry, Some(d), d, operand, flags),
                6 => alu(Alu::SubtractCarry, Some(d), d, operand, flags),
                7 => shifted(Shift::Rotate),
                8 => alu(Alu::And, None, d, operand, true),
                9 => alu(
                    Alu::ReverseSubtract,
                    Some(d),
                    m,
                    Operand::immediate(0),
                    flags,
                ),
                10 => alu(Alu::Subtract, None, d, operand, true),
                11 => alu(Alu::Add, None, d, operand, true),
                12 => alu(Alu::Or, Some(d), d, operand, flags),
                13 => Op::Multiply {
                    d,
                    n: m,
                    m: d,
                    a: None,
                    subtract: false,
                    flags,
                },
                14 => alu(Alu::BitClear, Some(d), d, operand, flags),
                _ => Op::Move {
                    inverted: true,
                    d,
                    operand,
                    flags,
                },
            }
        }
        0b01000 => {
            let d = d | (word >> 4 & 8) as u8;
            let m = register(word, 3);
            match word >> 8 & 3 {
                0 => {
                    if d == PC && m == PC {
                        return None;
                    }
                    alu(Alu::Add, Some(d), d, Operand::register(m), false)
                }
                1 => {
                    if (d < 8 && m < 8) || d == PC || m == PC {
                        return None;
                    }
                    alu(Alu::Subtract, None, d, Operand::register(m), true)
                }
                2 => Op::Move {
                    inverted: false,
                    d,
                    operand: Operand::register(m),
                    flags: false,
                },
                _ if word & 7 != 0 => return None,
                _ if !bit(word, 7) => Op::BranchRegister { m },
                _ if m == PC => return None,
                _ => Op::CallRegister { m },
            }
        }
        0b01001 => transfer(
            true,
            (4, false),
            high,
            PC,
            Offset::Immediate(imm8 as u16 * 4),
        ),
        0b01010 | 0b01011 => {
            let (load, width, signed) = match word >> 9 & 7 {
                0 => (false, 4, false),
                1 => (false, 2, false),
                2 => (false, 1, false),
                3 => (true, 1, true),
                4 => (true, 4, false),
                5 => (true, 2, false),
                6 => (true, 1, false),
                _ => (true, 2, true),
            };
            let offset = Offset::Register {
                register: m,
                shift: Shift::Left,
                amount: 0,
            };
            transfer(load, (width, signed), d, n, offset)
        }
        kind @ 0b01100..=0b10001 => {
            let width = [4, 1, 2][(kind as usize - 12) / 2];
            transfer(bit(word, 11), (width, false), d, n, scaled(width))
        }
        0b10010 | 0b10011 => transfer(
            bit(word, 11),
            (4, false),
            high,
            SP,
            Offset::Immediate(imm8 as u16 * 4),
        ),
        0b10100 => Op::ProgramAddress {
            d: high,
            offset: imm8 as i32 * 4,
        },
        0b10101 => alu(
            Alu::Add,
            Some(high),
            SP,
            Operand::immediate(imm8 * 4),
            false,
        ),
        0b10110 | 0b10111 => return narrow_miscellaneous(word),
        0b11000 | 0b11001 => {
            let load = bit(word, 11);
            if imm8 == 0 {
                return None;
            }
            Op::TransferMultiple {
                load,
                n: high,
                list: imm8 as u16,
                direction: Direction {
                    up: true,
                    before: false,
                },
                writeback: !load || imm8 >> high & 1 == 0,
                user: false,
            }
        }
        0b11010 | 0b11011 => match word >> 8 & 15 {
            14 => Op::Undefined(imm8 as u16),
            15 => Op::SupervisorCall(imm8),
            _ => Op::Branch {
                offset: signed(imm8 << 1, 9),
            },
        },
        0b11100 => Op::Branch {
            offset: signed(word << 1, 12),
        },
        _ => return None,
    })
}

fn narrow_miscellaneous(word: u32) -> Option<Op> {
    let (d, m) = (low(word, 0), low(word, 3));
    let list = (word & 0xff) as u16;
    let extend = |width, signed| Op::Extend {
        d,
        n: None,
        m,
        rotation: 0,
        width,
        signed,
    };
    let reverse = |kind| Op::Reverse { d, m, kind };
    Some(match word >> 8 & 15 {
        0b0000 => Op::Alu {
            op: if bit(word, 7) {
                Alu::Subtract
            } else {
                Alu::Add
            },
            d: Some(SP),
            n: SP,
            operand: Operand::immediate((word & 0x7f) * 4),
            flags: false,
        },
        0b0001 | 0b0011 | 0b1001 | 0b1011 => Op::BranchZero {
            n: d,
            nonzero: bit(word, 11),
            offset: ((word >> 3 & 31) << 1 | (word >> 9 & 1) << 6) as i32,
        },
        0b0010 => match word >> 6 & 3 {
            0 => extend(2, true),
            1 => extend(1, true),
            2 => extend(2, false),
            _ => extend(1, false),
        },
        0b0100 | 0b0101 | 0b1100 | 0b1101 => {
            let load = bit(word, 11);
            let link = if load { 15 } else { 14 };
            let list = list | ((word >> 8 & 1) as u16 * (1 << link));
            if list == 0 {
                return None;
            }
            Op::TransferMultiple {
                load,
                n: SP,
                list,
                direction: Direction {
                    up: load,
                    before: !load,
                },
                writeback: true,
                user: false,
            }
        }
        0b0110 if word & 0xf7 == 0x50 => Op::SetEndian { big: bit(word, 3) },
        0b0110 if word & 0xe8 == 0x60 && word & 7 != 0 => Op::ChangeState(StateChange {
            enable: Some(!bit(word, 4)),
            mask: (word & 7) as u8,
            mode: None,
        }),
        0b1010 => match word >> 6 & 3 {
            0 => reverse(Reversal::Bytes),
            1 => reverse(Reversal::HalfwordBytes),
            3 => reverse(Reversal::SignedHalfword),
            _ => return None,
        },
        0b1110 => Op::Breakpoint(list),
        0b1111 => {
            let (condition, mask) = ((word >> 4 & 15) as u8, (word & 15) as u8);
            if mask == 0 {
                Op::Hint(condition)
            } else if condition == 15 || (condition == 14 && mask.count_ones() != 1) {
                return None;
            } else {
                Op::IfThen { condition, mask }
            }
        }
        _ => return None,
    })
}

/// The condition of a 32-bit conditional branch, which no other 32-bit
/// instruction has.
pub(super) fn branch_condition(word: u32) -> Option<Cond> {
    (word & 0xf800_d000 == 0xf000_8000)
        .then(|| Cond::from_code((word >> 22) as u8 & 15))
        .flatten()
}

pub(super) fn wide(word: u32) -> Option<Op> {
    match word >> 25 & 15 {
        0b0100 if !bit(word, 22) => transfer_multiple(word),
        0b0100 => pair_or_synchronize(word),
        0b0101 => shifted_register(word),
        0b1000..=0b1011 if bit(word, 15) => control(word),
        0b1000 | 0b1010 => modified_immediate(word),
        0b1001 | 0b1011 => plain_immediate(word),
        0b1100 => single(word),
        0b1101 if !bit(word, 24) => register_operation(word),
        0b1101 => multiply(word),
        _ => simd::decode(word, true)
            .map(Op::Simd)
            .or_else(|| float::decode(word, true).map(Op::Float))
            .or_else(|| {
                (word >> 24 & 15 != 15 && word >> 26 & 3 == 3)
                    .then(|| coprocessor(word, bit(word, 28)))?
            }),
    }
}

fn direction(word: u32) -> Option<Direction> {
    let (before, up) = (bit(word, 24), bit(word, 23));
    (before != up).then_some(Direction { up, before })
}

fn transfer_multiple(word: u32) -> Option<Op> {
    let n = register(word, 16);
    let (load, writeback) = (bit(word, 20), bit(word, 21));
    let list = word as u16;
    let Some(direction) = direction(word) else {
        let direction = Direction {
            up: bit(word, 23),
            before: !bit(word, 24),
        };
        if load {
            return (word & 0xffff == 0xc000 && n != PC).then_some(Op::ReturnFromException {
                n,
                direction,
                writeback,
            });
        }
        return (n == SP && word & 0xffe0 == 0xc000).then_some(Op::StoreReturnState {
            mode: (word & 31) as u8,
            direction,
            writeback,
        });
    };
    let forbidden = if load { 1 << SP } else { 1 << SP | 1 << PC };
    let unpredictable = n == PC
        || list & forbidden != 0
        || list.count_ones() < 2
        || (load && list >> 14 == 3)
        || (writeback && list >> n & 1 != 0);
    (!unpredictable).then_some(Op::TransferMultiple {
        load,
        n,
        list,
        direction,
        writeback,
        user: false,
    })
}

/// Doublewords, the exclusive and ordered accesses, and table branches.
fn pair_or_synchronize(word: u32) -> Option<Op> {
    let (n, t, t2, low) = (
        register(word, 16),
        register(word, 12),
        register(word, 8),
        register(word, 0),
    );
    let load = bit(word, 20);
    let (before, up, writeback) = (bit(word, 24), bit(word, 23), bit(word, 21));
    let offset = (word & 0xff) as u16 * 4;
    if before || writeback {
        let unpredictable = t == PC
            || t2 == PC
            || (load && t == t2)
            || (writeback && [t, t2, PC].contains(&n))
            || (!load && n == PC);
        return (!unpredictable).then_some(Op::TransferPair {
            load,
            t,
            t2,
            address: Address {
                base: n,
                offset: Offset::Immediate(offset),
                add: up,
                index: Index::of([before, writeback]),
            },
        });
    }
    let access = |exclusive, ordered, width, status: Option<u8>, t2, offset| {
        a32::accessible(t, t2, n, status).then_some(Op::Synchronize {
            load,
            exclusive,
            ordered,
            width,
            status,
            t,
            t2,
            n,
            offset,
        })
    };
    if !up {
        // The status register is in bits 11 to 8, all ones in a load.
        if load && t2 != PC {
            return None;
        }
        return access(true, false, 4, (!load).then_some(t2), None, offset);
    }
    let kind = word >> 4 & 15;
    if load && kind < 2 {
        return (t == PC && t2 == 0 && low != PC).then_some(Op::BranchTable {
            n,
            m: low,
            halfwords: kind == 1,
        });
    }
    let (exclusive, ordered) = match kind >> 2 {
        1 => (true, false),
        2 => (false, true),
        3 => (true, true),
        _ => return None,
    };
    let width = 1 << (kind & 3);
    let pair = width == 8;
    if (pair && !exclusive) || (kind == 6) || (!pair && t2 != PC) {
        return None;
    }
    if (load || !exclusive) && low != PC {
        return None;
    }
    if pair && load && t == t2 {
        return None;
    }
    access(
        exclusive,
        ordered,
        width,
        (!load && exclusive).then_some(low),
        pair.then_some(t2),
        0,
    )
}

/// The operation that a data processing encoding names, on registers and
/// on modified immediates.
fn data_processing(word: u32, operand: Operand) -> Option<Op> {
    let (n, d, flags) = (register(word, 16), register(word, 8), bit(word, 20));
    let code = word >> 21 & 15;
    if n == PC && matches!(code, 2 | 3) {
        return (d != PC).then_some(Op::Move {
            inverted: code == 3,
            d,
            operand,
            flags,
        });
    }
    let op = match code {
        0 => Alu::And,
        1 => Alu::BitClear,
        2 => Alu::Or,
        3 => Alu::OrNot,
        4 => Alu::ExclusiveOr,
        8 => Alu::Add,
        10 => Alu::AddCarry,
        11 => Alu::SubtractCarry,
        13 => Alu::Subtract,
        14 => Alu::ReverseSubtract,
        _ => return None,
    };
    if n == PC {
        return None;
    }
    if d == PC {
        return (flags && matches!(code, 0 | 4 | 8 | 13)).then_some(Op::Alu {
            op,
            d: None,
            n,
            operand,
            flags,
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

fn shifted_register(word: u32) -> Option<Op> {
    let m = register(word, 0);
    if m == PC {
        return None;
    }
    let amount = word >> 10 & 0x1c | word >> 6 & 3;
    if word >> 21 & 15 == 6 {
        let (n, d, top) = (register(word, 16), register(word, 8), bit(word, 5));
        let unpredictable = bit(word, 20) || bit(word, 4) || d == PC || n == PC;
        return (!unpredictable).then_some(Op::Pack {
            d,
            n,
            m,
            amount: if top && amount == 0 { 32 } else { amount as u8 },
            top,
        });
    }
    if bit(word, 15) {
        return None;
    }
    let (shift, amount) = immediate_shift(word >> 4, amount);
    data_processing(word, Operand::shifted(m, shift, amount))
}

/// The immediate `ThumbExpandImm_C` gives.
fn expanded(word: u32) -> Option<(u32, Option<bool>)> {
    let code = word >> 15 & 0x800 | word >> 4 & 0x700 | word & 0xff;
    let byte = code & 0xff;
    if code >> 10 == 0 {
        let value = match code >> 8 {
            0 => return Some((byte, None)),
            1 => byte << 16 | byte,
            2 => byte << 24 | byte << 8,
            _ => byte * 0x0101_0101,
        };
        return (byte != 0).then_some((value, None));
    }
    let value = (0x80 | code & 0x7f).rotate_right(code >> 7);
    Some((value, Some(bit(value, 31))))
}

fn modified_immediate(word: u32) -> Option<Op> {
    let (value, carry) = expanded(word)?;
    data_processing(word, Operand::Immediate { value, carry })
}

fn plain_immediate(word: u32) -> Option<Op> {
    let (n, d) = (register(word, 16), register(word, 8));
    let imm12 = word >> 15 & 0x800 | word >> 4 & 0x700 | word & 0xff;
    let start = (word >> 10 & 0x1c | word >> 6 & 3) as u8;
    let last = (word & 31) as u8;
    let sum = |op| {
        if n == PC {
            return (d != PC).then_some(Op::ProgramAddress {
                d,
                offset: if op == Alu::Add {
                    imm12 as i32
                } else {
                    -(imm12 as i32)
                },
            });
        }
        (d != PC).then_some(Op::Alu {
            op,
            d: Some(d),
            n,
            operand: Operand::immediate(imm12),
            flags: false,
        })
    };
    let value = (register(word, 16) as u16) << 12 | imm12 as u16;
    match word >> 20 & 31 {
        0b00000 => sum(Alu::Add),
        0b01010 => sum(Alu::Subtract),
        code @ (0b00100 | 0b01100) => (d != PC).then_some(Op::MoveHalf {
            d,
            value,
            top: code != 0b00100,
        }),
        code @ (0b10100 | 0b11100) if !bit(word, 5) && !bit(word, 26) => {
            (d != PC && n != PC && start + last < 32).then_some(Op::Extract {
                d,
                n,
                start,
                width: last + 1,
                signed: code == 0b10100,
            })
        }
        0b10110 if !bit(word, 5) && !bit(word, 26) => {
            (d != PC && last >= start).then(|| Op::Insert {
                d,
                n: (n != PC).then_some(n),
                start,
                width: last - start + 1,
            })
        }
        _ => media::decode(word, true).map(Op::Media),
    }
}

/// Branches, and what else has bit 15 of the second halfword set.
fn control(word: u32) -> Option<Op> {
    let sign = word >> 26 & 1;
    let (j1, j2) = (word >> 13 & 1, word >> 11 & 1);
    if !bit(word, 12) && !bit(word, 14) {
        if word >> 23 & 7 != 7 {
            return Some(Op::Branch {
                offset: signed(
                    sign << 20
                        | j2 << 19
                        | j1 << 18
                        | (word >> 16 & 0x3f) << 12
                        | (word & 0x7ff) << 1,
                    21,
                ),
            });
        }
        return miscellaneous(word);
    }
    let offset = signed(
        sign << 24
            | (1 ^ j1 ^ sign) << 23
            | (1 ^ j2 ^ sign) << 22
            | (word >> 16 & 0x3ff) << 12
            | (word & 0x7ff) << 1,
        25,
    );
    match (bit(word, 14), bit(word, 12)) {
        (false, _) => Some(Op::Branch { offset }),
        (true, true) => Some(Op::Call {
            offset,
            exchange: false,
        }),
        (true, false) => (!bit(word, 0)).then_some(Op::Call {
            offset,
            exchange: true,
        }),
    }
}

fn miscellaneous(word: u32) -> Option<Op> {
    let n = register(word, 16);
    let half = word & 0xffff;
    match word >> 20 & 0x7f {
        0b011_1000 | 0b011_1001 if half & 0x2000 == 0 => {
            if n == PC {
                return None;
            }
            let saved = bit(word, 20);
            let to = if half & 0x20 != 0 {
                if half & 0xcf != 0 {
                    return None;
                }
                Special::banked(saved, (half & 0x10 | half >> 8 & 15) as u8)?
            } else if half & 0xff == 0 {
                let fields = (half >> 8 & 15) as u8;
                if fields == 0 {
                    return None;
                }
                if let Some(status) = media::decode(word, true) {
                    return Some(Op::Media(status));
                }
                Special::Status { saved, fields }
            } else {
                let (number, mask) = (half as u8, (half >> 10 & 3) as u8);
                // Only the flags have parts; the others are written whole.
                if half & 0x300 != 0 || mask == 0 || (number > 3 && mask != 2) {
                    return None;
                }
                Special::system(number, mask)?
            };
            Some(Op::WriteSpecial {
                to,
                source: media::Status::Register(n),
            })
        }
        0b011_1010 if n == PC && half & 0x2f00 == 0 => Some(Op::Hint(half as u8)),
        0b011_1010 if n == PC && half & 0x2800 == 0 => {
            let (enable, mask, mode) = (half >> 9 & 3, (half >> 5 & 7) as u8, (half & 31) as u8);
            change_state(enable, mask, mode, half & 0x100 != 0)
        }
        0b011_1011 if n == PC && half & 0x2f00 == 0x0f00 => {
            let option = (half & 15) as u8;
            match half >> 4 & 15 {
                2 => (option == 15).then_some(Op::ClearExclusive),
                kind => barrier(kind, option),
            }
        }
        0b011_1100 if half & 0x2fff == 0x0f00 => (n != PC).then_some(Op::BranchJazelle { m: n }),
        0b011_1101 if n == 14 && half & 0x2f00 == 0x0f00 => {
            Some(Op::ExceptionReturn { offset: half as u8 })
        }
        0b011_1110 | 0b011_1111 if half & 0x2000 == 0 => {
            let d = (half >> 8 & 15) as u8;
            if d == PC {
                return None;
            }
            let saved = bit(word, 20);
            if half & 0x20 != 0 {
                if half & 0xcf != 0 {
                    return None;
                }
                let source = Special::banked(saved, half as u8 & 0x10 | n)?;
                return Some(Op::ReadSpecial { d, source });
            }
            if n != PC {
                return None;
            }
            if half & 0xff != 0 {
                if saved {
                    return None;
                }
                let source = Special::system(half as u8, 0)?;
                return Some(Op::ReadSpecial { d, source });
            }
            media::decode(word, true)
                .map(Op::Media)
                .or(Some(Op::ReadSpecial {
                    d,
                    source: Special::Status { saved, fields: 15 },
                }))
        }
        0b111_1110 if half & 0x2000 == 0 => Some(Op::HypervisorCall(
            (u32::from(n) << 12 | half & 0xfff) as u16,
        )),
        0b111_1111 if half & 0x2fff == 0 => Some(Op::MonitorCall(n)),
        0b111_1111 if half & 0x2000 != 0 => {
            Some(Op::Undefined((u32::from(n) << 12 | half & 0xfff) as u16))
        }
        _ => None,
    }
}

/// One register from or to memory, and the preloads, which are loads into
/// the program counter that give no word.
fn single(word: u32) -> Option<Op> {
    let (n, t) = (register(word, 16), register(word, 12));
    let (load, signed_load) = (bit(word, 20), bit(word, 24));
    if signed_load && !load {
        // Element and structure transfers of the vector registers.
        return simd::decode(word, true).map(Op::Simd);
    }
    let width: u8 = match word >> 21 & 3 {
        0 => 1,
        1 => 2,
        2 => 4,
        _ => return None,
    };
    if (signed_load && width == 4) || (!load && n == PC) {
        return None;
    }
    let (offset, add, index, user) = if n == PC {
        (
            Offset::Immediate(word as u16 & 0xfff),
            bit(word, 23),
            Index::Offset,
            false,
        )
    } else if bit(word, 23) {
        (
            Offset::Immediate(word as u16 & 0xfff),
            true,
            Index::Offset,
            false,
        )
    } else if bit(word, 11) {
        let (before, up, writeback) = (bit(word, 10), bit(word, 9), bit(word, 8));
        if !before && !writeback {
            return None;
        }
        (
            Offset::Immediate(word as u16 & 0xff),
            up,
            Index::of([before, writeback]),
            before && up && !writeback,
        )
    } else if word >> 6 & 31 == 0 {
        let m = register(word, 0);
        if m == PC {
            return None;
        }
        (
            Offset::Register {
                register: m,
                shift: Shift::Left,
                amount: (word >> 4 & 3) as u8,
            },
            true,
            Index::Offset,
            false,
        )
    } else {
        return None;
    };
    let address = Address {
        base: n,
        offset,
        add,
        index,
    };
    if t == PC && load && width != 4 && index == Index::Offset && !user {
        let (code, write) = (signed_load, width == 2);
        return match (code, write) {
            // A hint of memory not allocated does nothing.
            (true, true) => Some(Op::Hint(0)),
            (_, true) if n == PC => None,
            _ => Some(Op::Preload {
                code,
                write,
                address,
            }),
        };
    }
    let unpredictable =
        (t == PC && (width != 4 || !load || user)) || (address.writes_back() && n == t);
    (!unpredictable).then_some(Op::Transfer {
        load,
        width,
        signed: signed_load,
        user,
        t,
        address,
    })
}

fn register_operation(word: u32) -> Option<Op> {
    let (n, d, m) = (register(word, 16), register(word, 8), register(word, 0));
    if word >> 12 & 15 != 15 {
        return None;
    }
    let (code, second) = (word >> 20 & 15, word >> 4 & 15);
    let usual = d != PC && m != PC;
    match (code, second) {
        (0..=7, 0) => {
            let shift = [
                Shift::Left,
                Shift::Right,
                Shift::ArithmeticRight,
                Shift::Rotate,
            ][code as usize / 2];
            (usual && n != PC).then_some(Op::Move {
                inverted: false,
                d,
                operand: Operand::Register {
                    register: n,
                    shift,
                    amount: Amount::Register(m),
                },
                flags: code & 1 != 0,
            })
        }
        (0..=5, 8..=11) => {
            if !usual {
                return None;
            }
            let n = (n != PC).then_some(n);
            let rotation = (word >> 4 & 3) as u8 * 8;
            let signed = code & 1 == 0;
            Some(match code >> 1 {
                1 => Op::ExtendPair {
                    d,
                    n,
                    m,
                    rotation,
                    signed,
                },
                width => Op::Extend {
                    d,
                    n,
                    m,
                    rotation,
                    width: if width == 0 { 2 } else { 1 },
                    signed,
                },
            })
        }
        (9, 8..=11) => (usual && n == m).then_some(Op::Reverse {
            d,
            m,
            kind: [
                Reversal::Bytes,
                Reversal::HalfwordBytes,
                Reversal::Bits,
                Reversal::SignedHalfword,
            ][second as usize - 8],
        }),
        (11, 8) => (usual && n == m).then_some(Op::CountLeadingZeros { d, m }),
        (12 | 13, 8..=10) => (usual && n != PC).then_some(Op::Checksum {
            d,
            n,
            m,
            width: 1 << (second - 8),
            castagnoli: code == 13,
        }),
        _ => media::decode(word, true).map(Op::Media),
    }
}

fn multiply(word: u32) -> Option<Op> {
    let (n, a, d, m) = (
        register(word, 16),
        register(word, 12),
        register(word, 8),
        register(word, 0),
    );
    let some = |register: u8| (register != PC).then_some(register);
    let usual = ![n, d, m].contains(&PC);
    let (code, second) = (word >> 20 & 7, word >> 4 & 15);
    if bit(word, 23) {
        let long = |signed, accumulate| {
            (usual && a != PC && a != d).then_some(Op::MultiplyLong {
                low: a,
                high: d,
                n,
                m,
                signed,
                accumulate,
                flags: false,
            })
        };
        return match (code, second) {
            (0, 0) => long(true, Accumulate::Nothing),
            (2, 0) => long(false, Accumulate::Nothing),
            (4, 0) => long(true, Accumulate::Doubleword),
            (6, 0) => long(false, Accumulate::Doubleword),
            (6, 6) => long(false, Accumulate::Words),
            (1 | 3, 15) => (usual && a == PC).then_some(Op::Divide {
                d,
                n,
                m,
                signed: code == 1,
            }),
            _ => media::decode(word, true).map(Op::Media),
        };
    }
    match (code, second) {
        (0, 0) => usual.then_some(Op::Multiply {
            d,
            n,
            m,
            a: some(a),
            subtract: false,
            flags: false,
        }),
        (0, 1) => (usual && a != PC).then_some(Op::Multiply {
            d,
            n,
            m,
            a: Some(a),
            subtract: true,
            flags: false,
        }),
        (5 | 6, 0 | 1) => {
            let subtract = code == 6;
            (usual && !(subtract && a == PC)).then_some(Op::HighMultiply {
                d,
                n,
                m,
                a: some(a),
                subtract,
                round: second == 1,
            })
        }
        _ => media::decode(word, true).map(Op::Media),
    }
}
