use crate::eval::domain::Domain;
use vlk_base::target::{Format, Isa};
use vlk_ir::ir::{BinOp, semantics};
use vlk_types::types::Convention;
use vlk_types::types::variadic::FurtherFloats;

/// The arguments of a function in order, its variable ones included.
pub(super) struct Arguments {
    index: usize,
    /// How many floating-point registers were read.
    floats: usize,
    list: Option<Variadic>,
}

pub(super) fn big_endian<D: Domain>(domain: &D) -> bool {
    domain.image().byte_order() == Some(object::Endianness::Big)
}

/// Where a `va_list` stands.
enum Variadic {
    Linear {
        next: u64,
        slot: u8,
        alignment: u8,
    },
    SysV {
        offset: u32,
        floats: u32,
        stack: u64,
        saved: u64,
    },
    Aapcs64 {
        offset: i32,
        floats: i32,
        stack: u64,
        top: u64,
        floats_top: u64,
    },
}

fn address<D: Domain>(domain: &D, base: u64, offset: i64) -> Result<u64, D::Error> {
    base.checked_add_signed(offset)
        .ok_or_else(|| domain.error("va_list address overflows"))
}

fn aligned<D: Domain>(domain: &D, address: u64, alignment: u64) -> Result<u64, D::Error> {
    address
        .checked_next_multiple_of(alignment)
        .ok_or_else(|| domain.error("va_list address overflows"))
}

/// Where the next argument on the stack is.
fn stacked<D: Domain>(domain: &D, stack: &mut u64) -> Result<u64, D::Error> {
    let location = aligned(domain, *stack, 8)?;
    *stack = address(domain, location, 8)?;
    Ok(location)
}

impl Arguments {
    pub(super) fn from(index: usize) -> Self {
        Self {
            index,
            floats: 0,
            list: None,
        }
    }

    /// The variable arguments of the list at `base`.
    pub(super) fn of_list<D: Domain>(domain: &mut D, base: u64) -> Result<Self, D::Error> {
        let (isa, format) = (domain.image().isa, domain.image().format);
        let mut field = |offset: i64, width: u8| {
            let address = address(domain, base, offset)?;
            let value = domain.load(address, width)?;
            domain.resolve(&value)
        };
        let list = match isa {
            Isa::X86_64 if format != Format::Pe => Variadic::SysV {
                offset: field(0, 4)? as u32,
                floats: field(4, 4)? as u32,
                stack: field(8, 8)?,
                saved: field(16, 8)?,
            },
            Isa::AArch64 if format == Format::Elf => Variadic::Aapcs64 {
                offset: field(24, 4)? as i32,
                floats: field(28, 4)? as i32,
                stack: field(0, 8)?,
                top: field(8, 8)?,
                floats_top: field(16, 8)?,
            },
            Isa::X86_64 | Isa::AArch64 | Isa::RiscV64 | Isa::Mips64 | Isa::PowerPc64 => {
                Variadic::Linear {
                    next: base,
                    slot: 8,
                    alignment: 8,
                }
            }
            Isa::I386 => Variadic::Linear {
                next: base,
                slot: 4,
                alignment: 4,
            },
            Isa::Arm32 | Isa::RiscV32 | Isa::Mips32 | Isa::Wasm32 => Variadic::Linear {
                next: base,
                slot: 4,
                alignment: 8,
            },
            Isa::PowerPc | Isa::Unsupported => {
                return Err(domain.error("unsupported va_list architecture"));
            }
        };
        let valid = match list {
            Variadic::SysV { offset, floats, .. } => {
                offset <= 48 && offset.is_multiple_of(8) && floats.is_multiple_of(16)
            }
            Variadic::Aapcs64 { offset, floats, .. } => {
                (-64..=0).contains(&offset) && offset % 8 == 0 && floats % 16 == 0
            }
            Variadic::Linear { .. } => true,
        };
        if !valid {
            return Err(domain.error("invalid va_list register offset"));
        }
        Ok(Self {
            index: 0,
            floats: 0,
            list: Some(list),
        })
    }

    pub(super) fn next<D: Domain>(
        &mut self,
        domain: &mut D,
        width: u8,
    ) -> Result<D::Value, D::Error> {
        let bits = u32::from(width) * 8;
        let Some(list) = &mut self.list else {
            let isa = domain.image().isa;
            let word = u32::from(vlk_arch::arch::pointer_bits(isa));
            if bits <= word {
                self.index += 1;
                return domain.parameter(self.index - 1, bits);
            }
            if matches!(isa, Isa::Arm32 | Isa::RiscV32 | Isa::Mips32 | Isa::PowerPc) {
                self.index = self.index.next_multiple_of(2);
            }
            let first = domain.parameter(self.index, word)?;
            let second = domain.parameter(self.index + 1, word)?;
            self.index += 2;
            let (low, high) = if big_endian(domain) {
                (second, first)
            } else {
                (first, second)
            };
            let shift = domain.constant(word.into());
            let high = domain.binary(BinOp::Shl, &high, &shift)?;
            return domain.binary(BinOp::Or, &low, &high);
        };
        let (location, slot) = match list {
            Variadic::Linear {
                next,
                slot,
                alignment,
            } => {
                let alignment = u64::from(width.min(*alignment).max(*slot));
                let location = aligned(domain, *next, alignment)?;
                *next = address(domain, location, width.max(*slot).into())?;
                (location, *slot)
            }
            Variadic::SysV { offset, saved, .. } if *offset < 48 => {
                let location = address(domain, *saved, (*offset).into())?;
                *offset += 8;
                (location, 8)
            }
            Variadic::Aapcs64 { offset, top, .. } if *offset < 0 => {
                let location = address(domain, *top, (*offset).into())?;
                *offset += 8;
                (location, 8)
            }
            Variadic::SysV { stack, .. } | Variadic::Aapcs64 { stack, .. } => {
                (stacked(domain, stack)?, 8)
            }
        };
        // A narrower argument is in the low bytes of its slot.
        let before = if big_endian(domain) {
            slot.saturating_sub(width)
        } else {
            0
        };
        let location = address(domain, location, before.into())?;
        domain.load(location, width)
    }

    /// The bits of the next argument, a double, as the only value it can have.
    pub(super) fn double<D: Domain>(&mut self, domain: &mut D) -> Result<u64, D::Error> {
        let location = match &mut self.list {
            None => {
                let image = domain.image();
                let convention = Convention::of(image.isa, image.format, false);
                let variadic = convention.variadic();
                if variadic.is_none_or(|variadic| variadic.floats != FurtherFloats::Float) {
                    return self.number(domain, 8);
                }
                let Some(&register) = convention.float_arguments().get(self.floats) else {
                    return Err(domain.error("floating arguments on the stack are unsupported"));
                };
                self.floats += 1;
                let value = domain.register(register)?;
                return domain.resolve(&value);
            }
            Some(Variadic::Linear { .. }) => return self.number(domain, 8),
            Some(Variadic::SysV { floats, saved, .. }) if *floats < 176 => {
                *floats += 16;
                address(domain, *saved, i64::from(*floats) - 16)?
            }
            Some(Variadic::Aapcs64 {
                floats, floats_top, ..
            }) if *floats < 0 => {
                *floats += 16;
                address(domain, *floats_top, i64::from(*floats) - 16)?
            }
            Some(Variadic::SysV { stack, .. } | Variadic::Aapcs64 { stack, .. }) => {
                stacked(domain, stack)?
            }
        };
        let value = domain.load(location, 8)?;
        domain.resolve(&value)
    }

    /// The next argument, of `width` bytes, as the only value it can have.
    pub(super) fn number<D: Domain>(&mut self, domain: &mut D, width: u8) -> Result<u64, D::Error> {
        let value = self.next(domain, width)?;
        let value = domain.resolve(&value)?;
        Ok(value & semantics::mask(u32::from(width) * 8))
    }

    pub(super) fn pointer<D: Domain>(&mut self, domain: &mut D) -> Result<u64, D::Error> {
        let width = vlk_arch::arch::pointer_bytes(domain.image().isa);
        self.number(domain, width)
    }
}
