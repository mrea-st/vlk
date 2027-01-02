//! What an instruction on memory and a model of a library function need of the
//! engine that runs the program, so that one body serves every engine.

use super::library::process::Process;
use super::stdio::Files;
use crate::emulation::AntiAnalysisOptions;
use std::collections::BTreeMap;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::{BinOp, Cond, Operation};
use vlk_loader::loader::Image;
use vlk_types::types::Convention;

/// Text of standard input that `scanf` reads as a decimal integer of 32
/// bits.
pub(super) struct Token {
    /// Where the text begins, after what is already read.
    pub(super) offset: usize,
    pub(super) length: usize,
    pub(super) whitespace: usize,
    pub(super) sign: Option<u8>,
    pub(super) digits: usize,
    pub(super) signed: bool,
    /// Whether the text is a sign and ten digits, which hold any value.
    pub(super) canonical: bool,
}

/// Values and the memory that holds them.
pub(super) trait Values {
    /// A value of up to 64 bits, zero-extended; also one byte of memory.
    type Value: Clone;
    type Error;

    fn invalid(message: &'static str) -> Self::Error;

    fn constant(&self, value: u64) -> Self::Value;
    fn known(&self, value: &Self::Value) -> Option<u64>;
    /// The only value `value` can have on this path.
    fn resolve(&mut self, value: &Self::Value) -> Result<u64, Self::Error>;
    fn binary(
        &mut self,
        op: BinOp,
        left: &Self::Value,
        right: &Self::Value,
    ) -> Result<Self::Value, Self::Error>;
    fn low(&mut self, value: &Self::Value, bits: u32) -> Result<Self::Value, Self::Error>;
    fn sign_extend(&mut self, value: &Self::Value, bits: u32) -> Result<Self::Value, Self::Error>;
    fn choose(
        &mut self,
        condition: (Cond, &Self::Value, &Self::Value),
        then: &Self::Value,
        otherwise: &Self::Value,
    ) -> Result<Self::Value, Self::Error>;
    /// Whether the condition holds on this path. Where both answers are
    /// possible, the path that takes `first` is searched first.
    fn decide(
        &mut self,
        condition: (Cond, &Self::Value, &Self::Value),
        first: bool,
    ) -> Result<bool, Self::Error>;

    fn load(&mut self, address: u64, width: u8) -> Result<Self::Value, Self::Error>;
    fn store(&mut self, address: u64, value: &Self::Value, width: u8) -> Result<(), Self::Error>;
}

pub(super) trait Domain: Values {
    /// A byte as a file holds it.
    type Byte: Clone;

    fn error(&self, message: &str) -> Self::Error;
    fn image(&self) -> &Image;
    /// The longest string that a model reads.
    fn bound(&self) -> usize;
    /// The most bytes that a model reads or writes at a size the program
    /// gives.
    fn largest(&self) -> u64;
    fn tick(&mut self) -> Result<(), Self::Error>;

    /// The result of an instruction on 64-bit values.
    fn operation(
        &mut self,
        op: Operation,
        args: &[Self::Value],
    ) -> Result<Self::Value, Self::Error>;

    fn stored(value: Self::Value) -> Self::Byte;
    fn loaded(byte: Self::Byte) -> Self::Value;

    /// The low `bits` bits of a parameter of the called function.
    fn parameter(&mut self, index: usize, bits: u32) -> Result<Self::Value, Self::Error>;
    fn register(&mut self, register: RegisterIndex) -> Result<Self::Value, Self::Error>;
    /// The address that the caller passes for a result returned in memory.
    fn indirect_result(&mut self) -> Result<u64, Self::Error> {
        let image = self.image();
        match Convention::of(image.isa, image.format, false).indirect_result() {
            Some(register) => {
                let value = self.register(register)?;
                self.resolve(&value)
            }
            None => self.argument(0),
        }
    }

    fn read(&mut self, address: u64, length: usize) -> Result<Vec<Self::Value>, Self::Error>;
    fn write(&mut self, address: u64, bytes: &[Self::Value]) -> Result<(), Self::Error>;
    /// Copies bytes between places that may overlap.
    fn copy(&mut self, from: u64, to: u64, length: u64) -> Result<(), Self::Error> {
        let bytes = self.read(from, length as usize)?;
        self.write(to, &bytes)
    }
    /// Writes a pointer as the program loader does, read-only memory included.
    fn relocate(&mut self, address: u64, value: u64) -> Result<(), Self::Error>;
    /// Takes zeroed memory from the heap.
    fn allocate(&mut self, size: u64) -> Result<u64, Self::Error>;

    /// Takes memory from the heap whose first `known` bytes are zero, or
    /// returns zero where the allocation functions do.
    fn request(&mut self, size: u64, known: u64) -> Result<u64, Self::Error>;
    /// Copies the start of a block to a new one.
    fn move_block(&mut self, from: u64, to: u64, length: u64) -> Result<(), Self::Error>;
    /// The sizes of the live blocks.
    fn allocations(&mut self) -> &mut BTreeMap<u64, u64>;
    fn errno_address(&self) -> Result<u64, Self::Error>;

    /// The next byte of standard input.
    fn input(&mut self, consume: bool) -> Result<Option<Self::Value>, Self::Error>;
    fn remaining_input(&self) -> Vec<Self::Value>;
    /// Whether an option makes the descriptor another one of standard input.
    fn reads_standard_input(&self, descriptor: u32) -> bool;
    /// Writes to standard output or standard error.
    fn output(&mut self, descriptor: usize, bytes: Vec<Self::Value>) -> Result<(), Self::Error>;
    /// Writes through the buffer of the standard stream.
    fn print(&mut self, stream: usize, bytes: Vec<Self::Value>) -> Result<(), Self::Error> {
        self.output(stream, bytes)
    }
    /// Empties the buffer of the standard stream, or all for a null pointer.
    fn flush(&mut self, _token: u64) -> Result<(), Self::Error> {
        Ok(())
    }
    /// Returns whether the standard stream takes the mode.
    fn set_buffering(&mut self, _stream: usize, _mode: u32) -> bool {
        true
    }
    /// The pointers to standard input, output and error; zero for one that
    /// the program does not name.
    fn standard_streams(&self) -> [u64; 3];
    fn files(&mut self) -> &mut Files<Self::Byte>;

    fn process(&mut self) -> &mut Process<Self::Value>;
    fn conditions(&self) -> &AntiAnalysisOptions;
    /// Records that the program looks for an analysis.
    fn observe(&mut self, _what: &str) {}
    fn skips_unknown_calls(&self) -> bool {
        false
    }
    /// Seconds since 1970.
    fn time(&self) -> Result<u64, Self::Error>;
    /// Gives whole pages the access that the `PROT_` bits in `access` name.
    /// Returns the error number, zero where the change succeeds.
    fn protect(&mut self, address: u64, length: u64, access: u64) -> Result<u32, Self::Error>;

    /// Records that `value` is at most `largest`, which its computation
    /// implies.
    fn at_most(&mut self, value: Self::Value, _largest: u64) -> Result<Self::Value, Self::Error> {
        Ok(value)
    }
    /// Whether an integer that `scanf` reads from standard input becomes a
    /// value of its own.
    fn replaces_scanned_digits(&self) -> bool {
        false
    }
    fn scanned_integer(&mut self, _token: Token) -> Result<Self::Value, Self::Error> {
        Err(self.error("the digits of an integer stand for themselves"))
    }

    fn argument(&mut self, index: usize) -> Result<u64, Self::Error> {
        let bits = u32::from(vlk_arch::arch::pointer_bits(self.image().isa));
        let value = self.parameter(index, bits)?;
        self.resolve(&value)
    }

    fn byte(&mut self, address: u64) -> Result<u64, Self::Error> {
        let value = self.load(address, 1)?;
        self.resolve(&value)
    }

    fn word(&mut self, address: u64) -> Result<u64, Self::Error> {
        let width = vlk_arch::arch::pointer_bytes(self.image().isa);
        let value = self.load(address, width)?;
        self.resolve(&value)
    }

    fn store_word(&mut self, address: u64, value: u64) -> Result<(), Self::Error> {
        let width = vlk_arch::arch::pointer_bytes(self.image().isa);
        let value = self.constant(value);
        self.store(address, &value, width)
    }

    fn equal(&mut self, value: &Self::Value, other: u64) -> Result<bool, Self::Error> {
        let other = self.constant(other);
        self.same(value, &other)
    }

    fn same(&mut self, left: &Self::Value, right: &Self::Value) -> Result<bool, Self::Error> {
        self.decide((Cond::Eq, left, right), false)
    }

    /// One where the value lies from `low` to `high`, otherwise zero.
    fn within(
        &mut self,
        value: &Self::Value,
        low: u64,
        high: u64,
    ) -> Result<Self::Value, Self::Error> {
        let (one, zero) = (self.constant(1), self.constant(0));
        let (base, span) = (self.constant(low), self.constant(high - low));
        let offset = self.binary(BinOp::Sub, value, &base)?;
        self.choose((Cond::Ls, &offset, &span), &one, &zero)
    }

    fn holds(&mut self, truth: &Self::Value, first: bool) -> Result<bool, Self::Error> {
        let zero = self.constant(0);
        self.decide((Cond::Ne, truth, &zero), first)
    }

    /// Whether `isspace` holds for a byte in the C locale.
    fn is_space(&mut self, byte: &Self::Value) -> Result<bool, Self::Error> {
        let (one, space) = (self.constant(1), self.constant(u64::from(b' ')));
        let control = self.within(byte, u64::from(b'\t'), u64::from(b'\r'))?;
        let truth = self.choose((Cond::Eq, byte, &space), &one, &control)?;
        self.holds(&truth, false)
    }
}

/// The digits of `value`, which has at least one.
pub(super) fn digits<D: Domain>(
    domain: &mut D,
    value: &D::Value,
    base: u64,
    uppercase: bool,
) -> Result<Vec<D::Value>, D::Error> {
    let letters = u64::from(if uppercase { b'A' } else { b'a' }) - 10;
    let [base, ten, zero, letters] =
        [base, 10, u64::from(b'0'), letters].map(|value| domain.constant(value));
    let mut value = value.clone();
    let mut digits = Vec::new();
    loop {
        domain.tick()?;
        let digit = domain.binary(BinOp::ModU, &value, &base)?;
        let decimal = domain.binary(BinOp::Add, &digit, &zero)?;
        let letter = domain.binary(BinOp::Add, &digit, &letters)?;
        digits.push(domain.choose((Cond::Cc, &digit, &ten), &decimal, &letter)?);
        value = domain.binary(BinOp::DivU, &value, &base)?;
        if domain.equal(&value, 0)? {
            break;
        }
    }
    digits.reverse();
    Ok(digits)
}

/// One where `value * base + digit` exceeds `limit`, otherwise zero.
pub(super) fn exceeds<D: Domain>(
    domain: &mut D,
    value: &D::Value,
    digit: &D::Value,
    base: u64,
    limit: u64,
) -> Result<D::Value, D::Error> {
    let [one, zero, quotient, remainder] =
        [1, 0, limit / base, limit % base].map(|value| domain.constant(value));
    let last = domain.choose((Cond::Hi, digit, &remainder), &one, &zero)?;
    let last = domain.choose((Cond::Eq, value, &quotient), &last, &zero)?;
    domain.choose((Cond::Hi, value, &quotient), &one, &last)
}
