use super::ScannedInteger;
use super::{Evaluation, Failure, State, Term};
use crate::emulation::AntiAnalysisOptions;
use crate::eval::access::{self, Registers};
use crate::eval::arm::Arm;
use crate::eval::cxx::{self, Call};
use crate::eval::domain::{Domain, Token, Values};
use crate::eval::library::process::Process;
use crate::eval::library::{self, Hook};
use crate::eval::stdio::Files;
use crate::symbolic::invalid;
use std::collections::BTreeMap;
use std::rc::Rc;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::{BinOp, Cond, Expr, MachineInstruction, Operation, RegRef, semantics};
use vlk_loader::loader::Image;
use vlk_smt::smt;
use vlk_types::types::Convention;

/// The state during a call of a library function.
struct Adapter<'state, 'binary> {
    state: &'state mut State,
    binary: &'binary dyn crate::emulation::Executable,
    convention: Convention,
}

impl State {
    pub(super) fn initialize_cxx(
        &mut self,
        binary: &dyn crate::emulation::Executable,
    ) -> Evaluation<()> {
        let library = cxx::initialize(
            &mut Adapter {
                state: self,
                binary,
                convention: Convention::SysV,
            },
            binary.image(),
        )?;
        self.cxx = Rc::new(library);
        Ok(())
    }

    pub(super) fn cxx(
        &mut self,
        binary: &dyn crate::emulation::Executable,
        call: Call,
        convention: Convention,
    ) -> Evaluation<Term> {
        let library = Rc::clone(&self.cxx);
        cxx::execute(
            &mut Adapter {
                state: self,
                binary,
                convention,
            },
            &library,
            call,
        )
    }
}

impl State {
    pub(super) fn create_thread(
        &mut self,
        binary: &dyn crate::emulation::Executable,
        convention: Convention,
    ) -> Evaluation<(u64, u64, Term)> {
        library::process::create_thread(&mut Adapter {
            state: self,
            binary,
            convention,
        })
    }

    pub(super) fn library(
        &mut self,
        binary: &dyn crate::emulation::Executable,
        hook: Hook,
        convention: Convention,
    ) -> Evaluation<Option<Term>> {
        library::call(
            &mut Adapter {
                state: self,
                binary,
                convention,
            },
            hook,
        )
    }

    pub(super) fn access(
        &mut self,
        binary: &dyn crate::emulation::Executable,
        instruction: &MachineInstruction,
        inputs: &[Expr],
        outputs: &[RegRef],
    ) -> Evaluation<bool> {
        let convention = self.convention;
        let mut domain = Adapter {
            state: self,
            binary,
            convention,
        };
        access::execute(&mut domain, instruction, inputs, outputs)
    }

    /// The result of an allocation function: no block of more than half the
    /// address space exists.
    fn allocate(
        &mut self,
        binary: &dyn crate::emulation::Executable,
        size: u64,
        known: u64,
    ) -> Evaluation<u64> {
        let pointer = u32::from(vlk_arch::arch::pointer_bits(self.isa));
        if size > vlk_ir::ir::semantics::mask(pointer - 1) {
            return Ok(0);
        }
        self.allocate_bytes(binary, size, known)
    }

    /// Allocates a block whose first `known` bytes are zero and whose others
    /// are unknown.
    pub(super) fn allocate_bytes(
        &mut self,
        binary: &dyn crate::emulation::Executable,
        size: u64,
        known: u64,
    ) -> Evaluation<u64> {
        let address = self.take_heap(binary.image(), size.max(1), 16)?;
        self.allocations.insert(address, size.max(1));
        if known < size {
            self.uninitialized.insert(address + known, address + size);
        }
        Ok(address)
    }
}

fn operation(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "bvadd",
        BinOp::Sub => "bvsub",
        BinOp::Mul => "bvmul",
        BinOp::And => "bvand",
        BinOp::Or => "bvor",
        BinOp::Xor => "bvxor",
        BinOp::Shl => "bvshl",
        BinOp::Shr => "bvlshr",
        BinOp::DivU => "bvudiv",
        BinOp::ModU => "bvurem",
        BinOp::MulHigh | BinOp::MulHighS | BinOp::Sar | BinOp::DivS | BinOp::ModS => {
            unreachable!("no library model computes {op:?}")
        }
    }
}

impl Values for Adapter<'_, '_> {
    type Value = Term;
    type Error = Failure;

    fn invalid(message: &'static str) -> Failure {
        invalid(message).into()
    }
    fn constant(&self, value: u64) -> Term {
        Term::constant(value)
    }
    fn known(&self, value: &Term) -> Option<u64> {
        value.concrete
    }
    fn resolve(&mut self, value: &Term) -> Evaluation<u64> {
        self.state.resolve(value.clone())
    }
    fn binary(&mut self, op: BinOp, left: &Term, right: &Term) -> Evaluation<Term> {
        if let (Some(left), Some(right)) = (left.concrete, right.concrete)
            && let Some(value) = semantics::scalar(op, left, right, 64)
        {
            return Ok(Term::constant(value));
        }
        let expression = format!("({} {} {})", operation(op), left.text, right.text);
        Ok(self.state.bind(expression)?)
    }
    fn low(&mut self, value: &Term, bits: u32) -> Evaluation<Term> {
        Ok(self.state.low(value, bits)?)
    }
    fn sign_extend(&mut self, value: &Term, bits: u32) -> Evaluation<Term> {
        match value.concrete {
            Some(value) => Ok(Term::constant(semantics::sign_extend(value, bits) as u64)),
            None => Ok(self.state.bind(smt::signed(&value.text, bits))?),
        }
    }
    fn choose(
        &mut self,
        (cond, left, right): (Cond, &Term, &Term),
        then: &Term,
        otherwise: &Term,
    ) -> Evaluation<Term> {
        if let (Some(left), Some(right)) = (left.concrete, right.concrete) {
            let holds = semantics::holds(cond, left, right, 64);
            return Ok(if holds { then } else { otherwise }.clone());
        }
        if then.text == otherwise.text {
            return Ok(then.clone());
        }
        let test = smt::condition(cond, &left.text, &right.text, 64);
        let mut value = self
            .state
            .bind(format!("(ite {test} {} {})", then.text, otherwise.text))?;
        value.bits = then.bits.max(otherwise.bits);
        Ok(value)
    }
    fn decide(
        &mut self,
        (cond, left, right): (Cond, &Term, &Term),
        first: bool,
    ) -> Evaluation<bool> {
        match (left.concrete, right.concrete) {
            (Some(left), Some(right)) => Ok(semantics::holds(cond, left, right, 64)),
            _ => {
                let test = smt::condition(cond, &left.text, &right.text, 64);
                self.state.decide(&test, first)
            }
        }
    }
    fn load(&mut self, address: u64, width: u8) -> Evaluation<Term> {
        let value = self.state.eval(
            self.binary,
            &Expr::Load {
                addr: Box::new(Expr::number(address)),
                width,
                signed: false,
            },
        )?;
        self.state.require_defined(&value, u32::from(width) * 8)?;
        Ok(value)
    }
    fn store(&mut self, address: u64, value: &Term, width: u8) -> Evaluation<()> {
        Ok(self
            .state
            .store(self.binary.image(), address, value, width)?)
    }
}

impl Registers for Adapter<'_, '_> {
    fn operand(&mut self, operand: &Expr, bits: u32) -> Evaluation<Term> {
        let value = self.state.eval(self.binary, operand)?;
        self.state.require_defined(&value, bits)?;
        Ok(value)
    }
    fn assign(&mut self, register: RegRef, value: Term) -> Evaluation<()> {
        let value = self.state.low(&value, u32::from(register.width))?;
        self.state.registers.insert(register.index, value);
        Ok(())
    }
    fn arm(&mut self) -> Option<&mut Arm<Term>> {
        Some(&mut self.state.process.arm)
    }
}

impl Domain for Adapter<'_, '_> {
    type Byte = Term;

    fn error(&self, message: &str) -> Failure {
        invalid(message).into()
    }
    fn image(&self) -> &Image {
        self.binary.image()
    }
    fn bound(&self) -> usize {
        self.state.model_bound()
    }
    fn largest(&self) -> u64 {
        1 << 16
    }
    fn tick(&mut self) -> Evaluation<()> {
        self.state.tick()
    }

    fn operation(&mut self, op: Operation, args: &[Term]) -> Evaluation<Term> {
        let known: Option<Vec<u64>> = args.iter().map(|arg| arg.concrete).collect();
        if let Some(args) = known {
            return Ok(Term::constant(semantics::apply(op, &args)));
        }
        let names = (0..args.len()).map(|index| Expr::reg(index as _, 64));
        let applied = Expr::Apply {
            op,
            args: names.collect(),
        };
        let operands: Vec<(&Expr, &str)> = (vlk_ir::ir::visit::children(&applied).into_iter())
            .zip(args.iter().map(|arg| arg.text.as_str()))
            .collect();
        let value = self.state.translate(&applied, &operands)?;
        Ok(self.state.bind(value.term)?)
    }

    fn stored(value: Term) -> Term {
        value
    }
    fn loaded(byte: Term) -> Term {
        byte
    }

    fn parameter(&mut self, index: usize, bits: u32) -> Evaluation<Term> {
        let value = self.state.argument(self.binary, self.convention, index)?;
        self.state.require_defined(&value, bits)?;
        Ok(self.state.low(&value, bits)?)
    }
    fn register(&mut self, register: RegisterIndex) -> Evaluation<Term> {
        Ok(self.state.read_register(register)?)
    }

    fn read(&mut self, address: u64, length: usize) -> Evaluation<Vec<Term>> {
        (0..length)
            .map(|offset| self.state.byte(self.binary, address, offset))
            .collect()
    }
    fn write(&mut self, address: u64, bytes: &[Term]) -> Evaluation<()> {
        Ok(self.state.write_memory(self.binary, address, bytes)?)
    }
    fn relocate(&mut self, address: u64, value: u64) -> Evaluation<()> {
        let image = self.binary.image();
        let width = vlk_arch::arch::pointer_bytes(image.isa);
        let mapped = self
            .state
            .mapped_memory(image)
            .check(address, width.into(), false);
        if !mapped {
            return Err(self.error("invalid import slot"));
        }
        let memory = Rc::make_mut(&mut self.state.memory);
        for (offset, byte) in value
            .to_le_bytes()
            .into_iter()
            .take(width.into())
            .enumerate()
        {
            memory.insert(address + offset as u64, Term::constant(u64::from(byte)));
        }
        Ok(())
    }
    fn allocate(&mut self, size: u64) -> Evaluation<u64> {
        self.state.allocate_bytes(self.binary, size, size)
    }

    fn request(&mut self, size: u64, known: u64) -> Evaluation<u64> {
        self.state.allocate(self.binary, size, known)
    }
    fn move_block(&mut self, from: u64, to: u64, length: u64) -> Evaluation<()> {
        // Bytes that nothing wrote or read stay unknown in the new block.
        let known = self
            .state
            .uninitialized
            .range(from..from + length)
            .next()
            .map_or(length, |(&start, _)| start - from);
        if let Some(end) = self.state.uninitialized.remove(&to)
            && to + known < end
        {
            self.state.uninitialized.insert(to + known, end);
        }
        let mut bytes: Vec<(u64, Term)> = Vec::new();
        for held in [&*self.state.unwritten.borrow(), &self.state.memory] {
            bytes.extend(
                held.range(from..from + length)
                    .map(|(&at, byte)| (at, byte.clone())),
            );
        }
        for (at, byte) in bytes {
            Rc::make_mut(&mut self.state.memory).insert(to + (at - from), byte);
        }
        Ok(())
    }
    fn allocations(&mut self) -> &mut BTreeMap<u64, u64> {
        &mut self.state.allocations
    }
    fn errno_address(&self) -> Evaluation<u64> {
        self.state.errno_address(self.binary)
    }

    fn input(&mut self, consume: bool) -> Evaluation<Option<Term>> {
        self.state.tick()?;
        let byte = self.state.stdin.get(self.state.input_position).cloned();
        if consume && byte.is_some() {
            self.state.input_position += 1;
        }
        Ok(byte)
    }
    fn remaining_input(&self) -> Vec<Term> {
        self.state.stdin[self.state.input_position..].to_vec()
    }
    fn reads_standard_input(&self, descriptor: u32) -> bool {
        self.state.options.stdin_descriptors.contains(&descriptor)
    }
    fn output(&mut self, descriptor: usize, bytes: Vec<Term>) -> Evaluation<()> {
        // Reports hold standard output only.
        if descriptor == 1 {
            let length = self.state.stdout.len().saturating_add(bytes.len());
            if length > crate::emulation::HEAP_SIZE as usize {
                return Err(self.error("captured output exceeds 16 MiB"));
            }
            self.state.stdout.extend(bytes);
        }
        Ok(())
    }
    fn standard_streams(&self) -> [u64; 3] {
        self.state.standard_streams
    }
    fn files(&mut self) -> &mut Files<Term> {
        &mut self.state.files
    }

    fn process(&mut self) -> &mut Process<Term> {
        &mut self.state.process
    }
    fn conditions(&self) -> &AntiAnalysisOptions {
        &self.state.options.anti_analysis
    }
    fn time(&self) -> Evaluation<u64> {
        Ok(match &self.state.options.time {
            Some(time) => time.value()?,
            None => 0,
        })
    }
    fn protect(&mut self, _address: u64, _length: u64, _access: u64) -> Evaluation<u32> {
        Err(self.error("mprotect is not modeled for symbolic execution"))
    }

    fn at_most(&mut self, mut value: Term, largest: u64) -> Evaluation<Term> {
        value.bits = value.bits.min(64 - largest.leading_zeros());
        Ok(value)
    }
    fn replaces_scanned_digits(&self) -> bool {
        true
    }
    fn scanned_integer(&mut self, token: Token) -> Evaluation<Term> {
        let source = self.state.symbolic()?;
        let raw = format!("((_ extract 31 0) {})", source.text);
        if !token.canonical {
            let limit = 10u64.saturating_pow(token.digits as u32) - 1;
            let negative = token.sign == Some(b'-');
            let largest = match (token.signed, negative) {
                (true, true) => 1 << 31,
                (true, false) => (1 << 31) - 1,
                (false, _) => u64::from(u32::MAX),
            };
            let limit = limit.min(largest) as u32;
            let constraint = if negative {
                let magnitude = format!("(bvneg {raw})");
                format!("(bvule {magnitude} (_ bv{limit} 32))")
            } else {
                format!("(bvule {raw} (_ bv{limit} 32))")
            };
            self.state.assignment = None;
            Rc::make_mut(&mut self.state.constraints).push(constraint);
        }
        let value = self.state.bind(if token.signed {
            smt::signed(&raw, 32)
        } else {
            format!("((_ zero_extend 32) {raw})")
        })?;
        self.state.scanned_integers.push(ScannedInteger {
            start: self.state.input_position + token.offset,
            length: token.length,
            whitespace: token.whitespace,
            sign: token.sign,
            digits: token.digits,
            unsigned: !token.signed,
            canonical: token.canonical,
            value: value.clone(),
        });
        Ok(value)
    }
}
