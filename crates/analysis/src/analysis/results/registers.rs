//! The registers a function that returns several values returns them in: Go gives the
//! integers and the floats registers of their own, in the order of the results. Elsewhere
//! they are the members of a structure, whose floats come back in float registers.

use vlk_arch::arch::RegisterIndex;
use vlk_base::target::{FloatAbi, Isa};
use vlk_ir::ir::{Block, ResultRegister, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_loader::loader::dwarf::go_results;
use vlk_program::program::{FloatOfCall, FloatsShown, Program};
use vlk_types::types::{CType, Convention, Precision, Registers};

use super::super::body_shown;
use super::super::float_result::{self, Made, left_on_every_path, made_to_return};
use super::super::import_arguments::{results_of, undeclared};
use super::{Uses, furthest};

/// How many calls in a row may each return the floats of the next.
const PASSED_ON: u8 = 2;

/// The integers the function at `addr` returns before the floats; a list of one where it
/// is not known to return more. Those of Go's assembly ABI are on the stack, and a call
/// has each in the register of its position. A sequence that runs as a piece of its callers
/// returns what it leaves them in any register.
pub(crate) fn result_registers(program: &Program, addr: u64) -> Vec<ResultRegister> {
    let image = program.image();
    let left = crate::lift::aarch64::left_by_sequence(program, addr);
    if !left.is_empty() {
        return ResultRegister::integers(&left);
    }
    let assembly = crate::lift::convention_of(program, addr);
    if assembly.go_assembly() {
        let summary = super::super::summary::summary(program, addr);
        let results = summary
            .stack_results
            .iter()
            .filter(|(_, width)| *width != 0);
        let registers = assembly.results().iter().zip(results);
        return registers
            .map(|(&register, _)| ResultRegister {
                register,
                ty: CType::I64,
            })
            .collect();
    }
    if let Some(values) = super::super::wide_values::of_go(program, addr) {
        let results = values.results.iter().cloned();
        return results
            .map(|(register, ty)| ResultRegister { register, ty })
            .collect();
    }
    let convention = crate::lift::language_convention(image, addr);
    let floats = float_results(program, addr);
    let further = super::further_results(program, addr);
    let integers = if floats.is_empty() || further > 0 {
        further + 1
    } else if !convention.go_registers() {
        // Of one float alone the code shows only that an integer comes with it.
        let made = floats.len() == 1 && floats_made(program, addr, PASSED_ON) == 1;
        usize::from(made || first_integer_used(program, addr))
    } else if let Some(stated) = super::stated_results(image, addr) {
        stated
    } else {
        usize::from(
            super::super::summary::summary(program, addr).float_return == 0
                && !super::ignored_by_callers(program, addr),
        )
    };
    let word = if vlk_arch::arch::register_pairs(image.isa) {
        CType::I32
    } else {
        CType::I64
    };
    ResultRegister::integers(&convention.integer_results()[..integers])
        .into_iter()
        .map(|result| ResultRegister {
            ty: word.clone(),
            ..result
        })
        .chain(float_members(
            image.isa,
            image.float_abi,
            convention,
            &floats,
        ))
        .collect()
}

/// The registers of `floats` as members of the structure that holds the results.
pub(crate) fn float_members(
    isa: Isa,
    abi: FloatAbi,
    convention: Convention,
    floats: &[Option<Precision>],
) -> Vec<ResultRegister> {
    let holds = |precision| floats.contains(&Some(precision));
    let one_type = if holds(Precision::Single) && !holds(Precision::Double) {
        Precision::Single
    } else {
        Precision::Double
    };
    let registers = float_registers(convention).iter().enumerate();
    registers
        .zip(floats)
        .map(|((at, &register), held)| {
            let precision = match convention {
                // Only floats of one type come back in more than one register.
                Convention::Aapcs64
                | Convention::AppleArm64
                | Convention::WindowsArm64
                | Convention::Elfv2 => one_type,
                // Each register holds eight bytes: a float with another after it would
                // share the first.
                Convention::SysV if at + 1 < floats.len() => Precision::Double,
                _ if !abi.in_registers(8) => Precision::Single,
                _ => held.unwrap_or(Precision::Double),
            };
            ResultRegister {
                register,
                ty: CType::Named(precision.held(isa, abi).name().to_owned()),
            }
        })
        .collect()
}

/// The registers whose uses after a call a [`ResultUse`] tells, in its order.
pub(super) fn followed_registers(convention: Convention) -> Vec<RegisterIndex> {
    let integers = convention.integer_results();
    let first = (!convention.go_registers()).then_some(&integers[..1]);
    [&integers[1..], float_registers(convention)]
        .into_iter()
        .chain(first)
        .flatten()
        .copied()
        .collect()
}

pub(super) fn float_registers(convention: Convention) -> &'static [RegisterIndex] {
    if convention.several_values() {
        convention.float_results()
    } else {
        &[]
    }
}

/// The bits of `uses`, one of a [`ResultUse`], for the float registers.
fn of_floats(convention: Convention, uses: u32) -> u32 {
    let floats = float_registers(convention).len();
    uses >> (convention.integer_results().len() - 1) & ((1 << floats) - 1)
}

/// Whether a caller of the function at `addr` reads the first integer register after a
/// call, or hands it to a function that takes it, and the function writes it.
fn first_integer_used(program: &Program, addr: u64) -> bool {
    let image = program.image();
    let convention = crate::lift::language_convention(image, addr);
    let first = 1 << (followed_registers(convention).len() - 1);
    let written = || {
        body_shown::of_code(program, addr)
            .is_some_and(|shown| shown.written.contains(convention.integer_results()[0]))
    };
    let handed_on = || {
        super::uses_by_callers(program, addr)
            .iter()
            .any(|(_, uses)| {
                convention.mixed_results()
                    && uses.handed.iter().any(|(callee, _, handed)| {
                        handed & first != 0
                            && *callee != addr
                            && !undeclared(image, *callee)
                            && super::super::summary::summary(program, *callee)
                                .arguments
                                .is_some_and(|arguments| {
                                    let mut registers = arguments.registers();
                                    registers
                                        .any(|register| register == convention.integer_results()[0])
                                })
                    })
            })
    };
    // One that returns its first argument as it came does not write the register.
    let argument = convention.mixed_results()
        && convention.arguments().first() == convention.integer_results().first();
    first_integer_read(program, addr) && (undeclared(image, addr) || argument || written())
        || (undeclared(image, addr) || written()) && handed_on()
}

/// Whether a caller of the function at `addr` reads the first integer register after a call.
pub(crate) fn first_integer_read(program: &Program, addr: u64) -> bool {
    let convention = crate::lift::language_convention(program.image(), addr);
    let first = 1 << (followed_registers(convention).len() - 1);
    let callers = super::uses_by_callers(program, addr);
    callers.iter().any(|(_, uses)| uses.read & first != 0)
}

/// Whether a caller of the function at `addr` reads the first float register after a call.
pub(in crate::analysis) fn first_float_read(program: &Program, addr: u64) -> bool {
    let convention = crate::lift::language_convention(program.image(), addr);
    let callers = super::uses_by_callers(program, addr);
    (callers.iter()).any(|(_, uses)| of_floats(convention, uses.read) & 1 != 0)
}

/// Whether nothing states the result of the function at `addr`, outside Go, and it may be
/// in float registers.
fn floats_unstated(image: &Image, addr: u64) -> bool {
    image.float_abi.in_registers(4) && (undeclared(image, addr) || !super::declared(image, addr))
}

/// The floats a function returns, with the precision where the code tells it. Of a Go
/// function they are those its debug information lists. Else they are those the function
/// leaves on every path, up to the last one that a caller uses or, outside Go, that
/// its own code makes only to return.
fn float_results(program: &Program, addr: u64) -> Vec<Option<Precision>> {
    let image = program.image();
    let go = crate::lift::language_convention(image, addr).go_registers();
    let stated = |addr| go_results::result_registers(image, addr).filter(|_| go);
    if let Some(stated) = stated(addr) {
        return stated.floats.iter().copied().map(Some).collect();
    }
    let count = super::settled(
        addr,
        float_registers(crate::lift::language_convention(image, addr)).len(),
        &program.facts().float_results,
        |addr| floats_used(program, addr),
        |addr| {
            if stated(addr).is_some() {
                usize::MAX
            } else {
                floats_left(program, addr, PASSED_ON).len()
            }
        },
    );
    if count == 0 {
        return Vec::new();
    }
    let mut left = floats_left(program, addr, PASSED_ON);
    left.truncate(count);
    left
}

/// How many of the floats the function at `addr` leaves its callers use, those before the
/// last one included, or its code shows it to return.
fn floats_used(program: &Program, addr: u64) -> Uses {
    let image = program.image();
    let convention = crate::lift::language_convention(image, addr);
    let none = |used| Uses {
        used,
        returned: Vec::new(),
    };
    let floats = float_registers(convention);
    if floats.is_empty() || super::assembly(image, addr) {
        return none(0);
    }
    let go = convention.go_registers();
    let (mut used, left) = if go {
        if let Some(stated) = go_results::result_registers(image, addr) {
            return none(stated.floats.len());
        }
        let returned = super::super::summary::summary(program, addr).float_return != 0;
        (usize::from(returned), floats.len())
    } else {
        let left = if floats_unstated(image, addr) {
            floats_left(program, addr, PASSED_ON).len()
        } else {
            0
        };
        if left == 0 {
            return none(0);
        }
        let kept = super::kept::registers(program, addr);
        let kept = floats.iter().rposition(|register| kept.contains(*register));
        let made = floats_made(program, addr, PASSED_ON);
        (made.max(kept.map_or(0, |last| last + 1)).min(left), left)
    };
    let kept = |uses| of_floats(convention, uses) & ((1 << left) - 1);
    let callers = super::uses_by_callers(program, addr);
    for (_, uses) in &callers {
        used = used.max(furthest(kept(uses.read)));
        for (callee, convention, handed) in &uses.handed {
            let handed = kept(*handed);
            // Outside Go the arguments of another function are found from its code or its
            // calls, so this one's own would repeat what is being decided.
            if furthest(handed) <= used || !go && (*callee == addr || undeclared(image, *callee)) {
                continue;
            }
            let Some(arguments) = super::super::summary::summary(program, *callee).arguments else {
                continue;
            };
            let taken = (0..floats.len())
                .filter(|&at| {
                    if go {
                        arguments.may_take(*convention, floats[at])
                    } else {
                        arguments.registers().any(|register| register == floats[at])
                    }
                })
                .fold(0, |taken, at| taken | 1 << at);
            used = used.max(furthest(handed & taken));
        }
    }
    let returned = callers
        .iter()
        .map(|(caller, uses)| (*caller, kept(uses.returned)))
        .filter(|(caller, bits)| *caller != addr && furthest(*bits) > used)
        .collect();
    Uses { used, returned }
}

/// The floats the function at `addr` leaves on every path to a return, from the first
/// register on, and outside Go up to the last one that it writes; of an import that nothing
/// declares, those its callers read. `passes` is the number of calls in a row whose floats
/// it may return.
fn floats_left(program: &Program, addr: u64, passes: u8) -> Vec<Option<Precision>> {
    program.facts().floats_left.get_or((addr, passes), || {
        let image = program.image();
        let convention = crate::lift::language_convention(image, addr);
        let go = convention.go_registers();
        if !go && undeclared(image, addr) {
            return floats_read(program, addr);
        }
        let shown = body_shown::of_code(program, addr);
        let left_by_call = |call: &FloatOfCall, at: usize| match *call {
            FloatOfCall::Stated(precision) => precision,
            // A path that returns the function's own floats adds none to the others.
            FloatOfCall::Of(callee) if callee == addr => Some(Precision::Double),
            FloatOfCall::Of(callee) => floats_left(program, callee, passes.checked_sub(1)?)
                .get(at)
                .map(|precision| precision.unwrap_or(Precision::Double)),
        };
        let mut left: Vec<Option<Precision>> = shown
            .iter()
            .flat_map(|shown| shown.floats.registers().enumerate())
            .map_while(|(at, returns)| left_on_every_path(returns, |call| left_by_call(call, at)))
            .collect();
        let returned = super::kept::returned_arguments(program, addr);
        for register in float_registers(convention).iter().skip(left.len()) {
            let Some((_, precision)) = returned.iter().find(|(kept, _)| kept == register) else {
                break;
            };
            left.push(*precision);
        }
        left
    })
}

/// What `blocks`, the body of the function at `addr` without the summaries of its callees,
/// show of the floats it may return. Outside Go they are none past the last of the registers
/// `written`, which it writes.
pub(in crate::analysis) fn floats_shown(
    image: &Image,
    addr: u64,
    blocks: &[Block],
    written: Registers,
) -> FloatsShown {
    let convention = crate::lift::language_convention(image, addr);
    let floats = float_registers(convention);
    let count = if convention.go_registers() {
        floats.len()
    } else {
        let last = floats
            .iter()
            .rposition(|register| written.contains(*register));
        last.map_or(0, |last| last + 1)
    };
    float_result::floats_shown(image, blocks, &floats[..count])
}

/// The floats that the callers of the import at `addr` read after a call, those before the
/// last one included.
fn floats_read(program: &Program, addr: u64) -> Vec<Option<Precision>> {
    let image = program.image();
    let convention = crate::lift::language_convention(image, addr);
    let callers = super::uses_by_callers(program, addr);
    let read = callers
        .iter()
        .map(|(_, uses)| furthest(of_floats(convention, uses.read)));
    let count = read.max().unwrap_or(0);
    float_registers(convention)[..count]
        .iter()
        .map(|&register| precision_read(program, addr, register))
        .collect()
}

/// The precision of the float that the callers of the function at `addr` read in `register`
/// after a call, where they agree.
pub(super) fn precision_read(
    program: &Program,
    addr: u64,
    register: RegisterIndex,
) -> Option<Precision> {
    let callers = super::uses_by_callers(program, addr);
    let mut read = callers
        .iter()
        .filter_map(|(caller, _)| super::body(program, *caller))
        .flat_map(|blocks| results_of(program.image(), &blocks, register, &|target| target == addr))
        .map(|(_, precision)| precision);
    let first = read.next()?;
    read.all(|precision| precision == first).then_some(first)
}

/// Whether the code of the function at `addr`, outside Go, leaves a value in the second
/// integer result register for nothing but its return. Where it has callers, they tell
/// whether it returns what a call left there, and of an import that nothing declares,
/// whether it returns anything there. With `unpaired` all of them are read before 64-bit
/// values are found in pairs of registers.
pub(in crate::analysis) fn second_left(program: &Program, addr: u64, unpaired: bool) -> bool {
    let unpaired = unpaired && vlk_arch::arch::register_pairs(program.image().isa);
    second_left_within(program, addr, PASSED_ON, unpaired)
}

fn second_left_within(program: &Program, addr: u64, passes: u8, unpaired: bool) -> bool {
    let known = &program.facts().second_left;
    known.get_or((addr, passes, unpaired), || {
        let image = program.image();
        let convention = crate::lift::language_convention(image, addr);
        let &[first, second, ..] = convention.integer_results() else {
            return false;
        };
        let shown = if unpaired {
            body_shown::of_unpaired_code
        } else {
            body_shown::of_code
        };
        if undeclared(image, addr) {
            let uses = super::uses_shown(program, addr, &shown);
            return uses.iter().any(|(_, uses)| uses.read & 1 != 0);
        }
        let Some(shown) = shown(program, addr) else {
            return false;
        };
        // What a call left counts only where its callee leaves more than a constant, which
        // hand-written code may leave as well.
        let [other, constant] = shown.leaves_second;
        if other || constant && passes == PASSED_ON {
            return true;
        }
        if !crate::lift::transfers::callers(program, addr).is_empty() {
            return false;
        }
        let left_by = |callee| {
            passes.checked_sub(1).is_some_and(|passes| {
                (undeclared(image, callee) || !super::declared(image, callee))
                    && second_left_within(program, callee, passes, unpaired)
            })
        };
        let callees = &shown.callees;
        let mut called = callees
            .functions(addr)
            .chain(callees.interior.iter().copied());
        if !callees.imports && !called.any(left_by) {
            return false;
        }
        let blocks = if unpaired {
            super::super::import_arguments::lifted(program, addr)
        } else {
            super::body(program, addr)
        };
        let Some(blocks) = blocks else {
            return false;
        };
        let blocks = super::cleared::without_clearing(image, addr, convention, &blocks);
        let of_call = |stmt: &Stmt| crate::lift::called(image, stmt).is_some_and(left_by);
        blocks.iter().flat_map(|block| &block.stmts).any(of_call)
            && made_to_return(
                image,
                super::super::summary::whole(image, addr, &blocks),
                addr,
                &[first, second],
                &|stmt| {
                    Some(if of_call(stmt) {
                        vec![first, second]
                    } else {
                        vec![first]
                    })
                },
            )
            .is_some_and(|made| made == [Made::Call, Made::Call])
    })
}

/// How many floats the code of the function at `addr`, outside Go, shows it to return in a
/// structure: up to the last register past the first in which it leaves a value that
/// serves nothing else, or as many as a call left whose structure it keeps. One is the
/// member beside an integer that the code makes for nothing else either, unless all
/// callers leave one of the two alone. Where the function has callers, they tell whether
/// it returns what a call left. `passes` is the number of calls in a row whose floats it
/// may return.
fn floats_made(program: &Program, addr: u64, passes: u8) -> usize {
    program.facts().floats_made.get_or((addr, passes), || {
        let image = program.image();
        let Some(blocks) = super::body(program, addr) else {
            return 0;
        };
        let convention = crate::lift::language_convention(image, addr);
        let blocks = super::cleared::without_clearing(image, addr, convention, &blocks);
        let integers = convention.integer_results();
        let floats = float_registers(convention);
        let of_call = |stmt: &Stmt| {
            let (Some(callee), Some(passes)) =
                (crate::lift::called(image, stmt), passes.checked_sub(1))
            else {
                return 0;
            };
            if undeclared(image, callee) {
                // One alone may be all that it returns.
                Some(floats_left(program, callee, passes).len())
                    .filter(|left| *left > 1)
                    .unwrap_or(0)
            } else if floats_unstated(image, callee) {
                floats_made(program, callee, passes)
            } else {
                0
            }
        };
        let made = |of_call: &dyn Fn(&Stmt) -> usize| {
            let registers = [integers, floats].concat();
            let made = made_to_return(
                image,
                super::super::summary::whole(image, addr, &blocks),
                addr,
                &registers,
                &|stmt| {
                    let count = of_call(stmt);
                    let beside = if count == 1 { &integers[..1] } else { &[] };
                    Some([beside, &floats[..count]].concat())
                },
            );
            made.unwrap_or_default()
        };
        let stmts = || blocks.iter().flat_map(|block| &block.stmts);
        let assigned = |registers: &[RegisterIndex]| {
            stmts().any(|stmt| {
                matches!(&stmt.kind, StmtKind::Assign { dest, .. }
                    if registers.contains(&dest.index))
            })
        };
        let mixed =
            convention.mixed_results() && assigned(&integers[..1]) && assigned(&floats[..1]);
        let own = if mixed || assigned(floats.get(1..).unwrap_or_default()) {
            let made = made(&|_| 0);
            let (of_integers, of_floats) = made.split_at(integers.len().min(made.len()));
            let last = of_floats.iter().rposition(|made| made.shown());
            let left_alone = |one, other| super::left_alone_by_callers(program, addr, one, other);
            // What only comes with the first integer, as a remainder with its quotient, is no
            // second one, which no result has beside a float.
            let second = || {
                of_integers[1..].iter().any(|made| made.shown())
                    && super::returned::leaves_unread(program, &blocks, integers[1], true)
            };
            // Where a structure of both comes back in registers of one kind, an integer made
            // for nothing else is the result beside a first float that is not.
            let integer = !convention.mixed_results()
                && of_integers.first() == Some(&Made::Own)
                && !of_floats[0].shown();
            match last {
                _ if integer => 0,
                Some(0)
                    if mixed
                        && of_floats[0] == Made::Own
                        && of_integers[0] == Made::Own
                        && !second()
                        && !left_alone(integers[0], floats[0])
                        && !left_alone(floats[0], integers[0]) =>
                {
                    1
                }
                Some(0) | None => 0,
                Some(last) => last + 1,
            }
        } else {
            0
        };
        let passed = if crate::lift::transfers::callers(program, addr).is_empty() {
            stmts().map(of_call).max().unwrap_or(0)
        } else {
            0
        };
        let keeps = || {
            let made = made(&of_call);
            let kept = |at: usize| made.get(at).is_none_or(|made| made.shown());
            if passed == 1 {
                kept(0) && kept(integers.len())
            } else {
                (1..passed).all(|at| kept(integers.len() + at))
            }
        };
        if passed > own && keeps() { passed } else { own }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The results of the functions of `code`, which start at `starts`.
    fn results_of_code(isa: Isa, code: &[u8], starts: &[u64]) -> Vec<Vec<(RegisterIndex, String)>> {
        let mut image = Image::from_code(isa, 0, code.to_vec());
        let ends = starts.iter().skip(1).copied().chain([code.len() as u64]);
        for (&addr, end) in starts.iter().zip(ends) {
            let function = vlk_loader::loader::Function {
                addr,
                size: Some(end - addr),
                size_estimated: false,
                name: None,
                aliases: Vec::new(),
                library: None,
                sources: Vec::new(),
            };
            image.functions.insert(addr, function);
        }
        let program = Program::new(image);
        let results = |addr: &u64| {
            result_registers(&program, *addr)
                .into_iter()
                .map(|result| (result.register, result.ty.to_string()))
                .collect()
        };
        starts.iter().map(results).collect()
    }

    fn named(results: &[(RegisterIndex, &str)]) -> Vec<(RegisterIndex, String)> {
        let owned = |(register, ty): &(RegisterIndex, &str)| (*register, (*ty).to_owned());
        results.iter().map(owned).collect()
    }

    #[test]
    fn a_function_returns_the_floats_it_makes_or_a_call_leaves() {
        let words = [
            // three(d0): fmov d1, #1.0; fmov d2, #2.0; fadd d1, d0, d1; fadd d2, d0, d2; ret
            0x1e6e_1001_u32,
            0x1e60_1002,
            0x1e61_2801,
            0x1e62_2802,
            0xd65f_03c0,
            // The last of the three: str x30, [sp, #-16]!; bl three; fmov d0, d2;
            // ldr x30, [sp], #16; ret
            0xf81f_0ffe,
            0x97ff_fffa,
            0x1e60_4040,
            0xf841_07fe,
            0xd65f_03c0,
            // The three with one added to the first: str x30, [sp, #-16]!; bl three;
            // fmov d3, #1.0; fadd d0, d0, d3; ldr x30, [sp], #16; ret
            0xf81f_0ffe,
            0x97ff_fff5,
            0x1e6e_1003,
            0x1e63_2800,
            0xf841_07fe,
            0xd65f_03c0,
        ];
        let code: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
        let results = results_of_code(Isa::AArch64, &code, &[0, 0x14, 0x28]);
        let three = named(&[(32, "double"), (34, "double"), (36, "double")]);
        assert_eq!(results[0], three);
        assert!(results[1].len() < 2, "{:?}", results[1]);
        assert_eq!(results[2], three);
    }

    #[test]
    fn a_double_whose_single_another_value_is_made_of_is_no_result() {
        // float f(float a, int b, float c, int d) { return a * b + c * d; }
        // mtfprwa 0, 4; xscvsxdsp 3, 0; mtfprwa 0, 6; xscvsxdsp 0, 0; xsmulsp 0, 2, 0;
        // xsmaddasp 0, 1, 3; fmr 1, 0; blr
        let words = [
            0x7c04_01a6_u32,
            0xf060_04e0,
            0x7c06_01a6,
            0xf000_04e0,
            0xf002_0080,
            0xf001_1808,
            0xfc20_0090,
            0x4e80_0020,
        ];
        let code: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
        let results = results_of_code(Isa::PowerPc64, &code, &[0]);
        assert!(results[0].len() < 2, "{:?}", results[0]);
    }

    #[test]
    fn constants_each_put_in_both_halves_of_a_register_are_results() {
        // vspltisw 2, 1; vspltisw 3, 2; xvcvsxwdp 1, 34; xvcvsxwdp 2, 35; blr
        let words = [
            0x1041_038c_u32,
            0x1062_038c,
            0xf020_13e2,
            0xf040_1be2,
            0x4e80_0020,
        ];
        let code: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
        let results = results_of_code(Isa::PowerPc64, &code, &[0]);
        let types: Vec<&str> = results[0].iter().map(|(_, ty)| ty.as_str()).collect();
        assert_eq!(types, ["double", "double"]);
    }

    #[test]
    fn an_integer_and_a_float_a_caller_reads_are_both_returned() {
        let code = [
            // lea rax, [rdi + 1]; addsd xmm0, xmm0; ret
            0x48, 0x8d, 0x47, 0x01, 0xf2, 0x0f, 0x58, 0xc0, 0xc3,
            // push rax; call 0; cvtsi2sd xmm1, rax; addsd xmm0, xmm1; pop rax; ret
            0x50, 0xe8, 0xf1, 0xff, 0xff, 0xff, 0xf2, 0x48, 0x0f, 0x2a, 0xc8, 0xf2, 0x0f, 0x58,
            0xc1, 0x58, 0xc3,
        ];
        let results = results_of_code(Isa::X86_64, &code, &[0, 9]);
        assert_eq!(results[0], named(&[(0, "int64_t"), (18, "double")]));
        assert!(results[1].len() < 2, "{:?}", results[1]);
    }

    #[test]
    fn a_function_that_leaves_the_first_register_unset_returns_no_second() {
        // test edi, edi; `skip`; mov eax, 1; mov edx, 2; ret
        // push rax; call 0; mov eax, edx; pop rcx; ret
        let code = |skip: [u8; 2]| {
            [
                &[0x85, 0xff][..],
                &skip,
                &[0xb8, 1, 0, 0, 0, 0xba, 2, 0, 0, 0, 0xc3],
                &[0x50, 0xe8, 0xeb, 0xff, 0xff, 0xff, 0x89, 0xd0, 0x59, 0xc3],
            ]
            .concat()
        };
        let nops = results_of_code(Isa::X86_64, &code([0x90, 0x90]), &[0, 15]);
        assert_eq!(nops[0].len(), 2, "{:?}", nops[0]);
        let je = results_of_code(Isa::X86_64, &code([0x74, 0x05]), &[0, 15]);
        assert!(je[0].len() < 2, "{:?}", je[0]);
    }

    #[test]
    fn an_integer_and_a_float_made_for_nothing_else_are_both_returned() {
        // lea rax, [rdi + 1]; addsd xmm0, xmm0; ret
        let both = [0x48, 0x8d, 0x47, 0x01, 0xf2, 0x0f, 0x58, 0xc0, 0xc3];
        let results = results_of_code(Isa::X86_64, &both, &[0]);
        assert_eq!(results[0], named(&[(0, "int64_t"), (18, "double")]));
        // The same, and push rax; addsd xmm0, xmm0; call 0; pop rcx; ret
        let passed_on = [
            0x48, 0x8d, 0x47, 0x01, 0xf2, 0x0f, 0x58, 0xc0, 0xc3, 0x50, 0xf2, 0x0f, 0x58, 0xc0,
            0xe8, 0xed, 0xff, 0xff, 0xff, 0x59, 0xc3,
        ];
        let results = results_of_code(Isa::X86_64, &passed_on, &[0, 9]);
        assert_eq!(results[0], named(&[(0, "int64_t"), (18, "double")]));
        assert_eq!(results[1], results[0]);
        // mov eax, edi; cdq; idiv esi; addsd xmm0, xmm0; ret
        let quotient = [0x89, 0xf8, 0x99, 0xf7, 0xfe, 0xf2, 0x0f, 0x58, 0xc0, 0xc3];
        let results = results_of_code(Isa::X86_64, &quotient, &[0]);
        assert_eq!(results[0], named(&[(0, "int64_t"), (18, "double")]));
        // lea rax, [rdi + 1]; cvtsi2sd xmm0, rax; ret
        let one = [0x48, 0x8d, 0x47, 0x01, 0xf2, 0x48, 0x0f, 0x2a, 0xc0, 0xc3];
        let results = results_of_code(Isa::X86_64, &one, &[0]);
        assert!(results[0].len() < 2, "{:?}", results[0]);
        // addsd xmm0, xmm0; cvttsd2si rax, xmm0; ret
        let other = [0xf2, 0x0f, 0x58, 0xc0, 0xf2, 0x48, 0x0f, 0x2c, 0xc0, 0xc3];
        let results = results_of_code(Isa::X86_64, &other, &[0]);
        assert!(results[0].len() < 2, "{:?}", results[0]);
        // mov rax, rdi; mul rsi; cvtsi2sd xmm0, rdx; ret
        let high = [
            0x48, 0x89, 0xf8, 0x48, 0xf7, 0xe6, 0xf2, 0x48, 0x0f, 0x2a, 0xc2, 0xc3,
        ];
        let results = results_of_code(Isa::X86_64, &high, &[0]);
        assert!(results[0].len() < 2, "{:?}", results[0]);
        // movdqu xmm0, [rdi]; movhps [rsi], xmm0; mov eax, 7; ret
        let half = [
            0xf3, 0x0f, 0x6f, 0x07, 0x0f, 0x17, 0x06, 0xb8, 7, 0, 0, 0, 0xc3,
        ];
        let results = results_of_code(Isa::X86_64, &half, &[0]);
        assert!(results[0].len() < 2, "{:?}", results[0]);
    }

    #[test]
    fn the_address_a_switch_goes_to_is_not_returned_beside_a_float() {
        let mut code = vec![
            // cmp edi, 3; ja 0x2d; mov eax, edi; lea rcx, [rip + 0x37]
            0x83, 0xff, 0x03, 0x77, 0x28, 0x89, 0xf8, 0x48, 0x8d, 0x0d, 0x32, 0x00, 0x00, 0x00,
            // movsxd rax, dword ptr [rcx + 4*rax]; add rax, rcx; jmp rax
            0x48, 0x63, 0x04, 0x81, 0x48, 0x01, 0xc8, 0xff, 0xe0,
            // 0x17: addsd xmm0, xmm1; ret
            0xf2, 0x0f, 0x58, 0xc1, 0xc3, // 0x1c: mulsd xmm0, xmm1; ret
            0xf2, 0x0f, 0x59, 0xc1, 0xc3, // 0x21: subsd xmm0, xmm1; ret
            0xf2, 0x0f, 0x5c, 0xc1, 0xc3, // 0x26: divsd xmm0, xmm1; ret
            0xf2, 0x0f, 0x5e, 0xc1, 0xc3,
        ];
        code.resize(0x2d, 0x90);
        // 0x2d: sqrtsd xmm0, xmm1; ret
        code.extend([0xf2, 0x0f, 0x51, 0xc1, 0xc3]);
        code.resize(0x40, 0xcc);
        for case in [0x17_i32, 0x1c, 0x21, 0x26] {
            code.extend((case - 0x40).to_le_bytes());
        }
        let results = results_of_code(Isa::X86_64, &code, &[0]);
        assert!(results[0].len() < 2, "{:?}", results[0]);
    }

    #[test]
    fn a_riscv32_structure_of_a_float_and_another_member_comes_back_in_two_registers() {
        let words: [u32; 24] = [
            // A pair of floats: fadd.s fa1, fa0, fa0; fmv.s fa5, fa1; fmv.s fa0, fa5; ret
            0x00a5_75d3,
            0x20b5_87d3,
            0x20f7_8553,
            0x0000_8067,
            // Their difference: fsub.s fa0, fa0, fa1; ret
            0x08b5_7553,
            0x0000_8067,
            // The difference of a pair it calls for, handed on in place.
            0xff01_0113,
            0x0011_2623,
            0xfe1f_f0ef,
            0x00c1_2083,
            0x0101_0113,
            0xfe5f_f06f,
            // A float and an integer: fadd.s fa0, fa0, fa0; addi a0, a0, 2; ret
            0x00a5_7553,
            0x0025_0513,
            0x0000_8067,
            // Their difference: fcvt.s.w fa5, a0; fsub.s fa0, fa0, fa5; ret
            0xd005_77d3,
            0x08f5_7553,
            0x0000_8067,
            // The difference of a mixed pair, handed on in place.
            0xff01_0113,
            0x0011_2623,
            0xfe1f_f0ef,
            0x00c1_2083,
            0x0101_0113,
            0xfe1f_f06f,
        ];
        let code: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
        let starts = [0, 0x10, 0x18, 0x30, 0x3c, 0x48];
        let mut results = results_of_code(Isa::RiscV32, &code, &starts);
        assert_eq!(results.remove(0), named(&[(42, "float"), (43, "float")]));
        assert_eq!(results.remove(2), named(&[(0, "int32_t"), (42, "float")]));
        for (at, one) in results.iter().enumerate() {
            assert!(one.len() < 2, "{at}: {one:?}");
        }
    }

    #[test]
    fn a_sequence_returns_what_it_leaves_its_callers_in_any_register() {
        let words: [u32; 13] = [
            // fmov x8, d0; and w21, w8, #0xff; lsr x26, x8, #8; ret
            0x9e66_0008,
            0x1200_1d15,
            0xd348_fd1a,
            0xd65f_03c0,
            // mov w22, #0; str wzr, [sp, #8]; ret
            0x5280_0016,
            0xb900_0bff,
            0xd65f_03c0,
            // One that keeps x21: str x21, [sp, #-16]!; mov x21, x0; ldr x21, [sp], #16; ret
            0xf81f_0ff5,
            0xaa00_03f5,
            0xf841_07f5,
            0xd65f_03c0,
            // mov x0, x1; ret
            0xaa01_03e0,
            0xd65f_03c0,
        ];
        let code: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
        let results = results_of_code(Isa::AArch64, &code, &[0, 0x10, 0x1c, 0x2c]);
        assert_eq!(results[0], named(&[(21, "int64_t"), (26, "int64_t")]));
        assert_eq!(results[1], named(&[(22, "int64_t")]));
        for kept in &results[2..] {
            assert!(kept.iter().all(|(register, _)| *register == 0), "{kept:?}");
        }
    }

    /// `runtime.modf` returns the whole part and the fraction, of which `runtime.floor`
    /// returns the first.
    #[test]
    fn a_go_function_returns_the_floats_its_callers_read() {
        let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
            .join("tests/fixtures/go_probe_arm64_1_27");
        let program = Program::new(crate::lift::load(&path).unwrap());
        for (name, floats) in [("runtime.modf", vec![32, 34]), ("runtime.floor", vec![32])] {
            let mut functions = program.image().functions.values();
            let function = functions
                .find(|function| function.name.as_deref() == Some(name))
                .expect(name);
            let expected: Vec<_> = floats
                .into_iter()
                .map(|register| ResultRegister {
                    register,
                    ty: CType::Named("double".to_owned()),
                })
                .collect();
            assert_eq!(
                result_registers(&program, function.addr),
                expected,
                "{name}"
            );
        }
    }
}
