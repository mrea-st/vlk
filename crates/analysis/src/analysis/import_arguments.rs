//! How many arguments an import that nothing declares takes at least, and the float it
//! returns, as the calls of it in the program show. A write of an argument register that only one
//! call can read is there for that call; a register that merely still holds
//! a value says nothing, unless a later one is set.

mod counts;
mod entries;
mod given;
mod named;
mod pairs;
mod pointers;
mod result_address;
mod singles;
mod states;
mod unread;

use std::cell::LazyCell;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use vlk_arch::arch::RegisterIndex;

use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};

use super::results::kept::takes;
use entries::{Entries, Places};
use named::Named;
pub(super) use result_address::result_addresses;
use vlk_arch::arch::vector_half;
use vlk_base::target::Isa;
use vlk_ir::ir::cfg::{Cfg, Place, analysis, forward, visit};
use vlk_ir::ir::{BinOp, Block, Call, Expr, FunctionIr, Operation, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_program::program::{
    Arguments, ByCallee, CallState, EntryReads, FloatLeft, FloatReads, Further, ImportArguments,
    ImportCallers, Paired, PointerCall, Program, RegisterCalls, RegisterState as Register,
    RegistersGiven, Summary, Undecided, UsedFloats, Written,
};
use vlk_types::types::{
    AbiLocation, AbiPiece, CType, CallKind, Convention, Passing, Precision, RegisterClass,
    Registers, ValueAbi,
};

/// Where the value of a register comes from.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Source {
    /// The caller of the function.
    Entered,
    /// The result of the call at a place, or what unwinding leaves for a landing pad.
    Given(Option<(usize, usize)>),
    /// A call or unknown code left it changed.
    Lost,
    Write(usize, usize),
}

/// For each register, where its value may come from, ascending.
type Sources = Vec<Vec<Source>>;

/// Whether a register holds the result of a call, whichever way the code came.
fn given(sources: &[Source]) -> bool {
    !sources.is_empty() && (sources.iter()).all(|source| matches!(source, Source::Given(_)))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Reader {
    Call(usize, usize),
    /// Several, on ways apart from each other.
    Calls,
    Other,
}

/// What one call shows: its integer and its floating-point argument
/// registers, in order, and the one for the address of a result in memory.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct Site {
    target: u64,
    at: Option<u64>,
    integers: Vec<Register>,
    floats: Vec<Register>,
    result_address: Option<Register>,
    /// Whether it passes an argument on the stack once these registers are taken, each by
    /// an argument or to align one.
    full: bool,
    /// Whether it passes one there before they are, under a convention that only further
    /// arguments go there so.
    further: bool,
    /// The integer registers, from the lowest bit, of parameters the function has no other
    /// use for than to hand them on.
    unused: u16,
    values: counts::Values,
    /// Whether it tells how many vector registers it uses.
    counts_vectors: bool,
    tail: bool,
    /// Whether a value of two words may leave a register out before it.
    aligned: bool,
    doubles: pairs::Doubles,
}

impl Site {
    /// Takes the first `count` integer registers for those that hold an argument, and the
    /// floating-point ones only where they are set for the call.
    fn name(&mut self, count: usize) {
        self.integers[count..].fill(Register::Lost);
        for state in &mut self.floats {
            if *state != Register::Set {
                *state = Register::Lost;
            }
        }
    }

    /// Takes the first `count` integer registers, and no others, for arguments.
    fn settle(&mut self, count: usize) {
        let set: Vec<bool> = (self.integers.iter())
            .map(|state| *state == Register::Set)
            .collect();
        // One that a value of two words may leave out stays what it is.
        let skipped = |position: usize| {
            self.aligned
                && position % 2 == 1
                && set.get(position + 1..position + 3) == Some(&[true, true])
        };
        for (position, state) in self.integers.iter_mut().enumerate() {
            if position < count {
                if !skipped(position) {
                    *state = Register::Set;
                }
            } else if *state == Register::Set {
                *state = Register::Held;
            }
        }
    }
}

/// Whether the calls of an import show that it returns its result in memory: the
/// register for its address is no argument, so what is written there for these calls
/// alone is that address.
fn returns_in_memory<'a>(sites: impl Iterator<Item = &'a Site>) -> bool {
    let mut set = false;
    for site in sites {
        match site.result_address {
            Some(Register::Set) => set = true,
            Some(Register::Kept | Register::Shared | Register::Entered) => {}
            _ => return false,
        }
    }
    set
}

/// Whether they leave that open: some call puts what may be such an address in the register,
/// and none leaves it what another call did.
fn may_return_in_memory<'a>(mut sites: impl Iterator<Item = &'a Site> + Clone) -> bool {
    let address =
        |site: &Site| matches!(site.result_address, Some(Register::Set | Register::Shared));
    let lost = |site: &Site| matches!(site.result_address, Some(Register::Lost | Register::Given));
    sites.clone().any(address) && !sites.any(lost)
}

/// How many arguments of one kind every call of an import passes: the
/// fewest any call shows, as those of a variadic function differ, unless the
/// calls that show fewer may hand on parameters in the registers up to the most.
/// Calls that may pass more, in a register they also keep, count only where all of
/// them do. None where no call shows one, or where another call left one of
/// them changed.
fn count<'a>(sites: impl Iterator<Item = &'a [Register]> + Clone) -> Option<usize> {
    let shown = |may_pass_more: bool| {
        sites.clone().filter_map(move |registers| {
            let count = last_set(registers)?;
            let handed = registers[count..]
                .iter()
                .take_while(|register| register.in_place());
            (registers[count..].contains(&Register::Kept) == may_pass_more)
                .then(|| (count, count + handed.count()))
        })
    };
    let shown = shown(shown(false).next().is_none());
    let least = shown.clone().map(|(count, _)| count).min()?;
    let most = shown.clone().map(|(count, _)| count).max()?;
    let agreed = if shown.clone().all(|(_, may)| may >= most) {
        most
    } else {
        least
    };
    let mut sites = sites;
    sites
        .all(|registers| !registers[..agreed].contains(&Register::Lost))
        .then_some(agreed)
}

/// How many of `registers` a call passes at least, where it sets one.
fn last_set(registers: &[Register]) -> Option<usize> {
    registers
        .iter()
        .rposition(|register| *register == Register::Set)
        .map(|last| last + 1)
}

/// What a call shows of the positions its arguments take, under a convention that
/// counts floating-point arguments with the integer ones.
struct Placed {
    registers: Vec<Register>,
    /// The positions with an integer and with a floating-point argument, from the
    /// lowest bit.
    integers: u16,
    floats: u16,
    /// Whether a parameter in place may be an argument before one of the
    /// floating-point ones, which would then take a later position.
    open: bool,
    /// The positions taken for a floating-point argument whose integer register is as the
    /// function was entered: a parameter it only hands on may be there.
    unread: u16,
}

fn placed(site: &Site, convention: Convention) -> Placed {
    let mut placed = Placed {
        registers: Vec::new(),
        integers: 0,
        floats: 0,
        open: false,
        unread: 0,
    };
    // The PowerPC ELF v2 ABI takes the floating-point registers in order, whatever the
    // positions of their arguments.
    let in_order = convention == Convention::Elfv2;
    let passed = last_set(&site.floats).unwrap_or(0);
    let mut taken = 0;
    for (position, integer) in site.integers.iter().enumerate() {
        let place = if in_order { taken } else { position };
        let float = site.floats.get(place).copied().unwrap_or(Register::Held);
        let known = *integer == Register::Set || integer.in_place();
        // Written, if not for this call alone, while nothing writes or reads the other.
        let written = !in_order
            && matches!(integer, Register::Entered | Register::Lost)
            && site.floats.get(position) == Some(&Register::Held);
        // The register of a position a float takes holds no argument.
        let only_use = in_order && site.unused >> position & 1 != 0;
        let float_here = if in_order {
            *integer != Register::Set && !only_use && (place < passed || !known && float.in_place())
        } else {
            float == Register::Set || written || !known && float.in_place()
        };
        placed.open |= in_order && place < passed && *integer == Register::Handed;
        if (in_order && float_here || written) && *integer == Register::Entered {
            placed.unread |= 1 << position;
        }
        if float_here {
            taken += 1;
            placed.floats |= 1 << position;
        }
        // Win64 passes a float that no prototype names in both registers of its position.
        if *integer == Register::Set && !float_here || only_use {
            placed.integers |= 1 << position;
        }
        placed.registers.push(match (float_here, *integer, float) {
            (_, Register::Set, _) => Register::Set,
            (true, _, _) if in_order && place < passed => Register::Set,
            (true, _, float) => float,
            (false, Register::Lost, Register::Entered) if !in_order => Register::Held,
            (false, integer, _) => integer,
        });
    }
    placed
}

/// The positions of the floating-point arguments, from the lowest bit, among those
/// every call passes, and how many those are: up to where one call sets the integer and
/// one the floating-point register of a position. A call that only hands parameters on
/// tells which of the two registers a position takes where no other call does.
fn positions(sites: &[Site], convention: Convention) -> Option<(u16, usize)> {
    let mut sites: Vec<Placed> = sites.iter().map(|site| placed(site, convention)).collect();
    let set = sites.iter().fold(0, |set, site| set | site.integers);
    sites.retain(|site| site.unread & set == 0);
    let certain = sites
        .iter()
        .any(|site| !site.open && last_set(&site.registers).is_some());
    let sites = || sites.iter().filter(|site| !certain || !site.open);
    let count = count(sites().map(|site| site.registers.as_slice()))?;
    let (integers, floats) = sites()
        .filter(|site| last_set(&site.registers).is_some())
        .fold((0, 0), |(integers, floats), site| {
            (integers | site.integers, floats | site.floats)
        });
    let handed = sites()
        .filter(|site| !site.open && last_set(&site.registers).is_none())
        .fold(0, |handed, site| handed | site.floats);
    let count = count.min((integers & floats).trailing_zeros() as usize);
    let within = ((1u32 << count) - 1) as u16;
    Some(((floats | handed & !integers) & within, count))
}

/// The leading floats a call under o32 passes in floating-point registers.
#[derive(Debug, PartialEq, Eq)]
struct Leading {
    floats: Vec<Precision>,
    /// How many argument words they take.
    words: usize,
    /// Up to which integer register the call passes the others.
    integers: usize,
}

/// How many leading floats the call at `site` shows under o32: those it sets, and one it
/// was entered with where the word it would take is known to hold no argument.
fn floats_shown(site: &Site) -> usize {
    let handed = site.floats.first() == Some(&Register::Handed)
        && site.integers.first() == Some(&Register::Lost)
        && last_set(&site.integers).is_some();
    last_set(&site.floats).unwrap_or(usize::from(handed))
}

/// The leading floats the calls of an import show under o32. None where they show none,
/// or one passes an integer in the place of the first.
fn leading_floats(sites: &[Site]) -> Option<Leading> {
    let shown = || sites.iter().filter(|site| floats_shown(site) != 0);
    let count = shown().map(floats_shown).min()?;
    let contradicts = |site: &Site| {
        site.integers.first() == Some(&Register::Set)
            || site.floats[..count].contains(&Register::Lost)
    };
    if sites.iter().any(contradicts) {
        return None;
    }
    // A double takes two words, and the next argument tells which each float is.
    let set: Vec<_> = sites
        .iter()
        .filter_map(|site| Some(&site.integers[..last_set(&site.integers)?]))
        .collect();
    let most = set.iter().map(|words| words.len()).max().unwrap_or(0);
    // A parameter in place before an argument is one too, unless another call shows that
    // the word is none.
    let next = (count..most).find(|word| {
        let mut states = set.iter().filter_map(|words| words.get(*word));
        states.clone().any(|state| *state == Register::Set) || states.all(|state| state.in_place())
    });
    let words = next.map_or(2 * count, |next| next.min(2 * count));
    let floats = match words - count {
        0 => vec![Precision::Single; count],
        1 if count == 2 => vec![Precision::Double, Precision::Single],
        _ => vec![Precision::Double; count],
    };
    let integers = self::count(sites.iter().map(|site| &site.integers[words..]))
        .map_or(0, |integers| integers + words);
    Some(Leading {
        floats,
        words,
        integers,
    })
}

/// What the calls of one import show of its arguments; `None` where they show none, which
/// does not say that it takes none.
fn arguments(
    sites: &[Site],
    convention: Convention,
    float_registers: &[RegisterIndex],
) -> Option<Arguments> {
    if convention.counts_floats_with_integers() {
        let (positions, count) = positions(sites, convention)?;
        let floats = (0..count).map(|position| positions >> position & 1 != 0);
        return Some(at_positions(convention, float_registers, floats));
    }
    let count = |kind: fn(&Site) -> &[Register]| count(sites.iter().map(kind));
    if convention == Convention::O32 && sites.iter().any(|site| floats_shown(site) != 0) {
        let Some(leading) = leading_floats(sites) else {
            return (sites.len() > 1).then(|| least(convention, std::iter::empty(), false));
        };
        let integers = convention.arguments().iter();
        let integers = integers.take(leading.integers).skip(leading.words);
        let registers = float_registers.iter().take(leading.floats.len());
        let mut arguments = least(convention, registers.chain(integers).copied(), false);
        for ((value, register), precision) in arguments
            .values
            .iter_mut()
            .zip(float_registers)
            .zip(&leading.floats)
        {
            let bytes = u64::from(precision.bits() / 8);
            *value = ValueAbi::scalar(
                AbiLocation::Register(*register),
                bytes,
                Some(RegisterClass::Simd),
            );
        }
        return Some(arguments);
    }
    let floats = count(|site| &site.floats);
    let integers = count(|site| &site.integers);
    if floats.is_none() && integers.is_none() {
        return None;
    }
    Some(least(
        convention,
        leading(
            convention,
            float_registers,
            integers.unwrap_or(0),
            floats.unwrap_or(0),
        ),
        floats.is_none()
            && sites.iter().any(|site| may_pass_floats(site, convention))
            && !sites.iter().any(|site| passes_no_float(site, convention)),
    ))
}

/// Whether a floating-point register may pass an argument at `site`: the first one, unless
/// each argument takes the register of its position.
fn may_pass_floats(site: &Site, convention: Convention) -> bool {
    let mut open =
        (site.floats.iter()).map(|state| !matches!(state, Register::Held | Register::Lost));
    if convention.counts_floats_with_integers() {
        open.any(|open| open)
    } else {
        open.next().unwrap_or(true)
    }
}

/// Whether the call at `site` shows that the import takes no float: the register of the first
/// one passes nothing, or each does where an argument takes the register of its position.
fn passes_no_float(site: &Site, convention: Convention) -> bool {
    let count = if convention.counts_floats_with_integers() {
        site.floats.len()
    } else {
        1
    };
    (site.floats.iter().take(count)).all(|state| *state == Register::Lost)
}

/// What each call at `sites` passes, of which `shown` keeps what is the same in all.
fn passed_by_each(
    sites: &[Site],
    shown: &mut Arguments,
    convention: Convention,
    float_registers: &[RegisterIndex],
) -> Vec<Arc<Arguments>> {
    loop {
        let own: Vec<Arc<Arguments>> = sites
            .iter()
            .map(|site| Arc::new(passed(site, shown, convention, float_registers)))
            .collect();
        let same = |own: &Arc<Arguments>| {
            let both = own.values.iter().zip(&shown.values);
            both.take_while(|(own, shown)| own == shown).count()
        };
        let agreed = own.iter().map(same).min().unwrap_or(0);
        if !gives_floats_places(convention) || agreed == shown.values.len() {
            return own;
        }
        shown.values.truncate(agreed);
    }
}

/// What the call at `site` passes of an import whose calls all pass what `shown` tells.
fn passed(
    site: &Site,
    shown: &Arguments,
    convention: Convention,
    float_registers: &[RegisterIndex],
) -> Arguments {
    if convention == Convention::Elfv2 {
        let floats = floats_in_order(site, shown);
        return at_positions(convention, float_registers, floats.into_iter());
    }
    if convention.counts_floats_with_integers() {
        let here = placed(site, convention);
        let count = last_set(&here.registers).unwrap_or(0);
        let mut known = shown.pieces().map(is_float);
        let floats = (0..count.max(shown.values.len()))
            .map(|position| known.next().unwrap_or(here.floats >> position & 1 != 0));
        return at_positions(convention, float_registers, floats);
    }
    let integers = last_set(&site.integers).unwrap_or(0);
    if convention != Convention::O32 {
        let integers = integers.max(shown.counted(convention));
        let floats = last_set(&site.floats).unwrap_or(0).max(count_floats(shown));
        let registers = leading(convention, float_registers, integers, floats);
        return Arguments {
            values: least(convention, registers, false).values,
            ..shown.clone()
        };
    }
    if count_floats(shown) == 0 {
        return arguments(std::slice::from_ref(site), convention, float_registers)
            .filter(|own| !shown.values.starts_with(&own.values))
            .unwrap_or_else(|| shown.clone());
    }
    let mut own = shown.clone();
    let from = crate::lift::places_taken(shown, convention);
    let further = convention.arguments().iter().take(integers).skip(from);
    own.values
        .extend(least(convention, further.copied(), false).values);
    own
}

/// Which of the arguments the call at `site` passes under the PowerPC ELF v2 ABI are floats.
/// They are in the places that hold no integer, after those `shown` up to one the call leaves
/// nothing in.
fn floats_in_order(site: &Site, shown: &Arguments) -> Vec<bool> {
    let known: Vec<bool> = shown.pieces().map(is_float).collect();
    let fits = |(float, integer): &(&bool, &Register)| {
        **float == (**integer != Register::Set)
            || !**float && !matches!(integer, Register::Held | Register::Lost)
    };
    let fitting = known.iter().zip(&site.integers).take_while(fits).count();
    let known = &known[..fitting.min(known.len())];
    let integers = last_set(&site.integers).unwrap_or(0).max(known.len());
    let mut left = last_set(&site.floats).unwrap_or(0);
    let mut floats = Vec::new();
    for (position, integer) in site.integers.iter().enumerate() {
        if position >= integers && left == 0 {
            break;
        }
        let float = known
            .get(position)
            .copied()
            .unwrap_or(left != 0 && *integer != Register::Set && site.unused >> position & 1 == 0);
        left -= usize::from(float && left != 0);
        floats.push(float);
    }
    floats
}

/// The first `integers` integer and `floats` floating-point argument registers.
fn leading(
    convention: Convention,
    float_registers: &[RegisterIndex],
    integers: usize,
    floats: usize,
) -> impl Iterator<Item = RegisterIndex> {
    let integers = convention.arguments().iter().take(integers);
    integers.chain(float_registers.iter().take(floats)).copied()
}

/// One argument at each position, as `floats` tells which are floats.
fn at_positions(
    convention: Convention,
    float_registers: &[RegisterIndex],
    floats: impl Iterator<Item = bool>,
) -> Arguments {
    let mut taken = 0;
    let registers: Vec<RegisterIndex> = floats
        .zip(convention.arguments())
        .enumerate()
        .map(|(position, (float, integer))| {
            if !float {
                return *integer;
            }
            taken += 1;
            // The PowerPC ELF v2 ABI takes the floating-point registers in order.
            float_registers[if convention == Convention::Elfv2 {
                taken - 1
            } else {
                position
            }]
        })
        .collect();
    least(convention, registers.into_iter(), false)
}

/// The arguments in `registers`, which an import takes at least, and maybe further `floats`.
fn least(
    convention: Convention,
    registers: impl Iterator<Item = RegisterIndex>,
    floats: bool,
) -> Arguments {
    let word = convention.stack_slot_bytes() as u64;
    let value = |register: RegisterIndex| {
        let (bytes, class) = if convention.arguments().contains(&register) {
            (word, RegisterClass::Integer)
        } else {
            (8, RegisterClass::Simd)
        };
        ValueAbi::scalar(AbiLocation::Register(register), bytes, Some(class))
    };
    Arguments {
        values: registers.map(value).collect(),
        source: vlk_program::program::Source::Calls,
        read: None,
        further: Some(Further {
            integers: true,
            floats,
        }),
    }
}

/// How many of `arguments` are in floating-point registers.
fn count_floats(arguments: &Arguments) -> usize {
    arguments.pieces().filter(|piece| is_float(piece)).count()
}

fn is_float(piece: &AbiPiece) -> bool {
    piece.class == Some(RegisterClass::Simd)
}

/// What the call at `site` passes, where its next argument register still holds a
/// parameter of its function and no call of the import shows that the register passes
/// nothing.
fn undecided(
    site: &Site,
    sites: &[Site],
    arguments: Option<&Arguments>,
    convention: Convention,
    float_registers: &[RegisterIndex],
) -> Option<Undecided> {
    // How many registers from `count` on may each pass a parameter.
    let open = |count: usize, registers: &dyn Fn(&Site) -> Vec<Register>| {
        let sites: Vec<Vec<Register>> = sites.iter().map(registers).collect();
        registers(site)
            .iter()
            .enumerate()
            .skip(count)
            .take_while(|(at, register)| {
                let states = || sites.iter().filter_map(|registers| registers.get(*at));
                let set = || states().any(|state| *state == Register::Set);
                (register.in_place() || **register == Register::Entered && set())
                    && !states().any(|state| *state == Register::Lost)
            })
            .count()
    };
    let further = arguments.map_or(0, |arguments| arguments.counted(convention));
    if convention.counts_floats_with_integers() {
        let all: Vec<Placed> = sites.iter().map(|site| placed(site, convention)).collect();
        let handed = all
            .iter()
            .filter(|site| site.open)
            .fold(0, |handed, site| handed | site.integers);
        let open_at = |site: &Placed| site.open || site.unread & handed != 0;
        let sets = |site: &Placed| !open_at(site) && last_set(&site.registers).is_some();
        let here = placed(site, convention);
        let between = open_at(&here) && !all.iter().any(sets);
        let own = last_set(&here.registers).filter(|_| between || !open_at(&here));
        let known = further.max(own.unwrap_or(0));
        let more = open(known, &|site| placed(site, convention).registers);
        let handed = (known..known + more)
            .filter_map(|position| {
                if here.floats >> position & 1 == 0 {
                    return convention.arguments().get(position);
                }
                let place = if convention == Convention::Elfv2 {
                    (here.floats & ((1 << position) - 1)).count_ones() as usize
                } else {
                    position
                };
                float_registers.get(place)
            })
            .copied()
            .collect();
        return (between || more != 0).then_some(Undecided {
            known,
            handed,
            float: false,
        });
    }
    let floats = arguments
        .map_or(0, count_floats)
        .max(last_set(&site.floats).unwrap_or(0));
    let integers = further.max(last_set(&site.integers).unwrap_or(0));
    let more_floats = open(floats, &|site| site.floats.clone());
    let more_integers = |count: usize| open(count, &|site| site.integers.clone());
    let handed = |from: usize, integers: usize, floats_from: usize, floats: usize| {
        convention
            .arguments()
            .iter()
            .skip(from)
            .take(integers)
            .chain(float_registers.iter().skip(floats_from).take(floats))
            .copied()
            .collect()
    };
    if convention != Convention::O32 {
        let more = more_integers(integers);
        return (more + more_floats != 0).then(|| Undecided {
            known: floats + integers,
            handed: handed(integers, more, floats, more_floats),
            float: false,
        });
    }
    // Only the first arguments go in floating-point registers, each of one or two words.
    let words = if floats == 0 {
        0
    } else {
        leading_floats(sites)
            .or_else(|| leading_floats(std::slice::from_ref(site)))
            .map_or(0, |leading| leading.words)
    };
    let known = floats + integers.saturating_sub(words);
    if integers > words {
        let more = more_integers(integers);
        return (more != 0).then(|| Undecided {
            known,
            handed: handed(integers, more, 0, 0),
            float: false,
        });
    }
    let undecided = more_floats != 0 || (floats..=2 * floats).any(|word| more_integers(word) != 0);
    undecided.then(|| Undecided {
        known,
        // What the next word is depends on how wide the floats are.
        handed: if more_floats != 0 {
            handed(0, 0, floats, more_floats)
        } else if words == 2 * floats && (floats == 0 || more_integers(floats) == 0) {
            handed(words, more_integers(words), 0, 0)
        } else {
            Vec::new()
        },
        float: false,
    })
}

/// The call at `site`, which shows no argument, where its first argument register is
/// untouched since its function was entered or holds the result of another call: it may
/// pass a parameter nothing tells of, or that result. So may one whose first registers hold
/// what the function also keeps in its frame, which it then lists. Not where the calls
/// together show the `arguments`, which it passes too. Where one sets a float, all may pass an
/// integer that nothing tells of as well.
fn unshown(
    site: &Site,
    sites: &[Site],
    arguments: Option<&Arguments>,
    convention: Convention,
) -> Option<Undecided> {
    let first = |site: &Site| {
        if convention.counts_floats_with_integers() {
            placed(site, convention).registers.first().copied()
        } else {
            site.integers.first().copied()
        }
    };
    if let Some(arguments) = arguments
        && sites.iter().any(|site| last_set(&site.floats).is_some())
        && last_set(&site.integers).is_none()
        && beside_floats(sites, arguments.counted(convention), convention)
    {
        return Some(Undecided {
            known: arguments.registers().count(),
            handed: Vec::new(),
            float: false,
        });
    }
    let sets = [&site.integers, &site.floats].map(|kind| last_set(kind)) != [None; 2];
    (arguments.is_none_or(|arguments| arguments.values.is_empty())
        && !sets
        && matches!(
            first(site),
            Some(Register::Entered | Register::Given | Register::Kept)
        )
        && !sites.iter().any(|site| first(site) == Some(Register::Lost)))
    .then(|| Undecided {
        known: 0,
        handed: kept_from(0, site, convention),
        float: false,
    })
}

/// The integer registers from the one at `position` on that hold what the function also keeps
/// in its frame.
fn kept_from(position: usize, site: &Site, convention: Convention) -> Vec<RegisterIndex> {
    (convention.arguments().iter().zip(&site.integers))
        .skip(position)
        .take_while(|(_, state)| **state == Register::Kept)
        .map(|(register, _)| *register)
        .collect()
}

/// The call at `site`, which passes `own`, where it may pass a parameter that nothing tells of:
/// in the integer register after those, as its function was entered or stored to the frame as
/// well, which it then lists, unless another call shows that this passes nothing, or in the
/// place of a float that another call has an integer in.
fn untouched(
    site: &Site,
    sites: &[Site],
    own: &Arguments,
    convention: Convention,
) -> Option<Undecided> {
    let next = if gives_floats_places(convention) {
        crate::lift::places_taken(own, convention)
    } else {
        own.counted(convention)
    };
    let state = |site: &Site| site.integers.get(next).copied();
    let after = matches!(state(site), Some(Register::Entered | Register::Kept))
        && !sites.iter().any(|site| state(site) == Some(Register::Lost));
    let integers = |set, site| set | placed(site, convention).integers;
    let between = convention == Convention::Elfv2
        && placed(site, convention).unread & sites.iter().fold(0, integers) != 0;
    (after || between).then(|| Undecided {
        known: own.values.len(),
        handed: kept_from(next, site, convention),
        float: false,
    })
}

/// The call at `site`, which passes `own` without a float, where the register of the first one
/// still holds what another call may have returned, unless a call shows that the import takes
/// none.
fn float_given(
    site: &Site,
    sites: &[Site],
    own: Option<&Arguments>,
    convention: Convention,
) -> Option<Undecided> {
    let by_position = convention.counts_floats_with_integers() && convention != Convention::Elfv2;
    (site.floats.first() == Some(&Register::Given)
        && own.map_or(0, count_floats) == 0
        && !(by_position && site.integers.first() == Some(&Register::Set))
        && !sites.iter().any(|site| passes_no_float(site, convention)))
    .then(|| Undecided {
        known: own.map_or(0, |own| own.values.len()),
        handed: Vec::new(),
        float: true,
    })
}

/// The call at `site`, which passes `own` where `shown` is what all `sites` of one callee do,
/// where it may pass more. `told` says that the others tell how many integers it passes.
fn may_pass(
    site: &Site,
    sites: &[Site],
    shown: Option<&Arguments>,
    own: Option<&Arguments>,
    told: bool,
    convention: Convention,
    float_registers: &[RegisterIndex],
) -> Option<Undecided> {
    let listed = |known| Undecided {
        known,
        handed: Vec::new(),
        float: false,
    };
    let call = undecided(site, sites, own.or(shown), convention, float_registers)
        .or_else(|| unshown(site, sites, shown, convention))
        .or_else(|| untouched(site, sites, own?, convention))
        .or_else(|| {
            let (_, last) = surplus(site, convention).filter(|_| !told)?;
            Some(listed(last))
        })
        // The calls contradict each other in the floats that one of them sets.
        .or_else(|| {
            let mut floats = sites.iter().map(|site| last_set(&site.floats));
            (shown.is_none() && floats.any(|set| set.is_some())).then(|| listed(0))
        });
    let float = float_given(site, sites, own, convention);
    match (call, &float) {
        (Some(call), Some(_)) => Some(Undecided {
            float: true,
            ..call
        }),
        (call, _) => call.or(float),
    }
}

/// How many integer registers the call at `site` surely passes, and how many up to the last
/// with the address of a local, where that comes after one that holds nothing for the call: the
/// code may have reached the local through it and be done.
fn surplus(site: &Site, convention: Convention) -> Option<(usize, usize)> {
    if gives_floats_places(convention) && last_set(&site.floats).is_some() {
        return None;
    }
    let known = last_set(&site.integers)?;
    let last = (site.integers.iter()).rposition(|state| *state == Register::Shared)?;
    let nothing = |state: &Register| matches!(state, Register::Held | Register::Lost);
    (site.integers.get(known..last)?.iter())
        .any(nothing)
        .then_some((known, last + 1))
}

/// How many integer registers each call in `ir` passes that lists nothing, by address, and
/// whether it may pass more: those of imports nothing declares and those through pointers.
pub(super) fn integers_passed(program: &Program, ir: &FunctionIr) -> FxHashMap<u64, (usize, bool)> {
    let image = program.image();
    let stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
    let mut pointers = None;
    let mut passed = |stmt: &Stmt| {
        let call = stmt.call().filter(|call| call.args.is_none())?;
        let at = stmt.at?;
        if let Some(target) = crate::lift::called(image, stmt) {
            let known = undeclared(image, target).then(|| integers_at(program, Some(at)))?;
            return Some((at, (known?, false)));
        }
        call.through.as_ref()?;
        let calls = pointers.get_or_insert_with(|| pointers::of(program, ir.addr));
        let call = calls.get(&at)?;
        Some((at, (call.integers, call.open)))
    };
    stmts.filter_map(&mut passed).collect()
}

/// Whether every one of `sites`, which show `count` arguments with floats among them, may
/// pass an integer that its function was entered with or another call returned, where nothing
/// tells whether that is an argument.
fn beside_floats(sites: &[Site], count: usize, convention: Convention) -> bool {
    let entered = |site: &Site, at: usize| site.integers.get(at) == Some(&Register::Entered);
    match convention {
        Convention::O32 => leading_floats(sites).is_some_and(|leading| {
            leading.integers == 0 && sites.iter().all(|site| entered(site, leading.words))
        }),
        // Before the last float, or in place of one.
        Convention::Elfv2 => sites.iter().all(|site| entered(site, 0)),
        _ if convention.counts_floats_with_integers() => (0..count).any(|at| {
            sites
                .iter()
                .all(|site| entered(site, at) && site.floats.get(at) == Some(&Register::Entered))
        }),
        _ => {
            let given = |site: &Site| site.integers.first() == Some(&Register::Given);
            count == 0 && sites.iter().all(|site| entered(site, 0) || given(site))
        }
    }
}

/// Whether [`hand_on`] has parameters to list in `blocks`.
pub(super) fn hands_on(program: &Program, blocks: &[Block]) -> bool {
    blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| may_pass_more(program, stmt).is_some_and(|call| !call.handed.is_empty()))
}

/// Whether `stmt` calls code the image does not have, as a weak function no library
/// defined, and names no argument.
fn calls_absent(image: &Image, stmt: &Stmt) -> bool {
    matches!(stmt.call(), Some(Call {
        target: Some(target), through: None, args: None, kind, ..
    }) if *kind != CallKind::Syscall
        && !image.functions.contains_key(target)
        && !image.imports.contains_key(target))
}

/// The convention of the call `stmt` of a Go function through a pointer, where it is another
/// language's and the call names no argument: only assembly makes one.
fn leaves_go(image: &Image, function: u64, stmt: &Stmt) -> Option<Convention> {
    match &stmt.kind {
        StmtKind::Call(call)
            if let Call {
                kind,
                through: Some(_),
                args: None,
                convention,
                ..
            } = &**call
                && *kind != CallKind::Syscall
                && !convention.go_registers()
                && image.go_code(function) =>
        {
            Some(*convention)
        }
        _ => None,
    }
}

/// Calls, by their block and position, with the registers they hand on.
pub(crate) type Handed = Vec<((usize, usize), Vec<RegisterIndex>)>;

/// The calls in `blocks` that show no argument themselves and hand on what the function
/// was given, each with the argument registers that still hold it: those of code the
/// image does not have, those of Go's assembly to another language, whose first argument
/// registers may be the same, and those through a variable that take what the function
/// takes which it holds first.
pub(crate) fn handed_unseen(
    program: &Program,
    summaries: crate::lift::Summaries<'_>,
    blocks: &[Block],
) -> Handed {
    let image = program.image();
    let Some(function) = blocks.first().map(|block| block.start) else {
        return Vec::new();
    };
    let registers = crate::lift::convention_of(program, function).arguments();
    // How many registers the call may hand on, where nothing tells its arguments.
    let open = |stmt: &Stmt| {
        if calls_absent(image, stmt) {
            return Some(registers.len());
        }
        let shared = registers
            .iter()
            .zip(leaves_go(image, function, stmt)?.arguments())
            .take_while(|(own, called)| own == called)
            .count();
        (shared != 0).then_some(shared)
    };
    // Where a block sets the first argument before its calls, none of them hands on anything.
    let hands_on = |(index, block): (usize, &Block)| {
        let mut stmts = block.stmts.iter();
        let Some(call) = stmts.position(super::indirect::calls_unnamed) else {
            return false;
        };
        let mut kept = true;
        for (position, stmt) in block.stmts[..call].iter().enumerate() {
            let at = (index, position);
            for_each_source(image, &registers[..1], stmt, at, |_, _| kept = false);
        }
        kept
    };
    let first = if !registers.is_empty() && blocks.iter().enumerate().any(hands_on) {
        super::indirect::taken_by_first(program, summaries, blocks)
    } else {
        FxHashMap::default()
    };
    let mut stmts = blocks.iter().flat_map(|block| &block.stmts);
    if first.is_empty() && !stmts.any(|stmt| open(stmt).is_some()) {
        return Vec::new();
    }
    let known = register_parameters(program, function, blocks);
    let mut found = Vec::new();
    let entries = Entries::of(image, blocks, registers, Places::Each);
    for (index, block) in blocks.iter().enumerate() {
        let Some(mut sources) = entries.sources(index) else {
            continue;
        };
        for (position, stmt) in block.stmts.iter().enumerate() {
            let handed: Vec<RegisterIndex> = registers
                .iter()
                .zip(&sources)
                .take_while(|(_, sources)| **sources == [Source::Entered])
                .map(|(register, _)| *register)
                .collect();
            let count = if let Some(open) = open(stmt) {
                // An argument the function sets itself shows which it passes.
                handed
                    .get(..open)
                    .and_then(|handed| {
                        handed
                            .iter()
                            .rposition(|register| known.get(register) == Some(&true))
                    })
                    .map(|last| last + 1)
            } else {
                first.get(&(index, position)).copied().filter(|count| {
                    let target = target_writes(&blocks[index].stmts[..=position]);
                    *count <= handed.len()
                        && !sources[*count..].iter().flatten().any(|source| {
                            matches!(source, Source::Write(block, write)
                                if *block != index || !target.contains(write))
                        })
                })
            };
            if let Some(count) = count {
                found.push(((index, position), handed[..count].to_vec()));
            }
            pass(image, registers, &mut sources, stmt, (index, position));
        }
    }
    found
}

/// The positions of the statements that compute where the last of `stmts`, a call, goes.
fn target_writes(stmts: &[Stmt]) -> FxHashSet<usize> {
    let mut read = FxHashSet::default();
    let mut found = FxHashSet::default();
    let Some((call, before)) = stmts.split_last() else {
        return found;
    };
    if let Some(Call {
        through: Some(through),
        ..
    }) = call.call()
    {
        vlk_ir::ir::visit::collect_reads(through, &mut read);
    }
    for (position, stmt) in before.iter().enumerate().rev() {
        let before = read.len();
        for register in vlk_ir::ir::visit::statement_writes(stmt) {
            read.remove(&register);
        }
        if let StmtKind::Assign { value, .. } = &stmt.kind
            && read.len() < before
        {
            found.insert(position);
            vlk_ir::ir::visit::collect_reads(value, &mut read);
        }
    }
    found
}

/// Lists the parameters each call in `blocks` that may pass more still has in the next
/// argument registers, and those of the calls `unseen`.
pub(crate) fn hand_on(program: &Program, unseen: Handed, blocks: &mut [Block]) {
    let image = program.image();
    for ((block, position), handed) in unseen {
        if let Some(Call { args, .. }) = blocks[block].stmts[position].call_mut() {
            let width = |register| vlk_arch::arch::register_bits(image.isa, register);
            let handed = handed.into_iter();
            *args = Some(
                handed
                    .map(|register| Expr::reg(register, width(register)))
                    .collect(),
            );
        }
    }
    for stmt in blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        let Some(call) = may_pass_more(program, stmt) else {
            continue;
        };
        let Some(Call {
            args, convention, ..
        }) = stmt.call_mut()
        else {
            continue;
        };
        // The address of a result in memory stays the last.
        let address = args
            .as_mut()
            .and_then(|args| crate::lift::take_result_address(*convention, args));
        if !call.handed.is_empty() && args.as_ref().map_or(0, Vec::len) == call.known {
            let width = vlk_arch::arch::pointer_bits(image.isa);
            let integers = convention.arguments();
            args.get_or_insert_default()
                .extend(call.handed.iter().map(|register| {
                    let integer = integers.contains(register);
                    Expr::reg(*register, if integer { width } else { 64 })
                }));
        }
        if let Some(args) = args {
            args.extend(address);
        }
    }
}

/// The registers in which the call `stmt` may hand on parameters of its function, beyond
/// what is known of its arguments.
pub(crate) fn handed_registers<'a>(program: &'a Program, stmt: &Stmt) -> &'a [RegisterIndex] {
    may_pass_more(program, stmt).map_or(&[], |call| &call.handed)
}

/// Whether a float takes the place of one integer argument or more.
fn gives_floats_places(convention: Convention) -> bool {
    convention.counts_floats_with_integers() || convention == Convention::O32
}

/// Whether `arguments` with the integers of `further` words after them leave no place in a
/// register for one more, where a float takes the place of integers.
fn fills_places(arguments: &Arguments, further: usize, convention: Convention) -> bool {
    gives_floats_places(convention)
        && crate::lift::places_taken(arguments, convention) + further
            >= convention.arguments().len()
}

/// Whether the call `stmt` of the import at `target`, which nothing declares, passes floats
/// that leave none of the registers for a further integer.
pub(super) fn floats_fill_places(program: &Program, stmt: &Stmt, target: Option<u64>) -> bool {
    let Some(Call {
        convention,
        args: Some(args),
        floats_named: true,
        ..
    }) = stmt.call()
    else {
        return false;
    };
    let own = passed_of(program, stmt.at).cloned();
    own.or_else(|| super::summary::summary(program, target?).arguments)
        .is_some_and(|taken| {
            let further = args.len().checked_sub(taken.values.len());
            count_floats(&taken) != 0
                && further.is_some_and(|further| fills_places(&taken, further, *convention))
        })
}

/// What the calls of all imports that nothing declares show.
pub fn found(program: &Program) -> &ImportArguments {
    found_from(program, FxHashMap::default())
}

/// The same from what [`calls_in`] found of some of the callers.
pub fn found_from(
    program: &Program,
    calls: FxHashMap<u64, Option<CallsShown>>,
) -> &ImportArguments {
    let found = &program.facts().import_arguments;
    found.get_or_init(|| all(program, calls))
}

/// Finds it with all threads, before one of them waits for another that asks for it.
pub fn prepare(program: &Program) {
    if program.facts().import_arguments.get().is_none() {
        let callers: Vec<u64> = import_callers(program).callers.iter().copied().collect();
        found_from(program, calls_in(program, &callers).into_iter().collect());
    }
}

/// What the call at `at` of an import passes, where the calls of that differ in it and floats
/// are among it.
pub(crate) fn passed_of(program: &Program, at: Option<u64>) -> Option<&Arc<Arguments>> {
    found(program).passed.get(&at?)
}

/// How many integer registers the call at `at` of an import passes, where its calls tell.
pub(crate) fn integers_at(program: &Program, at: Option<u64>) -> Option<usize> {
    found(program).integers.get(&at?).copied()
}

pub(super) fn may_pass_more<'a>(program: &'a Program, stmt: &Stmt) -> Option<&'a Undecided> {
    let Stmt {
        at: Some(at),
        kind: StmtKind::Call(_),
    } = stmt
    else {
        return None;
    };
    let target = crate::lift::called(program.image(), stmt)?;
    if !undeclared(program.image(), target) {
        return None;
    }
    found(program).undecided.get(at)
}

/// Whether the calls of the import at `addr` leave open that it returns its result in memory.
pub(super) fn result_place_open(program: &Program, addr: u64) -> bool {
    found(program).may_return_in_memory.contains(&addr)
}

/// `summary`, that of the import at `addr`, with what the calls of it show
/// where nothing declares it.
pub(crate) fn shown(program: &Program, addr: u64, summary: Summary) -> Summary {
    if summary.arguments.is_some() {
        return summary;
    }
    let calls = found(program);
    let Some(passed) = calls.shown.get(&addr) else {
        return summary;
    };
    Summary {
        arguments: passed.arguments.clone(),
        float_return: summary.float_return.max(passed.float_return),
        indirect_result: summary.indirect_result || passed.indirect_result,
        ..summary
    }
}

/// Which arguments of the import at `addr` go in floating-point registers, where nothing
/// declares it and every call in `ir` passes as many. Where its name does not tell the type,
/// each is passed as a `double`, which keeps all the bits of its register, or as a `float`
/// where the registers hold no more.
pub(super) fn floats(
    program: &Program,
    addr: u64,
    ir: &FunctionIr,
) -> Option<vlk_ir::ir::FloatBits> {
    if !undeclared(program.image(), addr) {
        return None;
    }
    let Summary {
        arguments,
        indirect_result,
        ..
    } = super::summary::summary(program, addr);
    let arguments = arguments?;
    if count_floats(&arguments) == 0 {
        return None;
    }
    let convention = crate::lift::language_convention(program.image(), addr);
    let mut precisions = Named::of(program.image(), addr, convention)
        .map_or_else(Vec::new, |named| named.precisions())
        .into_iter();
    let doubles = program.image().float_abi.in_registers(8);
    let singles = found(program).singles.get(&addr).copied().unwrap_or(0);
    let single = |piece: &AbiPiece| {
        let registers = convention.float_arguments();
        let number = registers
            .iter()
            .position(|register| piece.location == AbiLocation::Register(*register));
        number.is_some_and(|number| singles >> number & 1 != 0)
    };
    let count = count_floats(&arguments);
    // Any after those that fill the registers of a kind are on the stack.
    let filled = fills_places(&arguments, 0, convention)
        || !gives_floats_places(convention)
            && arguments.values.len() - count >= convention.arguments().len()
        || convention.counts_floats_apart() && count >= convention.float_arguments().len();
    let mut params = arguments
        .pieces()
        .map(|piece| {
            (piece.class == Some(RegisterClass::Simd)).then(|| {
                precisions
                    .next()
                    .unwrap_or(if doubles && piece.bytes == 8 && !single(piece) {
                        Precision::Double
                    } else {
                        Precision::Single
                    })
            })
        })
        .collect::<Vec<_>>();
    if program.image().isa == Isa::Arm32 && doubles {
        params = (in_doubles(program, addr, &arguments).into_iter())
            .flatten()
            .collect();
    }
    let mut counts: Vec<usize> = Vec::new();
    // Whether each call has its own doubles recorded.
    let recorded = doubles && !convention.float_arguments().is_empty();
    ir.code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .all(|stmt| match &stmt.kind {
            StmtKind::Call(call) if crate::lift::called(program.image(), stmt) == Some(addr) => {
                let Call {
                    args, floats_named, ..
                } = &**call;
                let handed = may_pass_more(program, stmt).map_or(0, |call| call.handed.len());
                // The further ones come after where a float takes the place of an integer.
                let further =
                    gives_floats_places(convention) && passed_of(program, stmt.at).is_some();
                let doubles = stmt.at.and_then(|at| ir.calls.double_arguments.get(&at));
                let agrees = params.iter().enumerate().all(|(position, float)| {
                    let listed = doubles.is_some_and(|doubles| doubles.contains(&position));
                    float.is_some() == listed
                });
                *floats_named
                    && (agrees || !recorded)
                    && args.as_ref().is_some_and(|args| {
                        let passed = args.len() - usize::from(indirect_result).min(args.len());
                        if !counts.contains(&passed) {
                            counts.push(passed);
                        }
                        passed == params.len()
                            || passed == params.len() + handed
                            || (further || filled) && passed > params.len()
                    })
            }
            _ => true,
        })
        .then(|| {
            if let [count] = counts[..]
                && filled
            {
                params.resize(params.len().max(count), None);
            }
            // No declaration serves calls that pass a different number, and without one C does
            // not pass a `float`.
            if doubles && counts.len() > 1 {
                for param in params.iter_mut().flatten() {
                    *param = Precision::Double;
                }
            }
            vlk_ir::ir::FloatBits {
                arguments: params,
                result: None,
            }
        })
}

/// The types of the parameters of the import at `addr`, which takes `floats`, where a call in
/// `ir` without them would pass a float elsewhere or otherwise: C makes a `double` of it, for
/// which some ABIs have no floating-point register. None where some call passes others, or hands
/// on more.
pub(super) fn parameter_types(
    program: &Program,
    addr: u64,
    ir: &FunctionIr,
    floats: &vlk_ir::ir::FloatBits,
) -> Option<Vec<CType>> {
    let image = program.image();
    // Under o32 a double takes the place of the next argument as well.
    let o32 = crate::lift::language_convention(image, addr) == Convention::O32;
    let single = floats.arguments.contains(&Some(Precision::Single));
    let word = CType::int(vlk_arch::arch::pointer_bytes(image.isa), false);
    let ty = |float: &Option<Precision>| {
        float.map_or_else(
            || word.clone(),
            |precision| CType::Named(precision.name().to_owned()),
        )
    };
    if image.float_abi.in_registers(8) && !single {
        return None;
    }
    // Other functions may declare it otherwise.
    if image.float_abi.in_registers(8) && !o32 {
        let hidden = usize::from(super::summary::summary(program, addr).indirect_result);
        let stmts = (ir.code.blocks.iter()).flat_map(|block| &block.stmts);
        let mut passed = stmts
            .filter(|stmt| crate::lift::called(image, stmt) == Some(addr))
            .map(|stmt| stmt.call()?.args.as_ref()?.len().checked_sub(hidden));
        let count = passed.next()??;
        let mut types: Vec<CType> = floats.arguments.iter().map(ty).collect();
        types.resize(count.max(types.len()), word.clone());
        return passed.all(|other| other == Some(count)).then_some(types);
    }
    let registers = (floats.arguments.len()).min(
        super::summary::summary(program, addr)
            .arguments?
            .values
            .len(),
    );
    let decided = |caller: &u64| {
        super::results::body(program, *caller).is_some_and(|blocks| {
            let mut stmts = blocks.iter().flat_map(|block| &block.stmts);
            stmts.all(|stmt| {
                let listed = |call: &Undecided| {
                    call.handed.is_empty() && call.known >= registers && !call.float
                };
                crate::lift::called(image, stmt) != Some(addr)
                    || may_pass_more(program, stmt).is_none_or(listed)
                        && passed_of(program, stmt.at).is_none()
            })
        })
    };
    crate::lift::transfers::callers(program, addr)
        .iter()
        .all(decided)
        .then(|| floats.arguments.iter().map(ty).collect())
}

/// Takes the last floats of a call from its arguments where an integer one before has their
/// bits: the PowerPC ELF v2 ABI passes a float that no prototype names in a general register
/// too, which has its place. A zero may be both.
fn drop_doubled_floats(program: &Program, ir: &mut FunctionIr) {
    let mut calls = ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(Stmt::call);
    if !calls.any(|call| call.convention == Convention::Elfv2) {
        return;
    }
    for stmt in ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        let target = crate::lift::called(program.image(), stmt);
        let own = passed_of_elfv2(program, stmt, target);
        let (
            Some(at),
            Some(passed),
            Some(Call {
                args: Some(args), ..
            }),
        ) = (stmt.at, own, stmt.call_mut())
        else {
            continue;
        };
        let floats: Vec<bool> = passed.pieces().map(is_float).collect();
        let first = floats
            .iter()
            .rposition(|float| !float)
            .map_or(0, |last| last + 1);
        for position in (first..floats.len()).rev() {
            let Some(Expr::Const(bits @ 1.., _)) = args.get(position) else {
                break;
            };
            let same = |arg: &Expr| matches!(arg, Expr::Const(other, _) if other == bits);
            let Some(place) = args[..first].iter().rposition(same) else {
                break;
            };
            args.truncate(position);
            ir.calls.double_arguments.entry(at).or_default().push(place);
        }
    }
}

/// What the call `stmt` of the import at `target` passes under the PowerPC ELF v2 ABI.
fn passed_of_elfv2(program: &Program, stmt: &Stmt, target: Option<u64>) -> Option<Arc<Arguments>> {
    let Some(Call {
        convention: Convention::Elfv2,
        floats_named: true,
        ..
    }) = stmt.call()
    else {
        return None;
    };
    let target = target.filter(|target| undeclared(program.image(), *target))?;
    passed_of(program, stmt.at)
        .cloned()
        .or_else(|| super::summary::summary(program, target).arguments)
}

fn paired_at(program: &Program, at: Option<u64>) -> Option<Paired> {
    found(program).paired.get(&at?).copied()
}

/// The values the call `stmt` of an import passes in two integer registers each.
pub(super) fn paired_of(program: &Program, stmt: &Stmt) -> Option<Paired> {
    crate::lift::called(program.image(), stmt)
        .filter(|target| undeclared(program.image(), *target))?;
    paired_at(program, stmt.at)
}

/// Whether the call at `at` of an import passes a value in two integer registers.
pub(crate) fn passes_pairs(program: &Program, at: Option<u64>) -> bool {
    paired_at(program, at).is_some()
}

/// Joins the registers that hold a value of two words in the arguments of the call `stmt`, and
/// drops those left out before one.
pub(crate) fn join_doubles(program: &Program, stmt: &mut Stmt) {
    let Some(paired) = paired_of(program, stmt) else {
        return;
    };
    let Some(Call {
        args: Some(args),
        convention,
        ..
    }) = stmt.call_mut()
    else {
        return;
    };
    let registers = convention.arguments();
    let is = |arg: &Expr, register: &RegisterIndex| matches!(arg, Expr::Reg { index, .. } if index == register);
    let last = 16 - (paired.doubles | paired.integers).leading_zeros() as usize;
    let in_place = |args: &[Expr]| {
        args.iter()
            .zip(registers)
            .all(|(arg, register)| is(arg, register))
    };
    if !args.get(..=last).is_some_and(in_place) {
        return;
    }
    let mut words = std::mem::take(args).into_iter().enumerate();
    while let Some((word, value)) = words.next() {
        if paired.skips(word) {
            continue;
        }
        let second = paired.starts(word).then(|| words.next()).flatten();
        args.push(match second {
            None => value,
            Some((_, second)) if crate::conventions::words::high_first(program.image()) => {
                crate::conventions::words::join(second, value)
            }
            Some((_, second)) => crate::conventions::words::join(value, second),
        });
    }
}

/// How many arguments of the import at `addr` are named, where its calls show that it takes
/// further ones after those.
pub(super) fn named_before_further(program: &Program, addr: u64) -> Option<usize> {
    undeclared(program.image(), addr)
        .then(|| found(program).variadic.get(&addr).copied())
        .flatten()
}

/// Marks the calls in `ir` of imports nothing declares that may pass more than is known,
/// and the parameters they hand on in floating-point registers as doubles. So are the floats
/// that an ARM call passes otherwise than others of its function do.
pub(super) fn mark_undecided(program: &Program, ir: &mut FunctionIr) {
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        if let Some(at) = &stmt.at
            && let Some(Call {
                args: Some(args),
                convention: Convention::Aapcs32,
                ..
            }) = stmt.call()
            && let Some(passed) = passed_of(program, stmt.at)
            && args.len() >= passed.values.len()
        {
            let doubles = (passed.pieces().enumerate())
                .filter(|(_, piece)| is_float(piece) && piece.bytes == 8)
                .map(|(position, _)| position);
            ir.calls
                .double_arguments
                .entry(*at)
                .or_default()
                .extend(doubles);
        }
    }
    let more = |stmt: &Stmt| may_pass_more(program, stmt).is_some();
    let marked = |block: &Block| block.stmts.iter().any(more);
    let marked = ir.code.blocks.iter().position(marked);
    let blocks = marked.map(|first| &mut ir.code.blocks[first..]);
    for stmt in blocks
        .into_iter()
        .flatten()
        .flat_map(|block| &mut block.stmts)
    {
        let Some(call) = may_pass_more(program, stmt) else {
            continue;
        };
        let address = crate::lift::called(program.image(), stmt)
            .is_some_and(|target| super::summary::summary(program, target).indirect_result);
        let (
            Some(at),
            Some(Call {
                args,
                convention,
                undecided,
                ..
            }),
        ) = (stmt.at, stmt.call_mut())
        else {
            continue;
        };
        let listed = args.as_ref().map_or(0, Vec::len);
        let listed = listed - usize::from(address).min(listed);
        let all = call.known + call.handed.len();
        *undecided |= listed <= all || call.float;
        if listed == all {
            let doubles: Vec<usize> = (call.known..)
                .zip(&call.handed)
                .filter(|(_, register)| !convention.arguments().contains(register))
                .map(|(position, _)| position)
                .collect();
            if !doubles.is_empty() {
                ir.calls
                    .double_arguments
                    .entry(at)
                    .or_default()
                    .extend(doubles);
            }
        }
    }
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        if let (Some(at), Some(paired)) = (stmt.at, paired_of(program, stmt)) {
            let doubles = ir.calls.double_arguments.entry(at).or_default();
            doubles.extend(paired.positions());
        }
    }
    drop_doubled_floats(program, ir);
}

/// Whether the function at `addr`, or the one the slot there holds, is an import whose
/// arguments nothing tells.
pub(super) fn undeclared(image: &Image, addr: u64) -> bool {
    let unknown = |name: &str| vlk_prototypes::prototypes::for_image(name, image).is_none();
    let Some(function) = image.functions.get(&addr) else {
        return image.imports.get(&addr).is_some_and(|name| unknown(name));
    };
    function.is_import_stub()
        && function.name.as_deref().is_none_or(unknown)
        && crate::conventions::undescribed::wide_float_function(image, addr).is_none()
        && !matches!(super::calls::declaration(image, addr), Ok(Some(_)))
}

/// What the calls in one function show.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CallsShown {
    /// The imports whose float result it uses, with the size.
    results: Vec<(u64, u8)>,
    /// Those whose float result it returns.
    returned: BTreeSet<u64>,
    used_floats: Option<Arc<UsedFloats>>,
    read: Arc<EntryReads>,
    sites: Vec<Site>,
    /// The registers each call of an import finds set to a `float` and to a `double`, one bit
    /// each, on ARM s0 to s15.
    singles: Vec<(u64, (u16, u16))>,
}

fn import_callers(program: &Program) -> &ImportCallers {
    program.facts().import_callers.get_or_init(|| {
        let image = program.image();
        let imports: FxHashSet<u64> = image
            .functions
            .keys()
            .chain(image.imports.keys())
            .copied()
            .filter(|addr| undeclared(image, *addr))
            .collect();
        let callers: BTreeSet<u64> = imports
            .iter()
            .flat_map(|addr| crate::lift::transfers::callers(program, *addr).to_vec())
            .collect();
        ImportCallers {
            targets: imports.iter().chain(&callers).copied().collect(),
            imports,
            callers,
        }
    })
}

/// Whether what the calls in `function` show is asked for.
pub fn calls_import(program: &Program, function: u64) -> bool {
    import_callers(program).callers.contains(&function)
}

/// What the calls in those of `functions` that call such an import show.
pub fn calls_in(program: &Program, functions: &[u64]) -> Vec<(u64, Option<CallsShown>)> {
    let callers = functions.iter().copied();
    let callers: Vec<u64> = callers
        .filter(|addr| calls_import(program, *addr))
        .collect();
    let shown = vlk_base::parallel::map(&callers, |&caller| calls_shown(program, caller));
    callers.into_iter().zip(shown).collect()
}

fn calls_shown(program: &Program, caller: u64) -> Option<CallsShown> {
    let image = program.image();
    let ImportCallers {
        imports, targets, ..
    } = import_callers(program);
    let blocks = lifted(program, caller)?;
    let convention = crate::lift::convention_of(program, caller);
    let mut results = Vec::new();
    let mut returned = BTreeSet::new();
    let mut used = None;
    if let Some(slot) = float_result_register(image) {
        let import = |target| imports.contains(&target);
        let read = results_of(image, &blocks, slot, &import).into_iter();
        results.extend(read.map(|(target, precision)| (target, precision.bits() / 8)));
        returned = returned_results(image, &blocks, slot, &import, false);
        // Asked of the callers of those that return one.
        let of_caller = &program.facts().used_floats;
        used = Some(of_caller.get_or(caller, || Arc::new(used_floats(image, &blocks, slot))));
    }
    let read = reads_of(program, caller, &blocks);
    let through = register_calls(program, caller, &blocks);
    let left = std::cell::RefCell::new(FxHashMap::default());
    let leaves = |stmt: &Stmt| {
        let Some(target) = crate::lift::called(image, stmt) else {
            return given::left(program, stmt);
        };
        if let Some(known) = left.borrow().get(&target) {
            return *known;
        }
        let found = given::left(program, stmt);
        left.borrow_mut().insert(target, found);
        found
    };
    let variadic = || declared_named(program, caller).is_some();
    let sites = sites_of(
        image,
        &blocks,
        convention,
        &|target| targets.contains(&target),
        &through,
        &leaves,
        &variadic,
    );
    let given = given::Results::of(program, convention, &blocks);
    let sites = sites.into_iter().map(|site| {
        if imports.contains(&site.target) {
            return site;
        }
        given.holding(site, true)
    });
    let sites: Vec<Site> = sites.collect();
    let mut singles = Vec::new();
    let registers = float_registers(image, convention);
    // PowerPC holds every float as a double, and the places of the next arguments tell them
    // under o32.
    let told = !image.isa.powerpc() && convention != Convention::O32;
    let passes_to_import = || {
        sites
            .iter()
            .any(|site: &Site| imports.contains(&site.target))
    };
    if told && !registers.is_empty() && image.float_abi.in_registers(8) && passes_to_import() {
        let set = singles::set_for_calls(&blocks, |stmts, position| {
            if image.isa == Isa::Arm32 {
                super::word_calls::set_halves(stmts, position)
            } else {
                singles::set_whole(registers, stmts, position)
            }
        });
        singles.extend(set.into_iter().filter_map(|((block, position), set)| {
            let stmt = &blocks[block].stmts[position];
            let target = crate::lift::called(image, stmt)
                .or_else(|| through.get(&(block, position)).copied())?;
            imports.contains(&target).then_some((target, set))
        }));
        singles.sort_unstable();
    }
    drop_lift(program, caller);
    Some(CallsShown {
        results,
        returned,
        used_floats: used,
        read,
        sites,
        singles,
    })
}

/// Joins what the calls show, in the order of the callers. Those `known` has not are read here.
fn all(program: &Program, mut known: FxHashMap<u64, Option<CallsShown>>) -> ImportArguments {
    let image = program.image();
    let ImportCallers {
        imports, callers, ..
    } = import_callers(program);
    let convention = Convention::of(image.isa, image.format, false);
    let mut sites: FxHashMap<u64, Vec<(u64, Site)>> = FxHashMap::default();
    let mut results: FxHashMap<u64, BTreeSet<u8>> = FxHashMap::default();
    let mut returned = Vec::new();
    let mut read: FxHashMap<u64, Arc<EntryReads>> = FxHashMap::default();
    let mut singles: BTreeMap<u64, Vec<(u16, u16)>> = BTreeMap::new();
    for &caller in callers {
        let shown = known.remove(&caller);
        let Some(shown) = shown.unwrap_or_else(|| calls_shown(program, caller)) else {
            continue;
        };
        for (target, size) in shown.results {
            results.entry(target).or_default().insert(size);
        }
        if let Some(slot) = float_result_register(image)
            && !shown.returned.is_empty()
        {
            returned.push((caller, slot, shown.returned));
        }
        if let Some(used) = shown.used_floats {
            program.facts().used_floats.insert(caller, used);
        }
        read.insert(caller, shown.read);
        for (target, set) in shown.singles {
            singles.entry(target).or_default().push(set);
        }
        for site in shown.sites {
            sites.entry(site.target).or_default().push((caller, site));
        }
    }
    for (caller, slot, imports) in returned {
        let sizes = float_sizes_read(program, caller, slot);
        for import in imports {
            results.entry(import).or_default().extend(&sizes);
        }
    }
    let mut parameters = Parameters {
        program,
        lifted: callers.clone(),
        calls: sites
            .iter()
            .filter(|(target, _)| !imports.contains(target))
            .map(|(target, sites)| {
                let mut given = RegistersGiven::default();
                for (caller, site) in sites {
                    let registers =
                        argument_registers(image, crate::lift::convention_of(program, *caller));
                    let site = handing(site.clone(), &registers, |register| {
                        read[caller].parameters.contains(register)
                    });
                    let states = site.integers.iter().chain(&site.floats);
                    add_given(&mut given, program, *target, states.copied());
                }
                (*target, given)
            })
            .collect(),
        read,
        known: FxHashMap::default(),
        left: FxHashMap::default(),
    };
    let mut entered: BTreeMap<u64, FxHashSet<RegisterIndex>> = BTreeMap::new();
    for (caller, site) in sites
        .iter()
        .filter(|(target, _)| imports.contains(target))
        .flat_map(|(_, sites)| sites)
    {
        let registers = argument_registers(image, crate::lift::convention_of(program, *caller));
        let held = registers
            .into_iter()
            .zip(site.integers.iter().chain(&site.floats))
            .filter(|(_, state)| **state == Register::Entered)
            .map(|(register, _)| register);
        for register in held {
            entered.entry(*caller).or_default().insert(register);
        }
    }
    parameters.find(&entered);
    let aligned = !convention.apcs(image.float_abi);
    let passes_floats_apart = image.float_abi.in_registers(8)
        && matches!(
            convention.platform(),
            Convention::Aapcs32 | Convention::Ilp32
        );
    let mut found = ImportArguments {
        singles: (singles.into_iter())
            .map(|(target, calls)| {
                let singles = if image.isa == Isa::Arm32 {
                    super::word_calls::singles_set(&calls)
                } else {
                    let all =
                        (calls.iter()).fold((0, 0), |all, set| (all.0 | set.0, all.1 | set.1));
                    all.0 & !all.1
                };
                (target, singles)
            })
            .collect(),
        ..ImportArguments::default()
    };
    for (target, sites) in sites {
        if !imports.contains(&target) {
            continue;
        }
        let indirect_result = returns_in_memory(sites.iter().map(|(_, site)| site));
        if !indirect_result && may_return_in_memory(sites.iter().map(|(_, site)| site)) {
            found.may_return_in_memory.insert(target);
        }
        // Calls that show the same registers tell the same, however many there are.
        let mut different: Vec<Site> = Vec::new();
        let mut places = FxHashMap::default();
        let mut calls = Vec::new();
        for (caller, site) in sites {
            let site = parameters.resolved(caller, site);
            let place = *places
                .entry((
                    site.integers.clone(),
                    site.floats.clone(),
                    site.doubles,
                    site.values,
                    site.unused,
                    site.counts_vectors,
                    site.further,
                    site.tail,
                ))
                .or_insert(different.len());
            calls.extend(site.at.map(|at| (at, place)));
            if place == different.len() {
                different.push(site);
            }
        }
        // Were a double one of its parameters, it would be in a floating-point register.
        let further = passes_floats_apart
            && different
                .iter()
                .any(|site| pairs::paired(site, convention, aligned).0.doubles != 0);
        if further {
            found.variadic.insert(target, 1);
            for site in &mut different {
                site.floats.fill(Register::Lost);
            }
        }
        let named = Named::of(image, target, convention)
            .and_then(|named| named.settle(image, &different, convention));
        let float_registers = float_registers(image, convention);
        let counted = named.is_none()
            && !(gives_floats_places(convention)
                && (different.iter()).any(|site| last_set(&site.floats).is_some()));
        // Elsewhere nothing tells the calls of a function with further arguments.
        let fixed = matches!(convention, Convention::SysV | Convention::AppleArm64);
        // Where further ones go on the stack, only the named ones are in registers, as many for
        // every call.
        let beside_stack = named
            .is_none()
            .then(|| counts::beside_stack(&different))
            .flatten();
        if let Some(count) = beside_stack {
            found.variadic.insert(target, count);
            for site in &mut different {
                site.name(count);
            }
        }
        let together = counts::shown(&different);
        let counts: Vec<Option<counts::Count>> = (different.iter_mut())
            .map(|site| {
                let count = match beside_stack {
                    Some(known) => counts::Count { known, open: false },
                    None => counted.then(|| counts::count(site, together, fixed))?,
                };
                site.settle(count.known);
                Some(count)
            })
            .collect();
        let mut shown = match &named {
            Some(named) => Some(named.arguments.clone()),
            None => arguments(&different, convention, float_registers),
        };
        let own: Vec<Arc<Arguments>> = match &mut shown {
            Some(shown) if named.is_none() => {
                passed_by_each(&different, shown, convention, float_registers)
            }
            _ => Vec::new(),
        };
        let floats = if gives_floats_places(convention) {
            own.iter().any(|own| count_floats(own) != 0)
        } else {
            shown.as_ref().is_some_and(|shown| count_floats(shown) != 0)
        };
        if floats && own.iter().any(|other| *other != own[0]) {
            let calls = calls.iter();
            found
                .passed
                .extend(calls.map(|(at, place)| (*at, own[*place].clone())));
        }
        let paired: Vec<(Paired, u16)> = different
            .iter()
            .enumerate()
            .map(|(place, site)| match own.get(place) {
                Some(own) if count_floats(own) != 0 => Default::default(),
                Some(_) => pairs::paired(site, convention, aligned),
                // The calls contradict each other, so that it may be passed as well.
                None => {
                    let (paired, open) = pairs::paired(site, convention, aligned);
                    (paired, open | paired.skipped)
                }
            })
            .collect();
        let others = (paired.iter()).fold(0, |all, (paired, open)| all | paired.skipped | open);
        for (at, place) in &calls {
            let (paired, _) = paired[*place];
            if paired != Paired::default() {
                found.paired.insert(*at, paired);
            }
        }
        // One that the code loads through may still be passed.
        let told: Vec<bool> = (counts.iter().zip(&different))
            .map(|(count, site)| {
                count.is_some_and(|count| site.integers.get(count.known) != Some(&Register::Shared))
            })
            .collect();
        if !floats {
            for (at, place) in &calls {
                if let Some(count) = &counts[*place]
                    && paired[*place].0 == Paired::default()
                    && told[*place]
                {
                    found.integers.insert(*at, count.known);
                }
            }
        }
        let undecided: Vec<Option<Undecided>> = different
            .iter()
            .enumerate()
            .map(|(place, site)| {
                if pairs::told(site).is_some() {
                    return None;
                }
                let own = own.get(place).map(Arc::as_ref);
                let open = || {
                    may_pass(
                        site,
                        &different,
                        shown.as_ref(),
                        own,
                        told[place],
                        convention,
                        float_registers,
                    )
                };
                let undecided = match &named {
                    Some(named) => named.undecided(site, convention, open),
                    None => open(),
                };
                let (paired, open) = paired[place];
                let known = match own {
                    Some(own) => own.counted(convention),
                    // It lists every register it sets with the pairs among them.
                    None if paired != Paired::default() => last_set(&site.integers).unwrap_or(0),
                    None => counts[place].map_or(0, |count| count.known),
                };
                let unknown = open != 0
                    || paired == Paired::default() && pairs::may_leave_out(site, known, others);
                let unknown = unknown || counts[place].is_some_and(|count| count.open);
                let undecided = undecided.or(unknown.then_some(Undecided {
                    known,
                    handed: Vec::new(),
                    float: false,
                }));
                undecided.map(|call| Undecided {
                    known: call.known.saturating_sub(paired.saved()),
                    ..call
                })
            })
            .collect();
        found.undecided.extend(
            calls
                .into_iter()
                .filter_map(|(at, place)| Some((at, undecided[place].clone()?))),
        );
        // Calls that contradict each other tell their own arguments, with the pairs among them.
        let pairs = paired
            .iter()
            .any(|(paired, _)| *paired != Paired::default());
        let shown = shown.or_else(|| pairs.then(|| least(convention, std::iter::empty(), false)));
        let summary = Summary {
            arguments: shown.map(Arc::new),
            indirect_result,
            ..Summary::default()
        };
        found.shown.insert(target, summary);
    }
    for (target, bytes) in results {
        // Uses of both precisions say nothing.
        if let (Some(&only), 1) = (bytes.first(), bytes.len())
            && image.float_abi.in_registers(u64::from(only))
        {
            found.shown.entry(target).or_default().float_return = only;
        }
    }
    found
}

/// The parameters the mangled name of a function shows its callers to pass. A compiler may
/// leave out what a function known only to its own module does not read, and so may a clone.
fn named_parameters(
    image: &Image,
    function: &vlk_loader::loader::Function,
    convention: Convention,
) -> Option<Named> {
    let outside = image.global_functions.contains(&function.addr)
        || function
            .sources
            .contains(&vlk_loader::loader::NameSource::Dynamic);
    if !outside || function.name.as_ref()?.contains('.') {
        return None;
    }
    Named::of(image, function.addr, convention)
}

/// The registers the mangled name of a function shows its callers to pass its parameters in.
pub(super) fn named_registers(
    image: &Image,
    function: &vlk_loader::loader::Function,
    convention: Convention,
    read: &FxHashSet<RegisterIndex>,
) -> Option<FxHashSet<RegisterIndex>> {
    let named = named_parameters(image, function, convention)?;
    let taken = |read: &FxHashSet<RegisterIndex>| {
        let taken = named.registers(image, convention, |taken| read.is_subset(taken));
        taken.into_iter().next()
    };
    taken(read).or_else(|| taken(&FxHashSet::default()))
}

/// Whether the calls of the function at `addr` show that nothing passes an argument in
/// `register`: one of them leaves it, or one an argument before it goes in, changed by
/// another call that is not seen to return a value there, and none writes it for this one or
/// may hand a parameter on in it. One whose function was itself entered with what it holds
/// shows what the calls of that do.
pub(super) fn left_unset(program: &Program, addr: u64, register: RegisterIndex) -> bool {
    shown_unset(program, addr, register, false)
}

/// Whether a call of the function at `addr`, which does nothing with `register` but hand it to
/// the functions it calls, shows that this is no argument: another call left the register
/// changed, and no call of the function has anything put there for it, hands on a parameter
/// that its own function takes, or finds there what another call may have returned.
pub(super) fn handed_unset(program: &Program, addr: u64, register: RegisterIndex) -> bool {
    shown_unset(program, addr, register, true)
}

/// Whether some call of the function at `addr` has something in `register` that was put there
/// for it alone, and whether each has.
pub(super) fn set_by_callers(
    program: &Program,
    addr: u64,
    register: RegisterIndex,
) -> (bool, bool) {
    let callers = crate::lift::transfers::callers(program, addr);
    callers
        .iter()
        .filter_map(|caller| states_in(program, *caller, addr, register, false))
        .flatten()
        .map(|states| states.last() == Some(&Register::Set))
        .fold((false, true), |(some, each), set| (some | set, each & set))
}

/// Whether some call of the function at `addr` has something in `register` that was put there
/// for it alone, which the code right before most such calls shows.
pub(super) fn set_by_some(program: &Program, addr: u64, register: RegisterIndex) -> bool {
    let callers = crate::lift::transfers::callers(program, addr);
    let shown = |caller: &u64| writes_for(program, *caller, addr, register) == Some(true);
    callers.iter().any(shown)
        || callers.iter().any(|caller| {
            let sites = states_in(program, *caller, addr, register, false);
            let mut sites = sites.iter().flatten();
            sites.any(|states| states.last() == Some(&Register::Set))
        })
}

/// Whether the calls of the function at `addr` show that `register` passes it nothing: none has
/// anything put there for it alone, and one finds there what other code left. What each still
/// holds from the entry of its own function may be a parameter that it hands on, unless the
/// calls of that function show that it is none.
pub(super) fn left_over(program: &Program, addr: u64, register: RegisterIndex) -> bool {
    found_left(program, addr, register, &mut FxHashSet::default())
}

fn found_left(
    program: &Program,
    addr: u64,
    register: RegisterIndex,
    seen: &mut FxHashSet<u64>,
) -> bool {
    if !seen.insert(addr) {
        return false;
    }
    let callers = crate::lift::transfers::callers(program, addr);
    if written_by(program, &callers, addr, register) {
        return false;
    }
    let mut left = false;
    let mut handing = Vec::new();
    for caller in callers.iter() {
        let sites = states_in(program, *caller, addr, register, false).unwrap_or_default();
        for state in sites.iter().filter_map(|states| states.last()) {
            match state {
                Register::Set => return false,
                Register::Entered => handing.push(*caller),
                _ => left = true,
            }
        }
    }
    left || (handing.iter()).any(|caller| found_left(program, *caller, register, seen))
}

fn shown_unset(program: &Program, addr: u64, register: RegisterIndex, handed: bool) -> bool {
    let unset = &program.facts().unset;
    unset.get_or((addr, register, handed), || {
        unset_by_callers(program, addr, register, handed, &mut FxHashSet::default()) == Some(true)
    })
}

/// Whether each call of the function at `addr`, whose code does nothing with `register`, has
/// something put there for it alone, or some have and the others still hold there what their
/// own functions were entered with, which may be handed on. A compiler leaves out what nothing
/// takes, so this is a parameter the function ignores, unless a caller reads there after the
/// call what the function leaves alone.
pub(super) fn ignored_parameter(program: &Program, addr: u64, register: RegisterIndex) -> bool {
    let callers = crate::lift::transfers::callers(program, addr);
    let own = super::body_shown::of(program, addr);
    let changes = own.is_some_and(|own| own.written.contains(register));
    // Whether every call of a caller has something put there; none where that is no argument.
    let written = |caller: &u64| {
        let registers = crate::lift::convention_of(program, *caller).arguments();
        let place = registers.iter().position(|each| *each == register)?;
        let shown = super::body_shown::of(program, *caller)?;
        let written = shown.written_for.get(addr)?;
        (changes || written.kept >> place & 1 == 0).then_some(written.each >> place & 1 != 0)
    };
    let Some(written) = callers.iter().map(written).collect::<Option<Vec<bool>>>() else {
        return false;
    };
    let in_place = |caller: u64| {
        let sites = states_in(program, caller, addr, register, false);
        sites.is_some_and(|sites| {
            sites.iter().all(|states| {
                matches!(states.last(), Some(Register::Set | Register::Entered))
                    && !states.contains(&Register::Lost)
            })
        })
    };
    if !written.contains(&true) {
        return false;
    }
    let mut others = callers
        .iter()
        .zip(&written)
        .filter(|(_, written)| !**written)
        .map(|(caller, _)| *caller)
        .peekable();
    // A call that gives a count of vector registers may pass fewer arguments than another.
    others.peek().is_none() || !ignores_further(program, addr) && others.all(in_place)
}

/// Whether the function at `addr` reads no argument register and its calls give a count of
/// vector registers: one that ignores its further arguments, which only the calls
/// tell.
pub(super) fn ignores_further(program: &Program, addr: u64) -> bool {
    let convention = crate::lift::convention_of(program, addr);
    if crate::lift::counts_floats_in(convention).is_none() {
        return false;
    }
    let mut arguments = convention
        .arguments()
        .iter()
        .chain(convention.float_arguments());
    let own = super::body_shown::of_code(program, addr);
    if own.is_none_or(|own| arguments.any(|register| own.read.contains(*register))) {
        return false;
    }
    let mut counted = false;
    for caller in crate::lift::transfers::callers(program, addr).iter() {
        let shown = super::body_shown::of(program, *caller);
        let Some(written) = shown.as_ref().and_then(|shown| shown.written_for.get(addr)) else {
            return false;
        };
        if written.uncounted {
            return false;
        }
        counted |= written.counted;
    }
    counted
}

/// The integer argument registers, by their place from the lowest bit, that a function writes
/// right before a call and for that alone, for each function called: what tells, without the
/// states of all its calls, that they are [`Register::Set`]. With those it reads after a call.
pub(super) fn written_for(program: &Program, addr: u64, blocks: &[Block]) -> ByCallee<Written> {
    let image = program.image();
    let convention = crate::lift::convention_of(program, addr);
    let mut found: BTreeMap<u64, Written> = BTreeMap::new();
    // These may pass a float in them.
    if matches!(convention, Convention::Win64 | Convention::Elfv2) {
        return found.into();
    }
    let registers = convention.arguments();
    for (index, block) in blocks.iter().enumerate() {
        let mut written: Vec<Option<usize>> = vec![None; registers.len()];
        // The last function called, and the registers nothing wrote since.
        let mut after: Option<(u64, Registers)> = None;
        let counts = crate::lift::counts_floats_in(convention);
        // Whether the block has put a count there, or something else.
        let mut counted = None;
        let mut guard = false;
        for (position, stmt) in block.stmts.iter().enumerate() {
            let known = written.iter().any(Option::is_some);
            if let Some(call) = stmt.call()
                && let Some(callee) = crate::lift::called(image, stmt)
            {
                let clobbered = call.convention.clobbered_by(call.clobbers);
                let at = (index, position);
                let mut here = Written {
                    counted: counted == Some(true),
                    uncounted: counted == Some(false),
                    ..Written::default()
                };
                for (place, write) in written.iter().enumerate() {
                    if let Some(write) = write
                        && call.args.is_none()
                        && clobbered.contains(registers[place])
                        && passes_a_value(blocks, (index, *write), at, call.kind, convention)
                    {
                        here.some |= 1 << place;
                        if only_result(&block.stmts, *write, registers[place]) {
                            here.each |= 1 << place;
                        }
                    }
                }
                found
                    .entry(callee)
                    .and_modify(|written| {
                        written.some |= here.some;
                        written.each &= here.each;
                        written.counted |= here.counted;
                        written.uncounted |= here.uncounted;
                    })
                    .or_insert(here);
            }
            if let Some((callee, left)) = &mut after {
                let mut read = false;
                vlk_ir::ir::visit::for_each_read(stmt, |register| read |= left.contains(register));
                if read && stmt.call().is_none() {
                    let used = super::results::kept::values_used(stmt);
                    let used = |register| left.contains(register) && used.contains(&register);
                    let kept = (registers.iter().enumerate())
                        .filter(|(_, register)| used(**register))
                        .fold(0, |kept, (place, _)| kept | 1 << place);
                    found
                        .entry(*callee)
                        .and_modify(|written| written.kept |= kept);
                }
                vlk_ir::ir::visit::for_each_write(stmt, |register| left.remove(register));
            }
            if let StmtKind::Call(call) = &stmt.kind {
                let callee = call.target.filter(|_| call.through.is_none());
                after =
                    callee.map(|callee| (callee, Registers::from_iter(registers.iter().copied())));
            }
            if matches!(stmt.kind, StmtKind::Call(_) | StmtKind::Unsupported { .. }) {
                written.fill(None);
                counted = Some(false);
                continue;
            }
            if let Some(counts) = counts {
                vlk_ir::ir::visit::for_each_read(stmt, |read| {
                    counted = counted.filter(|_| read != counts);
                });
                if vlk_ir::ir::visit::statement_writes_register(stmt, counts) {
                    let value = match &stmt.kind {
                        StmtKind::Assign { value, .. } => Some(value),
                        _ => None,
                    };
                    let count = value.and_then(crate::lift::low_byte);
                    // Code leaves no copy of the guard of its frame in a register, call or not.
                    counted =
                        (!guard || count != Some(0)).then(|| count.is_some_and(|count| count <= 8));
                    guard = value
                        .is_some_and(|value| super::stack_protector::reads_guard(image, value));
                }
            }
            let place = |register| registers.iter().position(|each| *each == register);
            if known {
                vlk_ir::ir::visit::for_each_read(stmt, |register| {
                    if let Some(place) = place(register) {
                        written[place] = None;
                    }
                });
            }
            vlk_ir::ir::visit::for_each_write(stmt, |register| {
                if let Some(place) = place(register) {
                    written[place] = Some(position);
                }
            });
        }
    }
    found.into()
}

/// Whether the instruction of the statement at `position` writes no other register than
/// `register`: one of two results may be left because nothing takes it.
fn only_result(stmts: &[Stmt], position: usize, register: RegisterIndex) -> bool {
    let of_one = |stmt: &&Stmt| stmt.at == stmts[position].at;
    let (before, after) = stmts.split_at(position);
    let mut one = (before.iter().rev().take_while(of_one)).chain(after.iter().take_while(of_one));
    !one.any(|stmt| {
        let mut other = false;
        vlk_ir::ir::visit::for_each_write(stmt, |written| {
            other |= written != register && vlk_arch::arch::machine_registers().contains(&written);
        });
        other
    })
}

/// What the calls of a function in one of its callers have in an argument register.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Passed {
    /// Something the caller may pass.
    Argument,
    /// What the caller was entered with, or the result of another call.
    Unknown,
    /// What another call left, which may be a result of it.
    Left,
    /// Nothing: another call changed a register for an argument before it.
    Nothing,
}

/// What the calls of `callee` in the function at `caller` have in `register`, the least of all.
pub(super) fn passed_in(
    program: &Program,
    caller: u64,
    callee: u64,
    register: RegisterIndex,
) -> Passed {
    let Some(sites) = states_in(program, caller, callee, register, false) else {
        return Passed::Nothing;
    };
    let passed = sites.iter().map(|states| match &states[..] {
        [] => Passed::Nothing,
        [before @ .., _] if before.contains(&Register::Lost) => Passed::Nothing,
        [.., Register::Lost] => Passed::Left,
        [.., Register::Entered | Register::Given] => Passed::Unknown,
        _ => Passed::Argument,
    });
    passed.max().unwrap_or(Passed::Argument)
}

/// Whether some calls of the function at `addr` leave one of `registers` alone, or there are
/// none that would tell: those of one that takes an aggregate there always set them all.
pub(super) fn some_leave(program: &Program, addr: u64, registers: &[RegisterIndex]) -> bool {
    let callers = crate::lift::transfers::callers(program, addr);
    let leaves = |caller: &u64| {
        let arguments = crate::lift::convention_of(program, *caller).arguments();
        let shown = super::body_shown::of(program, *caller);
        let written = shown.as_ref().and_then(|shown| shown.written_for.get(addr));
        written.is_some_and(|written| {
            registers.iter().any(|register| {
                let place = arguments.iter().position(|each| each == register);
                place.is_some_and(|place| written.some >> place & 1 == 0)
            })
        })
    };
    registers.is_empty() || callers.is_empty() || callers.iter().any(leaves)
}

/// Whether a call of the function at `addr` passes nothing in `register`, in which no result
/// comes back, as another call changed it.
pub(super) fn some_lose(program: &Program, addr: u64, register: RegisterIndex) -> bool {
    let results = crate::lift::convention_of(program, addr).integer_results();
    let callers = crate::lift::transfers::callers(program, addr);
    !results.contains(&register)
        && callers.iter().any(|caller| {
            let sites = states_in(program, *caller, addr, register, false);
            let mut sites = sites.iter().flatten();
            sites.any(|states| states.last() == Some(&Register::Lost))
        })
}

/// Whether a call of the function at `addr` sets every argument register and passes nothing on
/// the stack: an aggregate that starts in the registers and ends there has words on it.
pub(super) fn some_fill_registers_alone(program: &Program, addr: u64) -> bool {
    let image = program.image();
    let callers = crate::lift::transfers::callers(program, addr);
    callers.iter().any(|caller| {
        let mut filled: Vec<u64> = (call_sites(program, *caller, addr).into_iter().flatten())
            .filter(|site| !site.tail && !site.integers.contains(&Register::Lost))
            .filter_map(|site| site.at)
            .collect();
        let Some(blocks) = (!filled.is_empty())
            .then(|| lifted(program, *caller))
            .flatten()
        else {
            return false;
        };
        let convention = crate::lift::convention_of(program, *caller);
        let on_stack = super::call_arguments::pass_on_stack(
            image.isa,
            image.abi(convention).big_endian,
            convention,
            &landing_pads(image, &blocks),
            &blocks,
        );
        let stacked = |at: &(usize, usize)| blocks[at.0].stmts[at.1].at;
        let stacked: FxHashSet<Option<u64>> = on_stack.iter().map(stacked).collect();
        filled.retain(|at| !stacked.contains(&Some(*at)));
        !filled.is_empty()
    })
}

/// The argument registers that the function at `caller` writes for its call of `callee` at `at`
/// alone, and those it writes for the call but uses besides.
pub(super) fn set_for_call(
    program: &Program,
    caller: u64,
    callee: u64,
    at: u64,
) -> Option<[Registers; 2]> {
    let image = program.image();
    let convention = crate::lift::convention_of(program, caller);
    let sites = call_sites(program, caller, callee)?;
    let site = sites.into_iter().find(|site| site.at == Some(at))?;
    let integers = convention.arguments().iter().zip(&site.integers);
    let floats = float_registers(image, convention).iter().zip(&site.floats);
    let states = integers.chain(floats);
    let of = |kinds: &[Register]| {
        let found = states.clone().filter(|(_, state)| kinds.contains(state));
        found.map(|(register, _)| *register).collect()
    };
    Some([
        of(&[Register::Set, Register::Kept]),
        of(&[Register::Shared]),
    ])
}

/// The calls of `callee` in the function at `caller`; nothing where that has no body.
fn call_sites(program: &Program, caller: u64, callee: u64) -> Option<Vec<Site>> {
    let blocks = lifted(program, caller)?;
    let convention = crate::lift::convention_of(program, caller);
    let through = register_calls(program, caller, &blocks);
    let leaves = |stmt: &Stmt| given::left(program, stmt);
    let variadic = || declared_named(program, caller).is_some();
    Some(sites_of(
        program.image(),
        &blocks,
        convention,
        &|target| target == callee,
        &through,
        &leaves,
        &variadic,
    ))
}

/// What each call of `callee` in the function at `caller` has in the argument registers up to
/// `register`, those of its kind; none for one that passes no argument there, and nothing where
/// the caller has no body. With `results`, a register another call may have returned a value
/// in holds the result of that.
fn states_in(
    program: &Program,
    caller: u64,
    callee: u64,
    register: RegisterIndex,
    results: bool,
) -> Option<Vec<Vec<Register>>> {
    let calls = states::of(program, caller, &[callee], results)?;
    let convention = crate::lift::convention_of(program, caller);
    let integers = convention.arguments();
    let of = |registers: &[RegisterIndex], states: &[Register]| {
        let position = registers.iter().position(|other| *other == register)?;
        Some(states[..=position].to_vec())
    };
    let states = |(call, states): (CallState, &[Register])| {
        let (integer, float) = states.split_at(integers.len());
        if let Some(mut states) = of(integers, integer) {
            for (place, state) in states.iter_mut().enumerate() {
                if results && call.holds_result(place) {
                    *state = Register::Given;
                }
            }
            return states;
        }
        of(float_registers(program.image(), convention), float).unwrap_or_default()
    };
    Some(calls.of(callee).map(states).collect())
}

/// Whether some call of the function at `addr` has something put in `register`, an integer
/// argument register, for it alone.
pub(super) fn set_by_some_caller(program: &Program, addr: u64, register: RegisterIndex) -> bool {
    let callers = crate::lift::transfers::callers(program, addr);
    written_by(program, &callers, addr, register)
}

/// Whether one of `callers` writes `register` right before a call of the function at `addr` and
/// for that alone. The states of all calls of a caller cost much more than what its body shows.
fn written_by(program: &Program, callers: &[u64], addr: u64, register: RegisterIndex) -> bool {
    callers.iter().any(|caller| {
        writes_for(program, *caller, addr, register).unwrap_or_else(|| {
            let convention = crate::lift::convention_of(program, *caller);
            !float_registers(program.image(), convention).contains(&register)
        })
    })
}

/// The same for one caller; none where `register` is no integer argument register of it.
fn writes_for(program: &Program, caller: u64, addr: u64, register: RegisterIndex) -> Option<bool> {
    let registers = crate::lift::convention_of(program, caller).arguments();
    let place = registers.iter().position(|each| *each == register)?;
    let shown = super::body_shown::of(program, caller);
    let written = shown.and_then(|shown| Some(shown.written_for.get(addr)?.some));
    Some(written.is_some_and(|written| written >> place & 1 != 0))
}

/// [`left_unset`], or [`handed_unset`] where the function only has `handed` the register on;
/// nothing where a call passes an argument in it.
fn unset_by_callers(
    program: &Program,
    addr: u64,
    register: RegisterIndex,
    handed: bool,
    seen: &mut FxHashSet<u64>,
) -> Option<bool> {
    if !seen.insert(addr) {
        return Some(false);
    }
    let callers = crate::lift::transfers::callers(program, addr);
    if written_by(program, &callers, addr, register) {
        return None;
    }
    let mut unset = false;
    for &caller in callers.iter() {
        for states in states_in(program, caller, addr, register, true)? {
            let entered = match states.last()? {
                Register::Set | Register::Kept | Register::Handed => return None,
                Register::Shared | Register::Given if handed => return None,
                Register::Entered if handed && takes(program, caller, register) => return None,
                state => *state == Register::Entered,
            };
            if states.contains(&Register::Lost) {
                unset = true;
            } else if entered {
                match unset_by_callers(program, caller, register, handed, seen) {
                    Some(above) => unset |= above,
                    None if handed => return None,
                    None => {}
                }
            }
        }
    }
    Some(unset)
}

/// Lists the arguments of the calls through pointers in `blocks`, the code of the function at
/// `address`, that a floating-point argument register is set for, and gives the addresses of
/// those calls. What the others pass is found from the integers alone, which leaves out a
/// float the function was given and may hand on.
pub(super) fn pass_floats(program: &Program, address: u64, blocks: &mut [Block]) -> FxHashSet<u64> {
    let image = program.image();
    let convention = crate::lift::convention_of(program, address);
    let mut listed = FxHashSet::default();
    let open = |stmt: &Stmt| through_pointer(image, convention, stmt).is_some();
    if !blocks.iter().flat_map(|block| &block.stmts).any(open) {
        return listed;
    }
    let calls = pointers::of(program, address);
    let given = given_floats(program, convention, blocks, &calls);
    for stmt in blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        let Some(shown) = stmt.at.filter(|_| open(stmt)).and_then(|at| calls.get(&at)) else {
            continue;
        };
        let StmtKind::Call(call) = &mut stmt.kind else {
            continue;
        };
        call.undecided |= shown.undecided || stmt.at.is_some_and(|at| given.contains(&at));
        let word =
            |register| Expr::reg(register, vlk_arch::arch::register_bits(image.isa, register));
        if let Some(registers) = &shown.registers {
            call.args = Some(registers.iter().copied().map(word).collect());
            call.floats_named = true;
            listed.extend(stmt.at);
        } else if shown.handed {
            // The function reads what it hands on.
            let handed = convention.arguments().iter().take(shown.integers);
            call.args = Some(handed.copied().map(word).collect());
            call.undecided |= shown.open;
        }
    }
    listed
}

/// Which of `calls` may pass the float another call returned, now that `blocks` hold what is
/// known of the callees.
fn given_floats(
    program: &Program,
    convention: Convention,
    blocks: &[Block],
    calls: &FxHashMap<u64, PointerCall>,
) -> FxHashSet<u64> {
    let image = program.image();
    let mut through = FxHashMap::default();
    for (block, body) in blocks.iter().enumerate() {
        for (position, stmt) in body.stmts.iter().enumerate() {
            if through_pointer(image, convention, stmt).is_some()
                && let Some(at) = stmt.at
                && calls.get(&at).is_some_and(|call| call.given)
            {
                through.insert((block, position), !at);
            }
        }
    }
    if through.is_empty() {
        return FxHashSet::default();
    }
    let targets: FxHashSet<u64> = through.values().copied().collect();
    let leaves = |stmt: &Stmt| given::left(program, stmt);
    sites_of(
        image,
        blocks,
        convention,
        &|target| targets.contains(&target),
        &through,
        &leaves,
        &|| false,
    )
    .into_iter()
    .filter(|site| site.floats.first() == Some(&Register::Given))
    .map(|site| !site.target)
    .collect()
}

/// Where `stmt`, a call under `convention` that lists nothing, goes through a pointer.
fn through_pointer<'a>(image: &Image, convention: Convention, stmt: &'a Stmt) -> Option<&'a Expr> {
    let call = stmt.call()?;
    (call.args.is_none()
        && call.kind != CallKind::Syscall
        && call.convention == convention
        && crate::lift::called(image, stmt).is_none())
    .then_some(call.through.as_ref()?)
}

/// Lists what the calls in `blocks` of imports nothing declares are shown to pass in registers.
pub(super) fn pass_shown(program: &Program, blocks: &mut [Block]) {
    let image = program.image();
    for stmt in blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        let target = crate::lift::called(image, stmt).filter(|target| undeclared(image, *target));
        let at = stmt.at;
        if let Some(target) = target
            && let Some(call @ Call { args: None, .. }) = stmt.call_mut()
        {
            let own = passed_of(program, at).cloned();
            let taken = own.or_else(|| super::summary::summary(program, target).arguments);
            let registers = taken.iter().flat_map(|taken| taken.registers());
            let word =
                |register| Expr::reg(register, vlk_arch::arch::register_bits(image.isa, register));
            call.args = Some(registers.map(word).collect());
            call.floats_named = true;
        }
    }
}

/// Has the calls in `blocks` of imports nothing declares pass the low half alone of a register
/// that holds a `float`: the instructions of x86 leave what was above it.
pub(super) fn pass_low_halves(program: &Program, blocks: &mut [Block]) {
    let image = program.image();
    if image.isa != Isa::X86_64 {
        return;
    }
    for stmt in blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        let target = crate::lift::called(image, stmt).filter(|target| undeclared(image, *target));
        let Some(singles) = target.and_then(|target| found(program).singles.get(&target)) else {
            continue;
        };
        let Some(call) = stmt.call_mut() else {
            continue;
        };
        let floats = call.convention.float_arguments();
        for arg in call.args.iter_mut().flatten() {
            if let Expr::Reg { index, .. } = arg
                && let Some(at) = floats.iter().position(|float| float == index)
                && singles >> at & 1 != 0
            {
                *arg = arg.clone().low(32);
            }
        }
    }
}

/// The positions of the doubles that the `calls` in `blocks` and those of imports nothing
/// declares list, by the address of each.
pub(super) fn listed_doubles(
    program: &Program,
    blocks: &[Block],
    calls: &FxHashSet<u64>,
) -> BTreeMap<u64, Vec<usize>> {
    let image = program.image();
    let import = |stmt: &Stmt| {
        image.float_abi.in_registers(8)
            && crate::lift::called(image, stmt).is_some_and(|target| undeclared(image, target))
    };
    let stmts = blocks.iter().flat_map(|block| &block.stmts);
    let doubles = |stmt: &Stmt| {
        let at = stmt.at.filter(|at| calls.contains(at) || import(stmt))?;
        let call = stmt.call()?;
        let floats = call.convention.float_arguments();
        let args = call.args.iter().flatten().enumerate();
        let doubles = args
            .filter(|(_, arg)| matches!(arg, Expr::Reg { index, .. } if floats.contains(index)));
        let doubles: Vec<usize> = doubles.map(|(position, _)| position).collect();
        (!doubles.is_empty()).then_some((at, doubles))
    };
    stmts.filter_map(doubles).collect()
}

/// The code of a function without what its callees tell of its calls.
#[expect(
    clippy::rc_buffer,
    reason = "Only a body to change is cloned out of the shared lift."
)]
pub(super) fn lifted(program: &Program, addr: u64) -> Option<Arc<Vec<Block>>> {
    let image = program.image();
    let noreturn = |target| Summary {
        noreturn: (program.facts().noreturn_names).get_or(target, || {
            crate::conventions::named::by_name(image, target).noreturn
        }),
        ..Summary::default()
    };
    // Which registers make a pair, and on ARM hold a float, is inferred from what this finds.
    let mut blocks = if vlk_arch::arch::register_pairs(image.isa) {
        let (size, starts) = super::summary::lifted_as(image, addr)?;
        Arc::new(super::lifted::lift_unpaired(program, addr, size, starts, &noreturn).ok()?)
    } else {
        // The lift that others ask for as well, cut where a call does not return.
        let mut blocks = super::summary::body(program, addr, &|_| Summary::default())?;
        // Read of the same lift, which is not kept for it.
        super::body_shown::of(program, addr);
        let ends = |stmt: &Stmt| {
            matches!(
                &stmt.kind,
                StmtKind::Call(call) if matches!(call.kind, CallKind::Invoke | CallKind::Tail)
            ) && crate::lift::called(image, stmt).is_some_and(|target| noreturn(target).noreturn)
        };
        let ends: Vec<(usize, usize)> = blocks
            .iter()
            .enumerate()
            .filter_map(|(index, block)| Some((index, block.stmts.iter().position(ends)?)))
            .collect();
        for (index, call) in ends {
            let block = &mut Arc::make_mut(&mut blocks)[index];
            block.stmts.truncate(call + 1);
            block.stmts.push(Stmt::trap());
        }
        blocks
    };
    super::summary::name_jumps(program, addr, &mut blocks);
    Some(blocks)
}

/// Where the calls through registers go in `blocks`, those [`lifted`] gives for `addr`.
fn register_calls(program: &Program, addr: u64, blocks: &[Block]) -> Arc<RegisterCalls> {
    let known = &program.facts().register_calls;
    known.get_or(addr, || {
        Arc::new(super::indirect::register_calls(program, blocks))
    })
}

/// Drops the lift of the function at `addr`, one of very many that are asked something. What
/// the summaries ask of it is read first, so that it need not be kept for them.
fn drop_lift(program: &Program, addr: u64) {
    if !vlk_arch::arch::register_pairs(program.image().isa) {
        super::body_shown::of(program, addr);
        program.facts().lifts.forget_function(addr);
    }
}

/// The argument registers whose value on entry is read otherwise than as the argument of a
/// call, each with the statements that do.
fn entry_reads<'a>(
    image: &Image,
    blocks: &'a [Block],
    convention: Convention,
) -> FxHashMap<RegisterIndex, Vec<&'a Stmt>> {
    let registers = argument_registers(image, convention);
    let mut found: FxHashMap<RegisterIndex, Vec<&Stmt>> = FxHashMap::default();
    if blocks.is_empty() {
        return found;
    }
    let entries = Entries::of(image, blocks, &registers, Places::One);
    let mut sources = Sources::new();
    for (index, block) in blocks.iter().enumerate() {
        if !entries.enter(index, &mut sources) {
            continue;
        }
        for stmt in &block.stmts {
            let mut used = Registers::default();
            let mut uses = |expr: &Expr| {
                vlk_ir::ir::visit::for_each_expr_read(expr, &mut |register| used.insert(register));
            };
            match &stmt.kind {
                StmtKind::Assign { dest, value, .. } => {
                    let source = super::signature::assigned_source(value, dest.index);
                    uses(source);
                }
                StmtKind::Call(call) => {
                    if let Some(through) = &call.through {
                        uses(through);
                    }
                }
                StmtKind::Unsupported { reads, .. } => {
                    for register in reads.iter().flatten() {
                        used.insert(*register);
                    }
                }
                _ => {
                    for operand in stmt.operands() {
                        uses(operand);
                    }
                }
            }
            for (register, sources) in registers.iter().zip(&sources) {
                if used.contains(*register) && **sources == [Source::Entered] {
                    found.entry(*register).or_default().push(stmt);
                }
            }
            pass(image, &registers, &mut sources, stmt, (0, 0));
        }
    }
    found
}

/// What `blocks`, the code of a function, tell of its argument registers. `declared` is how many
/// of them the named arguments of a variadic function take, where it is declared.
fn read_on_entry(
    image: &Image,
    blocks: &[Block],
    convention: Convention,
    declared: Option<usize>,
) -> EntryReads {
    let reads = entry_reads(image, blocks, convention);
    let layout = convention.variadic();
    // One that stores an aggregate it takes in registers looks the same where the saves
    // join the arguments on the stack: only the declaration tells them apart.
    let shown = || {
        layout
            .filter(|layout| layout.has_register_area())
            .and_then(|_| {
                let further = super::variadic::further_arguments(
                    image.isa,
                    crate::conventions::words::high_first(image),
                    None,
                    convention,
                    blocks,
                    &landing_pads(image, blocks),
                );
                (!further.none()).then_some(usize::from(further.from))
            })
    };
    let named = declared.or_else(shown);
    let further: FxHashSet<RegisterIndex> = match named {
        None => FxHashSet::default(),
        Some(named) => (convention.arguments().iter().skip(named).copied()).collect(),
    };
    let floats = float_registers(image, convention);
    let saved = |register: &RegisterIndex, reads: &[&Stmt]| {
        floats.contains(register)
            && matches!(
                reads,
                [Stmt {
                    kind: StmtKind::Store { .. },
                    ..
                }]
            )
    };
    let pads = landing_pads(image, blocks);
    let padding = super::call_arguments::padding(image.isa, convention, &pads, blocks, &|_| None);
    let pushed = |stmt: &&Stmt| {
        let mut stores = padding.iter().map(|(block, at)| &blocks[*block].stmts[*at]);
        stores.any(|store| std::ptr::eq(store, *stmt))
    };
    let parameters = reads
        .iter()
        .filter(|(_, reads)| !reads.iter().all(pushed))
        .filter(|(register, reads)| {
            named.is_none() || !further.contains(register) && !saved(register, reads)
        })
        .map(|(register, _)| *register)
        .collect();
    let saved = further
        .iter()
        .filter(|register| reads.contains_key(register));
    EntryReads {
        parameters,
        saved: saved.copied().collect(),
        further,
    }
}

/// [`read_on_entry`] for `blocks`, those [`lifted`] gives for `addr`.
fn reads_of(program: &Program, addr: u64, blocks: &[Block]) -> Arc<EntryReads> {
    let known = &program.facts().entry_reads;
    known.get_or(addr, || {
        let convention = crate::lift::convention_of(program, addr);
        let named = declared_named(program, addr);
        Arc::new(read_on_entry(program.image(), blocks, convention, named))
    })
}

/// Whether the function of the program at `addr` reads a parameter from `register`.
pub(crate) fn reads_parameter(program: &Program, addr: u64, register: RegisterIndex) -> bool {
    super::variadic::defined(program, addr)
        && lifted(program, addr).is_some_and(|blocks| {
            let read = reads_of(program, addr, &blocks);
            read.parameters.contains(&register)
        })
}

/// How many argument registers the named arguments of a variadic function take, where it is
/// declared.
fn declared_named(program: &Program, function: u64) -> Option<usize> {
    let (registers, variadic) = declared_places(program, function)?;
    let arguments = crate::lift::convention_of(program, function).arguments();
    let last = (arguments.iter()).rposition(|register| registers.contains(register));
    variadic.then(|| last.map_or(0, |last| last + 1))
}

/// The registers the declaration of a function puts its parameters in, where that tells the
/// place of each.
fn declared_registers(program: &Program, function: u64) -> Option<FxHashSet<RegisterIndex>> {
    declared_places(program, function)
        .filter(|(_, variadic)| !variadic)
        .map(|(registers, _)| registers)
}

/// The registers it puts the named ones in, and whether further ones follow.
fn declared_places(program: &Program, function: u64) -> Option<(FxHashSet<RegisterIndex>, bool)> {
    let image = program.image();
    if let Ok(Some(declared)) = super::calls::declaration(image, function)
        && let Ok(abi) = &declared.signature.abi
    {
        return Some((registers_of(abi), declared.signature.variadic));
    }
    let types = vlk_loader::loader::dwarf::function_types(image, function)?;
    let abi = vlk_types::types::Abi {
        floats: crate::conventions::runtime::float_abi_at(image, function),
        ..image.abi(crate::lift::convention_of(program, function))
    };
    let places = if image.isa == vlk_base::target::Isa::I386 {
        let params: Vec<CType> = types
            .params
            .iter()
            .map(|(_, ty)| ty.clone())
            .collect::<Option<_>>()?;
        crate::conventions::words::scalar_places(image.isa, abi, &params, None)?
    } else {
        crate::conventions::declared::places(&types, abi).ok()?
    };
    Some((registers_of(&places), types.variadic))
}

/// The registers in which `places` passes the parameters, or their addresses.
fn registers_of(places: &vlk_types::types::SignatureAbi) -> FxHashSet<RegisterIndex> {
    let locations = places
        .arguments
        .iter()
        .flat_map(|value| match &value.passing {
            Passing::Direct(pieces) => pieces.iter().map(|piece| piece.location).collect(),
            Passing::Indirect { pointer, .. } => vec![*pointer],
        });
    locations
        .filter_map(|location| match location {
            AbiLocation::Register(register) => Some(register),
            AbiLocation::Stack(_) => None,
        })
        .collect()
}

/// Which argument registers hold parameters of `function`, whose code is `blocks`, as far
/// as its declaration, its code or the calls of it tell.
pub(crate) fn register_parameters(
    program: &Program,
    function: u64,
    blocks: &[Block],
) -> FxHashMap<RegisterIndex, bool> {
    let convention = crate::lift::convention_of(program, function);
    let named = declared_named(program, function);
    let read = read_on_entry(program.image(), blocks, convention, named);
    parameters_of(program, function, Arc::new(read)).0
}

/// What [`register_parameters`] tells of a function whose code has `read` so much, and which of
/// the parameters no call sets: a caller only leaves one of its own there.
fn parameters_of(
    program: &Program,
    function: u64,
    read: Arc<EntryReads>,
) -> (FxHashMap<RegisterIndex, bool>, FxHashSet<RegisterIndex>) {
    let image = program.image();
    let convention = crate::lift::convention_of(program, function);
    let registers: FxHashSet<RegisterIndex> =
        argument_registers(image, convention).into_iter().collect();
    let asks_callers = !registers.is_subset(&read.parameters);
    let mut parameters = Parameters {
        program,
        lifted: BTreeSet::new(),
        read: FxHashMap::from_iter([(function, read)]),
        calls: FxHashMap::default(),
        known: FxHashMap::default(),
        left: FxHashMap::default(),
    };
    // They stay the same while what its own code reads is found anew with each summary.
    let given = &program.facts().registers_given;
    if let Some(given) = given.get(function).filter(|_| asks_callers) {
        let callers = crate::lift::transfers::callers(program, function);
        parameters.lifted.extend(callers.iter());
        parameters.calls.insert(function, given);
    }
    parameters.find(&BTreeMap::from([(function, registers)]));
    if let Some(found) = parameters.calls.remove(&function) {
        given.insert(function, found);
    }
    let known = parameters.known.remove(&function).unwrap_or_default();
    (known, parameters.left.remove(&function).unwrap_or_default())
}

/// Which argument registers hold parameters of the functions that call an import.
struct Parameters<'a> {
    program: &'a Program,
    /// The functions whose calls `calls` has.
    lifted: BTreeSet<u64>,
    read: FxHashMap<u64, Arc<EntryReads>>,
    calls: FxHashMap<u64, RegistersGiven>,
    known: FxHashMap<u64, FxHashMap<RegisterIndex, bool>>,
    /// Those of them that a caller may only have left there.
    left: FxHashMap<u64, FxHashSet<RegisterIndex>>,
}

impl Parameters<'_> {
    /// Finds which argument registers hold parameters of `functions`, given with the
    /// registers asked about. Each further caller is lifted once for all of them.
    fn find(&mut self, functions: &BTreeMap<u64, FxHashSet<RegisterIndex>>) {
        let image = self.program.image();
        let mut wanted = Vec::new();
        let mut further = BTreeSet::new();
        for (&function, asked) in functions {
            // Debug information kept for line numbers alone lists no parameters.
            let reads = self
                .read
                .get(&function)
                .is_some_and(|read| !read.parameters.is_empty());
            if let Some(held) = declared_registers(self.program, function)
                && !(held.is_empty() && reads)
            {
                let known = asked
                    .iter()
                    .map(|register| (*register, held.contains(register)));
                self.known.insert(function, known.collect());
                continue;
            }
            let convention = crate::lift::convention_of(self.program, function);
            if let Some([taken, possible]) = image
                .functions
                .get(&function)
                .and_then(|function| named_parameters(image, function, convention))
                .and_then(|named| {
                    let none = FxHashSet::default();
                    let read = self.read.get(&function);
                    let read = read.map_or(&none, |read| &read.parameters);
                    named.parameters(image, convention, read)
                })
            {
                let known: FxHashMap<RegisterIndex, bool> = asked
                    .iter()
                    .filter(|register| taken.contains(register) || !possible.contains(register))
                    .map(|register| (*register, taken.contains(register)))
                    .collect();
                let every = known.len() == asked.len();
                self.known.insert(function, known);
                if every {
                    continue;
                }
            }
            wanted.push(function);
            if self
                .read
                .get(&function)
                .is_none_or(|read| !asked.is_subset(&read.parameters))
            {
                self.calls.entry(function).or_default();
                further.extend(
                    crate::lift::transfers::callers(self.program, function)
                        .iter()
                        .copied()
                        .filter(|caller| !self.lifted.contains(caller)),
                );
            }
        }
        for caller in further {
            let Some(calls) = states::of(self.program, caller, &wanted, false) else {
                continue;
            };
            let convention = crate::lift::convention_of(self.program, caller);
            let registers = argument_registers(image, convention);
            for target in &wanted {
                for (call, states) in calls.of(*target) {
                    let states = states.iter().zip(&registers).enumerate();
                    let states = states.map(|(place, (state, register))| {
                        if call.holds_result(place) {
                            Register::Given
                        } else if *state == Register::Entered
                            && calls.parameters.contains(*register)
                        {
                            Register::Handed
                        } else {
                            *state
                        }
                    });
                    let given = self.calls.entry(*target).or_default();
                    add_given(given, self.program, *target, states);
                }
            }
        }
        for function in wanted {
            let (shown, mut left) = self.shown(function);
            let known = self.known.entry(function).or_default();
            left.retain(|register| !known.contains_key(register));
            for (register, parameter) in shown {
                known.entry(register).or_insert(parameter);
            }
            self.left.insert(function, left);
        }
    }

    /// What the calls of `function` and its own code show of its argument registers.
    fn shown(&self, function: u64) -> (FxHashMap<RegisterIndex, bool>, FxHashSet<RegisterIndex>) {
        let image = self.program.image();
        let convention = crate::lift::convention_of(self.program, function);
        let registers = argument_registers(image, convention);
        let mut known = FxHashMap::default();
        let mut handed = FxHashSet::default();
        let given = self.calls.get(&function).copied().unwrap_or_default();
        for register in registers {
            if given.set.contains(register) {
                known.insert(register, true);
            } else if given.lost.contains(register) {
                known.insert(register, false);
            } else if given.handed.contains(register) {
                // A caller that leaves a parameter of its own there may pass it on.
                handed.insert(register);
            }
        }
        known.extend(handed.iter().map(|register| (*register, true)));
        let read = self.read.get(&function).map(|read| &read.parameters);
        for register in read.into_iter().flatten() {
            known.insert(*register, true);
        }
        // Integers that count apart from floats and take a register each leave none out.
        if !convention.counts_floats_with_integers() && !convention.splits_wide_arguments() {
            let arguments = convention.arguments();
            let last = arguments
                .iter()
                .rposition(|register| read.is_some_and(|read| read.contains(register)));
            for register in &arguments[..last.unwrap_or(0)] {
                known.entry(*register).or_insert(true);
            }
        }
        let further = self.read.get(&function).map(|read| &read.further);
        known.extend(
            further
                .into_iter()
                .flatten()
                .map(|register| (*register, false)),
        );
        (known, handed)
    }

    /// `site`, a call in `caller`, with the registers that still hold what the function
    /// was entered with told apart.
    fn resolved(&self, caller: u64, mut site: Site) -> Site {
        let image = self.program.image();
        let registers = argument_registers(image, crate::lift::convention_of(self.program, caller));
        for (register, state) in registers
            .iter()
            .zip(site.integers.iter_mut().chain(&mut site.floats))
        {
            if *state == Register::Entered {
                *state = match self
                    .known
                    .get(&caller)
                    .and_then(|known| known.get(register))
                {
                    Some(true) => Register::Handed,
                    Some(false) => Register::Lost,
                    None => Register::Entered,
                };
            }
        }
        if let Some(read) = self.read.get(&caller) {
            site.unused = registers
                .iter()
                .zip(&site.integers)
                .enumerate()
                .filter(|(_, (register, state))| {
                    **state == Register::Handed && !read.parameters.contains(register)
                })
                .fold(0, |unused, (position, _)| unused | 1 << position);
        }
        if site.full {
            for state in &mut site.integers {
                if matches!(state, Register::Entered | Register::Lost) {
                    *state = Register::Held;
                }
            }
            if let Some(last) = site.integers.last_mut() {
                *last = Register::Set;
            }
        }
        site
    }
}

/// Adds what a call of the function at `target` with `states`, where the parameters it hands on
/// are told apart, has in the argument registers of that.
fn add_given(
    given: &mut RegistersGiven,
    program: &Program,
    target: u64,
    states: impl Iterator<Item = Register>,
) {
    let convention = crate::lift::convention_of(program, target);
    let registers = argument_registers(program.image(), convention);
    for (register, state) in registers.into_iter().zip(states) {
        match state {
            Register::Set => given.set.insert(register),
            Register::Lost => given.lost.insert(register),
            Register::Handed => given.handed.insert(register),
            _ => {}
        }
    }
}

/// `site`, a call in a function that reads its parameters in the registers `read` picks, with
/// those it still holds told apart from what the function was merely entered with.
fn handing(
    mut site: Site,
    registers: &[RegisterIndex],
    read: impl Fn(&RegisterIndex) -> bool,
) -> Site {
    for (register, state) in registers
        .iter()
        .zip(site.integers.iter_mut().chain(&mut site.floats))
    {
        if *state == Register::Entered && read(register) {
            *state = Register::Handed;
        }
    }
    site
}

/// The integer argument registers, then those for floats, as a [`Site`] has them.
fn argument_registers(image: &Image, convention: Convention) -> Vec<RegisterIndex> {
    convention
        .arguments()
        .iter()
        .chain(float_registers(image, convention))
        .copied()
        .collect()
}

/// The calls to `targets` whose result, left in the register `slot` or copied from it,
/// their block uses as a float before anything writes it. Calls leave the register
/// changed, so it holds the result.
pub(super) fn results_of(
    image: &Image,
    blocks: &[Block],
    slot: RegisterIndex,
    targets: &dyn Fn(u64) -> bool,
) -> Vec<(u64, Precision)> {
    let mut found = Vec::new();
    for block in blocks {
        let mut held: Vec<(u64, RegisterIndex)> = Vec::new();
        for stmt in &block.stmts {
            if let Some(Call {
                kind,
                convention,
                clobbers,
                ..
            }) = stmt.call()
            {
                held.retain(|(_, register)| {
                    *register != slot && !convention.clobbers_register(*clobbers, *register)
                });
                if let Some(target) = crate::lift::called(image, stmt)
                    && *kind == CallKind::Invoke
                    && targets(target)
                {
                    held.push((target, slot));
                }
                continue;
            }
            let mut read: Vec<(u64, Precision)> = Vec::new();
            for &(target, register) in &held {
                if read.iter().all(|(other, _)| *other != target)
                    && let Some(precision) = float_read(stmt, register)
                {
                    read.push((target, precision));
                }
            }
            held.retain(|(target, _)| read.iter().all(|(other, _)| other != target));
            found.extend(read);
            let copied = match &stmt.kind {
                StmtKind::Assign { dest, value, .. } => held
                    .iter()
                    .find(|(_, register)| is_register(value, *register))
                    .map(|(target, _)| (*target, dest.index)),
                _ => None,
            };
            held.retain(|(_, register)| {
                !vlk_ir::ir::visit::statement_writes_register(stmt, *register)
            });
            held.extend(copied);
        }
    }
    found
}

/// The functions among `targets` whose result in the register `slot` the function returns as
/// the call left it, on some path. A call to one of them that keeps the register leaves
/// there what others left only when the targets are told `apart`.
fn returned_results(
    image: &Image,
    blocks: &[Block],
    slot: RegisterIndex,
    targets: &dyn Fn(u64) -> bool,
    apart: bool,
) -> BTreeSet<u64> {
    let step = |held: &mut BTreeSet<u64>, _: Place, stmt: &Stmt| {
        if let Some(Call {
            convention,
            clobbers,
            ..
        }) = stmt.call()
        {
            let target = crate::lift::called(image, stmt).filter(|target| targets(*target));
            if target.is_some() && !apart || convention.clobbers_register(*clobbers, slot) {
                held.clear();
            }
            held.extend(target);
        } else if vlk_ir::ir::visit::statement_writes_register(stmt, slot) {
            held.clear();
        }
    };
    let join = |known: &mut BTreeSet<u64>, other: &BTreeSet<u64>| {
        let before = known.len();
        known.extend(other);
        known.len() != before
    };
    let mut analysis = analysis(step, join);
    let start = [(0, BTreeSet::new())];
    let entries = forward(&mut analysis, blocks, &Cfg::normal(blocks), start);
    let mut found = BTreeSet::new();
    visit(&mut analysis, blocks, &entries, |held, _, stmt| {
        if matches!(&stmt.kind, StmtKind::Ret { .. }) {
            found.extend(held.iter().copied());
        }
    });
    for stmt in blocks.iter().flat_map(|block| &block.stmts) {
        if matches!(&stmt.kind, StmtKind::Call(call) if call.kind == CallKind::Tail) {
            found.extend(crate::lift::called(image, stmt).filter(|target| targets(*target)));
        }
    }
    found
}

/// The sizes of the floats that the function at `addr` returns in the register `slot`, as its
/// declaration or what its callers read there tells.
fn float_sizes_read(program: &Program, addr: u64, slot: RegisterIndex) -> BTreeSet<u8> {
    let mut found = BTreeSet::new();
    let mut seen = FxHashSet::default();
    let mut pending = vec![addr];
    while let Some(addr) = pending.pop() {
        if seen.insert(addr) {
            let reads = &program.facts().float_reads;
            let read = reads.get_or(addr, || Arc::new(float_reads(program, addr, slot)));
            found.extend(&read.sizes);
            pending.extend(&read.returned_by);
        }
    }
    found
}

fn float_reads(program: &Program, addr: u64, slot: RegisterIndex) -> FloatReads {
    let mut found = FloatReads::default();
    let image = program.image();
    if let Some(ret) = vlk_loader::loader::dwarf::function_types(image, addr)
        .and_then(|types| crate::conventions::declared::result_type(&types))
    {
        let size = ret.precision().map(|precision| precision.bits() / 8);
        found.sizes.extend(size);
        return found;
    }
    for &caller in crate::lift::transfers::callers(program, addr).iter() {
        let results = program.facts().used_floats.get_or(caller, || {
            let results = lifted(program, caller)
                .map(|blocks| used_floats(image, &blocks, slot))
                .unwrap_or_default();
            drop_lift(program, caller);
            Arc::new(results)
        });
        let read = results.read.range((addr, 0)..=(addr, u8::MAX));
        found.sizes.extend(read.map(|(_, size)| *size));
        if results.returned.contains(&addr) {
            found.returned_by.push(caller);
        }
    }
    found
}

fn used_floats(image: &Image, blocks: &[Block], slot: RegisterIndex) -> UsedFloats {
    let read = results_of(image, blocks, slot, &|_| true);
    UsedFloats {
        read: read
            .into_iter()
            .map(|(target, precision)| (target, precision.bits() / 8))
            .collect(),
        returned: returned_results(image, blocks, slot, &|_| true, true),
    }
}

/// The registers a call passes floats in. ARM's hold two singles each, both of which
/// the whole register passes.
fn float_registers(image: &Image, convention: Convention) -> &'static [RegisterIndex] {
    if convention.platform() != Convention::Aapcs32 {
        convention.float_arguments()
    } else if image.float_abi == vlk_base::target::FloatAbi::Soft {
        &[]
    } else {
        // d0 to d7.
        &[64, 65, 66, 67, 68, 69, 70, 71]
    }
}

/// [`declared_by_calls`] for the call `stmt` alone, where the calls of its import differ.
pub(crate) fn declared_by_call(
    program: &Program,
    stmt: &Stmt,
) -> Option<(Vec<CType>, Option<CType>)> {
    let target = crate::lift::called(program.image(), stmt)?;
    let (_, ret) = declared_by_calls(program, target)?;
    Some((
        declared_types(program, target, passed_of(program, stmt.at)?),
        ret,
    ))
}

/// The types of `arguments` on ARM, which calls of the import at `addr` pass: a word in each
/// core register, and in each double register what [`in_doubles`] tells.
fn declared_types(program: &Program, addr: u64, arguments: &Arguments) -> Vec<CType> {
    (in_doubles(program, addr, arguments).into_iter().flatten())
        .map(|float| float.map_or(CType::U32, super::word_calls::float))
        .collect()
}

/// For each of `arguments` the floats it holds: one or two where it is a double register whose
/// singles the calls of the import at `addr` set as floats, and else a double. Floats take the
/// singles in order, so that two are before another one.
fn in_doubles(program: &Program, addr: u64, arguments: &Arguments) -> Vec<Vec<Option<Precision>>> {
    let singles = found(program).singles.get(&addr).copied().unwrap_or(0);
    let count = count_floats(arguments).min(8);
    let of = |number: usize| singles >> (2 * number) & 3;
    let last = (0..count).rev().find(|number| of(*number) != 0);
    let mut number = 0;
    let held = |piece| {
        if !is_float(piece) {
            return vec![None];
        }
        number += 1;
        match if number > count { 0 } else { of(number - 1) } {
            0 => vec![Some(Precision::Double)],
            1 if last == Some(number - 1) => vec![Some(Precision::Single)],
            _ => vec![Some(Precision::Single); 2],
        }
    };
    arguments.pieces().map(held).collect()
}

/// What the calls of the import at `addr` show of its parameters and its result, where
/// ARM passes or returns one of them in a floating-point register.
pub(crate) fn declared_by_calls(
    program: &Program,
    addr: u64,
) -> Option<(Vec<CType>, Option<CType>)> {
    let image = program.image();
    if image.isa != vlk_base::target::Isa::Arm32 || !undeclared(image, addr) {
        return None;
    }
    let calls = found(program);
    let shown = calls.shown.get(&addr)?;
    let named = |name: &str| CType::Named(name.to_owned());
    let ret = match shown.float_return {
        4 => Some(named("float")),
        8 => Some(named("double")),
        _ => None,
    };
    let taken = shown.arguments.as_deref();
    let floats = taken.map_or(0, count_floats);
    let types = |taken| declared_types(program, addr, taken);
    (floats != 0 || ret.is_some()).then(|| (taken.map_or_else(Vec::new, types), ret))
}

/// The register a call returns a float in.
fn float_result_register(image: &Image) -> Option<RegisterIndex> {
    if image.isa == vlk_base::target::Isa::Arm32 {
        float_registers(image, Convention::Aapcs32).first().copied()
    } else {
        super::float_result::float_return_slot(image)
    }
}

/// The precision of the float that `stmt` reads in the float register `register`: that of
/// an operation, or the width of a store.
pub(super) fn float_read(stmt: &Stmt, register: RegisterIndex) -> Option<Precision> {
    match &stmt.kind {
        StmtKind::Store { value, width, .. } if is_register(value, register) => match width {
            4 => Some(Precision::Single),
            8 => Some(Precision::Double),
            _ => None,
        },
        _ => stmt
            .operands()
            .into_iter()
            .find_map(|value| used_as(value, register)),
    }
}

fn is_register(value: &Expr, slot: RegisterIndex) -> bool {
    matches!(vlk_ir::ir::visit::low_word(value), Expr::Reg { index, .. } if *index == slot)
}

/// The precision of the operation in `value` that reads `slot`.
pub(super) fn used_as(value: &Expr, slot: RegisterIndex) -> Option<Precision> {
    // A single-precision instruction of PowerPC reads singles from registers that hold
    // them as doubles.
    let narrowed = |arg: &Expr| {
        matches!(arg, Expr::Apply {
            op: Operation::FloatConvert { from: Precision::Double, to: Precision::Single },
            args,
        } if args.iter().any(|arg| is_register(arg, slot)))
    };
    if let Expr::Apply { op, args } = value
        && let Some(precision) = op.argument_precision()
        && args
            .iter()
            .any(|arg| is_register(arg, slot) || precision == Precision::Single && narrowed(arg))
        && !matches!(op, Operation::FloatConvert { .. } if args.iter().any(narrowed))
    {
        return Some(precision);
    }
    vlk_ir::ir::visit::children(value)
        .into_iter()
        .find_map(|child| used_as(child, slot))
}

/// What the argument registers hold at a call through a pointer.
pub(super) struct AtPointerCall {
    /// How many of the leading ones are untouched since the function was entered, where the
    /// first is or holds the result of another call.
    pub(super) untouched: Option<usize>,
    /// How many come before the first that another call left changed on some path.
    pub(super) known: usize,
}

/// The calls through pointers in `ir`, but not those through the slots of imports, by
/// address.
pub(super) fn at_pointer_calls(image: &Image, ir: &FunctionIr) -> FxHashMap<u64, AtPointerCall> {
    let through_pointer = |stmt: &Stmt| {
        matches!(stmt.call(), Some(Call { through: Some(_), args: None, kind, .. })
            if *kind != CallKind::Syscall)
            && crate::lift::called(image, stmt).is_none()
    };
    let mut found = FxHashMap::default();
    if !ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(through_pointer)
    {
        return found;
    }
    let registers = ir.declaration.convention.arguments();
    let entries = Entries::of(image, &ir.code.blocks, registers, Places::One);
    for (index, block) in ir.code.blocks.iter().enumerate() {
        let Some(mut sources) = entries.sources(index) else {
            continue;
        };
        for stmt in &block.stmts {
            let only = |sources: &[Source], source| *sources == [source];
            if through_pointer(stmt)
                && let Some(at) = stmt.at
            {
                let first = sources
                    .first()
                    .filter(|first| only(first, Source::Entered) || given(first));
                let leading = |holds: &dyn Fn(&[Source]) -> bool| {
                    sources.iter().take_while(|sources| holds(sources)).count()
                };
                let call = AtPointerCall {
                    untouched: first.map(|_| leading(&|sources| only(sources, Source::Entered))),
                    known: leading(&|sources| !sources.contains(&Source::Lost)),
                };
                found.insert(at, call);
            }
            pass(image, registers, &mut sources, stmt, (0, 0));
        }
    }
    found
}

/// Tells of a place in `blocks` whether the last call before it may have been followed by a store
/// where the stack pointer is, as that of the first argument on the stack is.
fn stores_at_top(isa: Isa, blocks: &[Block]) -> impl Fn((usize, usize)) -> bool {
    let sp = vlk_arch::arch::stack_pointer(isa);
    let stmts = || blocks.iter().flat_map(|block| &block.stmts);
    let holds_sp = |expr: &Expr| matches!(expr, Expr::Reg { index, .. } if *index == sp);
    let copies: Registers = stmts()
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Assign { dest, value } if holds_sp(value) => Some(dest.index),
            _ => None,
        })
        .collect();
    let last = move |stmts: &[Stmt]| {
        stmts.iter().rev().find_map(|stmt| match &stmt.kind {
            StmtKind::Store {
                addr: Expr::Reg { index, .. },
                ..
            } if *index == sp || copies.contains(*index) => Some(true),
            _ => stmt.call().map(|_| false),
        })
    };
    let leaves_one = blocks.iter().any(|block| last(&block.stmts) == Some(true));
    move |(block, position)| last(&blocks[block].stmts[..position]).unwrap_or(leaves_one)
}

/// The calls to `targets` in a function's code, as it was lifted. `through` tells where
/// the calls through registers go, and `leaves` what a call does to the register that passes
/// the first float.
fn sites_of(
    image: &Image,
    blocks: &[Block],
    convention: Convention,
    targets: &dyn Fn(u64) -> bool,
    through: &FxHashMap<(usize, usize), u64>,
    leaves: &dyn Fn(&Stmt) -> FloatLeft,
    variadic: &dyn Fn() -> bool,
) -> Vec<Site> {
    let integers = convention.arguments();
    let registers: Vec<RegisterIndex> = integers
        .iter()
        .chain(float_registers(image, convention))
        .copied()
        .chain(convention.indirect_result())
        .collect();
    if blocks.is_empty() || registers.is_empty() {
        return Vec::new();
    }
    let entries = Entries::of(image, blocks, &registers, Places::Each);
    let integer_result = convention.results().first().copied();
    let float_result = (registers.iter())
        .position(|register| float_registers(image, convention).first() == Some(register));
    let frame = frame_registers(blocks, image.isa);
    let unread = LazyCell::new(|| unread::unread_lists(image.isa, convention, blocks));
    let doubles = crate::analysis::word_calls::doubles_in_registers(image, convention, blocks);
    // Where floats have registers of their own, they may be what is on the stack.
    let floats_apart = !float_registers(image, convention).is_empty();
    let at_top = LazyCell::new(|| stores_at_top(image.isa, blocks));
    let on_stack = LazyCell::new(|| {
        if convention.stack_arguments().is_none() || convention.go_registers() {
            return FxHashSet::default();
        }
        super::call_arguments::pass_on_stack(
            image.isa,
            image.abi(convention).big_endian,
            convention,
            &landing_pads(image, blocks),
            blocks,
        )
    });
    // The registers and the upper halves of those that are the lower one of a vector.
    let halved = |register: RegisterIndex| {
        vector_half(image.isa, register) == Some(false)
            && vector_half(image.isa, register + 1) == Some(true)
    };
    let upper = registers.iter().filter(|register| halved(**register));
    let watched: Registers = (registers.iter().copied())
        .chain(upper.map(|register| register + 1))
        .collect();
    let mut kept: FxHashSet<(usize, usize)> = FxHashSet::default();
    let mut locals: FxHashSet<(usize, usize)> = FxHashSet::default();
    // The writes that set an argument register to what another one holds, by that of it.
    let mut copies: FxHashMap<(usize, usize), Vec<(usize, usize)>> = FxHashMap::default();
    let mut readers: FxHashMap<(usize, usize), Reader> = FxHashMap::default();
    // Where the code computes with what a write leaves, and where it reaches memory by it.
    let mut computed: FxHashMap<(usize, usize), Vec<(usize, usize)>> = FxHashMap::default();
    let mut addressed: FxHashMap<(usize, usize), Vec<(usize, usize)>> = FxHashMap::default();
    let mut spent: FxHashMap<(usize, usize), Vec<(usize, usize)>> = FxHashMap::default();
    // Where it so uses, copies or keeps in its frame an integer register as the function was
    // entered.
    let mut entry_computed: Vec<(usize, (usize, usize))> = Vec::new();
    let mut entry_elsewhere: Vec<(usize, (usize, usize))> = Vec::new();
    let mut stored: Vec<(usize, (usize, usize))> = Vec::new();
    // The writes whose value the function may return.
    let mut results: FxHashSet<(usize, usize)> = FxHashSet::default();
    let mut calls = Vec::new();
    // Further arguments, which the function has no name for and takes from its list.
    let unnamed =
        crate::passes::register_saves::first_listed(image.isa, convention, blocks, || {
            landing_pads(image, blocks)
        });
    let mut floats_given = given::Floats::default();
    let mut read = Vec::new();
    let mut sources = Sources::new();
    for block in 0..blocks.len() {
        // Code nothing is seen to reach shows nothing.
        if !entries.enter(block, &mut sources) {
            continue;
        }
        // A function jumped to as the last call may have its code lifted in place.
        if block != 0 && targets(blocks[block].start) {
            let at = (block, usize::MAX);
            let start = blocks[block].start;
            calls.push((start, None, CallKind::Tail, at, sources.clone()));
        }
        // The last call, while the integer result register holds what it returned.
        let mut returned = None;
        for (position, stmt) in blocks[block].stmts.iter().enumerate() {
            let call = matches!(&stmt.kind, StmtKind::Call(_));
            if let (Some(call), Some(integer)) = (returned, integer_result) {
                if given::reads_itself(stmt, integer) {
                    match &stmt.kind {
                        StmtKind::Assign { dest, value, .. }
                            if integers.contains(&dest.index) && is_register(value, integer) =>
                        {
                            let moves = floats_given.moved.entry(call).or_default();
                            moves.push(((block, position), dest.index));
                        }
                        _ => {
                            floats_given.integer_read.insert(call);
                        }
                    }
                }
                if vlk_ir::ir::visit::statement_writes_register(stmt, integer) {
                    returned = None;
                }
            }
            if call {
                returned = Some((block, position));
                if let Some(float) = float_result {
                    let before = sources[float].clone();
                    floats_given.before.insert((block, position), before);
                }
            }
            read.clear();
            vlk_ir::ir::visit::for_each_read(stmt, |register| read.push(register));
            // Only these may read registers they do not name.
            let unnamed = matches!(
                &stmt.kind,
                StmtKind::Call(_)
                    | StmtKind::Ret { .. }
                    | StmtKind::BrIndirect { .. }
                    | StmtKind::Unsupported { .. }
            );
            let reads = unnamed || read.iter().any(|register| watched.contains(*register));
            for (register, sources) in registers.iter().zip(&sources).filter(|_| reads) {
                if !may_read(stmt, *register, &read, convention) {
                    // What takes the upper half of a vector is not the call.
                    if !call
                        && read.contains(&(*register + 1))
                        && halved(*register)
                        && !stores_to_frame(stmt, *register + 1, &frame)
                    {
                        let before = sources.iter().filter_map(|source| match source {
                            Source::Write(at, write) if blocks[*at].stmts[*write].at != stmt.at => {
                                Some((*at, *write))
                            }
                            _ => None,
                        });
                        // A lane goes where the register does that it is put into.
                        let made = match &stmt.kind {
                            StmtKind::Assign { dest, .. } => dest.index,
                            _ => RegisterIndex::MAX,
                        };
                        let low = match vector_half(image.isa, made) {
                            Some(true) => made - 1,
                            _ => made,
                        };
                        let stmts = &blocks[block].stmts;
                        let into = stmts.iter().rposition(|other| {
                            other.at == stmt.at
                                && matches!(&other.kind, StmtKind::Assign { dest, .. } if dest.index == low)
                        });
                        for write in before {
                            if !registers.contains(&low) {
                                readers.insert(write, Reader::Other);
                            } else if low != *register
                                && let Some(into) = into
                            {
                                copies.entry(write).or_default().push((block, into));
                            }
                        }
                    }
                    continue;
                }
                if matches!(&stmt.kind, StmtKind::Ret { .. }) {
                    results.extend(sources.iter().filter_map(|source| match source {
                        Source::Write(at, write) => Some((*at, *write)),
                        _ => None,
                    }));
                }
                let reader = if call {
                    Reader::Call(block, position)
                } else {
                    Reader::Other
                };
                if stores_to_frame(stmt, *register, &frame) {
                    if *sources == [Source::Entered]
                        && let Some(argument) = integers.iter().position(|each| each == register)
                    {
                        stored.push((argument, (block, position)));
                    }
                    // A list whose variable nothing reads is there for the call, as an argument.
                    // Without a declaration, the variable may be an argument itself.
                    let address = |source: &Source| {
                        matches!(source, Source::Write(at, write)
                            if matches!(&blocks[*at].stmts[*write].kind,
                                StmtKind::Assign { value, .. } if based_on(value, &frame)))
                    };
                    if integers.contains(register)
                        && sources.iter().all(address)
                        && variadic()
                        && unread.contains(&(block, position))
                    {
                        continue;
                    }
                    kept.extend(sources.iter().filter_map(|source| match source {
                        Source::Write(at, write) => Some((*at, *write)),
                        _ => None,
                    }));
                    continue;
                }
                let used = match &stmt.kind {
                    _ if only_addressed(stmt, *register) => Some(&mut addressed),
                    StmtKind::Assign { value, .. }
                        if !matches!(vlk_ir::ir::visit::low_word(value), Expr::Reg { .. }) =>
                    {
                        Some(&mut computed)
                    }
                    _ => None,
                };
                if *sources == [Source::Entered]
                    && let Some(argument) = integers.iter().position(|each| each == register)
                {
                    match &stmt.kind {
                        _ if only_addressed(stmt, *register) => {}
                        StmtKind::Assign { dest, value }
                            if matches!(vlk_ir::ir::visit::low_word(value), Expr::Reg { .. }) =>
                        {
                            let mut after = blocks[block].stmts[position + 1..].iter();
                            let next = after.find(|stmt| {
                                given::reads_itself(stmt, dest.index)
                                    || vlk_ir::ir::visit::statement_writes_register(
                                        stmt, dest.index,
                                    )
                            });
                            if integers.contains(&dest.index) {
                                entry_elsewhere.push((argument, (block, position)));
                            } else if next
                                .is_some_and(|stmt| stores_to_frame(stmt, dest.index, &frame))
                            {
                                stored.push((argument, (block, position)));
                            }
                        }
                        StmtKind::Assign { .. } => {
                            entry_computed.push((argument, (block, position)));
                        }
                        _ => {}
                    }
                }
                let spent =
                    counts::spends(&blocks[block].stmts, position, *register).then_some(&mut spent);
                for used in used.into_iter().chain(spent) {
                    for source in sources {
                        if let Source::Write(at, write) = source {
                            used.entry((*at, *write))
                                .or_default()
                                .push((block, position));
                        }
                    }
                }
                // The access could name the local by the stack pointer itself, and a load from
                // any other address needs a register as well.
                let loads = !matches!(&stmt.kind, StmtKind::Store { .. });
                let part = stmt
                    .operands()
                    .into_iter()
                    .flat_map(vlk_ir::ir::visit::loads)
                    .any(|(addr, _)| crate::lift::first_part(addr) == Some(*register));
                if only_addressed(stmt, *register)
                    && sources.iter().all(|source| {
                        matches!(source, Source::Write(at, write)
                            if matches!(&blocks[*at].stmts[*write].kind, StmtKind::Assign { value, .. }
                                if based_on(value, &frame)
                                    || loads && !(part && matches!(value, Expr::Const(..)))))
                    })
                {
                    locals.extend(sources.iter().filter_map(|source| match source {
                        Source::Write(at, write) => Some((*at, *write)),
                        _ => None,
                    }));
                    continue;
                }
                // Between registers of one kind: a float may be made in an integer register.
                let copied = matches!(&stmt.kind, StmtKind::Assign { dest, value, .. }
                    if dest.index != *register
                        && registers.contains(&dest.index)
                        && integers.contains(&dest.index) == integers.contains(register)
                        && matches!(vlk_ir::ir::visit::low_word(value), Expr::Reg { .. }));
                for source in sources {
                    if let Source::Write(at, write) = source {
                        if copied {
                            let of = copies.entry((*at, *write)).or_default();
                            of.push((block, position));
                            continue;
                        }
                        readers
                            .entry((*at, *write))
                            .and_modify(|known| {
                                *known = match (*known, reader) {
                                    (known, reader) if known == reader => known,
                                    (Reader::Other, _) | (_, Reader::Other) => Reader::Other,
                                    _ => Reader::Calls,
                                };
                            })
                            .or_insert(reader);
                    }
                }
            }
            if let Some(Call {
                args: None, kind, ..
            }) = stmt.call()
                && let Some(target) = crate::lift::called(image, stmt)
                    .or_else(|| through.get(&(block, position)).copied())
                    .filter(|target| targets(*target))
            {
                calls.push((target, stmt.at, *kind, (block, position), sources.clone()));
            }
            pass(image, &registers, &mut sources, stmt, (block, position));
        }
    }
    let places = calls.iter().map(|(_, _, _, at, _)| *at);
    let entered = LazyCell::new(|| counts::entered_from(blocks));
    let mut ways = counts::Ways::default();
    let counting = counts::counting_vectors(image, convention, blocks, places);
    calls
        .into_iter()
        .zip(counting)
        .map(
            |((target, origin, kind, at, mut sources), counts_vectors)| {
                let further = &mut sources[unnamed..integers.len()];
                // One it takes from the list may still be in the first of them.
                if further
                    .first()
                    .is_some_and(|first| *first != [Source::Entered])
                {
                    for sources in further {
                        if *sources == [Source::Entered] {
                            *sources = vec![Source::Lost];
                        }
                    }
                }
                if let Some(float) = float_result {
                    let passes = |write: (usize, usize), register| {
                        let place = registers.iter().position(|each| *each == register);
                        let written = Source::Write(write.0, write.1);
                        readers.get(&write) == Some(&Reader::Call(at.0, at.1))
                            && place.is_some_and(|place| sources[place] == [written])
                    };
                    sources[float] =
                        floats_given.settled(&sources[float], blocks, convention, leaves, &passes);
                }
                let mut before =
                    |used: &(usize, usize)| *used < at && ways.lead(&entered, *used, at);
                let mut of_entry = |uses: &[(usize, (usize, usize))]| {
                    let uses = uses.iter().filter(|(_, used)| before(used));
                    uses.fold(0u16, |all, (argument, _)| all | 1 << argument)
                };
                let mut values = counts::Values {
                    stored: of_entry(&stored),
                    ..Default::default()
                };
                let (entry_computed, entry_elsewhere) =
                    (of_entry(&entry_computed), of_entry(&entry_elsewhere));
                for (position, sources) in sources.iter().take(integers.len()).enumerate() {
                    let writes = || {
                        sources.iter().map(|source| match source {
                            Source::Write(block, position) => Some((*block, *position)),
                            _ => None,
                        })
                    };
                    let mut used = |uses: &FxHashMap<(usize, usize), Vec<(usize, usize)>>| {
                        let uses = writes().flatten().filter_map(|write| uses.get(&write));
                        uses.flatten().any(&mut before)
                    };
                    let all = !sources.is_empty() && writes().all(|write| write.is_some());
                    values.written |= u16::from(all) << position;
                    let passed = all
                        && writes().flatten().all(|write| {
                            matches!(readers.get(&write), Some(Reader::Call(..) | Reader::Calls))
                                && !kept.contains(&write)
                                && passes_a_value(blocks, write, at, kind, convention)
                        });
                    values.passed |= u16::from(passed) << position;
                    let lost =
                        sources.contains(&Source::Lost) && writes().flatten().next().is_some();
                    values.lost_on_some |= u16::from(lost) << position;
                    values.computed |= u16::from(used(&computed)) << position;
                    let elsewhere = used(&copies) || used(&addressed);
                    values.elsewhere |= u16::from(elsewhere) << position;
                    values.spent |= u16::from(used(&spent)) << position;
                    let popped = writes().flatten().any(|(block, write)| {
                        super::call_arguments::stacked::drops(
                            image.isa,
                            &blocks[block].stmts,
                            write,
                        )
                    });
                    values.popped |= u16::from(popped) << position;
                    if *sources == [Source::Entered] {
                        values.computed |= entry_computed & 1 << position;
                        values.elsewhere |= entry_elsewhere & 1 << position;
                    }
                }
                let mut shown: Vec<Register> = sources
                    .iter()
                    .enumerate()
                    .map(|(position, sources)| {
                        if sources.contains(&Source::Lost) {
                            return Register::Lost;
                        }
                        if *sources == [Source::Entered] {
                            return Register::Entered;
                        }
                        if given(sources) {
                            return Register::Given;
                        }
                        let writes: Vec<(usize, usize)> = sources
                            .iter()
                            .filter_map(|source| match source {
                                Source::Write(block, position) => Some((*block, *position)),
                                _ => None,
                            })
                            .collect();
                        let read_here = |write: &(usize, usize)| {
                            readers.get(write) == Some(&Reader::Call(at.0, at.1))
                        };
                        // A lane of a vector is read of a copy whose lowest one is not.
                        let unread = |write: &(usize, usize)| !readers.contains_key(write);
                        let alone = |write: &(usize, usize)| {
                            read_here(write)
                                && copies
                                    .get(write)
                                    .into_iter()
                                    .flatten()
                                    .all(|copy| read_here(copy) || unread(copy))
                                && passes_a_value(blocks, *write, at, kind, convention)
                        };
                        let otherwise = |write: &(usize, usize)| {
                            kept.contains(write)
                                || locals.contains(write)
                                || copies.contains_key(write)
                        };
                        if writes.len() != sources.len() || !writes.iter().all(alone) {
                            if position < integers.len()
                                && (writes.iter()).any(|write| alone(write) && !otherwise(write))
                            {
                                values.set_on_some |= 1 << position;
                            }
                            Register::Held
                        } else if writes.iter().any(|write| kept.contains(write)) {
                            if writes
                                .iter()
                                .all(|write| moves_vector(blocks, *write, image.isa, &frame))
                            {
                                Register::Lost
                            } else {
                                Register::Kept
                            }
                        } else if writes
                            .iter()
                            .any(|write| locals.contains(write) || copies.contains_key(write))
                        {
                            Register::Shared
                        } else {
                            Register::Set
                        }
                    })
                    .collect();
                let returned = |position: usize| {
                    sources[position].iter().any(|source| {
                        matches!(source, Source::Write(block, position)
                            if results.contains(&(*block, *position)))
                    })
                };
                for (position, register) in integers.iter().enumerate() {
                    if values.written >> position & 1 != 0
                        && shown[position] != Register::Set
                        && (position == 0 && returned(0)
                            || counts::tested(blocks, &entered, *register, at))
                    {
                        values.drop(position);
                    }
                }
                // What is left of a double when its other word is overwritten passes nothing.
                for words in &doubles {
                    let places = words.map(|word| registers.iter().position(|each| *each == word));
                    if let [Some(one), Some(other)] = places
                        && (shown[one] == Register::Entered) != (shown[other] == Register::Entered)
                    {
                        let left = if shown[one] == Register::Entered {
                            one
                        } else {
                            other
                        };
                        shown[left] = Register::Lost;
                    }
                }
                let mut doubles = blocks.get(at.0).map_or_else(Default::default, |block| {
                    let called = |position| through.get(&(at.0, position)).copied();
                    pairs::Doubles::of(image, &block.stmts, at.1, convention, &called)
                });
                // An instruction that moves a double to two registers writes each beside the other.
                for word in (0..16).filter(|word| doubles.moved >> word & 1 != 0) {
                    let alone = |sources: &Vec<Source>| {
                        sources.iter().all(|source| {
                            matches!(source, Source::Write(block, position)
                            if readers.get(&(*block, *position)) == Some(&Reader::Call(at.0, at.1)))
                        })
                    };
                    if sources[word..word + 2].iter().all(alone) {
                        shown[word..word + 2].fill(Register::Set);
                    }
                }
                if convention.splits_wide_arguments() && !convention.apcs(image.float_abi) {
                    doubles.pass_over(&mut shown[..integers.len()], values.lost_on_some);
                }
                if let Some(block) = blocks.get(at.0) {
                    let (words, floats) = shown.split_at_mut(integers.len());
                    name_copied_floats(&block.stmts, at.1, convention, words, floats);
                }
                // What is another register's too, as the address the function was given itself,
                // may be in further use. That of a local may be kept, as a pointer to it is.
                let base = |source: &Source| match source {
                    Source::Write(block, position) => match &blocks[*block].stmts[*position].kind {
                        StmtKind::Assign { value, .. } => result_address::base(value),
                        _ => None,
                    },
                    _ => None,
                };
                let copied = |source: &Source| *source == Source::Entered || base(source).is_some();
                let local =
                    |source: &Source| base(source).is_some_and(|from| frame.contains(&from));
                let result_address = (convention.indirect_result())
                    .and_then(|_| Some((shown.pop()?, sources.last()?)))
                    .map(|(state, sources)| match state {
                        Register::Kept if sources.iter().all(local) => Register::Shared,
                        Register::Held if sources.iter().all(copied) => Register::Kept,
                        _ => state,
                    });
                let floats = shown.split_off(integers.len());
                let further = convention.further_on_stack()
                    && shown.iter().any(|state| *state != Register::Set)
                    && undeclared(image, target)
                    && at_top(at)
                    && on_stack.contains(&at);
                Site {
                    target,
                    at: origin,
                    integers: shown,
                    floats,
                    result_address,
                    full: !floats_apart && unnamed == integers.len() && on_stack.contains(&at),
                    further,
                    unused: 0,
                    values,
                    counts_vectors,
                    tail: kind == CallKind::Tail,
                    aligned: convention.splits_wide_arguments(),
                    doubles,
                }
            },
        )
        .collect()
}

/// Takes the integer registers that hold a copy of a float from the arguments a call shows in
/// `integers` and `floats`: Win64 and the PowerPC ELF v2 ABI pass a float that no prototype
/// names in both, Win64 in those of one position. The other takes the floating-point registers
/// in order, so the copy shows which arguments before it are integers.
fn name_copied_floats(
    stmts: &[Stmt],
    call: usize,
    convention: Convention,
    integers: &mut [Register],
    floats: &mut [Register],
) {
    let Some(before) = stmts.get(..call) else {
        return;
    };
    if !matches!(convention, Convention::Win64 | Convention::Elfv2) {
        return;
    }
    let (mut taken, mut next) = (0, 0);
    for position in 0..integers.len() {
        let place = if convention == Convention::Elfv2 {
            taken
        } else {
            position
        };
        let (Some(float), Some(state)) = (
            convention.float_arguments().get(place),
            floats.get_mut(place),
        ) else {
            break;
        };
        let register = convention.arguments()[position];
        if integers[position] == Register::Set && holds_copy(before, register, *float) {
            if convention == Convention::Elfv2 {
                for integer in &mut integers[next..position] {
                    if *integer != Register::Lost {
                        *integer = Register::Set;
                    }
                }
            }
            integers[position] = Register::Held;
            *state = Register::Set;
            taken += 1;
            next = position + 1;
        }
    }
}

/// Whether `register` holds the whole of what `float` does after `stmts`.
fn holds_copy(stmts: &[Stmt], register: RegisterIndex, float: RegisterIndex) -> bool {
    let writes =
        |register| move |stmt: &Stmt| vlk_ir::ir::visit::statement_writes_register(stmt, register);
    let Some(at) = stmts.iter().rposition(writes(register)) else {
        return false;
    };
    matches!(&stmts[at].kind, StmtKind::Assign {
        value: Expr::Reg { index, width: 64 }, ..
    } if *index == float)
        && !stmts[at..].iter().any(writes(float))
}

/// The landing pads among `blocks`, with the code that unwinds to each.
fn landing_pads(image: &Image, blocks: &[Block]) -> Vec<(u64, Vec<(u64, u64)>)> {
    blocks
        .iter()
        .filter_map(|block| Some((block.start, image.landing_pads.get(&block.start)?.clone())))
        .collect()
}

/// The stack pointer, and the frame pointer where the function sets it from
/// the stack pointer as it starts.
pub(super) fn frame_registers(blocks: &[Block], isa: Isa) -> Vec<RegisterIndex> {
    let sp = vlk_arch::arch::stack_pointer(isa);
    let fp = vlk_arch::arch::frame_pointer(isa);
    let framed = blocks[0].stmts.iter().any(|stmt| {
        matches!(&stmt.kind, StmtKind::Assign { dest, value, .. }
            if dest.index == fp && based_on(value, &[sp]))
    });
    if framed { vec![sp, fp] } else { vec![sp] }
}

/// Whether `expr` is one of `registers`, or a constant from it.
fn based_on(expr: &Expr, registers: &[RegisterIndex]) -> bool {
    match expr {
        Expr::Reg { index, .. } => registers.contains(index),
        Expr::Bin {
            op: BinOp::Add | BinOp::Sub,
            lhs,
            rhs,
            ..
        } => matches!(rhs.as_ref(), Expr::Const(..)) && based_on(lhs, registers),
        _ => false,
    }
}

pub(super) fn stores_to_frame(
    stmt: &Stmt,
    register: RegisterIndex,
    frame: &[RegisterIndex],
) -> bool {
    let StmtKind::Store { addr, value, .. } = &stmt.kind else {
        return false;
    };
    // A narrow store takes the low bits of the register.
    let stored = match value {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(..)) => lhs,
        _ => value,
    };
    matches!(stored, Expr::Reg { index, .. } if *index == register) && based_on(addr, frame)
}

/// Whether `stmt` reads `register` only as the place of what it loads or stores.
fn only_addressed(stmt: &Stmt, register: RegisterIndex) -> bool {
    fn elsewhere(expr: &Expr, register: RegisterIndex) -> bool {
        match expr {
            Expr::Reg { index, .. } => *index == register,
            Expr::Load { addr, .. } if based_on(addr, &[register]) => false,
            _ => vlk_ir::ir::visit::children(expr)
                .into_iter()
                .any(|child| elsewhere(child, register)),
        }
    }
    match &stmt.kind {
        StmtKind::Store { addr, value, .. } => {
            (based_on(addr, &[register]) || !elsewhere(addr, register))
                && !elsewhere(value, register)
        }
        StmtKind::Assign { value, .. } => !elsewhere(value, register),
        _ => false,
    }
}

/// Whether `stmt`, which reads the registers in `read`, may read `register`.
fn may_read(
    stmt: &Stmt,
    register: RegisterIndex,
    read: &[RegisterIndex],
    convention: Convention,
) -> bool {
    match &stmt.kind {
        // Where it goes is not known, nor what the code there reads.
        StmtKind::BrIndirect { .. } => true,
        StmtKind::Unsupported { .. } => {
            vlk_ir::ir::visit::unsupported_reads(stmt, register) == Some(true)
        }
        // The IR lists no floating-point register among those an ARM call reads.
        StmtKind::Call(call)
            if call.args.is_none()
                && convention.platform() == Convention::Aapcs32
                && register >= vlk_arch::arch::arm32::D0 =>
        {
            true
        }
        StmtKind::Ret { .. } if convention.results().contains(&register) => true,
        _ => read.contains(&register),
    }
}

fn pass(
    image: &Image,
    registers: &[RegisterIndex],
    sources: &mut Sources,
    stmt: &Stmt,
    at: (usize, usize),
) {
    for_each_source(image, registers, stmt, at, |register, source| {
        sources[register].clear();
        sources[register].push(source);
    });
}

/// Gives `see` each of `registers`, by its index there, that `stmt`, the statement at `at`,
/// may leave changed, with where its value then comes from.
fn for_each_source(
    image: &Image,
    registers: &[RegisterIndex],
    stmt: &Stmt,
    at: (usize, usize),
    mut see: impl FnMut(usize, Source),
) {
    let call = match &stmt.kind {
        StmtKind::Call(call) => call,
        StmtKind::Unsupported { .. } => {
            for (index, register) in registers.iter().enumerate() {
                if vlk_ir::ir::visit::statement_writes_register(stmt, *register) {
                    see(index, Source::Lost);
                }
            }
            return;
        }
        _ => {
            vlk_ir::ir::visit::for_each_write(stmt, |written| {
                for (index, _) in
                    (registers.iter().enumerate()).filter(|(_, register)| **register == written)
                {
                    see(index, Source::Write(at.0, at.1));
                }
            });
            return;
        }
    };
    let convention = call.convention;
    let nothing = vlk_prototypes::prototypes::called(image, stmt)
        .is_some_and(|prototype| prototype.ret == CType::Void);
    // A second result register is seldom one, but where a result of 64 bits takes two.
    let results = convention.results();
    let words = 1 + usize::from(convention.splits_wide_arguments());
    let results = &results[..words.min(results.len())];
    let clobbered = convention.clobbered_by(call.clobbers);
    for (index, register) in registers.iter().enumerate() {
        let result = !nothing
            && call.kind != CallKind::Syscall
            && (results.contains(register)
                || convention.float_arguments().first() == Some(register))
            && call
                .outputs
                .iter()
                .any(|output| output.register == *register)
            || convention.platform() == Convention::Aapcs32
                && *register == vlk_arch::arch::arm32::D0;
        if result {
            see(index, Source::Given(Some(at)));
        } else if clobbered.contains(*register) {
            see(index, Source::Lost);
        }
    }
}

/// Whether `register`, which holds `value`, holds where `call` goes, so that it is no
/// argument: lifting names the slot of an import in both. What `value` reads may have
/// `changed` since.
fn is_target(register: RegisterIndex, value: &Expr, changed: bool, call: &Call) -> bool {
    use vlk_ir::ir::visit::untruncated;
    match (&call.through, call.target) {
        (Some(through), _) => {
            let through = untruncated(through);
            matches!(through, Expr::Reg { index, .. } if *index == register)
                || !changed && untruncated(value) == through
        }
        (None, Some(target)) => *value == Expr::number(target),
        (None, None) => false,
    }
}

/// Whether the write is of the low half of a vector whose high half is made there too and
/// stored to the frame: a float leaves no value in that.
fn moves_vector(
    blocks: &[Block],
    (block, position): (usize, usize),
    isa: Isa,
    frame: &[RegisterIndex],
) -> bool {
    let stmts = &blocks[block].stmts;
    let StmtKind::Assign { dest, .. } = &stmts[position].kind else {
        return false;
    };
    let Some(high) = vlk_arch::arch::high_half(isa, dest.index) else {
        return false;
    };
    let made = |stmt: &Stmt| match &stmt.kind {
        StmtKind::Assign { dest, value } if dest.index == high => Some(match value {
            Expr::Const(..) => false,
            // A copy of the whole register, which may hold a float.
            Expr::Reg { index, .. } => vlk_arch::arch::vector_half(isa, *index).is_none(),
            _ => true,
        }),
        _ => None,
    };
    let at = stmts[position].at;
    let first = stmts[..position]
        .iter()
        .rposition(|stmt| at.is_none() || stmt.at != at)
        .map_or(0, |before| before + 1);
    let mut whole = false;
    for stmt in &stmts[first..] {
        if whole && stores_to_frame(stmt, high, frame) {
            return true;
        }
        whole = made(stmt).unwrap_or(whole);
    }
    false
}

/// Whether the write has no other purpose than to pass its value to `call`: the value is
/// not where the call goes, and the instruction does nothing else, and does not restore
/// or clear the register on the way out of the function.
fn passes_a_value(
    blocks: &[Block],
    (block, position): (usize, usize),
    call: (usize, usize),
    kind: CallKind,
    convention: Convention,
) -> bool {
    let stmts = &blocks[block].stmts;
    let Stmt {
        at,
        kind: StmtKind::Assign { value, dest },
    } = &stmts[position]
    else {
        return false;
    };
    let called = blocks[call.0].stmts.get(call.1);
    let changed = || {
        let after = stmts[position + 1..].iter().zip(position + 1..);
        let before_call = |at: usize| block != call.0 || at != call.1;
        after
            .take_while(|(_, at)| before_call(*at))
            .any(|(stmt, _)| {
                let written = vlk_ir::ir::visit::statement_writes(stmt);
                let mut written = written.into_iter();
                written.any(|register| vlk_ir::ir::visit::reads_register(value, register))
            })
    };
    if let Some(Stmt {
        kind: StmtKind::Call(call),
        ..
    }) = called
        && is_target(dest.index, value, changed(), call)
    {
        return false;
    }
    // An instruction that writes a float clears the rest of its vector register.
    let upper_half = |low: RegisterIndex, register: RegisterIndex| {
        convention.float_arguments().contains(&low)
            && match convention {
                Convention::Aapcs64
                | Convention::AppleArm64
                | Convention::WindowsArm64
                | Convention::SysV
                | Convention::Win64 => register == low + 1,
                Convention::PowerPc | Convention::Elfv2 => {
                    let number = low - vlk_arch::arch::powerpc::F0;
                    register == vlk_arch::arch::powerpc::doublewords(number as u8).1
                }
                _ => false,
            }
    };
    // One that loads a pair sets two arguments.
    let files = [convention.arguments(), convention.float_arguments()];
    let file = files.into_iter().find(|file| file.contains(&dest.index));
    let argument = |register: RegisterIndex| {
        register >= vlk_ir::ir::TEMP_BASE
            || register == dest.index
            || upper_half(dest.index, register)
            || file
                .into_iter()
                .flatten()
                .any(|argument| register == *argument || upper_half(*argument, register))
    };
    // One may move the address it loads from, too.
    let steps = |stmt: &Stmt| {
        matches!(&stmt.kind, StmtKind::Assign { dest, value: Expr::Bin { lhs, .. } }
            if convention.arguments().contains(&dest.index) && is_register(lhs, dest.index))
    };
    // An instruction in the delay slot of the call has the address of the call.
    let delayed = stmts
        .iter()
        .any(|stmt| matches!(&stmt.kind, StmtKind::Call(_)) && stmt.at == *at);
    let alone = at.is_some()
        && (delayed
            || !stmts.iter().enumerate().any(|(other, stmt)| {
                other != position
                    && stmt.at == *at
                    && (matches!(&stmt.kind, StmtKind::Store { .. })
                        || steps(stmt)
                        || steps(&stmts[position])
                        || vlk_ir::ir::visit::statement_writes(stmt)
                            .iter()
                            .any(|register| !argument(register)))
            }));
    let leaving = kind == CallKind::Tail
        && match value {
            // Nothing is set up after what is cleared.
            Expr::Const(0, _) => {
                // One in a loop may come after the call, or go on to the block that is the call.
                let end = if call.0 == block && call.1 > position {
                    call.1.min(stmts.len())
                } else {
                    stmts.len()
                };
                stmts[position + 1..end].iter().all(|stmt| {
                    matches!(&stmt.kind, StmtKind::Assign { value, .. }
                        if matches!(value, Expr::Const(0, _)))
                })
            }
            Expr::Load { addr, .. } => {
                let mut read = FxHashSet::default();
                vlk_ir::ir::visit::collect_reads(addr, &mut read);
                convention
                    .fixed()
                    .iter()
                    .any(|register| read.contains(register))
            }
            _ => false,
        };
    alone && !leaving
}

#[cfg(test)]
mod tests;
