//! The parameters the mangled name of an import declares. The C++ scheme encodes their
//! types, while a name with a qualifier may be of a member, which takes its object before
//! them, and none tells of a structure returned through a pointer.

use std::ops::RangeInclusive;
use vlk_arch::arch::RegisterIndex;

use rustc_hash::FxHashSet;
use vlk_loader::loader::Image;
use vlk_program::program::{Arguments, Undecided};
use vlk_types::types::{
    AbiLocation, CType, Convention, Passing, Precision, split_parameters, without_generics,
};

use super::{Register, Site, at_positions, count, count_floats, float_registers, leading, least};

pub(super) struct Named {
    params: Vec<CType>,
    variadic: bool,
    /// How many pointers the function may take before them.
    before: RangeInclusive<usize>,
}

/// The registers some arguments take, by their positions among those of their kind.
struct Taken {
    integers: Vec<usize>,
    floats: Vec<usize>,
}

/// What a name and the calls of its function tell together.
pub(super) struct Settled {
    pub arguments: Arguments,
    /// How many more integer registers the function may read, where the name bounds them.
    further: Option<usize>,
}

impl Named {
    pub(super) fn of(image: &Image, addr: u64, convention: Convention) -> Option<Self> {
        let name = match image.functions.get(&addr) {
            Some(function) => function.name.as_deref()?,
            None => image.imports.get(&addr)?.as_str(),
        };
        let name = vlk_loader::loader::demangle_name(name);
        // Another language's scheme shows the result after the list.
        if name.contains(" -> ") {
            return None;
        }
        let (function, list) = split_parameters(&name)?;
        let word = vlk_arch::arch::pointer_bytes(image.isa);
        let long = if convention == Convention::Win64 {
            4
        } else {
            word
        };
        let mut params = Vec::new();
        let mut variadic = false;
        for text in split_list(list) {
            match text {
                "" | "void" => {}
                "..." => variadic = true,
                text => params.push(scalar(text, long)?),
            }
        }
        // Where a word is 32 bits, a float takes one or two of either kind of register.
        if params.iter().any(|ty| ty.is_sse_float()) && (word == 4 || variadic) {
            return None;
        }
        let objects = objects(function, name.ends_with(" const"));
        let results = usize::from(!matches!(
            convention,
            Convention::Aapcs64 | Convention::AppleArm64 | Convention::WindowsArm64
        ));
        Some(Self {
            params,
            variadic,
            before: *objects.start()..=objects.end() + results,
        })
    }

    /// The precision of each parameter that is a float.
    pub(super) fn precisions(&self) -> Vec<Precision> {
        self.params.iter().filter_map(CType::precision).collect()
    }

    /// The registers its parameters take, for each number of pointers before them that the
    /// function, whose code reads the parameters in `read`, may take.
    pub(super) fn registers(
        &self,
        image: &Image,
        convention: Convention,
        read: impl Fn(&FxHashSet<RegisterIndex>) -> bool,
    ) -> Vec<FxHashSet<RegisterIndex>> {
        let floats = float_registers(image, convention);
        self.before
            .clone()
            .filter_map(|before| {
                let taken = self.taken(image, convention, before)?;
                let integers = taken.integers.iter().map(|at| convention.arguments()[*at]);
                Some(
                    integers
                        .chain(taken.floats.iter().map(|at| floats[*at]))
                        .collect(),
                )
            })
            .filter(read)
            .collect()
    }

    /// The registers its parameters take, and those they may take, as far as it and `read`
    /// tell.
    pub(super) fn parameters(
        &self,
        image: &Image,
        convention: Convention,
        read: &FxHashSet<RegisterIndex>,
    ) -> Option<[FxHashSet<RegisterIndex>; 2]> {
        let mut found = self
            .registers(image, convention, |taken| {
                self.variadic || read.is_subset(taken)
            })
            .into_iter();
        let first = found.next()?;
        let [mut taken, mut possible] = [first.clone(), first];
        for registers in found {
            taken.retain(|register| registers.contains(register));
            possible.extend(registers);
        }
        if self.variadic {
            possible.extend(super::argument_registers(image, convention));
        }
        Some([taken, possible])
    }

    fn with(&self, before: usize) -> Vec<CType> {
        std::iter::repeat_n(CType::pointer_to(CType::Void), before)
            .chain(self.params.iter().cloned())
            .collect()
    }

    fn taken(&self, image: &Image, convention: Convention, before: usize) -> Option<Taken> {
        let places = crate::conventions::words::scalar_places(
            image.isa,
            image.abi(convention),
            &self.with(before),
            None,
        )?;
        let registers: Vec<RegisterIndex> = places
            .arguments
            .iter()
            .filter_map(|value| match &value.passing {
                Passing::Direct(pieces) => Some(pieces),
                Passing::Indirect { .. } => None,
            })
            .flatten()
            .filter_map(|piece| match piece.location {
                AbiLocation::Register(register) => Some(register),
                AbiLocation::Stack(_) => None,
            })
            .collect();
        let among = |kind: &[RegisterIndex]| {
            registers
                .iter()
                .filter_map(|register| kind.iter().position(|known| known == register))
                .collect()
        };
        Some(Taken {
            integers: among(convention.arguments()),
            floats: among(float_registers(image, convention)),
        })
    }

    /// The fewest arguments the name allows that pass all the calls at `sites` set, in
    /// registers none of them leaves changed.
    pub(super) fn settle(
        &self,
        image: &Image,
        sites: &[Site],
        convention: Convention,
    ) -> Option<Settled> {
        let allowed = |taken: &Taken| {
            let kind = |shown: &[Register], taken: &[usize]| {
                shown
                    .iter()
                    .enumerate()
                    .all(|(at, register)| match register {
                        Register::Set => self.variadic || taken.contains(&at),
                        Register::Lost => !taken.contains(&at),
                        _ => true,
                    })
            };
            sites.iter().all(|site| {
                kind(&site.integers, &taken.integers) && kind(&site.floats, &taken.floats)
            })
        };
        let mut found = self.before.clone().filter_map(|before| {
            let taken = self.taken(image, convention, before)?;
            allowed(&taken).then_some((before, taken))
        });
        let (before, taken) = found.next()?;
        let most = found.last().map_or(before, |(before, _)| before);
        let registers = |taken: &[usize]| taken.iter().max().map_or(0, |last| last + 1);
        let integers = registers(&taken.integers);
        let float_registers = float_registers(image, convention);
        if self.variadic {
            let shown = count(sites.iter().map(|site| site.integers.as_slice())).unwrap_or(0);
            let floats = count(sites.iter().map(|site| site.floats.as_slice()));
            let registers = leading(
                convention,
                float_registers,
                integers.max(shown),
                floats.unwrap_or(0),
            );
            return Some(Settled {
                arguments: least(convention, registers, floats.is_none()),
                further: None,
            });
        }
        let arguments = if convention.counts_floats_with_integers() {
            let params = self.with(before);
            let floats = params.iter().map(CType::is_sse_float);
            at_positions(convention, float_registers, floats)
        } else {
            let registers = leading(convention, float_registers, integers, taken.floats.len());
            least(convention, registers, false)
        };
        Some(Settled {
            arguments,
            further: Some(most - before),
        })
    }
}

impl Settled {
    /// What the call at `site` passes, where it may pass more than is known, or none where
    /// it does not. `shown` finds that where the name does not bound the arguments.
    pub(super) fn undecided(
        &self,
        site: &Site,
        convention: Convention,
        shown: impl FnOnce() -> Option<Undecided>,
    ) -> Option<Undecided> {
        let Some(further) = self.further else {
            return shown();
        };
        let from = self.arguments.counted(convention);
        let counted = if convention.counts_floats_with_integers() {
            0
        } else {
            count_floats(&self.arguments)
        };
        let next = || site.integers.iter().enumerate().skip(from).take(further);
        matches!(
            next().next(),
            Some((_, Register::Handed | Register::Entered | Register::Given))
        )
        .then(|| Undecided {
            known: from + counted,
            handed: next()
                .take_while(|(_, register)| **register == Register::Handed)
                .map(|(at, _)| convention.arguments()[at])
                .collect(),
            float: false,
        })
    }
}

/// How many objects `function` takes: a constructor or a destructor may take the table of
/// its virtual bases as well.
fn objects(function: &str, constant: bool) -> RangeInclusive<usize> {
    let function = without_generics(function);
    if constant {
        return 1..=1;
    }
    let Some((qualifier, name)) = function.rsplit_once("::") else {
        return 0..=0;
    };
    let qualifier = qualifier.split_whitespace().last().unwrap_or(qualifier);
    let class = qualifier.rsplit("::").next();
    if name.starts_with('~') || class == Some(name) {
        1..=2
    } else if qualifier == "std" && !function.contains("operator ") {
        0..=0
    } else {
        0..=1
    }
}

/// The parameters in `list`, whose types may have lists of their own.
fn split_list(list: &str) -> impl Iterator<Item = &str> {
    let mut depth = 0_u32;
    list.split(move |c: char| {
        match c {
            '(' | '<' => depth += 1,
            ')' | '>' => depth = depth.saturating_sub(1),
            _ => {}
        }
        c == ',' && depth == 0
    })
    .map(str::trim)
}

/// The type `text` names, none for a class or an enumeration, which nothing tells apart.
fn scalar(text: &str, long: u8) -> Option<CType> {
    let plain = without_generics(text);
    let mut plain = plain.as_str();
    while let Some(rest) = [" const", " volatile", " restrict"]
        .iter()
        .find_map(|qualifier| plain.strip_suffix(qualifier))
    {
        plain = rest;
    }
    if plain.ends_with("::*") || plain.contains("::*)") {
        return None;
    }
    if plain.ends_with(['*', '&'])
        || ["(*", "(&"].iter().any(|pointer| plain.contains(pointer))
        || matches!(plain, "decltype(nullptr)" | "std::nullptr_t")
    {
        return Some(CType::pointer_to(CType::Void));
    }
    let (bytes, signed) = match plain {
        "float" | "double" => return Some(CType::Named(plain.to_owned())),
        "bool" | "unsigned char" | "char8_t" => (1, false),
        "char" | "signed char" => (1, true),
        "unsigned short" | "char16_t" => (2, false),
        "short" => (2, true),
        "unsigned int" | "char32_t" => (4, false),
        "int" | "wchar_t" => (4, true),
        "unsigned long" => (long, false),
        "long" => (long, true),
        "unsigned long long" => (8, false),
        "long long" => (8, true),
        _ => return None,
    };
    Some(CType::Int { bytes, signed })
}
