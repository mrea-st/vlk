/// Memory a function returns.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Allocation {
    /// Whether it takes the place of memory the function is given.
    pub reallocated: bool,
    pub size: SizeRule,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SizeRule {
    Argument(usize),
    Product(usize, usize),
    Unknown,
}

/// The arguments that point to memory of the size another argument gives.
pub struct Buffer {
    pub arguments: &'static [usize],
    pub size_argument: usize,
}

pub struct Naming {
    pub parameters: &'static [&'static str],
    pub result: Option<&'static str>,
}

pub struct Effects {
    pub buffer: Option<Buffer>,
    pub allocation: Option<Allocation>,
    pub naming: Option<Naming>,
}

/// The effects of the function `name`, whatever underscores or path its symbol has in
/// front.
pub fn lookup(name: &str) -> Option<&'static Effects> {
    let name = name.strip_prefix("__rustc::").unwrap_or(name);
    let name = name.trim_start_matches('_');
    // The runtime ABI of 32-bit ARM names the alignment it may rely on last.
    let name = if name.starts_with("aeabi_mem") {
        name.trim_end_matches(['4', '8'])
    } else {
        name
    };
    EFFECTS
        .iter()
        .find_map(|(symbol, effects)| (*symbol == name).then_some(effects))
}

impl Effects {
    const NONE: Self = Self {
        buffer: None,
        allocation: None,
        naming: None,
    };

    const fn names(
        self,
        parameters: &'static [&'static str],
        result: Option<&'static str>,
    ) -> Self {
        Self {
            naming: Some(Naming { parameters, result }),
            ..self
        }
    }
}

/// The first `arguments` point to as many bytes as the third says.
const fn accesses(arguments: &'static [usize]) -> Effects {
    accesses_sized(arguments, 2)
}

const fn accesses_sized(arguments: &'static [usize], size_argument: usize) -> Effects {
    Effects {
        buffer: Some(Buffer {
            arguments,
            size_argument,
        }),
        ..Effects::NONE
    }
}

const fn allocates(size: SizeRule) -> Effects {
    Effects {
        allocation: Some(Allocation {
            reallocated: false,
            size,
        }),
        ..Effects::NONE
    }
}

const fn reallocates(size: usize) -> Effects {
    Effects {
        allocation: Some(Allocation {
            reallocated: true,
            size: SizeRule::Argument(size),
        }),
        ..Effects::NONE
    }
}

const NEW: Effects = allocates(SizeRule::Argument(0));

const EFFECTS: &[(&str, Effects)] = &[
    ("strlen", Effects::NONE.names(&["s"], Some("len"))),
    ("strnlen", Effects::NONE.names(&["s", "n"], Some("len"))),
    (
        "memcpy",
        accesses(&[0, 1]).names(&["dst", "src", "n"], None),
    ),
    (
        "memmove",
        accesses(&[0, 1]).names(&["dst", "src", "n"], None),
    ),
    ("memset", accesses(&[0]).names(&["dst", "c", "n"], None)),
    ("strcmp", Effects::NONE.names(&["s1", "s2"], None)),
    ("strncmp", Effects::NONE.names(&["s1", "s2", "n"], None)),
    ("malloc", NEW.names(&["size"], Some("p"))),
    (
        "calloc",
        allocates(SizeRule::Product(0, 1)).names(&["n", "size"], Some("buf")),
    ),
    (
        "realloc",
        reallocates(1).names(&["ptr", "size"], Some("buf")),
    ),
    ("free", Effects::NONE.names(&["ptr"], None)),
    ("open", Effects::NONE.names(&["path", "flags"], Some("fd"))),
    ("read", Effects::NONE.names(&["fd", "buf", "n"], Some("n"))),
    ("write", Effects::NONE.names(&["fd", "buf", "n"], Some("n"))),
    (
        "aeabi_memcpy",
        accesses(&[0, 1]).names(&["dst", "src", "n"], None),
    ),
    (
        "aeabi_memmove",
        accesses(&[0, 1]).names(&["dst", "src", "n"], None),
    ),
    (
        "aeabi_memset",
        accesses_sized(&[0], 1).names(&["dst", "n", "c"], None),
    ),
    (
        "aeabi_memclr",
        accesses_sized(&[0], 1).names(&["dst", "n"], None),
    ),
    ("memset_pattern16", accesses(&[0])),
    ("memset_pattern8", accesses(&[0])),
    ("memset_pattern4", accesses(&[0])),
    ("rust_alloc", NEW),
    ("rust_alloc_zeroed", NEW),
    ("rdl_alloc", NEW),
    ("rdl_alloc_zeroed", NEW),
    ("rust_realloc", reallocates(3)),
    ("rdl_realloc", reallocates(3)),
    ("runtime.mallocgc", NEW),
    ("runtime.newobject", allocates(SizeRule::Unknown)),
    ("Znwm", NEW),
    ("Znam", NEW),
    ("Znwj", NEW),
    ("Znaj", NEW),
    ("operator new(unsigned long)", NEW),
    ("operator new[](unsigned long)", NEW),
    ("operator new(unsigned int)", NEW),
    ("operator new[](unsigned int)", NEW),
];

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn buffer_positions_and_naming_remain_distinct() {
        for name in ["memcpy", "memmove"] {
            let effects = lookup(name).unwrap();
            let buffer = effects.buffer.as_ref().unwrap();
            assert_eq!(buffer.arguments, &[0, 1]);
            assert_eq!(buffer.size_argument, 2);
            let naming = effects.naming.as_ref().unwrap();
            assert_eq!(naming.parameters, &["dst", "src", "n"]);
            assert_eq!(naming.result, None);
        }
        for name in [
            "memset",
            "memset_pattern4",
            "memset_pattern8",
            "memset_pattern16",
        ] {
            let effects = lookup(name).unwrap();
            let buffer = effects.buffer.as_ref().unwrap();
            assert_eq!(buffer.arguments, &[0]);
            assert_eq!(buffer.size_argument, 2);
            assert_eq!(effects.naming.is_some(), name == "memset");
        }
        assert!(lookup("unknown").is_none());
        for name in ["_malloc", "__rustc::__rust_alloc", "_Znwm"] {
            assert!(lookup(name).is_some_and(|effects| effects.allocation.is_some()));
        }
        let mut names = rustc_hash::FxHashSet::default();
        for (name, _) in EFFECTS {
            assert!(names.insert(name));
        }
    }
}
