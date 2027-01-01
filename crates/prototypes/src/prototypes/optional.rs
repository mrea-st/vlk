//! Where the arguments end that a variadic library function without a format reads.

use vlk_base::target::Isa;

/// The bits that make `open` create a file, and so read its mode: those of Linux on `isa` and
/// those of systems that share its declarations.
fn creates(isa: Isa) -> u64 {
    let create = match isa {
        Isa::Mips32 | Isa::Mips64 => 0x100,
        _ => 0x40,
    };
    create | 0x40_0200
}

/// How many arguments a call passes to such a function.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct End {
    /// Those it reads for what this call asks: one that passes them lacks none.
    pub read: usize,
    /// Those it reads at most, whatever a call asks. A list has no such end.
    pub most: usize,
    /// Whether what this call passes tells that it reads just those.
    pub certain: bool,
}

/// What is known of the arguments of the function `name` in code for `isa`, given the
/// constants that a call passes at a position.
#[must_use]
pub fn end(name: &str, isa: Isa, constant: impl Fn(usize) -> Option<u64>) -> Option<End> {
    let lacks = |flags: usize, bits: u64| Some(constant(flags)? & bits == 0);
    let one_less = |less: Option<bool>, most: usize| End {
        read: most - usize::from(less == Some(true)),
        most,
        certain: less.is_some(),
    };
    let after_null = |further: usize| {
        let null = (1..16).find(|position| constant(*position) == Some(0))?;
        Some(End {
            read: null + 1 + further,
            most: usize::MAX,
            certain: true,
        })
    };
    Some(match name {
        "open" | "open64" => one_less(lacks(1, creates(isa)), 3),
        "openat" | "openat64" => one_less(lacks(2, creates(isa)), 4),
        // Reading the flags of a descriptor or of its file takes no argument.
        "fcntl" | "fcntl64" => one_less(constant(1).map(|command| matches!(command, 1 | 3)), 3),
        "ioctl" => one_less(None, 3),
        // The new address is read only where the flags fix it or leave the old pages mapped.
        "mremap" => one_less(lacks(3, 6), 5),
        "prctl" => one_less(None, 5),
        "syscall" => one_less(None, 7),
        "execl" | "execlp" => return after_null(0),
        // The environment follows the end of the list.
        "execle" => return after_null(1),
        _ => return None,
    })
}

/// Whether the further arguments of the function `name` are, up to a null, of the type of the
/// last it names.
#[must_use]
pub fn strings_up_to_null(name: &str) -> bool {
    matches!(name, "execl" | "execlp" | "execle")
}

/// Whether the methods of Foundation with the selector `selector` take objects, and keys, up to
/// a null.
#[must_use]
pub fn objects_up_to_null(selector: &str) -> bool {
    selector.matches(':').count() == 1
        && ["WithObjects:", "WithObjectsAndKeys:"]
            .iter()
            .any(|end| selector.ends_with(end))
}

/// Whether methods with the selector `selector` take a format as their last named argument.
#[must_use]
pub fn takes_format(selector: &str) -> bool {
    selector.ends_with("Format:")
        || selector.ends_with("format:")
        // Those of the handler of failed assertions.
        || selector.starts_with("handleFailureIn") && selector.ends_with(":description:")
}

#[cfg(test)]
mod tests {
    use super::{Isa, end, objects_up_to_null, takes_format};

    #[test]
    fn selectors_tell_formats() {
        for (selector, format) in [
            ("stringWithFormat:", true),
            ("raise:format:", true),
            (
                "handleFailureInMethod:object:file:lineNumber:description:",
                true,
            ),
            ("initWithFormat:arguments:", false),
            ("setDescription:", false),
        ] {
            assert_eq!(takes_format(selector), format, "{selector}");
        }
    }

    #[test]
    fn lists_of_objects_are_told_by_their_selector() {
        for (selector, list) in [
            ("arrayWithObjects:", true),
            ("initWithObjectsAndKeys:", true),
            ("initWithObjects:count:", false),
            ("addObjectsFromArray:", false),
        ] {
            assert_eq!(objects_up_to_null(selector), list, "{selector}");
        }
    }

    #[test]
    fn constants_tell_where_the_arguments_end() {
        for (name, passed, counts) in [
            ("open", vec![None, Some(0x8_0002)], Some((2, 3))),
            ("open", vec![None, Some(0x100)], Some((2, 3))),
            ("open", vec![None, Some(0x241)], Some((3, 3))),
            ("open", vec![None, None], Some((3, 3))),
            ("openat", vec![None, Some(0), Some(0)], Some((3, 4))),
            ("mremap", vec![None, None, None, Some(1)], Some((4, 5))),
            ("mremap", vec![None, None, None, Some(5)], Some((5, 5))),
            ("fcntl", vec![None, Some(3)], Some((2, 3))),
            ("fcntl", vec![None, Some(4)], Some((3, 3))),
            (
                "execl",
                vec![None, None, None, Some(0)],
                Some((4, usize::MAX)),
            ),
            ("execle", vec![None, None, Some(0)], Some((4, usize::MAX))),
            ("execle", vec![None, None, None], None),
            ("printf", vec![None], None),
        ] {
            let constant = |position: usize| passed.get(position).copied().flatten();
            let end = end(name, Isa::X86_64, constant);
            let found = end.map(|end| (end.read, end.most));
            assert_eq!(found, counts, "{name} {passed:?}");
        }
    }
}
