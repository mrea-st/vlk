use std::fmt::Write;

use vlk_base::target::Isa;
use vlk_loader::loader::seh::{Handler, has_scope_table};

/// The entries of `function` among `entries`, which the loader sorts by function.
fn entries_of<T>(entries: &[T], function: u64, owner: impl Fn(&T) -> u64) -> &[T] {
    let first = entries.partition_point(|entry| owner(entry) < function);
    let count = entries[first..].partition_point(|entry| owner(entry) == function);
    &entries[first..first + count]
}

pub fn comments(handlers: &[Handler], isa: Isa, function: u64) -> String {
    let machine = match isa {
        Isa::AArch64 => "ARM64",
        _ => "x64",
    };
    let mut output = String::new();
    for handler in entries_of(handlers, function, |handler| handler.function) {
        let name = match handler.name.as_deref() {
            Some(name) if has_scope_table(name) => name,
            Some("__CxxFrameHandler3") => "__CxxFrameHandler3",
            Some("__CxxFrameHandler4") if handler.decoded => "__CxxFrameHandler4",
            Some("__CxxFrameHandler4") => "__CxxFrameHandler4 (compressed tables not decoded)",
            _ if handler.decoded => "unknown, with C++ tables",
            _ => "unknown (tables not decoded)",
        };
        let _ = writeln!(
            output,
            "/* Windows {machine} exception handler: {name} at {:#x}, data at {:#x}. */",
            handler.address, handler.data
        );
        let _ = writeln!(
            output,
            "/* Exception metadata only; exception dispatch is not represented by standard C. */"
        );
        for scope in &handler.scopes {
            let _ = write!(output, "/* __try [{:#x}, {:#x}): ", scope.begin, scope.end);
            if let Some(target) = scope.target {
                if scope.filter == 1 {
                    output.push_str("__except (1)");
                } else {
                    let _ = write!(output, "__except (filter at {:#x})", scope.handler);
                }
                let _ = writeln!(output, "; handler block at {target:#x}. */");
            } else {
                let _ = writeln!(
                    output,
                    "__finally (termination handler at {:#x}). */",
                    scope.handler
                );
            }
        }
        for &(low, high, address) in &handler.catches {
            let _ = writeln!(
                output,
                "/* C++ try states [{low}, {high}]: catch handler at {address:#x}. */"
            );
        }
    }
    output
}

pub fn cpp_comments(regions: &[vlk_loader::loader::unwind::Region], function: u64) -> String {
    let mut output = String::new();
    let mut grouped = std::collections::BTreeMap::<(u64, u64), Vec<_>>::new();
    for region in entries_of(regions, function, |region| region.function) {
        if !region.catches.is_empty() {
            grouped
                .entry((region.start, region.end))
                .or_default()
                .push(region);
        }
    }
    for ((start, end), regions) in grouped {
        let _ = writeln!(output, "/* try {{ protected code [{start:#x}, {end:#x}) }}");
        for region in regions {
            for name in &region.catches {
                let name = vlk_base::text::in_comment(name);
                let _ = writeln!(
                    output,
                    "   catch ({name}) {{ handler L_{:x}; }}",
                    region.landing_pad
                );
            }
            if region.cleanup {
                let _ = writeln!(
                    output,
                    "   cleanup {{ handler L_{:x}; }}",
                    region.landing_pad
                );
            }
        }
        output.push_str("   Exception dispatch is described by unwind metadata. */\n");
    }
    output
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_loader::loader::seh::Scope;

    fn handler(name: &str, scopes: Vec<Scope>) -> Handler {
        Handler {
            function: 0x1000,
            address: 0x2000,
            data: 0x3000,
            name: Some(name.to_owned()),
            scopes,
            catches: Vec::new(),
            regions: Vec::new(),
            decoded: false,
        }
    }

    #[test]
    fn the_name_of_an_unknown_personality_is_not_printed() {
        let output = comments(
            &[handler("unknown_personality*/", Vec::new())],
            Isa::X86_64,
            0x1000,
        );
        assert!(!output.contains("unknown_personality"));
        assert!(output.contains("unknown (tables not decoded)"));
    }

    #[test]
    fn compact_tables_that_were_not_read_are_said_to_be_so() {
        for (decoded, expected) in [(true, ": __CxxFrameHandler4 at"), (false, "not decoded")] {
            let mut handler = handler("__CxxFrameHandler4", Vec::new());
            handler.decoded = decoded;
            let output = comments(&[handler], Isa::X86_64, 0x1000);
            assert!(output.contains(expected), "{output}");
        }
    }

    #[test]
    fn a_constant_filter_is_printed_as_one_and_another_by_its_address() {
        for (filter, expected) in [(1, "__except (1)"), (0x40, "__except (filter at 0x1040)")] {
            let scope = Scope {
                begin: 0x1010,
                end: 0x1020,
                filter,
                handler: 0x1000 + u64::from(filter),
                target: Some(0x1030),
            };
            let output = comments(
                &[handler("__C_specific_handler", vec![scope])],
                Isa::X86_64,
                0x1000,
            );
            assert!(output.contains(expected), "{output}");
        }
    }
}
