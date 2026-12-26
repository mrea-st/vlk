mod swift;

/// The longest text a name is expanded to. Each scheme lets a name repeat an
/// earlier part of itself, so the text can grow exponentially with the name.
const MAX_TEXT: usize = 1 << 16;

/// Text that refuses to grow past `MAX_TEXT`.
struct Bounded(String);

impl std::fmt::Write for Bounded {
    fn write_str(&mut self, text: &str) -> std::fmt::Result {
        if self.0.len() + text.len() > MAX_TEXT {
            return Err(std::fmt::Error);
        }
        self.0.push_str(text);
        Ok(())
    }
}

/// The name in C of what a symbol of a Windows object for i386 names. An underscore comes
/// before it, or an at sign where `__fastcall` passes arguments in registers, and the
/// bytes of the arguments after it where the callee removes them.
pub(super) fn i386_windows(symbol: &str) -> Option<&str> {
    let counted = symbol
        .rsplit_once('@')
        .filter(|(_, bytes)| bytes.parse::<u16>().is_ok());
    let name = match counted {
        Some((name, _)) => name.strip_prefix(['_', '@'])?,
        None => symbol.strip_prefix('_')?,
    };
    name.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
        .then_some(name)
}

/// A mangled name without the underscore Mach-O puts before every symbol.
fn without_underscore(name: &str) -> &str {
    name.strip_prefix('_')
        .filter(|_| name.starts_with("__Z") || name.starts_with("__R"))
        .unwrap_or(name)
}

/// Whether a name in the C++ scheme ends with the hash Rust gives its own,
/// before the suffix a compiler may add to a copy.
fn legacy_rust(name: &str) -> bool {
    name.starts_with("_ZN")
        && name
            .split_once('.')
            .map_or(name, |(name, _)| name)
            .strip_suffix('E')
            .and_then(|name| name.get(name.len().checked_sub(19)?..))
            .is_some_and(|hash| {
                hash.starts_with("17h") && hash[3..].bytes().all(|byte| byte.is_ascii_hexdigit())
            })
}

pub(crate) fn demangle(name: &str) -> Option<String> {
    if let Some(text) = swift::demangle(name) {
        return Some(text);
    }
    let name = without_underscore(name);
    if (name.starts_with("_R") || legacy_rust(name))
        && let Ok(symbol) = rustc_demangle::try_demangle(name)
    {
        return Some(format!("{symbol:#}"));
    }
    if name.starts_with("_Z") {
        return match with_result(name) {
            Some(name) => itanium(&name),
            None => itanium(name),
        };
    }
    None
}

fn itanium(name: &str) -> Option<String> {
    let symbol = cpp_demangle::Symbol::new(name).ok()?;
    let mut text = Bounded(String::new());
    symbol
        .structured_demangle(&mut text, &cpp_demangle::DemangleOptions::default())
        .ok()?;
    text.0.shrink_to_fit();
    Some(text.0)
}

/// `name` with a result before its parameters, where it is of a constructor
/// template: the scheme encodes none for it, and the demangler takes the first
/// parameter for one without showing it.
fn with_result(name: &str) -> Option<String> {
    let constructor = |part: &[u8]| {
        matches!(
            part,
            [b'C', b'1'..=b'5', b'I' | b'B'] | [b'C', b'I', b'1' | b'2']
        )
    };
    if !name.starts_with("_ZN") || !name.as_bytes().windows(3).any(constructor) {
        return None;
    }
    // The shortest part that takes parameters is the function's name.
    let (function, text) = name.match_indices('E').find_map(|(at, _)| {
        let function = &name[..=at];
        Some((function, itanium(&format!("{function}ii"))?))
    })?;
    // Another template shows its result, and no template both parameters.
    (text.ends_with("(int)") && !text.starts_with("int "))
        .then(|| format!("{function}v{}", &name[function.len()..]))
}

/// The language whose own scheme mangles a symbol's name: Rust's, with
/// either its own prefix or the hash it ends a name in the C++ scheme with;
/// the C++ scheme's; or an Objective-C method's brackets.
pub(crate) fn language(name: &str) -> Option<super::language::Language> {
    use super::language::Language;
    let name = without_underscore(name);
    if legacy_rust(name) || (name.starts_with("_R") && rustc_demangle::try_demangle(name).is_ok()) {
        return Some(Language::Rust);
    }
    if name.starts_with("_Z") {
        return Some(Language::Cpp);
    }
    if name.starts_with("-[") || name.starts_with("+[") {
        return Some(Language::ObjC);
    }
    None
}

#[cfg(test)]
mod tests {
    use super::demangle;
    use crate::loader::language::Language;

    #[test]
    fn only_a_whole_hash_makes_a_name_rust() {
        assert_eq!(
            demangle("_ZN3net17handle_connectionE").as_deref(),
            Some("net::handle_connection")
        );
        assert_eq!(
            demangle("_ZN4core3fmt5write17h0123456789abcdefE").as_deref(),
            Some("core::fmt::write")
        );
        assert_eq!(
            super::language("_ZN3net17handle_connectionE"),
            Some(Language::Cpp)
        );
        assert_eq!(
            super::language("_ZN4core3fmt5write17h0123456789abcdefE.llvm.123"),
            Some(Language::Rust)
        );
    }

    #[test]
    fn a_constructor_template_shows_its_first_parameter() {
        for (name, text) in [
            (
                "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC1ILi0EEEPKcRKS4_",
                "::basic_string<0>(char const*, std::__1::allocator<char> const&)",
            ),
            ("_ZN1AC2IiEET_", "A::A<int>(int)"),
            ("_ZN1AC2IiEET_i", "A::A<int>(int, int)"),
            ("_ZN1AC1EPKc", "A::A(char const*)"),
            ("_ZN1A1fIiEEvT_", "void A::f<int>(int)"),
        ] {
            let demangled = demangle(name).unwrap();
            assert!(demangled.ends_with(text), "{name}: {demangled}");
        }
    }

    #[test]
    fn a_name_that_doubles_with_each_step_is_left_as_it_is() {
        // Each pair holds the one before it twice.
        let itanium = |steps: usize| {
            let mut name = "_Z1f1PIiiE".to_owned();
            for digit in (b'0'..=b'9').chain(b'A'..=b'Z').take(steps) {
                let earlier = format!("S{}_", char::from(digit));
                name.push_str(&format!("S_I{earlier}{earlier}E"));
            }
            name
        };
        let swift = |steps: usize| {
            let mut name = format!("$s{}SSSiG", "SDy".repeat(steps + 1));
            for letter in (b'A'..=b'Z').take(steps) {
                name.push_str(&format!("A{}G", char::from(letter)));
            }
            name.push('N');
            name
        };
        assert_eq!(
            demangle(&itanium(1)).as_deref(),
            Some("f(P<int, int>, P<P<int, int>, P<int, int> >)")
        );
        assert_eq!(demangle(&itanium(30)), None);
        assert_eq!(
            demangle(&swift(1)).as_deref(),
            Some("type metadata for [[Swift.String : Swift.Int] : [Swift.String : Swift.Int]]")
        );
        assert_eq!(demangle(&swift(25)), None);
    }
}
