mod swift;

pub(crate) fn demangle(name: &str) -> Option<String> {
    if let Some(text) = swift::demangle(name) {
        return Some(text);
    }
    let name = name
        .strip_prefix('_')
        .filter(|_| name.starts_with("__Z") || name.starts_with("__R"))
        .unwrap_or(name);
    if (name.starts_with("_R") || (name.starts_with("_ZN") && name.rsplit_once("17h").is_some()))
        && let Ok(symbol) = rustc_demangle::try_demangle(name)
    {
        return Some(format!("{symbol:#}"));
    }
    if name.starts_with("_Z")
        && let Ok(symbol) = cpp_demangle::Symbol::new(name)
        && let Ok(text) = symbol.demangle()
    {
        return Some(text);
    }
    None
}

/// The language whose own scheme mangles a symbol's name: Rust's, with
/// either its own prefix or the hash it ends a name in the C++ scheme with;
/// the C++ scheme's; or an Objective-C method's brackets.
pub(crate) fn language(name: &str) -> Option<super::language::Language> {
    use super::language::Language;
    let name = name
        .strip_prefix('_')
        .filter(|_| name.starts_with("__Z") || name.starts_with("__R"))
        .unwrap_or(name);
    let legacy_rust = name.starts_with("_ZN")
        && name
            .strip_suffix('E')
            .and_then(|name| name.get(name.len().checked_sub(19)?..))
            .is_some_and(|hash| {
                hash.starts_with("17h") && hash[3..].bytes().all(|byte| byte.is_ascii_hexdigit())
            });
    if legacy_rust || (name.starts_with("_R") && rustc_demangle::try_demangle(name).is_ok()) {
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
