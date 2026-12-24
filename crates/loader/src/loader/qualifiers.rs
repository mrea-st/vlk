//! The `const` and `volatile` of the types that debug information gives.

use vlk_types::types::CType;

/// The type under a qualifier. A pointer, a structure and a union are written
/// without one.
pub(super) fn qualified(ty: CType, qualifier: &str) -> CType {
    match ty {
        CType::Array(element) => CType::Array(Box::new(qualified(*element, qualifier))),
        CType::Void | CType::Int { .. } | CType::Named(_) if scalar(&ty) => {
            let text = ty.to_string();
            if text.split(' ').any(|word| word == qualifier) {
                ty
            } else {
                CType::Named(format!("{qualifier} {text}"))
            }
        }
        ty => ty,
    }
}

fn scalar(ty: &CType) -> bool {
    let plain = ty.unqualified();
    plain == CType::Void
        || plain.integer().is_some()
        || plain.is_plain_char()
        || plain.is_bool()
        || plain.is_sse_float()
        || plain.is_long_double()
        || plain.is_quad()
        || plain.is_pair_of_doubles()
        || plain.vector_bytes().is_some()
}

/// The type of an object the code gives its value after its declaration, which
/// C forbids for a `const` one.
pub(super) fn assignable(ty: CType) -> CType {
    match ty {
        CType::Array(element) => CType::Array(Box::new(assignable(*element))),
        ty if ty.is_volatile() => qualified(ty.unqualified(), "volatile"),
        ty => ty.unqualified(),
    }
}

/// `declaration` of a member whose type is `ty` but for its qualifiers.
pub(super) fn member(declaration: String, ty: &CType) -> String {
    if ty.is_volatile() && !declaration.starts_with("volatile ") {
        format!("volatile {declaration}")
    } else {
        declaration
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn named(name: &str) -> CType {
        CType::Named(name.to_owned())
    }

    #[test]
    fn a_qualifier_is_written_once_and_only_before_a_scalar() {
        assert_eq!(qualified(CType::Void, "const"), named("const void"));
        assert_eq!(qualified(CType::I32, "volatile"), named("volatile int32_t"));
        let both = qualified(named("volatile int"), "const");
        assert_eq!(both, named("const volatile int"));
        assert_eq!(qualified(both.clone(), "volatile"), both);
        assert_eq!(
            qualified(CType::Array(Box::new(named("char"))), "const"),
            CType::Array(Box::new(named("const char")))
        );
        for kept in [CType::pointer_to(named("int")), named("struct pair")] {
            assert_eq!(qualified(kept.clone(), "volatile"), kept);
        }
    }

    #[test]
    fn an_object_that_is_assigned_keeps_volatile_alone() {
        assert_eq!(
            assignable(named("const volatile int")),
            named("volatile int")
        );
        assert_eq!(assignable(named("const int")), named("int"));
        let text = CType::pointer_to(named("const char"));
        assert_eq!(assignable(text.clone()), text);
        assert_eq!(
            member("int a[4];".into(), &named("volatile int")),
            "volatile int a[4];"
        );
        assert_eq!(member("char *p;".into(), &text), "char *p;");
    }
}
