use super::CType;
use crate::types::Precision;

#[test]
fn precision_is_known_only_for_float_and_double() {
    let precision = |name: &str| CType::Named(name.to_owned()).precision();
    assert_eq!(precision("float"), Some(Precision::Single));
    assert_eq!(precision("const float"), Some(Precision::Single));
    assert_eq!(precision("double"), Some(Precision::Double));
    assert_eq!(precision("long double"), None);
    assert_eq!(precision("int"), None);
    assert_eq!(CType::int(4, true).precision(), None);
}
