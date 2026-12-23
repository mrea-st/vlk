pub mod addr;
pub mod deadline;
pub mod error;
pub mod parallel;
pub mod random;
pub mod target;
pub mod text;
pub mod timing;

/// Reports a test that cannot run here for want of a tool, and lets it pass;
/// with `VLK_REQUIRE_TOOLS` set, as in CI, the test fails instead.
pub fn skip_test(reason: impl std::fmt::Display) {
    assert!(
        std::env::var_os("VLK_REQUIRE_TOOLS").is_none(),
        "VLK_REQUIRE_TOOLS is set and a test would skip: {reason}"
    );
    eprintln!("SKIP {reason}");
}
