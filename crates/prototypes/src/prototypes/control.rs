//! What the headers' attributes and manuals say of where a library function goes on.

/// Those declared to never return.
const NORETURN: &[&str] = &[
    "ExitProcess",
    "ExitThread",
    "FreeLibraryAndExitThread",
    "_CxxThrowException",
    "_Exit",
    "_Unwind_Resume",
    "__android_log_assert",
    "__android_log_default_aborter",
    "__assert",
    "__assert2",
    "__assert_fail",
    "__assert_perror_fail",
    "__assert_rtn",
    "__chk_fail",
    "__cxa_bad_cast",
    "__cxa_bad_typeid",
    "__cxa_rethrow",
    "__cxa_throw",
    "__cxa_throw_bad_array_new_length",
    "__fortify_fail",
    "__longjmp",
    "__longjmp_chk",
    "__stack_chk_fail",
    "_exit",
    "_invoke_watson",
    "_longjmp",
    "abort",
    "err",
    "errc",
    "errx",
    "exit",
    "longjmp",
    "objc_exception_rethrow",
    "objc_exception_throw",
    "objc_terminate",
    "pthread_exit",
    "quick_exit",
    "siglongjmp",
    "swift_deletedMethodError",
    "swift_unexpectedError",
    "thrd_exit",
    "verr",
    "verrc",
    "verrx",
];

#[must_use]
pub fn never_returns(name: &str) -> bool {
    NORETURN.binary_search(&name).is_ok()
}

/// Whether the C library's function of the name exits where its first argument, a status, is
/// not zero.
#[must_use]
pub fn exits_with_status(name: &str) -> bool {
    matches!(name, "error" | "error_at_line")
}

/// Whether a call may return more than once, or go on where another call did: what the
/// caller keeps in its frame must then stay there.
#[must_use]
pub fn moves_control(name: &str) -> bool {
    matches!(
        name.trim_start_matches('_'),
        "setjmp"
            | "sigsetjmp"
            | "longjmp"
            | "siglongjmp"
            | "longjmp_chk"
            | "savectx"
            | "vfork"
            | "getcontext"
            | "swapcontext"
    )
}

#[cfg(test)]
mod tests {
    #[test]
    fn the_functions_that_never_return_are_sorted() {
        assert!(super::NORETURN.is_sorted());
    }
}
