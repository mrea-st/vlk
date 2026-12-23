# The sources of tests/cases/c that build for any target, for the scripts that
# read this file from the root of the repository. The others need Windows, the
# macOS SDK or the headers of a system, or are a shared library of their own.
portable_cases() {
    for source in "$PWD"/tests/cases/c/*.c; do
        case "$(basename "$source")" in
        pe64.c | crt_windows.c | apple_* | type_library* | shared_pointers.c) ;;
        *) echo "$source" ;;
        esac
    done
}

# Those the recovery is measured on: frame_bounds.c and instruction_addresses.c
# are built with flags of their own.
measured_cases() {
    portable_cases | grep -v -e /frame_bounds.c -e /instruction_addresses.c
}
