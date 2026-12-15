# Go binaries

vlk reads the type information the Go runtime keeps in a binary and prints names for its
type descriptors and interface tables. Results of Go functions are described in [function signatures](CALLS.md).

## Type descriptors

The address of a Go type descriptor is printed as `&type_<name>`. The name is the type
as Go writes it, made into a C identifier: `type_main_Rect`, `type_ptr_main_Rect` for a
pointer to it, `type_slice_string` for `[]string`, `type_array4_uint8` for `[4]uint8`.
A name longer than 48 characters, or one another descriptor already has, ends with the
descriptor's address. A comparison with a descriptor, as a type switch makes, reads
`== (uintptr_t)(&type_string)`.

The names come from the descriptors the module data lists: its type links and interface
tables, or from Go 1.27 the descriptors in the order the type region holds them. From
each one the reader follows the types of its elements, fields, parameters and interface
methods, and the pointer to it. A descriptor that none of these reach stays a number.

An interface table is printed as `&itab_<type>_<interface>`, such as
`itab_ptr_os_File_io_Writer` for `*os.File` used as an `io.Writer`. The tables are those
the module data lists, or from Go 1.27 those it places inside the type region.

A string among the values a function returns, a constant pointer followed by a constant
length from 2 to 256, is printed as its text.

## C code in Go binaries

A Go binary that calls C through cgo also holds C functions. Only code within a function
Go's function table lists, or that the debug information places in a Go compile unit, is
Go; it takes Go's register convention, and Go's metadata types it. Any other function, such
as a C function or cgo's C trampoline that unpacks the arguments Go hands it, takes the
platform's convention, and its prototype comes from its debug information as in a C
program. The Go side of a call into C stays Go. Go's linker compresses the debug
information it writes; vlk reads the compressed sections.

## Strings

Go and Rust keep their string literals back to back with no zero byte between them. In
their functions, a constant is printed as text only where its length is known: passed
with it, returned beside it, stored beside a pointer to it in data, or where a callee declares
the parameter a C string. Any other constant stays an address, rather than running into
the literals that follow it.
