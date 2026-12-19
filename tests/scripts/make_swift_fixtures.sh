#!/bin/sh
# Swift fixtures: a library of nominal types, built with the macOS SDK and
# stripped of its local symbols, so its type metadata names what is left.
set -eu
cd "$(dirname "$0")/../.."
swiftc -target arm64-apple-macos27.0 -O -parse-as-library -emit-library \
    -module-name shapes tests/cases/swift/shapes.swift -o tests/fixtures/swift_shapes_arm64.dylib
strip -x tests/fixtures/swift_shapes_arm64.dylib
# The names of objects built from names.swift, optimized and not, with the
# printed form `swift demangle` gives each, for the loader's Swift reader.
names=$(mktemp -d)
for optimization in -O -Onone; do
    swiftc -target arm64-apple-macos27.0 "$optimization" -parse-as-library -emit-object \
        -module-name corpus tests/cases/swift/names.swift -o "$names/names$optimization.o"
done
nm "$names"/names-O.o "$names"/names-Onone.o tests/fixtures/swift_shapes_arm64.dylib |
    awk '{print $NF}' | grep '^_\$s' | sed 's/^_//' | sort -u > "$names/mangled.txt"
swift demangle --compact < "$names/mangled.txt" | paste "$names/mangled.txt" - \
    > crates/loader/src/loader/symbols/swift/names.tsv
rm -r "$names"
