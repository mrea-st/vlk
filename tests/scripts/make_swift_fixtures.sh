#!/bin/sh
# Swift fixtures: a library of nominal types, built with the macOS SDK and
# stripped of its local symbols, so its type metadata names what is left.
set -eu
cd "$(dirname "$0")/../.."
swiftc -target arm64-apple-macos27.0 -O -parse-as-library -emit-library \
    -module-name shapes tests/cases/swift/shapes.swift -o tests/fixtures/swift_shapes_arm64.dylib
strip -x tests/fixtures/swift_shapes_arm64.dylib
