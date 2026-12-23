#!/usr/bin/env bash
# Build Windows ARM64 exception tables without a Windows SDK.
set -euo pipefail
cd "$(dirname "$0")/../.."
out=${1:-target/arm64-seh-fixtures}
mkdir -p "$out"
lld-link /lib /machine:arm64 /def:tests/cases/pe/seh_imports.def /out:"$out/imports.lib"
for source in seh.c seh_cpp.cpp; do
  name=${source%.*}
  clang --target=aarch64-pc-windows-msvc -O2 -fno-inline -c "tests/cases/pe/$source" -o "$out/$name.obj"
  lld-link /dll /noentry /nodefaultlib /Brepro /implib:"$out/output.lib" \
    /out:"$out/$name.dll" "$out/$name.obj" "$out/imports.lib"
done
