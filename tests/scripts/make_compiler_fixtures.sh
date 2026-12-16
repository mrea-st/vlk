#!/usr/bin/env bash
# Build the same programs with compilers from about four years back to the
# latest release, into tests/fixtures/compilers/. Run it in the compilers image:
#
#   docker compose build fixtures compilers
#   docker compose run --rm compilers
set -euo pipefail
cd "$(dirname "$0")/../.."

ROOT=$(pwd)
OUT=tests/fixtures/compilers
CASES=tests/cases
GCC=(12 13 14 15 16)
CLANG=(15 16 17 18 19 20 21 22 23)
GO=(1.19 1.20 1.21 1.22 1.23 1.24 1.25 1.26 1.27)
RUST=(1.66.1 1.75.0 1.83.0 1.92.0 1.100.1)

rm -rf "$OUT"
mkdir -p "$OUT"

# Builds whose machine code, debug information and printed C equal, once
# addresses are set aside, those of an older release of the same compiler:
# they reach nothing that build does not, so they are not kept.
SAME=(
  calls.clang19 calls.clang20 calls.gcc13 calls.gcc16 control.gcc14
  float.clang17 float.clang19 float.clang20 float.clang21 float.clang23
  integers.clang17 integers.clang18 integers.clang19 integers.clang20
  integers.clang21 integers.clang22 integers.gcc13 loops.clang17
  loops.clang18 loops.clang19 loops.clang20 loops.clang21 memory.clang17
  memory.gcc13 memory.gcc14 structs.clang20 structs.clang21 structs.gcc13
  switch_jumptable.clang17 switch_jumptable.clang19 switch_jumptable.clang20
  switch_jumptable.clang21 switch_jumptable.clang22 switch_jumptable.gcc13
)

# C at -O2 with debug information, which the tests use as ground truth. The
# cases are C17, and GCC 15 onwards defaults to C23, so the standard is fixed.
c_fixture() {
  local name=$1
  shift
  for case in calls control float integers loops memory structs switch_jumptable; do
    [[ " ${SAME[*]} " == *" $case.$name "* ]] && continue
    "$@" "-ffile-prefix-map=$ROOT=." -std=gnu17 -g -O2 -fno-inline -fno-pie -c "$CASES/c/$case.c" -o "$OUT/$case.$name.o"
    ld.lld -m elf_x86_64 --entry=0 --unresolved-symbols=ignore-all -o "$OUT/$case.$name.elf" "$OUT/$case.$name.o"
    rm "$OUT/$case.$name.o"
  done
}
for major in "${GCC[@]}"; do c_fixture "gcc$major" "/opt/gcc-$major/bin/gcc"; done
for major in "${CLANG[@]}"; do c_fixture "clang$major" "clang-$major"; done

for version in "${GO[@]}"; do
  ( cd "$CASES/go" && GO111MODULE=off CGO_ENABLED=0 GOOS=linux GOARCH=amd64 \
      "/opt/go-$version/bin/go" build -trimpath -ldflags "-s -w" -o "$ROOT/$OUT/go_probe.go$version" probe.go )
done

for version in "${RUST[@]}"; do
  rustc "+$version" "--remap-path-prefix=$ROOT=." -O -C strip=debuginfo --crate-name rust_probe \
    -o "$OUT/rust_probe.rust${version%.*}" "$CASES/rust/probe.rs"
done

{
  for major in "${GCC[@]}"; do "/opt/gcc-$major/bin/gcc" --version | head -1; done
  for major in "${CLANG[@]}"; do "clang-$major" --version | head -1; done
  for version in "${GO[@]}"; do "/opt/go-$version/bin/go" version; done
  for version in "${RUST[@]}"; do rustc "+$version" --version; done
  ld.lld --version | head -1
} > "$OUT/toolchain.txt"

leaks=$(grep -rlaF -e "$ROOT" "$OUT" || true)
if [ -n "$leaks" ]; then
  echo "error: build paths found in:" >&2
  echo "$leaks" >&2
  exit 1
fi
echo "compilers: $(find "$OUT" -type f | wc -l | tr -d ' ') files in $OUT"
