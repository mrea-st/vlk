#!/bin/sh
# Optional bounded proofs and fuzzing.
set -u
cd "$(dirname "$0")/../.." || exit 1
export CARGO_BUILD_JOBS="${CARGO_BUILD_JOBS:-5}"
export CARGO_PROFILE_RELEASE_INCREMENTAL=true
export UV_CACHE_DIR=target/uv-cache
mkdir -p target/verification

wait_for_load() {
    if [ ! -r /proc/loadavg ]; then
        uptime
        echo 'Skipping the Linux load check: /proc/loadavg is unavailable.'
        return
    fi
    while ! awk -v limit="$(($(nproc) * 2))" '{ exit !($1 <= limit) }' /proc/loadavg; do
        uptime
        sleep 15
    done
}

kani_checks() {
    wait_for_load
    cargo kani --workspace --lib -Z unstable-options \
        --harness-timeout 300s --jobs "$CARGO_BUILD_JOBS" \
        --output-format terse --export-json target/verification/kani.json
}

fuzz_checks() {
    uv run --no-project tests/scripts/fuzz_runner_test.py || return 1
    wait_for_load
    uv run --no-project tests/scripts/fuzz.py "$@"
}

mode=${1:-all}
if [ "$#" -gt 0 ]; then shift; fi
status=0
case "$mode" in
    kani) kani_checks || status=1 ;;
    fuzz) fuzz_checks "$@" || status=1 ;;
    all)
        kani_checks || status=1
        fuzz_checks "$@" || status=1
        ;;
    *) echo 'Usage: sh tests/scripts/verify.sh [all|kani|fuzz] [fuzz options]' >&2; exit 2 ;;
esac
exit "$status"
