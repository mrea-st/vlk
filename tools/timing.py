#!/usr/bin/env python3
"""Compare elapsed time, CPU time and peak memory of vlk executables on fixed requests.

The executables take turns, each run waits for a low system load, and all of them
must print the same. A cached request runs once before it is measured.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time


CASES = {
    "rust-function": ("rust_probe", ["--decompile"], ["rust_probe::main"], False),
    "go-function": ("go_probe", ["--decompile"], ["main.main"], False),
    "c-function": ("l2_loop_x64.o", ["--decompile"], ["sum_while"], False),
    "aarch64-function": ("rust_probe_arm64", ["--decompile"], ["rust_probe::main"], False),
    "pe-function": ("pe64.exe", ["--decompile"], ["reg_div"], False),
    "cached-function": ("rust_probe", ["--decompile"], ["rust_probe::main"], True),
    "cached-references": ("rust_probe", ["--xrefs"], ["rust_probe::main"], True),
    "rust-binary": ("rust_probe", ["--decompile"], ["*"], False),
    "go-binary": ("go_probe", ["--decompile"], ["*"], False),
    "go-arm64-binary": ("go_probe_arm64", ["--decompile"], ["*"], False),
    "pe-binary": ("com_x86_64.dll", ["--decompile"], ["*"], False),
}


def measure(command):
    # wait4 reports the use of this child, not the largest of all children.
    with tempfile.TemporaryFile() as output:
        started = time.perf_counter()
        child = subprocess.Popen(command, stdout=output)
        _, status, usage = os.wait4(child.pid, 0)
        wall = time.perf_counter() - started
        child.returncode = os.waitstatus_to_exitcode(status)
        if child.returncode:
            raise SystemExit(f"{' '.join(command)}: exit {child.returncode}")
        output.seek(0)
        digest = hashlib.file_digest(output, "sha256").hexdigest()
    peak = usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024)
    return digest, (wall, usage.ru_utime + usage.ru_stime, peak)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binaries", nargs="+", type=Path)
    parser.add_argument("--case", action="append", choices=CASES, help="default: all")
    parser.add_argument("--runs", type=int, default=5)
    args = parser.parse_args()
    if args.runs < 1:
        parser.error("--runs must be positive")
    binaries = [str(binary.resolve()) for binary in args.binaries]
    with tempfile.TemporaryDirectory() as directory:
        for name in args.case or CASES:
            fixture, operation, selection, cached = CASES[name]
            commands = []
            for index, binary in enumerate(binaries):
                cache = str(Path(directory) / f"{name}-{index}") if cached else "off"
                path = str(Path("tests/fixtures") / fixture)
                commands.append([binary, *operation, "--cache", cache, path, *selection])
                if cached:
                    measure(commands[-1])
            samples = [[] for _ in binaries]
            digests = set()
            for run in range(args.runs):
                for offset in range(len(binaries)):
                    index = (run + offset) % len(binaries)
                    while os.getloadavg()[0] > (os.cpu_count() or 1):
                        time.sleep(15)
                    digest, sample = measure(commands[index])
                    digests.add(digest)
                    samples[index].append(sample)
            for binary, rows in zip(binaries, samples):
                wall, cpu, peak = map(statistics.median, zip(*rows))
                print(json.dumps({
                    "case": name, "binary": binary, "wall_seconds": round(wall, 4),
                    "cpu_seconds": round(cpu, 4), "peak_bytes": int(peak),
                }), flush=True)
            if len(digests) > 1:
                raise SystemExit(f"{name}: the output differs")


if __name__ == "__main__":
    main()
