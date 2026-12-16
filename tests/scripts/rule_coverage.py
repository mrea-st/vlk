"""Measure which rule checks reach which functions.

Builds the workspace's unit tests for source-based coverage and runs each unit test alone
in the binaries that hold the SMT proofs; a rule check is a test that reached
`Proofs::check`. Writes target/rule-coverage/coverage.tsv, each function of the workspace
with the rule checks that reached it, and target/rule-coverage/summary.md, how many
functions of each module some rule check reached, and the rule checks that reached no
function outside the SMT model and the tests, which check the model alone. Fails when a
test fails.

Run through uv from the repository root, with llvm-profdata and llvm-cxxfilt of the LLVM
that rustc uses on PATH:

    uv run --no-project python -I tests/scripts/rule_coverage.py [--jobs N]
"""

import argparse
import concurrent.futures
import json
import os
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

TARGET = Path("target/coverage")
OUTPUT = Path("target/rule-coverage")
TEST_CODE = re.compile(r"::[a-z_]*tests::")
CHECK = "<vlk_smt::smt::Proofs>::check"


def owner(function):
    """The path a function's crate and module are read from: the type of an
    implementation, `<T>::f` or `<T as Trait>::f`, else the function's own."""
    if function.startswith("<"):
        return re.split(r" as |>", function[1:], maxsplit=1)[0]
    return function


def workspace(function):
    return owner(function).startswith(("vlk::", "vlk_")) and not TEST_CODE.search(function)


def model(function):
    """The SMT model the rule checks translate into, as against the code they check;
    the whole-function checker is code under test."""
    path = owner(function)
    return path.startswith("vlk_smt::") and not path.startswith("vlk_smt::smt::validate::")


def build():
    environment = dict(os.environ)
    environment["RUSTFLAGS"] = (
        environment.get("RUSTFLAGS", "") + " -C instrument-coverage"
    ).strip()
    environment["CARGO_TARGET_DIR"] = str(TARGET)
    environment["LLVM_PROFILE_FILE"] = str(TARGET.resolve() / "build-%p.profraw")
    command = [
        "cargo",
        "test",
        "--release",
        "--workspace",
        "--lib",
        "--features",
        "validate",
        "--no-run",
        "--message-format=json-render-diagnostics",
    ]
    built = subprocess.run(command, env=environment, stdout=subprocess.PIPE, text=True, check=True)
    binaries = []
    for line in built.stdout.splitlines():
        message = json.loads(line)
        if (
            message.get("reason") == "compiler-artifact"
            and message.get("executable")
            and message["profile"]["test"]
        ):
            binaries.append(message["executable"])
    return binaries


def tests(binary):
    listed = subprocess.run(
        [binary, "--list", "--format", "terse"],
        env=dict(os.environ, LLVM_PROFILE_FILE=str(TARGET.resolve() / "list-%p.profraw")),
        stdout=subprocess.PIPE,
        text=True,
        check=True,
    ).stdout
    return [line.removesuffix(": test") for line in listed.splitlines() if line.endswith(": test")]


def run(binary, name, profile, every):
    """The functions the test entered, and with `every` all the functions the binary
    counts."""
    environment = dict(os.environ, LLVM_PROFILE_FILE=str(profile.resolve()), VLK_REQUIRE_TOOLS="1")
    ran = subprocess.run(
        [binary, "--exact", name, "--test-threads", "1", "-q"],
        check=False,
        env=environment,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if ran.returncode != 0:
        return f"{name} failed:\n{ran.stdout}"
    merged = profile.with_suffix(".profdata")
    command = ["llvm-profdata", "merge", str(profile), "-o", str(merged)]
    if not every:
        command.insert(2, "--sparse")
    subprocess.run(command, check=True)
    shown = subprocess.run(
        ["llvm-profdata", "show", "--all-functions", str(merged)],
        stdout=subprocess.PIPE,
        text=True,
        check=True,
    ).stdout
    profile.unlink()
    merged.unlink()
    entered = set()
    counted = set()
    function = None
    for line in shown.splitlines():
        line = line.strip()
        if line.startswith("Function count:") and function:
            counted.add(function)
            if int(line.split(":")[1]) > 0:
                entered.add(function)
        elif line.endswith(":") and " " not in line:
            # An internal function's name is prefixed with its file and a semicolon.
            function = line[:-1].rsplit(";", 1)[-1]
    return entered, counted


def demangled(symbols):
    symbols = sorted(symbols)
    shown = subprocess.run(
        ["llvm-cxxfilt"], input="\n".join(symbols), stdout=subprocess.PIPE, text=True, check=True
    ).stdout.splitlines()
    return {symbol: re.sub(r"::h[0-9a-f]{16}$", "", name) for symbol, name in zip(symbols, shown)}


def module(path):
    """The path without generic arguments, closures and its last segment."""
    depth = 0
    kept = []
    for at, character in enumerate(path):
        if character == "<":
            depth += 1
        elif character == ">" and path[at - 1] != "-":
            depth -= 1
        elif depth == 0:
            kept.append(character)
    segments = [
        segment for segment in "".join(kept).split("::") if segment and not segment.startswith("{")
    ]
    return "::".join(segments[:-1])


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) // 2))
    arguments = parser.parse_args()
    profiles = OUTPUT / "profiles"
    profiles.mkdir(parents=True, exist_ok=True)
    binaries = build()
    every = set()
    failures = []
    work = []
    for number, binary in enumerate(binaries):
        names = tests(binary)
        if not names:
            continue
        result = run(binary, names[0], profiles / f"{number}.profraw", True)
        if isinstance(result, str):
            failures.append(result)
            continue
        counted = result[1]
        if CHECK in demangled(counted).values():
            every |= counted
            work += [(binary, name) for name in names]
    entered = {}
    with concurrent.futures.ThreadPoolExecutor(arguments.jobs) as pool:
        runs = {
            pool.submit(
                run, binary, name, profiles / f"{number}.profraw", False
            ): f"{Path(binary).name} {name}"
            for number, (binary, name) in enumerate(work, len(binaries))
        }
        for done in concurrent.futures.as_completed(runs):
            result = done.result()
            if isinstance(result, str):
                failures.append(result)
            else:
                entered[runs[done]] = result[0]
    if failures:
        sys.exit("\n".join(failures))
    names = demangled(every.union(*entered.values()))
    reached = {
        test: symbols
        for test, symbols in entered.items()
        if any(names[symbol] == CHECK for symbol in symbols)
    }
    by_function = {names[symbol]: set() for symbol in every if workspace(names[symbol])}
    for test, symbols in reached.items():
        for symbol in symbols:
            if workspace(names[symbol]):
                by_function.setdefault(names[symbol], set()).add(test)
    with open(OUTPUT / "coverage.tsv", "w") as table:
        table.write("function\trule checks\treached by\n")
        for function in sorted(by_function):
            checks = sorted(by_function[function])
            table.write(f"{function}\t{len(checks)}\t{' '.join(checks)}\n")
    modules = defaultdict(lambda: [0, 0])
    for function, checks in by_function.items():
        counts = modules[module(owner(function))]
        counts[0] += bool(checks)
        counts[1] += 1
    reached_functions = sum(counts[0] for counts in modules.values())
    with open(OUTPUT / "summary.md", "w") as summary:
        summary.write(
            f"{len(reached)} rule checks reached {reached_functions} of the "
            f"{len(by_function)} functions of the workspace their binaries hold.\n\n"
        )
        summary.write("| Module | Functions reached | Functions |\n| --- | --- | --- |\n")
        summary.writelines(
            f"| `{name}` | {modules[name][0]} | {modules[name][1]} |\n" for name in sorted(modules)
        )
    unchecking = sorted(
        test
        for test, symbols in reached.items()
        if not any(workspace(names[symbol]) and not model(names[symbol]) for symbol in symbols)
    )
    with open(OUTPUT / "summary.md", "a") as summary:
        summary.write(
            f"\n{len(unchecking)} rule checks reached no function outside the SMT model and the tests:\n\n"
        )
        summary.writelines(f"- `{test}`\n" for test in unchecking)


if __name__ == "__main__":
    main()
