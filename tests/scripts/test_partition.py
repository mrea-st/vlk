"""Print the nextest filter of one partition of the tests.

    test_partition.py INDEX COUNT TABLE BINARIES
    test_partition.py --seconds JUNIT
    test_partition.py --table SECONDS...

INDEX counts from 1. The tests listed in TABLE, and the rest of each module of
a test binary it lists with `module::*`, go largest first to the partition with the least
seconds so far. BINARIES is the binaries-metadata.json of the build: a table
from an older run may list a binary since removed, which a filter must not
name. A test since removed or renamed can leave a partition with nothing to
run; the job then passes, and the next table no longer lists it. The last
partition also runs everything the table
does not list, so a new test runs before it is listed; the row `* *` gives the
seconds of that, and the last partition starts with them.

--seconds prints each test's share of the time a JUnit report's tests ran;
--table prints the table from such lists, the `test-seconds-N` artifacts of a
CI run.
"""

import collections
import datetime
import itertools
import json
import pathlib
import sys
import xml.etree.ElementTree as ET

# A test this long is listed by itself; shorter ones add to their module's rest.
LISTED_SECONDS = 20
# The rest of a module is listed from this many seconds.
REST_SECONDS = 10


def seconds(report):
    """Each test's share of the time the job ran tests: every moment is divided among
    the tests running then, so the shares add up to that time."""
    spans = {}
    for case in ET.parse(report).getroot().iter("testcase"):
        start = datetime.datetime.fromisoformat(case.get("timestamp")).timestamp()
        spans[f"{case.get('classname')} {case.get('name')}"] = (
            start,
            start + float(case.get("time")),
        )
    share = dict.fromkeys(spans, 0.0)
    edges = sorted({edge for span in spans.values() for edge in span})
    starting = collections.defaultdict(list)
    for test, (start, _) in spans.items():
        starting[start].append(test)
    running = set()
    for edge, following in itertools.pairwise(edges):
        running.update(starting[edge])
        running = {test for test in running if spans[test][1] > edge}
        for test in running:
            share[test] += (following - edge) / len(running)
    lines = (f"{test}\t{took:.3f}" for test, took in sorted(share.items()))
    return "\n".join(["test\tseconds", *lines])


def module(test):
    """The outermost module of a test, empty for one at the root of its crate."""
    return test.partition("::")[0] if "::" in test else ""


def table(lists):
    took = {}
    for path in lists:
        for binary, name, seconds in read(path):
            took[(binary, name)] = max(took.get((binary, name), 0), seconds)
    rest = collections.Counter()
    rows = {}
    for (binary, name), seconds in took.items():
        if seconds >= LISTED_SECONDS:
            rows[f"{binary} {name}"] = seconds
        else:
            rest[(binary, module(name))] += seconds
    rows.update(
        {
            f"{binary} {name}::*": seconds
            for (binary, name), seconds in rest.items()
            if name and seconds >= REST_SECONDS
        }
    )
    rows["* *"] = sum(
        seconds
        for (_, name), seconds in rest.items()
        if not name or seconds < REST_SECONDS
    )
    return "\n".join(
        [
            "test\tseconds",
            *(f"{test}\t{round(seconds)}" for test, seconds in sorted(rows.items())),
        ]
    )


def read(path):
    rows = []
    for line in pathlib.Path(path).read_text().splitlines()[1:]:
        test, seconds = line.split("\t")
        binary, name = test.split(" ", 1)
        rows.append((binary, name, float(seconds)))
    return rows


def partitions(rows, count):
    """The rows of each partition, and its seconds."""
    parts = [[] for _ in range(count)]
    loads = [0.0] * count
    loads[-1] = sum(row[2] for row in rows if row[0] == "*")
    rows = [row for row in rows if row[0] != "*"]
    for row in sorted(rows, key=lambda row: (-row[2], row[0], row[1])):
        least = loads.index(min(loads))
        parts[least].append(row)
        loads[least] += row[2]
    return parts, loads


def expression(rows, part):
    listed = {}
    for binary, name, _ in rows:
        if not name.endswith("*"):
            listed.setdefault((binary, module(name)), []).append(name)
    terms = []
    for binary, name, _ in sorted(part):
        if not name.endswith("*"):
            terms.append(f"(binary_id({binary}) & test(={name}))")
            continue
        term = f"binary_id({binary}) & test(/^{name.removesuffix('*')}/)"
        if names := sorted(listed.get((binary, module(name)), [])):
            term += f" & not ({' | '.join(f'test(={name})' for name in names)})"
        terms.append(f"({term})")
    return " | ".join(terms)


def main():
    if sys.argv[1] == "--seconds":
        print(seconds(sys.argv[2]))
        return
    if sys.argv[1] == "--table":
        print(table(sys.argv[2:]))
        return
    index, count = int(sys.argv[1]), int(sys.argv[2])
    built = json.loads(pathlib.Path(sys.argv[4]).read_text())["rust-binaries"]
    rows = [row for row in read(sys.argv[3]) if row[0] == "*" or row[0] in built]
    parts, _ = partitions(rows, count)
    if index < count:
        print(expression(rows, parts[index - 1]))
    else:
        others = " | ".join(expression(rows, part) for part in parts[:-1] if part)
        print(f"not ({others})" if others else "all()")


if __name__ == "__main__":
    main()
