"""Generate C API libraries from target compiler headers.

Run with UV_CACHE_DIR=target/uv-cache uv run tools/generate_type_library.py.
Clang supplies declarations and record layouts; no binary database is read.
macOS shares signatures identical on arm64 and x86_64; Windows and Linux keep
separate target declarations and layouts. Aggregate values,
long doubles, vectors and blocks are excluded.
"""

import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HEADERS = """assert.h ctype.h dirent.h dlfcn.h err.h errno.h fcntl.h fnmatch.h glob.h
grp.h iconv.h inttypes.h langinfo.h libgen.h locale.h math.h netdb.h poll.h
pthread.h pwd.h regex.h sched.h semaphore.h setjmp.h signal.h spawn.h stdio.h
stdlib.h string.h strings.h sys/event.h sys/file.h sys/ioctl.h sys/mman.h
sys/resource.h sys/select.h sys/socket.h sys/stat.h sys/statvfs.h sys/time.h
sys/times.h sys/uio.h sys/utsname.h sys/wait.h sys/xattr.h syslog.h termios.h
time.h unistd.h utime.h wchar.h wctype.h arpa/inet.h net/if.h netinet/in.h
execinfo.h fts.h ftw.h getopt.h ifaddrs.h search.h sys/ipc.h sys/mount.h sys/msg.h
sys/ptrace.h sys/reboot.h sys/sem.h sys/shm.h utmpx.h""".split()
# Those of a narrower purpose: a name comes from one only where no other header declares it.
NARROW_HEADERS = set("""error.h execinfo.h fts.h ftw.h getopt.h ifaddrs.h libintl.h malloc.h
mntent.h netinet/ether.h obstack.h pty.h resolv.h search.h shadow.h stdio_ext.h sys/auxv.h
sys/ipc.h sys/mount.h sys/msg.h sys/ptrace.h sys/reboot.h sys/sem.h sys/shm.h sys/signalfd.h
sys/swap.h sys/sysmacros.h sys/timerfd.h uchar.h ucontext.h utmp.h utmpx.h""".split())
SCALARS = {"void": 0, "_Bool": 1, "char": 1, "signed char": 1,
           "unsigned char": 1, "short": 2, "unsigned short": 2, "int": 4,
           "unsigned int": 4, "long": 8, "unsigned long": 8, "long long": 8,
           "unsigned long long": 8, "float": 4, "double": 8}
KEEP = {"FILE", "size_t", "ssize_t", "intptr_t", "uintptr_t", "ptrdiff_t"}
KEEP.update(f"{s}int{b}_t" for s in ("", "u") for b in (8, 16, 32, 64))
SCALARS.update({name: 8 for name in ("size_t", "ssize_t", "intptr_t", "uintptr_t", "ptrdiff_t")})
SCALARS.update({f"{s}int{b}_t": b // 8 for s in ("", "u") for b in (8, 16, 32, 64)})
# Names a header declares only in some releases of a system, so that it counts as
# declaring them on that system alone. <dirent.h> of macOS 15 has no size_t.
NOT_IN_EVERY_RELEASE = {("dirent.h", "size_t")}
STANDARD_HEADERS = ["inttypes.h", "stdbool.h", "stddef.h", "stdint.h", "stdlib.h"]


def run(args):
    result = subprocess.run(args, capture_output=True, text=True)
    if result.returncode:
        raise RuntimeError(result.stderr)
    return result.stdout


def compiler_args(clang, sdk, target, extensions=True):
    args = [clang, "-target", target, "-Wno-deprecated-declarations", "-fno-builtin"]
    if sdk:
        args.extend(["-isysroot", str(sdk)])
    if "mingw" in target:
        prefix = "i686" if target.startswith("i686") else "x86_64"
        args.extend(["--sysroot=/usr/" + prefix + "-w64-mingw32", "-D_WIN32_WINNT=0x0602"])
    elif target.startswith("aarch64-linux"):
        args.append("--sysroot=/usr/aarch64-linux-gnu")
    if "linux" in target and extensions:
        args.append("-D_GNU_SOURCE")
    return args


def undefinitions(names):
    return [f"#undef {name}" for name in sorted(set(names)) if re.fullmatch(r"[A-Za-z_]\w*", name)]


def split_parameters(text):
    pieces, start, depth = [], 0, 0
    for at, char in enumerate(text + ","):
        if char == "(":
            depth += 1
        elif char == ")":
            depth -= 1
        elif char == "," and depth == 0:
            pieces.append(text[start:at].strip())
            start = at + 1
    return pieces


def field_declaration(text, name):
    if re.search(r"\(\*+\)", text):
        return re.sub(r"\((\*+)\)", lambda match: f"({match[1]}{name})", text, count=1)
    return f"{text} {name}"


def guid_constants(nodes):
    def unwrap(node):
        while node.get("kind") in ("ImplicitCastExpr", "CStyleCastExpr", "ConstantExpr", "ParenExpr") and len(node.get("inner", [])) == 1:
            node = node["inner"][0]
        return node

    values = {}
    for node in nodes:
        name = node.get("name", "")
        if node.get("kind") != "VarDecl" or not name.startswith(("IID_", "CLSID_")):
            continue
        initializers = [unwrap(inner) for inner in node.get("inner", [])]
        initializers = [inner for inner in initializers if inner.get("kind") == "InitListExpr"]
        if len(initializers) != 1:
            continue
        fields = [unwrap(inner) for inner in initializers[0].get("inner", [])]
        if len(fields) != 4 or fields[3].get("kind") != "InitListExpr":
            continue
        octets = [unwrap(inner) for inner in fields[3].get("inner", [])]
        fields = fields[:3] + octets
        if len(octets) != 8 or any(field.get("kind") != "IntegerLiteral" for field in fields):
            continue
        data = bytearray()
        for field, width in zip(fields, [4, 2, 2] + [1] * 8):
            value = int(field["value"]) & ((1 << (width * 8)) - 1)
            data.extend(value.to_bytes(width, "little"))
        values[name] = list(data)
    return values


def internal(record, target):
    """Whether only the library itself names the members of `record`."""
    return record.endswith("__") if "mingw" in target else record.startswith("struct _")


def extract(clang, sdk, target, source, extensions=True):
    args = compiler_args(clang, sdk, target, extensions) + ["-fsyntax-only", str(source)]
    nodes = json.loads(run(args + ["-Xclang", "-ast-dump=json"]))["inner"]
    typedefs = {n["name"]: n["type"].get("desugaredQualType", n["type"]["qualType"])
                for n in nodes if n.get("kind") == "TypedefDecl"}
    aliased = {n["name"]: n["type"]["qualType"] for n in nodes if n.get("kind") == "TypedefDecl"}
    # Records the headers name by a typedef that printed code can use: its headers are
    # compiled with the default feature macros.
    plain_args = compiler_args(clang, sdk, target, extensions=False) + ["-fsyntax-only", str(source)]
    plain_nodes = json.loads(run(plain_args + ["-Xclang", "-ast-dump=json"]))["inner"]
    public_names = {}
    for name in sorted({n["name"] for n in plain_nodes if n.get("kind") == "TypedefDecl"}):
        record = typedefs.get(name, "")
        if not name.startswith("_") and re.fullmatch(r"(?:struct|union) _\w+", record):
            public_names.setdefault(record, []).append(name)
    enum_nodes = [n for n in nodes if n.get("kind") == "EnumDecl"]
    enum_names = {n["id"]: "enum " + n["name"] for n in enum_nodes if n.get("name")}
    enum_spellings = {}
    for n in nodes:
        if n.get("kind") != "TypedefDecl":
            continue
        pending = list(n.get("inner", []))
        while pending:
            inner = pending.pop()
            if inner.get("kind") == "EnumType":
                ident = inner["decl"]["id"]
                enum_names.setdefault(ident, n["name"])
                enum_spellings[inner["type"]["qualType"]] = ident
            pending.extend(inner.get("inner", []))
    # Query compatible integer types without executing target code.
    probe = source.parent / "enum_types.c"
    candidates = ["int", "unsigned int", "long", "unsigned long", "long long", "unsigned long long", "short", "unsigned short"]
    names = [n["name"] for n in nodes if n.get("name")]
    for n in nodes:
        names.extend(f["name"] for f in n.get("inner", [])
                     if f.get("kind") == "FieldDecl" and f.get("name"))
    lines = [source.read_text(), "#include <stddef.h>"] + undefinitions(names)
    queries = {}
    for i, (ident, name) in enumerate(sorted(enum_names.items(), key=lambda item: item[1])):
        for j, scalar in enumerate(candidates):
            var = f"vlk_enum_{i}_{j}"
            lines.append(f"char {var}[__builtin_types_compatible_p({name}, {scalar}) ? 1 : 2];")
            queries[var] = (ident, scalar)
    record_queries = {}
    layouts = {}
    for i, n in enumerate(nodes):
        if (n.get("kind") != "RecordDecl" or not n.get("completeDefinition")
                or n.get("tagUsed") != "struct" or not n.get("name")):
            continue
        fields = [f for f in n.get("inner", []) if f.get("kind") == "FieldDecl"]
        if any(f.get("isBitfield") or not f.get("name") for f in fields):
            continue
        name = "struct " + n["name"]
        layouts[name] = [0, 0, [0] * len(fields)]
        for kind, expression in [(0, f"sizeof({name})"), (1, f"_Alignof({name})")]:
            var = f"vlk_record_{i}_{kind}"
            lines.append(f"char {var}[{expression}];")
            record_queries[var] = (name, kind, None)
        for j, field in enumerate(fields):
            var = f"vlk_offset_{i}_{j}"
            lines.append(f'char {var}[offsetof({name}, {field["name"]}) + 1];')
            record_queries[var] = (name, 2, j)
    probe.write_text("\n".join(lines))
    probe_args = [arg if arg != str(source) else str(probe) for arg in args]
    enum_types = {}
    for n in json.loads(run(probe_args + ["-Xclang", "-ast-dump=json"]))["inner"]:
        if n.get("name") in queries and n["type"]["qualType"] == "char[1]":
            ident, scalar = queries[n["name"]]
            enum_types[ident] = scalar
        if n.get("name") in record_queries:
            name, kind, index = record_queries[n["name"]]
            count = int(re.fullmatch(r"char\[(\d+)\]", n["type"]["qualType"])[1])
            if kind == 2:
                layouts[name][2][index] = count - 1
            else:
                layouts[name][kind] = count
    for ident, name in enum_names.items():
        if name.startswith("enum "):
            enum_spellings[name] = ident
    tags = {n["tagUsed"] + " " + n["name"] for n in nodes
            if n.get("kind") == "RecordDecl" and n.get("name") and n.get("tagUsed") in ("struct", "union")}
    used_typedefs = set()

    def normalize(text, depth=0):
        if depth > 24:
            return None
        text = re.sub(r"\b(?:restrict|__restrict|_Nonnull|_Nullable|_Null_unspecified)\b", "", text)
        text = " ".join(text.split())
        if text.endswith(" const"):
            text = text[:-6].strip()
        attribute = re.search(r"\s+__attribute__\(\((\w+)\)\)$", text)
        function_text = text[:attribute.start()] if attribute else text
        function = re.fullmatch(r"(.+?)\(\s*(\*+)\s*\)\s*\((.*)\)", function_text)
        if function:
            result, stars, arguments = function.groups()
            convention = attribute[1] if attribute else None
            if convention not in (None, "cdecl", "stdcall", "fastcall", "thiscall", "ms_abi"):
                return None
            result = normalize(result, depth + 1)
            arguments = split_parameters(arguments)
            if not arguments or arguments == [""]:
                # A declaration without a prototype has unknown parameters.
                return None
            normalized = [arg if arg == "..." else normalize(re.sub(r"(?<!\w)const$", "", arg).strip(), depth + 1)
                          for arg in arguments]
            if result is None or any(arg is None for arg in normalized):
                return None
            attribute = convention
            if "mingw" in target and not target.startswith("i686"):
                attribute = "ms_abi"
            attribute = f" __attribute__(({attribute}))" if attribute and attribute != "cdecl" else ""
            return f'{result}{attribute} ({stars})({", ".join(normalized)})'
        if text.endswith("*"):
            inner = normalize(text[:-1], depth + 1)
            if inner and re.search(r"\(\*+\)", inner):
                return re.sub(r"\((\*+)\)", r"(*\1)", inner, count=1)
            pointee = text[:-1].strip()
            qualifier = "const " if pointee.startswith("const ") else ""
            pointee = pointee.removeprefix("const ").strip()
            record = re.fullmatch(r"(?:const )?((?:struct|union) \w+)", inner or "")
            public = public_names.get(record[1], []) if record else []
            if "mingw" not in target and len(public) == 1:
                # A tag of one library's own, by the name every library gives the type.
                used_typedefs.add(public[0])
                return f"{qualifier}{public[0]} *"
            unprintable = inner is None or (record is not None and record[1] not in layouts)
            if unprintable and pointee.startswith("_"):
                # An internal name, as __sigset_t, by the public one it stands for.
                public = [name for name, target in aliased.items()
                          if target == pointee and not name.startswith("_")]
                pointee = public[0] if len(public) == 1 else pointee
            if unprintable and pointee in typedefs and not pointee.startswith("_"):
                if "mingw" not in target:
                    # A public typedef of a type without a printable layout, such
                    # as sigset_t or DIR, is named as its header names it.
                    used_typedefs.add(pointee)
                    return f"{qualifier}{pointee} *"
                # Code printed for Windows includes no header: it names a record by its
                # tag, or by the typedef's name where the header gives it none.
                if typedefs[pointee] in (f"struct {pointee}", f"union {pointee}"):
                    used_typedefs.add(pointee)
                    inner = qualifier + typedefs[pointee]
            return inner + " *" if inner else None
        if text.startswith("volatile "):
            inner = normalize(text[9:], depth + 1)
            return "volatile " + inner if inner else None
        if text.startswith("const "):
            inner = normalize(text[6:], depth + 1)
            if inner and "*" in inner:
                return None
            return "const " + inner if inner else None
        if text in typedefs and text not in KEEP:
            used_typedefs.add(text)
            return normalize(typedefs[text], depth + 1)
        if text in SCALARS or text in KEEP or text in tags:
            return text
        if text in enum_spellings:
            return enum_types.get(enum_spellings[text])
        return None

    records = {}
    for n in nodes:
        if n.get("kind") != "RecordDecl" or not n.get("completeDefinition") or n.get("tagUsed") != "struct":
            continue
        name = "struct " + n.get("name", "")
        layout = layouts.get(name)
        fields = [f for f in n.get("inner", []) if f.get("kind") == "FieldDecl"]
        if not layout or len(fields) != len(layout[2]) or any(f.get("isBitfield") for f in fields):
            continue
        size, align, offsets = layout
        members = []
        for f, offset in zip(fields, offsets):
            ty = normalize(f["type"]["qualType"])
            base = (ty or "").removeprefix("const ")
            width = SCALARS["uintptr_t"] if ty and (ty.endswith("*") or re.search(r"\(\*+\)", ty)) else SCALARS.get(base, 0)
            if ty and re.search(r"\(\*+\)", ty) and (offset % width or align < width):
                # A naturally aligned declaration cannot describe a packed callback.
                continue
            # Unknown and array fields retain their bytes as padding.
            if width and f.get("name"):
                members.append([offset, f["name"], ty, width])
        if size and align and all(o + w <= size and o % w == 0 and align >= w
                                  for o, _, _, w in members):
            records[name] = {"size": size, "align": align,
                             "opaque": internal(name, target),
                             "fields": members}

    # The compiler knows the format strings of the C library's own functions
    # as builtins, which -fno-builtin hides.
    builtin_args = [arg for arg in args if arg != "-fno-builtin"]
    formatted = {n["name"] for n in json.loads(run(builtin_args + ["-Xclang", "-ast-dump=json"]))["inner"]
                 if n.get("kind") == "FunctionDecl" and any(c.get("kind") == "FormatAttr" for c in n.get("inner", []))}
    functions = {}
    parameter_names = {}
    conventions = {}
    rejected = 0
    for n in nodes:
        if n.get("kind") != "FunctionDecl" or n.get("storageClass") == "static" or n.get("isImplicit"):
            continue
        name = n["name"]
        if any(c.get("kind") == "UnavailableAttr" or
               (c.get("kind") == "AvailabilityAttr" and c.get("platform") == "macos" and c.get("unavailable"))
               for c in n.get("inner", [])):
            continue
        if any(c.get("kind") == "CompoundStmt" for c in n.get("inner", [])):
            rejected += 1
            continue
        function_type = n["type"]["qualType"]
        result, _, parameters = function_type.partition("(")
        if parameters.lstrip().startswith("*"):
            rejected += 1
            continue
        return_type = normalize(result.strip())
        parameter_types = [normalize(p["type"]["qualType"]) for p in n.get("inner", []) if p.get("kind") == "ParmVarDecl"]
        types = [return_type] + parameter_types
        if return_type is None or not (return_type.endswith("*") or return_type.removeprefix("const ") in SCALARS) or any(
                t is None or not (t.endswith("*") or re.search(r"\(\*+\)", t) or t.removeprefix("const ") in SCALARS)
                for t in parameter_types):
            rejected += 1
            continue
        if " ()" in n["type"]["qualType"]:
            rejected += 1
            continue
        conventions[name] = "stdcall" if "stdcall" in n["type"]["qualType"] else "c"
        if n.get("variadic"):
            # A checked variant takes the format of the function it checks.
            if re.sub(r"^__(\w+)_chk$", r"\1", name) in formatted and parameter_types and parameter_types[-1] == "const char *":
                # The parameter named format is the format string (see tables.rs).
                parameter_types[-1] = "const char *format"
            parameter_types.append("...")
        functions[name] = return_type + " " + name + "(" + (", ".join(parameter_types) or "void") + ")"
        names = [parameter.get("name", "") for parameter in n.get("inner", [])
                 if parameter.get("kind") == "ParmVarDecl"]
        if any(names):
            parameter_names[name] = names
    # Typedef and enum spelling is retained for provenance, even where the
    # runtime deliberately uses a scalar type or declines the signature.
    aliases = {name: typedefs[name] for name in sorted(used_typedefs)
               if not any(c in typedefs[name] for c in ("/", "\\"))}
    constants = {}
    for n in enum_nodes:
        if n["id"] not in enum_names or n["id"] not in enum_types:
            continue
        values = {}
        current = -1
        for c in n.get("inner", []):
            if c.get("kind") != "EnumConstantDecl":
                continue
            pending = list(c.get("inner", []))
            value = None
            while pending:
                expr = pending.pop()
                if "value" in expr and expr.get("kind") == "ConstantExpr":
                    value = int(expr["value"])
                    break
                pending.extend(expr.get("inner", []))
            current = current + 1 if value is None else value
            values[c["name"]] = current
        constants[enum_names[n["id"]]] = {"type": enum_types[n["id"]], "values": values}
    return {"functions": functions, "parameter_names": parameter_names, "records": records,
            "typedefs": aliases, "enums": constants, "conventions": conventions,
            "guids": guid_constants(nodes)}, rejected


def header_variables(clang, sdk, target, headers):
    variables = {}
    include_depths = {}
    pointer_size = 4 if target.startswith("i686") else 8
    scalar_sizes = dict(SCALARS)
    if "mingw" in target:
        scalar_sizes["long"] = scalar_sizes["unsigned long"] = 4
    for name in ["size_t", "ssize_t", "intptr_t", "uintptr_t", "ptrdiff_t"]:
        scalar_sizes[name] = pointer_size
    with tempfile.TemporaryDirectory() as temp:
        source = Path(temp) / "variables.c"
        for header in sorted(headers, key=lambda h: (len(h), h)):
            prefix = "#include <winsock2.h>\n#include <windows.h>\n" if "mingw" in target else ""
            source.write_text(prefix + f"#include <{header}>\n")
            args = compiler_args(clang, sdk, target)
            result = subprocess.run(args + ["-fsyntax-only", str(source), "-H",
                                            "-Xclang", "-ast-dump=json"],
                                    capture_output=True, text=True)
            if result.returncode:
                raise RuntimeError(result.stderr)
            nodes = json.loads(result.stdout)["inner"]
            depths = {str(source): 0}
            for line in result.stderr.splitlines():
                match = re.fullmatch(r"(\.+) (.+)", line)
                if match:
                    depths[match[2]] = len(match[1])
            checks = []
            for node in nodes:
                location = node.get("loc", {})
                if node.get("kind") != "VarDecl" or node.get("storageClass") != "extern":
                    continue
                name = node.get("name")
                ty = node["type"]["qualType"]
                scalar = re.sub(r"\b(const|volatile)\b", "", ty).strip()
                size = pointer_size if ty.endswith("*") else scalar_sizes.get(scalar)
                if name and size and "(" not in ty and "[" not in ty:
                    # Prefer the public header with the shortest include chain.
                    parent = location.get("includedFrom", {}).get("file", "")
                    depth = depths.get(parent, len(nodes))
                    if name not in variables or depth < include_depths[name]:
                        variables[name] = {"type": ty, "size": size}
                        include_depths[name] = depth
                    checks.append(f'_Static_assert(sizeof({name}) == {size}, "{name}");')
            source.write_text(source.read_text() + "\n".join(checks) + "\n")
            run(args + ["-fsyntax-only", str(source)])
    return variables


KINDS = {"FunctionDecl": "functions", "VarDecl": "variables", "TypedefDecl": "types", "RecordDecl": "records"}


def header_declarations(clang, sdk, target, headers):
    """For each header included alone with the compiler's default feature macros, as
    printed C is compiled: the headers it includes directly, and the kind of each
    function, variable, typedef and record it declares with how often its functions
    name it."""
    args = compiler_args(clang, sdk, target, extensions=False)
    found = {}
    with tempfile.TemporaryDirectory() as temp:
        source = Path(temp) / "header.c"
        for header in headers:
            source.write_text(f"#include <{header}>\n")
            result = subprocess.run(
                args + ["-fsyntax-only", "-H", str(source), "-Xclang", "-ast-dump=json"],
                capture_output=True,
                text=True,
            )
            if result.returncode:
                raise RuntimeError(result.stderr)
            files = [(len(m[1]), os.path.realpath(m[2])) for m in re.finditer(r"^(\.+) (.+)$", result.stderr, re.M)]
            nodes = json.loads(result.stdout)["inner"]
            signatures = " ".join(
                node["type"]["qualType"] for node in nodes if node.get("kind") == "FunctionDecl" and "type" in node
            )
            uses = Counter(re.findall(r"(?:(?:struct|union) )?\w+", signatures))
            names = {}
            for node in nodes:
                kind, name = node.get("kind"), node.get("name")
                if not name or node.get("isImplicit") or kind not in KINDS:
                    continue
                if kind == "VarDecl" and node.get("storageClass") != "extern":
                    continue
                if kind == "RecordDecl":
                    if not node.get("completeDefinition") or node.get("tagUsed") not in ("struct", "union"):
                        continue
                    name = node["tagUsed"] + " " + name
                names[name] = (KINDS[kind], uses[name])
            found[header] = {
                "path": files[0][1],
                "includes": {path for depth, path in files if depth == 2},
                "names": names,
            }
    return found


def declaring_headers(primary, portable):
    """The headers that declare each name of `primary`: those that also declare it in
    `portable`, then the rest, each preferred first. Preferred is one of a wide
    purpose; then one most of the others include directly, as the base they share; then one
    whose functions name it most; then one declaring fewest names. What <stddef.h>
    declares comes from there."""
    candidates = {}
    for header, found in primary.items():
        for name in found["names"]:
            candidates.setdefault(name, []).append(header)
    result = {kind: {} for kind in sorted(KINDS.values())}
    for name, headers in sorted(candidates.items()):

        wide = [h for h in headers if h not in NARROW_HEADERS] or headers

        def rank(header, name=name, wide=wide):
            found = primary[header]
            includers = sum(found["path"] in primary[other]["includes"] for other in wide)
            return (header != "stddef.h", header not in wide, -includers, -found["names"][name][1], len(found["names"]), header)

        headers = sorted(headers, key=rank)
        shared = [
            h
            for h in headers
            if name in portable.get(h, {}).get("names", {}) and (h, name) not in NOT_IN_EVERY_RELEASE
        ]
        result[primary[headers[0]]["names"][name][0]][name] = [shared, [h for h in headers if h not in shared]]
    return result


def listed_declarations(path):
    """The names each header declares, as the table of declaring headers at `path` lists them,
    in the form `header_declarations` returns."""
    found = {}
    for entry, (shared, other) in json.loads(path.read_text()).items():
        for header in shared + other:
            found.setdefault(header, {"names": {}})["names"][entry.split(" ", 1)[1]] = None
    return found


def default_declarations(clang, target, headers, functions):
    """The functions whose declaration, as the headers make it with the default
    feature macros, differs from the one in `functions`."""
    args = compiler_args(clang, None, target, extensions=False)
    with tempfile.TemporaryDirectory() as temp:
        source = Path(temp) / "check.c"
        lines = [f"#include <{h}>" for h in headers]
        for i, (name, declaration) in enumerate(functions.items()):
            alias = f"vlk_api_{i}"
            lines.extend([
                f"#ifdef {name}",
                f"#undef {name}",
                "#endif",
                f"typedef {declaration.replace(name + '(', '(*' + alias + ')(', 1)};",
                f'_Static_assert(__builtin_types_compatible_p(__typeof__(&{name}), {alias}), "{name}");',
            ])
        source.write_text("\n".join(lines) + "\n")
        result = subprocess.run(args + ["-fsyntax-only", "-ferror-limit=0", str(source)], capture_output=True, text=True)
    undeclared = set(re.findall(r"use of undeclared identifier '(\w+)'", result.stderr))
    failed = set(re.findall(r'static assertion failed[^"]*"(\w+)"', result.stderr))
    return failed - undeclared


def default_overrides(clang, target, headers, names):
    """The declarations of `names` the headers make with the default feature
    macros, as printed code is compiled, where they declare the same symbol."""
    with tempfile.TemporaryDirectory() as temp:
        source = Path(temp) / "headers.c"
        source.write_text("".join(f"#include <{h}>\n" for h in headers))
        data, _ = extract(clang, None, target, source, extensions=False)
        args = compiler_args(clang, None, target, extensions=False)
        nodes = json.loads(run(args + ["-fsyntax-only", str(source), "-Xclang", "-ast-dump=json"]))["inner"]
    redirected = {n["name"] for n in nodes if n.get("kind") == "FunctionDecl"
                  and any(c.get("kind") == "AsmLabelAttr" for c in n.get("inner", []))}
    kept = [name for name in names if name in data["functions"] and name not in redirected]
    return ({name: data["functions"][name] for name in kept},
            {name: data["parameter_names"][name] for name in kept if name in data["parameter_names"]})


def header_guids(clang, target, headers):
    with tempfile.TemporaryDirectory() as temp:
        source = Path(temp) / "guids.c"
        source.write_text("#include <initguid.h>\n" + "".join(f"#include <{h}>\n" for h in headers))
        args = compiler_args(clang, None, target)
        nodes = json.loads(run(args + ["-fsyntax-only", str(source), "-Xclang", "-ast-dump=json"]))["inner"]
        dependencies = run(args + ["-M", "-MT", "guids", str(source)])
        return guid_constants(nodes), dependencies


PROTOTYPES = Path(__file__).resolve().parents[1] / "crates/prototypes/src/prototypes"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--platform", choices=["macos", "windows", "linux"], default="macos")
    parser.add_argument("--sdk", type=Path)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--output", type=Path, default=PROTOTYPES, help="the directory of the tables")
    args = parser.parse_args()
    if args.platform != "macos":
        generate_platform(args)
        return
    sdk = args.sdk or Path(run(["xcrun", "--show-sdk-path"]).strip())
    settings = json.loads((sdk / "SDKSettings.json").read_text())
    with tempfile.TemporaryDirectory() as temp:
        source = Path(temp) / "headers.c"
        source.write_text("".join(f"#include <{h}>\n" for h in HEADERS))
        arm, arm_rejected = extract(args.clang, sdk, "arm64-apple-macos", source)
        x64, x64_rejected = extract(args.clang, sdk, "x86_64-apple-macos", source)
        arm.pop("conventions")
        x64.pop("conventions")
    for target, declarations in zip(["arm64-apple-macos", "x86_64-apple-macos"], [arm, x64]):
        declarations["variables"] = header_variables(args.clang, sdk, target, HEADERS)
    resource = Path(run([args.clang, "-print-resource-dir"]).strip()) / "include"
    header_hashes = {}
    for header in sorted(set(HEADERS + STANDARD_HEADERS)):
        path = sdk / "usr/include" / header
        if path.is_file():
            header_hashes[header] = hashlib.sha256(path.read_bytes()).hexdigest()
        path = resource / header
        if header in STANDARD_HEADERS and path.is_file():
            header_hashes["clang/" + header] = hashlib.sha256(path.read_bytes()).hexdigest()
    source = {"sdk": settings["CanonicalName"],
            "compiler": run([args.clang, "--version"]).splitlines()[0],
            "headers": header_hashes,
            "standard_headers": STANDARD_HEADERS,
            "targets": ["arm64-apple-macos", "x86_64-apple-macos"],
            "rejected_signatures": [arm_rejected, x64_rejected]}
    data = {kind: {k: v for k, v in arm[kind].items() if x64[kind].get(k) == v} for kind in arm}
    for target in source["targets"]:
        verify_target(args.clang, target, HEADERS, data, sdk)
    # The headers printed code includes, compiled as it is; those that
    # declare a name on Linux too, as its dataset lists them, first.
    common = STANDARD_HEADERS + ["stdarg.h", "sys/types.h"]
    macos = header_declarations(args.clang, sdk, "arm64-apple-macos", sorted(set(HEADERS + common)))
    headers = declaring_headers(macos, listed_declarations(PROTOTYPES / "linux-headers.json"))
    write_tables(args.output, "macos", {"source": source, "targets": {"macos": data}, "headers": headers})
    print({kind: len(data[kind]) for kind in arm})


LINUX_HEADERS = [h for h in HEADERS if h != "sys/event.h"] + [
    "error.h", "libintl.h", "malloc.h", "mntent.h", "netinet/ether.h", "obstack.h", "pty.h",
    "resolv.h", "shadow.h", "stdio_ext.h", "sys/auxv.h", "sys/epoll.h", "sys/eventfd.h",
    "sys/inotify.h", "sys/prctl.h", "sys/random.h", "sys/sendfile.h", "sys/signalfd.h",
    "sys/swap.h", "sys/sysinfo.h", "sys/sysmacros.h", "sys/timerfd.h", "sys/vfs.h", "uchar.h",
    "ucontext.h", "utmp.h"]
WINDOWS_HEADERS = """winsock2.h windows.h ws2tcpip.h wininet.h winhttp.h winternl.h
shellapi.h shlobj.h objbase.h wincrypt.h bcrypt.h psapi.h tlhelp32.h iphlpapi.h""".split()
CRT_HEADERS = "stdio.h stdlib.h string.h wchar.h math.h time.h process.h io.h errno.h locale.h ctype.h".split()
WINDOWS_DLLS = "msvcrt ucrtbase kernel32 user32 advapi32 ws2_32 wininet winhttp ntdll shell32 ole32 crypt32 bcrypt psapi iphlpapi".split()


def printed_type(text, target):
    if "mingw" not in target:
        return text
    if target.startswith("i686"):
        text = re.sub(r"\b(size_t|uintptr_t)\b", "uint32_t", text)
        text = re.sub(r"\b(ssize_t|intptr_t|ptrdiff_t)\b", "int32_t", text)
    text = re.sub(r"\bunsigned long\b(?! long)", "uint32_t", text)
    return re.sub(r"(?<!long )\blong\b(?! long)", "int32_t", text)


def verify_target(clang, target, headers, data, sdk=None):
    with tempfile.TemporaryDirectory() as temp:
        check = Path(temp) / "check.c"
        lines = [f"#include <{h}>" for h in headers]
        names = list(data["functions"])
        for text in data["functions"].values():
            names.extend(re.findall(r"struct (\w+)", text))
        for name, record in data["records"].items():
            names.append(name[7:])
            for _, field, text, _ in record["fields"]:
                names.append(field)
                names.extend(re.findall(r"struct (\w+)", text))
        lines.extend(undefinitions(names))

        def as_declared(text):
            # A record without a tag is known to the header by its typedef alone.
            return re.sub(r"\b(?:struct|union) (\w+)",
                          lambda m: m[1] if data["typedefs"].get(m[1]) == m[0] else m[0], text)

        for i, (name, declaration) in enumerate(data["functions"].items()):
            alias = f"vlk_api_{i}"
            pointer = as_declared(declaration).replace(name + "(", "(*" + alias + ")(", 1)
            if target.startswith("i686") and data["conventions"].get(name) == "stdcall":
                pointer = pointer.replace("(*", "(__attribute__((stdcall)) *", 1)
            lines.extend([f"typedef {pointer};",
                          f'_Static_assert(__builtin_types_compatible_p(__typeof__(&{name}), {alias}), "{name}");'])
        # Compare both the original layout and the exact padded representation
        # against the compiler for this target.
        lines.extend(["#include <stddef.h>", "#include <stdint.h>"])
        rename = lambda text: re.sub(r"\bstruct (\w+)", r"struct vlk_header_\1", text)
        tags = set(data["records"])
        for record in data["records"].values():
            for _, _, text, _ in record["fields"]:
                tags.update(re.findall(r"struct \w+", text))
        lines.extend(rename(tag) + ";" for tag in sorted(tags))
        for name, record in data["records"].items():
            members, offset = [], 0
            for at, field, text, width in record["fields"]:
                if at > offset:
                    members.append(f"uint8_t gap_0x{offset:x}[{at-offset}];")
                members.append(field_declaration(rename(printed_type(text, target)), field) + ";")
                if re.search(r"\(\*+\)", text):
                    alias = f"vlk_field_{len(lines)}"
                    lines.extend([f"typedef {field_declaration(as_declared(text), alias)};",
                                  f'_Static_assert(__builtin_types_compatible_p(__typeof__((({name} *)0)->{field}), {alias}), "{field}");'])
                offset = at + width
            if offset < record["size"]:
                members.append(f'uint8_t gap_0x{offset:x}[{record["size"]-offset}];')
            members[0] = f'_Alignas({record["align"]}) ' + members[0]
            tag = rename(name)
            lines.append(tag + " {" + "".join(members) + "};")
            for spelling in [name, tag]:
                lines.extend([f'_Static_assert(sizeof({spelling}) == {record["size"]}, "size");',
                              f'_Static_assert(_Alignof({spelling}) == {record["align"]}, "alignment");'])
                for at, field, _, _ in record["fields"]:
                    lines.append(f'_Static_assert(offsetof({spelling}, {field}) == {at}, "offset");')
        check.write_text("\n".join(lines))
        run(compiler_args(clang, sdk, target) + ["-std=gnu11", "-fsyntax-only", str(check)])


# The kinds of entries vlk reads, and how it asks for them. Of the typedefs it asks for one.
READ = {"records": "record", "variables": "variable", "imports": "import"}
READ_TYPEDEFS = {"time_t"}


def write_tables(directory, platform, result):
    """Writes a table of what vlk reads for each target and of the declaring headers to
    `directory`, and the rest, which tells what they were made from, beside them."""
    rest = {}
    for target, data in result["targets"].items():
        names = data["parameter_names"]
        entries = {
            "function " + name: [text, *names.get(name, [])] for name, text in data["functions"].items()
        }
        for kind, key in READ.items():
            entries.update({f"{key} {name}": value for name, value in data.get(kind, {}).items()})
        entries.update({f"typedef {name}": data["typedefs"][name] for name in READ_TYPEDEFS & data["typedefs"].keys()})
        for name, value in sorted(data["guids"].items()):
            entries.setdefault("guid " + bytes(value).hex(), []).append(name)
        if target.startswith("i686"):
            entries.update({"convention " + name: value for name, value in data["conventions"].items()})
        write_table(directory / f"{table_name(platform, target)}.json", entries)
        read = {"functions", "parameter_names", "guids", *READ}
        rest[target] = {kind: value for kind, value in data.items() if kind not in read}
    if "headers" in result:
        write_table(directory / f"{platform}-headers.json", {
            f"{kind.removesuffix('s')} {name}": found
            for kind, names in result["headers"].items() for name, found in names.items()
        })
    source = '{\n"source":' + encode(result["source"]) + ',\n"targets":' + targets_text(rest)
    (directory / f"{platform}.source.json").write_text(source + "\n}\n")


def table_name(platform, target):
    return platform if platform == target else f"{platform}-{target.split('-')[0]}"


def write_table(path, entries):
    # One entry on each line in the order of the names, which vlk searches without reading the rest.
    lines = [encode(name) + ":" + encode(value) for name, value in sorted(entries.items())]
    path.write_text("{\n" + ",\n".join(lines) + "\n}\n")


def encode(value):
    return json.dumps(value, separators=(",", ":"), sort_keys=True)


def targets_text(targets):
    # One entry per line keeps generated diffs reviewable.
    texts = []
    for target, data in sorted(targets.items()):
        sections = []
        for kind, value in sorted(data.items()):
            if isinstance(value, dict):
                entries = [encode(k) + ":" + encode(v) for k, v in sorted(value.items())]
                value_text = "{\n" + ",\n".join(entries) + "\n}"
            else:
                value_text = encode(value)
            sections.append(encode(kind) + ":" + value_text)
        texts.append(encode(target) + ":{\n" + ",\n".join(sections) + "\n}")
    return "{\n" + ",\n".join(texts) + "\n}"


def generate_platform(args):
    windows = args.platform == "windows"
    headers = WINDOWS_HEADERS + CRT_HEADERS if windows else LINUX_HEADERS
    targets = (["x86_64-w64-mingw32", "i686-w64-mingw32"] if windows else
               ["x86_64-linux-gnu", "aarch64-linux-gnu"])
    datasets = {}
    header_hashes = {}
    groups = ([h for h in WINDOWS_HEADERS if h != "winhttp.h"],
              ["winsock2.h", "windows.h", "winhttp.h"], CRT_HEADERS) if windows else [headers]
    for target in targets:
        # The renderer's long is LP64. Use exact-width scalars for LLP64.
        bits = 32 if target.startswith("i686") else 64
        SCALARS["long"] = SCALARS["unsigned long"] = 4 if windows else 8
        for name in ["size_t", "ssize_t", "intptr_t", "uintptr_t", "ptrdiff_t"]:
            SCALARS[name] = bits // 8
        exports = {}
        if windows:
            prefix = "i686" if bits == 32 else "x86_64"
            for dll in WINDOWS_DLLS:
                archive = Path(f"/usr/{prefix}-w64-mingw32/lib/lib{dll}.a")
                symbols = run(["llvm-nm", "--defined-only", str(archive)])
                for symbol in re.findall(r"\b__imp_([^\s]+)", symbols):
                    if bits == 32:
                        symbol = symbol.removeprefix("_")
                    symbol = symbol.split("@")[0]
                    exports.setdefault(symbol, []).append(dll + ".dll")
        if windows:
            archive = Path(f"/usr/{prefix}-w64-mingw32/lib/libucrt.a")
            symbols = run(["llvm-nm", "-A", "--defined-only", str(archive)])
            for dll, symbol in re.findall(r":lib(api-ms-win-crt-[^:]+-l1-1-0)s\d+\.o:.*\b__imp_([^\s]+)", symbols):
                if bits == 32:
                    symbol = symbol.removeprefix("_")
                symbol = symbol.split("@")[0]
                exports.setdefault(symbol, []).append(dll + ".dll")
        data = {kind: {} for kind in ["functions", "parameter_names", "records", "typedefs", "enums", "conventions", "guids"]}
        conflicts = {kind: set() for kind in data}
        hashes = {}
        rejected = 0
        for group in groups:
            with tempfile.TemporaryDirectory() as temp:
                source = Path(temp) / "headers.c"
                source.write_text("".join(f"#include <{h}>\n" for h in group))
                extracted, count = extract(args.clang, None, target, source)
                rejected += count
                if windows:
                    extracted["functions"] = {k: v for k, v in extracted["functions"].items() if k in exports}
                    extracted["parameter_names"] = {
                        k: v for k, v in extracted["parameter_names"].items() if k in exports
                    }
                verify_target(args.clang, target, group, extracted)
                dependencies = run(compiler_args(args.clang, None, target) + ["-M", "-MT", "headers", str(source)])
                if windows:
                    extracted["guids"], guid_dependencies = header_guids(args.clang, target, group)
                    dependencies += " " + guid_dependencies
                for dependency in dependencies.replace("\\\n", " ").split()[1:]:
                    path = Path(dependency)
                    if path.is_file() and dependency.startswith("/usr/"):
                        hashes[str(path.relative_to("/usr"))] = hashlib.sha256(path.read_bytes()).hexdigest()
                for kind, entries in extracted.items():
                    for name, value in entries.items():
                        if name in conflicts[kind]:
                            continue
                        if name in data[kind] and data[kind][name] != value:
                            data[kind].pop(name)
                            conflicts[kind].add(name)
                        else:
                            data[kind][name] = value
        header_hashes[target] = hashes
        data["functions"] = {k: v for k, v in data["functions"].items() if k in data["conventions"]}
        data["parameter_names"] = {
            k: v for k, v in data["parameter_names"].items() if k in data["functions"]
        }
        if windows:
            # Import archives associate declarations with their exporting DLL.
            data["imports"] = {dll + "!" + name: name for name in data["functions"]
                               for dll in exports[name]}
            for kind in ["functions", "records"]:
                data[kind] = json.loads(printed_type(json.dumps(data[kind]), target))
        data["conventions"] = {name: data["conventions"][name] for name in data["functions"]}
        data["rejected_signatures"] = rejected
        data["calling_convention"] = "stdcall" if bits == 32 else "win64" if windows else "c"
        data["variables"] = header_variables(args.clang, None, target, headers)
        datasets[target] = data
        print(target, {kind: len(data[kind]) for kind in ["functions", "records", "typedefs"]})
    result = {"source": {"compiler": run([args.clang, "--version"]).splitlines()[0],
              "headers": headers, "guid_header": "initguid.h" if windows else None, "header_sha256": header_hashes}, "targets": datasets}
    if not windows:
        # The headers printed code includes, compiled with the default feature
        # macros; those that declare a name on macOS too, given its SDK, first.
        common = STANDARD_HEADERS + ["stdarg.h", "sys/types.h"]
        linux = header_declarations(args.clang, None, "x86_64-linux-gnu", sorted(set(LINUX_HEADERS + common)))
        macos = {}
        if args.sdk:
            macos = header_declarations(args.clang, args.sdk, "arm64-apple-macos", sorted(set(HEADERS + common)))
            result["source"]["portable"] = json.loads((args.sdk / "SDKSettings.json").read_text())["CanonicalName"]
        result["headers"] = declaring_headers(linux, macos)
        for target, data in datasets.items():
            differing = default_declarations(args.clang, target, headers, data["functions"])
            # Some declarations the extensions make unprintable, such as the
            # transparent union of a socket address, are plain without them.
            missing = {name for name in result["headers"]["functions"] if name not in data["functions"]}
            functions, names = default_overrides(args.clang, target, headers, differing | missing)
            data["conventions"].update({name: "c" for name in functions})
            data["functions"].update(functions)
            data["parameter_names"].update(names)
            left = default_declarations(args.clang, target, headers, data["functions"])
            print(target, "declared as with the default feature macros:", sorted(functions),
                  "otherwise:", sorted(left))
    write_tables(args.output, args.platform, result)


if __name__ == "__main__":
    main()
