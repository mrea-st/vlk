"""List the C functions that the frameworks and the system libraries of macOS declare.

Run with UV_CACHE_DIR=target/uv-cache uv run --no-project tools/generate_apple_functions.py.
Clang supplies the declarations. Every object, structure and block is an untyped pointer, so
that printed code needs none of the headers. Functions that pass or return a structure, a
vector or a `long double` by value are left out, as are those whose declarations differ
between arm64 and x86_64.
"""

import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile

PROTOTYPES = Path(__file__).resolve().parents[1] / "crates/prototypes/src/prototypes"
HEADERS = """Foundation/Foundation.h Block.h CommonCrypto/CommonCrypto.h CoreGraphics/CoreGraphics.h
CoreText/CoreText.h IOKit/IOKitLib.h ImageIO/ImageIO.h Security/Security.h
SystemConfiguration/SystemConfiguration.h asl.h copyfile.h launch.h libproc.h mach/mach.h
mach/mach_time.h mach-o/dyld.h malloc/malloc.h notify.h objc/message.h objc/runtime.h os/lock.h
os/log.h os/signpost.h removefile.h sandbox.h sys/sysctl.h uuid/uuid.h xpc/xpc.h""".split()
TARGETS = ["arm64-apple-macos", "x86_64-apple-macos"]
SCALARS = {"void", "char", "signed char", "unsigned char", "short", "unsigned short", "int",
           "unsigned int", "long", "unsigned long", "long long", "unsigned long long", "float",
           "double"}
KEEP = {"size_t", "ssize_t", "intptr_t", "uintptr_t", "ptrdiff_t", "va_list",
        *(f"{sign}int{bits}_t" for sign in ("", "u") for bits in (8, 16, 32, 64))}
# Declared without the parameters that they take.
UNTOLD = {"_objc_msgForward", "method_invoke", "objc_msgSend", "objc_msgSendSuper"}
# What the compiler calls an Objective-C type that is a pointer.
OBJECTS = {"id": "void *", "Class": "void *", "SEL": "const char *", "BOOL": "int8_t", "_Bool": "int8_t",
           "bool": "int8_t"}
QUALIFIERS = re.compile(r"\b(?:_Nonnull|_Nullable|_Null_unspecified|_Nullable_result|restrict|"
                        r"__restrict|volatile|__strong|__autoreleasing|__weak|"
                        r"__unsafe_unretained|__kindof)\b")


def declarations(clang, sdk, target):
    with tempfile.TemporaryDirectory() as temp:
        source = Path(temp) / "headers.m"
        source.write_text("".join(f"#include <{header}>\n" for header in HEADERS))
        args = [clang, "-target", target, "-isysroot", sdk, "-fblocks", "-Wno-everything",
                "-fno-builtin", "-fsyntax-only", str(source), "-Xclang", "-ast-dump=json"]
        nodes = json.loads(subprocess.run(args, capture_output=True, check=True).stdout)["inner"]
    typedefs = {node["name"]: node["type"]["qualType"] for node in nodes if node["kind"] == "TypedefDecl"}
    interfaces = {node["name"] for node in nodes if node["kind"] == "ObjCInterfaceDecl"}
    widths = {}
    enums = {}
    for node in nodes:
        if node["kind"] == "EnumDecl":
            fixed = node.get("fixedUnderlyingType", {})
            widths[node["id"]] = fixed.get("desugaredQualType", fixed.get("qualType", "unsigned int"))
            if node.get("name"):
                enums[node["name"]] = widths[node["id"]]
        elif node["kind"] == "TypedefDecl" and node["type"]["qualType"] == f"enum {node['name']}":
            # An enumeration without a tag goes by the name of its typedef.
            pending = list(node.get("inner", []))
            while pending:
                inner = pending.pop()
                if inner["kind"] == "EnumType":
                    enums.setdefault(node["name"], widths[inner["decl"]["id"]])
                pending.extend(inner.get("inner", []))

    def plain(text, depth=0):
        """The type `text` in what this list uses; none for a value that is no number."""
        text = " ".join(QUALIFIERS.sub("", text).replace("*", "* ").split())
        text = text.replace("* *", "**").replace("* *", "**")
        if depth > 16:
            return None
        if "(^" in text or text.endswith("]"):
            return "void *"
        callback = re.fullmatch(r"([^()]+)\(\*\s*(?:const)?\)\((.*)\)", text)
        if callback:
            result = plain(callback[1], depth + 1)
            types = [argument if argument in ("...", "void") else plain(argument, depth + 1)
                     for argument in split_parameters(callback[2])]
            if result is None or None in types or types == [""]:
                return "void *"
            return f"{result} (*)({', '.join(types)})"
        if "(" in text:
            return "void *"
        if text in OBJECTS:
            return OBJECTS[text]
        if text.endswith(("*", "* const")):
            pointee = text.removesuffix("const").rstrip()[:-1].strip()
            constant = ""
            if "*" not in pointee and re.search(r"^const\b|\bconst$", pointee):
                constant = "const "
                pointee = pointee.removeprefix("const ").removesuffix(" const").strip()
            if pointee in interfaces or re.sub(r"<.*>$", "", pointee) in interfaces:
                return "void *"
            inner = plain(pointee, depth + 1)
            if inner is None:
                return "void *"
            if inner == "void":
                return f"{constant}void *"
            if "(" in inner:
                return "void **"
            if inner.endswith("*"):
                return f"{inner}*" if inner in ("char *", "const char *", "void *") else "void **"
            return f"{constant}{inner} *"
        if text.endswith(">"):
            return "void *"
        text = text.removeprefix("const ").removesuffix(" const")
        if text in KEEP or text in SCALARS:
            return text
        if text.startswith("enum "):
            return plain(enums.get(text[5:], ""), depth + 1)
        if text in typedefs:
            return plain(typedefs[text], depth + 1)
        return None

    functions, names = {}, {}
    for node in nodes:
        inner = node.get("inner", [])
        kinds = {child["kind"] for child in inner}
        if (node["kind"] != "FunctionDecl" or node.get("isImplicit") or node.get("storageClass") == "static"
                or kinds & {"CompoundStmt", "UnavailableAttr"}
                or any(child["kind"] == "AvailabilityAttr" and child.get("unavailable") for child in inner)):
            continue
        name = node["name"]
        # The plain spelling keeps the name of a macro before the result.
        text = node["type"].get("desugaredQualType", node["type"]["qualType"])
        parameters = [child for child in inner if child["kind"] == "ParmVarDecl"]
        if text.endswith("()") or name in UNTOLD:
            continue
        result = plain(text[:result_end(text)])
        types = [plain(parameter["type"]["qualType"]) for parameter in parameters]
        if result is None or None in types or "void" in types:
            continue
        if "(" in result:
            result = "void *"
        if node.get("variadic"):
            if types and "FormatAttr" in kinds:
                types[-1] += " format" if not types[-1].endswith("*") else "format"
            types.append("...")
        space = "" if result.endswith("*") else " "
        functions[name] = f"{result}{space}{name}({', '.join(types) or 'void'})"
        if any("name" in parameter for parameter in parameters):
            names[name] = [parameter.get("name", "") for parameter in parameters]
    return functions, names


def split_parameters(text):
    pieces, start, depth = [], 0, 0
    for at, char in enumerate(text + ","):
        depth += (char == "(") - (char == ")")
        if char == "," and depth == 0:
            pieces.append(text[start:at].strip())
            start = at + 1
    return pieces


def result_end(text):
    """Where the parameters of the function type `text` begin."""
    depth = 0
    for at in range(len(text) - 1, -1, -1):
        depth += (text[at] == ")") - (text[at] == "(")
        if depth == 0:
            return at
    return len(text)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sdk")
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--output", type=Path, default=PROTOTYPES / "apple.json")
    args = parser.parse_args()
    sdk = args.sdk or subprocess.run(["xcrun", "--show-sdk-path"], capture_output=True, text=True, check=True).stdout.strip()
    (arm, names), (x64, _) = (declarations(args.clang, sdk, target) for target in TARGETS)
    # The C library's own have a table with the types of its headers.
    known = json.loads((PROTOTYPES / "macos.json").read_text())["targets"]["macos"]["functions"]
    functions = {name: text for name, text in arm.items() if x64.get(name) == text and name not in known}
    # One function on each line in the order of the names, which vlk searches without reading the rest.
    lines = [json.dumps(name) + ":" + json.dumps([text, *names.get(name, [])], separators=(",", ":"))
             for name, text in sorted(functions.items())]
    args.output.write_text("{\n" + ",\n".join(lines) + "\n}\n")
    print(len(functions))


if __name__ == "__main__":
    main()
