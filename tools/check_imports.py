#!/usr/bin/env python3
"""Check the two-trees import rule (PLAN.md section 2).

Library rules:
  Physics -> Physics, Mathlib
  Laws    -> Laws, Mathlib
  Reached -> Reached, Physics, Laws, Mathlib
  TopDown -> TopDown, Laws, Mathlib (never Physics)
  Contrib -> anything (nothing imports Contrib)

Exit 0 if no violations, exit 1 otherwise.
"""
import collections
import glob
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN_DIR = "src/lean"   # the Lean source folder (lakefile.toml: srcDir); module Physics.E8.Basic is src/lean/Physics/E8/Basic.lean
LIBS = ("Physics", "Laws", "Reached", "Mixed", "TopDown", "Contrib")
ALLOWED = {
    "Physics": {"Physics"},
    "Laws": {"Laws"},
    "Reached": {"Reached", "Physics", "Laws"},
    "Mixed": {"Mixed", "Physics", "Laws", "Reached", "TopDown"},
    "TopDown": {"TopDown", "Laws"},
    "Contrib": {"Contrib", "Physics", "Laws", "Reached", "Mixed", "TopDown"},
}
EXTERNAL_PREFIXES = (
    "Mathlib", "Init", "Std", "Lean", "Batteries", "Qq", "Aesop", "ProofWidgets", "Plausible",
)


def lib_of_module(mod):
    top = mod.split(".")[0]
    return top if top in LIBS else None


def strip_lean_comments(txt):
    out, i, n, depth = [], 0, len(txt), 0
    while i < n:
        if depth == 0 and txt[i:i+2] == "/-":
            depth = 1; out.append("  "); i += 2
        elif depth > 0 and txt[i:i+2] == "/-":
            depth += 1; out.append("  "); i += 2
        elif depth > 0 and txt[i:i+2] == "-/":
            depth -= 1; out.append("  "); i += 2
        elif depth == 0 and txt[i:i+2] == "--":
            while i < n and txt[i] != "\n":
                out.append(" "); i += 1
        elif depth > 0:
            out.append("\n" if txt[i] == "\n" else " "); i += 1
        else:
            out.append(txt[i]); i += 1
    return "".join(out)


def check_all(root=ROOT, verbose=True):
    violations = []
    files = []
    src = os.path.join(root, LEAN_DIR)
    for lib in LIBS:
        lib_dir = os.path.join(src, lib)
        if os.path.isdir(lib_dir):
            files.extend(sorted(glob.glob(os.path.join(lib_dir, "**", "*.lean"), recursive=True)))
        root_file = os.path.join(src, f"{lib}.lean")
        if os.path.isfile(root_file):
            files.append(root_file)

    for f in files:
        rel = os.path.relpath(f, root)
        src_mod = os.path.relpath(f, src)[:-5].replace(os.sep, ".")
        src_lib = lib_of_module(src_mod)
        txt = strip_lean_comments(open(f, encoding="utf-8", errors="replace").read())
        for imp in re.findall(r"^import\s+([\w.]+)", txt, re.M):
            dst_lib = lib_of_module(imp)
            if dst_lib is None:
                if not imp.startswith(EXTERNAL_PREFIXES):
                    violations.append((rel, imp, src_lib, "UNKNOWN"))
                continue
            if dst_lib == "Contrib" and src_lib != "Contrib":
                violations.append((rel, imp, src_lib, dst_lib))
            elif dst_lib not in ALLOWED[src_lib]:
                violations.append((rel, imp, src_lib, dst_lib))

    if verbose:
        by_pair = collections.Counter((s, d) for _, _, s, d in violations)
        files_bad = len({rel for rel, _, _, _ in violations})
        print(f"Import-rule check: {len(files)} files, {files_bad} violating files, {len(violations)} violating edges")
        for (s, d), n in sorted(by_pair.items()):
            print(f"  {s} -> {d}: {n} edges")
        for rel, imp, s, d in violations:
            print(f"  VIOLATION [{s} -> {d}] {rel}: import {imp}")
    return violations


if __name__ == "__main__":
    vs = check_all(verbose=True)
    sys.exit(1 if vs else 0)
