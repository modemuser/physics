#!/usr/bin/env python3
"""Static verification in place of lake build (for use while another session builds Lean).

Checks:
  1. Every import resolves to a file of the new tree (or Mathlib/Lean core).
  2. No import cycle.
  3. Import rule (via tools/check_imports.py).
  4. Every file's primary namespace matches its path.
  5. No leftover old qualified names (TheOne., E8Storeys., etc.) in Lean code.
  6. No forbidden words in Lean files.
"""
import collections
import glob
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "tools"))
LEAN = os.path.join(ROOT, "lean")   # the Lean source folder (lakefile.toml: srcDir)
import check_imports

LIBS = ("Physics", "Laws", "Reached", "Mixed", "TopDown", "Contrib")
EXTERNAL_PREFIXES = (
    "Mathlib", "Init", "Std", "Lean", "Batteries", "Qq", "Aesop", "ProofWidgets", "Plausible",
)

FORBIDDEN_CI_RE = re.compile(
    r"\b(?:theone|the-one|claude|gemini|night\s*\d+|tom|thomas|misera|co-authored)\b"
    r"|/Users/|-Users-"
    r"|(?<![A-Za-z0-9_])[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.(?:org|com|net|edu|de|io|uk)\b",
    re.I,
)
FORBIDDEN_CS_RE = re.compile(r"\bThe\s+One\b")
ALLOW_PHRASES_RE = re.compile(
    r"\bThomas\s+precession\b|\bThomas-Wigner\b|\bThomas-Fermi\b|\bThomas(?:'s|’s)\s+rule\b",
    re.I,
)

OLD_QUAL_RE = re.compile(
    r"(?<![\w.])(?:TheOne|E8Storeys|RootsAsPieces|ForceFromTheStress|ClockCountsLight|"
    r"CoincidenceClock|LightConeCounts|StreamsFromGates|AngleAlgebra|"
    r"GoldenFixedStable|NumbersFromCounts|RecurrenceAndArrow|SelfFedNor|TwoNorsThird|FamiliesCount)\."
)


def strip_lean_comments(txt):
    """Replace Lean line/block comments with spaces while preserving line structure."""
    out = []
    i = 0
    n = len(txt)
    depth = 0
    while i < n:
        if depth == 0 and txt[i:i+2] == "/-":
            depth = 1
            out.append("  ")
            i += 2
        elif depth > 0 and txt[i:i+2] == "/-":
            depth += 1
            out.append("  ")
            i += 2
        elif depth > 0 and txt[i:i+2] == "-/":
            depth -= 1
            out.append("  ")
            i += 2
        elif depth == 0 and txt[i:i+2] == "--":
            while i < n and txt[i] != "\n":
                out.append(" ")
                i += 1
        elif depth > 0:
            out.append("\n" if txt[i] == "\n" else " ")
            i += 1
        else:
            out.append(txt[i])
            i += 1
    return "".join(out)


def collect_files():
    files = []
    for lib in LIBS:
        lib_dir = os.path.join(LEAN, lib)
        if os.path.isdir(lib_dir):
            files.extend(sorted(glob.glob(os.path.join(lib_dir, "**", "*.lean"), recursive=True)))
        rf = os.path.join(LEAN, f"{lib}.lean")
        if os.path.isfile(rf):
            files.append(rf)
    return files


def main():
    files = collect_files()
    mod_to_file = {}
    for f in files:
        rel = os.path.relpath(f, ROOT)
        mod = os.path.relpath(f, LEAN)[:-5].replace(os.sep, ".")
        mod_to_file[mod] = rel

    unresolved = []
    graph = {}
    ns_mismatch = []
    old_qual_hits = []
    forbidden_hits = []

    for f in files:
        rel = os.path.relpath(f, ROOT)
        mod = os.path.relpath(f, LEAN)[:-5].replace(os.sep, ".")
        is_root_file = (os.sep not in os.path.relpath(f, LEAN))
        txt = open(f, encoding="utf-8", errors="replace").read()
        code = strip_lean_comments(txt)

        imps = re.findall(r"^import\s+([\w.]+)", code, re.M)
        internal_imps = []
        for imp in imps:
            if imp.startswith(EXTERNAL_PREFIXES):
                continue
            if imp not in mod_to_file:
                unresolved.append((rel, imp))
            else:
                internal_imps.append(imp)
        graph[mod] = internal_imps

        if not is_root_file:
            nss = re.findall(r"^namespace\s+([\w.]+)", code, re.M)
            if not nss or nss[0] != mod:
                ns_mismatch.append((rel, mod, nss[0] if nss else None))

        for m in OLD_QUAL_RE.finditer(code):
            old_qual_hits.append((rel, m.group(0)))

        txt_masked = ALLOW_PHRASES_RE.sub(" ", txt)
        for m in FORBIDDEN_CI_RE.finditer(txt_masked):
            forbidden_hits.append((rel, m.group(0)))
        for m in FORBIDDEN_CS_RE.finditer(txt_masked):
            forbidden_hits.append((rel, m.group(0)))

    # Cycle detection (3-color DFS)
    color = {}
    cycles = []
    for start in sorted(graph):
        if color.get(start, 0) != 0:
            continue
        stack = [(start, iter(graph[start]))]
        path = [start]
        color[start] = 1
        while stack:
            node, it = stack[-1]
            try:
                nxt = next(it)
                if color.get(nxt, 0) == 1:
                    idx = path.index(nxt)
                    cycles.append(path[idx:] + [nxt])
                elif color.get(nxt, 0) == 0:
                    color[nxt] = 1
                    path.append(nxt)
                    stack.append((nxt, iter(graph.get(nxt, []))))
            except StopIteration:
                color[node] = 2
                stack.pop()
                path.pop()

    print(f"=== Static Check ({len(files)} Lean files) ===")
    print(f"[1] Unresolved imports: {len(unresolved)}")
    for rel, imp in unresolved[:20]:
        print(f"    UNRESOLVED {rel}: import {imp}")

    print(f"[2] Import cycles: {len(cycles)}")
    for cyc in cycles[:10]:
        print(f"    CYCLE: {' -> '.join(cyc)}")

    print("[3] Import-rule check:")
    imp_violations = check_imports.check_all(ROOT, verbose=False)
    by_pair = collections.Counter((s, d) for _, _, s, d in imp_violations)
    bad_files = len({rel for rel, _, _, _ in imp_violations})
    print(f"    Violating files: {bad_files}, edges: {len(imp_violations)}, by pair: {dict(sorted(by_pair.items()))}")

    print(f"[4] Namespace-path mismatches: {len(ns_mismatch)}")
    for rel, exp, got in ns_mismatch[:20]:
        print(f"    NS MISMATCH {rel}: expected {exp}, got {got}")

    print(f"[5] Leftover old qualified names: {len(old_qual_hits)}")
    for rel, tok in old_qual_hits[:20]:
        print(f"    OLD QUAL {rel}: {tok}")

    print(f"[6] Forbidden words in Lean files: {len(forbidden_hits)}")
    for rel, tok in forbidden_hits[:20]:
        print(f"    FORBIDDEN {rel}: {tok!r}")

    hard_fail = bool(unresolved or cycles or ns_mismatch or old_qual_hits or forbidden_hits)
    if "--strict-imports" in sys.argv and imp_violations:
        hard_fail = True
    sys.exit(1 if hard_fail else 0)


if __name__ == "__main__":
    main()
