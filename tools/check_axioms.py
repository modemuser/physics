#!/usr/bin/env python3
"""Gate 1: Verify no sorry / admit / axiom / native_decide in Lean files,
and (with --with-lean) verify #print axioms of every cited theorem.
"""
import glob
import json
import os
import re
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = os.path.join(ROOT, "src", "lean")   # the Lean source folder (lakefile.toml: srcDir); records cite Physics/... below it
LIBS = ("Physics", "Laws", "Reached", "Mixed", "TopDown", "Contrib")
BAD_RE = re.compile(r"\b(?:sorry|admit|native_decide)\b|^\s*axiom\b", re.M)
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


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


def static_scan():
    files = []
    for lib in LIBS:
        d = os.path.join(LEAN, lib)
        if os.path.isdir(d):
            files.extend(sorted(glob.glob(os.path.join(d, "**", "*.lean"), recursive=True)))
    bad = []
    for f in files:
        rel = os.path.relpath(f, ROOT)
        code = strip_lean_comments(open(f, encoding="utf-8", errors="replace").read())
        for m in BAD_RE.finditer(code):
            bad.append((rel, m.group(0).strip()))
    print(f"Axiom/sorry static scan: {len(files)} Lean files scanned, {len(bad)} hits")
    for rel, tok in bad[:30]:
        print(f"  BAD {rel}: {tok}")
    return len(bad)


DECL_KW = r"(?:theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque|axiom|example)"


def resolve_decl_qualified(mod, decl):
    """Resolve the true Lean qualified name of `decl` inside module `mod` by walking its namespace stack."""
    rel = mod.replace(".", "/") + ".lean"
    fp = os.path.join(LEAN, rel)
    if not os.path.isfile(fp):
        return f"{mod}.{decl}"
    code = strip_lean_comments(open(fp, encoding="utf-8", errors="replace").read())
    last = decl.split(".")[-1]
    pat = re.compile(r"\b" + DECL_KW + r"\s+(?:[\w.']*\.)?" + re.escape(last) + r"(?![\w'])")
    stack = []
    for line in code.splitlines():
        s = line.strip()
        m_ns = re.match(r"namespace\s+([\w.']+)", s)
        if m_ns:
            stack.append(("namespace", m_ns.group(1).split(".")))
            continue
        m_sec = re.match(r"section(?:\s+([\w.']+))?(?:\s|$)", s)
        if m_sec:
            stack.append(("section", m_sec.group(1).split(".") if m_sec.group(1) else []))
            continue
        m_end = re.match(r"end(?:\s+([\w.']+))?\s*$", s)
        if m_end and stack:
            if not m_end.group(1):
                if stack[-1][0] == "section" and stack[-1][1] == []:
                    stack.pop()
            else:
                parts = m_end.group(1).split(".")
                if stack[-1][1] == parts:
                    stack.pop()
                elif stack[-1][0] == "namespace" and stack[-1][1][-len(parts):] == parts:
                    rem = stack[-1][1][:-len(parts)]
                    if rem:
                        stack[-1] = ("namespace", rem)
                    else:
                        stack.pop()
            continue
        if pat.search(line):
            ns_parts = [p for kind, ps in stack if kind == "namespace" for p in ps]
            ns = ".".join(ns_parts)
            if not ns or decl.startswith(ns + "."):
                return decl
            return f"{ns}.{decl}"
    return f"{mod}.{decl}"


def check_print_axioms():
    # Collect unique cited theorems from registry/results/*.jsonl
    mods = set()
    thms = []
    for rf in sorted(glob.glob(os.path.join(ROOT, "registry/results/*.jsonl"))):
        for line in open(rf, encoding="utf-8"):
            if not line.strip():
                continue
            r = json.loads(line)
            if r.get("status") != "proven":
                continue
            for ref in r.get("lean") or []:
                fk, dot, thm = ref.partition(".")
                if dot and thm:
                    mod = fk.replace("/", ".")
                    mods.add(mod)
                    thms.append(resolve_decl_qualified(mod, thm))

    lines = [f"import {m}" for m in sorted(mods)] + [f"#print axioms {t}" for t in sorted(set(thms))]
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write("\n".join(lines) + "\n")
        tmp_path = tf.name
    try:
        res = subprocess.run(["lake", "env", "lean", tmp_path], cwd=ROOT, capture_output=True, text=True)
        bad = 0
        for line in (res.stdout + "\n" + res.stderr).splitlines():
            if "depends on axioms:" in line:
                ax_part = line.split("depends on axioms:", 1)[1].strip().strip("[]")
                axs = {a.strip() for a in ax_part.split(",") if a.strip()}
                extra = axs - ALLOWED_AXIOMS
                if extra:
                    print("DISALLOWED AXIOMS:", line)
                    bad += 1
        if res.returncode != 0:
            err_lines = [l for l in (res.stdout + "\n" + res.stderr).splitlines() if ": error:" in l or ": error(" in l or "unknown identifier" in l or "Unknown identifier" in l]
            print(f"lake env lean failed ({len(err_lines)} error lines):\n" + "\n".join(err_lines[:40]))
            return 1
        print(f"#print axioms check: {len(set(thms))} theorems checked, {bad} non-standard axiom hits")
        return bad
    finally:
        if os.path.exists(tmp_path):
            os.remove(tmp_path)


if __name__ == "__main__":
    n_bad = static_scan()
    if "--with-lean" in sys.argv:
        n_bad += check_print_axioms()
    sys.exit(1 if n_bad else 0)
