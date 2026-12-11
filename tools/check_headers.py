#!/usr/bin/env python3
"""Gate 6: Verify module docstrings on every Lean file under src/lean/.

Checks:
  1. Every Lean file has a module docstring (`/-! ... -/`) with all five required fields:
     `# <title>`, `**Records:**`, `**Shows:**`, `**Does not show:**`, `**Rests on:**`,
     with non-empty content in each field.
  2. Every name in `**Rests on:**` (unless `none (mathematics only)`) is declared in `src/lean/Physics/PutIns.lean`.
  3. Every id in `**Records:**` (unless `none`) exists in `registry/results/*.jsonl` and that
     record's `lean` or `target_lean` field names this file.
"""
import glob
import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = os.path.join(ROOT, "src", "lean")
LIBS = ("Physics", "Laws", "Reached", "Mixed", "TopDown", "Contrib")


def collect_files():
    files = []
    for lib in LIBS:
        d = os.path.join(LEAN, lib)
        if os.path.isdir(d):
            files.extend(sorted(glob.glob(os.path.join(d, "**", "*.lean"), recursive=True)))
        rf = os.path.join(LEAN, f"{lib}.lean")
        if os.path.isfile(rf):
            files.append(rf)
    return files


def extract_first_moddoc(txt: str):
    i, n = 0, len(txt)
    while i < n:
        if txt[i:i+2] == "--":
            while i < n and txt[i] != "\n":
                i += 1
        elif txt[i:i+3] == "/-!":
            start = i
            depth = 1
            i += 3
            while i < n and depth > 0:
                if txt[i:i+2] == "/-":
                    depth += 1; i += 2
                elif txt[i:i+2] == "-/":
                    depth -= 1; i += 2
                else:
                    i += 1
            return txt[start:i]
        elif txt[i:i+2] == "/-":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if txt[i:i+2] == "/-":
                    depth += 1; i += 2
                elif txt[i:i+2] == "-/":
                    depth -= 1; i += 2
                else:
                    i += 1
        else:
            i += 1
    return None


def load_putins():
    p = os.path.join(LEAN, "Physics", "PutIns.lean")
    src = open(p, encoding="utf-8").read()
    return set(re.findall(r"(?m)^(?:abbrev|structure|def)\s+(\w+)", src))


def load_registry():
    recs = {}
    for p in sorted(glob.glob(os.path.join(ROOT, "registry", "results", "*.jsonl"))):
        for line in open(p, encoding="utf-8"):
            if not line.strip():
                continue
            r = json.loads(line)
            fks = set()
            for field in ("lean", "target_lean"):
                for ref in r.get(field) or []:
                    fks.add(ref.split(".")[0])
            recs[r["id"]] = fks
    return recs


def check_file(fp, valid_putins, recs):
    rel = os.path.relpath(fp, ROOT)
    fk = os.path.relpath(fp, LEAN)[:-5].replace(os.sep, "/")
    txt = open(fp, encoding="utf-8", errors="replace").read()
    doc = extract_first_moddoc(txt)
    if doc is None:
        return [f"{rel}: missing module docstring (/-! ... -/)"]

    body = doc[3:-2] if doc.endswith("-/") else doc[3:]
    errs = []

    if not re.search(r"(?m)^#\s+\S+", body):
        errs.append(f"{rel}: missing '# <title>' in module docstring")

    m_rec = re.search(r"(?m)^\*\*Records:\*\*\s*(.+)$", body)
    m_shw = re.search(r"(?m)^\*\*Shows:\*\*(.*)$", body)
    m_dns = re.search(r"(?m)^\*\*Does not show:\*\*(.*)$", body)
    m_rst = re.search(r"(?m)^\*\*Rests on:\*\*\s*(.+)$", body)

    if not m_rec:
        errs.append(f"{rel}: missing '**Records:**'")
    else:
        val = m_rec.group(1).strip()
        if not val:
            errs.append(f"{rel}: empty '**Records:**'")
        elif val != "none":
            for rid in [x.strip() for x in val.split(",")]:
                if not rid:
                    errs.append(f"{rel}: blank id in '**Records:**'")
                elif rid not in recs:
                    errs.append(f"{rel}: unknown record id '{rid}' in '**Records:**'")
                elif fk not in recs[rid]:
                    errs.append(f"{rel}: record '{rid}' does not name '{fk}' in lean or target_lean")

    if not m_shw:
        errs.append(f"{rel}: missing '**Shows:**'")
    else:
        # Must have non-empty text between **Shows:** and **Does not show:**
        after_shw = body[m_shw.end():]
        next_fld = re.search(r"(?m)^\*\*(?:Does not show|Rests on):\*\*", after_shw)
        seg = (m_shw.group(1) + "\n" + (after_shw[:next_fld.start()] if next_fld else after_shw)).strip()
        if not seg:
            errs.append(f"{rel}: empty '**Shows:**'")

    if not m_dns:
        errs.append(f"{rel}: missing '**Does not show:**'")
    else:
        after_dns = body[m_dns.end():]
        next_fld = re.search(r"(?m)^\*\*Rests on:\*\*", after_dns)
        seg = (m_dns.group(1) + "\n" + (after_dns[:next_fld.start()] if next_fld else after_dns)).strip()
        if not seg:
            errs.append(f"{rel}: empty '**Does not show:**'")

    if not m_rst:
        errs.append(f"{rel}: missing '**Rests on:**'")
    else:
        val = m_rst.group(1).strip()
        if not val:
            errs.append(f"{rel}: empty '**Rests on:**'")
        elif val != "none (mathematics only)":
            for name in [x.strip() for x in val.split(",")]:
                if name not in valid_putins:
                    errs.append(f"{rel}: unknown put-in '{name}' in '**Rests on:**'")

    return errs


def main():
    files = collect_files()
    valid_putins = load_putins()
    recs = load_registry()
    all_errs = []
    for fp in files:
        all_errs.extend(check_file(fp, valid_putins, recs))
    print(f"Header gate: {len(files)} Lean files checked, {len(all_errs)} problems")
    for e in all_errs[:50]:
        print("  ERROR", e)
    if len(all_errs) > 50:
        print(f"  ... and {len(all_errs) - 50} more")
    sys.exit(1 if all_errs else 0)


if __name__ == "__main__":
    main()
