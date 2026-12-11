#!/usr/bin/env python3
"""C2 / Strict-split automated audit across Batch 24 notes and Lean files."""

import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
NOTES_DIR = ROOT / "notes" / "batch24"
LEAN_DIR = ROOT / "Physics" / "Attach" / "Batch24"
OUT_DIR = Path(__file__).resolve().parent

MACHINE_PREFIXES = ("L", "F", "N", "Q", "C1_")
OBSERVER_PREFIXES = ("G",)
MIXED_PREFIXES = ("A", "C2_")


def check_notes():
    issues = []
    note_files = sorted(
        p for p in NOTES_DIR.glob("*.md")
        if re.match(r"^[LFNQGAC]\d+_", p.name)
    )
    for p in note_files:
        text = p.read_text()
        lines = [ln.strip() for ln in text.splitlines() if ln.strip()]
        first = lines[0] if lines else ""
        if p.name.startswith(MACHINE_PREFIXES):
            if not first.startswith("Machine side."):
                issues.append(f"{p.name}: line 1 must start with 'Machine side.' (got {first!r})")
            # Check for forbidden E12 references (allowing explicit negations like 'no E12', 'zero ... E12')
            for idx, ln in enumerate(text.splitlines(), 1):
                if "E12" in ln and not re.search(r"(no|zero|without|never)[^\n.]*`?E12", ln, re.IGNORECASE):
                    issues.append(f"{p.name}:{idx}: unexpected E12 mention in machine-side note: {ln.strip()}")
            # Check for observer interval terms inside F5 FourRenderings or any L/F/N/Q note
            # (Allow explicit negations like "no observer ..."; check "at rest", "light-like", "space-like")
            for idx, ln in enumerate(text.splitlines(), 1):
                if re.search(r"\b(at rest|light-like|space-like)\b", ln, re.IGNORECASE):
                    if not (p.name.startswith("Q3_") and "without the word" in ln):
                        issues.append(f"{p.name}:{idx}: observer interval phrase in machine-side note: {ln.strip()}")
        elif p.name.startswith(OBSERVER_PREFIXES):
            if not first.startswith("Observer side (a reading)."):
                issues.append(f"{p.name}: line 1 must start with 'Observer side (a reading).' (got {first!r})")
            # Check every ## / ### heading mentions reading or Observer side
            for idx, ln in enumerate(text.splitlines(), 1):
                if ln.startswith("## ") and "As a hostile reader" not in ln:
                    if "reading" not in ln.lower() and "observer side" not in ln.lower():
                        issues.append(f"{p.name}:{idx}: G section header lacks reading label: {ln.strip()}")
        elif p.name.startswith(MIXED_PREFIXES):
            if not first.startswith("Mixed sides:"):
                issues.append(f"{p.name}: line 1 must start with 'Mixed sides:' (got {first!r})")
        if "## As a hostile reader would put it:" not in text:
            issues.append(f"{p.name}: missing '## As a hostile reader would put it:' footer")
        # Check for forbidden non-Greek 'chi' words (allow '\chi' in LaTeX math and filenames/Lean ids)
        for idx, ln in enumerate(text.splitlines(), 1):
            for m in re.finditer(r"(?<![A-Za-z_\\])chi(?![A-Za-z_])", ln):
                # Allow inside filenames/URLs/paths/identifiers containing /chi or _chi or backticks? Wait check prose:
                start = max(0, m.start() - 25)
                ctx = ln[start:m.end() + 15]
                if "Night" in ctx or ".lean" in ctx or ".md" in ctx or "fourRenderings" in ctx or "every_root" in ctx or "fun chi" in ctx or "`" in ln[max(0, m.start()-2):m.end()+2]:
                    continue
                issues.append(f"{p.name}:{idx}: bare ASCII 'chi' in prose (use Greek χ): {ctx!r}")
    return len(note_files), issues


def check_lean():
    issues = []
    lean_files = sorted(LEAN_DIR.glob("*.lean"))
    for p in lean_files:
        text = p.read_text()
        # Strip block /- ... -/ and line -- comments before checking for tactics/axioms in code
        code = re.sub(r"/-[\s\S]*?-/", "", text)
        code = re.sub(r"--[^\n]*", "", code)
        if re.search(r"\bsorry\b", code):
            issues.append(f"{p.name}: contains 'sorry' in code")
        if re.search(r"\bnative_decide\b", code):
            issues.append(f"{p.name}: contains 'native_decide' in code")
        if re.search(r"^\s*axiom\s+", code, re.MULTILINE):
            issues.append(f"{p.name}: contains custom 'axiom'")
        if not re.search(r"(Machine side\.|Observer side \(a reading\)\.|Mixed sides:)", text):
            issues.append(f"{p.name}: missing strict-split header line")
        if p.name == "FourRenderings.lean":
            if re.search(r"at rest|light-like|space-like", text, re.IGNORECASE):
                issues.append(f"{p.name}: forbidden observer interval word present")
        if "E12" in text or "FourNullLinks" in text:
            issues.append(f"{p.name}: references E12 / FourNullLinks")
    return len(lean_files), issues


def main():
    n_notes, note_issues = check_notes()
    n_lean, lean_issues = check_lean()
    out = {
        "notes_checked": n_notes,
        "lean_checked": n_lean,
        "note_issues": note_issues,
        "lean_issues": lean_issues,
    }
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2) + "\n")
    lines = [f"notes_checked={n_notes}, note_issues={len(note_issues)}, lean_checked={n_lean}, lean_issues={len(lean_issues)}"]
    lines.extend(["[NOTE] " + x for x in note_issues])
    lines.extend(["[LEAN] " + x for x in lean_issues])
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    print(lines[0])


if __name__ == "__main__":
    main()
