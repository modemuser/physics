import re
from pathlib import Path

ROOT = Path(".")
lean_dir = ROOT / "Physics/Attach/Batch26"
olean_dir = ROOT / ".lake/build/lib/lean/Physics/Attach/Batch26"
notes_dir = ROOT / "notes/batch26"
sims_dir = ROOT / "sims/batch26"

FORBIDDEN_PROSE = [
    r"\bonly a reading\b",
    r"\bnot adopted\b",
    r"\bput in\b",
    r"\bcopy\b",
    r"\bcopies\b",
    r"\bfamily\b",
    r"\bfamilies\b",
    r"\bmutually exclusive fork\b",
]

def strip_lean_comments(src: str) -> str:
    src = re.sub(r"/-[\s\S]*?-/", "", src)
    src = re.sub(r"--[^\n]*", "", src)
    return src

lean_issues = []
lean_files = sorted(lean_dir.glob("*.lean"))
lean_decls = {}
for lf in lean_files:
    raw = lf.read_text()
    txt = strip_lean_comments(raw)
    for pat in [r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b", r"(?m)^\s*axiom\b"]:
        if re.search(pat, txt):
            lean_issues.append((lf.name, f"matched {pat}"))
    olean = olean_dir / f"{lf.stem}.olean"
    if not olean.exists():
        lean_issues.append((lf.name, f"missing olean {olean}"))
    decls = set(re.findall(r"^(?:theorem|lemma|def)\s+([A-Za-z0-9_.\x27]+)", txt, re.M))
    lean_decls[lf.name] = decls

axiom_issues = []
allowed_ax = {"propext", "Classical.choice", "Quot.sound"}
ax_files = sorted(sims_dir.glob("*/axioms.txt"))
checked_theorems = set()
for af in ax_files:
    txt = af.read_text().strip()
    if not txt:
        axiom_issues.append((str(af), "empty axioms.txt"))
        continue
    if "depends on axioms:" not in txt:
        axiom_issues.append((str(af), "missing 'depends on axioms:'"))
        continue
    for tm in re.finditer(r"\x27([^\x27]+)\x27 depends on axioms:", txt):
        checked_theorems.add(tm.group(1).split(".")[-1])
    for m in re.finditer(r"depends on axioms:\s*\[([^\]]*)\]", txt, re.DOTALL):
        items = {x.strip() for x in m.group(1).split(",") if x.strip()}
        bad = items - allowed_ax
        if bad:
            axiom_issues.append((str(af), f"non-standard axioms {bad}"))

if len(ax_files) != len(lean_files):
    axiom_issues.append(("count", f"{len(ax_files)} axioms.txt vs {len(lean_files)} lean files"))

skip_notes = {"the reviewer-PROMPT.md", "QUEUE.md", "SEEDS.md", "FILLED.md", "SUMMARY.md"}
note_files = [p for p in sorted(notes_dir.glob("*.md")) if p.name not in skip_notes]
note_structure_issues = []
forbidden_hits = []

for nf in sorted(notes_dir.glob("*.md")):
    if nf.name in {"the reviewer-PROMPT.md", "QUEUE.md", "SEEDS.md"}:
        continue
    txt = nf.read_text()
    if nf.name not in {"FILLED.md", "SUMMARY.md"}:
        lines = [l.strip() for l in txt.splitlines() if l.strip()]
        if not any(l.startswith("fills:") for l in lines[:5]):
            note_structure_issues.append((nf.name, "missing 'fills:' near top"))
        if not any(l.startswith("new:") for l in lines[:15]):
            note_structure_issues.append((nf.name, "missing 'new:' header"))
        if not any(l.startswith("reproduced:") for l in lines[:18]):
            note_structure_issues.append((nf.name, "missing 'reproduced:' header"))
        if not any(l.startswith("As a hostile reader would put it:") for l in lines[-3:]):
            note_structure_issues.append((nf.name, "missing final 'As a hostile reader would put it:' line"))
    for i, line in enumerate(txt.splitlines(), 1):
        for pat in FORBIDDEN_PROSE:
            if re.search(pat, line, re.IGNORECASE):
                forbidden_hits.append((nf.name, i, pat, line.strip()[:100]))

filled_issues = []
filled_path = notes_dir / "FILLED.md"
summary_path = notes_dir / "SUMMARY.md"
if not summary_path.exists():
    filled_issues.append("SUMMARY.md does not exist")
if not filled_path.exists():
    filled_issues.append("FILLED.md does not exist yet")
else:
    ftxt = filled_path.read_text()
    for m in re.finditer(r"file://<local-path>\s\)#]+)", ftxt):
        rel = m.group(1)
        if not (ROOT / rel).exists():
            filled_issues.append(f"broken link in FILLED.md: {rel}")
    blanks_txt = (ROOT / "notes/core/BLANKS.md").read_text()
    blank_ids = re.findall(r"^- ([0-9I]+(?:\.[0-9xy]+)|G\.\d+):", blanks_txt, re.MULTILINE)
    for bid in blank_ids:
        if bid not in ftxt:
            filled_issues.append(f"blank ID {bid} missing from FILLED.md")
    # Check every table cell citing `<File.lean>: thm1, thm2`
    cited_thm_count = 0
    for row_idx, line in enumerate(ftxt.splitlines(), 1):
        if not line.startswith("|"):
            continue
        cols = [c.strip() for c in line.split("|")[1:-1]]
        if len(cols) != 5 or cols[0] in {"blank id", "record / queue id"} or cols[0].startswith("---"):
            continue
        cite_col = cols[1]
        for seg in cite_col.split(";"):
            fm = re.search(r"([A-Za-z0-9_]+\.lean)\)\s*:\s*(.+)$", seg.strip())
            if not fm:
                continue
            fname, thm_str = fm.group(1), fm.group(2)
            decls = lean_decls.get(fname, set())
            for raw_thm in thm_str.split(","):
                thm = raw_thm.strip().strip("`")
                if not thm:
                    continue
                cited_thm_count += 1
                if thm not in decls:
                    filled_issues.append(f"line {row_idx}: {thm} not declared in {fname}")
                if thm not in checked_theorems:
                    filled_issues.append(f"line {row_idx}: {thm} not found in any axioms.txt")
    print(f"BLANKS.md IDs verified in FILLED.md: {len(blank_ids)}, theorem citations verified: {cited_thm_count}")

print(f"Lean files checked: {len(lean_files)}, issues: {len(lean_issues)}")
for x in lean_issues: print("  LEAN:", x)
print(f"Axiom files checked: {len(ax_files)}, issues: {len(axiom_issues)}")
for x in axiom_issues: print("  AXIOM:", x)
print(f"Note files checked: {len(note_files)}, structure issues: {len(note_structure_issues)}")
for x in note_structure_issues: print("  NOTE_STRUCT:", x)
print(f"Forbidden word hits in Batch26 notes: {len(forbidden_hits)}")
for x in forbidden_hits: print("  FORBIDDEN:", x)
print(f"FILLED.md / SUMMARY.md issues: {len(filled_issues)}")
for x in filled_issues: print("  FILLED:", x)
