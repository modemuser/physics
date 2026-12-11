import json
import re
from pathlib import Path

ROOT = Path(".")
paper_lines = (ROOT / "notes/core/CORE-PAPER.md").read_text().splitlines()

records = {}
for p in sorted((ROOT / "registry/results").glob("*.jsonl")):
    for line in p.read_text(errors="ignore").splitlines():
        line = line.strip()
        if not line:
            continue
        try:
            obj = json.loads(line)
            rid = obj.get("id")
            if rid:
                obj["_file"] = p.name
                records[rid] = obj
        except Exception:
            pass

n26_lean_crys = {}
for lf in sorted((ROOT / "Physics/Attach/Batch26").glob("*.lean")):
    txt = lf.read_text(errors="ignore")
    for c in set(re.findall(r"CRY-\d+", txt)):
        n26_lean_crys.setdefault(c, []).append(lf.name)

part = "Part 0"
mark_pat = re.compile(r"\[([LCDH])\s+([^\]]+)\]")
sub_pat = re.compile(r"(?:^|;\s*)(?:([LCDH])\s+)?([^;]+)")

marks = []
for idx, line in enumerate(paper_lines, 1):
    if line.startswith("## 1. The machine"):
        part = "Part I"
    elif line.startswith("## 1. Where the hinge is"):
        part = "Part II"
    elif line.startswith("## 1. Space-time"):
        part = "Part III"
    for m in mark_pat.finditer(line):
        outer_k, body = m.group(1), m.group(2)
        for sm in sub_pat.finditer(body):
            sk = sm.group(1) or outer_k
            seg = sm.group(2).strip()
            crys = re.findall(r"CRY-\d+", seg)
            if crys:
                marks.append((part, idx, sk, seg, crys, line.strip()))

out = []
bad_L = []
upgraded = []
missing = []
for cur_part in ["Part 0", "Part I", "Part II", "Part III"]:
    p_marks = [x for x in marks if x[0] == cur_part]
    out.append(f"\n=== {cur_part} ({len(p_marks)} sub-marks) ===")
    for _, ln, kind, seg, crys, text in p_marks:
        flags = []
        reg_infos = []
        for c in crys:
            rec = records.get(c)
            if not rec:
                flags.append(f"MISSING_REC({c})")
                missing.append((cur_part, ln, kind, c))
            else:
                st = rec.get("status", "?")
                title = rec.get("title", "")
                stmt = rec.get("statement", "")
                opn = rec.get("open", "")
                reg_infos.append(f"{c}:st={st}|title={title}|stmt={stmt[:140]}|open={str(opn)[:90]}")
                if kind == "L" and st != "proven":
                    flags.append(f"MARK_L_OVERSTATE({c}:{st})")
                    bad_L.append((cur_part, ln, c, st, title))
                if kind in ("C", "H", "D") and c in n26_lean_crys:
                    flags.append(f"UPGRADED_N26({c}->{n26_lean_crys[c]})")
                    upgraded.append((cur_part, ln, kind, c, n26_lean_crys[c]))
        flag_str = f"  FLAGS={flags}" if flags else ""
        out.append(f"  L{ln:3d} [{kind} {seg}]{flag_str}")
        for ri in reg_infos:
            out.append(f"        -> {ri}")
        out.append(f"        TEXT: {text}")

summary = [
    f"Registry records loaded: {len(records)}",
    f"Total sub-marks: {len(marks)}",
    f"[L] sub-marks whose record status != 'proven': {len(bad_L)}",
    *[f"   {x}" for x in bad_L],
    f"[C/H/D] sub-marks upgraded to Lean in Batch 26: {len(upgraded)}",
    *[f"   {x}" for x in upgraded],
    f"Missing record IDs: {len(missing)}",
    *[f"   {x}" for x in missing],
]
Path("sims/batch26/V1/audit_registry_report.txt").write_text("\n".join(summary + out))
print("\n".join(summary[:20]))
print(f"... total lines written: {len(summary) + len(out)}")
print("bad_L count:", len(bad_L), "upgraded count:", len(upgraded), "missing:", len(missing))
