#!/usr/bin/env python3
"""A1: Read-only audit of where a tick is applied on E12's links across registry, spine, and Lean."""

import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
OUT_DIR = Path(__file__).resolve().parent

PATTERNS = [
    r"T_j\s*alpha",
    r"T_j\b.*n_j",
    r"tick at E12",
    r"tick in E12",
    r"day is a shear",
    r"tick's shear",
    r"FourTicksOnTheRoots",
    r"TheDayIsAShear",
    r"LinksSymmetryPermutesTicks",
    r"NoTickTreatsLinksAlike",
    r"TheTicksShear",
    r"TickOnTheLinks",
    r"Eichler\(",
    r"\(K T_1\)",
    r"K T_1",
    r"s_\(beta_j\)|s_beta_j",
    r"T_1.*n_1|T_1 the tick",
    r"TwelveTurn|C_12",
]
COMPILED = re.compile("|".join(PATTERNS), re.IGNORECASE)


def scan_dir(rel_dir, exts):
    hits = []
    base = ROOT / rel_dir
    if not base.exists():
        return hits
    for p in sorted(base.rglob("*")):
        if p.is_file() and p.suffix in exts and "batch24" not in p.parts:
            text = p.read_text(errors="replace")
            matched_lines = []
            for idx, line in enumerate(text.splitlines(), 1):
                if COMPILED.search(line):
                    matched_lines.append({"line": idx, "text": line.strip()[:180]})
            if matched_lines:
                hits.append({
                    "file": str(p.relative_to(ROOT)),
                    "hit_count": len(matched_lines),
                    "samples": matched_lines[:8],
                })
    return hits


def scan_registry():
    hits = []
    reg = ROOT / "registry"
    for p in sorted(reg.rglob("*.jsonl")):
        for idx, line in enumerate(p.read_text(errors="replace").splitlines(), 1):
            if not line.strip():
                continue
            if COMPILED.search(line):
                try:
                    rec = json.loads(line)
                    hits.append({
                        "file": str(p.relative_to(ROOT)),
                        "line": idx,
                        "id": rec.get("id"),
                        "rung": rec.get("rung"),
                        "status": rec.get("status"),
                        "title": rec.get("title", "")[:160],
                    })
                except Exception:
                    hits.append({"file": str(p.relative_to(ROOT)), "line": idx, "raw": line[:160]})
    return hits


def main():
    lean_hits = scan_dir("Physics", {".lean"})
    spine_hits = scan_dir("spine", {".md", ".tex", ".txt"}) + scan_dir("paper", {".tex", ".md"})
    reg_hits = scan_registry()

    out = {
        "lean_files_with_hits": lean_hits,
        "spine_and_paper_hits": spine_hits,
        "registry_hits": reg_hits,
    }
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2) + "\n")
    lines = [
        f"lean_files: {len(lean_hits)}, spine_paper_files: {len(spine_hits)}, registry_records: {len(reg_hits)}",
        "",
        "=== LEAN FILES ===",
    ]
    for h in lean_hits:
        lines.append(f"  {h['file']} ({h['hit_count']} lines): {h['samples'][0]['line']}: {h['samples'][0]['text']}")
    lines.append("")
    lines.append("=== SPINE / PAPER ===")
    for h in spine_hits:
        lines.append(f"  {h['file']} ({h['hit_count']} lines): {h['samples'][0]['line']}: {h['samples'][0]['text']}")
    lines.append("")
    lines.append("=== REGISTRY ===")
    for h in reg_hits:
        lines.append(f"  {h.get('id')} [{h.get('status')}] ({h.get('rung')}): {h.get('title')}")
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    print(f"A1 scan ok: lean={len(lean_hits)}, spine={len(spine_hits)}, reg={len(reg_hits)}")


if __name__ == "__main__":
    main()
