#!/usr/bin/env python3
"""Look up one claim of the registry and print how to check it.

    python tools/claim.py CRY-531              # the record, its Lean, its runs, the commands to check it
    python tools/claim.py CRY-531 --json       # the same as JSON
    python tools/claim.py --search null links  # records whose title or statement holds every word
    python tools/claim.py --section space-time # the records of one spine section (key or short title)
    python tools/claim.py --sections           # the spine's sections, in order

Options: --root DIR (the repository; default: the folder above this script), --lean-dir DIR (a folder,
relative to the root, under which the `lean` paths of a record are looked for; repeatable; default: `src/lean`,
the Lean source folder of lakefile.toml), --heavy-log FILE (a build log, lines `[time] Module | time=... | peak_rss=... GB`; modules
above 8 GB are flagged),
--limit N (rows for --search and --section; default 60).

Standard library only; Python 3.10 or later. Nothing is written and nothing is run: the tool prints
commands, it does not execute them.
"""
from __future__ import annotations

import argparse
import glob
import json
import os
import re
import sys

STATUS_MEANING = {
    "proven": "a Lean theorem is cited; check that the theorem states what the title says, and read its NOT shown",
    "computed": "a script computed it (exactly or in digits); re-run the run and read its lab notes",
    "by-hand": "an argument on paper, not checked by a machine",
    "adopted": "an assumption taken on as part of the model; not derived",
    "put-in": "an assumption put in and counted in the ledger; not derived",
    "open": "not shown; a debt, question or lead",
    "parked": "set aside; not current",
    "failed": "a prediction or attempt that failed; kept on purpose",
    "withdrawn": "withdrawn after a check; kept on purpose",
    "settled": "a question or inconsistency resolved; the `open` field says how",
}
OPEN_CLASS_MEANING = {
    "limit": "the note is a limit of scope",
    "lead": "the note names a next step",
    "by-hand": "a step between the theorem and the claim is by hand",
    "assumption": "the claim holds only given something put in",
    "scope": "a limit kept as a note",
    "stale": "the note is out of date",
}
DIRECTION_MEANING = {
    "bottom-up": "derived from the construction without the target put in",
    "top-down": "the target law was put in and checked on the model",
    "mixed": "uses both: a bottom-up object and a top-down result or an established input",
}
DECL_KW = r"(?:theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque|axiom|example)"
NO_SECTION = "no section yet: "
LEAN_DIRS = ["src/lean"]  # where a record's `lean` paths (Physics/...) live: the srcDir of lakefile.toml
HEAVY_GB = 8.0  # a module whose build log shows a peak above this is flagged


def load_json(path, default):
    try:
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError):
        return default


def load_records(root):
    recs = {}
    files = sorted(glob.glob(os.path.join(root, "registry", "results", "*.jsonl")))
    files += sorted(glob.glob(os.path.join(root, "registry", "contrib", "*.jsonl")))
    for fp in files:
        with open(fp, encoding="utf-8") as f:
            for n, line in enumerate(f, 1):
                if not line.strip():
                    continue
                try:
                    r = json.loads(line)
                except ValueError:
                    print(f"warning: {os.path.relpath(fp, root)}:{n} is not JSON", file=sys.stderr)
                    continue
                r["_file"] = os.path.relpath(fp, root)
                recs[r["id"]] = r
    return recs



_DECL_AT = re.compile(r"\b(?=" + DECL_KW + r"\s+([\w.']+))")
_NAME_RUN = re.compile(r"[\w']+")


class _DeclPattern:
    r"""The same lines as re.compile(r"\b" + DECL_KW + r"\s+(?:[\w.']*\.)?" + re.escape(last) + r"(?![\w'])").search,
    without compiling a pattern for every name (4000 compiles took 2 s of the claim pages, 16 Dec): the name after a
    keyword is a run of [\w.'], and `last` must be one of its dot-separated tails' heads."""

    def __init__(self, last):
        self.last = last
        self.slow = None if _NAME_RUN.fullmatch(last) else re.compile(
            r"\b" + DECL_KW + r"\s+(?:[\w.']*\.)?" + re.escape(last) + r"(?![\w'])")

    def search(self, line):
        if self.slow is not None:
            return self.slow.search(line)
        last, n = self.last, len(self.last)
        for m in _DECL_AT.finditer(line):
            t = m.group(1)
            i = t.find(last)
            while i >= 0:
                if (i == 0 or t[i - 1] == ".") and (i + n == len(t) or t[i + n] == "."):
                    return True
                i = t.find(last, i + 1)
        return None

class Registry:
    def __init__(self, root, lean_dirs, heavy_log):
        self.root = root
        self.lean_dirs = lean_dirs
        self.recs = load_records(root)
        self.headlines = load_json(os.path.join(root, "registry", "headlines.json"), [])
        self.established = load_json(os.path.join(root, "registry", "established.json"), [])   # the established results (registry/diamonds.json until 10 Dec 2026)
        sec = os.path.join(root, "registry", "sections")
        self.sec_new = load_json(os.path.join(sec, "crystal.json"), {})
        self.sec_links = load_json(os.path.join(sec, "links.json"), {})
        self.sec_old = load_json(os.path.join(sec, "old-map.json"), {})
        self.short = {h.get("short"): h.get("key") for h in self.headlines}
        self.by_key = {h.get("key"): h for h in self.headlines}
        self.heavy = self._heavy(heavy_log)
        self._corrects = {}
        self._lean_found = {}    # ref -> find_lean's answer; the files do not change while the pages are made
        self._direct = {}        # Lean file -> the project files it imports directly
        self._lines = {}         # Lean file -> its lines
        self._texts = {}         # Lean file -> its text
        for r in self.recs.values():
            for c in self.corrected_by(r):
                self._corrects.setdefault(c, []).append(r["id"])

    # ---- the registry -------------------------------------------------------------------------
    def _heavy(self, path):
        cands = [path] if path else [os.path.join(self.root, "tools", "heavy_modules.log"),
                                     os.path.join(self.root, "tools", "migrate", "heavy_modules.log")]
        out = {}
        for p in cands:
            if p and os.path.isfile(p):
                for line in open(p, encoding="utf-8", errors="replace"):
                    m = re.search(r"\]\s*([\w.]+)\s*\|.*peak_rss=([\d.]+)\s*GB", line)
                    if m:
                        out[m.group(1)] = float(m.group(2))
                break
        return out

    def corrected_by(self, r):
        ids = list(r.get("corrected_by") or [])
        for table in (self.sec_links, self.sec_new):
            for c in (table.get(r["id"]) or {}).get("corrected_by") or []:
                if c not in ids:
                    ids.append(c)
        return ids

    def superseded(self, r):
        if r.get("superseded"):
            return r["superseded"]
        if r.get("superseded"):
            return r["superseded"]
        for table in (self.sec_links, self.sec_new):
            v = (table.get(r["id"]) or {}).get("superseded")
            if v:
                return v
        return False

    def sections_of(self, r):
        """(primary section key or None, [other keys], cluster name or None)."""
        if r.get("section") is not None:
            s = None if r["section"] == "none" else r["section"]
            return s, list(r.get("also_in_sections") or []), r.get("cluster")
        if r.get("section") is not None:
            s = None if r["section"] == "none" else r["section"]
            return s, list(r.get("also_in_sections") or []), r.get("cluster")
        rung = r.get("rung") or ""
        if rung in self.short:
            return self.short[rung], [], None
        if rung.startswith(NO_SECTION):
            return None, [], rung[len(NO_SECTION):]
        for table in (self.sec_links, self.sec_new, self.sec_old):
            v = table.get(r["id"])
            if v:
                return v.get("section"), list(v.get("also") or []), v.get("cluster")
        return None, [], None

    def cited_by_headlines(self, rid):
        out = []
        for h in self.headlines:
            levels = sorted({p.get("level") for p in h.get("parts") or [] if rid in (p.get("records") or [])} - {None})
            if rid in (h.get("records") or []) or levels or rid in (h.get("putins") or []):
                role = "put-in" if rid in (h.get("putins") or []) else "claim"
                out.append({"headline": h.get("id"), "key": h.get("key"), "short": h.get("short"),
                            "role": role, "levels": levels})
        return out

    def established_of(self, rid):
        return [{"id": d.get("id"), "name": d.get("name"), "state": d.get("state")}
                for d in self.established if rid in (d.get("records") or [])]

    # ---- Lean ---------------------------------------------------------------------------------
    def find_lean(self, ref):
        """'Folder/File.decl' or 'Folder/File' -> (file path relative to root or None, decl or '', tried)."""
        hit = self._lean_found.get(ref)
        if hit is None:
            hit = self._lean_found[ref] = self._find_lean(ref)
        return hit[0], hit[1], list(hit[2])

    def _find_lean(self, ref):
        head, _, tail = ref.rpartition("/")
        stem, dot, decl = tail.partition(".")
        rel = (head + "/" if head else "") + stem + ".lean"
        tried = []
        for d in self.lean_dirs:
            p = os.path.normpath(os.path.join(d, rel)) if d not in ("", ".") else rel
            tried.append(p)
            if os.path.isfile(os.path.join(self.root, p)):
                return p, decl, tried
        return None, decl, tried

    def module_of(self, relpath):
        """'src/lean/Physics/E8/Basic.lean' -> 'Physics.E8.Basic' (the path below the Lean source folder it was found in)."""
        rel = relpath.replace(os.sep, "/")
        for d in self.lean_dirs:
            d = d.replace(os.sep, "/").strip("/")
            if d not in ("", ".") and rel.startswith(d + "/"):
                rel = rel[len(d) + 1:]
                break
        return rel[:-5].replace("/", ".")

    def module_file(self, mod):
        """'Physics.E8.Basic' -> its file's path from the root ('src/lean/Physics/E8/Basic.lean'), or None."""
        return self.find_lean(mod.replace(".", "/"))[0]

    def _read_lines(self, relpath):
        """A file's lines, read once (None when it cannot be read)."""
        if relpath not in self._lines:
            try:
                with open(os.path.join(self.root, relpath), encoding="utf-8", errors="replace") as f:
                    self._lines[relpath] = f.readlines()
            except OSError:
                self._lines[relpath] = None
        return self._lines[relpath]

    def _text(self, relpath):
        if relpath not in self._texts:
            lines = self._read_lines(relpath)
            self._texts[relpath] = "".join(lines) if lines is not None else ""
        return self._texts[relpath]

    def _direct_imports(self, relpath):
        """(module, file) of each project module a file imports directly, in order, read once."""
        if relpath not in self._direct:
            lines = self._read_lines(relpath)
            out = []
            if lines is not None:
                for m in re.finditer(r"^\s*import\s+([\w.']+)", self._text(relpath), re.M):
                    mod = m.group(1)
                    q = self.module_file(mod)
                    if q:
                        out.append((mod, q))
            self._direct[relpath] = out
        return self._direct[relpath]

    def imports(self, relpath):
        """Project modules imported by a file, transitively (modules found under the root)."""
        seen, stack = set(), [relpath]
        while stack:
            p = stack.pop()
            for mod, q in self._direct_imports(p):
                if mod not in seen:
                    seen.add(mod)
                    stack.append(q)
        return sorted(seen)

    def find_decl(self, relpath, decl):
        """(found, qualified name guessed from namespace lines, line number)."""
        if not decl:
            return None, None, None
        last = decl.split(".")[-1]
        lines = self._read_lines(relpath)
        if last not in self._text(relpath):   # every way below of finding the name needs its last part in the file
            return False, None, None
        pat = _DeclPattern(last)
        stack = []
        for n, line in enumerate(lines, 1):
            s = line.strip()
            m = re.match(r"namespace\s+([\w.']+)", s) if s.startswith("namespace") else None
            if m:
                stack.extend(m.group(1).split("."))
                continue
            m = re.match(r"end\s+([\w.']+)\s*$", s) if s.startswith("end") else None
            if m:
                parts = m.group(1).split(".")
                if stack[-len(parts):] == parts:
                    del stack[-len(parts):]
                continue
            if last in line and pat.search(line):
                ns = ".".join(stack)
                qual = decl if not ns or decl.startswith(ns + ".") else ns + "." + decl
                return True, qual, n
        # Fallback for `export Target (decl1 decl2 ...)` shims (e.g. Storeys/Ground/RootsAsPieces)
        exp_stack = []
        in_exp = False
        for n, line in enumerate(self._read_lines(relpath), 1):
            s = line.strip()
            m = re.match(r"namespace\s+([\w.']+)", s)
            if m:
                exp_stack.extend(m.group(1).split("."))
                continue
            m = re.match(r"end\s+([\w.']+)\s*$", s)
            if m:
                parts = m.group(1).split(".")
                if exp_stack[-len(parts):] == parts:
                    del exp_stack[-len(parts):]
                continue
            if re.match(r"export\s+[\w.]+\s*\(", s):
                in_exp = ")" not in s
                toks = s.split("(", 1)[1].split(")", 1)[0].split()
            elif in_exp:
                if ")" in s:
                    in_exp = False
                    toks = s.split(")", 1)[0].split()
                else:
                    toks = s.split()
            else:
                continue
            if decl in toks or last in toks:
                ns = ".".join(exp_stack)
                qual = decl if not ns or decl.startswith(ns + ".") else ns + "." + decl
                return True, qual, n
        exp_stack = []
        in_exp = False
        for n, line in enumerate(self._read_lines(relpath), 1):
            s = line.strip()
            m = re.match(r"namespace\s+([\w.']+)", s)
            if m:
                exp_stack.extend(m.group(1).split("."))
                continue
            m = re.match(r"end\s+([\w.']+)\s*$", s)
            if m:
                parts = m.group(1).split(".")
                if exp_stack[-len(parts):] == parts:
                    del exp_stack[-len(parts):]
                continue
            if re.match(r"export\s+[\w.]+\s*\(", s):
                in_exp = ")" not in s
                toks = s.split("(", 1)[1].split(")", 1)[0].split()
            elif in_exp:
                if ")" in s:
                    in_exp = False
                    toks = s.split(")", 1)[0].split()
                else:
                    toks = s.split()
            else:
                continue
            if decl in toks or last in toks:
                ns = ".".join(exp_stack)
                qual = decl if not ns or decl.startswith(ns + ".") else ns + "." + decl
                return True, qual, n
        return False, None, None

    def lean_entries(self, refs, target=False):
        out = []
        for ref in refs or []:
            path, decl, tried = self.find_lean(ref)
            e = {"ref": ref, "target": target, "file": path, "decl": decl or None}
            if path is None:
                e["missing"] = True
                e["looked_in"] = tried
            else:
                found, qual, line = self.find_decl(path, decl)
                e.update(module=self.module_of(path), decl_found=found, qualified=qual, line=line)
            out.append(e)
        return out

    # ---- runs ---------------------------------------------------------------------------------
    def run_entry(self, n):
        for name in (f"run{n}", f"run{int(n):04d}" if str(n).isdigit() else None):
            if not name:
                continue
            d = os.path.join("sims", name)
            full = os.path.join(self.root, d)
            if os.path.isdir(full):
                files = sorted(os.listdir(full))
                scripts = [f for f in files if f.endswith(".py")]
                main = "run.py" if "run.py" in scripts else (scripts[0] if len(scripts) == 1 else None)
                return {"run": n, "folder": d, "lab_notes": os.path.join(d, "lab_notes.md") if "lab_notes.md" in files else None,
                        "scripts": scripts, "main": main, "out": os.path.join(d, "out.txt") if "out.txt" in files else None,
                        "results": os.path.join(d, "results.json") if "results.json" in files else None}
        return {"run": n, "folder": None, "missing": True}

    # ---- one claim ----------------------------------------------------------------------------
    def claim(self, rid):
        r = self.recs.get(rid)
        if r is None:
            return None
        sec, also, cluster = self.sections_of(r)
        corr = self.corrected_by(r)
        lean = self.lean_entries(r.get("lean")) + self.lean_entries(r.get("target_lean"), target=True)
        runs = [self.run_entry(n) for n in r.get("runs") or []]
        out = {k: r.get(k) for k in ("id", "title", "kind", "status", "direction", "date", "statement", "open",
                                    "open_class", "open_covered", "name", "part_of", "target_hit", "origin",
                                    "origin_note", "sort", "rests", "assumes", "see", "weight", "importance", "importance") if r.get(k) not in (None, "", [])}
        out["registry_file"] = r["_file"]
        out["section"] = sec
        if also:
            out["also_in_sections"] = also
        if cluster:
            out["cluster"] = cluster
        out["corrected_by"] = [{"id": c, "status": (self.recs.get(c) or {}).get("status"),
                                "title": (self.recs.get(c) or {}).get("title"),
                                "statement": (self.recs.get(c) or {}).get("statement", "(record not found)")} for c in corr]
        out["corrects"] = self._corrects.get(rid, [])
        sup = self.superseded(r)
        if sup:
            out["superseded"] = sup
        out["headlines"] = self.cited_by_headlines(rid)
        out["established"] = self.established_of(rid)
        out["lean"] = lean
        out["runs"] = runs
        out["commands"] = self.commands(lean, runs)
        return out

    def commands(self, lean, runs):
        cmds = []
        mods = []
        for e in lean:
            if e.get("file") and e["module"] not in mods:
                mods.append(e["module"])
        if mods:
            cmds.append("lake exe cache get    # once: Mathlib's prebuilt files")
        for m in mods:
            f = self.module_file(m) or (m.replace(".", "/") + ".lean")
            deps = self.imports(f)
            heavy = [(d, self.heavy[d]) for d in deps + [m] if self.heavy.get(d, 0) >= HEAVY_GB]
            note = (f"    # builds it and the {len(deps)} project modules it imports" if deps
                    else "    # builds it; it imports Mathlib only")
            if heavy:
                worst = max(h[1] for h in heavy)
                note += f"; {len(heavy)} need {HEAVY_GB:.0f} GB or more of memory each (up to {worst:.1f} GB)"
            cmds.append(f"lake build {m}{note}")
            cmds.append(f"lake env lean {f}    # re-checks this file alone once its imports are built; no output = every proof checked")
        quals = [(e["module"], e["qualified"] or (e["module"] + "." + e["decl"])) for e in lean
                 if e.get("file") and e.get("decl") and not e.get("target")]
        if quals:
            body = "\\n".join(sorted({f"import {m}" for m, _ in quals})) + "\\n" + "\\n".join(f"#print axioms {q}" for _, q in quals)
            cmds.append(f"printf '{body}\\n' > Axioms.lean && lake env lean Axioms.lean && rm Axioms.lean"
                        "    # expect only propext, Classical.choice, Quot.sound")
        for ru in runs:
            if ru.get("missing"):
                continue
            if ru.get("main"):
                s = os.path.join(ru["folder"], ru["main"])
                cmds.append(f"PYTHONPATH=. python3 {s} > {ru['folder']}/out.rerun.txt    # from the root of a clean clone; may rewrite files in the folder")
                if ru.get("out"):
                    cmds.append(f"diff {ru['out']} {ru['folder']}/out.rerun.txt; git status --short {ru['folder']}")
                else:
                    cmds.append(f"git diff --stat {ru['folder']}    # compare with the recorded results")
            elif ru.get("scripts"):
                cmds.append(f"# {ru['folder']}: several scripts ({', '.join(ru['scripts'])}); its lab notes say which to run")
        return cmds


# ---- printing ---------------------------------------------------------------------------------
def wrap(text, width=100, indent="    "):
    words, lines, cur = str(text).split(), [], ""
    for w in words:
        if cur and len(cur) + 1 + len(w) > width:
            lines.append(cur)
            cur = w
        else:
            cur = (cur + " " + w) if cur else w
    if cur:
        lines.append(cur)
    return "\n".join(indent + l for l in lines)


def print_claim(c):
    P = print
    P(f"{c['id']}  {c.get('status', '?')}  {c.get('direction', '(no direction)')}  {c.get('kind', '?')}"
      + (f"  named: {c['name']}" if c.get("name") else "") + (f"  {c['date']}" if c.get("date") else ""))
    P(wrap(c.get("title", ""), indent="  "))
    P(f"  status: {STATUS_MEANING.get(c.get('status'), 'unknown status value')}")
    if c.get("direction"):
        P(f"  direction: {DIRECTION_MEANING.get(c['direction'], 'unknown direction value')}")
    P(f"  file: {c['registry_file']}   section: {c.get('section') or '(none)'}"
      + (f" (also {', '.join(c['also_in_sections'])})" if c.get("also_in_sections") else "")
      + (f"   cluster: {c['cluster']}" if c.get("cluster") else ""))
    P("\nStatement:")
    P(wrap(c.get("statement", "")))
    if c.get("open"):
        oc = c.get("open_class")
        P(f"\nOpen ({oc}: {OPEN_CLASS_MEANING.get(oc, 'unclassified')})" if oc else "\nOpen (no open_class):")
        P(wrap(c["open"]))
        if c.get("open_covered"):
            P(f"    counted by: {c['open_covered']}")
    for k in ("part_of", "assumes", "rests", "origin", "origin_note"):
        if c.get(k):
            P(f"{k}: {c[k] if isinstance(c[k], str) else ', '.join(map(str, c[k]))}")
    if c.get("target_hit"):
        th = c["target_hit"]
        P(f"\nTarget hit (source read: {th.get('checked')}): {th.get('source')}")
        P(wrap("match: " + str(th.get("match"))))
        P(wrap("adds: " + str(th.get("adds"))))
    if c.get("superseded"):
        P(f"\nSUPERSEDED{'' if c['superseded'] is True else ' by ' + str(c['superseded'])}")
    if c["corrected_by"]:
        P("\nCORRECTED BY:")
        for x in c["corrected_by"]:
            P(f"  {x['id']} ({x.get('status')})")
            P(wrap(x.get("statement", "")))
    if c["corrects"]:
        P(f"\nThis record corrects: {', '.join(c['corrects'])}")
    if c["headlines"]:
        P("\nCited by the spine:")
        for h in c["headlines"]:
            lv = f" [{', '.join(h['levels'])}]" if h["levels"] else ""
            P(f"  {h['headline']} {h['key']} ({h['short']}) as {h['role']}{lv}")
    if c["established"]:
        P("\nEstablished results: " + "; ".join(f"{d['id']} {d['name']} [{d['state']}]" for d in c["established"]))
    if c.get("see"):
        P(f"\nSee: {', '.join(c['see'])}")
    if c["lean"]:
        P("\nLean:")
        for e in c["lean"]:
            tag = "target " if e["target"] else ""
            if e.get("missing"):
                P(f"  {tag}{e['ref']}  [file not found; looked in: {', '.join(e['looked_in'])}]")
            elif e.get("decl") and not e.get("decl_found"):
                P(f"  {tag}{e['file']}  {e['decl']}  [declaration not found in the file]")
            else:
                P(f"  {tag}{e['file']}" + (f":{e['line']}  {e['qualified']}" if e.get("decl") else "  (whole file)"))
    if c["runs"]:
        P("\nRuns:")
        for ru in c["runs"]:
            if ru.get("missing"):
                P(f"  run {ru['run']}  [folder not found under sims/]")
            else:
                P(f"  {ru['folder']}  lab notes: {ru.get('lab_notes') or '(none)'}  scripts: {', '.join(ru['scripts']) or '(none)'}")
    if c["commands"]:
        P("\nTo check:")
        for cmd in c["commands"]:
            P("  " + cmd)


def row(r, extra=""):
    t = (r.get("title") or "").replace("\n", " ")
    return f"{r['id']:<9} {r.get('status', '?'):<9} {r.get('direction', '-'):<9} {t[:110]}{extra}"


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("id", nargs="?")
    ap.add_argument("--search", nargs="+")
    ap.add_argument("--section")
    ap.add_argument("--sections", action="store_true")
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--root", default=os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    ap.add_argument("--lean-dir", action="append")
    ap.add_argument("--heavy-log")
    ap.add_argument("--limit", type=int, default=60)
    a = ap.parse_args(argv)
    root = os.path.abspath(a.root)
    if not os.path.isdir(os.path.join(root, "registry", "results")):
        ap.error(f"no registry/results under {root}; give --root")
    reg = Registry(root, a.lean_dir or LEAN_DIRS, a.heavy_log)

    if a.id:
        rid = a.id.upper()
        c = reg.claim(rid)
        if c is None:
            close = [i for i in reg.recs if i.startswith(rid.split("-")[0] + "-") and rid.split("-")[-1] in i][:10]
            print(f"no record {rid}" + (f"; near: {', '.join(close)}" if close else ""), file=sys.stderr)
            return 1
        print(json.dumps(c, indent=1, ensure_ascii=False) if a.json else "", end="\n" if a.json else "")
        if not a.json:
            print_claim(c)
        return 0

    if a.search:
        words = [w.lower() for w in a.search]
        hits = []
        for r in reg.recs.values():
            text = (r.get("title", "") + " " + r.get("statement", "")).lower()
            if all(w in text for w in words):
                score = sum(r.get("title", "").lower().count(w) * 3 + text.count(w) for w in words)
                hits.append((score, r))
        hits.sort(key=lambda x: (-x[0], x[1]["id"]))
        if a.json:
            print(json.dumps([{k: r.get(k) for k in ("id", "status", "direction", "kind", "title")} for _, r in hits[:a.limit]],
                             indent=1, ensure_ascii=False))
        else:
            print(f"{len(hits)} records hold every word; showing {min(len(hits), a.limit)}")
            for _, r in hits[:a.limit]:
                print(row(r))
        return 0

    if a.sections:
        rows = [{"id": h.get("id"), "key": h.get("key"), "short": h.get("short"), "part": h.get("part")} for h in reg.headlines]
        if a.json:
            print(json.dumps(rows, indent=1, ensure_ascii=False))
        else:
            part = None
            for x in rows:
                if x["part"] != part:
                    part = x["part"]
                    print(f"\n{part}")
                print(f"  {x['id']:<6} {x['key']:<28} {x['short']}")
        return 0

    if a.section:
        key = reg.short.get(a.section, a.section)
        h = reg.by_key.get(key)
        if h is None:
            print(f"no section {a.section}; try --sections", file=sys.stderr)
            return 1
        cited = list(h.get("records") or [])
        for p in h.get("parts") or []:
            for i in p.get("records") or []:
                if i not in cited:
                    cited.append(i)
        filed = []
        for r in reg.recs.values():
            s, also, _ = reg.sections_of(r)
            if s == key or key in also:
                filed.append(r)
        filed.sort(key=lambda r: r["id"])
        if a.json:
            print(json.dumps({"key": key, "short": h.get("short"), "title": h.get("title"), "standing": h.get("standing"),
                              "open": h.get("open"), "parts": h.get("parts"), "putins": h.get("putins"),
                              "cited": cited, "filed": [r["id"] for r in filed]}, indent=1, ensure_ascii=False))
            return 0
        print(f"{h.get('id')} {key}: {h.get('title')}")
        print(wrap("Standing: " + str(h.get("standing", "")), indent="  "))
        print(wrap("Open: " + str(h.get("open", "")), indent="  "))
        print("\nClaims of the section and their level:")
        for p in h.get("parts") or []:
            print(f"  [{p.get('level')}] {', '.join(p.get('records') or [])}")
            print(wrap(p.get("claim", ""), indent="      "))
        if h.get("putins"):
            print(f"\nPut in: {', '.join(h['putins'])}")
        print(f"\nRecords cited ({len(cited)}):")
        for i in cited:
            r = reg.recs.get(i)
            print(row(r) if r else f"{i:<9} (record not found)")
        rest = [r for r in filed if r["id"] not in cited]
        print(f"\nOther records filed under the section ({len(rest)}; showing {min(len(rest), a.limit)}):")
        for r in rest[:a.limit]:
            print(row(r, " [corrected]" if reg.corrected_by(r) else ""))
        return 0

    ap.print_help()
    return 0


if __name__ == "__main__":
    sys.exit(main())
