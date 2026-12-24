#!/usr/bin/env python3
"""Write one static HTML page per registry record, so a reader can check each claim.

    python tools/claim_pages.py                       # writes site/claims/<ID>.html, site/claims/index.html, site/claims/claims.css
    python tools/claim_pages.py --out /tmp/claims     # somewhere else
    python tools/claim_pages.py --only CRY-1583 CRY-2041

Every mark in the papers, such as [L CRY-1583], can link to `claims/CRY-1583.html`. A page gives
the record (status in plain words, direction, spine section, date, importance), its statement and what it does
NOT show, its Lean theorems with links to the line on GitHub and the commands to check them, its runs with
links to their folders and lab notes and the command to re-run them, what it rests on, and the records it sees
and that see it.

The same content is the body of the record's GitHub issue (tools/issues_sync.py): `Pages.claim_data(r)` gathers
it once, `Pages.html_page(d)` lays it out as a page and `Pages.markdown_body(d, ...)` as GitHub Markdown.

Options: --root DIR (the repository; default: the folder above this script), --out DIR (default: <root>/site/claims),
--base-url URL (where files are browsed; default https://github.com/modemuser/physics/blob/main; folders use the
same URL with /tree/), --lean-dir DIR (repeatable, as in claim.py), --heavy-log FILE (as in claim.py),
--claim-dir DIR (where claim.py is; default: beside this script, then <root>/tools), --only ID ... (some pages),
--numbers FILE (id -> issue number; default <root>/registry/issue-numbers.json if present: each page then links
to its issue).

Standard library only; Python 3.10 or later. It reuses claim.py (imported, not copied). Records are streamed:
one page is built and written at a time. No JavaScript, no network.
"""
from __future__ import annotations

import argparse
import ast
import collections
import glob
import html
import json
import os
import re
import sys

sys.dont_write_bytecode = True  # never leave __pycache__ in the tree it reads
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from book_pages import book_href  # noqa: E402  (the book is a page per chapter: links go to the page holding the anchor)

try:
    import site_common as _SC  # type: ignore[import-not-found]
    PAGES_URL = _SC.SITE_BASE_URL
except ImportError:
    _SC = None  # type: ignore[assignment]
    PAGES_URL = "https://physics.misera.org"
try:
    import site_words as _SW  # type: ignore[import-not-found]
except ImportError:
    _SW = None  # type: ignore[assignment]
try:
    import site_meta as _META  # type: ignore[import-not-found]
except ImportError:
    _META = None  # type: ignore[assignment]
BASE_URL = "https://github.com/modemuser/physics/blob/main"
ID_RE = re.compile(r"\b([A-Z]{2,4}-\d+)\b")
PLACEHOLDER_RE = re.compile(r"\b([A-Z]{2,4}-NEW-\d+)\b")
LINK_ID_RE = re.compile(r"\b([A-Z]{2,4}-NEW-\d+|H-\d{3}|[A-Z]{2,4}-\d+)\b")


def _map_tower(m):
    w = m.group(0)
    if w.isupper():
        return "SERIES"
    if w[0].isupper():
        return "Series"
    return "series"


def _map_spine(m):
    w = m.group(0)
    pl = "s" if w.lower().endswith("s") else ""
    if w.isupper():
        return "BOOK" + ("S" if pl else "")
    if w[0].isupper():
        return "Book" + pl
    return "book" + pl


def _map_rope(m):
    w = m.group(0)
    pl = w.lower().endswith("s")
    if w.isupper():
        return "LINES OF WORK" if pl else "LINE OF WORK"
    if w[0].isupper():
        return "Lines of work" if pl else "Line of work"
    return "lines of work" if pl else "line of work"


PUBLIC_DROP_CI_RE = re.compile(r"\b(?:gates?|a\s+reading,\s*not\s+proven|not\s+shown|looks\s+like|not\s+derived)\b", re.I)
PUBLIC_DROP_CS_RE = re.compile(r"\bNOR\b")
PUBLIC_TOWER_RE = re.compile(r"\btower\b", re.I)
PUBLIC_SPINE_RE = re.compile(r"\bspines?\b", re.I)
PUBLIC_ROPE_RE = re.compile(r"\bropes?\b", re.I)
PUBLIC_PROVEN_LEAN_RE = re.compile(r"\bproven\s+(?:whole\s+)?in\s+Lean\b(?!\s*4\b)", re.I)
PUBLIC_EST_RES_RE = re.compile(r"\bestablished\s+(?:results?|targets?|observations?|diamonds?)\b", re.I)
PUBLIC_THE_EST_RE = re.compile(r"\bthe\s+established\b", re.I)
PUBLIC_EST_STATE_RE = re.compile(
    r"\bestablished\s+(hollow|filled|open|reached|broken|different|evaded|undecided|in\s+part)\b",
    re.I,
)
PUBLIC_DIAMOND_RE = re.compile(r"\bdiamonds?\b", re.I)
PUBLIC_HOLLOW_RE = re.compile(r"\bhollow\b", re.I)
PUBLIC_FILLED_RE = re.compile(
    r"\bfilled\b(?!\s+(?:ball|balls|shell|shells|subshell|subshells|orbital|orbitals|band|bands)\b)",
    re.I,
)
PUBLIC_SQUARE_MARK_RE = re.compile(r"\b(?:hollow|filled|rounded|small|empty|open|green)\s+squares?\b", re.I)
_EST_STATE_FALLBACK = {
    "filled": "reached",
    "escaped": "escaped",
    "part": "partly reached",
    "in part": "partly reached",
    "different": "differs",
    "evaded": "no-go evaded",
    "not_evaded": "no-go holds",
    "not evaded": "no-go holds",
    "undecided": "undecided",
    "not decided": "undecided",
    "broken": "contradicted",
    "hollow": "open",
}


def est_state_label(st):
    key = str(st or "hollow").strip()
    if _SW is not None:
        try:
            return _SW.sw(f"st.obs_{key}")
        except KeyError:
            pass
    return _EST_STATE_FALLBACK.get(key, key.replace("_", " "))


def _cap_like(src, dst):
    if src and src[0].isupper():
        return dst[0].upper() + dst[1:]
    return dst
HTML_STATUS_MEANING = {
    "proven": "a Lean theorem is cited; check that the theorem states what the title says, and read its limits below",
    "adopted": "an assumption taken on as part of the model",
    "put-in": "an assumption put in and counted in the ledger",
    "open": "open; a debt, question or lead",
}


def is_new_map(r):
    fn = r.get("_file")
    if fn:
        return os.path.basename(fn) == "crystal.jsonl"
    return str(r.get("id", "")).startswith("CRY-")
REST_RE = re.compile(r"\*\*Rests on:\*\* ([A-Z, ]+)\.")  # as scripts/premises.py reads it
SLIM_KEYS = ("id", "title", "status", "direction", "date", "section", "also_in_sections", "cluster", "rung",
             "corrected_by", "superseded", "see", "importance", "weight", "kind", "open_class")
STATUS_LABEL = {
    "proven": (_SW.sw("om.proven") if _SW is not None else "proven"),
    "computed": "computed", "by-hand": "by hand", "adopted": "adopted",
    "put-in": "put in", "open": "open", "parked": "parked", "failed": "failed", "withdrawn": "withdrawn",
    "settled": "settled",
}
CSS = """\
:root { --ink: #1c1b19; --mute: #6b675f; --rule: #dcd8cf; --bg: #fbfaf7; --panel: #f3f0e9;
  --code: #f0ede5; --link: #8f4f12; --warn: #9a3412; --warnbg: #fff4ec; --ok: #166534;
  --okbg: #dcfce7; --comp: #1e3a8a; --compbg: #e0ecff; --put: #6b21a8; --putbg: #f3e8ff;
  --statbg: #ececec; }
@media (prefers-color-scheme: dark) {
  :root:not([data-theme="light"]) {
    --ink: #e8e6e1; --mute: #9a968d; --rule: #33333b; --bg: #16161a; --panel: #1e1e24;
    --code: #23232b; --link: #e6ad72; --warn: #f0946d; --warnbg: #2a1d17; --ok: #6ee7b7;
    --okbg: #142a1f; --comp: #93c5fd; --compbg: #172554; --put: #d8b4fe; --putbg: #2e1065;
    --statbg: #2a2a33;
  }
}
:root[data-theme="dark"] {
  --ink: #e8e6e1; --mute: #9a968d; --rule: #33333b; --bg: #16161a; --panel: #1e1e24;
  --code: #23232b; --link: #e6ad72; --warn: #f0946d; --warnbg: #2a1d17; --ok: #6ee7b7;
  --okbg: #142a1f; --comp: #93c5fd; --compbg: #172554; --put: #d8b4fe; --putbg: #2e1065;
  --statbg: #2a2a33;
}
* { box-sizing: border-box; }
body { margin: 0; background: var(--bg); color: var(--ink);
  font: 16px/1.55 Georgia, "Times New Roman", serif; }
main { max-width: 52rem; margin: 0 auto; padding: 0 1.2rem 4rem; }
a { color: var(--link); text-decoration: none; }
a:hover { text-decoration: underline; }
h1 { font-size: 1.35rem; line-height: 1.35; margin: 1.4rem 0 .6rem; font-weight: normal; }
h1 .id { font: bold 1.1rem system-ui, sans-serif; display: block; color: var(--mute); margin-bottom: .2rem; }
h2 { font: 600 1.02rem system-ui, sans-serif; margin: 2rem 0 .5rem; padding-bottom: .2rem;
  border-bottom: 1px solid var(--rule); }
h3 { font: 600 .95rem system-ui, sans-serif; margin: 1.6rem 0 .4rem; color: var(--mute); }
dl.facts { display: grid; grid-template-columns: 9rem 1fr; gap: .25rem 1rem; margin: 1rem 0;
  font: 14px/1.45 system-ui, sans-serif; }
dl.facts dt { color: var(--mute); }
dl.facts dd { margin: 0; }
.status { font: 600 13px system-ui, sans-serif; padding: .05rem .45rem; border-radius: .25rem;
  background: var(--statbg); white-space: nowrap; }
.s-proven { background: var(--okbg); color: var(--ok); }
.s-computed { background: var(--compbg); color: var(--comp); }
.s-open, .s-failed, .s-withdrawn { background: var(--warnbg); color: var(--warn); }
.s-put-in, .s-adopted { background: var(--putbg); color: var(--put); }
p.notshown { border-left: 3px solid var(--rule); padding-left: .8rem; color: var(--ink); }
.warn { background: var(--warnbg); border-left: 3px solid var(--warn); padding: .5rem .8rem; margin: 1rem 0; }
.cite-box { background: var(--panel); border-left: 3px solid var(--link); padding: .5rem .8rem; margin: 1rem 0; }
ul.plain { padding-left: 1.1rem; }
ul.plain li { margin: .25rem 0; }
code, pre { font: 13px/1.45 ui-monospace, Menlo, Consolas, monospace; }
code { background: var(--code); padding: 0 .2rem; border-radius: .2rem; }
pre { background: var(--code); padding: .6rem .8rem; overflow-x: auto; border-radius: .25rem; white-space: pre; }
.mute { color: var(--mute); }
.flag { color: var(--warn); font: 600 13px system-ui, sans-serif; }
table.idx { border-collapse: collapse; width: 100%; font: 14px/1.4 system-ui, sans-serif; }
table.idx td { border-top: 1px solid var(--rule); padding: .25rem .5rem .25rem 0; vertical-align: top; }
table.idx td.id { white-space: nowrap; width: 6.5rem; }
table.idx td.st { white-space: nowrap; width: 8rem; }
footer { margin-top: 3rem; color: var(--mute); font: 13px system-ui, sans-serif; }
"""


def import_claim(claim_dir, root):
    here = os.path.dirname(os.path.abspath(__file__))
    for d in ([claim_dir] if claim_dir else []) + [here, os.path.join(root, "tools")]:
        if d and os.path.isfile(os.path.join(d, "claim.py")):
            sys.path.insert(0, d)
            import claim  # noqa: E402
            return claim
    sys.exit("claim.py not found beside this script or under <root>/tools; give --claim-dir")


def record_files(root):
    return (sorted(glob.glob(os.path.join(root, "registry", "results", "*.jsonl")))
            + sorted(glob.glob(os.path.join(root, "registry", "contrib", "*.jsonl"))))


def stream_records(root):
    for fp in record_files(root):
        with open(fp, encoding="utf-8") as f:
            for line in f:
                if not line.strip():
                    continue
                try:
                    r = json.loads(line)
                except ValueError:
                    continue
                r["_file"] = os.path.relpath(fp, root)
                yield r


def latest_records(root, only=None):
    """Stream every record once; an id that occurs twice: the last line wins, as in claim.py."""
    last = {}
    for r in stream_records(root):
        last[r["id"]] = r["_file"]
    for r in stream_records(root):
        if only is not None and r["id"] not in only:
            continue
        if last.get(r["id"]) == r["_file"]:
            yield r


def slim_loader(root):
    """What claim.Registry needs of every record, without statements: kept in memory for cross-links."""
    out = {}
    for r in stream_records(root):
        out[r["id"]] = {k: r[k] for k in SLIM_KEYS + ("_file",) if k in r}
    return out


def build_registry(root, lean_dirs=None, heavy_log=None, claim_dir=None):
    """(claim module, Registry with slim records)."""
    C = import_claim(claim_dir, root)
    full_loader = C.load_records
    C.load_records = slim_loader  # the Registry keeps slim records; pages read full ones from the stream
    try:
        reg = C.Registry(root, lean_dirs or C.LEAN_DIRS, heavy_log)
    finally:
        C.load_records = full_loader
    return C, reg


def load_placeholders(path):
    """placeholder ONE-NEW-n -> final id (registry/placeholder-ids.json); {} if absent."""
    try:
        with open(path, encoding="utf-8") as f:
            d = json.load(f)
    except (OSError, ValueError):
        return {}
    if not isinstance(d, dict):
        return {}
    out = {}
    for k, v in d.items():
        ks = str(k).strip().upper()
        vs = str(v).strip().upper()
        if PLACEHOLDER_RE.fullmatch(ks) and ID_RE.fullmatch(vs):
            out[ks] = vs
    return out


def load_numbers(path):
    """id -> issue number (registry/issue-numbers.json); {} if absent."""
    try:
        with open(path, encoding="utf-8") as f:
            d = json.load(f)
    except (OSError, ValueError):
        return {}
    return {k: int(v) for k, v in d.items() if ID_RE.fullmatch(k) and str(v).isdigit()}


def premise_tags(root):
    """The table 'Premise names' of PREMISES.md: tag -> what it stands for."""
    tags = {}
    try:
        txt = open(os.path.join(root, "docs", "PREMISES.md"), encoding="utf-8").read()
    except OSError:
        return tags
    part = txt.split("## Premise names", 1)[-1]
    for m in re.finditer(r"^\|\s*`([A-Z]+)`\s*\|\s*(.+?)\s*\|\s*$", part, re.M):
        tags.setdefault(m.group(1), m.group(2))
    return tags


def md_inline(s):
    """Escape, then keep `code` spans."""
    s = html.escape(s, quote=False)
    return re.sub(r"`([^`]+)`", r"<code>\1</code>", s)


# ---- GitHub Markdown ------------------------------------------------------------------------------
GH_ESC = re.compile(r"([\\*_\[\]<>#|~$!])")


def gh_text(s):
    """Plain record text as GitHub Markdown: keep `code` spans, escape the rest so it prints as written
    (no emphasis, no tags, no #n issue links, no @mentions, no tables, no math)."""
    out = []
    for i, part in enumerate(re.split(r"(`[^`\n]+`)", str(s))):
        if i % 2:
            out.append(part)
            continue
        part = GH_ESC.sub(r"\\\1", part)
        part = re.sub(r"@(?=\w)", "@​", part)  # a zero-width space: never a mention
        out.append(part)
    return "".join(out)


def gh_code(s):
    """An inline code span that survives backticks inside."""
    s = str(s)
    fence = "``" if "`" in s else "`"
    pad = " " if s.startswith("`") or s.endswith("`") else ""
    return f"{fence}{pad}{s}{pad}{fence}"


def shorten(t, n):
    t = " ".join(str(t).split())
    return t if len(t) <= n else t[:n - 4].rsplit(" ", 1)[0] + " ..."


# The four levels of the papers and where their sources are; every \mk{...} in them that names a record id is
# collected, so a claim page says which paper marks it (10 Dec: note, letter, article, book).
PAPER_LEVELS = (
    ("the note", "note.html", ("paper/note.tex",)),
    ("the letter", "letter.html", ("paper/letter.tex", "paper/letter/*.tex", "paper/common/*.tex")),
    ("the article", "article.html", ("paper/article.tex", "paper/article/*.tex", "paper/common/*.tex")),
    ("the book", "book.html", ("paper/book.tex", "paper/book/**/*.tex", "paper/common/*.tex",
                                  "paper/article/2-energy-momentum-mass.tex", "paper/article/A-the-ledger.tex",
                                  "paper/article/B-not-reached.tex")),
)
MK_RE = re.compile(r"\\mk\{([^{}]*)\}")
MK_ID_RE = re.compile(r"\b(?:[A-Z]{2,4}-NEW-\d+|[A-Z]{3}-\d{3,4}|H-\d{3})\b")


def index_holding_tests(root):
    """{record id: [(rel_path, label, lineno)]}: tests under src/python/physics/tests referencing each record id."""
    tests_root = os.path.join(root, "src", "python", "physics", "tests")
    if not os.path.isdir(tests_root):
        return {}
    by_id = collections.defaultdict(list)
    seen_pair = set()
    for fp in sorted(glob.glob(os.path.join(tests_root, "**", "test_*.py"), recursive=True)):
        try:
            src = open(fp, encoding="utf-8", errors="replace").read()
        except OSError:
            continue
        if not LINK_ID_RE.search(src):
            continue
        try:
            tree = ast.parse(src)
        except SyntaxError:
            continue
        rel = os.path.relpath(fp, root).replace(os.sep, "/")
        lines = src.splitlines()
        fn_ids_in_file = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.FunctionDef) and node.name.startswith("test_"):
                start = node.decorator_list[0].lineno if node.decorator_list else node.lineno
                seg = "\n".join(lines[max(0, start - 1) : (node.end_lineno or node.lineno)])
                for rid in LINK_ID_RE.findall(seg):
                    fn_ids_in_file.add(rid)
                    key = (rid, rel, node.name)
                    if key not in seen_pair:
                        seen_pair.add(key)
                        by_id[rid].append((rel, node.name, node.lineno))
        mdoc = ast.get_docstring(tree) or ""
        for rid in LINK_ID_RE.findall(mdoc):
            if rid in fn_ids_in_file:
                continue
            key = (rid, rel, "(module)")
            if key not in seen_pair:
                seen_pair.add(key)
                by_id[rid].append((rel, "(module)", 1))
    return by_id


def paper_marks(root):
    """{record id: [(paper label, html page)]}: the papers whose \\mk marks name the id."""
    out = collections.defaultdict(list)
    for label, page, pats in PAPER_LEVELS:
        seen = set()
        for pat in pats:
            for fp in sorted(glob.glob(os.path.join(root, pat), recursive=True)):
                try:
                    txt = open(fp, encoding="utf-8", errors="replace").read()
                except OSError:
                    continue
                for m in MK_RE.finditer(txt):
                    for rid in MK_ID_RE.findall(m.group(1)):
                        seen.add(rid)
        for rid in seen:
            out[rid].append((label, page))
    return out


class Pages:
    def __init__(self, C, reg, out, base_url, tags, numbers=None, pages_url=PAGES_URL, placeholders=None, version="draft"):
        self.C, self.reg, self.out, self.tags = C, reg, out, tags
        self.blob = base_url.rstrip("/")
        self.tree = self.blob.replace("/blob/", "/tree/", 1)
        self.repo = self.blob.split("/blob/")[0]
        self.pages_url = pages_url.rstrip("/")
        self.numbers = numbers if numbers is not None else {}
        self.placeholders = placeholders if placeholders is not None else {}
        self.version = version
        self.marks = paper_marks(reg.root)
        self.established = list(getattr(reg, "established", []) or [])
        self.est_by_id = {d["id"]: d for d in self.established if d.get("id")}
        self.published_ids = {
            rid for rid, rec in reg.recs.items()
            if is_new_map(rec) or rid in self.marks
        } | set(self.est_by_id)
        self.tests_by_id = index_holding_tests(reg.root)
        self.seen_by = collections.defaultdict(list)
        self.rested_on_by = collections.defaultdict(list)
        for r in reg.recs.values():
            rid = r["id"]
            for s in r.get("see") or []:
                if rid not in self.seen_by[s]:
                    self.seen_by[s].append(rid)
            if rid in self.published_ids:
                deps = []
                ass = r.get("assumes") or []
                for x in ([ass] if isinstance(ass, str) else ass):
                    if x not in deps:
                        deps.append(x)
                cited = list(deps)
                for k in ("part_of", "see"):
                    v = r.get(k)
                    for x in ([v] if isinstance(v, str) else (v or [])):
                        if x not in cited:
                            cited.append(x)
                for x in LINK_ID_RE.findall(" ".join(str(r.get(k) or "") for k in ("statement", "open"))):
                    if x not in cited:
                        cited.append(x)
                for x in cited:
                    if x not in deps and (reg.recs.get(x) or {}).get("status") in ("put-in", "adopted"):
                        deps.append(x)
                for dep in deps:
                    if dep != rid and rid not in self.rested_on_by[dep]:
                        self.rested_on_by[dep].append(rid)
        self._imports = {}
        self._rests = {}
        self._decl = {}
        orig_imports, orig_decl = reg.imports, reg.find_decl
        reg.imports = lambda p: self._imports[p] if p in self._imports else self._imports.setdefault(p, orig_imports(p))
        reg.find_decl = lambda p, d: self._decl[(p, d)] if (p, d) in self._decl else self._decl.setdefault((p, d), orig_decl(p, d))
        orig_sections = reg.sections_of

        def sections_of(r):  # records of the public tree carry their section; older claim.py may not read it
            if r.get("section") is not None:
                sec = None if r["section"] == "none" else r["section"]
                return sec, list(r.get("also_in_sections") or []), r.get("cluster")
            return orig_sections(r)
        reg.sections_of = sections_of
        self.stats = collections.Counter()
        self._public_memo = {}
        self.written = set()      # the pages written (or found unchanged) by this run
        self._page_dropped = 0
        self.unresolved = []
        self.no_folder = []

    def write(self, name, text):
        """Write a page of claims/ only when it differs from the file there (a rebuild leaves unchanged pages alone)."""
        self.written.add(name)
        path = os.path.join(self.out, name)
        if name.endswith(".html") and _META is not None:   # the head block and skip link (tools/site_meta.py), so a
            text = _META.decorate("claims/" + name, text)    # page is written once, whole, and left alone after
        try:
            with open(path, encoding="utf-8", newline="") as f:
                if f.read() == text:
                    return
        except OSError:
            pass
        with open(path, "w", encoding="utf-8", newline="") as f:
            f.write(text)

    def public_words(self, text, track=True):
        """Filter sentences with banned public-page phrases and map tower->series, spine->book, rope->line of work."""
        if not text:
            return ""
        hit = self._public_memo.get(text)   # the same text gives the same words (a record is shown on many pages)
        if hit is None:
            before = self._page_dropped
            out = self._public_words(text)
            hit = self._public_memo[text] = (out, self._page_dropped - before)
            self._page_dropped = before
        if track:
            self._page_dropped += hit[1]
        return hit[0]

    def _public_words(self, text):
        track = True
        parts = re.split(r"(?<=[.!?])\s+", str(text).strip())
        kept = []
        for s in parts:
            if not s:
                continue
            if PUBLIC_DROP_CI_RE.search(s) or PUBLIC_DROP_CS_RE.search(s):
                if track:
                    self._page_dropped += 1
            else:
                s = PUBLIC_TOWER_RE.sub(_map_tower, s)
                s = PUBLIC_SPINE_RE.sub(_map_spine, s)
                s = PUBLIC_ROPE_RE.sub(_map_rope, s)
                hd_tok = "__HOLLOW_DIAMONDS_MD__"
                s = s.replace("HOLLOW-DIAMONDS.md", hd_tok)
                s = PUBLIC_PROVEN_LEAN_RE.sub(lambda m: _cap_like(m.group(0), "proven"), s)
                s = PUBLIC_EST_RES_RE.sub(
                    lambda m: _cap_like(m.group(0), "observations" if m.group(0).lower().endswith("s") else "observation"),
                    s,
                )
                s = PUBLIC_EST_STATE_RE.sub(lambda m: "observation " + est_state_label(m.group(1).lower()), s)
                s = PUBLIC_THE_EST_RE.sub(lambda m: _cap_like(m.group(0), "the observations"), s)
                s = PUBLIC_SQUARE_MARK_RE.sub(
                    lambda m: _cap_like(m.group(0), "marks" if m.group(0).lower().endswith("s") else "mark"),
                    s,
                )
                s = PUBLIC_DIAMOND_RE.sub(
                    lambda m: _cap_like(m.group(0), "observations" if m.group(0).lower().endswith("s") else "observation"),
                    s,
                )
                s = PUBLIC_HOLLOW_RE.sub(lambda m: _cap_like(m.group(0), "open"), s)
                s = PUBLIC_FILLED_RE.sub(lambda m: _cap_like(m.group(0), "reached"), s)
                s = s.replace(hd_tok, "HOLLOW-DIAMONDS.md")
                kept.append(s)
        return " ".join(kept)

    # ---- small pieces -----------------------------------------------------------------------
    def file_rests(self, relpath):
        """The tags of a Lean file's `**Rests on:** ...` line (cached)."""
        if not relpath:
            return []
        if relpath not in self._rests:
            tags = []
            try:
                with open(os.path.join(self.reg.root, relpath), encoding="utf-8", errors="replace") as f:
                    m = REST_RE.search(f.read())
                if m:
                    tags = [t.strip() for t in m.group(1).split(",") if t.strip()]
            except OSError:
                pass
            self._rests[relpath] = tags
        return self._rests[relpath]

    def issue_url(self, rid):
        n = self.numbers.get(rid)
        return f"{self.repo}/issues/{n}" if n else None

    def issue_search_url(self, rid):
        return f"{self.repo}/issues?q=%22{rid}%22"

    # ================================================================================================
    # One data function: everything the page and the issue body show
    # ================================================================================================
    def claim_data(self, r, count=True):
        """The record as laid out on its page and in its issue: plain data, no markup."""
        C, reg = self.C, self.reg
        rid = r["id"]
        slim = reg.recs.get(rid)
        reg.recs[rid] = r  # claim() reads the full record; put the slim one back after
        try:
            c = reg.claim(rid)
        finally:
            if slim is not None:
                reg.recs[rid] = slim
        st = c.get("status", "")
        d = {"id": rid, "c": c, "status": st, "status_label": STATUS_LABEL.get(st, st),
             "status_meaning": C.STATUS_MEANING.get(st, "unknown status value"),
             "kind": r.get("kind"), "title": c.get("title", ""), "statement": c.get("statement", ""),
             "importance": r.get("importance") or r.get("weight"),
             "registry_file": c["registry_file"], "registry_url": f"{self.blob}/{c['registry_file']}",
             "claim_page": f"{self.pages_url}/claims/{rid}.html"}
        if c.get("direction"):
            d["direction"] = c["direction"]
            d["direction_meaning"] = C.DIRECTION_MEANING.get(c["direction"], "")
        # spine section
        key = c.get("section")
        if key:
            h = reg.by_key.get(key) or {}
            d["section"] = {"key": key, "short": h.get("short") or key, "hid": h.get("id"), "part": h.get("part") or "",
                            "also": [(k, (reg.by_key.get(k) or {}).get("short") or k) for k in c.get("also_in_sections") or []]}
        else:
            d["section"] = {"key": None, "cluster": c.get("cluster")}
        if c.get("open"):
            oc = c.get("open_class")
            d["open"] = {"text": c["open"], "class": oc, "meaning": C.OPEN_CLASS_MEANING.get(oc, "unclassified") if oc else None}
        if c.get("target_hit"):
            d["target_hit"] = [(k, str(c["target_hit"][k])) for k in ("source", "match", "adds", "checked") if c["target_hit"].get(k)]
        if c.get("superseded"):
            d["superseded"] = c["superseded"]
        d["corrected_by"] = [x["id"] for x in c["corrected_by"]]
        d["lean"] = self._lean_data(c, count)
        d["runs"] = self._runs_data(c, count)
        d["tests"] = self.tests_by_id.get(rid, [])
        d["rests"] = self._rests_data(r, c)
        d["headlines"] = c["headlines"]
        d["established"] = c["established"]
        d["papers"] = list(self.marks.get(r["id"], []))
        d["see"] = c.get("see") or []
        d["seen_by"] = sorted((x for x in self.seen_by.get(rid, []) if x != rid), key=id_key)
        d["corrects"] = c["corrects"]
        return d

    def _lean_data(self, c, count):
        lean = c["lean"]
        if not lean:
            return None
        C, reg = self.C, self.reg
        items = []
        for e in lean:
            it = {"ref": e["ref"], "target": e["target"], "decl": e.get("decl"), "file": e.get("file")}
            if e.get("decl") and count:
                self.stats["lean names"] += 1
            if e.get("missing"):
                if e.get("decl") and count:
                    self.stats["lean unresolved"] += 1
                    self.unresolved.append((c["id"], e["ref"], "file not found"))
                it.update(state="missing", looked_in=e["looked_in"])
            elif not e.get("decl"):
                it.update(state="file", url=f"{self.blob}/{e['file']}")
            elif not e.get("decl_found"):
                if count:
                    self.stats["lean unresolved"] += 1
                    self.unresolved.append((c["id"], e["ref"], "declaration not found"))
                it.update(state="nodecl", url=f"{self.blob}/{e['file']}")
            else:
                it.update(state="line", url=f"{self.blob}/{e['file']}#L{e['line']}", line=e["line"], qualified=e["qualified"])
            items.append(it)
        builds = [x for x in reg.commands(lean, []) if x.startswith("lake build ")]
        heavy = None
        axioms = None
        if builds:
            nheavy = [b for b in builds if "GB or more" in b]
            if nheavy:
                what = "This build passes" if len(builds) == 1 else f"{len(nheavy)} of these {len(builds)} builds pass"
                heavy = (f"Memory: {what} through modules that took {C.HEAVY_GB:.0f} GB or more of memory each to build "
                         "(from `tools/heavy_modules.log`); use a machine with room, and build one module at a time.")
            quals = [(e["module"], e["qualified"] or (e["module"] + "." + e["decl"])) for e in lean
                     if e.get("file") and e.get("decl") and not e.get("target")]
            if quals:
                axioms = "\n".join(sorted({f"import {m}" for m, _ in quals})) + "\n" + \
                    "\n".join(f"#print axioms {q}" for _, q in quals)
        return {"items": items, "builds": builds, "heavy": heavy, "axioms": axioms}

    def _runs_data(self, c, count):
        runs = c["runs"]
        if not runs:
            return None
        items = []
        for ru in runs:
            if count:
                self.stats["runs"] += 1
            if ru.get("missing"):
                if count:
                    self.stats["runs without folder"] += 1
                    self.no_folder.append((c["id"], ru["run"]))
                items.append({"run": str(ru["run"]), "missing": True})
                continue
            dd = ru["folder"]
            it = {"run": str(ru["run"]), "folder": dd, "folder_url": f"{self.tree}/{dd}",
                  "lab_notes_url": f"{self.blob}/{ru['lab_notes']}" if ru.get("lab_notes") else None,
                  "main": ru.get("main"), "scripts": ru.get("scripts") or [],
                  "outputs": [(label, f"{self.blob}/{ru[k]}") for k, label in (("out", "recorded output"),
                                                                              ("results", "recorded results")) if ru.get(k)],
                  "cmds": self.reg.commands([], [ru])}
            items.append(it)
        return {"items": items, "rerun_note": any(not x.get("missing") for x in items)}

    def _rests_data(self, r, c):
        rests = r.get("rests") or []
        cited = []
        for k in ("assumes", "part_of", "see"):
            v = r.get(k)
            for x in ([v] if isinstance(v, str) else (v or [])):
                if x not in cited:
                    cited.append(x)
        for x in LINK_ID_RE.findall(" ".join(str(r.get(k) or "") for k in ("statement", "open"))):
            if x not in cited:
                cited.append(x)
        putins = [x for x in cited if (self.reg.recs.get(x) or {}).get("status") in ("put-in", "adopted")]
        assumes = r.get("assumes") or []
        assumes = [assumes] if isinstance(assumes, str) else assumes
        lean_tags = []
        for e in c["lean"]:
            for t in self.file_rests(e.get("file")):
                if t not in lean_tags and t not in rests:
                    lean_tags.append(t)
        tag = lambda ts: [(t, self.tags.get(t, "not in the table of PREMISES.md")) for t in ts]  # noqa: E731
        rested_on_by = sorted((x for x in self.rested_on_by.get(r["id"], []) if x != r["id"]), key=id_key)
        return {"record_tags": tag(rests), "lean_tags": tag(lean_tags), "assumes": assumes,
                "putins": [x for x in putins if x not in assumes],
                "rested_on_by": rested_on_by,
                "empty": not (rests or putins or assumes or lean_tags)}

    # ================================================================================================
    # HTML
    # ================================================================================================
    def rec_link(self, rid, with_title=True, track=True):
        target_id = self.placeholders.get(rid, rid)
        if target_id in self.est_by_id:
            d = self.est_by_id[target_id]
            a = f"<a href='{html.escape(target_id)}.html'>{html.escape(rid)}</a>"
            if not with_title:
                return a
            st = str(d.get("state") or "hollow")
            t = self.public_words(str(d.get("name") or ""), track=track)
            t = t if len(t) <= 220 else t[:217].rsplit(" ", 1)[0] + " ..."
            tail = f" {html.escape(t)}" if t else ""
            return f"{a} <span class='status'>{html.escape(est_state_label(st))}</span>{tail}"
        r = self.reg.recs.get(target_id) or self.reg.recs.get(rid)
        if r is None:
            return f"{html.escape(rid)} <span class='mute'>(not in this repository)</span>"
        if target_id in self.published_ids:
            a = f"<a href='{html.escape(target_id)}.html'>{html.escape(rid)}</a>"
        else:
            a = f"<a href='../progress.html#{html.escape(target_id)}'>{html.escape(rid)}</a>"
        if not with_title:
            return a
        st = r.get("status", "")
        t = self.public_words(r.get("title", ""), track=track)
        t = t if len(t) <= 220 else t[:217].rsplit(" ", 1)[0] + " ..."
        tail = f" {html.escape(t)}" if t else ""
        return f"{a} <span class='status s-{st}'>{html.escape(STATUS_LABEL.get(st, st))}</span>{tail}"

    @staticmethod
    def tmarks(h):
        """Tests named in a record's words as [T] marks (site_common.marks_for_tests), never their long names."""
        return _SC.marks_for_tests(h, bare=True) if _SC is not None else h

    def linkify(self, text):
        out, pos = [], 0
        for m in LINK_ID_RE.finditer(text):
            out.append(md_inline(text[pos:m.start()]))
            rid = m.group(1)
            target_id = self.placeholders.get(rid, rid)
            if target_id in self.published_ids:
                out.append(f"<a href='{target_id}.html'>{rid}</a>")
            elif target_id in self.reg.recs or rid in self.reg.recs:
                out.append(f"<a href='../progress.html#{target_id}'>{html.escape(rid)}</a>")
            else:
                out.append(html.escape(rid))
            pos = m.end()
        out.append(md_inline(text[pos:]))
        return "".join(out)

    def header(self, here):
        """The site's one menu (site_common.site_nav), Claims marked."""
        return _SC.site_nav(active="claims", prefix="../")

    @staticmethod
    def with_subnav(body, here):
        """Item pages show the breadcrumb 'Claims > <ID>'; claims/index.html has no second line."""
        if here == "all claims":
            return body
        label = html.unescape(here)
        line = _SC.breadcrumb([("Claims", "index.html")], label) if _SC is not None else (
            f"<p class='breadcrumb' aria-label='Breadcrumb'><a href='index.html'>Claims</a> &#8250; <span>{html.escape(label)}</span></p>"
        )
        k = body.find("</h1>")
        return body[:k + 5] + line + body[k + 5:] if k >= 0 else line + body

    def page(self, title, here, body):
        init_js = _SC.site_head_scripts() if _SC is not None else (
            "<script>try{var t=localStorage.getItem('eu-theme');"
            "if(t)document.documentElement.setAttribute('data-theme',t);}catch(e){}</script>"
        )
        toggle_js = _SC.theme_toggle_script() if _SC is not None else (
            "<script>(function(){var b=document.getElementById('wbtheme'),r=document.documentElement;if(!b)return;"
            "function now(){return r.getAttribute('data-theme')||(matchMedia('(prefers-color-scheme: dark)').matches?'dark':'light');}"
            "function say(){b.textContent=now()==='dark'?'\\u2600 light':'\\u263E dark';}"
            "b.onclick=function(){var t=now()==='dark'?'light':'dark';r.setAttribute('data-theme',t);"
            "try{localStorage.setItem('eu-theme',t);}catch(e){}say();};say();})();</script>"
        )
        return ("<!DOCTYPE html>\n<html lang='en'><head><meta charset='utf-8'>"
                "<meta name='viewport' content='width=device-width, initial-scale=1'>"
                f"<title>{html.escape(title)}</title>{init_js}<link rel='stylesheet' href='claims.css'></head><body>"
                f"{self.header(here)}<main>{self.with_subnav(body, here)}</main>{toggle_js}</body></html>\n")

    def section_html(self, s):
        if not s["key"]:
            cl = self.public_words(s.get("cluster") or "")
            return "no section yet" + (f": {html.escape(cl)}" if cl else "")
        key = s["key"]
        short_clean = self.public_words(s["short"]) or key
        out = f"<a href='{html.escape(book_href(key, '../'))}'>{html.escape(short_clean)}</a>"
        if s["hid"]:
            part_clean = self.public_words(s["part"])
            part_str = f", {html.escape(part_clean)}" if part_clean else ""
            out += f" <span class='mute'>({html.escape(s['hid'])}{part_str})</span>"
        for k, short in s["also"]:
            also_clean = self.public_words(short) or k
            out += f"; also <a href='{html.escape(book_href(k, '../'))}'>{html.escape(also_clean)}</a>"
        return out

    def lean_html(self, L):
        if not L:
            return ""
        out = ["<h2>Lean</h2><ul class='plain'>"]
        for e in L["items"]:
            tag = "<span class='mute'>target statement (the law as stated; not a proof of it):</span> " if e["target"] else ""
            if e["state"] == "missing":
                out.append(f"<li>{tag}<code>{html.escape(e['ref'])}</code> <span class='flag'>file not found in this "
                           f"repository (looked in {html.escape(', '.join(e['looked_in']))})</span></li>")
            elif e["state"] == "file":
                out.append(f"<li>{tag}the whole file <a href='{e['url']}'><code>{html.escape(e['file'])}</code></a></li>")
            elif e["state"] == "nodecl":
                out.append(f"<li>{tag}<code>{html.escape(e['decl'])}</code> in <a href='{e['url']}'><code>"
                           f"{html.escape(e['file'])}</code></a> <span class='flag'>declaration not found in the "
                           "file by a text search; search the file for its name</span></li>")
            else:
                out.append(f"<li>{tag}<a href='{e['url']}'><code>{html.escape(e['qualified'])}</code></a>"
                           f" <span class='mute'>in {html.escape(e['file'])}, line {e['line']}</span></li>")
        out.append("</ul>")
        if L["builds"]:
            out.append("<h3>Check it yourself</h3><p>From the root of a clone, with "
                       "<a href='https://lean-lang.org/install/'>Lean</a> installed:</p><pre>")
            out.append("lake exe cache get    # once: Mathlib's prebuilt files\n")
            for b in L["builds"]:
                out.append(html.escape(b) + "\n")
            out.append("</pre>")
            if L["heavy"]:
                out.append(f"<p class='warn'>{md_inline(L['heavy'])}</p>")
            if L["axioms"]:
                out.append("<p>Then save this as <code>Axioms.lean</code> at the root and run "
                           "<code>lake env lean Axioms.lean</code>. Each theorem should depend only on "
                           "<code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code> "
                           "(no <code>sorryAx</code>):</p>")
                out.append(f"<pre>{html.escape(L['axioms'])}</pre>")
            out.append("<p class='mute'>Read the theorem's statement against the title above: the build checks the "
                       "proof, not that the theorem says what the record says.</p>")
        return "".join(out)

    @staticmethod
    def _has_banned_token(s):
        return bool(PUBLIC_DROP_CI_RE.search(s) or PUBLIC_DROP_CS_RE.search(s) or PUBLIC_TOWER_RE.search(s))

    def _clean_cmd_line(self, cmd):
        if not self._has_banned_token(cmd):
            return cmd
        m = re.match(r"^(#\s*sims/run\S+:\s*several scripts\s*\()([^)]*)(\).*)$", cmd)
        if m:
            kept = [x.strip() for x in m.group(2).split(",") if x.strip() and not self._has_banned_token(x)]
            return f"{m.group(1)}{', '.join(kept)}{m.group(3)}"
        return ""

    def runs_html(self, R):
        if not R:
            return ""
        out = ["<h2>Runs</h2><ul class='plain'>"]
        for ru in R["items"]:
            if ru.get("missing"):
                out.append(f"<li>run {html.escape(ru['run'])} <span class='flag'>no folder "
                           f"<code>sims/run{html.escape(ru['run'])}</code> in this repository</span></li>")
                continue
            d = ru["folder"]
            parts = [f"<a href='{ru['folder_url']}'><code>{html.escape(d)}</code></a>"]
            parts.append(f"<a href='{ru['lab_notes_url']}'>lab notes</a>" if ru["lab_notes_url"]
                         else "<span class='mute'>no lab_notes.md</span>")
            if ru["main"] and not self._has_banned_token(ru["main"]):
                parts.append(f"script <a href='{self.blob}/{d}/{ru['main']}'><code>{html.escape(ru['main'])}</code></a>")
            elif ru["scripts"]:
                safe_scripts = [s for s in ru["scripts"] if not self._has_banned_token(s)]
                if safe_scripts:
                    parts.append("scripts " + ", ".join(f"<a href='{self.blob}/{d}/{s}'><code>{html.escape(s)}</code></a>"
                                                        for s in safe_scripts[:12])
                                 + (" ..." if len(safe_scripts) > 12 else ""))
            for label, url in ru["outputs"]:
                parts.append(f"<a href='{url}'>{label}</a>")
            item = "<li>" + " · ".join(parts)
            if ru["cmds"]:   # inside the item (a list holds only items), and reachable by keyboard when it scrolls
                cleaned_cmds = [c for c in (self._clean_cmd_line(x) for x in ru["cmds"]) if c]
                if cleaned_cmds:
                    item += "<pre tabindex='0'>" + html.escape("\n".join(cleaned_cmds)) + "</pre>"
            out.append(item + "</li>")
        out.append("</ul>")
        if R["rerun_note"]:
            out.append("<p class='mute'>Re-run from the root of a clean clone with the packages of "
                       "<code>requirements.txt</code>; then compare with the recorded output and read the lab "
                       "notes for what was predicted and what failed.</p>")
        return "".join(out)

    def tests_html(self, T):
        if not T:
            return ""
        out = ["<h2>Tests</h2><ul class='plain'>"]
        for rel, fn, line in T:
            label = rel if fn == "(module)" else f"{rel}::{fn}"
            out.append(f"<li><a href='{self.blob}/{html.escape(rel)}#L{line}'><code>{html.escape(label)}</code></a></li>")
        out.append("</ul>")
        return "".join(out)

    def putins_html(self, P):
        out = ["<h2>What it rests on</h2>"]
        if P["empty"]:
            out.append("<p class='mute'>The record names no premise tags and cites no "
                       "put-in or adopted record.</p>")
        else:
            for label, ts in (("Premise tags of the record", P["record_tags"]),
                              ("Premise tags of its Lean files (their <code>Rests on</code> line)", P["lean_tags"])):
                if not ts:
                    continue
                out.append(f"<p>{label}, as named in <a href='{self.blob}/docs/PREMISES.md'>PREMISES.md</a>:</p><ul class='plain'>")
                for t, desc in ts:
                    t_clean = PUBLIC_TOWER_RE.sub(_map_tower, t)
                    desc_clean = self.public_words(desc)
                    if desc_clean:
                        out.append(f"<li><code>{html.escape(t_clean)}</code>: {md_inline(desc_clean)}</li>")
                    else:
                        out.append(f"<li><code>{html.escape(t_clean)}</code></li>")
                out.append("</ul>")
            if P["assumes"]:
                out.append("<p>Assumes, as given:</p><ul class='plain'>"
                           + "".join(f"<li>{self.rec_link(x)}</li>" for x in P["assumes"]) + "</ul>")
            if P["putins"]:
                out.append("<p>Put-in or adopted records it cites (assumed; each counted once in the ledger):</p>"
                           "<ul class='plain'>" + "".join(f"<li>{self.rec_link(x)}</li>" for x in P["putins"]) + "</ul>")
        if P.get("rested_on_by"):
            out.append("<h3>Records that rest on it</h3><ul class='plain'>"
                       + "".join(f"<li>{self.rec_link(x)}</li>" for x in P["rested_on_by"]) + "</ul>")
        return "".join(out)

    def html_page(self, d):
        c, rid, st = d["c"], d["id"], d["status"]
        title_clean = self.public_words(d["title"])
        status_meaning = HTML_STATUS_MEANING.get(st, d["status_meaning"])
        b = []
        b.append(f"<h1><span class='id'>{html.escape(rid)}</span>{self.tmarks(html.escape(title_clean))}</h1>")
        b.append("<dl class='facts'>")
        b.append(f"<dt>Status</dt><dd><span class='status s-{st}'>{html.escape(d['status_label'])}</span> "
                 f"{md_inline(status_meaning)}</dd>")
        if d.get("direction"):
            b.append(f"<dt>Direction</dt><dd>{html.escape(d['direction'])}: {html.escape(d['direction_meaning'])}</dd>")
        b.append(f"<dt>Book section</dt><dd>{self.section_html(d['section'])}</dd>")
        if c.get("date"):
            b.append(f"<dt>Date</dt><dd>{html.escape(str(c['date']))}</dd>")
        if d["importance"]:
            b.append(f"<dt>Importance</dt><dd>{html.escape(str(d['importance']))}</dd>")
        if c.get("name"):
            name_clean = self.public_words(str(c["name"]))
            if name_clean:
                b.append(f"<dt>Named law</dt><dd>{html.escape(name_clean)}</dd>")
        if c.get("part_of"):
            b.append(f"<dt>Part of</dt><dd>{self.rec_link(c['part_of'])}</dd>")
        b.append(f"<dt>Record</dt><dd><a href='{d['registry_url']}'><code>{html.escape(d['registry_file'])}</code></a>"
                 f" <span class='mute'>(or <code>python tools/claim.py {html.escape(rid)}</code>)</span></dd>")
        iu = self.issue_url(rid)
        if iu:
            b.append(f"<dt>Discussion</dt><dd><a href='{iu}'>issue #{self.numbers[rid]}</a></dd>")
        b.append("</dl>")
        if st == "open":
            if iu:
                b.append(f"<p class='warn'>Open: discuss it in <a href='{iu}'>issue #{self.numbers[rid]}</a>.</p>")
            else:
                b.append(f"<p class='warn'>Open issue: search the repository's issues for {html.escape(rid)} "
                         f"(<a href='{self.issue_search_url(rid)}'>search</a>).</p>")
        if d.get("superseded"):
            sup = d["superseded"]
            if sup is True:
                b.append("<p class='warn'>Superseded.</p>")
            else:
                sup_clean = self.public_words(str(sup))
                b.append("<p class='warn'>Superseded" + (" by " + self.linkify(sup_clean) if sup_clean else "") + ".</p>")
        if d["corrected_by"]:
            b.append("<div class='warn'><b>Corrected by a later record:</b><ul class='plain'>"
                     + "".join(f"<li>{self.rec_link(x)}</li>" for x in d["corrected_by"]) + "</ul></div>")
        b.append("<h2>Statement</h2>")
        stmt_clean = self.public_words(d["statement"])
        if stmt_clean:
            b.append(f"<p>{self.tmarks(self.linkify(stmt_clean))}</p>")
        else:
            b.append("<p class='mute'>See the registry record for the original wording.</p>")
        if d.get("open"):
            o = d["open"]
            open_clean = self.public_words(o["text"])
            if open_clean:
                lab = f" <span class='mute'>({html.escape(o['class'])}: {html.escape(o['meaning'])})</span>" if o["class"] else ""
                b.append(f"<h3>What it does not show{lab}</h3><p class='notshown'>{self.tmarks(self.linkify(open_clean))}</p>")
        if d.get("target_hit"):
            th_items = []
            for k, v in d["target_hit"]:
                v_clean = self.public_words(v)
                if v_clean:
                    th_items.append(f"<li><b>{k}</b>: {self.tmarks(self.linkify(v_clean))}</li>")
            if th_items:
                b.append("<h3>A published result reached</h3><ul class='plain'>" + "".join(th_items) + "</ul>")
        b.append(self.putins_html(d["rests"]))
        if d["headlines"] or d["established"] or d["papers"]:
            b.append("<h2>Where the papers use it</h2><ul class='plain'>")
            for label, page in d["papers"]:
                b.append(f"<li>marked in <a href='../{html.escape(page)}'>{html.escape(label)}</a></li>")
            for h in d["headlines"]:
                lv = f" (levels: {', '.join(h['levels'])})" if h["levels"] else ""
                h_short = self.public_words(h["short"] or h["key"] or "")
                h_line = self.public_words(h["headline"] or "")
                b.append(f"<li><a href='{html.escape(book_href(h['key'] or '', '../'))}'>{html.escape(h_short or h['key'] or '')}</a>"
                         f" <span class='mute'>{html.escape(h_line)}</span>, as {html.escape(h['role'])}{html.escape(lv)}</li>")
            for x in d["established"]:
                eid = html.escape(str(x["id"]))
                st_label = html.escape(est_state_label(x["state"]))
                ename = self.public_words(str(x["name"]))
                b.append(f"<li>observation <a href='{eid}.html'>{eid}</a> {html.escape(ename)} "
                         f"<span class='mute'>[{st_label}]</span></li>")
            b.append("</ul>")
        if d["see"] or d["seen_by"] or d["corrects"]:
            b.append("<h2>Related records</h2>")
            if d["see"]:
                b.append("<h3>It sees</h3><ul class='plain'>" + "".join(f"<li>{self.rec_link(x)}</li>" for x in d["see"]) + "</ul>")
            if d["seen_by"]:
                b.append("<h3>Seen by</h3><ul class='plain'>" + "".join(f"<li>{self.rec_link(x)}</li>" for x in d["seen_by"]) + "</ul>")
            if d["corrects"]:
                b.append("<h3>It corrects</h3><ul class='plain'>" + "".join(f"<li>{self.rec_link(x)}</li>" for x in d["corrects"]) + "</ul>")
        # the record's code and tests: the page's foot, where long names and paths may stand (the owner, 18 Dec:
        # "the footer can have long names and lists of stuff and tests and whatnot, but just not in the prose")
        foot = self.lean_html(d["lean"]) + self.runs_html(d["runs"]) + self.tests_html(d["tests"])
        if foot:
            b.append(f"<div class='page-foot'>{foot}</div>")
        b.append("<div class='cite-box'>"
                 "<b>Cite as:</b> <code>" + html.escape(d["claim_page"]) + "</code>"
                 f" · version <code>{html.escape(self.version)}</code>"
                 f" · <a href='{self.repo}/releases'>release archive</a>"
                 "</div>")
        b.append("<footer>Generated from the registry by <code>tools/claim_pages.py</code>. "
                 "The record is the source; this page only lays it out.</footer>")
        page_title = f"{rid}: {title_clean[:90]}" if title_clean else rid
        return self.page(page_title, html.escape(rid), "".join(b))

    def claim_page(self, r):
        if r["id"] not in self.published_ids:
            self.old_map_stub(r["id"])
            return
        self._page_dropped = 0
        d = self.claim_data(r)
        self.write(f"{d['id']}.html", self.html_page(d))
        self.stats["pages"] += 1
        if self._page_dropped:
            self.stats["dropped_sentences"] += self._page_dropped
            self.stats["dropped_pages"] += 1

    def old_map_stub(self, rid):
        """An old-map record gets no page, but its published address stays alive: a stub forwarding to the record on
        the map (one-map.html#<ID>), with no text of the record."""
        target = f"../progress.html#{rid}"
        canon = f"{self.pages_url}/progress.html#{rid}"
        if _SC is not None:
            body = _SC.redirect_stub_html(target, canon, rid, f"{rid} on Progress")
        else:
            body = (f"<!DOCTYPE html><html lang='en'><head><meta charset='utf-8'><title>{html.escape(rid)}</title>"
                    f"<meta http-equiv='refresh' content='0; url={html.escape(target)}'></head>"
                    f"<body><p>Moved to <a href='{html.escape(target)}'>{html.escape(rid)} on Progress</a>.</p></body></html>\n")
        self.write(f"{rid}.html", body)
        self.stats["old_map_stubs"] += 1

    def established_html(self, d):
        eid = d["id"]
        name = self.public_words(str(d.get("name") or ""))
        st = str(d.get("state") or "hollow")
        st_label = est_state_label(st)
        st_cls = "s-proven" if st == "filled" else ("s-open" if st in ("hollow", "undecided", "not_evaded", "broken") else "")
        secs = [
            h for h in getattr(self.reg, "headlines", []) or []
            if eid in (h.get("established") or []) and h.get("key")
        ]
        b = [f"<h1><span class='id'>{html.escape(eid)}</span>{self.tmarks(html.escape(name))}</h1>"]
        b.append("<dl class='facts'>")
        b.append(f"<dt>State</dt><dd><span class='status {st_cls}'>{html.escape(st_label)}</span></dd>")
        if d.get("tier") is not None:
            b.append(f"<dt>Tier</dt><dd>{html.escape(str(d['tier']))}</dd>")
        if d.get("source_status"):
            b.append(f"<dt>Source check</dt><dd>{html.escape(str(d['source_status']))}</dd>")
        if secs:
            sec_links = ", ".join(
                f"<a href='{html.escape(book_href(h['key'], '../'))}'>{html.escape(self.public_words(h.get('short') or h['key']) or h['key'])}</a>"
                for h in secs
            )
            b.append(f"<dt>Book section</dt><dd>{sec_links}</dd>")
        b.append(f"<dt>Record</dt><dd><a href='{self.blob}/registry/established.json'><code>registry/established.json</code></a></dd>")
        b.append("</dl>")
        for field, heading in (("statement", "Statement"), ("test", "Test"), ("source", "Source"), ("note", "Note")):
            if d.get(field):
                cleaned = self.public_words(str(d[field]))
                if cleaned:
                    b.append(f"<h2>{heading}</h2>")
                    b.append(f"<p>{self.tmarks(self.linkify(cleaned))}</p>")
        if isinstance(d.get("target_hit"), dict):
            th = d["target_hit"]
            items = []
            for k in ("source", "match", "adds", "checked"):
                if th.get(k):
                    v_clean = self.public_words(str(th[k]))
                    if v_clean:
                        items.append((k, v_clean))
            if items:
                b.append("<h3>A published result reached</h3><ul class='plain'>")
                for k, v in items:
                    b.append(f"<li><b>{html.escape(k)}</b>: {self.tmarks(self.linkify(v))}</li>")
                b.append("</ul>")
        recs = d.get("records") or []
        if recs:
            b.append("<h2>Linked records</h2><ul class='plain'>"
                     + "".join(f"<li>{self.rec_link(x)}</li>" for x in recs) + "</ul>")
        runs = [self.reg.run_entry(n) for n in (d.get("runs") or [])]
        if runs:   # the page's foot (see claim pages)
            b.append("<div class='page-foot'>" + self.runs_html(self._runs_data({"id": eid, "runs": runs}, count=False)) + "</div>")
        cite_url = f"{self.pages_url}/claims/{eid}.html"
        b.append("<div class='cite-box'>"
                 "<b>Cite as:</b> <code>" + html.escape(cite_url) + "</code>"
                 f" · version <code>{html.escape(self.version)}</code>"
                 f" · <a href='{self.repo}/releases'>release archive</a>"
                 "</div>")
        b.append("<footer>Generated from the registry by <code>tools/claim_pages.py</code>. "
                 "<code>registry/established.json</code> is the source; this page only lays it out.</footer>")
        page_title = f"{eid}: {name[:90]}" if name else eid
        return self.page(page_title, html.escape(eid), "".join(b))

    def established_page(self, d):
        eid = d["id"]
        self._page_dropped = 0
        self.write(f"{eid}.html", self.established_html(d))
        self.stats["established_pages"] += 1
        self.stats["pages"] += 1
        if self._page_dropped:
            self.stats["dropped_sentences"] += self._page_dropped
            self.stats["dropped_pages"] += 1

    def write_placeholder_stubs(self):
        with open(os.path.join(self.out, "placeholder-ids.json"), "w", encoding="utf-8") as f:
            json.dump(self.placeholders, f, indent=2, sort_keys=True)
            f.write("\n")
        for ph, target_id in sorted(self.placeholders.items()):
            if ph == target_id or ph in self.published_ids:
                continue
            canon = f"{self.pages_url}/claims/{target_id}.html"
            if _SC is not None:
                body = _SC.redirect_stub_html(f"{target_id}.html", canon, f"{ph} -> {target_id}", f"{ph} -> {target_id}")
            else:
                body = (f"<!DOCTYPE html><html lang='en'><head><meta charset='utf-8'>"
                        f"<title>{html.escape(ph)} -&gt; {html.escape(target_id)}</title>"
                        f"<link rel='canonical' href='{html.escape(canon)}'>"
                        f"<meta http-equiv='refresh' content='0; url={html.escape(target_id)}.html'>"
                        f"<script>location.replace({json.dumps(target_id + '.html')} + (location.hash || ''));</script>"
                        f"</head><body><p>Moved to <a href='{html.escape(target_id)}.html'>{html.escape(target_id)}</a>.</p></body></html>\n")
            self.write(f"{ph}.html", body)

    # ================================================================================================
    # GitHub Markdown (the issue body)
    # ================================================================================================
    def gh_rec(self, rid, numbers, with_title=True, title_len=160):
        """A record as a Markdown link to its issue (plain id while it has no number yet)."""
        r = self.reg.recs.get(rid)
        if r is None:
            return f"{rid} (not in this repository)"
        n = numbers.get(rid)
        a = f"[{rid}]({self.repo}/issues/{n})" if n else rid
        if not with_title:
            return a
        st = r.get("status", "")
        return f"{a} *{STATUS_LABEL.get(st, st)}*: {gh_text(shorten(r.get('title', ''), title_len))}"

    def gh_linkify(self, text, numbers):
        out, pos = [], 0
        for m in LINK_ID_RE.finditer(text):
            out.append(gh_text(text[pos:m.start()]))
            rid = m.group(1)
            target_id = self.placeholders.get(rid, rid)
            n = numbers.get(target_id) if (target_id in self.reg.recs or rid in self.reg.recs) else None
            out.append(f"[{rid}]({self.repo}/issues/{n})" if n else rid)
            pos = m.end()
        out.append(gh_text(text[pos:]))
        return "".join(out)

    def markdown_body(self, d, numbers=None, list_cap=None, title_len=160, text_cap=None):
        """The issue body: the same content as the page, as GitHub Markdown. list_cap shortens long lists of
        related records and text_cap long texts (used only when a body would pass GitHub's limit)."""
        numbers = self.numbers if numbers is None else numbers
        c, rid, st = d["c"], d["id"], d["status"]
        rec = lambda x: self.gh_rec(x, numbers, title_len=title_len)  # noqa: E731
        txt = lambda s: self.gh_linkify(s if not text_cap or len(s) <= text_cap else shorten(s, text_cap), numbers)  # noqa: E731

        def capped(ids):
            if list_cap is None or len(ids) <= list_cap:
                return "".join(f"- {rec(x)}\n" for x in ids)
            more = len(ids) - list_cap
            return ("".join(f"- {rec(x)}\n" for x in ids[:list_cap])
                    + f"- ... and {more} more: see the [claim page]({d['claim_page']})\n")

        b = [f"<!-- claim:{rid} -->\n"]
        b.append(f"**{rid}** · **{d['status_label']}**: {gh_text(d['status_meaning'])}\n\n")
        if d.get("direction"):
            b.append(f"- **Direction:** {d['direction']}: {gh_text(d['direction_meaning'])}\n")
        s = d["section"]
        if s["key"]:
            sec = f"[{gh_text(s['short'])}]({self.pages_url}/{book_href(s['key'])})"
            if s["hid"]:
                sec += f" ({gh_text(s['hid'])}, {gh_text(s['part'])})"
            for k, short in s["also"]:
                sec += f"; also [{gh_text(short)}]({self.pages_url}/{book_href(k)})"
        else:
            sec = "no section yet" + (f": {gh_text(s['cluster'])}" if s.get("cluster") else "")
        b.append(f"- **Book section:** {sec}\n")
        if c.get("date"):
            b.append(f"- **Date:** {gh_text(c['date'])}\n")
        if d["importance"]:
            b.append(f"- **Importance:** {gh_text(d['importance'])}\n")
        if c.get("name"):
            b.append(f"- **Named law:** {gh_text(c['name'])}\n")
        if c.get("part_of"):
            b.append(f"- **Part of:** {rec(c['part_of'])}\n")
        b.append(f"- **Record:** [{gh_code(d['registry_file'])}]({d['registry_url']}) "
                 f"(or {gh_code('python tools/claim.py ' + rid)}); claim page: [{rid}]({d['claim_page']})\n\n")
        if d.get("superseded"):
            sup = d["superseded"]
            b.append("> [!WARNING]\n> Superseded" + ("" if sup is True else " by " + txt(str(sup))) + ".\n\n")
        if d["corrected_by"]:
            b.append("> [!WARNING]\n> **Corrected by a later record:**\n"
                     + "".join(f"> - {rec(x)}\n" for x in d["corrected_by"]) + "\n")
        b.append("### Statement\n\n" + txt(d["statement"]) + "\n\n")
        if d.get("open"):
            o = d["open"]
            lab = f" ({o['class']}: {gh_text(o['meaning'])})" if o["class"] else ""
            b.append(f"### What it does not show{lab}\n\n> {txt(o['text'])}\n\n")
        if d.get("target_hit"):
            b.append("### A published result reached\n\n"
                     + "".join(f"- **{k}**: {txt(v)}\n" for k, v in d["target_hit"]) + "\n")
        L = d["lean"]
        if L:
            b.append("### Lean\n\n")
            for e in L["items"]:
                tag = "target statement (the law as stated; not a proof of it): " if e["target"] else ""
                if e["state"] == "missing":
                    b.append(f"- {tag}{gh_code(e['ref'])} **file not found in this repository** "
                             f"(looked in {gh_text(', '.join(e['looked_in']))})\n")
                elif e["state"] == "file":
                    b.append(f"- {tag}the whole file [{gh_code(e['file'])}]({e['url']})\n")
                elif e["state"] == "nodecl":
                    b.append(f"- {tag}{gh_code(e['decl'])} in [{gh_code(e['file'])}]({e['url']}) **declaration not "
                             "found in the file by a text search**; search the file for its name\n")
                else:
                    b.append(f"- {tag}[{gh_code(e['qualified'])}]({e['url']}) in {gh_code(e['file'])}, line {e['line']}\n")
            if L["builds"]:
                b.append("\n**Check it yourself.** From the root of a clone, with "
                         "[Lean](https://lean-lang.org/install/) installed:\n\n```sh\n"
                         "lake exe cache get    # once: Mathlib's prebuilt files\n" + "\n".join(L["builds"]) + "\n```\n\n")
                if L["heavy"]:
                    b.append("> [!NOTE]\n> " + L["heavy"] + "\n\n")
                if L["axioms"]:
                    b.append("Then save this as `Axioms.lean` at the root and run `lake env lean Axioms.lean`. Each "
                             "theorem should depend only on `propext`, `Classical.choice` and `Quot.sound` "
                             "(no `sorryAx`):\n\n```lean\n" + L["axioms"] + "\n```\n\n")
                b.append("Read the theorem's statement against the title above: the build checks the proof, not that "
                         "the theorem says what the record says.\n\n")
            else:
                b.append("\n")
        R = d["runs"]
        if R:
            b.append("### Runs\n\n")
            for ru in R["items"]:
                if ru.get("missing"):
                    b.append(f"- run {ru['run']} **no folder** {gh_code('sims/run' + ru['run'])} in this repository\n")
                    continue
                f = ru["folder"]
                parts = [f"[{gh_code(f)}]({ru['folder_url']})"]
                parts.append(f"[lab notes]({ru['lab_notes_url']})" if ru["lab_notes_url"] else "no lab\\_notes.md")
                if ru["main"]:
                    parts.append(f"script [{gh_code(ru['main'])}]({self.blob}/{f}/{ru['main']})")
                elif ru["scripts"]:
                    parts.append("scripts " + ", ".join(f"[{gh_code(x)}]({self.blob}/{f}/{x})" for x in ru["scripts"][:12])
                                 + (" ..." if len(ru["scripts"]) > 12 else ""))
                for label, url in ru["outputs"]:
                    parts.append(f"[{label}]({url})")
                b.append("- " + " · ".join(parts) + "\n")
                if ru["cmds"]:
                    b.append("\n  ```sh\n" + "".join(f"  {x}\n" for x in ru["cmds"]) + "  ```\n")
            if R["rerun_note"]:
                b.append("\nRe-run from the root of a clean clone with the packages of `requirements.txt`; then compare "
                         "with the recorded output and read the lab notes for what was predicted and what failed.\n")
            b.append("\n")
        P = d["rests"]
        b.append("### What it rests on\n\n")
        if P["empty"]:
            b.append("The record names no premise tags and cites no put-in or adopted record.\n\n")
        else:
            for label, ts in (("Premise tags of the record", P["record_tags"]),
                              ("Premise tags of its Lean files (their `Rests on` line)", P["lean_tags"])):
                if ts:
                    b.append(f"{label}, as named in [PREMISES.md]({self.blob}/docs/PREMISES.md):\n\n"
                             + "".join(f"- {gh_code(t)}: {gh_text(desc)}\n" for t, desc in ts) + "\n")
            if P["assumes"]:
                b.append("Assumes, as given:\n\n" + capped(P["assumes"]) + "\n")
            if P["putins"]:
                b.append("Put-in or adopted records it cites (assumed; each counted once in the ledger):\n\n"
                         + capped(P["putins"]) + "\n")
        if d["headlines"] or d["established"] or d["papers"]:
            b.append("### Where the papers use it\n\n")
            for label, page in d["papers"]:
                b.append(f"- marked in [{gh_text(label)}]({self.pages_url}/{page})\n")
            for h in d["headlines"]:
                lv = f" (levels: {', '.join(h['levels'])})" if h["levels"] else ""
                b.append(f"- [{gh_text(h['short'] or h['key'] or '')}]({self.pages_url}/{book_href(h['key'] or '')}) "
                         f"{gh_text(h['headline'] or '')}, as {gh_text(h['role'])}{gh_text(lv)}\n")
            for x in d["established"]:
                b.append(f"- established result {gh_text(x['id'])} {gh_text(x['name'])} \\[{gh_text(x['state'])}\\]\n")
            b.append("\n")
        if d["see"] or d["seen_by"] or d["corrects"]:
            b.append("### Related records\n\n")
            for label, ids in (("It sees", d["see"]), ("Seen by", d["seen_by"]), ("It corrects", d["corrects"])):
                if ids:
                    b.append(f"**{label}:**\n\n" + capped(ids) + "\n")
        b.append("---\n<sub>Generated from the registry by `tools/issues_sync.py`. The record is the source: edits to "
                 "this text, the title, the labels or the open or closed state are overwritten at the next sync. "
                 "Comments are never touched: discuss below.</sub>\n")
        return "".join(b)

    # ---- index -------------------------------------------------------------------------------
    def index_page(self):
        reg = self.reg
        new_recs = [r for r in reg.recs.values() if is_new_map(r)]
        by_sec = collections.defaultdict(list)
        status = collections.Counter()
        for r in new_recs:
            sec, also, cluster = reg.sections_of(r)
            by_sec[sec].append(r)
            status[r.get("status")] += 1
        b = ["<h1><span class='id'>Claims</span>Records and observations</h1>",
             f"<p class='lead'>{html.escape(_SW.sw('lead.claims')) if _SW is not None else ''}</p>",
             f"<p>{len(new_recs)} current records (<code>crystal.jsonl</code>): "
             + ", ".join(f"{n} {html.escape(STATUS_LABEL.get(s, str(s)))}" for s, n in status.most_common())
             + f"; plus {len(self.established)} observations. Earlier records remain listed on "
             "<a href='../progress.html'>Progress</a>.</p>"]
        jump, body, part = [], [], None      # jump: the side contents, one entry a part, its sections folded under it
        part_idx = 0
        part_counts = collections.Counter()
        sec_parts = []
        for h in reg.headlines:
            rs = by_sec.pop(h.get("key"), [])
            part_clean = self.public_words(h.get("part") or "", track=False)
            sec_parts.append((h, rs, part_clean))
            part_counts[part_clean] += len(rs)
        for h, rs, part_clean in sec_parts:
            if part_clean != part:
                part = part_clean
                part_idx += 1
                pid = f"part-{part_idx}"
                short_part = part.split(":", 1)[0].strip() if ":" in part else part
                jump.append([f"<a href='#{pid}'><span class='num'>{part_idx}</span> {html.escape(short_part)}</a>", []])
                body.append(f"<h2 id='{pid}'><span class='num'>{part_idx}</span> {html.escape(part)}</h2>")
            anchor = html.escape(h.get("key") or "")
            short_clean = self.public_words(h.get("short") or "", track=False)
            hid = html.escape(h.get("id") or "")
            num_h = f"<span class='num'>{hid}</span> " if hid else ""
            if rs:
                jump[-1][1].append(f"<a href='#{anchor}'>{html.escape(short_clean)}</a>")
            body.append(f"<h3 id='{anchor}'>{num_h}<a href='{html.escape(book_href(h.get('key') or '', '../'))}'>"
                        f"{html.escape(short_clean)}</a> <span class='mute'>({len(rs)})</span></h3>")
            body.append(self.rows(rs))
        rest = [r for k, rs in by_sec.items() for r in rs]
        if rest:
            part_idx += 1
            body.append(f"<h2 id='no-section'><span class='num'>{part_idx}</span> No section yet</h2>")
            jump.append([f"<a href='#no-section'><span class='num'>{part_idx}</span> No section yet</a>", []])
            body.append(self.rows(rest))
        if self.established:
            part_idx += 1
            body.append(f"<h2 id='established'><span class='num'>{part_idx}</span> Observations</h2>")
            jump.append([f"<a href='#established'><span class='num'>{part_idx}</span> Observations</a>", []])
            est_rows = ["<table class='idx'>"]
            for d in sorted(self.established, key=lambda x: id_key(x["id"])):
                eid = html.escape(d["id"])
                st = str(d.get("state") or "hollow")
                st_cls = "s-proven" if st == "filled" else ("s-open" if st in ("hollow", "undecided", "not_evaded", "broken") else "")
                ename = self.public_words(str(d.get("name") or ""), track=False)
                est_rows.append(
                    f"<tr><td class='id'><a href='{eid}.html'>{eid}</a></td>"
                    f"<td class='st'><span class='status {st_cls}'>{html.escape(est_state_label(st))}</span></td>"
                    f"<td>{html.escape(ename)}</td></tr>"
                )
            est_rows.append("</table>")
            body.append("".join(est_rows))
        items = []
        for top, subs in jump:
            if subs:
                items.append(f"<li class='t1'><details class='wbch'><summary>{top}</summary><ul>"
                             + "".join(f"<li class='t2'>{s}</li>" for s in subs) + "</ul></details></li>")
            else:
                items.append(f"<li class='t1'>{top}</li>")
        toc = ("<details class='wbtoc' id='wbtoc' open><summary>Contents</summary><ul>" + "".join(items) + "</ul></details>")
        # open at the side when wide, a fold when narrow; the heading in view is marked and its part opened
        toc_js = (
            "<script>(function(){var t=document.getElementById('wbtoc');if(!t)return;"
            "var wide=matchMedia('(min-width: 1100px)');function fit(){t.open=wide.matches;}fit();wide.addEventListener('change',fit);"
            "var links=[].slice.call(t.querySelectorAll('a')),heads=links.map(function(a){return document.getElementById(a.getAttribute('href').slice(1));});"
            "var cur=null,auto=null;function spy(){var i,best=-1,bt=-Infinity,y;for(i=0;i<heads.length;i++)if(heads[i]){y=heads[i].getBoundingClientRect().top;if(y<140&&y>=bt){bt=y;best=i;}}"
            "if(best===cur)return;if(cur!==null&&links[cur])links[cur].classList.remove('here');cur=best;if(best<0)return;"
            "links[best].classList.add('here');var ch=links[best].closest('details.wbch');"
            "if(ch!==auto){if(auto)auto.open=false;if(ch&&!ch.open){ch.open=true;auto=ch;}else auto=null;}}"
            "addEventListener('scroll',spy,{passive:true});spy();})();</script>"
        )
        b = ["<div class='claims-page'>", toc, "<div class='claims-body'>"] + b + body + ["</div></div>", toc_js]
        resolver = (
            "<script>(function(){var m=" + json.dumps(self.placeholders, separators=(",", ":")) + ";"
            "var q=new URLSearchParams(location.search).get('id')||(location.hash||'').replace(/^#/,'');"
            "if(q){var k=q.toUpperCase(),t=m[k];if(t)location.replace(t+'.html');}"
            "})();</script>"
        )
        idx_title = f"Claims — {_SC.SITE_TITLE}" if _SC is not None else "Claims: every record by book section"
        self.write("index.html", self.page(idx_title, "all claims", "".join(b) + resolver))

    def rows(self, rs):
        out = ["<table class='idx'>"]
        for r in sorted(rs, key=lambda r: id_key(r["id"])):
            rid = r["id"]
            st = r.get("status", "")
            t = self.public_words(r.get("title", ""), track=False)
            t = t if len(t) <= 200 else t[:197].rsplit(" ", 1)[0] + " ..."
            target_id = self.placeholders.get(rid, rid)
            cell = f"<a href='{target_id}.html'>{rid}</a>" if target_id in self.published_ids else f"<a href='../progress.html#{target_id}'>{rid}</a>"
            out.append(f"<tr><td class='id'>{cell}</td>"
                       f"<td class='st'><span class='status s-{st}'>{html.escape(STATUS_LABEL.get(st, st))}</span></td>"
                       f"<td>{html.escape(t)}</td></tr>")
        out.append("</table>")
        return "".join(out)


def id_key(rid):
    if "-NEW-" in rid:                               # a branch placeholder, e.g. ONE-NEW-3
        p, _, n = rid.rpartition("-")
        return (p, int(n) if n.isdigit() else 0)
    p, _, n = rid.partition("-")
    return (p, int(n) if n.isdigit() else 0)


def main(argv=None):
    here = os.path.dirname(os.path.abspath(__file__))
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--root", default=os.path.dirname(here))
    ap.add_argument("--out")
    ap.add_argument("--base-url", default=BASE_URL)
    ap.add_argument("--lean-dir", action="append")
    ap.add_argument("--heavy-log")
    ap.add_argument("--claim-dir")
    ap.add_argument("--only", nargs="+")
    ap.add_argument("--numbers")
    ap.add_argument("--placeholders")
    a = ap.parse_args(argv)
    root = os.path.abspath(a.root)
    if not os.path.isdir(os.path.join(root, "registry", "results")):
        ap.error(f"no registry/results under {root}; give --root")
    out = os.path.abspath(a.out or os.path.join(root, "site", "claims"))
    os.makedirs(out, exist_ok=True)

    C, reg = build_registry(root, a.lean_dir, a.heavy_log, a.claim_dir)
    numbers = load_numbers(a.numbers or os.path.join(root, "registry", "issue-numbers.json"))
    placeholders = load_placeholders(a.placeholders or os.path.join(root, "registry", "placeholder-ids.json"))
    version = _SC.site_version(root) if _SC is not None else "draft"
    P = Pages(C, reg, out, a.base_url, premise_tags(root), numbers, placeholders=placeholders, version=version)
    with open(os.path.join(out, "claims.css"), "w", encoding="utf-8") as f:
        f.write(_SC.site_css(font_prefix="../fonts/") if _SC is not None else CSS)

    only = {x.upper() for x in a.only} if a.only else None
    for r in latest_records(root, only):
        P.claim_page(r)
    for d in getattr(reg, "established", []) or []:
        if only is None or d["id"].upper() in only:
            P.established_page(d)
    if only is None:
        P.write_placeholder_stubs()
        P.index_page()
        for fn in os.listdir(out):   # a page no record makes any more goes
            if fn.endswith(".html") and fn not in P.written:
                os.remove(os.path.join(out, fn))

    s = P.stats
    print(f"pages: {s['pages']}  (in {out})")
    print(f"public-words pass: dropped {s['dropped_sentences']} sentences from {s['dropped_pages']} claim pages")
    print(f"Lean names: {s['lean names']}, not resolved to a line: {s['lean unresolved']}")
    print(f"runs cited: {s['runs']}, without a folder: {s['runs without folder']}")
    for rid, ref, why in P.unresolved[:40]:
        print(f"  lean  {rid}  {ref}  [{why}]")
    if len(P.unresolved) > 40:
        print(f"  ... {len(P.unresolved) - 40} more")
    miss = collections.Counter(str(n) for _, n in P.no_folder)
    if miss:
        print("  runs without a folder: " + ", ".join(f"{n} ({k}x)" if k > 1 else n for n, k in sorted(miss.items())))
    return 0


if __name__ == "__main__":
    sys.exit(main())
