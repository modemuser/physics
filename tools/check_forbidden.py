#!/usr/bin/env python3
"""Gate 5 & Section 6: Forbidden-word scan and no measured-value comparison in src/lean/Physics/.

What is scanned is what git would publish, never a folder skipped by its name:
  * with a `.git`: every tracked path plus every untracked path git does not ignore (`git ls-files -co
    --exclude-standard`), that is, what `git add .` would take;
  * without one: the tree, minus what `.gitignore` ignores, and `.gitignore` must exist and ignore `private/`,
    `tools/migrate/`, `.lake/` and `CLAUDE.local.md`.
It FAILS if any such path lies under `private/` or `tools/migrate/`, or is `CLAUDE.local.md` (they hold the owner's
wording, private file names and the pre-scrub originals).
The built web site, `site/` (ignored by git, published by GitHub Pages; tools/build_site.sh), is scanned too when it
exists: a page there is judged by its path inside the site (`site/note.html` as `note.html`). `one-map.html`'s
embedded data (gzip, base64) is decoded and scanned too.
Implements the explicit allow-list from REVIEW-1.md Point 2 & Addendum:
  1. Physics/math terms: "Thomas precession", "Thomas-Wigner", "Thomas-Fermi", "Thomas's rule",
     and bibliographic author names in spine/refs.json.
  2. Paper byline & licences: "Thomas Misera" in the four papers (note, letter, article, book: .tex and .html; questions),
     the spine (spine/_front.md, spine.html, paper/spine.tex), LICENSE, LICENSE-text and NOTICE.
  3. README AI-disclosure section: "Claude" and "Gemini" inside `## How this was made` of README.md.
  4. The private companion's root file name (`CLAUDE.local.md`) inside the CI guard that refuses to
     track it (`.github/workflows/ci.yml`, `tools/check.sh`).

What the lists are for (15 Dec): privacy and attribution, and the move from the old framing to the clean new one
(the site-only list adds the old map's words: tower, gates, NOR, rope, spine, and four banned phrases). A framing word
leaves its list once its rename is done everywhere and it collides with ordinary usage.

Exit 0 if clean, exit 1 if any hit is found.
"""
import base64
import collections
import fnmatch
import gzip
import hashlib
import html
import json
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BINARY_EXTS = {
    ".npz", ".npy", ".pdf", ".png", ".jpg", ".jpeg", ".gif", ".ico", ".woff", ".woff2",
    ".pyc", ".pyo", ".olean", ".ilean", ".trace", ".c", ".o", ".so", ".dylib", ".a", ".ds_store",
}

_CI_TOKENS = [
    # Privacy and attribution: the owner's name and addresses, private documents, AI tools (credited only in the one
    # thanks sentence and the README's disclosure).
    "the" + "one",
    "the-" + "one",
    "cla" + "ude",
    "gem" + "ini",
    r"strange\s+coils",
    r"deep\s+questions",
    "to" + "m",
    "tho" + "mas",
    "mis" + "era",
    "co-auth" + "ored",
    # The old framing (the move to the clean new one): the old run diary, the old name of the article. A word leaves
    # this list once the rename is done everywhere and the word collides with ordinary usage ("hook", the note's name
    # until 10 Dec, left on 15 Dec: an import hook is a hook).
    r"night\s*\d+",
    "core\\s+pa" + "per",   # the article's old name (until 10 Dec)
]
_CS_TOKENS = [
    r"The\s+" + "One",
]

FORB_CI_RE = re.compile(
    r"\b(?:" + "|".join(_CI_TOKENS) + r")\b"
    r"|night_?\d+"                       # also inside identifiers (bridge_night19): REVIEW-3 finding 12
    r"|assist" + r"ant\.ai"              # a mechanically scrubbed artifact host
    r"|(?<![\w~)\]])~/[\w.]"               # a home path (~/dev/...), not math such as K~/sqrt3
    r"|/Us" + r"ers/"
    r"|-Us" + r"ers-"
    r"|(?<![A-Za-z0-9_])[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.(?:org|com|net|edu|de|io|uk)\b",
    re.I,
)
FORB_CS_RE = re.compile(r"\b(?:" + "|".join(_CS_TOKENS) + r")\b")

# Allow-listed physics/math phrases (case-insensitive)
ALLOW_PHRASES_RE = re.compile(
    r"\bphysics@misera\.org\b|\bphysics \(at\) misera \(dot\) org\b|"   # the public contact address, on purpose
    r"\bphysics\.misera\.org\b|"                                          # the site's address (since 14 Dec), on purpose
    r"\bThomas\s+precession\b|\bThomas\s*(?:-|‐|‑|–|—|--|---|\\textendash\s*|&ndash;|&#8211;)\s*(?:Wigner|Fermi)\b"
    r"|\bThomas(?:'s|’s)\s+rule\b"
    r"|\bthomas(?:_|\\_)(?:\\allowbreak\{\})?precession\b"                # the test name test_target_H_165_thomas_precession
    ,
    re.I,
)
BYLINE_FILES = {
    "spine/_front.md", "spine.html", "paper/spine.tex",
    "paper/note.tex", "paper/letter.tex", "paper/article.tex", "paper/book.tex", "paper/questions.tex", "paper/answers.tex",
    "note.html", "letter.html", "article.html", "article-illustrated.html", "book.html", "questions.html", "answers.html",
    "index.html",   # the site's front page: a copy of note.html (tools/build_site.sh)
    "LICENSE", "LICENSE-text", "NOTICE",
    "HOW-IT-WAS-MADE.md", "how-it-was-made.html",   # the story of how it was made, signed
}
# Files that may carry the one thanks sentence of the papers (exactly THANKS_SENTENCE_RE)
THANKS_FILES = {
    "paper/note.tex", "paper/letter.tex", "paper/article.tex", "paper/book.tex", "paper/book/front.tex",
    "note.html", "letter.html", "article.html", "article-illustrated.html", "book.html", "index.html",
    "book/the-start.html",   # the book's front matter as its own page of the split book (site/book/)
    "paper/questions.tex", "paper/answers.tex", "questions.html", "answers.html",
    "spine/_front.md", "spine.html", "paper/spine.tex",
}
# Must be ignored (and never tracked): the companion, the migration program, the local entry point, the build
MUST_IGNORE = ("private/", "tools/migrate/", ".lake/", "CLAUDE.local.md")
PRIVATE_PREFIXES = ("private/", "tools/migrate/")
PRIVATE_FILES = ("CLAUDE.local.md",)
SITE = "site"   # the built web site: not tracked, published by GitHub Pages
SELF = ("tools/static_check.py", "tools/check_forbidden.py", ".gitignore")
BYLINE_RE = re.compile(r"\bThomas\s+Misera\b")
THANKS_SENTENCE_RE = re.compile(
    r"We\s+thank\s+Claude\s+and\s+Gemini\s+for\s+their\s+help\s+with\s+the\s+mathematics,\s+the\s+code\s+and\s+the\s+(?:text|wording)\."
)

# Gate 5: measured-value comparison markers inside Physics/ Lean code
MEASURED_RE = re.compile(r"\b(?:CODATA|PDG|GeV|MeV|keV|eV_measured|sin2thetaW_exp)\b")

# Site-only scan: generated site pages under site/ must not carry old-map words or the four banned phrases.
# Papers (edited by hand in paper/ elsewhere), README, and crystal/crystal-old stay skipped here; claims/ is scanned.
SITE_FORB_CI_RE = re.compile(
    r"\b(?:tower|gates?|a\s+reading,\s*not\s+proven|not\s+shown|looks\s+like|not\s+derived)\b",
    re.I,
)
SITE_FORB_CS_RE = re.compile(r"\bNOR\b")
# Published names that hold the word "gates" (quantum-computing gate sets of other authors, cited by name), not the old
# framing: Parzanchevski and Sarnak's golden gates, and Kliuchnikov, Maslov and Mosca's Clifford and T gates.
SITE_GATES_ALLOWED_RE = re.compile(
    r"\bgolden(?:</span>)?(?:\s+|-|‐)(?:<span>)?gates\b|lifford\s+and\s+(?:<span>)?T(?:</span>)?\s+gates\b", re.I)
SITE_ROPE_RE = re.compile(r"\b(?:ropes?|spines?)\b", re.I)   # internal words: only the map and its history (one-map.html) may say them
# Site-only public-word scan (Batch 22, step 000): internal state/shape words must not appear in generated public HTML.
SITE_PUBLIC_STATE_RE = re.compile(
    r"\bhollow\b"
    r"|\bdiamonds?\b"
    r"|\bproven\s+(?:whole\s+)?in\s+Lean\b(?!\s*4\b)"
    r"|\bfilled\b(?!\s+(?:ball|balls|shell|shells|subshell|subshells|orbital|orbitals|band|bands|a\s+place)\b)"
    r"|(?:hollow|filled|rounded|small|empty|open|green)\s+squares?|\bsquares?\s+in\s+the\s+state"
    r"|\bestablished\s+(?:results?|targets?|observations?|diamonds?)\b"
    r"|\bestablished\s+(?:hollow|filled|open|reached|broken|different|evaded|undecided|in\s+part)\b"
    r"|\bthe\s+established\b",
    re.I,
)
SITE_SHEET_ESTABLISHED_RE = re.compile(r"<span\s+class=['\"]src['\"]>established</span>", re.I)


def _site_visible_text(srel: str, raw: str) -> str:
    """Extract visible HTML text (plus quoted UI strings in one-map.html's script) for public-word checking."""
    txt = re.sub(r"<style\b[^>]*>.*?</style>", " ", raw, flags=re.S | re.I)
    txt = re.sub(r"<script\b[^>]*>.*?</script>", " ", txt, flags=re.S | re.I)
    txt = re.sub(r"<!--.*?-->", " ", txt, flags=re.S)
    txt = re.sub(r"</(?:span|td|th|dt|dd|div|p|li|h[1-6]|a)\s*>", " | ", txt, flags=re.I)
    txt = re.sub(r"<[^>]+>", " ", txt)
    txt = html.unescape(txt)
    if srel in ("one-map.html", "progress.html"):
        # progress.html draws its legend and sidebar labels from UI strings inside its <script>.
        for m in re.finditer(r"'([^'\\\n]*(?:\\.[^'\\\n]*)*)'", raw):
            lit = m.group(1)
            if " " in lit or ":" in lit or "diamond" in lit.lower():
                lit = re.sub(r"\bdm-[a-z_]+\b", " ", lit)
                txt += " " + lit
    txt = re.sub(r"\bHOLLOW-DIAMONDS\.md\b", " ", txt)
    return " ".join(txt.split())
SITE_ARCHIVE_FILES = {
    "note.html", "letter.html", "article.html", "article-illustrated.html",
    "book.html", "questions.html", "answers.html", "how-it-was-made.html", "README.md",
    "proofs.html", "proofs-old.html",
}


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


def mask_allowlisted(rel, txt):
    rel = site_key(rel)
    # 0. Anchors that pandoc makes from a heading's English words ("the one rule as a process"): words, not names
    if rel.endswith(".html"):
        txt = re.sub(r'(?:\bid="|href="#)[a-z0-9-]+"', lambda m: " " * len(m.group(0)), txt)
    if rel == "registry/urls.json":
        txt = re.sub(r'\.html#[a-z0-9-]+"', lambda m: " " * len(m.group(0)), txt)
    if rel == "book/anchors.json":   # the split book's anchor index: the same pandoc anchors, as keys
        txt = re.sub(r'"[a-z0-9.-]+":"book/', lambda m: " " * len(m.group(0)), txt)
    # 1. Physics/math phrases allowed anywhere
    txt = ALLOW_PHRASES_RE.sub(lambda m: " " * len(m.group(0)), txt)
    # 2. Bibliographic authors in spine/refs.json and rendered bibliographies
    if rel in ("spine/refs.json", "spine.html", "paper/spine.tex") or rel.startswith(("site/", "book/")) or rel in ("note.html", "letter.html", "article.html", "book.html"):
        txt = re.sub(r"\bL\.\s*H\.\s*Thomas\b|\bR\.\s*Thomas\b|\bThomas\s+Lorenz\b", " ", txt)
    if rel == "spine/refs.json":
        txt = re.sub(r"\bThomas\b", " ", txt)
    # 2b. The one bibliography: cited authors' names (author fields) and German titles ("{A}tom")
    if rel == "paper/refs.bib":
        txt = re.sub(r"(?mi)^\s*author\s*=.*$", lambda m: " " * len(m.group(0)), txt)
        txt = re.sub(r"\{A\}tom\b", lambda m: " " * len(m.group(0)), txt)
    # 2c. The citation file names the author as CFF wants it
    if rel == "CITATION.cff":
        txt = re.sub(r"(?m)^\s*-?\s*(?:family|given)-names:\s*(?:Misera|Thomas)\s*$", lambda m: " " * len(m.group(0)), txt)
    # 3. Paper byline and licences
    if rel in BYLINE_FILES:
        txt = BYLINE_RE.sub(lambda m: " " * len(m.group(0)), txt)
    # 3b. The gate that refuses to track the private companion names its files (since 9 Dec)
    if rel in (".github/workflows/ci.yml", "tools/check.sh", "tools/hooks/pre-push", "tools/install_hooks.sh"):
        txt = re.sub(r"\bCLA" + r"UDE\.local\.md\b", lambda m: " " * len(m.group(0)), txt)
    # 4. The exact thanks sentence in the papers (THANKS_FILES); the two names anywhere in "## How this was made" of README.md
    if rel in THANKS_FILES:
        txt = THANKS_SENTENCE_RE.sub(lambda m: " " * len(m.group(0)), txt)
    elif rel in ("HOW-IT-WAS-MADE.md", "site/HOW-IT-WAS-MADE.md", "how-it-was-made.html", "site/how-it-was-made.html"):
        txt = re.sub(r"\b(?:Cla" + r"ude|Gem" + r"ini)\b", lambda mm: " " * len(mm.group(0)), txt)   # the whole page is the story
    elif rel in ("README.md", "site/README.md"):   # the site carries a copy
        m = re.search(r"(?ms)^## How this was made\b.*?(?=^## |\Z)", txt)
        if m:
            sec_masked = re.sub(r"\b(?:Cla" + r"ude|Gem" + r"ini)\b", lambda mm: " " * len(mm.group(0)), m.group(0))   # the two names, in this section only
            txt = txt[:m.start()] + sec_masked + txt[m.end():]
    return txt


def read_gitignore():
    p = os.path.join(ROOT, ".gitignore")
    if not os.path.isfile(p):
        return None
    pats = []
    for line in open(p, encoding="utf-8"):
        s = line.strip()
        if s and not s.startswith("#") and not s.startswith("!"):
            pats.append(s)
    return pats


def ignored(rel, pats):
    """A small .gitignore matcher (enough for the repository's own file: `dir/`, `*.ext`, `path`, `dir/*.ext`)."""
    parts = rel.split("/")
    for pat in pats:
        anchored = pat.startswith("/") or "/" in pat.rstrip("/")
        p = pat.strip("/")
        if pat.endswith("/"):
            if anchored:
                if rel.startswith(p + "/"):
                    return True
            elif p in parts[:-1]:
                return True
        elif anchored:
            if fnmatch.fnmatch(rel, p) or rel.startswith(p + "/"):
                return True
        elif any(fnmatch.fnmatch(x, p) for x in parts):
            return True
    return False


def candidate_files():
    """(paths git would publish, problems with the private paths)."""
    problems = []
    if os.path.exists(os.path.join(ROOT, ".git")):       # a folder, or a worktree's .git file
        out = subprocess.run(["git", "-C", ROOT, "ls-files", "-co", "--exclude-standard", "-z"],
                             capture_output=True, check=True).stdout
        rels = sorted({x.decode() for x in out.split(b"\0") if x})
        rels = [r for r in rels if os.path.isfile(os.path.join(ROOT, r))]
    else:
        pats = read_gitignore()
        if pats is None:
            return [], ["no .gitignore: restore it (git checkout -- .gitignore) first"]
        for need in MUST_IGNORE:
            if not ignored(need.rstrip("/") + ("/x" if need.endswith("/") else ""), pats):
                problems.append(f".gitignore does not ignore {need}")
        rels = []
        for rdir, dirs, fns in os.walk(ROOT):
            rd = os.path.relpath(rdir, ROOT)
            rd = "" if rd == "." else rd + "/"
            dirs[:] = sorted(d for d in dirs if d != ".git" and not ignored(rd + d + "/x", pats))
            for fn in sorted(fns):
                if not ignored(rd + fn, pats):
                    rels.append(rd + fn)
    for r in rels:
        if r.startswith(PRIVATE_PREFIXES) or r in PRIVATE_FILES:
            problems.append(f"private path would be published: {r}")
    return rels, problems


def site_files():
    """The files of the built site (site/, ignored by git but published by GitHub Pages), as paths from the root."""
    out = []
    base = os.path.join(ROOT, SITE)
    for rdir, dirs, fns in os.walk(base):
        dirs.sort()
        for fn in sorted(fns):
            out.append(os.path.relpath(os.path.join(rdir, fn), ROOT).replace(os.sep, "/"))
    return out


def site_key(rel):
    """A page of the built site is judged by its path inside the site: site/note.html as note.html."""
    return rel[len(SITE) + 1:] if rel.startswith(SITE + "/") else rel


def one_map_split(raw):
    """Return (raw without gzip+base64 payload, decoded JSON) for one-map.html."""
    for m in re.finditer(r"[A-Za-z0-9+/=]{4000,}", raw):
        try:
            decoded = gzip.decompress(base64.b64decode(m.group(0))).decode("utf-8", errors="replace")
            return raw[:m.start()] + raw[m.end():], decoded
        except Exception:
            continue
    return raw, ""


def one_map_data(raw):
    """The JSON embedded in one-map.html (gzip, base64), decoded, so the scan reads it."""
    return one_map_split(raw)[1]


# A cache of files found clean, kept outside the repository (never published): the key is the file's content hash
# together with the hash of this script, so a changed file, or a changed rule, is always scanned again. A file with a
# hit is never cached. --no-cache scans everything (15 Dec: the full scan took 95 s at every wrap-up; with the cache
# only what changed is read through the rules).
_RULES = hashlib.blake2b(open(os.path.abspath(__file__), "rb").read(), digest_size=8).hexdigest()
_CACHE_FILE = os.path.join(os.environ.get("XDG_CACHE_HOME", os.path.expanduser("~/.cache")), "check_forbidden",
                           hashlib.blake2b(os.path.abspath(__file__).encode(), digest_size=8).hexdigest() + ".json")
USE_CACHE = "--no-cache" not in sys.argv


def _load_cache():
    if not USE_CACHE:
        return set()
    try:
        d = json.load(open(_CACHE_FILE))
        return set(d["clean"]) if d.get("rules") == _RULES else set()
    except (OSError, ValueError, KeyError):
        return set()


def _save_cache(clean):
    if not USE_CACHE:
        return
    try:
        os.makedirs(os.path.dirname(_CACHE_FILE), exist_ok=True)
        json.dump({"rules": _RULES, "clean": sorted(clean)}, open(_CACHE_FILE, "w"))
    except OSError:
        pass


def _key(scope, rel, data):
    return scope + ":" + rel + ":" + hashlib.blake2b(data, digest_size=12).hexdigest()


def main():
    hits = []
    measured_hits = []
    scanned = 0
    fresh = 0
    was_clean = _load_cache()
    now_clean = set()

    rels, problems = candidate_files()
    have = set(rels)
    rels = rels + [r for r in site_files() if r not in have]
    for rel in rels:
        fn = os.path.basename(rel)
        ext = os.path.splitext(fn)[1].lower()
        if ext in BINARY_EXTS or fn == ".DS_Store" or rel in SELF or "/__pycache__/" in "/" + rel:
            continue
        fp = os.path.join(ROOT, rel)
        scanned += 1
        data = open(fp, "rb").read()
        key = _key("repo", rel, data)
        if key in was_clean:
            now_clean.add(key)
            continue
        fresh += 1
        raw = data.decode("utf-8", errors="replace")
        if site_key(rel) in ("one-map.html", "progress.html"):
            shell, decoded = one_map_split(raw)
            raw = shell + "\n" + decoded
        n_before = len(hits) + len(measured_hits)
        if FORB_CI_RE.search(raw) or FORB_CS_RE.search(raw):        # the masks only matter where a word is there
            txt = mask_allowlisted(rel, raw)
            for m in FORB_CI_RE.finditer(txt):
                hits.append((rel, m.group(0)))
            for m in FORB_CS_RE.finditer(txt):
                hits.append((rel, m.group(0)))
        if rel.startswith("src/lean/Physics/") and ext == ".lean":
            code = strip_lean_comments(raw)
            for m in MEASURED_RE.finditer(code):
                measured_hits.append((rel, m.group(0)))
        if len(hits) + len(measured_hits) == n_before:
            now_clean.add(key)

    site_hits = []
    site_scanned = 0
    site_skipped_hits = collections.Counter()
    for rel in site_files():
        fn = os.path.basename(rel)
        ext = os.path.splitext(fn)[1].lower()
        if ext in BINARY_EXTS or fn == ".DS_Store":
            continue
        srel = site_key(rel)
        fp = os.path.join(ROOT, rel)
        if srel in SITE_ARCHIVE_FILES:
            # skipped, but counted and named, so what the exemption hides stays in plain sight
            raw = open(fp, encoding="utf-8", errors="replace").read()
            n = len(SITE_FORB_CI_RE.findall(raw)) + len(SITE_FORB_CS_RE.findall(raw))
            if n:
                site_skipped_hits[srel] += n
            continue
        site_scanned += 1
        data = open(fp, "rb").read()
        key = _key("site", rel, data)
        if key in was_clean:
            now_clean.add(key)
            continue
        fresh += 1
        raw = data.decode("utf-8", errors="replace")
        if srel in ("one-map.html", "progress.html"):
            raw, _ = one_map_split(raw)
        n_before = len(site_hits)
        raw = SITE_GATES_ALLOWED_RE.sub(lambda m: " " * len(m.group(0)), raw)
        for m in SITE_FORB_CI_RE.finditer(raw):
            site_hits.append((rel, m.group(0)))
        for m in SITE_FORB_CS_RE.finditer(raw):
            site_hits.append((rel, m.group(0)))
        if srel not in ("one-map.html", "progress.html"):
            for m in SITE_ROPE_RE.finditer(raw):
                site_hits.append((rel, m.group(0)))
        if ext in (".html", ".htm"):
            if SITE_SHEET_ESTABLISHED_RE.search(raw):
                site_hits.append((rel, "src:established"))
            vis = _site_visible_text(srel, raw)
            for m in SITE_PUBLIC_STATE_RE.finditer(vis):
                site_hits.append((rel, m.group(0)))
        if len(site_hits) == n_before:
            now_clean.add(key)

    print(f"Forbidden-word scan: {scanned} files scanned, {len(hits)} forbidden hits, {len(measured_hits)} measured-value hits in src/lean/Physics/, "
          f"{len(problems)} private-path problems")
    print(f"Site-only scan: {site_scanned} generated site files scanned, {len(site_hits)} banned hits")
    print(f"  ({fresh} files read through the rules, the rest unchanged since a clean scan"
          + ("; --no-cache: all read)" if not USE_CACHE else ")"))
    _save_cache(now_clean)
    if site_skipped_hits:
        print("  WARNING site files exempted from the site-only scan still hold banned words (not failing): "
              + ", ".join(f"{k} {v}" for k, v in site_skipped_hits.most_common()))
        for k, v in site_skipped_hits.most_common():
            print(f"    SKIPPED {k}: {v}")
    for p in problems[:20]:
        print(f"  PRIVATE {p}")
    by_file = {}
    for rel, tok in hits:
        by_file.setdefault(rel, set()).add(tok)
    for rel, toks in sorted(by_file.items())[:35]:
        print(f"  FORBIDDEN {rel}: {sorted(toks)[:6]}")
    if len(by_file) > 35:
        print(f"  ... and {len(by_file) - 35} more files")
    site_by_file = {}
    for rel, tok in site_hits:
        site_by_file.setdefault(rel, set()).add(tok)
    for rel, toks in sorted(site_by_file.items())[:35]:
        print(f"  SITE_FORBIDDEN {rel}: {sorted(toks)[:6]}")
    for rel, tok in measured_hits[:20]:
        print(f"  MEASURED {rel}: {tok!r}")
    sys.exit(1 if (hits or site_hits or measured_hits or problems) else 0)


if __name__ == "__main__":
    main()
