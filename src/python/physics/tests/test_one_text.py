"""All text comes from LaTeX only (procedure, rule 16, 15 Dec).

The title, the subtitle and the abstract are written once, in paper/title.tex and paper/abstract.tex; the four levels
(note, letter, article, book) \\input them, and the site, the tools and the package read them. Nobody holds a copy: a
wording decision is made by editing the .tex, nowhere else. Side words (menu labels, captions, tooltips, legend texts,
a page's one-line purpose, button texts) live once in paper/site-words.tex, short, with no typed numbers and no
retelling of the papers.

    test_title_file_defines_title_and_subtitle      paper/title.tex defines \\worktitle and \\worksubtitle
    test_every_level_takes_its_title_from_it        each level \\input{title} and sets \\title from the two macros
    test_no_copy_of_the_abstract_outside_latex      the abstract's sentences appear in no source outside paper/
    test_no_copy_of_the_title_outside_latex         the site and tools read paper/title.tex, no typed copy outside paper/
    test_site_words_file_exists_and_parses          paper/site-words.tex parses as \\sideword{key}{text}; unknown placeholder fails
    test_side_words_are_short                       each \\sideword entry has at most 25 words
    test_side_words_have_no_typed_numbers           no digit outside {placeholder} tokens in paper/site-words.tex
    test_side_words_do_not_retell_papers            no 6+ consecutive word overlap with any sentence in paper/*.tex
    test_no_free_prose_in_site_templates_and_builders  no free prose (>= 3 words) in site templates, tools/build_*.py, or holodeck/
    test_the_tick_is_lowercase_w_in_the_package     the package's strings and comments write the tick w, never W (15 Dec)
"""
from __future__ import annotations

import ast
import importlib.util
import re
import sys
from html.parser import HTMLParser
from pathlib import Path

from physics.tests.targets import expected_failure, run_module

ROOT = Path(__file__).resolve().parents[4]          # the repository (this file is src/python/physics/tests/)
PAPER = ROOT / "paper"
SITE_WORDS_PATH = PAPER / "site-words.tex"
LEVELS = ("note", "letter", "article", "book")
# Sources that may never hold a copy of the text (generated output such as site/ and docs/MAP*.md is not a source).
SOURCE_DIRS = ("tools", "scripts", "holodeck", "src")
SOURCE_FILES = ("README.md", "METHOD.md", "CONTRIBUTING.md", "AGENTS.md")
SUFFIXES = {".py", ".html", ".js", ".css", ".md", ".json", ".txt", ".tex"}

_ACCENTS = {r'\"o': "ö", r'\"a': "ä", r'\"u': "ü", r"\'e": "é"}

# Short, commented allow-list for non-prose strings of 3+ alphabetic words in site templates/builders:
# CSS declarations, ARIA/HTML attributes, code/file labels, and labels read from the physics package.
PROSE_ALLOWLIST: tuple[str, ...] = (
    # Package / dataset labels produced by physics.* (not site prose)
    "within error",
    "not yet",
    "gauge and Higgs bosons",
    "Base LCDM",
    "Hydrogen levels",
    "Binding energy",
    "Ground-state J-pi",
    "review tables",
    "standard physics",
    "atomic and nuclear",
    "SI defining",
    # HTML / CSS / SVG / Font / MathJax / UI structural tokens
    "Latin Modern Roman",
    "Latin Modern Roman Caps",
    "Latin Modern Mono",
    "Times New Roman",
    "Helvetica Neue",
    "Apple Color Emoji",
    "End Cloudflare Web Analytics",
    "Cloudflare Web Analytics",
    "sans serif",
    "prefers color scheme",
    "cubic bezier",
    "text align",
    "font family",
    "font size",
    "line height",
    "view box",
    "aria expanded",
    "aria pressed",
    "aria label",
    "aria hidden",
    "aria current",
    "data theme",
    "Content Type",
    "UTF-8",
    # Registry forbidden-word normalization ("lines of work" / "line of work")
    "lines of work",
    "line of work",
    # Classifier keywords & code tokens
    "speed of light",
    "fine-structure constant",
    "devdot",
    "def test_",
    "class='hd-canvas'",
    # Retired / legacy map & crystal templates (outside site-words refactor scope)
    "the framework: the Lean crystal",
    "the framework: the map through time",
    "the framework: the climb",
    "the framework: the map by the spine",
    "The one map",
    "a day a second",
    "Unpacking the map",
    "the day before",
)

# Variable names in Python builders whose multiline strings hold CSS, SVG, or BibTeX/CSL templates (not prose)
_IGNORED_ASSIGN_NAMES = {
    "SITE_CSS_BODY",
    "SITE_NAV_CSS",
    "SITE_CSS",
    "MATHJAX_HEAD",
    "ANALYTICS_HEAD",
    "GH_ICON_SVG",
    "PDF_ICON_SVG",
    "CSL",
    "ICSS",
    "NIST_FRAME_CSS",
    "ANCHOR_ALIASES",
    "METHOD_CHECK_LINKS",
    "METHOD_CODE_LINKS",
    "TESTS",
    "DEFAULT_HOLODECK_CAPTURES",
    "BATCH12_HOLODECK_CAPTURES",
    "BATCH13_CAPTURES",
    "BATCH14_CAPTURES",
    "BATCH15_CAPTURES",
    "BATCH16_CAPTURES",
    "BATCH17_CAPTURES",
    "BATCH14_ACTIONS",
    "BATCH15_ACTIONS",
    "BATCH16_ACTIONS",
    "BATCH17_ACTIONS",
    "CODATA_INPUT_DESCRIPTIONS",
    "ROW_SLUG",
    "SI_DEFINING_NAMES",
}
_JS_ASSIGN_NAMES = {
    "_SHARED_CELL_JS",
}


def _plain(tex: str) -> str:
    for k, v in _ACCENTS.items():
        tex = tex.replace(k, v)
    return re.sub(r"\s+", " ", tex).strip()


def _macro(name: str) -> str:
    raw = (PAPER / "title.tex").read_text(encoding="utf-8")
    m = re.search(r"\\newcommand\{\\" + name + r"\}\{(.*?)\}\s*$", raw, re.M)
    assert m, f"paper/title.tex defines no \\{name}"
    return _plain(m.group(1))


def _sources():
    for d in SOURCE_DIRS:
        for p in (ROOT / d).rglob("*"):
            if p.is_file() and p.suffix in SUFFIXES and "__pycache__" not in p.parts:
                yield p
    for f in SOURCE_FILES:
        if (ROOT / f).is_file():
            yield ROOT / f


def _holders(text: str) -> list[str]:
    me = Path(__file__).resolve()
    out = []
    for p in _sources():
        # the README's front block is written from the sources by tools/readme_front.py and held by its own test
        if p.resolve() == me or p.name == "README.md" and p.parent == ROOT:
            continue
        try:
            body = re.sub(r"\s+", " ", p.read_text(encoding="utf-8", errors="ignore"))
        except OSError:
            continue
        if text in body:
            out.append(str(p.relative_to(ROOT)))
    return out


def test_title_file_defines_title_and_subtitle() -> None:
    assert (PAPER / "title.tex").is_file(), "paper/title.tex is missing"
    assert _macro("worktitle") and _macro("worksubtitle")


def test_every_level_takes_its_title_from_it() -> None:
    title, subtitle = _macro("worktitle"), _macro("worksubtitle")
    for lv in LEVELS:
        raw = (PAPER / f"{lv}.tex").read_text(encoding="utf-8")
        assert re.search(r"^\\input\{title\}", raw, re.M), f"{lv}.tex does not \\input{{title}}"
        m = re.search(r"^\\title\{(.*)\}\s*$", raw, re.M)
        assert m and "\\worktitle" in m.group(1) and "\\worksubtitle" in m.group(1), f"{lv}.tex: \\title not from the macros"
        assert title not in _plain(m.group(1)) and subtitle not in _plain(m.group(1)), f"{lv}.tex: a typed copy"


def test_no_copy_of_the_abstract_outside_latex() -> None:
    raw = (PAPER / "abstract.tex").read_text(encoding="utf-8")
    text = "\n".join(l for l in raw.splitlines() if not l.lstrip().startswith("%"))
    sentences = [s.strip() for s in re.split(r"(?<=\.)\s+", _plain(text)) if len(s.strip()) > 40 and "$" not in s]
    assert sentences, "no sentence found in the abstract"
    held = {s[:60]: _holders(s) for s in sentences}
    bad = {k: v for k, v in held.items() if v}
    assert not bad, f"copies of the abstract outside paper/: {bad}"


def test_no_copy_of_the_title_outside_latex() -> None:
    for name in ("worktitle", "worksubtitle"):
        held = _holders(_macro(name))
        assert not held, f"\\{name} copied in {held}"


def _load_site_words_mod():
    p = ROOT / "tools" / "site_words.py"
    assert p.is_file(), "tools/site_words.py is missing"
    spec = importlib.util.spec_from_file_location("site_words", str(p))
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _parse_site_words_tex() -> dict[str, str]:
    assert SITE_WORDS_PATH.is_file(), "paper/site-words.tex is missing"
    raw = SITE_WORDS_PATH.read_text(encoding="utf-8")
    entries: dict[str, str] = {}
    for lineno, line in enumerate(raw.splitlines(), 1):
        s = line.strip()
        if not s or s.startswith("%"):
            continue
        assert s.startswith(r"\sideword{"), f"paper/site-words.tex:{lineno}: expected \\sideword{{key}}{{text}}, got {s!r}"
        k_end = s.find("}", len(r"\sideword{"))
        assert k_end > len(r"\sideword{"), f"paper/site-words.tex:{lineno}: missing key closing brace"
        key = s[len(r"\sideword{"):k_end].strip()
        assert key, f"paper/site-words.tex:{lineno}: empty key"
        assert key not in entries, f"paper/site-words.tex:{lineno}: duplicate key {key!r}"
        rest = s[k_end + 1:].lstrip()
        assert rest.startswith("{"), f"paper/site-words.tex:{lineno}: missing value opening brace"
        depth = 0
        val_end = -1
        i = 0
        while i < len(rest):
            ch = rest[i]
            if ch == "\\" and i + 1 < len(rest):
                i += 2
                continue
            if ch == "{":
                depth += 1
            elif ch == "}":
                depth -= 1
                if depth == 0:
                    val_end = i
                    break
            i += 1
        assert val_end > 0 and rest[val_end + 1:].strip() == "", (
            f"paper/site-words.tex:{lineno}: unbalanced braces or trailing text in {key!r}"
        )
        val = rest[1:val_end].strip()
        assert val, f"paper/site-words.tex:{lineno}: empty value for {key!r}"
        entries[key] = val
    assert entries, "paper/site-words.tex defines no entries"
    return entries


def test_site_words_file_exists_and_parses() -> None:
    entries = _parse_site_words_tex()
    mod = _load_site_words_mod()
    loaded = mod.load_raw()
    assert loaded == entries, "tools/site_words.py parse differs from paper/site-words.tex"
    try:
        mod.render_template("missing {does.not.exist}", {})
    except KeyError:
        pass
    else:
        raise AssertionError("tools/site_words.render_template did not fail on unknown placeholder")


def test_side_words_are_short() -> None:
    entries = _parse_site_words_tex()
    too_long = {k: len(v.split()) for k, v in entries.items() if len(v.split()) > 25}
    assert not too_long, f"side-word entries exceed 25 words: {too_long}"


def test_side_words_have_no_typed_numbers() -> None:
    entries = _parse_site_words_tex()
    bad: dict[str, str] = {}
    for k, v in entries.items():
        stripped = re.sub(r"\{[^{}]+\}", " ", v)
        if re.search(r"\d", stripped):
            bad[k] = v
    assert not bad, f"side-word entries contain typed digits outside placeholders: {bad}"


def _clean_latex_for_overlap(tex: str) -> str:
    lines = [ln for ln in tex.splitlines() if not ln.lstrip().startswith("%")]
    text = "\n".join(lines)
    text = _plain(text)
    text = re.sub(r"\$\$.*?\$\$", " ", text, flags=re.S)
    text = re.sub(r"\\\[.*?\\\]", " ", text, flags=re.S)
    text = re.sub(r"\$[^$\n]+\$", " ", text)
    text = re.sub(r"\\(?:cite|ref|label|mk|eqref|url|href)\{[^{}]*\}", " ", text)
    text = re.sub(r"\\[a-zA-Z]+\*?", " ", text)
    text = re.sub(r"[{}\[\]~]", " ", text)
    return text


def _word_tokens(text: str) -> list[str]:
    return re.findall(r"[a-zA-ZäöüéÄÖÜÉ0-9]+(?:'[a-zA-Z]+)?", text.lower())


def test_side_words_do_not_retell_papers() -> None:
    entries = _parse_site_words_tex()
    paper_ngrams: dict[tuple[str, ...], str] = {}
    for p in sorted(PAPER.rglob("*.tex")):
        rel = p.relative_to(PAPER).as_posix()
        if rel == "site-words.tex" or rel.startswith("sheets/"):
            continue
        cleaned = _clean_latex_for_overlap(p.read_text(encoding="utf-8"))
        for sent in re.split(r"(?<=[.!?])\s+|\n{2,}", cleaned):
            toks = _word_tokens(sent)
            if len(toks) < 6:
                continue
            for i in range(len(toks) - 5):
                ng = tuple(toks[i:i + 6])
                paper_ngrams.setdefault(ng, rel)

    overlaps: list[str] = []
    for k, v in entries.items():
        v_clean = re.sub(r"\{[^{}]+\}", " ", v)
        v_clean = re.sub(r"\$[^$]+\$", " ", v_clean)
        toks = _word_tokens(v_clean)
        for i in range(len(toks) - 5):
            ng = tuple(toks[i:i + 6])
            if ng in paper_ngrams:
                overlaps.append(f"{k}: {' '.join(ng)!r} (in paper/{paper_ngrams[ng]})")
                break
    assert not overlaps, "read this from the .tex instead: " + "; ".join(overlaps[:10])


def _is_prose_chunk(txt: str) -> bool:
    s = " ".join(txt.split())
    if not s or " " not in s:
        return False
    # Markup is not prose: a tag with its attributes (even one cut off before its '>') leaves no words behind;
    # '<p>Hello world</p>' still leaves 'Hello world'
    if s.startswith("<") and " " not in " ".join(re.sub(r"</?[A-Za-z][^<>]*>?", " ", s).split()):
        return False
    # Skip LaTeX math environments & inline formulas (formulas are math, not site prose)
    s = re.sub(r"\\\[.*?\\\]", " ", s, flags=re.S)
    s = re.sub(r"\$\$.*?\$\$", " ", s, flags=re.S)
    s = re.sub(r"\$[^$\n]+\$", " ", s)
    # Skip CSS selectors, media queries, inline IIFE snippets, and kebab-case CSS class lists
    if s.startswith((".", "#", "(min-width:", "(max-width:", "(prefers-color-scheme:", "(function(){", "details.")):
        return False
    if ">" in s and all(re.fullmatch(r"[a-z0-9_.*#>-]+", p.strip()) for p in s.split() if p.strip() != ">"):
        return False
    if re.fullmatch(r"[a-z0-6]+(?:\s*,\s*[a-z0-6]+)+", s):
        return False
    if re.fullmatch(r"(?:[a-z]+(?:-[a-z0-9]+)*\s*)+", s) and any("-" in tok for tok in s.split()):
        return False
    low_s = s.lower()
    for allowed in PROSE_ALLOWLIST:
        idx = low_s.find(allowed.lower())
        while idx != -1:
            s = s[:idx] + " " + s[idx + len(allowed):]
            low_s = s.lower()
            idx = low_s.find(allowed.lower())
    # Strip URLs, code paths, format tokens, JS/HTML syntax fragments
    s = re.sub(r"https?://\S+", " ", s)
    s = re.sub(r"\{[^{}]*\}", " ", s)
    s = re.sub(r"\\(?:n|t|u[0-9a-fA-F]{4})", " ", s)
    s = re.sub(r"\b[a-z]+(?:_[a-z0-9]+)+\b", " ", s)
    s = re.sub(r"\b[A-Za-z0-9_.-]+\.(?:html|json|py|tex|pdf|svg|css|js|md|csv)\b", " ", s)
    s = re.sub(r"\b[A-Z_]{2,}\b", " ", s)
    s = " ".join(s.split())
    if " " not in s:
        return False
    words = re.findall(r"[A-Za-z]{2,}", s)
    # Require >= 3 words and at least one lower-case word
    if len(words) < 3:
        return False
    return any(w.islower() and len(w) >= 2 for w in words)


def _strip_html_for_prose(fragment: str) -> list[str]:
    frag = re.sub(r"<(script|style)\b[^>]*>.*?</\1>", " ", fragment, flags=re.S | re.I)
    frag = re.sub(r"<!--.*?-->", " ", frag, flags=re.S)
    # Extract alt/title/aria-label/placeholder attribute text as well as text nodes
    attr_texts = re.findall(r"""\b(?:title|aria-label|placeholder)\s*=\s*(['"])(.*?)\1""", frag, flags=re.I)
    frag_no_tags = re.sub(r"<[^>]+>", "\n", frag)
    parts = [p.strip() for p in frag_no_tags.splitlines() if p.strip()]
    for _, aval in attr_texts:
        if aval.strip():
            parts.append(aval.strip())
    return parts


def _scan_inline_scripts(text: str, rel_path: Path, base_line: int) -> list[str]:
    hits: list[str] = []
    for m in re.finditer(r"<script\b[^>]*>(.*?)</script>", text, flags=re.S | re.I):
        body = m.group(1)
        for off, line in enumerate(body.splitlines()):
            s = line.strip()
            if s.startswith("//") or s.startswith("/*"):
                continue
            for qm in re.finditer(r"""(['"])((?:\\.|(?!\1).)*)\1""", line):
                val = qm.group(2)
                if any(x in val for x in ("px ", "sans-serif", "monospace", "serif", "http", "data-", "aria-", "viewBox", "SELECT", "localStorage")):
                    continue
                if re.match(r"^[.#]?[a-z0-9_-]+(?:\s+[.#]?[a-z0-9_-]+)*$", val):
                    continue
                for chunk in _strip_html_for_prose(val):
                    if _is_prose_chunk(chunk):
                        hits.append(f"{rel_path}:{base_line + off}: {chunk[:80]!r}")
    return hits


def _scan_python_builder(path: Path) -> list[str]:
    src = path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(path))
    rel_path = path.relative_to(ROOT)
    ignored_ids: set[int] = set()
    hits_extra_js: list[str] = []

    def _mark_tree(node: ast.AST) -> None:
        for sub in ast.walk(node):
            ignored_ids.add(id(sub))

    for node in ast.walk(tree):
        if isinstance(node, (ast.Module, ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
            if node.body and isinstance(node.body[0], ast.Expr) and isinstance(node.body[0].value, ast.Constant):
                ignored_ids.add(id(node.body[0].value))
        elif isinstance(node, (ast.Raise, ast.Assert)):
            _mark_tree(node)
        elif isinstance(node, ast.Assign):
            for t in node.targets:
                if isinstance(t, ast.Name) and t.id in _IGNORED_ASSIGN_NAMES:
                    _mark_tree(node.value)
                elif isinstance(t, ast.Name) and t.id in _JS_ASSIGN_NAMES:
                    _mark_tree(node.value)
                    if isinstance(node.value, ast.Constant) and isinstance(node.value.value, str):
                        hits_extra_js.extend(_scan_inline_scripts(f"<script>{node.value.value}</script>", rel_path, node.value.lineno))
        elif isinstance(node, ast.AnnAssign) and isinstance(node.target, ast.Name) and node.target.id in _IGNORED_ASSIGN_NAMES:
            if node.value is not None:
                _mark_tree(node.value)
        elif isinstance(node, ast.Dict):
            for k_node, v_node in zip(node.keys, node.values):
                if isinstance(k_node, ast.Constant) and k_node.value == "formula_tex":
                    _mark_tree(v_node)
        elif isinstance(node, ast.Call):
            fn = node.func
            name = fn.id if isinstance(fn, ast.Name) else (fn.attr if isinstance(fn, ast.Attribute) else "")
            if name in ("print", "compile", "add_argument", "ArgumentParser", "sub", "search", "match", "findall", "fullmatch", "finditer", "error", "warning", "write", "exit", "sw", "sw_html"):
                _mark_tree(node)
            elif name == "value" and isinstance(fn, ast.Attribute) and isinstance(fn.value, ast.Name) and fn.value.id == "codata":
                _mark_tree(node)
            elif name == "append" and isinstance(fn, ast.Attribute) and isinstance(fn.value, ast.Name) and fn.value.id == "errs":
                _mark_tree(node)

    hits: list[str] = list(hits_extra_js)

    def _check_text(txt: str, lineno: int) -> None:
        if "<script" in txt:
            hits.extend(_scan_inline_scripts(txt, rel_path, lineno))
        for chunk in _strip_html_for_prose(txt):
            if _is_prose_chunk(chunk):
                hits.append(f"{rel_path}:{lineno}: {chunk[:80]!r}")

    for node in ast.walk(tree):
        if id(node) in ignored_ids:
            continue
        if isinstance(node, ast.JoinedStr):
            _mark_tree(node)
            joined = "".join(
                v.value if isinstance(v, ast.Constant) and isinstance(v.value, str) else "{X}"
                for v in node.values
            )
            _check_text(joined, node.lineno)
        elif isinstance(node, ast.Constant) and isinstance(node.value, str):
            s = node.value
            if any(tok in s for tok in ("margin:", "padding:", "font:", "display:", "border:", "@media", ":root", "rgba(", "cubic-bezier", "box-sizing")):
                continue
            _check_text(s, node.lineno)
    return hits


def _scan_js_strings(path: Path) -> list[str]:
    src = path.read_text(encoding="utf-8")
    hits: list[str] = []
    # Scan quoted string literals assigned or passed into DOM/canvas rendering calls
    for lineno, line in enumerate(src.splitlines(), 1):
        stripped = line.strip()
        if stripped.startswith("//") or stripped.startswith("/*") or stripped.startswith("*"):
            continue
        for m in re.finditer(r"""(['"])((?:\\.|(?!\1).)*)\1""", line):
            val = m.group(2)
            # Skip CSS selectors, font specs, URLs, event names, attribute names
            if any(x in val for x in ("px ", "sans-serif", "monospace", "serif", "http", "data-", "aria-", "viewBox")) or val.lstrip().startswith("<input "):
                continue
            if re.match(r"^[.#]?[a-z0-9_-]+(?:\s+[.#]?[a-z0-9_-]+)*$", val):
                continue
            for chunk in _strip_html_for_prose(val):
                if _is_prose_chunk(chunk):
                    hits.append(f"{path.relative_to(ROOT)}:{lineno}: {chunk[:80]!r}")
    return hits


class _HtmlTextCollector(HTMLParser):
    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.skip = False
        self.texts: list[tuple[int, str]] = []

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        if tag.lower() in ("script", "style"):
            self.skip = True

    def handle_endtag(self, tag: str) -> None:
        if tag.lower() in ("script", "style"):
            self.skip = False

    def handle_data(self, data: str) -> None:
        if not self.skip and data.strip():
            self.texts.append((self.getpos()[0], data))


def _scan_html_template(path: Path) -> list[str]:
    p = _HtmlTextCollector()
    p.feed(path.read_text(encoding="utf-8"))
    hits: list[str] = []
    for lineno, txt in p.texts:
        if _is_prose_chunk(txt):
            hits.append(f"{path.relative_to(ROOT)}:{lineno}: {' '.join(txt.split())[:80]!r}")
    return hits


def test_no_free_prose_in_site_templates_and_builders() -> None:
    targets = [
        ROOT / "tools" / "site_common.py",
        ROOT / "tools" / "build_site_pages.py",
        ROOT / "tools" / "build_scoreboard.py",
        ROOT / "tools" / "build_status.py",
        ROOT / "tools" / "build_sheets.py",
        ROOT / "tools" / "build_feynman_page.py",
        ROOT / "scripts" / "webbook.py",
        ROOT / "holodeck" / "build.py",
    ]
    hits: list[str] = []
    for p in targets:
        if p.is_file():
            hits.extend(_scan_python_builder(p))
    js_p = ROOT / "holodeck" / "holodeck.js"
    if js_p.is_file():
        hits.extend(_scan_js_strings(js_p))
    # Retired legacy map/crystal HTML templates (outside site-words refactor scope)
    _retired = {"crystal_template.html"}
    for tpl in sorted((ROOT / "scripts").glob("*_template.html")):
        if tpl.name in _retired:
            continue
        hits.extend(_scan_html_template(tpl))
    assert not hits, f"free prose ({len(hits)} hits) outside paper/site-words.tex; sample: " + "; ".join(hits[:12])


# The tick is lowercase w (15 Dec): the tick is one element w of E_9's Weyl group W, so the papers write w = s_0 c',
# w^\daleth = 1, g_t(a) = <w^t a, \vartheta>, \chi_w and the clocks w_2, w_3, w_5. Capital W keeps two meanings only:
# the Weyl group itself (|W|, W(E_8)) and the W boson (W^\pm, m_W). These patterns are the tick written as capital W.
TICK_AS_CAPITAL_W = re.compile(
    r"\\?chi_W\b"                                                    # the tick's polynomial chi_W
    r"|(?<![A-Za-z\\_])W\^(?:\{(?![+-]\}|\\pm)|\\daleth|\\gimel|-?[0-9](?!\s*[-+]\s*Z\^)|-?t\b|\(|DAY|HOUR|HALF|[kjnps]\b)"  # its powers
    r"|(?<![A-Za-z\\_|])W\s*=\s*s_"                                     # w = s_0 c', w = s_theta c'
    r"|(?<![A-Za-z\\_])W\s*h_Y"                                        # w h_Y = h_Y
    r"|(?<![A-Za-z\\_])W_\{?[235]\b"                                    # the tick's clocks w_2, w_3, w_5
    r"|\btick(?:'s)? \$?W\b(?![-(])"                                    # "the tick W"
)
# Every module is checked (atoms, config and the scoreboard followed on 15 Dec).
TICK_W_NOT_YET: tuple[str, ...] = ()


def _strings_and_comments(path: Path):
    """(line, text) of every string constant (docstrings, LaTeX, f-string parts) and every comment of a module."""
    import io
    import tokenize
    src = path.read_text(encoding="utf-8")
    for node in ast.walk(ast.parse(src)):
        if isinstance(node, ast.Constant) and isinstance(node.value, str):
            yield node.lineno, node.value
    for tok in tokenize.generate_tokens(io.StringIO(src).readline):
        if tok.type == tokenize.COMMENT:
            yield tok.start[0], tok.string


def test_the_tick_is_lowercase_w_in_the_package() -> None:
    """The package writes the tick as w, the literature's letter for one element of the Weyl group W (15 Dec):
    no string or comment of the package writes the tick, its powers, its polynomial or its clocks with capital W."""
    pkg = Path(__file__).resolve().parents[1]
    me = Path(__file__).resolve()
    hits = []
    for p in sorted(pkg.rglob("*.py")):
        rel = p.relative_to(pkg).as_posix()
        if p.resolve() == me or "__pycache__" in p.parts or rel.startswith(TICK_W_NOT_YET):
            continue
        for line, text in _strings_and_comments(p):
            for m in TICK_AS_CAPITAL_W.finditer(text):
                hits.append(f"{rel}:{line}: ...{text[max(0, m.start() - 20):m.end() + 20]!r}...")
    assert not hits, f"the tick written as capital W ({len(hits)}):\n" + "\n".join(hits[:40])


def test_no_new_map_or_old_map_in_site_words() -> None:
    """Site's own words (paper/site-words.tex and site builders/templates) never say 'new map' or 'old map'."""
    pat = re.compile(r"\b(?:new|old)[-\s]+map\b", re.I)

    def _clean_for_scan(s: str) -> str:
        s = re.sub(r"\bnew\s+Map\b", " ", s)  # JavaScript Map() constructor
        s = re.sub(r"\b[\w./-]+\.(?:json|html|py|md)\b", " ", s)
        return s

    hits: list[str] = []
    entries = _parse_site_words_tex()
    for k, v in entries.items():
        if pat.search(v):
            hits.append(f"paper/site-words.tex:{k}: {v!r}")

    py_targets = [
        ROOT / "tools" / "site_common.py",
        ROOT / "tools" / "build_site_pages.py",
        ROOT / "tools" / "build_scoreboard.py",
        ROOT / "tools" / "build_status.py",
        ROOT / "tools" / "build_sheets.py",
        ROOT / "tools" / "build_feynman_page.py",
        ROOT / "tools" / "claim_pages.py",
        ROOT / "scripts" / "one_map.py",
        ROOT / "scripts" / "crystal.py",
    ]
    for p in py_targets:
        tree = ast.parse(p.read_text(encoding="utf-8"), filename=str(p))
        doc_ids: set[int] = set()
        for node in ast.walk(tree):
            if isinstance(node, (ast.Module, ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
                if node.body and isinstance(node.body[0], ast.Expr) and isinstance(node.body[0].value, ast.Constant):
                    doc_ids.add(id(node.body[0].value))
        for node in ast.walk(tree):
            if id(node) in doc_ids:
                continue
            if isinstance(node, ast.Constant) and isinstance(node.value, str):
                cleaned = _clean_for_scan(node.value)
                if pat.search(cleaned):
                    hits.append(f"{p.relative_to(ROOT)}:{node.lineno}: {node.value[:80]!r}")

    for rel in ("scripts/one_map_template.html", "scripts/crystal_template.html"):
        p = ROOT / rel
        for lineno, ln in enumerate(p.read_text(encoding="utf-8").splitlines(), 1):
            s = ln.strip()
            if s.startswith(("//", "/*")):
                continue
            cleaned = _clean_for_scan(ln)
            if pat.search(cleaned):
                hits.append(f"{rel}:{lineno}: {s[:80]!r}")

    assert not hits, f"'new map' / 'old map' in site words ({len(hits)}): " + "; ".join(hits[:10])


SITE_TICK_AS_CAPITAL_W = re.compile(
    TICK_AS_CAPITAL_W.pattern
    + r"""|E_\{?Wa\b|\\varepsilon\(W\s+a|\bstep\s+W\b|(?<![A-Za-z\\_])W\^["']|["']W_["']"""
)


def test_the_tick_is_lowercase_w_in_the_site() -> None:
    """The site's words, holodeck and builders write the tick w, never W (leaving W boson and Weyl group W alone)."""
    py_targets = [
        ROOT / "holodeck" / "build.py",
        ROOT / "tools" / "site_common.py",
        ROOT / "tools" / "build_site_pages.py",
        ROOT / "tools" / "build_scoreboard.py",
        ROOT / "tools" / "build_status.py",
        ROOT / "tools" / "build_sheets.py",
        ROOT / "tools" / "build_feynman_page.py",
        ROOT / "tools" / "claim_pages.py",
        ROOT / "tools" / "hypercube.py",
        ROOT / "tools" / "paper_sheets.py",
        ROOT / "scripts" / "webbook.py",
        ROOT / "scripts" / "one_map.py",
        ROOT / "scripts" / "crystal.py",
    ]
    text_targets = [
        ROOT / "paper" / "site-words.tex",
        ROOT / "holodeck" / "holodeck.js",
        ROOT / "holodeck" / "STORYBOARD.md",
        ROOT / "scripts" / "one_map_template.html",
        ROOT / "scripts" / "crystal_template.html",
    ]
    hits: list[str] = []
    for p in py_targets:
        if not p.is_file():
            continue
        rel = p.relative_to(ROOT).as_posix()
        for line, text in _strings_and_comments(p):
            for m in SITE_TICK_AS_CAPITAL_W.finditer(text):
                hits.append(f"{rel}:{line}: ...{text[max(0, m.start() - 20):m.end() + 20]!r}...")
    for p in text_targets:
        if not p.is_file():
            continue
        rel = p.relative_to(ROOT).as_posix()
        for line, text in enumerate(p.read_text(encoding="utf-8").splitlines(), 1):
            for m in SITE_TICK_AS_CAPITAL_W.finditer(text):
                hits.append(f"{rel}:{line}: ...{text[max(0, m.start() - 20):m.end() + 20]!r}...")
    assert not hits, f"the tick written as capital W in site files ({len(hits)}):\n" + "\n".join(hits[:40])


def test_no_ladder_of_scales_leftovers() -> None:
    """The ladder of scales is gone: no sb.ladder_* side words or ladder_* builder keys remain."""
    entries = _parse_site_words_tex()
    bad_sw = [k for k in entries if k.startswith("sb.ladder_")]
    assert not bad_sw, f"leftover sb.ladder_* side words: {bad_sw}"
    bs_src = (ROOT / "tools" / "build_scoreboard.py").read_text(encoding="utf-8")
    bad_keys = re.findall(r'["\']ladder_[a-z_]+["\']', bs_src)
    assert not bad_keys, f"leftover ladder keys in build_scoreboard.py: {bad_keys}"


# The first title, retired 10 Dec; the second, of 10 to 19 Dec, gave the PDFs the stem of its last words. Since 19 Dec
# the title names the method and the result in one, and the PDFs are named for it (the owner, 19 Dec: "the papers then
# is physics in Git ... the file name"). The whole repository is searched: records and old runs feed public pages
# (a claim page is built from its record), and the old download names are not kept (the owner, 16 Dec: only the addresses given
# in correspondence stay alive while we build). The two guards that name it are the only exceptions.
FIRST_TITLE = re.compile(r"exceptional[ _-]?universe", re.I)
FIRST_TITLE_GUARDS = ("src/python/physics/tests/test_one_text.py", "tools/test_site_data.py")
PDF_STEM = "Physics-in-Git"
SECOND_STEM = re.compile(r"Counts-and-Reflections")


def test_the_first_title_is_retired() -> None:
    """No text names the work by its first title: not a page, a paper, the citation, the notice or the package; the
    PDFs carry the new stem. Records, old runs and CI included: nothing keeps it but the guards."""
    import subprocess
    files = subprocess.run(["git", "ls-files"], cwd=ROOT, capture_output=True, text=True).stdout.split()
    hits = []
    for rel in files:
        if rel in FIRST_TITLE_GUARDS or rel.endswith((".pdf", ".png", ".jpg", ".npz")):
            continue
        try:
            text = (ROOT / rel).read_text(encoding="utf-8")
        except (UnicodeDecodeError, FileNotFoundError, IsADirectoryError):
            continue
        for m in FIRST_TITLE.finditer(text):
            line = text.count("\n", 0, m.start()) + 1
            row = text.splitlines()[line - 1]
            hits.append(f"{rel}:{line}: {row.strip()[:120]}")
    assert not hits, f"the first title still in ({len(hits)}):\n" + "\n".join(hits[:40])
    ci = (ROOT / ".github" / "workflows" / "ci.yml").read_text(encoding="utf-8")
    assert f"{PDF_STEM}-$L-$v.pdf" in ci and f"{PDF_STEM}-$L.pdf" in ci, "CI does not name the PDFs by the new stem"


def test_the_pdfs_are_named_for_the_title() -> None:
    """The PDFs' stem is the title's last words, and no file keeps the stem of the second title: not the papers'
    levels line, the site's builders, CI, the README or the guide for agents."""
    import subprocess
    assert PDF_STEM.replace("-", " ") in _macro("worktitle"), "the PDFs' stem is not in the title"
    files = subprocess.run(["git", "ls-files"], cwd=ROOT, capture_output=True, text=True).stdout.split()
    hits = []
    for rel in files:
        if rel in FIRST_TITLE_GUARDS or rel.endswith((".pdf", ".png", ".jpg", ".npz")):
            continue
        try:
            text = (ROOT / rel).read_text(encoding="utf-8")
        except (UnicodeDecodeError, FileNotFoundError, IsADirectoryError):
            continue
        if SECOND_STEM.search(text):
            hits.append(rel)
    assert not hits, f"the second title's stem still in: {hits}"
    levels = (PAPER / "levels.tex").read_text(encoding="utf-8")
    assert f"{PDF_STEM}-#1-" in levels, "the levels line does not link the PDFs by the stem"


# The article keeps the cadence in its body (procedure rule 10; the owner, 18 Dec: "don't forget the article. The book can be
# more dense"): short prose with its derivations displayed, detail to the appendices and the book. Its displays may run
# to several lines; its prose holds the note's limit of inline formulas per 100 words, and a paragraph at most eight.
# The appendices (A the ledger, B the targets not reached) stay dense and are not read here.
ARTICLE_CADENCE_PER_PARAGRAPH = 8
ARTICLE_BODY = ("1-from-counting-to-particles", "2-energy-momentum-mass", "3-modem-and-spacetime", "4-gravity", "5-quantum",
                "6-atoms-nuclei-water",
                "7-put-in-and-not-reached")


def _article_section_cadence(section: str) -> None:
    from physics.tests.test_paper import CADENCE_INLINE_PER_100_WORDS, cadence
    c = cadence("article/" + section)
    problems = []
    if c["per_100_words"] > CADENCE_INLINE_PER_100_WORDS:
        problems.append(f"article {section}: {c['inline']} inline formulas in {c['words']} words, "
                        f"{c['per_100_words']:.1f} per 100 words (at most {CADENCE_INLINE_PER_100_WORDS})")
    crowded = [(n, start) for n, _, start in c["paragraphs"] if n > ARTICLE_CADENCE_PER_PARAGRAPH]
    if crowded:
        problems.append(f"article {section}: {len(crowded)} paragraphs with more than {ARTICLE_CADENCE_PER_PARAGRAPH} "
                        f"inline formulas, the first: {crowded[0][1]}")
    assert not problems, "\n".join(problems)


_ARTICLE_CADENCE_MISS = "the article's body has not yet been rewritten in cadence (18 Dec: 9.5 inline per 100 words)"


def test_the_article_keeps_its_cadence_1() -> None:
    _article_section_cadence(ARTICLE_BODY[0])


def test_the_article_keeps_its_cadence_2() -> None:
    _article_section_cadence(ARTICLE_BODY[1])


def test_the_article_keeps_its_cadence_3() -> None:
    _article_section_cadence(ARTICLE_BODY[2])


def test_the_article_keeps_its_cadence_4() -> None:
    _article_section_cadence(ARTICLE_BODY[3])


def test_the_article_keeps_its_cadence_5() -> None:
    _article_section_cadence(ARTICLE_BODY[4])


def test_the_article_keeps_its_cadence_6() -> None:
    _article_section_cadence(ARTICLE_BODY[5])


# The README is the front door (the owner, 18 Dec: "this is GitHub. This is not physics"): what the repository is, how
# to use it, how to extend it, how to collaborate. Since 19 Dec its heading is the work's title ("a title that is so
# universal that can be in the README"), with the subtitle and the abstract under it, all three written from their one
# source by tools/readme_front.py, never typed; the summary is not in it: it points to the papers for the rest
# (19 Dec: "the whole pyramid needs to be reflected everywhere"). Its example code runs, its links resolve, and it
# points to every way in that the home page offers.
README_WAYS_IN = ("note.html", "letter.html", "article.html", "book.html", "answers.html", "questions.html",
                  "visuals/index.html", "tables/index.html", "method.html")


def _readme() -> str:
    return (ROOT / "README.md").read_text(encoding="utf-8")


def test_the_readmes_python_runs() -> None:
    import contextlib
    import io
    import os
    blocks = re.findall(r"```python\n(.*?)```", _readme(), re.S)
    assert blocks, "the README shows a first look at the package"
    here = os.getcwd()
    try:
        os.chdir(ROOT / "src" / "python")
        for b in blocks:
            with contextlib.redirect_stdout(io.StringIO()):
                exec(compile(b, "README.md", "exec"), {})
    finally:
        os.chdir(here)


def test_the_readmes_links_resolve() -> None:
    links = re.findall(r"\]\(([^)#\s]+)(?:#[^)]*)?\)", _readme())
    missing = [l for l in links if not l.startswith(("http://", "https://", "mailto:")) and not (ROOT / l).exists()]
    assert not missing, missing
    site = set(re.findall(re.escape("https://physics.misera.org/") + r"([^)\s>#]*)", _readme()))
    assert set(README_WAYS_IN) <= site, sorted(set(README_WAYS_IN) - site)


def test_the_readme_opens_with_the_title_and_the_abstract() -> None:
    """The README's first lines are the title, the subtitle and the abstract as their sources give them (the tool's
    check passes), nothing stands above them, and no sentence of the summary is copied into it."""
    import subprocess
    r = subprocess.run([sys.executable, str(ROOT / "tools" / "readme_front.py"), "--check"], capture_output=True, text=True)
    assert r.returncode == 0, r.stdout + r.stderr
    text = _readme()
    assert text.startswith("<!-- front:"), "something stands above the README's front block"
    assert f"# {_macro('worktitle')}\n\n*{_macro('worksubtitle')}*" in text
    assert text.count("\n# ") == 1, "the README has one top heading, the title"
    summary = (PAPER / "summary.tex").read_text(encoding="utf-8")
    body = "\n".join(l for l in summary.splitlines() if not l.lstrip().startswith("%"))
    flat = re.sub(r"\s+", " ", text)
    copied = [s[:60] for s in re.split(r"(?<=\.)\s+", _plain(body)) if len(s) > 60 and s in flat]
    assert not copied, f"the summary is copied into the README: {copied}"


def test_the_readme_says_where_the_work_stands_from_the_registry() -> None:
    """Under the abstract one line says where the work stands (the owner, 20 Dec): the observations reached and in
    part as registry/established.json has them and the targets still open as paper/counts.tex counts them, written by
    tools/readme_front.py, never typed, with the status page linked."""
    import json
    m = re.search(r"<!-- standing:.*?-->\n(.*?)\n<!-- /standing -->", _readme(), re.S)
    assert m, "the README has no standing block"
    line = m.group(1)
    est = json.loads((ROOT / "registry" / "established.json").read_text(encoding="utf-8"))
    reached = sum(1 for r in est if r.get("state") in ("filled", "escaped"))
    part = sum(1 for r in est if r.get("state") == "part")
    open_targets = re.search(r"\\newcommand\{\\nTargetsTotal\}\{(\d+)\}", (PAPER / "counts.tex").read_text(encoding="utf-8")).group(1)
    for n in (len(est), reached, part, int(open_targets)):
        assert re.search(rf"\b{n}\b", line), f"the standing line does not say {n}: {line}"
    assert "https://physics.misera.org/status/" in line


def test_the_readme_shows_a_target_checked_and_a_setting_swapped() -> None:
    """The README shows the method at work (the owner, 20 Dec: 'change some parameters ... and just see what happens
    and see what breaks exactly'): a section between 'What this repository is' and 'Use it' runs one module of targets,
    one reached and one still open, and swaps one setting of the ledger with config.override; it follows the install lines."""
    text = _readme()
    assert "## See it work" in text, "the README has no 'See it work' section"
    see = text.split("## See it work", 1)[1].split("\n## ", 1)[0]
    assert text.index("## Use it") < text.index("## See it work") < text.index("## Read it")
    assert "python -m physics.tests." in see and "xfail" in see, "it runs targets and shows one still open"
    assert "config.override(" in see, "it swaps a setting"


def test_the_readme_says_what_the_repository_is_for() -> None:
    """After the front: what the repository holds, how to use it, how to extend it, how to collaborate, in that order,
    and the pyramid's levels (abstract, summary, note, letter, article, book) are each named and linked."""
    text = _readme()
    heads = re.findall(r"^## (.+)$", text, re.M)
    want = ["What this repository is", "Use it", "Read it", "Extend it", "Collaborate"]
    assert [h for h in heads if h in want] == want, heads
    read = text.split("## Read it", 1)[1].split("\n## ", 1)[0]
    for word in ("summary", "note", "letter", "article", "book"):
        assert word in read, f"the README's reading list does not name the {word}"


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
