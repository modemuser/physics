"""The papers' web pages read cleanly (16 Dec).

  * a book chapter ends with its pager (previous, contents, next) right after the text, then its references:
    "the book navigation should come at the bottom of the text and then the references";
  * no level line in the text: the four levels are in the section bar, so the line under the subtitle
    ("One work at four lengths ...") is not repeated in the middle of the page;
  * a formula on its own line has room above and below, as it had when MathJax drew it (about 1em): "they have no
    margin, top and bottom, and they look squashed";
  * a sized bracket that carries a power (\\Big)^2) is drawn at its size, as the opening one is;
  * a formula on its own line never scrolls sideways: formulas set side by side with a wide space (\\qquad) break
    there onto the next line when the column is narrow ("horizontal scrolling. That won't work");
  * a bar | or a double bar \\| is spaced as TeX spaces it, as an ordinary symbol: no gap inside |x| or ||R||
    ("the brackets and parentheses have space in them");
  * a PDF's links to the other levels go to the site, physics.misera.org, not an old address (no redirects);
  * an answer's state (In part, Not yet, Open, Answered) is a label set apart, never the answer's first words:
    "Do black holes lose information? In part." reads as the answer itself. Each answer in paper/answers.tex
    carries one \\answerstate{key} in front of its question, its words from paper/site-words.tex; the page shows it
    as a badge (<span class="astate">) inline in the question's heading, right before its words; the text opens
    with the answer.

    python tools/test_paper_pages.py        (reads the built site/; scripts/webbook.py builds it)
"""
from __future__ import annotations

import glob
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SITE = os.path.join(ROOT, "site")
PAGES = ("note.html", "letter.html", "article.html", "book.html", "questions.html", "answers.html")


def _level_sentences() -> list[str]:
    raw = open(os.path.join(ROOT, "paper", "levels.tex"), encoding="utf-8").read()
    return [s.strip() for s in re.findall(r"\\emph\{([^{}]+)\}", raw)]


def test_the_pager_comes_before_the_references() -> None:
    bad = []
    for path in sorted(glob.glob(os.path.join(SITE, "book", "*.html"))):
        t = open(path, encoding="utf-8").read()
        pager, refs = t.find('class="wbpager"'), t.find("wbrefs")
        if pager < 0:
            bad.append(os.path.basename(path) + ": no pager")
        elif refs >= 0 and pager > refs:
            bad.append(os.path.basename(path) + ": pager after the references")
    assert not bad, bad


def _paper_and_book_paths() -> tuple[list[str], list[str]]:
    """Return (existing_paths, missing_top_pages) for paper HTML pages and site/book/*.html."""
    existing = []
    missing = []
    for n in PAGES:
        p = os.path.join(SITE, n)
        if os.path.exists(p):
            existing.append(p)
        else:
            missing.append(n)
    existing.extend(sorted(glob.glob(os.path.join(SITE, "book", "*.html"))))
    return existing, missing


def test_no_level_line_in_the_text() -> str | None:
    sentences = _level_sentences()
    bad = []
    checked = 0
    missing = []
    for name in PAGES:
        path = os.path.join(SITE, name)
        if not os.path.exists(path):
            missing.append(name)
            continue
        checked += 1
        t = open(path, encoding="utf-8").read()
        bad += [f"{name}: {s[:40]}" for s in sentences if s in t]
    assert checked > 0, "no built paper pages in site/"
    assert not missing, f"partial site/ build, missing: {missing}"
    assert not bad, bad
    return None


def test_display_formulas_have_room() -> None:
    css = open(os.path.join(SITE, "site.css"), encoding="utf-8").read()
    m = re.search(r'math\[display="block"\][^{]*\{([^}]*)\}', css)
    assert m, "no rule for math[display=\"block\"] in site/site.css"
    margin = re.search(r"margin:\s*([\d.]+)em\s+(?:0|auto)(?:\s+([\d.]+)em)?", m.group(1))
    assert margin, m.group(1)
    top, bottom = float(margin.group(1)), float(margin.group(2) or margin.group(1))
    # more above than below: a formula's own depth (sums' limits, subscripts) already opens the space below it
    assert top >= 1.25 and bottom >= 0.8, (top, bottom)


def test_a_sized_bracket_with_a_power_stretches() -> str | None:
    # \Big)^2: pandoc makes the bracket the base of an msup, where Chrome does not stretch it ("a bracket problem")
    pat = re.compile(r"<(msup|msub|msubsup)><mo[^>]*\bminsize=")
    # and every sized bracket keeps its form: without it a closing bracket is spaced as an opening one ("space in them")
    formless = re.compile(r"<mo(?![^>]*\bform=)[^>]*\bminsize=")
    paths, missing = _paper_and_book_paths()
    assert paths, "no built paper pages in site/"
    assert not missing, f"partial site/ build, missing: {missing}"
    bad = []
    for path in paths:
        t = open(path, encoding="utf-8").read()
        n = len(pat.findall(t)) + len(formless.findall(t))
        if n:
            bad.append(f"{os.path.relpath(path, SITE)}: {n}")
    assert not bad, bad
    return None


_TAG = re.compile(r"<(/?)([a-z]+)\b[^>]*?(/?)>")


def _wide_spaces_at_top(math_inner: str) -> int:
    """\\qquad spaces (<mspace width="2.0em">) at the top level of a display formula (inside its one outer mrow)."""
    depth, n = 0, 0
    for m in _TAG.finditer(math_inner):
        close, name, selfclose = m.group(1), m.group(2), m.group(3)
        if name == "mspace" and not close and depth <= 1 and 'width="2.0em"' in m.group(0):
            n += 1
        if name == "mspace":
            continue
        if close:
            depth -= 1
        elif not selfclose:
            depth += 1
    return n


def test_no_display_formula_is_set_side_by_side_in_one_piece() -> str | None:
    paths, missing = _paper_and_book_paths()
    assert paths, "no built paper pages in site/"
    assert not missing, f"partial site/ build, missing: {missing}"
    bad = []
    for path in paths:
        t = open(path, encoding="utf-8").read()
        n = sum(1 for m in re.finditer(r'<math display="block">(.*?)</math>', t, re.S) if _wide_spaces_at_top(m.group(1)))
        if n:
            bad.append(f"{os.path.relpath(path, SITE)}: {n}")
    css = open(os.path.join(SITE, "site.css"), encoding="utf-8").read()
    assert ".eqrow" in css and "flex-wrap: wrap" in css.split(".eqrow", 1)[1][:300], "no wrapping row for split formulas"
    assert not bad, bad
    return None


def test_bars_have_no_space_inside() -> str | None:
    pat = re.compile(r"<mo(?![^>]*\blspace=\"0\")[^>]*>(?:\||\u2225|\u2016)</mo>")
    paths, missing = _paper_and_book_paths()
    assert paths, "no built paper pages in site/"
    assert not missing, f"partial site/ build, missing: {missing}"
    bad = []
    for path in paths:
        n = len(pat.findall(open(path, encoding="utf-8").read()))
        if n:
            bad.append(f"{os.path.relpath(path, SITE)}: {n}")
    assert not bad, bad
    return None


def test_the_pdfs_link_the_site() -> str | None:
    raw = open(os.path.join(ROOT, "paper", "levels.tex"), encoding="utf-8").read()
    url = re.search(r"\\newcommand\{\\levelurl\}\{([^}]+)\}", raw).group(1)
    assert url.startswith("https://physics.misera.org/"), url
    # and every built PDF says so: the site is its home, never the bare repository (code links into it may stay)
    checked = 0
    missing = []
    for level in ("note", "letter", "article", "book", "questions", "answers"):
        pdf = os.path.join(ROOT, "paper", f"{level}.pdf")
        if not os.path.exists(pdf):
            missing.append(f"{level}.pdf")
            continue
        checked += 1
        data = open(pdf, "rb").read()
        text = data + b"".join(_inflate(m.group(1)) for m in re.finditer(rb"stream\r?\n(.*?)endstream", data, re.S))
        assert b"physics.misera.org" in text, f"{level}.pdf does not link the site (stale build?)"
        assert not re.search(rb"github\.com/modemuser/physics(?![/\w])", text), f"{level}.pdf links the repository as its home"
    assert checked > 0, "paper/*.pdf not built (levels.tex checked)"
    assert not missing, f"partial PDF build, missing: {missing}"
    return None


def _inflate(blob: bytes) -> bytes:
    import zlib
    try:
        return zlib.decompress(blob)
    except zlib.error:
        return b""


ASTATE_KEYS = ("done", "part", "notyet", "open")
_STATE_FIRST = re.compile(r"^(?:In part|Not yet|Open|Answered|Yes|No)\s*[.:;]")
_HEAD = r"\\paragraph\{((?:[^{}]|\{[^{}]*\})*\?)\}"


def _answers() -> list[tuple[str, str]]:
    """(heading, text) for every question of paper/answers.tex (a \\paragraph whose heading ends in '?')."""
    raw = open(os.path.join(ROOT, "paper", "answers.tex"), encoding="utf-8").read()
    return re.findall(r"^" + _HEAD + r"\s*(.*)$", raw, re.M)


def _state_word(key: str) -> str:
    sys.path.insert(0, os.path.join(ROOT, "tools"))
    from site_words import sw
    return sw(f"answers.state_{key}")


def test_no_answer_opens_with_its_state() -> None:
    bad = [f"{q[:40]} -> {text[:20]}" for q, text in _answers() if _STATE_FIRST.match(text) or "\\answerstate" in text[:20]]
    assert not bad, f"{len(bad)} answers open with their state: {bad[:4]}"


def test_every_answer_carries_one_state_label_before_its_question() -> None:
    answers = _answers()
    assert len(answers) >= 40, len(answers)
    bad = []
    for q, text in answers:
        keys = re.findall(r"\\answerstate\{(\w+)\}", q + text)
        if len(keys) != 1 or keys[0] not in ASTATE_KEYS or not q.startswith("\\answerstate{"):
            bad.append(f"{q[:40]}: {keys}")
    assert not bad, f"{len(bad)} questions without one state label in front: {bad[:4]}"
    words = {k: _state_word(k) for k in ASTATE_KEYS}
    assert words == {"done": "Answered", "part": "In part", "notyet": "Not yet", "open": "Open"}, words


def test_the_answers_page_shows_the_state_as_a_badge_before_the_question() -> None:
    t = open(os.path.join(SITE, "answers.html"), encoding="utf-8").read()
    heads = re.findall(r'<span id="[^"]*" class="runin">(.*?)<strong>(.*?)</strong></span>\s*(.{0,60})', t, re.S)
    heads = [h for h in heads if h[1].rstrip().endswith("?")]
    assert len(heads) >= 40, len(heads)
    bad = []
    for before, q, after in heads:
        # the badge inside the question's heading, inline, right before the question's words
        m = re.fullmatch(r'<span class="astate astate-(\w+)">([^<]+)</span>\s*', before)
        if not m or m.group(1) not in ASTATE_KEYS or m.group(2) != _state_word(m.group(1)) or "astate" in after or _STATE_FIRST.match(after):
            bad.append(f"{q[:40]} <- {before[:50]}")
    assert not bad, f"{len(bad)} questions without a badge in front: {bad[:3]}"
    css = open(os.path.join(SITE, "site.css"), encoding="utf-8").read()
    for k in ASTATE_KEYS:
        assert f".astate-{k}" in css, f"no style for .astate-{k} in site/site.css"
    # light and dark: the badge's colours are the theme's own variables, never a fixed colour
    rules = re.findall(r"\.astate[\w-]*\s*\{([^}]*)\}", css)
    fixed = [r for r in rules if re.search(r"(?:^|;)\s*(?:color|background|border)[\w-]*:[^;]*#[0-9a-fA-F]{3}", r)]
    assert rules and not fixed, fixed or "no .astate rule"


def _pdf_links(html_text: str) -> list[tuple[str, str, str, int]]:
    """Return (href, classes, inner_html, start_pos) for every <a> pointing to paper/*.pdf."""
    out = []
    for m in re.finditer(r"<a\b([^>]*)>(.*?)</a>", html_text, re.S):
        attrs, inner = m.group(1), m.group(2)
        hm = re.search(r"\bhref=['\"]([^'\"]+)['\"]", attrs)
        if not hm:
            continue
        href = hm.group(1)
        if re.search(r"(?:^|/)paper/[^/]+\.pdf$", href):
            cm = re.search(r"\bclass=['\"]([^'\"]*)['\"]", attrs)
            out.append((href, cm.group(1) if cm else "", inner, m.start()))
    return out


def test_every_paper_page_links_its_local_pdf() -> None:
    """site/paper/index.html links each level's local .pdf (per-page PDF iconlink checks live in
    test_paper_pages_have_one_pdf_iconlink_after_subtitle)."""
    bad = []
    paper_idx = os.path.join(SITE, "paper", "index.html")
    if os.path.isfile(paper_idx):
        idx_html = open(paper_idx, encoding="utf-8").read()
        for name in PAGES:
            slug = name.removesuffix(".html")
            label = slug[:1].upper() + slug[1:]
            li_m = re.search(rf"<li>.*?<b>{re.escape(label)}</b>.*?</li>", idx_html, re.S)
            if not li_m:
                bad.append(f"paper/index.html: missing row for {label}")
                continue
            row = li_m.group(0)
            if "github.com" in row:
                bad.append(f"paper/index.html: {label} row still links github.com")
            else:
                pdf_m = re.search(r"<a href='([^']+\.pdf)'>", row)
                if not pdf_m:
                    bad.append(f"paper/index.html: {label} row missing local .pdf link")
                elif not os.path.isfile(os.path.join(SITE, "paper", pdf_m.group(1))):
                    bad.append(f"paper/index.html: missing site/paper/{pdf_m.group(1)}")
    assert not bad, bad


def test_paper_pages_have_one_pdf_iconlink_after_subtitle() -> None:
    bad = []
    for name in PAGES:
        slug = name.removesuffix(".html")
        path = os.path.join(SITE, name)
        assert os.path.exists(path), f"missing {name} in site/"
        t = open(path, encoding="utf-8").read()
        if re.search(r"\bclass=['\"][^'\"]*\bpage-action\b", t):
            bad.append(f"{name}: still has .page-action link")
        h1_m = re.search(r"<h1\b[^>]*class=['\"][^'\"]*\btitle\b[^'\"]*['\"][^>]*>.*?</h1>", t, re.S)
        if not h1_m:
            bad.append(f"{name}: missing <h1 class=\"title\">")
            continue
        sub_m = re.search(r"<p\b[^>]*class=['\"][^'\"]*\bsubtitle\b[^'\"]*['\"][^>]*>.*?</p>", t[h1_m.end():], re.S)
        if sub_m:
            between = t[h1_m.end():h1_m.end() + sub_m.start()]
            if re.search(r"<a\b", between):
                bad.append(f"{name}: link found between </h1> and <p class=\"subtitle\">")
            anchor_end = h1_m.end() + sub_m.end()
        else:
            anchor_end = h1_m.end()
        links = _pdf_links(t)
        if len(links) != 1:
            bad.append(f"{name}: expected 1 paper/*.pdf link, found {len(links)}")
            continue
        href, classes, inner, pos = links[0]
        if href != f"paper/{slug}.pdf":
            bad.append(f"{name}: expected href paper/{slug}.pdf, got {href!r}")
        if "iconlink" not in classes.split():
            bad.append(f"{name}: PDF link missing .iconlink class")
        if "<svg" not in inner or "</svg>" not in inner:
            bad.append(f"{name}: PDF .iconlink missing inline <svg> icon")
        if not re.search(r"\bPDF\b", re.sub(r"<[^>]+>", " ", inner)):
            bad.append(f"{name}: PDF .iconlink missing word 'PDF'")
        if pos < anchor_end:
            bad.append(f"{name}: PDF .iconlink appears before end of title/subtitle")
        wrap_m = re.search(
            rf"<p\b[^>]*class=['\"][^'\"]*\bpaper-pdf\b[^'\"]*['\"][^>]*>\s*<a\b[^>]*href=['\"]{re.escape(href)}['\"].*?</a>\s*</p>",
            t,
            re.S,
        )
        if not wrap_m:
            bad.append(f"{name}: PDF .iconlink not wrapped in <p class=\"paper-pdf\">")
        if not os.path.isfile(os.path.join(SITE, href)):
            bad.append(f"{name}: missing site/{href}")
    assert not bad, bad


def test_on_desktop_the_text_stands_beside_its_contents() -> str | None:
    """24 Dec, live in 0.3: "the contents are squeezing. The actual content is broken on desktop". On a wide window the
    contents stand at the left and the text in the wide column beside them, on every paper, a book chapter and the
    method page: measured in the browser. The hidden anchors of old addresses had taken the grid's cells."""
    sys.path.insert(0, os.path.join(ROOT, "tools"))
    import json
    import time
    from check_site_nav import _cdp_session, _eval, _wait_ready
    js = ("JSON.stringify((function(){var a=document.querySelector('.wbpage > article'),"
          "t=document.querySelector('.wbpage > details.wbtoc'),p=a.getBoundingClientRect(),"
          "c=t&&t.getBoundingClientRect();return {left:p.left,width:p.width,top:p.top,"
          "toc:c&&{right:c.right,width:c.width,top:c.top}};})())")
    bad = []
    with _cdp_session(SITE) as (cdp, base):
        if cdp is None:
            return f"skip: {base}"
        for w in (1100, 1440):
            cdp.call("Emulation.setDeviceMetricsOverride", {"width": w, "height": 900, "deviceScaleFactor": 1,
                                                            "mobile": False})
            for name in (*PAGES, "book/tick.html", "method.html"):
                cdp.call("Page.navigate", {"url": f"{base}/{name}"})
                time.sleep(0.2)
                _wait_ready(cdp, settle=0.1)
                m = json.loads(str(_eval(cdp, js)))
                toc = m["toc"]
                if m["width"] < 600 or (toc and not (toc["right"] <= m["left"] and toc["width"] <= 300
                                                     and abs(toc["top"] - m["top"]) < 60)):
                    bad.append(f"{name} at {w}: text {m['width']:.0f} px wide at {m['left']:.0f}, contents {toc}")
    assert not bad, "; ".join(bad)
    return None


def main() -> int:
    failed = 0
    skipped = 0
    for name, fn in sorted((n, f) for n, f in globals().items() if n.startswith("test_")):
        try:
            res = fn()
            if isinstance(res, str) and res.startswith(("skip:", "expected failure:")):
                skipped += 1
                print("SKIP", name, "--", res)
            else:
                print("ok", name)
        except AssertionError as e:
            failed += 1
            print("FAIL", name, "--", str(e)[:200])
    if skipped:
        print(f"test_paper_pages: {skipped} checks skipped.")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
