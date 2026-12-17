#!/usr/bin/env python3
"""The standard pieces of a good site, on the built site (site/): what a search engine, a link preview, a feed
reader and a reader with a keyboard or a screen reader expect.

Targets (each a test below):
  - every page: a meta description of 50 to 160 characters from its own lead, Open Graph and a Twitter card with
    the one preview image, rel=canonical at its public address (https://physics.misera.org/...), theme-color, a
    favicon, and a skip link to the main content as the first thing the keyboard reaches;
  - robots.txt and sitemap.xml, the sitemap listing every page with its canonical address;
  - the article, the letter and the note carry schema.org ScholarlyArticle JSON-LD (headline, author as the page's
    author line, datePublished, url);
  - 404.html, favicon.svg, apple-touch-icon.png (180 x 180), og-image.png (1200 x 630) and feed.xml (Atom: the
    latest results with their claim marks);
  - visible focus and no motion for a reader who asks for less (CSS, and the canvas loops in a browser);
  - axe-core finds no serious or critical violation on a sample of pages.

    python tools/test_site_meta.py [--site site] [--no-browser]
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import struct
import sys
import time
import xml.etree.ElementTree as ET

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "src", "python"))

from physics.tests.targets import expected_failure, run_module  # noqa: E402,F401
from site_common import SITE_BASE_URL  # noqa: E402

SITE = os.environ.get("SITE_DIR", os.path.join(ROOT, "site"))
BROWSER = "--no-browser" not in sys.argv
REDIRECT_RE = re.compile(r"http-equiv=['\"]refresh['\"]", re.I)
EMBEDDED_RE = re.compile(r"^visuals/[^/]+/")   # Visuals' pieces: frames of visuals/index.html, not pages one browses to
FOCUSABLE_RE = re.compile(
    r"<(a\b[^>]*\bhref=|button\b|input\b(?![^>]*type=['\"]hidden)|select\b|textarea\b|summary\b|[a-z]+\b[^>]*\btabindex=['\"]?0)",
    re.I)


def _canonical(rel: str) -> str:
    rel = rel.replace(os.sep, "/")
    if rel == "index.html":
        return SITE_BASE_URL + "/"
    if rel.endswith("/index.html"):
        return f"{SITE_BASE_URL}/{rel[:-len('index.html')]}"
    return f"{SITE_BASE_URL}/{rel}"


_PAGES: list[tuple[str, str]] | None = None


def pages() -> list[tuple[str, str]]:
    """(address in site/, text) of every built page that is not a redirect."""
    global _PAGES
    if _PAGES is None:
        out = []
        for d, dirs, files in os.walk(SITE):
            dirs.sort()
            for f in sorted(files):
                if not f.endswith(".html"):
                    continue
                p = os.path.join(d, f)
                rel = os.path.relpath(p, SITE).replace(os.sep, "/")
                text = open(p, encoding="utf-8", errors="replace").read()
                if REDIRECT_RE.search(text[:4000]):
                    continue
                out.append((rel, text))
        assert len(out) > 100, f"too few pages in {SITE}: build the site first"
        _PAGES = out
    return _PAGES


def _head(text: str) -> str:
    i = text.find("</head>")
    return text[: i if i > 0 else 20000]


def _meta(head: str, attr: str, name: str) -> str | None:
    for m in re.finditer(r"<meta\b[^>]*>", head, re.I):
        tag = m.group(0)
        if re.search(rf"\b{attr}=['\"]{re.escape(name)}['\"]", tag):
            c = re.search(r"\bcontent=(['\"])(.*?)\1", tag, re.S)
            return c.group(2) if c else ""
    return None


def _missing(check) -> list[str]:
    bad = []
    for rel, text in pages():
        why = check(rel, _head(text), text)
        if why:
            bad.append(f"{rel}: {why}")
    return bad


def test_every_page_has_a_description_from_its_own_lead() -> None:
    def chk(rel, head, _text):
        d = _meta(head, "name", "description")
        if d is None:
            return "no meta description"
        n = len(__import__("html").unescape(d))
        if not 50 <= n <= 160:
            return f"description {n} characters: {d!r}"
        return ""
    bad = _missing(chk)
    assert not bad, f"{len(bad)} pages: " + "; ".join(bad[:8])


def test_every_page_has_open_graph_and_a_twitter_card_with_the_one_image() -> None:
    image = SITE_BASE_URL + "/og-image.png"

    def chk(rel, head, _text):
        miss = [k for k in ("og:title", "og:description", "og:image", "og:url", "og:type") if not _meta(head, "property", k)]
        if not _meta(head, "name", "twitter:card"):
            miss.append("twitter:card")
        if miss:
            return "missing " + ", ".join(miss)
        if _meta(head, "property", "og:image") != image:
            return "og:image is not the site's one preview image"
        if _meta(head, "property", "og:url") != _canonical(rel):
            return f"og:url {_meta(head, 'property', 'og:url')} is not {_canonical(rel)}"
        return ""
    bad = _missing(chk)
    assert not bad, f"{len(bad)} pages: " + "; ".join(bad[:8])


def test_every_page_has_its_canonical_public_address() -> None:
    def chk(rel, head, _text):
        c = re.findall(r"<link\b[^>]*rel=['\"]canonical['\"][^>]*href=['\"]([^'\"]+)['\"]", head)
        if len(c) != 1:
            return f"{len(c)} canonical links"
        if c[0] != _canonical(rel):
            return f"canonical {c[0]} is not {_canonical(rel)}"
        return ""
    bad = _missing(chk)
    assert not bad, f"{len(bad)} pages: " + "; ".join(bad[:8])


def test_every_page_has_theme_color_and_a_favicon() -> None:
    def chk(rel, head, _text):
        miss = []
        if not _meta(head, "name", "theme-color"):
            miss.append("theme-color")
        if not re.search(r"<link\b[^>]*rel=['\"]icon['\"][^>]*favicon\.svg", head):
            miss.append("favicon")
        if not re.search(r"<link\b[^>]*rel=['\"]apple-touch-icon['\"]", head):
            miss.append("apple-touch-icon")
        return ("missing " + ", ".join(miss)) if miss else ""
    bad = _missing(chk)
    assert not bad, f"{len(bad)} pages: " + "; ".join(bad[:8])


def test_the_skip_link_is_the_first_thing_the_keyboard_reaches() -> None:
    def chk(rel, _head, text):
        b = re.search(r"<body\b[^>]*>", text)
        body = text[b.end():] if b else text   # a page written without <body>: the browser opens it at the first tag
        body = re.sub(r"<(script|style|title)\b.*?</\1>", "", body, flags=re.S | re.I)
        f = FOCUSABLE_RE.search(body)
        if not f:
            return "nothing focusable"
        tag = body[f.start(): body.find(">", f.start()) + 1]
        m = re.match(r"<a\b[^>]*class=['\"]skip-link['\"][^>]*href=['\"]#([\w-]+)['\"]", tag) or \
            re.match(r"<a\b[^>]*href=['\"]#([\w-]+)['\"][^>]*class=['\"]skip-link['\"]", tag)
        if not m:
            return f"first focusable is {tag[:80]!r}"
        if not re.search(rf"\bid=['\"]{m.group(1)}['\"]", body):
            return f"skip link target #{m.group(1)} not on the page"
        return ""
    bad = _missing(chk)
    assert not bad, f"{len(bad)} pages: " + "; ".join(bad[:8])


def _sitemap_urls() -> list[str]:
    root = ET.parse(os.path.join(SITE, "sitemap.xml")).getroot()
    ns = {"s": "http://www.sitemaps.org/schemas/sitemap/0.9"}
    return [u.text or "" for u in root.findall("s:url/s:loc", ns)]


def test_robots_and_the_sitemap_list_every_page() -> None:
    robots = open(os.path.join(SITE, "robots.txt"), encoding="utf-8").read()
    assert "User-agent: *" in robots, robots
    assert f"Sitemap: {SITE_BASE_URL}/sitemap.xml" in robots, robots
    urls = _sitemap_urls()
    assert len(urls) == len(set(urls)), "a page listed twice"
    want = {_canonical(rel) for rel, _ in pages() if rel != "404.html" and not EMBEDDED_RE.match(rel)}
    got = set(urls)
    assert got == want, f"sitemap has {len(got - want)} extra ({sorted(got - want)[:4]}), misses {len(want - got)} ({sorted(want - got)[:4]})"


def _jsonld(text: str) -> list[dict]:
    out = []
    for m in re.finditer(r"<script type=['\"]application/ld\+json['\"]>(.*?)</script>", text, re.S):
        out.append(json.loads(m.group(1)))
    return out


def test_the_papers_carry_scholarly_article_json_ld() -> None:
    import html as H
    for name in ("article.html", "letter.html", "note.html"):
        text = open(os.path.join(SITE, name), encoding="utf-8").read()
        lds = [d for d in _jsonld(text) if d.get("@type") == "ScholarlyArticle"]
        assert len(lds) == 1, f"{name}: {len(lds)} ScholarlyArticle blocks"
        d = lds[0]
        assert d.get("@context") == "https://schema.org", d
        assert d.get("headline") and len(d["headline"]) <= 110, (name, d.get("headline"))
        a = re.search(r"<p class=['\"]author['\"]>(.*?)(?:<br|</p>)", text, re.S)
        assert a, f"{name}: no author line on the page"
        line = " ".join(H.unescape(re.sub(r"<[^>]+>", "", a.group(1))).split())
        assert d.get("author", {}).get("@type") == "Person", d.get("author")
        assert d["author"].get("name") and line.startswith(d["author"]["name"]), (line, d["author"])
        assert re.fullmatch(r"\d{4}-\d{2}-\d{2}", d.get("datePublished", "")), d.get("datePublished")
        assert d.get("url") == _canonical(name), (d.get("url"), _canonical(name))


# A LaTeX escape leaked into HTML (17 Dec: the home page's abstract showed "0.13\%" and "within 1\%"). Outside
# math, code and scripts no reader should see: \% \& \_ \$ \# (an escaped character), \, or "\ " after a word
# (TeX's spaces; "A \ B" with a space before is a set difference, not an escape), ~ tying two words ("Fig.~3";
# "1~2" and "x~y" are notation in the records), or -- and --- written tight between words ("1--2", "Hartree--Fock";
# PDG's "alpha_--alpha_+" is a formula).
TEX_LEAK_RE = re.compile(r"\\[%&_$#,]|(?<=\S)\\ |(?:(?<=[A-Za-z]{2})|(?<=\.))~(?=[A-Za-z0-9\\])|(?<=[A-Za-z0-9)])---?(?=[\w(])")
_HIDDEN_RE = re.compile(r"<(head|script|style|svg|math|code|pre|textarea|template|kbd|samp)\b.*?</\1>", re.S | re.I)
_MATH_RE = re.compile(r"\\\(.*?\\\)|\\\[.*?\\\]|\$\$.*?\$\$", re.S)


def visible_text(text: str) -> str:
    """What a reader sees of a page as words: no head, scripts, code or math (MathJax's \\(...\\) and \\[...\\])."""
    import html as H
    t = re.sub(r"<!--.*?-->", " ", text, flags=re.S)
    t = re.sub(r"<[^>]+>", " ", _HIDDEN_RE.sub(" ", t))
    return _MATH_RE.sub(" ", H.unescape(t))


def tex_leaks(s: str) -> list[str]:
    return [s[max(0, m.start() - 30): m.end() + 10].replace("\n", " ") for m in TEX_LEAK_RE.finditer(s)]


def _head_words(text: str) -> list[str]:
    """The head's words a search engine or a link preview shows: description, Open Graph, Twitter, JSON-LD."""
    import html as H
    head = _head(text)
    out = []
    for m in re.finditer(r"<meta\b[^>]*>", head, re.I):
        tag = m.group(0)
        if re.search(r"\b(name|property)=['\"](description|og:[a-z_]+|twitter:[a-z_]+)['\"]", tag):
            c = re.search(r"\bcontent=(['\"])(.*?)\1", tag, re.S)
            if c and not c.group(2).startswith("http"):
                out.append(H.unescape(c.group(2)))

    def strings(x):
        if isinstance(x, str):
            yield x
        elif isinstance(x, dict):
            for v in x.values():
                yield from strings(v)
        elif isinstance(x, list):
            for v in x:
                yield from strings(v)
    for d in _jsonld(text):
        out.extend(s for s in strings(d) if not s.startswith("http"))
    return out


def test_no_latex_escape_in_any_page_text_or_head() -> None:
    """Target: no LaTeX escape (\\% \\& \\_ \\$ \\# \\, \\ , a tie ~, a tight -- or ---) in any built page's visible
    text, its description, its Open Graph and Twitter tags or its JSON-LD (the owner, 17 Dec: "an escaping problem
    with percent signs in the abstract")."""
    bad = []
    for rel, text in pages():
        for where, words in (("text", [visible_text(text)]), ("head", _head_words(text))):
            for w in words:
                for leak in tex_leaks(w):
                    bad.append(f"{rel} ({where}): …{leak}…")
    assert not bad, f"{len(bad)} LaTeX escapes on {len({b.split(' ')[0] for b in bad})} pages: " + "; ".join(bad[:12])


def _png_size(path: str) -> tuple[int, int]:
    with open(path, "rb") as f:
        head = f.read(24)
    assert head[:8] == b"\x89PNG\r\n\x1a\n", f"{path} is not a PNG"
    return struct.unpack(">II", head[16:24])


def test_the_preview_image_is_1200_by_630_and_the_icons_are_there() -> None:
    assert _png_size(os.path.join(SITE, "og-image.png")) == (1200, 630)
    assert _png_size(os.path.join(SITE, "apple-touch-icon.png")) == (180, 180)
    svg = open(os.path.join(SITE, "favicon.svg"), encoding="utf-8").read()
    ET.fromstring(svg)
    assert svg.lstrip().startswith("<svg") and "viewBox" in svg


def test_the_404_page_carries_the_bar_and_leads_home() -> None:
    text = open(os.path.join(SITE, "404.html"), encoding="utf-8").read()
    assert "<header class='sitebar'>" in text
    assert "href='/index.html'" in text or "href='/'" in text, "the way home is an absolute address (a 404 is served at any depth)"
    assert "href='/site.css'" in text
    assert "noindex" in text


def test_the_feed_lists_the_latest_results_with_their_marks() -> None:
    root = ET.parse(os.path.join(SITE, "feed.xml")).getroot()
    A = "{http://www.w3.org/2005/Atom}"
    assert root.tag == A + "feed"
    assert root.find(A + "title").text
    assert root.find(A + "updated").text
    assert root.find(A + "id").text == SITE_BASE_URL + "/"
    entries = root.findall(A + "entry")
    assert len(entries) >= 20, len(entries)
    dates = []
    for e in entries:
        title = e.find(A + "title").text or ""
        assert re.match(r"\[[LCH] [A-Z]{2,4}-(?:NEW-)?\d+\] \S", title), title
        cid = re.match(r"\[[LCH] ([^\]]+)\]", title).group(1)
        link = e.find(A + "link").get("href")
        assert link == f"{SITE_BASE_URL}/claims/{cid}.html", (title, link)
        assert os.path.isfile(os.path.join(SITE, "claims", cid + ".html")), cid
        dates.append(e.find(A + "updated").text)
    assert dates == sorted(dates, reverse=True), "newest first"
    head = _head(open(os.path.join(SITE, "index.html"), encoding="utf-8").read())
    assert re.search(r"<link\b[^>]*rel=['\"]alternate['\"][^>]*application/atom\+xml", head), "the home page names its feed"


def test_focus_and_less_motion_in_every_stylesheet() -> None:
    for rel in ("site.css", "claims/claims.css", "visuals/lib/deck.css"):
        css = open(os.path.join(SITE, rel), encoding="utf-8").read()
        assert ":focus-visible" in css, rel
        assert "@media (prefers-reduced-motion: reduce)" in css, rel
        assert ".skip-link" in css, rel
    for rel, text in pages():
        if "site.css" in _head(text) or "claims.css" in _head(text) or "deck.css" in _head(text):
            continue
        assert "prefers-reduced-motion" in text and ".skip-link" in text, f"{rel}: no accessibility rules reach it"


CANVAS_PAGES = ("hypercube/index.html", "visuals/modem.html", "proofs.html", "visuals/tick/scene.html",
                "visuals/space-time/scene.html", "visuals/stages/scene.html", "visuals/sixteen/scene.html",
                "visuals/nuclear-chart/scene.html", "visuals/elements/scene.html")
_CANVAS_HASH = ("(function(){return Array.from(document.querySelectorAll('canvas')).map(function(c){"
                "try{return c.toDataURL().length+':'+c.toDataURL().slice(-200);}catch(e){return 'x';}}).join('|');})()")
CANVAS_PAGES += ("status/iaea.html",)   # the status nuclear chart turned, with its decays (18 Dec)


def test_every_canvas_stands_still_for_a_reader_who_asks_for_less_motion() -> None:
    if not BROWSER:
        return
    from check_site_nav import _cdp_session, _eval, _wait_ready
    moving, checked = [], 0
    with _cdp_session(SITE) as (cdp, base):
        assert cdp is not None, base
        cdp.call("Emulation.setEmulatedMedia", {"features": [{"name": "prefers-reduced-motion", "value": "reduce"}]})
        for rel in CANVAS_PAGES:
            if not os.path.isfile(os.path.join(SITE, rel)):
                continue
            cdp.call("Page.navigate", {"url": f"{base}/{rel}"})
            time.sleep(0.3)
            _wait_ready(cdp, settle=0.3)
            time.sleep(1.0)
            a = hashlib.sha1(str(_eval(cdp, _CANVAS_HASH)).encode()).hexdigest()
            time.sleep(1.2)
            b = hashlib.sha1(str(_eval(cdp, _CANVAS_HASH)).encode()).hexdigest()
            checked += 1
            if a != b:
                moving.append(rel)
    assert checked >= 5, checked
    assert not moving, f"still moving under prefers-reduced-motion: {moving}"


_CANVAS_INK = ("(function(){return Array.from(document.querySelectorAll('canvas')).filter(function(c){"
               "var r=c.getBoundingClientRect();return r.width>150&&r.height>40;}).map(function(c){"
               "var d;try{d=c.getContext('2d').getImageData(0,0,c.width,c.height).data;}catch(e){return [c.id,-1];}"
               "var n=0,k=0;for(var i=3;i<d.length;i+=4*13){k++;if(d[i]>0)n++;}return [c.id||'canvas',n/k];});})()")


def test_every_canvas_shows_its_drawing_for_a_reader_who_asks_for_less_motion() -> None:
    """Standing still is not standing blank (17 Dec: "The visuals, the modem part is broken. I see nothing."): under
    prefers-reduced-motion every drawing canvas on the canvas pages carries ink, at least half a per cent of its
    pixels, before the reader presses play."""
    if not BROWSER:
        return
    from check_site_nav import _cdp_session, _eval, _wait_ready
    blank, checked = [], 0
    with _cdp_session(SITE) as (cdp, base):
        assert cdp is not None, base
        cdp.call("Emulation.setEmulatedMedia", {"features": [{"name": "prefers-reduced-motion", "value": "reduce"}]})
        for rel in CANVAS_PAGES:
            if not os.path.isfile(os.path.join(SITE, rel)):
                continue
            cdp.call("Page.navigate", {"url": f"{base}/{rel}"})
            time.sleep(0.3)
            _wait_ready(cdp, settle=0.3)
            time.sleep(1.0)
            for cid, ink in _eval(cdp, _CANVAS_INK) or []:
                checked += 1
                if ink < 0.005:
                    blank.append(f"{rel}#{cid}: {ink:.4f}")
    assert checked >= 5, checked
    assert not blank, f"blank under prefers-reduced-motion: {blank}"


def test_axe_finds_no_serious_or_critical_violation_on_the_sample() -> str | None:
    if not BROWSER:
        return None
    import axe_check
    js = axe_check.find_axe()
    if not js:
        return "expected failure: axe-core is not on this machine (set AXE_JS): the sample was not checked"
    pages_ = [p for p in axe_check.AXE_SAMPLE if os.path.isfile(os.path.join(SITE, p))]
    res = axe_check.run_axe(SITE, pages_, js)
    bad = axe_check.severe(res)
    assert not bad, "; ".join(bad)
    return None


if __name__ == "__main__":
    for i, a in enumerate(sys.argv):
        if a == "--site" and i + 1 < len(sys.argv):
            SITE = os.path.abspath(sys.argv[i + 1])
    sys.exit(run_module(globals()))
