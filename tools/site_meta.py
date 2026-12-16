#!/usr/bin/env python3
"""The standard pieces of a good site, laid over the built pages (the last step of tools/build_site.sh).

Every page that is not a redirect gets, from what the page itself says (its <title>, its lead, its author line):
  - a meta description (the page's lead: the first paragraph before its first section, or a claim's statement;
    50 to 160 characters), Open Graph and a Twitter card with the site's one preview image (og-image.png), its
    canonical public address (SITE_BASE_URL), theme-color, the favicon and the touch icon, the feed's address;
  - a skip link to the main content, the first thing the keyboard reaches (its look: site_common.A11Y_CSS);
  - the article, the letter and the note: schema.org ScholarlyArticle JSON-LD (author from the page's author line,
    datePublished the date of the commit the site is built from).
Then the site-wide files: robots.txt, sitemap.xml (every page at its canonical address, but the Visuals' embedded
pieces and the 404 page), feed.xml (Atom: the latest results, each title with its claim mark), 404.html,
favicon.svg (the tesseract, the hypercube page's own figure), and apple-touch-icon.png and og-image.png from
tools/site_assets/ (made by tools/site_icons.py from the built hypercube page in headless Chrome).

Idempotent: the head block sits between <!-- site-meta --> markers and is replaced; a page is written only when it
changes. decorate() is also called by tools/claim_pages.py, so the claim pages are written once, already whole.

    python tools/site_meta.py [--site site]
"""
from __future__ import annotations

import argparse
import html
import json
import os
import re
import subprocess
import sys
import time

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from site_common import SITE_BASE_URL, SITE_SUBTITLE, SITE_TITLE  # noqa: E402
from site_words import sw  # noqa: E402

ASSETS = os.path.join(ROOT, "tools", "site_assets")
OG_IMAGE = "og-image.png"
OG_SIZE = (1200, 630)
THEME_LIGHT, THEME_DARK = "#fdfcfa", "#141518"   # --sn-bg of the two themes (site_common.SITE_NAV_CSS)
PAPERS = ("article.html", "letter.html", "note.html")
ARTICLE_PAGES = PAPERS + ("book.html", "questions.html", "answers.html")
FEED_ENTRIES = 40
FEED_MARK = {"proven": "L", "computed": "C", "by-hand": "H"}   # the papers' marks: L Lean, C computed, H by hand
BEGIN, END = "<!-- site-meta -->", "<!-- /site-meta -->"
SKIP_ID = "main-content"
REDIRECT_RE = re.compile(r"http-equiv=['\"]refresh['\"]", re.I)
EMBEDDED_RE = re.compile(r"^visuals/[^/]+/")
DESC_MIN, DESC_MAX = 50, 160

# The favicon: the tesseract as the hypercube page draws it in its standard view (a cube inside a cube, corners
# joined), white on the site's link blue.
FAVICON_SVG = """<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 32 32">
<rect width="32" height="32" rx="6" fill="#1e4b82"/>
<g fill="none" stroke="#fdfcfa" stroke-width="1.7" stroke-linejoin="round" stroke-linecap="round">
<rect x="5.5" y="5.5" width="21" height="21"/>
<rect x="11.5" y="11.5" width="9" height="9"/>
<path d="M5.5 5.5 11.5 11.5M26.5 5.5 20.5 11.5M5.5 26.5 11.5 20.5M26.5 26.5 20.5 20.5"/>
</g>
</svg>
"""

_TEX = {"alpha": "α", "omega": "ω", "theta": "θ", "eta": "η", "phi": "φ", "chi": "χ", "rho": "ρ", "lambda": "λ",
        "pi": "π", "sin": "sin", "tanh": "tanh", "cos": "cos", "to": "→", "times": "×", "le": "≤", "ge": "≥"}


def canonical(rel: str) -> str:
    rel = rel.replace(os.sep, "/")
    if rel == "index.html":
        return SITE_BASE_URL + "/"
    if rel.endswith("/index.html"):
        return f"{SITE_BASE_URL}/{rel[:-len('index.html')]}"
    return f"{SITE_BASE_URL}/{rel}"


def is_redirect(text: str) -> bool:
    return bool(REDIRECT_RE.search(text[:4000]))


def _tex_to_text(s: str) -> str:
    def inline(m: re.Match) -> str:
        t = m.group(1)
        t = re.sub(r"\\([A-Za-z]+)", lambda k: _TEX.get(k.group(1), ""), t)
        return re.sub(r"[{}_^\\]", "", t)
    s = re.sub(r"\\\((.*?)\\\)", inline, s)
    return re.sub(r"\$([^$]+)\$", inline, s)


def _text(fragment: str) -> str:
    f = re.sub(r"<(script|style|svg)\b.*?</\1>", " ", fragment, flags=re.S | re.I)
    f = re.sub(r"<math\b.*?</math>", lambda m: re.sub(r"<[^>]+>", "", m.group(0)), f, flags=re.S)
    f = re.sub(r"<sup[^>]*>.*?</sup>", "", f, flags=re.S) if "class='fn" in f else f
    f = re.sub(r"<[^>]+>", " ", f)
    t = " ".join(_tex_to_text(html.unescape(f)).split())
    return re.sub(r"\s+([,.;:)])", r"\1", t).replace("( ", "(")


def _clip(t: str, n: int = DESC_MAX) -> str:
    if len(t) <= n:
        return t
    cut = t[: n - 1]
    sp = cut.rfind(" ")
    if sp > n * 0.6:
        cut = cut[:sp]
    return cut.rstrip(" ,;:–—-") + "…"


def page_title(text: str) -> str:
    m = re.search(r"<title>(.*?)</title>", text, re.S | re.I)
    return " ".join(html.unescape(m.group(1)).split()) if m else SITE_TITLE


def short_title(title: str) -> str:
    for sep in (" — ", " - "):
        suffix = sep + SITE_TITLE
        if title.endswith(suffix) and title != suffix:
            return title[: -len(suffix)]
    return title


def _body(text: str) -> str:
    b = re.search(r"<body\b[^>]*>", text)
    return text[b.end():] if b else text


_SKIP_P = re.compile(r"\bclass=['\"][^'\"]*\b(subnav|breadcrumb|author|page-action|mute|date|version|subtitle|hero-subtitle)\b")


def describe(rel: str, text: str) -> str:
    """The page's own lead, 50 to 160 characters."""
    body = _body(text)
    cands: list[str] = []
    if rel.startswith("claims/") and rel != "claims/index.html":
        h1 = re.search(r"<h1\b[^>]*>(.*?)</h1>", body, re.S)
        if h1:
            cands.append(_text(re.sub(r"<span class=['\"]id['\"]>.*?</span>", "", h1.group(1))))
    lead = body
    h2 = re.search(r"<h2\b", body)
    if h2:
        lead = body[: h2.start()]
    for zone in (lead, body):
        for m in re.finditer(r"<p\b([^>]*)>(.*?)</p>", zone, re.S):
            if _SKIP_P.search(m.group(1)):
                continue
            t = _text(m.group(2))
            if len(t) >= DESC_MIN and "\\" not in t:
                cands.append(t)
                break
        if len(cands) > (1 if rel.startswith("claims/") and rel != "claims/index.html" else 0):
            break
    sub = re.search(r"<p\b[^>]*class=['\"][^'\"]*(hero-subtitle|deck-caption|lead)[^'\"]*['\"][^>]*>(.*?)</p>", body, re.S)
    if sub:
        cands.append(_text(sub.group(2)))
    cands.append(f"{short_title(page_title(text))}: {SITE_SUBTITLE}")
    for c in cands:
        if len(c) >= DESC_MIN:
            return _clip(c)
    return _clip(f"{short_title(page_title(text))}. {SITE_TITLE}: {SITE_SUBTITLE}")


def author_line(text: str) -> str:
    a = re.search(r"<p class=['\"]author['\"]>(.*?)(?:<br|</p>)", text, re.S)
    return " ".join(html.unescape(re.sub(r"<[^>]+>", "", a.group(1))).split()) if a else ""


_BUILD_DATE: str | None = None


def build_date() -> str:
    """The date of the commit the site is built from (the same on every build of it)."""
    global _BUILD_DATE
    if _BUILD_DATE is None:
        try:
            _BUILD_DATE = subprocess.run(["git", "-C", ROOT, "log", "-1", "--format=%cs"], capture_output=True,
                                         text=True, check=True).stdout.strip()
        except Exception:
            _BUILD_DATE = ""
        if not re.fullmatch(r"\d{4}-\d{2}-\d{2}", _BUILD_DATE or ""):
            _BUILD_DATE = time.strftime("%Y-%m-%d", time.gmtime())
    return _BUILD_DATE


def scholarly_jsonld(rel: str, text: str, desc: str) -> str:
    who = author_line(text)
    name = who.split(",")[0].strip()
    d = {
        "@context": "https://schema.org",
        "@type": "ScholarlyArticle",
        "headline": _clip(short_title(page_title(text)), 110),
        "name": page_title(text),
        "description": desc,
        "datePublished": build_date(),
        "dateModified": build_date(),
        "url": canonical(rel),
        "image": f"{SITE_BASE_URL}/{OG_IMAGE}",
        "inLanguage": "en",
        "isPartOf": {"@type": "WebSite", "name": SITE_TITLE, "url": SITE_BASE_URL + "/"},
    }
    if name:
        d["author"] = {"@type": "Person", "name": name, "url": SITE_BASE_URL + "/"}
    return ("<script type='application/ld+json'>" + json.dumps(d, ensure_ascii=False).replace("</", "<\\/")
            + "</script>")


def head_block(rel: str, text: str) -> str:
    title = short_title(page_title(text))
    desc = describe(rel, text)
    url = canonical(rel)
    img = f"{SITE_BASE_URL}/{OG_IMAGE}"
    pre = "/" if rel == "404.html" else "../" * rel.count("/")   # a 404 is served at any depth
    e = lambda s: html.escape(s, quote=True)
    kind = "article" if rel in ARTICLE_PAGES or rel.startswith("book/") or (rel.startswith("claims/") and rel != "claims/index.html") else "website"
    lines = [
        BEGIN,
        f"<meta name='description' content='{e(desc)}'>",
        f"<link rel='canonical' href='{e(url)}'>",
        f"<meta name='theme-color' content='{THEME_LIGHT}' media='(prefers-color-scheme: light)'>",
        f"<meta name='theme-color' content='{THEME_DARK}' media='(prefers-color-scheme: dark)'>",
        f"<link rel='icon' href='{pre}favicon.svg' type='image/svg+xml'>",
        f"<link rel='apple-touch-icon' href='{pre}apple-touch-icon.png'>",
        f"<link rel='alternate' type='application/atom+xml' title='{e(sw('feed.title'))}' href='{pre}feed.xml'>",
        f"<meta property='og:type' content='{kind}'>",
        f"<meta property='og:site_name' content='{e(SITE_TITLE)}'>",
        f"<meta property='og:title' content='{e(title)}'>",
        f"<meta property='og:description' content='{e(desc)}'>",
        f"<meta property='og:url' content='{e(url)}'>",
        f"<meta property='og:image' content='{e(img)}'>",
        f"<meta property='og:image:width' content='{OG_SIZE[0]}'>",
        f"<meta property='og:image:height' content='{OG_SIZE[1]}'>",
        f"<meta property='og:image:alt' content='{e(sw('og.image_alt'))}'>",
        "<meta name='twitter:card' content='summary_large_image'>",
        f"<meta name='twitter:title' content='{e(title)}'>",
        f"<meta name='twitter:description' content='{e(desc)}'>",
        f"<meta name='twitter:image' content='{e(img)}'>",
    ]
    if rel in PAPERS:
        lines.append(scholarly_jsonld(rel, text, desc))
    if "<math display=\"block\"" in text or "<math display='block'" in text or "table-scroll" in text:
        lines.append(SCROLL_FOCUS_JS)
    lines.append(END)
    return "\n".join(lines)


# A region that scrolls sideways (a wide equation, a wide table) is reached by the keyboard only when it can take focus:
# give it tabindex=0 when, and only when, it really overflows (axe: scrollable-region-focusable).
SCROLL_FOCUS_JS = (
    "<script>(function(){function f(){document.querySelectorAll('math[display=\"block\"], .table-scroll, .sheet-scroll')"
    ".forEach(function(e){if(e.scrollWidth>e.clientWidth+1){if(!e.hasAttribute('tabindex'))e.setAttribute('tabindex','0');}"
    "else if(e.getAttribute('tabindex')==='0'&&!e.querySelector('a,button,input'))e.removeAttribute('tabindex');});}"
    "if(document.readyState==='loading')document.addEventListener('DOMContentLoaded',f);else f();"
    "window.addEventListener('load',f);window.addEventListener('resize',f);})();</script>"
)

_SKIP_RE = re.compile(r"<a class='skip-link' href='#[\w-]+'>[^<]*</a>\n?")
_BLOCK_RE = re.compile(re.escape(BEGIN) + r".*?" + re.escape(END) + r"\n?", re.S)
_TARGET_RE = re.compile(rf"<div id='{SKIP_ID}' class='skip-target' tabindex='-1'></div>\n?")


def _skip_target(body: str) -> tuple[str, str]:
    """(body with a target, the target's id): the page's <main>, else a mark just after the bars."""
    m = re.search(r"<main\b([^>]*)>", body)
    if m:
        idm = re.search(r"\bid=['\"]([\w-]+)['\"]", m.group(1))
        if idm:
            return body, idm.group(1)
        tag = f"<main id='{SKIP_ID}'{m.group(1)}>"
        return body[: m.start()] + tag + body[m.end():], SKIP_ID
    pos = 0
    bar = re.search(r"<header class=['\"]sitebar[^>]*>.*?</header>\n?", body, re.S)
    if bar:
        pos = bar.end()
        sub = re.match(r"\s*<div class=['\"]subbar[^>]*><div class=['\"]subbar-in['\"]>.*?</div></div>\n?", body[pos:], re.S)
        if sub:
            pos += sub.end()
    return body[:pos] + f"<div id='{SKIP_ID}' class='skip-target' tabindex='-1'></div>\n" + body[pos:], SKIP_ID


def decorate(rel: str, text: str) -> str:
    """The page with its head block and skip link (the same page again when run twice)."""
    if is_redirect(text):
        return text
    text = _BLOCK_RE.sub("", text)
    text = _SKIP_RE.sub("", text)
    text = _TARGET_RE.sub("", text)
    hi = text.find("</head>")
    if hi < 0:   # a page written without <head> (the browser makes one): after its <title>
        t = re.search(r"</title>\n?", text, re.I) or re.search(r"<meta charset=[^>]*>\n?", text, re.I)
        if not t:
            return text
        hi = t.end()
    text = text[:hi] + head_block(rel, text) + "\n" + text[hi:]
    b = re.search(r"<body\b[^>]*>\n?", text)
    start = b.end() if b else text.find("<header class='sitebar'")
    if start < 0:
        return text
    body, tid = _skip_target(text[start:])
    link = f"<a class='skip-link' href='#{tid}'>{html.escape(sw('nav.skip'))}</a>\n"
    return text[:start] + link + body


def _pages(site: str):
    for d, dirs, files in os.walk(site):
        dirs.sort()
        for f in sorted(files):
            if f.endswith(".html"):
                p = os.path.join(d, f)
                yield os.path.relpath(p, site).replace(os.sep, "/"), p


def page_404() -> str:
    from build_site_pages import render_shell
    body = (f"<h1>{html.escape(sw('missing.title'))}</h1>\n"
            f"<p>{html.escape(sw('missing.lead'))}</p>\n"
            f"<p><a href='/index.html'>{html.escape(sw('missing.home'))}</a> · "
            f"<a href='/claims/index.html'>{html.escape(sw('nav.claims'))}</a></p>")
    page = render_shell(f"{sw('missing.title')} — {SITE_TITLE}", "", body, prefix="/", narrow=True)
    return page.replace("<meta charset='utf-8'>", "<meta charset='utf-8'>\n<meta name='robots' content='noindex'>", 1)


def _records() -> dict[str, dict]:
    recs = {}
    folder = os.path.join(ROOT, "registry", "results")
    for f in sorted(os.listdir(folder)):
        if f.endswith(".jsonl"):
            for line in open(os.path.join(folder, f), encoding="utf-8"):
                line = line.strip()
                if line:
                    r = json.loads(line)
                    recs[r["id"]] = r
    return recs


def _num(rid: str) -> int:
    m = re.search(r"(\d+)$", rid)
    return int(m.group(1)) if m else 0


def feed_xml(site: str) -> str:
    """Atom: the latest results (Lean, computed, by hand) whose claim page is built, newest first; each title carries
    its mark as the papers write it, [L CRY-n]; the title text is the claim page's own (its public words)."""
    rows = []
    for rid, r in _records().items():
        mark = FEED_MARK.get(r.get("status", ""))
        date = r.get("date", "")
        if not mark or not re.fullmatch(r"\d{4}-\d{2}-\d{2}", date) or r.get("superseded") or r.get("corrected_by"):
            continue
        p = os.path.join(site, "claims", rid + ".html")
        if not os.path.isfile(p):
            continue
        rows.append((date, _num(rid), rid, mark, p))
    rows.sort(reverse=True)
    e = lambda s: html.escape(s, quote=True)
    entries = []
    for date, _n, rid, mark, p in rows[:FEED_ENTRIES]:
        text = open(p, encoding="utf-8").read()
        if is_redirect(text):
            continue
        h1 = re.search(r"<h1\b[^>]*>(.*?)</h1>", text, re.S)
        title = _clip(_text(re.sub(r"<span class=['\"]id['\"]>.*?</span>", "", h1.group(1))) if h1 else rid, 200)
        url = canonical(f"claims/{rid}.html")
        entries.append(
            "  <entry>\n"
            f"    <title>{e(f'[{mark} {rid}] {title}')}</title>\n"
            f"    <link href='{e(url)}'/>\n"
            f"    <id>{e(url)}</id>\n"
            f"    <updated>{date}T00:00:00Z</updated>\n"
            f"    <summary>{e(describe(f'claims/{rid}.html', text))}</summary>\n"
            "  </entry>")
    updated = (rows[0][0] if rows else build_date()) + "T00:00:00Z"
    return ("<?xml version='1.0' encoding='utf-8'?>\n"
            "<feed xmlns='http://www.w3.org/2005/Atom'>\n"
            f"  <title>{e(SITE_TITLE)}: {e(sw('feed.title'))}</title>\n"
            f"  <subtitle>{e(SITE_SUBTITLE)}</subtitle>\n"
            f"  <link href='{SITE_BASE_URL}/feed.xml' rel='self'/>\n"
            f"  <link href='{SITE_BASE_URL}/'/>\n"
            f"  <id>{SITE_BASE_URL}/</id>\n"
            f"  <updated>{updated}</updated>\n"
            f"  <author><name>{e(SITE_TITLE)}</name><uri>{SITE_BASE_URL}/</uri></author>\n"
            + "\n".join(entries) + "\n</feed>\n")


def _write(path: str, text: str | bytes) -> bool:
    mode = "b" if isinstance(text, bytes) else ""
    try:
        with open(path, "r" + mode, **({} if mode else {"encoding": "utf-8"})) as f:
            if f.read() == text:
                return False
    except OSError:
        pass
    with open(path, "w" + mode, **({} if mode else {"encoding": "utf-8"})) as f:
        f.write(text)
    return True


def build(site: str) -> dict:
    t0 = time.monotonic()
    os.makedirs(site, exist_ok=True)
    _write(os.path.join(site, "404.html"), decorate("404.html", page_404()))
    _write(os.path.join(site, "favicon.svg"), FAVICON_SVG)
    for name in (OG_IMAGE, "apple-touch-icon.png"):
        src = os.path.join(ASSETS, name)
        if os.path.isfile(src):
            _write(os.path.join(site, name), open(src, "rb").read())
        else:
            print(f"site_meta: {src} missing (tools/site_icons.py makes it)", file=sys.stderr)
    n = written = 0
    urls = []
    for rel, p in _pages(site):
        text = open(p, encoding="utf-8", errors="replace").read()
        if is_redirect(text):
            continue
        n += 1
        if _write(p, decorate(rel, text)):
            written += 1
        if rel != "404.html" and not EMBEDDED_RE.match(rel):
            urls.append(canonical(rel))
    _write(os.path.join(site, "sitemap.xml"),
           "<?xml version='1.0' encoding='utf-8'?>\n<urlset xmlns='http://www.sitemaps.org/schemas/sitemap/0.9'>\n"
           + "".join(f"  <url><loc>{html.escape(u)}</loc></url>\n" for u in sorted(urls)) + "</urlset>\n")
    _write(os.path.join(site, "robots.txt"), f"User-agent: *\nAllow: /\n\nSitemap: {SITE_BASE_URL}/sitemap.xml\n")
    _write(os.path.join(site, "feed.xml"), feed_xml(site))
    return {"pages": n, "written": written, "sitemap": len(urls), "seconds": round(time.monotonic() - t0, 1)}


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--site", default=os.path.join(ROOT, "site"))
    a = ap.parse_args(argv)
    st = build(a.site)
    print(f"site_meta: {st['pages']} pages ({st['written']} written), sitemap {st['sitemap']} addresses, "
          f"robots.txt, feed.xml, 404.html, icons; {st['seconds']} s")
    return 0


if __name__ == "__main__":
    sys.exit(main())
