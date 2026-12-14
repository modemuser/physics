#!/usr/bin/env python3
"""Generate site/site.css, the five-door front page site/index.html,
section redirect stubs under site/s/<key>.html, registry/redirects.json stubs,
the holodeck placeholder (when holodeck/ is absent), and site/paper/index.html fallback.
"""
from __future__ import annotations

import argparse
import collections
import glob
import html
import json
import os
import posixpath
import sys

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "src", "python"))

from physics import config  # noqa: E402
from site_common import (  # noqa: E402
    REPO_URL,
    SITE_BASE_URL,
    SITE_CSS,
    SITE_SUBTITLE,
    SITE_TITLE,
    insert_site_nav,
    nav_prefix_for,
    nav_section_for,
    redirect_stub_html,
    site_nav,
    site_version,
    theme_init_script,
    theme_toggle_script,
)


def load_registry_counts(root: str) -> dict[str, int]:
    latest: dict[str, dict] = {}
    for fp in sorted(glob.glob(os.path.join(root, "registry", "results", "*.jsonl"))):
        with open(fp, encoding="utf-8") as f:
            for line in f:
                if not line.strip():
                    continue
                try:
                    r = json.loads(line)
                except ValueError:
                    continue
                latest[r["id"]] = r
    st = collections.Counter(r.get("status") for r in latest.values())
    open_by_kind = collections.Counter(r.get("kind") for r in latest.values() if r.get("status") == "open")
    headlines = json.load(open(os.path.join(root, "registry", "headlines.json"), encoding="utf-8"))
    est = json.load(open(os.path.join(root, "registry", "established.json"), encoding="utf-8"))
    est_st = collections.Counter(d.get("state") for d in est)
    putin_count = sum(1 for s in config.SETTINGS.values() if s.kind == "put in")
    open_debts = open_by_kind["debt"]
    open_questions = open_by_kind["question"]
    open_leads = open_by_kind["lead"]
    open_other = st["open"] - (open_debts + open_questions + open_leads)
    return {
        "total": len(latest),
        "proven": st["proven"],
        "computed": st["computed"],
        "putin": putin_count,
        "open": st["open"],
        "open_debts": open_debts,
        "open_questions": open_questions,
        "open_leads": open_leads,
        "open_other": open_other,
        "sections": len(headlines),
        "established": len(est),
        "est_filled": est_st["filled"],
        "est_part": est_st["part"],
    }


def render_shell(title: str, active: str, body: str, prefix: str = "", narrow: bool = False) -> str:
    cls = "site-wrap site-narrow" if narrow else "site-wrap"
    return (
        "<!DOCTYPE html>\n"
        "<html lang='en'>\n"
        "<head>\n"
        "<meta charset='utf-8'>\n"
        "<meta name='viewport' content='width=device-width, initial-scale=1'>\n"
        f"<title>{html.escape(title)}</title>\n"
        f"{theme_init_script()}\n"
        f"<link rel='stylesheet' href='{prefix}site.css'>\n"
        "</head>\n"
        "<body>\n"
        f"{site_nav(active=active, prefix=prefix)}\n"
        f"<div class='{cls}'>\n"
        f"{body}\n"
        f"<footer class='site-foot'>Base address: <code>{SITE_BASE_URL}/</code> · "
        f"Generated from the repository; never edit pages by hand. · "
        f"<a href='{REPO_URL}'>Source repository</a></footer>\n"
        "</div>\n"
        f"{theme_toggle_script()}\n"
        "</body>\n"
        "</html>\n"
    )


def build_index(root: str, site_dir: str) -> None:
    counts = load_registry_counts(root)
    ver = site_version(root)
    has_holo = os.path.isdir(os.path.join(root, "holodeck"))
    has_nist_sheet = os.path.isfile(os.path.join(root, "sheets", "nist.html"))
    has_questions = os.path.isfile(os.path.join(root, "paper", "questions.tex"))
    has_method = os.path.isfile(os.path.join(root, "METHOD.md"))
    has_made = os.path.isfile(os.path.join(root, "HOW-IT-WAS-MADE.md"))

    read_links = [
        "<a href='note.html'>The note</a>",
        "<a href='letter.html'>The letter</a>",
        "<a href='article.html'>The article</a>",
        "<a href='book.html'>The book</a>",
    ]
    if has_questions:
        read_links.append("<a href='questions.html'>Questions</a>")
    if has_method:
        read_links.append("<a href='method.html'>Method</a>")
    if has_made:
        read_links.append("<a href='how-it-was-made.html'>How it was made</a>")
    read_links.append("<a href='paper/index.html'>PDFs</a>")

    see_desc = (
        "Interactive scenes layered in depth from E8 through E9 to E12."
        if has_holo
        else "Placeholder for the layered holodeck scenes (scheduled for the next step of the site plan)."
    )
    see_links = (
        ["<a href='holodeck/index.html'>Open the holodeck</a>", "<a href='article-illustrated.html'>Illustrated article</a>"]
        if has_holo
        else ["<a href='holodeck/index.html'>See (placeholder)</a>", "<a href='two_stars.html'>Two-body simulation</a>"]
    )

    sheet_links = [
        "<a href='sheets/index.html'>All sheets</a>",
    ]
    if os.path.isfile(os.path.join(root, "sheets", "cheatsheet-unskewed.pdf")):
        sheet_links.append("<a href='sheets/cheatsheet-unskewed.pdf'>Unskewed cheat sheet (PDF)</a>")
    sheet_links.extend([
        "<a href='sheets/cheatsheet.html'>A3 cheat sheets</a>",
        "<a href='sheets/cheatsheet-big.html'>Big sheet (E0–E16)</a>",
    ])
    has_hypercube = os.path.isfile(os.path.join(root, "sheets", "hypercube.html"))
    if has_hypercube:
        sheet_links.append("<a href='sheets/hypercube.html'>The cube of physics</a>")
    if has_nist_sheet:
        sheet_links.append("<a href='sheets/nist.html'>NIST elements sheet</a>")
    hypercube_line = (
        "<p><a href='sheets/hypercube.html'>The cube of physics</a>: the units' four directions as a tesseract; "
        "turn it to see each law on its edge or face.</p>"
        if has_hypercube else ""
    )

    hash_redirects: dict[str, str] = {}
    rp = os.path.join(root, "registry", "redirects.json")
    if os.path.isfile(rp):
        for old_path, target in json.load(open(rp, encoding="utf-8")).items():
            if old_path.startswith(("/index.html#", "/#")):
                frag = old_path.split("#", 1)[1]
                hash_redirects[frag] = target.lstrip("/")
    hash_script = (
        f"<script>(function(){{var h=location.hash.replace(/^#/,'');"
        f"if(!h)return;var m={json.dumps(hash_redirects, separators=(',', ':'))};"
        f"if(m[h])location.replace(m[h]);}})();</script>"
        if hash_redirects
        else ""
    )

    open_sub = f"debts {counts['open_debts']}, questions {counts['open_questions']}, leads {counts['open_leads']}"
    if counts["open_other"] > 0:
        open_sub += f", other {counts['open_other']}"
    body = f"""
<header class="hero">
  <h1>{html.escape(SITE_TITLE)}</h1>
  <p class="lead">{html.escape(SITE_SUBTITLE)}</p>
  <p class="meta-line">Version <code>{html.escape(ver)}</code> · Unreviewed work in progress ·
    <a href="{SITE_BASE_URL}/"><code>{SITE_BASE_URL}/</code></a></p>
</header>

<section class="kpis" aria-label="Registry summary">
  <div class="kpi"><div class="label">Registry records</div><div class="val">{counts['total']}</div><div class="sub">{counts['proven']} proven in Lean · {counts['computed']} computed</div></div>
  <div class="kpi"><div class="label">Put in</div><div class="val">{counts['putin']}</div><div class="sub">settings of kind "put in" in <code>physics.config</code></div></div>
  <div class="kpi"><div class="label">Open items (all sections)</div><div class="val">{counts['open']}</div><div class="sub">all sections: {open_sub}</div></div>
  <div class="kpi"><div class="label">Book sections</div><div class="val">{counts['sections']}</div><div class="sub">{counts['established']} established targets ({counts['est_filled']} filled, {counts['est_part']} part)</div></div>
</section>

<section class="doors doors-five" aria-label="Five doors">
  <article class="door">
    <h2>1. Read</h2>
    <p>One line of argument at four lengths — note, letter, article, and book — built directly from the LaTeX sources with clickable record marks.</p>
    <div class="links">{' · '.join(read_links)}</div>
  </article>

  <article class="door">
    <h2>2. See</h2>
    <p>{see_desc}</p>
    <div class="links">{' · '.join(see_links)}</div>
  </article>

  <article class="door">
    <h2>3. Sheets</h2>
    <p>The A3 cheat sheets and the big E<sub>0</sub>–E<sub>16</sub> sheet generated directly from <code>physics.cheatsheet</code>, plus measured periodic tables.</p>
    {hypercube_line}
    <div class="links">{' · '.join(sheet_links)}</div>
  </article>

  <article class="door">
    <h2>4. Status</h2>
    <p>What the package computes set against IAEA nuclear data, NIST atomic data, and PDG targets, with open problems and per-release trends.</p>
    <div class="links">
      <a href="status/index.html">Status overview</a> ·
      <a href="status/iaea.html">IAEA nuclei</a> ·
      <a href="status/nist.html">NIST atoms</a> ·
      <a href="status/pdg.html">PDG</a>
    </div>
  </article>

  <article class="door">
    <h2>5. Map</h2>
    <p>Every claim, its history over days, its Lean dependency crystal, its verification page, and immovable section addresses.</p>
    <div class="links">
      <a href="one-map.html">One map</a> ·
      <a href="crystal.html">Lean crystal</a> ·
      <a href="claims/index.html">All claims</a> ·
      <a href="s/index.html">Sections</a>
    </div>
  </article>
</section>

<section class="panel">
  <strong>Addresses that never move.</strong> Every claim lives at <code>/claims/&lt;ID&gt;.html</code>, every book section at
  <code>/s/&lt;key&gt;.html</code>, every sheet under <code>/sheets/</code>, and every status chart under <code>/status/</code>.
  All pages are generated by <code>tools/build_site.sh</code>; nothing is edited by hand.
</section>
{hash_script}
"""
    with open(os.path.join(site_dir, "index.html"), "w", encoding="utf-8") as f:
        f.write(render_shell(SITE_TITLE, active="home", body=body))


def _public_text(text: str) -> str:
    import re
    def _spine(m: re.Match[str]) -> str:
        w = m.group(0)
        pl = "s" if w.lower().endswith("s") else ""
        if w.isupper():
            return "BOOK" + ("S" if pl else "")
        return ("Book" if w[0].isupper() else "book") + pl

    def _rope(m: re.Match[str]) -> str:
        w = m.group(0)
        pl = w.lower().endswith("s")
        if w.isupper():
            return "LINES OF WORK" if pl else "LINE OF WORK"
        if w[0].isupper():
            return "Lines of work" if pl else "Line of work"
        return "lines of work" if pl else "line of work"

    text = re.sub(r"\bspines?\b", _spine, text, flags=re.I)
    return re.sub(r"\bropes?\b", _rope, text, flags=re.I)


def build_section_stubs(root: str, site_dir: str) -> int:
    headlines = json.load(open(os.path.join(root, "registry", "headlines.json"), encoding="utf-8"))
    s_dir = os.path.join(site_dir, "s")
    os.makedirs(s_dir, exist_ok=True)
    by_part: dict[str, list[dict]] = collections.OrderedDict()
    count = 0
    for h in headlines:
        key = h.get("key")
        if not key:
            continue
        title = _public_text(h.get("short") or h.get("title") or key)
        part = _public_text(h.get("part") or "Sections")
        by_part.setdefault(part, []).append(h)
        target_rel = f"../book.html#{key}"
        canon = f"{SITE_BASE_URL}/book.html#{key}"
        stub = redirect_stub_html(target_rel, canon, f"{title} — {SITE_TITLE}", f"book section: {title}")
        with open(os.path.join(s_dir, f"{key}.html"), "w", encoding="utf-8") as f:
            f.write(stub)
        count += 1

    parts_html = [
        "<h1>Book sections</h1>",
        f"<p>{count} immovable section addresses (<code>/s/&lt;key&gt;.html</code>), each forwarding to its place in <a href='../book.html'>the book</a>.</p>",
    ]
    for part, items in by_part.items():
        parts_html.append(f"<h2>{html.escape(part)}</h2><table class='data'><thead><tr><th>Id</th><th>Key</th><th>Title</th><th>Says</th></tr></thead><tbody>")
        for h in items:
            key = h["key"]
            title = _public_text(h.get("title") or h.get("short") or key)
            says = _public_text(h.get("says") or "")
            parts_html.append(
                f"<tr><td><code>{html.escape(h.get('id', ''))}</code></td>"
                f"<td><a href='{html.escape(key)}.html'><code>{html.escape(key)}</code></a></td>"
                f"<td><a href='../book.html#{html.escape(key)}'>{html.escape(title)}</a></td>"
                f"<td class='meta-line'>{html.escape(says)}</td></tr>"
            )
        parts_html.append("</tbody></table>")
    with open(os.path.join(s_dir, "index.html"), "w", encoding="utf-8") as f:
        f.write(render_shell(f"Book sections — {SITE_TITLE}", active="map", body="".join(parts_html), prefix="../"))
    return count


def build_redirects(root: str, site_dir: str) -> int:
    rp = os.path.join(root, "registry", "redirects.json")
    if not os.path.isfile(rp):
        return 0
    redirects = json.load(open(rp, encoding="utf-8"))
    count = 0
    for old_path, target in redirects.items():
        if "#" in old_path:
            continue
        clean = old_path.lstrip("/")
        if not clean or clean.endswith("/"):
            clean = clean + "index.html"
        out_path = os.path.join(site_dir, clean)
        os.makedirs(os.path.dirname(out_path), exist_ok=True)
        t_clean = target.lstrip("/")
        depth = clean.count("/")
        rel = ("../" * depth) + t_clean
        canon = f"{SITE_BASE_URL}/{t_clean}"
        stub = redirect_stub_html(rel, canon, f"Redirect -> {target}", target)
        with open(out_path, "w", encoding="utf-8") as f:
            f.write(stub)
        count += 1
    return count


def build_holodeck_placeholder(root: str, site_dir: str) -> None:
    if os.path.isdir(os.path.join(root, "holodeck")):
        return
    hdir = os.path.join(site_dir, "holodeck")
    os.makedirs(hdir, exist_ok=True)
    body = """
<h1>See: the holodeck</h1>
<div class="panel">
  <p><span class="badge">Placeholder</span> The layered interactive scenes (<code>holodeck/</code>) enter the repository in the next step of the site plan.</p>
  <p>Meanwhile you can browse the papers under <a href="../note.html">Read</a>, the cheat sheets under <a href="../sheets/index.html">Sheets</a>,
  the data comparisons under <a href="../status/index.html">Status</a>, and the <a href="../two_stars.html">two-star simulation</a>.</p>
</div>
"""
    with open(os.path.join(hdir, "index.html"), "w", encoding="utf-8") as f:
        f.write(render_shell(f"See: the holodeck — {SITE_TITLE}", active="see", body=body, prefix="../", narrow=True))


def build_paper_index_fallback(root: str, site_dir: str) -> None:
    pdir = os.path.join(site_dir, "paper")
    os.makedirs(pdir, exist_ok=True)
    idx = os.path.join(pdir, "index.html")
    if os.path.isfile(idx) and "class='sitenav'" in open(idx, encoding="utf-8").read():
        return
    # CI's job papers writes a bare listing (no menu) as paper/index.html; it is replaced here by the site's page,
    # which lists the same named PDFs, so every page of the site carries the one menu.
    ver = site_version(root)
    levels = [("note", "Note"), ("letter", "Letter"), ("article", "Article"), ("book", "Book"), ("questions", "Questions")]
    rows = []
    for slug, label in levels:
        pdf_plain = f"{slug}.pdf"
        named = sorted(glob.glob(os.path.join(pdir, f"Exceptional-Universe-{label}-*.pdf")))
        if named:
            pdf_link = f"<a href='{html.escape(os.path.basename(named[-1]))}'>PDF ({html.escape(ver)})</a>"
        elif os.path.isfile(os.path.join(pdir, pdf_plain)):
            pdf_link = f"<a href='{pdf_plain}'>PDF</a>"
        else:
            pdf_link = f"<a href='{REPO_URL}/releases/latest/download/Exceptional-Universe-{label}.pdf'>PDF (latest release)</a>"
        rows.append(f"<li><a href='../{slug}.html'><b>{label}</b> (web page)</a> · {pdf_link}</li>")
    body = (
        f"<h1>{html.escape(SITE_TITLE)}: the papers</h1>"
        f"<p>Version <code>{html.escape(ver)}</code>. Older versions are attached to <a href='{REPO_URL}/releases'>GitHub releases</a>.</p>"
        f"<ul>{''.join(rows)}</ul>"
    )
    with open(idx, "w", encoding="utf-8") as f:
        f.write(render_shell(f"{SITE_TITLE}: the papers", active="read", body=body, prefix="../", narrow=True))


# Pages copied in whole by tools/build_site.sh (made elsewhere, self-contained): the menu is put in here.
# (address in site/, fixed bar?, the page's own CSS to move its fixed parts below the bar)
FRAMED_PAGES = (
    ("holodeck/index.html", False, ""),   # made by holodeck/build_index.py, when the holodeck is in the tree
    ("two_stars.html", True, "#ui{top:calc(var(--sn-h) + 12px)}"),
    ("sims/run1893/two_stars.html", True, "#ui{top:calc(var(--sn-h) + 12px)}"),
)


def frame_copied_pages(site_dir: str) -> int:
    n = 0
    for rel, fixed, css in FRAMED_PAGES:
        path = os.path.join(site_dir, rel)
        if not os.path.isfile(path):
            continue
        raw = open(path, encoding="utf-8").read()
        if "class='sitenav'" in raw:
            continue
        raw = insert_site_nav(raw, active=nav_section_for(rel), prefix=nav_prefix_for(rel), fixed=fixed, extra_css=css)
        with open(path, "w", encoding="utf-8") as f:
            f.write(raw)
        n += 1
    return n


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--root", default=ROOT)
    ap.add_argument("--site", default=None)
    a = ap.parse_args(argv)

    root = os.path.abspath(a.root)
    site_dir = os.path.abspath(a.site or os.path.join(root, "site"))
    os.makedirs(site_dir, exist_ok=True)

    with open(os.path.join(site_dir, "site.css"), "w", encoding="utf-8") as f:
        f.write(SITE_CSS)
    build_index(root, site_dir)
    n_sec = build_section_stubs(root, site_dir)
    n_red = build_redirects(root, site_dir)
    build_holodeck_placeholder(root, site_dir)
    build_paper_index_fallback(root, site_dir)
    frame_copied_pages(site_dir)
    print(f"build_site_pages: index.html, {n_sec} section stubs in s/, {n_red} redirects")
    return 0


if __name__ == "__main__":
    sys.exit(main())
