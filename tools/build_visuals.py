#!/usr/bin/env python3
"""Visuals: the slideshow of moving pieces, site/visuals/ (16 Dec).

The pieces live in visuals/scenes/<key>/ (scene.html and its data.js) with their shared library in visuals/lib/;
this script copies them into site/visuals/, fills each piece's small navigation, links its record ids to their claim
pages, and writes site/visuals/index.html: the modem first (the machine ticking), then the rest in the book's order.
What was dropped, and why, is in visuals/DROPPED.md; what was translated to today's words in visuals/NOTES.md.
Every piece runs from the static site: no server, no fetch, its data inlined in data.js.

    python tools/build_visuals.py [--site site]
"""
from __future__ import annotations

import argparse
import html
import json
import os
import re
import shutil
import sys

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "tools"))
sys.path.insert(0, os.path.join(ROOT, "src", "python"))

from book_pages import book_href  # noqa: E402
from build_site_pages import render_shell  # noqa: E402
from site_common import A11Y_CSS, nav_section_for, section_line  # noqa: E402
from site_words import sw, sw_html  # noqa: E402

SRC = os.path.join(ROOT, "visuals")
# (scene folder, book section, frame height in px). The modem is first and a link only: visuals/modem.html is built
# by the modem's own page; until it exists the link goes to the earlier modem piece.
MODEM = ("modem", "the-hinge", 0)
PIECES = (
    ("tick", "frames-stack", 760),
    ("space-time", "space-time", 780),
    ("stages", "other-link-sets", 820),
    ("sixteen", "one-generation", 880),
    ("nuclear-chart", "nucleus-in-units-of-e8", 980),
    ("elements", "nucleus-in-units-of-e8", 1100),
)


def _book_order() -> list[str]:
    tex = open(os.path.join(ROOT, "paper", "book.tex"), encoding="utf-8").read()
    return [m.group(1).split("/")[-1] for m in re.finditer(r"\\input\{book/([^}]+)\}", tex)]


def ordered() -> list[tuple[str, str, int]]:
    order = _book_order()
    rest = sorted(PIECES, key=lambda p: (order.index(p[1]), PIECES.index(p)))
    return [MODEM, *rest]


def _claim_ids() -> set[str]:
    ids: set[str] = set()
    rdir = os.path.join(ROOT, "registry", "results")
    for name in os.listdir(rdir):
        if name.endswith(".jsonl"):
            for line in open(os.path.join(rdir, name), encoding="utf-8"):
                m = re.search(r'"id":\s*"([A-Z]+-\d+)"', line)
                if m:
                    ids.add(m.group(1))
    return ids


def _values() -> dict:
    from physics.math.counts import DAY
    from physics.math.e8 import ROOTS, orbits, word
    from physics.machine.tick import tick_matrix
    from physics.data import iaea
    return {"day": DAY, "roots": len(ROOTS), "cox": len(orbits(word(range(1, 9)))), "tr": len(orbits(tick_matrix())), "e8": "E8", "top": "E12",
            "n": len(iaea.ground_states()), "z": len({z for z, _n in iaea.ground_states()})}


def _scene(key: str, sec: str, ids: set[str]) -> str:
    raw = open(os.path.join(SRC, "scenes", key, "scene.html"), encoding="utf-8").read()
    nav = (f'<a href="../index.html#{key}">{sw_html("vis.all")}</a><span class="deck-sep" aria-hidden="true"></span>'
           f'<a href="{book_href(sec, prefix="../../")}">{sw_html("vis.book")}</a>')
    raw = raw.replace("<!--visuals-nav-->", nav)

    def link_ids(m: re.Match) -> str:
        line = m.group(0)
        return re.sub(r"\b(CRY-\d+)\b",
                      lambda k: f'<a href="../../claims/{k.group(1)}.html">{k.group(1)}</a>' if k.group(1) in ids
                      else "", line)
    # record ids are linked only in the status lines (text, not script strings); an id with no claim page goes
    raw = re.sub(r"^\s*<span><strong>.*$", link_ids, raw, flags=re.M)
    return raw


def build(site_dir: str) -> str:
    out = os.path.join(site_dir, "visuals")
    if os.path.isdir(out):   # every piece is rebuilt: a dropped one leaves nothing behind (files such as modem.html stay)
        for name in os.listdir(out):
            if os.path.isdir(os.path.join(out, name)):
                shutil.rmtree(os.path.join(out, name))
    shutil.copytree(os.path.join(SRC, "lib"), os.path.join(out, "lib"))
    with open(os.path.join(out, "lib", "deck.css"), "a", encoding="utf-8") as f:   # the pieces carry no bar: the
        f.write("\n/* the site's accessibility rules (site_common.A11Y_CSS) */\n" + A11Y_CSS)   # skip link, focus, less motion
    ids, vals = _claim_ids(), _values()
    new_modem = os.path.isfile(os.path.join(out, "modem.html"))
    parts = []
    for key, sec, height in ordered():
        if key == MODEM[0] and new_modem:
            target = "modem.html"
        else:
            d = os.path.join(out, key)
            os.makedirs(d, exist_ok=True)
            shutil.copyfile(os.path.join(SRC, "scenes", key, "data.js"), os.path.join(d, "data.js"))
            with open(os.path.join(d, "scene.html"), "w", encoding="utf-8") as f:
                f.write(_scene(key, sec, ids))
            target = f"{key}/scene.html"
        title = sw_html(f"vis.{key}.title", vals)
        frame = "" if key == MODEM[0] else (
            f"<iframe src='{target}' title='{title}' loading='lazy' "
            f"style='width:100%;height:{height}px;border:1px solid rgba(128,128,128,.35);border-radius:6px'></iframe>")
        parts.append(
            f"<section class='piece' id='{key}'>\n<h2>{title}</h2>\n<p>{sw_html(f'vis.{key}.text', vals)}</p>\n"
            f"<p class='small'><a href='{target}'>{sw_html('vis.open')}</a> · "
            f"<a href='{book_href(sec, prefix='../')}'>{sw_html('vis.book')}</a></p>\n{frame}\n</section>")
    body = f"<h1>{sw_html('vis.title')}</h1>\n<p class='lead'>{sw_html('vis.lead')}</p>\n" + "\n".join(parts)
    page = render_shell(sw("vis.title"), active=nav_section_for("visuals/index.html"), body=body, prefix="../",
                        subbar=section_line("tools", "visuals", prefix="../"))
    path = os.path.join(out, "index.html")
    with open(path, "w", encoding="utf-8") as f:
        f.write(page)
    return path


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--site", default=os.path.join(ROOT, "site"))
    a = ap.parse_args(argv)
    path = build(os.path.abspath(a.site))
    print(f"build_visuals: {os.path.relpath(path, ROOT)}: {len(ordered())} pieces")
    return 0


if __name__ == "__main__":
    sys.exit(main())
