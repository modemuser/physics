#!/usr/bin/env python3
"""Write site/dependence.html: which setting of the ledger reaches which part of the package.

The ledger's fuzz run (tools/fuzz_ledger.py) swaps every fuzzable setting of physics.config for each of its
alternatives and runs the tests again. This page reads the run's table (fuzz_ledger.DEFAULT_OUT) at build time and
draws it: a heatmap with a row per setting that turns at least one test red (most first) and a column per part of the
package in the sides' order (physics.sides: math, machine, modem, observer; then laws, collision and the rest); a cell
is the number of distinct tests of that part turned red by any alternative of the setting (the union over its
alternatives). Beside it: the settings that moved nothing, the near misses (a target reached at the price of red
tests) and the free hits, if any. Every word the page shows comes from paper/site-words.tex (keys dep.*).

    python3 tools/build_dependence_page.py [--site site] [--data sims/runNNNN/ledger_fuzz.json]
"""
from __future__ import annotations

import argparse
import ast
import datetime
import html
import json
import math
import os
import pathlib
import subprocess
import sys
import time
from collections import defaultdict
from functools import lru_cache

sys.dont_write_bytecode = True
ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "src" / "python"))

from build_site_pages import render_shell  # noqa: E402
from site_common import REPO_URL, nav_section_for, section_line  # noqa: E402
from site_words import sw, sw_html  # noqa: E402
import fuzz_ledger  # noqa: E402  (the run's tool: its table, its kinds, its noise floor)

PAGE = "dependence.html"
TESTS_DIR = ROOT / "src" / "python" / "physics" / "tests"
AFTER_SIDES = ("laws", "collision")        # the test folders that are no side, in the brief's order
OTHER = "other"                            # a module straight under tests, or any other folder
KINDS = fuzz_ledger.FUZZABLE_KINDS         # put in, interpretation, ansatz, numerics: the mark beside each name
BINS = (1, 2, 5, 16, 64, 256)              # a cell's shade: the first bin whose floor it reaches (powers of four)
INVERT_FROM = 5                            # shades from here on carry their number in the page's background ink


# ---- the data -------------------------------------------------------------------------------------------------------

@lru_cache(maxsize=1)
def _parts() -> tuple[str, ...]:
    """The parts of the package as columns: the sides that are a top folder of physics and of its tests, in
    physics.sides' order, then laws, collision and the rest."""
    from physics import sides
    out = []
    for prefix, side in sides.SIDES.items():
        folder = prefix.split(".", 1)[1] if prefix.count(".") == 1 else ""
        if folder and side == folder and (TESTS_DIR / folder).is_dir():
            out.append(folder)
    return tuple(out) + AFTER_SIDES + (OTHER,)


def parts() -> list[str]:
    """The columns, as a list."""
    return list(_parts())


def part_of(test: str) -> str:
    """The part of a test id 'physics.tests.<part>.<...>::<test>'."""
    seg = test.split("::")[0].split(".")
    known = parts()
    return seg[2] if len(seg) > 3 and seg[2] in known and seg[2] != OTHER else OTHER


def _test_id(red: str) -> str:
    """'physics.tests.x.test_y::test_z (ok -> FAIL)' -> 'physics.tests.x.test_y::test_z'"""
    return red.split(" (")[0]


def _run_date(path: pathlib.Path) -> str:
    """The day the run's table was last committed (else the file's own date)."""
    try:
        day = subprocess.run(["git", "log", "-1", "--format=%cs", "--", str(path)], cwd=ROOT, capture_output=True,
                             text=True, timeout=30).stdout.strip()
    except (OSError, subprocess.SubprocessError):
        day = ""
    d = datetime.date.fromisoformat(day) if day else datetime.date.fromtimestamp(path.stat().st_mtime)
    return f"{d.day} {d.strftime('%B %Y')}"


def load(path: str | os.PathLike | None = None) -> dict:
    """The run's table with where it came from (_path, _run, _date)."""
    p = pathlib.Path(path or fuzz_ledger.DEFAULT_OUT)
    data = json.loads(p.read_text(encoding="utf-8"))
    data["_path"] = str(p.resolve().relative_to(ROOT)) if p.resolve().is_relative_to(ROOT) else p.name
    data["_run"] = p.parent.name.removeprefix("run")
    data["_date"] = _run_date(p)
    return data


def analyse(data: dict) -> dict:
    """Rows of the heatmap (sorted), the settings that moved nothing, the near misses and the free hits."""
    ps = parts()
    meta = {m["setting"]: m for m in data["settings"]}
    singles: dict[str, list[dict]] = defaultdict(list)
    for r in data["singles"]:
        singles[r["setting"]].append(r)
    rows, quiet, near, free = [], [], [], []
    for name, m in meta.items():
        alts = singles.get(name, [])
        red = {_test_id(t) for r in alts for t in r["red"]}
        reached = {t for r in alts for t in r["reached"]}
        moved = {k for r in alts for k, v in r.get("deltas", {}).items() if abs(v) >= fuzz_ledger.DELTA_MIN}
        tried = [(r["alt_str"], len({_test_id(t) for t in r["red"]}), len(r["reached"])) for r in alts]
        per_part: dict[str, set[str]] = defaultdict(set)
        for t in red:
            per_part[part_of(t)].add(t)
        for r in alts:
            n_red = len({_test_id(t) for t in r["red"]})
            if r["reached"] and n_red:
                near.append({"setting": name, "alt": r["alt_str"], "reached": sorted(r["reached"]), "red": n_red})
            elif r["reached"]:
                free.append({"setting": name, "alt": r["alt_str"], "reached": sorted(r["reached"])})
        row = {"setting": name, "kind": m["kind"], "default": m.get("default_str", ""), "tried": tried,
               "cells": {p: len(per_part.get(p, ())) for p in ps}, "total": len(red), "reached": len(reached),
               "moved": len(moved)}
        if red:
            rows.append(row)
        elif not reached:
            quiet.append(row)
    rows.sort(key=lambda r: (-r["total"], -r["reached"], r["setting"]))
    quiet.sort(key=lambda r: (-r["moved"], r["setting"]))
    near.sort(key=lambda r: (-len(r["reached"]), r["red"], r["setting"], r["alt"]))
    math_red = {_test_id(t) for r in data["singles"] for t in r["red"] if part_of(_test_id(t)) == ps[0]}
    every = [r["setting"] for r in rows if all(r["cells"][p] for p in ps)]
    return {"parts": ps, "rows": rows, "quiet": quiet, "near": near, "free": free, "every": every,
            "n_math": len(math_red), "n_slack": sum(1 for r in quiet if not r["moved"])}


@lru_cache(maxsize=None)
def _defined(module: str) -> frozenset[str] | None:
    """The functions a test module defines today (None when the module is gone)."""
    p = ROOT / "src" / "python" / (module.replace(".", "/") + ".py")
    if not p.is_file():
        return None
    tree = ast.parse(p.read_text(encoding="utf-8"))
    return frozenset(n.name for n in ast.walk(tree) if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)))


def stands_today(test: str) -> bool:
    """A red test of the run still stands where the run found it (its module, and its function in it)."""
    module, _, fn = test.partition("::")
    names = _defined(module)
    return names is not None and (fn == "<module>" or fn in names)


def moved_since(data: dict) -> dict:
    """How many of the run's red tests no longer stand where the run found them, in all and in the first part."""
    red = {_test_id(t) for r in data["singles"] for t in r["red"]}
    first = parts()[0]
    moved = [t for t in red if not stands_today(t)]
    return {"n_red": len(red), "n_moved": len(moved), "n_moved_math": sum(1 for t in moved if part_of(t) == first)}


def ledger_now(data: dict) -> list[str]:
    """The fuzzable settings of today's ledger that the run has not tried."""
    from physics import config
    tried = {m["setting"] for m in data["settings"]}
    return [s.name for s in config.DEFAULTS.values() if s.kind in KINDS and s.name not in tried]


# ---- drawing --------------------------------------------------------------------------------------------------------

def _e(s: object) -> str:
    return html.escape(str(s), quote=True)


def _bin(n: int) -> int:
    return max(i + 1 for i, floor in enumerate(BINS) if n >= floor) if n else 0


def _kind_mark(kind: str, x: float, y: float, r: float = 4.2) -> str:
    """The kind of a setting as a shape and a colour: circle, square, diamond, triangle."""
    k = KINDS.index(kind) if kind in KINDS else len(KINDS) - 1
    cls = f"dep-kind k{k}"
    if k == 0:
        return f"<circle class='{cls}' cx='{x:.1f}' cy='{y:.1f}' r='{r:.1f}'/>"
    if k == 1:
        return f"<rect class='{cls}' x='{x - r + .5:.1f}' y='{y - r + .5:.1f}' width='{2 * r - 1:.1f}' height='{2 * r - 1:.1f}'/>"
    if k == 2:
        return f"<path class='{cls}' d='M{x:.1f} {y - r - .6:.1f}L{x + r + .6:.1f} {y:.1f}L{x:.1f} {y + r + .6:.1f}L{x - r - .6:.1f} {y:.1f}Z'/>"
    return f"<path class='{cls}' d='M{x:.1f} {y - r:.1f}L{x + r:.1f} {y + r * .8:.1f}L{x - r:.1f} {y + r * .8:.1f}Z'/>"


def _alts(tried: list[tuple[str, int, int]]) -> str:
    return "; ".join(sw("dep.alt_count", alt=a, n=n, reached=k) for a, n, k in tried)


def heatmap(a: dict) -> tuple[str, int]:
    """The heatmap as SVG (and its natural width): a group a row, a group a cell carrying its count."""
    ps, rows = a["parts"], a["rows"]
    char = 6.65                                           # the mono face at 11px, a character's advance
    lab_w = math.ceil(max(len(r["setting"]) for r in rows) * char) + 8
    mark_x = lab_w + 8
    x0 = lab_w + 18
    cw, rh, gap = 32, 16, 2
    extra = [sw("dep.col_all"), sw("dep.col_reached")]
    head_h = math.ceil(max(len(s) for s in ps + extra) * 6.3) + 12
    width = x0 + cw * (len(ps) + 2) + 10
    height = head_h + rh * len(rows) + 6
    xs = {p: x0 + i * cw for i, p in enumerate(ps)}
    x_all, x_reach = x0 + len(ps) * cw + 6, x0 + (len(ps) + 1) * cw + 6
    out = [f"<svg class='dep' viewBox='0 0 {width} {height}' role='img' aria-labelledby='dep-fig-t' "
           f"xmlns='http://www.w3.org/2000/svg'><title id='dep-fig-t'>{sw_html('dep.fig_label')}</title>"]
    for p in ps:
        cx = xs[p] + cw / 2 + 4
        out.append(f"<text class='colhead' x='{cx:.1f}' y='{head_h - 6}' transform='rotate(-90 {cx:.1f} {head_h - 6})'>{_e(p)}</text>")
    for i, lab in enumerate(extra):
        cx = (x_all, x_reach)[i] + cw / 2 + 4
        out.append(f"<text class='colhead ex' x='{cx:.1f}' y='{head_h - 6}' transform='rotate(-90 {cx:.1f} {head_h - 6})'>{_e(lab)}</text>")
    sep = x0 + len(ps) * cw + 3
    out.append(f"<line class='sep' x1='{sep}' x2='{sep}' y1='{head_h - 2}' y2='{height - 4}'/>")
    for j, r in enumerate(rows):
        y = head_h + j * rh
        s = r["setting"]
        alts = _alts(r["tried"])
        out.append(f"<g class='row' data-setting='{_e(s)}'>")
        out.append(f"<g><title>{_e(sw('dep.row_title', setting=s, kind=r['kind'], default=r['default'], n=r['total'], alts=alts))}</title>"
                   f"<rect class='rowhit' x='0' y='{y + 1}' width='{lab_w + 14}' height='{rh - gap}'/>"
                   f"<text class='rowlab' x='{lab_w}' y='{y + rh / 2 + 4:.1f}' text-anchor='end'>{_e(s)}</text>"
                   f"{_kind_mark(r['kind'], mark_x, y + rh / 2)}</g>")
        for p in ps:
            n = r["cells"][p]
            b = _bin(n)
            cls = f"h{b}" if b else "bg"
            num = (f"<text class='num{' inv' if b >= INVERT_FROM else ''}' x='{xs[p] + cw / 2:.1f}' y='{y + rh / 2 + 3.5:.1f}' "
                   f"text-anchor='middle'>{n}</text>") if n else ""
            out.append(f"<g class='cell' data-setting='{_e(s)}' data-part='{_e(p)}' data-n='{n}'>"
                       f"<title>{_e(sw('dep.cell_title', setting=s, part=p, n=n, alts=alts))}</title>"
                       f"<rect class='{cls}' x='{xs[p] + 1}' y='{y + 1}' width='{cw - gap}' height='{rh - gap}'/>{num}</g>")
        out.append(f"<text class='num ex' x='{x_all + cw / 2:.1f}' y='{y + rh / 2 + 3.5:.1f}' text-anchor='middle'>{r['total']}</text>")
        out.append(f"<g class='reach' data-setting='{_e(s)}' data-n='{r['reached']}'>"
                   f"<title>{_e(sw('dep.reach_title', setting=s, n=r['reached']))}</title>"
                   f"<rect class='rowhit' x='{x_reach + 1}' y='{y + 1}' width='{cw - gap}' height='{rh - gap}'/>"
                   + (f"<text class='num' x='{x_reach + cw / 2:.1f}' y='{y + rh / 2 + 3.5:.1f}' text-anchor='middle'>{r['reached']}</text>"
                      if r["reached"] else "") + "</g>")
        out.append("</g>")
    out.append("</svg>")
    return "".join(out), width


def legend() -> str:
    marks = "".join(f"<span><svg viewBox='0 0 12 12' aria-hidden='true'>{_kind_mark(k, 6, 6, 4.6)}</svg>{_e(k)}</span>"
                    for k in KINDS)
    floors = list(BINS) + [None]
    def span(i: int) -> str:
        top = floors[i + 1]
        return f"{BINS[i]}+" if top is None else (str(BINS[i]) if top - 1 == BINS[i] else f"{BINS[i]}–{top - 1}")
    scale = "".join(f"<span><i class='h{i + 1}'></i>{span(i)}</span>" for i in range(len(BINS)))
    return (f"<p class='dep-legend'><span>{sw_html('dep.kind_legend')}</span>{marks}</p>"
            f"<p class='dep-legend dep-scale'>{scale}</p>")


def _code(rel: str) -> str:
    return f"<a href='{_e(REPO_URL + '/blob/main/' + rel)}'><code>{_e(rel)}</code></a>"


def table_alt(a: dict) -> str:
    """The heatmap's counts as a plain table (the text alternative)."""
    ps = a["parts"]
    head = (f"<tr><th>{sw_html('dep.th_setting')}</th><th>{sw_html('dep.th_kind')}</th>"
            + "".join(f"<th class='num'>{_e(p)}</th>" for p in ps)
            + f"<th class='num'>{sw_html('dep.col_all')}</th><th class='num'>{sw_html('dep.col_reached')}</th></tr>")
    body = "".join(f"<tr><td><code class='nm'>{_e(r['setting'])}</code></td><td>{_e(r['kind'])}</td>"
                   + "".join(f"<td class='num'>{r['cells'][p] or ''}</td>" for p in ps)
                   + f"<td class='num'>{r['total']}</td><td class='num'>{r['reached'] or ''}</td></tr>" for r in a["rows"])
    return (f"<details class='dep-table'><summary>{sw_html('dep.table_summary')}</summary>"
            f"<div class='table-scroll'><table class='data dep-t'><thead>{head}</thead><tbody>{body}</tbody></table></div>"
            "</details>")


def quiet_table(a: dict) -> str:
    head = (f"<tr><th>{sw_html('dep.th_setting')}</th><th>{sw_html('dep.th_kind')}</th>"
            f"<th>{sw_html('dep.th_default')}</th><th class='num'>{sw_html('dep.th_moved')}</th></tr>")
    body = "".join(f"<tr class='quiet' data-setting='{_e(r['setting'])}'><td><code class='nm'>{_e(r['setting'])}</code></td>"
                   f"<td>{_e(r['kind'])}</td><td><code>{_e(r['default'])}</code></td>"
                   f"<td class='num'>{r['moved'] if r['moved'] else sw_html('dep.slack')}</td></tr>" for r in a["quiet"])
    return f"<div class='table-scroll'><table class='data dep-t'><thead>{head}</thead><tbody>{body}</tbody></table></div>"


def near_table(a: dict) -> str:
    head = (f"<tr><th>{sw_html('dep.th_setting')}</th><th>{sw_html('dep.th_alt')}</th>"
            f"<th class='num'>{sw_html('dep.th_reached')}</th><th class='num'>{sw_html('dep.th_red')}</th></tr>")
    body = "".join(f"<tr class='near' data-setting='{_e(r['setting'])}' data-alt='{_e(r['alt'])}' "
                   f"data-reached='{len(r['reached'])}' data-red='{r['red']}'><td><code class='nm'>{_e(r['setting'])}</code></td>"
                   f"<td><code>{_e(r['alt'])}</code></td>"
                   f"<td class='num' title='{_e('; '.join(t.removeprefix('physics.tests.') for t in r['reached']))}'>{len(r['reached'])}</td>"
                   f"<td class='num'>{r['red']}</td></tr>" for r in a["near"])
    return f"<div class='table-scroll'><table class='data dep-t'><thead>{head}</thead><tbody>{body}</tbody></table></div>"


def free_list(a: dict) -> str:
    if not a["free"]:
        return f"<p class='dep-cap'>{sw_html('dep.free_none')}</p>"
    items = "".join(f"<li class='free' data-setting='{_e(r['setting'])}'><code>{_e(r['setting'])}</code> = "
                    f"<code>{_e(r['alt'])}</code>: {len(r['reached'])}</li>" for r in a["free"])
    return f"<p class='dep-cap'>{sw_html('dep.free_some', n_free=len(a['free']))}</p><ul>{items}</ul>"


def render(data: dict) -> str:
    a = analyse(data)
    svg, width = heatmap(a)
    new = ledger_now(data)
    ledger_line = (sw_html("dep.ledger_new", n_new=len(new), names=", ".join(new)) if new else sw_html("dep.ledger_same"))
    tool = "tools/fuzz_ledger.py"
    mv = moved_since(data)
    moved_line = (f"<p class='dep-cap' data-moved='{mv['n_moved']}'>"
                  f"{sw_html('dep.moved_since', n_math=a['n_math'], **mv)}</p>") if mv["n_moved"] else ""
    folder = os.path.dirname(data["_path"])
    body = f"""
<header class="hero">
  <h1>{sw_html('dep.title')}</h1>
  <p class="lead">{sw_html('dep.lead')}</p>
  <p>{sw_html('dep.lead_method')}</p>
  <p class="meta-line">{sw_html('dep.run_line', run=data['_run'], date=data['_date'], n_settings=len(data['settings']),
                                   n_alts=len(data['singles']), n_modules=len(data.get('baseline', {})))}
  {ledger_line} {sw_html('dep.rerun')} <code>PYTHONPATH=src/python python {tool} --pairs</code></p>
</header>

<section id="map">
<h2>{sw_html('dep.sec_map')}</h2>
<p class="dep-cap">{sw_html('dep.cap_map', n_lb=len(a['rows']))}</p>
<p class="dep-cap">{sw_html('dep.cap_cell')} {sw_html('dep.cap_reached')}</p>
{legend()}
<figure class="dep-fig" style="--dep-w: {width}px">{svg}</figure>
{table_alt(a)}
<p class="dep-cap">{sw_html('dep.every_part', names=', '.join(a['every']))}</p>
<p class="dep-cap">{sw_html('dep.math_line', n_math=a['n_math'])}</p>
{moved_line}
</section>

<section id="quiet">
<h2>{sw_html('dep.sec_quiet')}</h2>
<p class="dep-cap">{sw_html('dep.cap_quiet', n_quiet=len(a['quiet']))} {sw_html('dep.cap_slack', n_slack=a['n_slack'])}</p>
{quiet_table(a)}
</section>

<section id="near">
<h2>{sw_html('dep.sec_near')}</h2>
<p class="dep-cap">{sw_html('dep.cap_near')}</p>
{near_table(a)}
{free_list(a)}
</section>

<section id="code">
<h2>{sw_html('dep.sec_code')}</h2>
<ul>
  <li>{sw_html('dep.code_run')} {_code(tool)}</li>
  <li>{sw_html('dep.code_data')} {_code(data['_path'])}, {_code(folder + '/ledger_fuzz.md')}, {_code(folder + '/relations.md')}, {_code(folder + '/lab_notes.md')}</li>
  <li>{sw_html('dep.code_gen')} {_code('tools/build_dependence_page.py')}</li>
</ul>
</section>
"""
    return render_shell(sw("dep.title"), active=nav_section_for(PAGE), body=body, narrow=False,
                        subbar=section_line("tools", "dependence", prefix=""))


def build(site_dir: str, data_path: str | None = None) -> str:
    page = render(load(data_path))
    os.makedirs(site_dir, exist_ok=True)
    path = os.path.join(site_dir, PAGE)
    with open(path, "w", encoding="utf-8") as f:
        f.write(page)
    return path


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--site", default=str(ROOT / "site"))
    ap.add_argument("--data", default=None)
    a = ap.parse_args(argv)
    t0 = time.time()
    path = build(os.path.abspath(a.site), a.data)
    print(f"build_dependence_page: {os.path.relpath(path, ROOT)} in {time.time() - t0:.1f} s")
    return 0


if __name__ == "__main__":
    sys.exit(main())
