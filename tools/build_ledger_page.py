#!/usr/bin/env python3
"""Write site/ledger.html: the ledger, every setting of physics.config listed once with its kind.

The owner, 18 Dec: "we talk a lot about the ledger. Where's the ledger on the site? ... It should be more visible.
We don't have to hide anything." The ledger is the package's one list of what is taken as given rather than derived
(src/python/physics/config.py: a Setting has a name, a value, a meaning, a kind, the functions that use it, and where
they apply what would remove it, the test that found it, the targets it reaches, its alternatives; a number also has
its price, config.PRICES). This page reads all of it from the package when it is built and types none of it:
the counts by kind (config.counts_by_kind(), what config.ledger() prints), the price list by class of number, then
one table per kind in the ledger's own order. A row is a setting: its name (the row's anchor, #<name>) with an [S]
mark on its own line of config.py, its value now (show_value), what it is, its alternatives, and from the dependence
run (tools/build_dependence_page.py: its table and its analysis, not copied) how many tests turn red when the setting
is swapped, linked to its row on dependence.html; a setting the run does not cover says so.
Every word the page shows comes from paper/site-words.tex (keys led.*).

    python3 tools/build_ledger_page.py [--site site]
"""
from __future__ import annotations

import argparse
import html
import os
import pathlib
import re
import sys
import time
from fractions import Fraction

sys.dont_write_bytecode = True
ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "src" / "python"))

from build_site_pages import render_shell  # noqa: E402
from site_common import REPO_URL, SRC_REL, mark_sources, mark_tests, marks_for_tests, nav_section_for, section_line  # noqa: E402
from site_words import sw, sw_html  # noqa: E402
import build_dependence_page as dep  # noqa: E402  (the dependence run: its table, its analysis, its rows' anchors)

PAGE = "ledger.html"
CONFIG_REL = SRC_REL + "/config.py"
LONG = 64                 # a value longer than this is folded: its head shown, the whole of it one click away
FALLBACK = "near"         # the dependence page's section for a setting of the run that has no row there


# ---- the data -------------------------------------------------------------------------------------------------------

def show_value(v: object) -> str:
    """A setting's value as the page shows it: a fraction as a/b, a part of the turn in words, a float as Python
    prints it (the shortest text that reads back to the same number), tuples and tables with their items shown the
    same way; text as it is."""
    from physics import config
    if isinstance(v, config.OfTurn):
        return sw("led.of_turn", part=show_value(v.part))
    if isinstance(v, Fraction):
        return f"{v.numerator}/{v.denominator}" if v.denominator != 1 else str(v.numerator)
    if isinstance(v, str):
        return v
    if isinstance(v, (tuple, list)):
        return "(" + ", ".join(show_value(x) for x in v) + ")"
    if isinstance(v, dict):
        return "{" + ", ".join(f"{show_value(k)}: {show_value(x)}" for k, x in v.items()) + "}"
    return config.format_setting_value(v)


def _lines() -> dict[str, int]:
    """Each setting's own line of config.py: where its name is given."""
    out: dict[str, int] = {}
    with open(ROOT / CONFIG_REL, encoding="utf-8") as f:
        for i, line in enumerate(f, 1):
            m = re.match(r"\s*name=\"(\w+)\",", line)
            if m and m.group(1) not in out:
                out[m.group(1)] = i
    return out


def _user(dotted: str) -> str:
    """A user of a setting ('observer.atoms.lamb.recoil') as the source mark takes it: its module's file and the
    function in it."""
    parts = dotted.split(".")
    base = ROOT / SRC_REL
    for i in range(len(parts), 0, -1):
        rel = "/".join(parts[:i])
        for cand in (rel + ".py", rel + "/__init__.py"):
            if (base / cand).is_file():
                return cand + (f"::{parts[i]}" if i < len(parts) else "")
    return "/".join(parts) + ".py"


def dependence() -> dict:
    """The dependence run as this page needs it: the run's number, each setting's count of red tests (those with a
    row on the dependence page), and the settings the run tried."""
    data = dep.load()
    a = dep.analyse(data)
    red = {r["setting"]: r["total"] for r in a["rows"]}
    red.update({r["setting"]: 0 for r in a["quiet"]})
    return {"run": data["_run"], "red": red, "tried": {m["setting"] for m in data["settings"]}}


# ---- drawing --------------------------------------------------------------------------------------------------------

def _e(s: object) -> str:
    return html.escape(str(s), quote=True)


def _slug(kind: str) -> str:
    return kind.replace(" ", "_")


def _folded(text: str) -> str:
    """A value as code; a long one folded, its head on the line and the whole of it under it when opened."""
    if len(text) <= LONG:
        return f"<code>{_e(text)}</code>"
    return (f"<details class='led-long'><summary><code>{_e(text[:LONG - 1])}…</code></summary>"
            f"<code>{_e(text)}</code></details>")


def _note(key: str, inner: str) -> str:
    return f"<span class='led-note'>{sw_html(key)} {inner}</span>"


def _price(name: str) -> str:
    from physics import config
    c = config.PRICES.get(name)
    if c is None:
        return ""
    text = c.number + (f", {c.form}" if c.form else "")
    if c.machine is not None:
        text += "; " + sw("led.price_machine", machine=show_value(c.machine))
    if c.record:
        text += f" ({c.record})"
    return _note("led.price", marks_for_tests(_e(text), bare=True))


def _dep_cell(name: str, kind: str, d: dict) -> str:
    if name in d["red"]:
        n = d["red"][name]
        words = sw_html("led.dep_quiet") if n == 0 else sw_html("led.dep_red_one" if n == 1 else "led.dep_red", n=n)
        return f"<td class='led-dep' data-red='{n}'><a href='{dep.PAGE}#{_e(dep.row_id(name))}'>{words}</a></td>"
    if name in d["tried"]:
        return f"<td class='led-dep' data-red='0'><a href='{dep.PAGE}#{FALLBACK}'>{sw_html('led.dep_quiet')}</a></td>"
    return f"<td class='led-dep'>{sw_html('led.dep_new' if kind in dep.KINDS else 'led.dep_out')}</td>"


def _row(s, line: int, with_alts: bool, d: dict) -> str:
    src = mark_sources([{"url": f"{REPO_URL}/blob/main/{CONFIG_REL}#L{line}", "title": f"config · {s.name}"}])
    value = show_value(s.value)
    notes = []
    if s.to_find:
        notes.append(_note("led.to_find", marks_for_tests(_e(s.to_find), bare=True)))
    if s.found_by:
        notes.append(_note("led.found_by", mark_tests([s.found_by])))
    if s.reaches:
        notes.append(_note("led.reaches", mark_tests(list(s.reaches))))
    notes.append(_price(s.name))
    if s.used_by:
        notes.append(_note("led.used_by", mark_sources([_user(u) for u in s.used_by])))
    alts = (f"<td class='led-alts'>{' '.join(_folded(show_value(x)) for x in s.alternatives)}</td>") if with_alts else ""
    return (f"<tr class='led-set' id='{_e(s.name)}' data-kind='{_e(s.kind)}'>"
            f"<td class='led-name'><code class='nm'>{_e(s.name)}</code> {src}</td>"
            f"<td class='led-val' data-value='{_e(value)}'>{_folded(value)}</td>"
            f"<td class='led-what'>{marks_for_tests(_e(s.meaning), bare=True)}{''.join(notes)}</td>"
            f"{alts}{_dep_cell(s.name, s.kind, d)}</tr>")


def kind_section(kind: str, lines: dict[str, int], d: dict) -> str:
    from physics import config
    settings = config.by_kind(kind)
    with_alts = any(s.alternatives for s in settings)
    head = (f"<tr><th>{sw_html('led.th_setting')}</th><th>{sw_html('led.th_value')}</th><th>{sw_html('led.th_what')}</th>"
            + (f"<th>{sw_html('led.th_alts')}</th>" if with_alts else "") + f"<th>{sw_html('led.th_dep')}</th></tr>")
    body = "".join(_row(s, lines[s.name], with_alts, d) for s in settings)
    return (f"\n<section id='kind-{_slug(kind)}' class='led-kind-sec'>\n<h2>{_e(kind)}</h2>\n"
            f"<p class='dep-cap'>{sw_html('led.cap_kind', n=len(settings), what=sw(f'led.kind_{_slug(kind)}'))}</p>\n"
            f"<div class='table-scroll'><table class='data dep-t led-t'><thead>{head}</thead><tbody>{body}</tbody></table></div>\n"
            "</section>\n")


def counts_table() -> str:
    from physics import config
    counts = config.counts_by_kind()
    head = (f"<tr><th>{sw_html('led.th_kind')}</th><th>{sw_html('led.th_kind_what')}</th>"
            f"<th class='num'>{sw_html('led.th_n')}</th></tr>")
    body = "".join(f"<tr class='led-kind' data-kind='{_e(k)}' data-n='{n}'><td><a href='#kind-{_slug(k)}'>{_e(k)}</a></td>"
                   f"<td>{sw_html(f'led.kind_{_slug(k)}')}</td><td class='num'>{n}</td></tr>" for k, n in counts.items())
    total = sum(counts.values())
    foot = (f"<tr class='led-total' data-n='{total}'><td>{sw_html('led.total')}</td><td></td>"
            f"<td class='num'>{total}</td></tr>")
    return (f"<div class='table-scroll'><table class='data dep-t led-counts'><thead>{head}</thead>"
            f"<tbody>{body}{foot}</tbody></table></div>")


def price_table() -> str:
    from physics import config
    head = (f"<tr><th>{sw_html('led.th_class')}</th><th>{sw_html('led.th_storey')}</th>"
            f"<th class='num'>{sw_html('led.th_n')}</th></tr>")
    body = "".join(f"<tr class='led-price' data-class='{_e(c)}' data-n='{n}'><td>{_e(c)}</td>"
                   f"<td>{_e(config.STOREY_OF_CLASS[c])}</td><td class='num'>{n}</td></tr>"
                   for c in config.NUMBER_CLASSES
                   for n in [sum(1 for p in config.PRICES.values() if p.number == c)])
    return (f"<div class='table-scroll'><table class='data dep-t led-prices'><thead>{head}</thead>"
            f"<tbody>{body}</tbody></table></div>")


def _code(rel: str) -> str:
    return f"<a href='{_e(REPO_URL + '/blob/main/' + rel)}'><code>{_e(rel)}</code></a>"


def render() -> str:
    from physics import config
    d = dependence()
    lines = _lines()
    link = dep._H(f"<a href='{dep.PAGE}'>{sw_html('nav.dependence')}</a>")
    sections = "".join(kind_section(k, lines, d) for k in config._VALID_KINDS)
    body = f"""
<header class="hero">
  <h1>{sw_html('led.title')}</h1>
  <p class="lead">{sw_html('led.lead')}</p>
  <p>{sw_html('led.lead_once')} {sw_html('led.lead_measured')}</p>
  <p>{sw_html('led.lead_change')} {dep._swh('led.lead_dep', dependence=link)}</p>
  <p class="meta-line">{sw_html('led.meta', n=len(config.SETTINGS), n_kinds=len(config._VALID_KINDS))}</p>
</header>

<section id="counts">
<h2>{sw_html('led.sec_counts')}</h2>
{counts_table()}
<p class="dep-cap">{sw_html('led.cap_price', n_priced=len(config.PRICES), n_measured=len(config.measured_reals()))}</p>
{price_table()}
<p class="dep-cap">{sw_html('led.cap_dep', run=d['run'])}</p>
</section>
{sections}
<section id="code" class="page-foot">
<h2>{sw_html('led.sec_code')}</h2>
<ul>
  <li>{sw_html('led.code_src')} {_code(CONFIG_REL)}</li>
  <li>{sw_html('led.code_gen')} {_code('tools/build_ledger_page.py')}</li>
</ul>
</section>
"""
    return render_shell(sw("led.title"), active=nav_section_for(PAGE), body=body, narrow=False,
                        subbar=section_line("method", "ledger", prefix=""))


def build(site_dir: str) -> str:
    page = render()
    os.makedirs(site_dir, exist_ok=True)
    path = os.path.join(site_dir, PAGE)
    with open(path, "w", encoding="utf-8") as f:
        f.write(page)
    return path


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--site", default=str(ROOT / "site"))
    a = ap.parse_args(argv)
    t0 = time.time()
    path = build(os.path.abspath(a.site))
    print(f"build_ledger_page: {os.path.relpath(path, ROOT)} in {time.time() - t0:.1f} s")
    return 0


if __name__ == "__main__":
    sys.exit(main())
