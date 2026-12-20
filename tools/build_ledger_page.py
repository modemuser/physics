#!/usr/bin/env python3
"""Write site/ledger.html: the ledger, every setting of physics.config once, sorted by how much rests on it.

The owner, 18 Dec: "we talk a lot about the ledger. Where's the ledger on the site? ... It should be more visible.
We don't have to hide anything." And of the first version, a table per kind: "too little explanatory and too much
scrolling of an unsorted list ... some are more important than others ... Tiles for each, and then a nice sorting ...
it could have more of an abstract, like why we need it, why it's good."

The ledger is the package's one list of what is taken as given rather than derived (src/python/physics/config.py: a
Setting has a name, a value, a meaning, a kind, the functions that use it, and where they apply what would remove
it, the test that found it, the targets it reaches, its alternatives; a number also has its price, config.PRICES).
This page reads all of it from the package when it is built and types none of it.

The order is measured, not judged. The dependence run (tools/build_dependence_page.py: its table and its analysis,
not copied) swaps each setting of the kinds it can swap (put in, interpretation, ansatz, numerics) for its
alternatives and counts the tests that turn red, the union over the alternatives. The page has:
  - an abstract of three paragraphs: what the ledger is, why we keep it, how to read the page;
  - the kinds as chips with the package's counts (config.counts_by_kind()), which filter the page, a box that filters
    by name or text, and what each kind is, once;
  - the swappable settings, most red tests first, ties in the ledger's order (the order of config.SETTINGS). THE CUT:
    a setting that turns at least TILE_MIN tests red has a tile (its name, its kind, the count as the headline linked
    to its row on dependence.html, the first sentence of its meaning, its value, its alternatives, what would remove
    it, the last two cut at SENTENCE_LONG characters); every other is one row that opens to the full entry. A swappable setting the run has not swapped says that
    it was added after that run, and stands last among them;
  - the settings with nothing to swap in (given, borrowed, found): no count, so ordered by the number of places that
    use them (len(used_by)), in a group of their own, as rows;
  - the price list by class of number, folded, at the foot.
Every entry has the anchor #<name>; the page's one script opens the entry a link lands on. Without scripts the page
is whole: every entry is in the document, the filter is inert. The face of a tile or row shows a value in readable
form (face_value: a float of more than FACE_DIGITS significant digits rounded and marked, with the closed form the
price gives where it gives a short one); the exact value is in data-value and in the opened entry (show_value).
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
TILE_MIN = 30             # the cut: a swappable setting that turns at least this many tests red has a tile
FACE_DIGITS = 6           # a float on the face of a tile or row: at most this many significant digits
FACE_LONG = 44            # a value on a face: cut after this many characters (the whole of it is in the entry)
FORM_LONG = 24            # a closed form the price gives is shown on a face when it is no longer than this
SENTENCE_LONG = 200       # a tile's sentence: the meaning's first sentence, cut at a word when longer than this
FIXED_KINDS = ("given", "borrowed", "found")   # the kinds with nothing to swap in, as the page marks them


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


def _digits(text: str) -> int:
    """The significant digits of a float as Python prints it."""
    mantissa = text.lower().split("e")[0].replace("-", "").replace(".", "").lstrip("0")
    return len(mantissa)


def _face(v: object) -> str:
    from physics import config
    if isinstance(v, float) and not isinstance(v, config.OfTurn):
        return repr(v) if _digits(repr(v)) <= FACE_DIGITS else f"≈ {v:.{FACE_DIGITS}g}"
    if isinstance(v, (tuple, list)) and not isinstance(v, str):
        return "(" + ", ".join(_face(x) for x in v) + ")"
    if isinstance(v, dict):
        return "{" + ", ".join(f"{_face(k)}: {_face(x)}" for k, x in v.items()) + "}"
    return show_value(v)


def face_value(v: object, name: str | None = None) -> str:
    """A value as the face of a tile or row shows it: as show_value, but a float of more than FACE_DIGITS significant
    digits is rounded to that many and marked as rounded; where the setting's price gives a closed form for such a
    float (not a measured one) and the form is short, the form stands before it ('2 pi (one full turn)'). No form is
    made up here. Cut after FACE_LONG characters."""
    from physics import config
    text = _face(v)
    price = config.PRICES.get(name) if name else None
    if (price is not None and text.startswith("≈") and price.number != "measured" and price.form
            and len(price.form) <= FORM_LONG):
        text = f"{price.form} {text}"
    return text if len(text) <= FACE_LONG else text[:FACE_LONG - 1].rstrip() + "…"


def first_sentence(meaning: str) -> str:
    """A tile's one sentence: the meaning up to its first full stop that ends a sentence (outside brackets, before a
    space and a capital or at the end); cut at a word, with a mark, when longer than SENTENCE_LONG."""
    text = " ".join(meaning.split())
    depth, end = 0, len(text)
    for i, c in enumerate(text):
        depth += (c in "([") - (c in ")]")
        if c == "." and depth <= 0 and (i + 1 == len(text) or re.match(r" [A-Z]", text[i + 1:i + 3])):
            end = i
            break
    return _cut(text[:end].rstrip("."))


def _cut(text: str) -> str:
    """A text for a tile: whole when no longer than SENTENCE_LONG, else cut at a word, with a mark (the whole of it
    is in the tile's full entry)."""
    text = " ".join(text.split())
    if len(text) > SENTENCE_LONG:
        text = text[:SENTENCE_LONG].rsplit(" ", 1)[0].rstrip(",;:(") + " …"
    return text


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


def n_red(name: str, d: dict) -> int:
    """The tests a setting's alternatives turn red in the run; -1 for a setting the run has not swapped."""
    return d["red"].get(name, 0 if name in d["tried"] else -1)


def order(d: dict) -> tuple[list, list, list]:
    """The page's order: the tiles (swappable, at least TILE_MIN tests red), the other swappable settings, the
    settings with nothing to swap in. Swappable: most red tests first, one the run has not swapped last; the others:
    found first, then given, then borrowed, each by the number of places that use it; ties in the ledger's own order."""
    from physics import config
    place = {n: i for i, n in enumerate(config.SETTINGS)}
    swap = sorted((s for s in config.SETTINGS.values() if s.kind in dep.KINDS),
                  key=lambda s: (-n_red(s.name, d), place[s.name]))
    rank = {"found": 0, "given": 1, "borrowed": 2}   # a law since found in the structure stands first
    fixed = sorted((s for s in config.SETTINGS.values() if s.kind not in dep.KINDS),
                   key=lambda s: (rank[s.kind], -len(s.used_by), place[s.name]))
    tiles = [s for s in swap if n_red(s.name, d) >= TILE_MIN]
    return tiles, swap[len(tiles):], fixed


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
    text = sw(f"led.class_{c.number}") + (f", {c.form}" if c.form else "")
    if c.machine is not None:
        text += "; " + sw("led.price_machine", machine=show_value(c.machine))
    if c.record:
        text += f" ({c.record})"
    return _note("led.price", marks_for_tests(_e(text), bare=True))


def kind_mark(kind: str) -> str:
    """A kind's mark: the dependence page's own shape and colour for the kinds it swaps; a hollow shape for the kinds
    with nothing to swap in."""
    if kind in dep.KINDS:
        return dep._kind_svg(kind)
    shape = ("<circle cx='6' cy='6' r='4'/>", "<rect x='2.2' y='2.2' width='7.6' height='7.6'/>",
             "<path d='M6 1.2L10.8 6L6 10.8L1.2 6Z'/>")[FIXED_KINDS.index(kind)]
    return f"<svg class='dep-k led-k' viewBox='0 0 12 12' aria-hidden='true'>{shape}</svg>"


def kind_tag(kind: str) -> str:
    return f"<span class='led-tag' data-kind='{_e(kind)}'>{kind_mark(kind)}{_e(kind)}</span>"


def reach_words(name: str, kind: str, d: dict, n_users: int, tile: bool = False) -> str:
    """What rests on a setting, as its face says it: the tests its alternatives turn red, linked to its row on the
    dependence page (a tile: the number as the headline); for a swappable setting the run has not swapped, that it
    was added after that run; for a setting with nothing to swap in, the number of places that use it."""
    if kind not in dep.KINDS:
        words = sw_html("led.users_one" if n_users == 1 else "led.users", n=n_users)
        return f"<span class='led-reach' data-users='{n_users}'>{words}</span><!--/reach-->"
    n = n_red(name, d)
    if n < 0:
        return f"<span class='led-reach'>{sw_html('led.dep_new', run=d['run'])}</span><!--/reach-->"
    href = f"{dep.PAGE}#{_e(dep.row_id(name)) if name in d['red'] else FALLBACK}"
    if tile:
        words = f"<b class='led-n'>{n}</b> {sw_html('led.tile_red_one' if n == 1 else 'led.tile_red')}"
    else:
        words = sw_html("led.dep_quiet") if n == 0 else sw_html("led.dep_red_one" if n == 1 else "led.dep_red", n=n)
    return f"<span class='led-reach' data-red='{n}'><a href='{href}'>{words}</a></span><!--/reach-->"


def _src(s, line: int) -> str:
    return mark_sources([{"url": f"{REPO_URL}/blob/main/{CONFIG_REL}#L{line}", "title": f"config · {s.name}"}])


def _val(s) -> str:
    """A setting's value on a face: readable there, exact in data-value."""
    return (f"<span class='led-val' data-value='{_e(show_value(s.value))}'><code>{_e(face_value(s.value, s.name))}"
            "</code></span><!--/val-->")


def _entry(s, line: int, tile: bool) -> str:
    """The full entry, what an opened tile or row shows: the meaning, the exact value, the alternatives, what would
    remove it, the test that found it, the targets it reaches, its price, its users and its own line of the code
    (a tile has that beside its name)."""
    notes = [_note("led.value", f"<span class='led-exact'>{_folded(show_value(s.value))}</span><!--/exact-->")]
    if s.alternatives:
        notes.append(_note("led.alts", " ".join(_folded(show_value(x)) for x in s.alternatives)))
    if s.to_find:
        notes.append(_note("led.to_find", marks_for_tests(_e(s.to_find), bare=True)))
    if s.found_by:
        notes.append(_note("led.found_by", mark_tests([s.found_by])))
    if s.reaches:
        notes.append(_note("led.reaches", mark_tests(list(s.reaches))))
    notes.append(_price(s.name))
    if s.used_by:
        notes.append(_note("led.used_by", mark_sources([_user(u) for u in s.used_by])))
    if not tile:
        notes.append(_note("led.source", _src(s, line)))
    return (f"<div class='led-entry'><p class='led-mean'>{marks_for_tests(_e(s.meaning), bare=True)}</p>"
            f"{''.join(notes)}</div>")


def tile(s, line: int, d: dict) -> str:
    facts = [(sw_html("led.value"), _val(s))]
    if s.alternatives:
        facts.append((sw_html("led.alts"), " ".join(
            f"<span class='led-alt'><code>{_e(face_value(x))}</code></span><!--/alt-->" for x in s.alternatives)))
    if s.to_find:
        facts.append((sw_html("led.to_find"), marks_for_tests(_e(_cut(s.to_find)), bare=True)))
    dl = "".join(f"<div><dt>{k}</dt><dd>{v}</dd></div>" for k, v in facts)
    return (f"<article class='led-tile led-set' id='{_e(s.name)}' data-kind='{_e(s.kind)}' data-group='swap'>"
            f"<p class='led-head'><span class='led-name'><code class='nm'>{_e(s.name)}</code> {_src(s, line)}</span>"
            f"{kind_tag(s.kind)}</p>"
            f"<p class='led-big'>{reach_words(s.name, s.kind, d, len(s.used_by), tile=True)}</p>"
            f"<p class='led-what'>{marks_for_tests(_e(first_sentence(s.meaning)), bare=True)}</p>"
            f"<dl class='led-facts'>{dl}</dl>"
            f"<details class='led-more'><summary>{sw_html('led.entry')}</summary>{_entry(s, line, True)}"
            f"</details><!--/led-more--></article><!--/led-set-->\n")


def row(s, line: int, d: dict) -> str:
    group = "swap" if s.kind in dep.KINDS else "fixed"
    return (f"<details class='led-row led-set' id='{_e(s.name)}' data-kind='{_e(s.kind)}' data-group='{group}'>"
            f"<summary><span class='led-name'><code class='nm'>{_e(s.name)}</code></span>{kind_tag(s.kind)}"
            f"{_val(s)}{reach_words(s.name, s.kind, d, len(s.used_by))}</summary>"
            f"{_entry(s, line, False)}</details><!--/led-set-->\n")


def filter_bar() -> str:
    """The kinds as chips with the package's counts, the box that filters by text, and what each kind is, once."""
    from physics import config
    counts = config.counts_by_kind()
    chips = [f"<button type='button' class='led-chip' data-kind='' data-n='{sum(counts.values())}'"
             f" aria-pressed='true'>{sw_html('led.f_all')} <b>{sum(counts.values())}</b></button>"]
    chips += [f"<button type='button' class='led-chip' data-kind='{_e(k)}' data-n='{n}' aria-pressed='false'"
              f" title='{sw_html(f'led.kind_{_slug(k)}')}'>{kind_mark(k)}{_e(k)} <b>{n}</b></button>"
              for k, n in counts.items()]
    kinds = "".join(f"<div><dt>{kind_tag(k)}</dt><dd>{sw_html(f'led.kind_{_slug(k)}')}</dd></div>" for k in counts)
    return (f"<div class='led-bar'><div class='led-chips'>{''.join(chips)}</div>"
            f"<input type='search' class='led-search' placeholder='{sw_html('led.f_search')}'"
            f" aria-label='{sw_html('led.f_search')}' hidden></div>\n"
            f"<dl class='led-kinds'>{kinds}</dl>\n<p class='led-none' hidden>{sw_html('led.f_none')}</p>")


# The page's one script: the chips and the box hide the entries that do not match (and a group left empty); a link
# to #<name> opens that entry, lifting the filter if it hides it. Nothing is drawn by it.
SCRIPT = """<script>(function () {
  var bar = document.getElementById('led-filter'); if (!bar) { return; }
  var sets = [].slice.call(document.querySelectorAll('.led-set'));
  var groups = [].slice.call(document.querySelectorAll('.led-group'));
  var chips = [].slice.call(bar.querySelectorAll('.led-chip'));
  var box = bar.querySelector('.led-search'), none = bar.querySelector('.led-none'), kind = '';
  document.documentElement.classList.add('led-js');
  box.hidden = false;
  function apply() {
    var q = box.value.trim().toLowerCase(), shown = 0;
    sets.forEach(function (el) {
      var ok = (!kind || el.getAttribute('data-kind') === kind) && (!q || el.textContent.toLowerCase().indexOf(q) >= 0);
      el.hidden = !ok; shown += ok ? 1 : 0;
    });
    groups.forEach(function (g) {
      g.hidden = ![].some.call(g.querySelectorAll('.led-set'), function (el) { return !el.hidden; });
    });
    chips.forEach(function (c) { c.setAttribute('aria-pressed', String(c.getAttribute('data-kind') === kind)); });
    none.hidden = shown > 0;
  }
  chips.forEach(function (c) {
    c.addEventListener('click', function () { kind = c.getAttribute('data-kind'); apply(); });
  });
  box.addEventListener('input', apply);
  function land() {
    var id = decodeURIComponent(location.hash.replace(/^#/, '')), el = id && document.getElementById(id);
    if (!el || !el.classList.contains('led-set')) { return; }
    if (el.hidden) { kind = ''; box.value = ''; apply(); }
    var d = el.tagName === 'DETAILS' ? el : el.querySelector('details');
    if (d) { d.open = true; }
    el.scrollIntoView();
  }
  window.addEventListener('hashchange', land);
  land();
})();</script>"""


def price_table() -> str:
    from physics import config
    head = (f"<tr><th>{sw_html('led.th_class')}</th><th>{sw_html('led.th_storey')}</th>"
            f"<th class='num'>{sw_html('led.th_n')}</th></tr>")
    body = "".join(f"<tr class='led-price' data-class='{_e(c)}' data-n='{n}'><td>{sw_html(f"led.class_{c}")}</td>"
                   f"<td>{_e(config.STOREY_OF_CLASS[c])}</td><td class='num'>{n}</td></tr>"
                   for c in config.NUMBER_CLASSES
                   for n in [sum(1 for p in config.PRICES.values() if p.number == c)])
    return (f"<div class='table-scroll'><table class='data dep-t led-prices'><thead>{head}</thead>"
            f"<tbody>{body}</tbody></table></div>")


def _code(rel: str) -> str:
    return f"<a href='{_e(REPO_URL + '/blob/main/' + rel)}'><code>{_e(rel)}</code></a>"


def _words(*keys: str, **vals) -> str:
    """A paragraph of several sentences, each one site word: a site word is one short sentence."""
    return " ".join(sw_html(k, **vals) for k in keys)


def render() -> str:
    from physics import config
    d = dependence()
    lines = _lines()
    link = dep._H(f"<a href='{dep.PAGE}'>{sw_html('nav.dependence')}</a>")
    tiles, rest, fixed = order(d)
    body = f"""
<header class="hero">
  <h1>{sw_html('led.title')}</h1>
  <div class='led-abstract'>
  <p class="lead">{_words('led.abs_what_1', 'led.abs_what_2')} {sw_html('led.lead_measured')}</p>
  <p>{_words('led.abs_why_1', 'led.abs_why_2', 'led.abs_why_3')} {dep._swh('led.lead_dep', dependence=link)}</p>
  <p>{_words('led.abs_read_1', 'led.abs_read_2', 'led.abs_read_3', run=d['run'])}</p>
  </div>
</header>

<section id='led-filter' class='led-filter'>
<p class="meta-line">{sw_html('led.meta', n=len(config.SETTINGS), n_kinds=len(config._VALID_KINDS))}</p>
{filter_bar()}
</section>

<section id='reach' class='led-group' data-n-tiles='{len(tiles)}' data-tile-min='{TILE_MIN}'>
<h2>{sw_html('led.sec_reach')}</h2>
<p class="dep-cap">{sw_html('led.cap_reach', n=len(tiles), min=TILE_MIN)}</p>
<div class='led-tiles'>
{''.join(tile(s, lines[s.name], d) for s in tiles)}</div>
</section>

<section id='rest' class='led-group'>
<h2>{sw_html('led.sec_rest')}</h2>
<p class="dep-cap">{sw_html('led.cap_rest', n=len(rest))}</p>
<div class='led-rows'>
{''.join(row(s, lines[s.name], d) for s in rest)}</div>
</section>

<section id='fixed' class='led-group'>
<h2>{sw_html('led.sec_fixed')}</h2>
<p class="dep-cap">{_words('led.cap_fixed_1', 'led.cap_fixed_2', n=len(fixed))}</p>
<div class='led-rows'>
{''.join(row(s, lines[s.name], d) for s in fixed)}</div>
</section>

<section id='price'>
<details class='led-fold'><summary>{sw_html('led.sec_price')}</summary>
<p class="dep-cap">{sw_html('led.cap_price', n_priced=len(config.PRICES), n_measured=len(config.measured_reals()))}</p>
{price_table()}
</details>
</section>

<section id='code' class="page-foot">
<h2>{sw_html('led.sec_code')}</h2>
<ul>
  <li>{sw_html('led.code_src')} {_code(CONFIG_REL)}</li>
  <li>{sw_html('led.code_gen')} {_code('tools/build_ledger_page.py')}</li>
</ul>
</section>
{SCRIPT}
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
