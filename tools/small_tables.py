"""The Tables page as many small tables (Tom, 16 Dec): each answers one question and fits on a screen (about fifteen
rows, two to four columns, every row linking its claim or its test). Every cell is read from the package, the registry
or the book's .tex at build time; nothing here types a value.

    tables(root, site_dir)  -> [Table], in the page's order
    old_sheet_rows()        -> {row id: label}: every row of the three old sheets (By subject, One-page table,
                               Machine view), which stay as the full reference
    covered(tables)         -> the old rows the small tables show
    LEFT_OUT                -> old rows left out on purpose, each with its reason

The coverage test (tools/test_small_tables.py) is a target: every old row in a small table or in LEFT_OUT.
"""
from __future__ import annotations

import html
import os
import re
import sys
from dataclasses import dataclass, field

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "src", "python"))

from site_common import REPO_URL  # noqa: E402
from site_words import sw  # noqa: E402

MAX_ROWS = 15
TESTS_URL = REPO_URL + "/blob/main/src/python/physics/tests/"
CONFIG_URL = REPO_URL + "/blob/main/src/python/physics/config.py"
GROUPS = ("laws", "numbers", "three-sides", "storeys", "dictionary", "clocks", "ledger", "not-reached", "data")


class Tex(str):
    """A cell written in TeX (formulas between $...$): rendered to MathML with the book's pandoc pass."""


@dataclass
class Link:
    """A plain-text cell that links somewhere (the book section a law is derived in)."""
    text: str
    href: str


@dataclass
class Row:
    cells: list                 # str (plain text) or Tex
    href: str                   # the claim's or the test's address: the first cell links it
    title: str = ""


@dataclass
class Table:
    group: str                  # one of GROUPS
    key: str                    # the table's id on the page
    question: str               # its heading: the one question it answers
    headers: list
    rows: list
    covers: set = field(default_factory=set)   # old sheet rows it shows (ids of old_sheet_rows)
    note: str = ""              # a plain line under the table (where it comes from)


def _h(key: str) -> list[str]:
    return [x.strip() for x in sw(key).split("·")]


def _part(i: int, n: int) -> str:
    return (" " + sw("tb.part", i=i, n=n)) if n > 1 else ""


def _test_href(spec: str) -> str:
    """'observer/test_x.py::test_y' or 'physics.tests.observer.test_x::test_y' -> its file on GitHub."""
    spec = spec.removeprefix("test:")
    path, _, _fn = spec.partition("::")
    if not path.endswith(".py"):
        path = path.removeprefix("physics.tests.").replace(".", "/") + ".py"
    return TESTS_URL + path


def _chunks(rows: list, n: int = MAX_ROWS) -> list[list]:
    k = max(1, -(-len(rows) // n))
    size = -(-len(rows) // k)
    return [rows[i:i + size] for i in range(0, len(rows), size)]


# ---- the old sheets' rows: what the small tables must cover ------------------------------------------------------------

def old_sheet_rows() -> dict[str, str]:
    from physics.observer.sheets import cheatsheet as C
    from physics.observer.sheets import machine_sheet as M, rotation_sheet as R, views_sheet as V
    out: dict[str, str] = {}
    for n in C.SERIES:
        out[f"series:E{n}"] = f"By subject, the E series: E{n}"
    for k in C.ROWS:
        out[f"concept:{k}"] = f"By subject and One-page table, concepts: {k}"
    for k in C.THINGS:
        out[f"thing:{k}"] = f"By subject, things: {k}"
    for k in C.CONSTANTS:
        out[f"constant:{k}"] = f"By subject and One-page table, constants: {k}"
    for _g, rs in C.BIG_GROUPS:
        for r in rs:
            if r not in C.ROWS and r not in C.CONSTANTS:
                out[f"big:{r}"] = f"One-page table: {r}"
    for c, _b in M.CONCEPTS:
        out[f"machine:{c}"] = f"Machine view, the machine: {c}"
    for c in V.corners():
        for lw in c.laws:
            out[f"law:{lw}"] = f"Machine view, the views: {lw}"
    for b in V.in_between():
        out[f"law:{b.law}"] = f"Machine view, in-between laws: {b.law}"
    for q in R.quantities():
        out[f"quantity:{q.name}"] = f"Machine view, the rotation: {q.name}"
    for w in R.universe():
        out[f"universe:{w.name}"] = f"Machine view, the universe in Planck units: {w.name}"
    return out


def _left_out() -> dict[str, str]:
    from physics.observer.sheets import rotation_sheet as R
    why = "the rotation's SI dimensions of a unit, bookkeeping and no claim: kept whole in Machine view"
    return {f"quantity:{q.name}": why for q in R.quantities()}


LEFT_OUT = _left_out


def covered(tables: list[Table]) -> set[str]:
    return set().union(*(t.covers for t in tables)) if tables else set()


# ---- 1. the laws reached ---------------------------------------------------------------------------------------------

def laws_rows(root: str, prefix: str = "../") -> tuple[list[Row], list[set]]:
    """The laws the package reaches, one Row each (law, the book section it is derived in, how it is held), and the
    old sheet rows each covers. prefix: the way from the page to the site's root ("../" on Tables, "" on the home page);
    the one source of the laws table, wherever it is shown."""
    import build_scoreboard
    from book_pages import book_href
    from physics.observer.sheets import views_sheet as V
    data = build_scoreboard.build_laws_and_observations_data(root)["laws"]
    entries = [e for ch in data["chapters"] for e in ch["entries"] if e.get("fill_slug") in ("whole", "part-proven", "computed")]
    view_laws = {lw for c in V.corners() for lw in c.laws} | {b.law for b in V.in_between()}
    rows, covers = [], []
    for e in entries:
        held = e["fill_label"] + (" · Lean" if e.get("lean_url") else "") + (" · tested" if e.get("tests") else "")
        derived_in = Link(e.get("section_short") or e["section"], book_href(e["section"], prefix))   # the book section
        rows.append(Row([e["name"], derived_in, held], f"{prefix}claims/{e['id']}.html", e["id"]))
        covers.append({f"law:{lw}" for lw in view_laws
                       if re.search(r"\b" + re.escape(lw.lower()) + r"\b", e["name"].lower())})
    return rows, covers


def laws_table(root: str, prefix: str = "") -> Table:
    """The laws table whole, in one piece (the home page shows it once; Tables splits it to fit a screen)."""
    rows, covers = laws_rows(root, prefix)
    return Table("laws", "laws", sw("tb.q_laws"), _h("tb.h_laws"), rows, set().union(*covers) if covers else set(),
                 sw("tb.n_laws"))


def _laws_tables(root: str) -> list[Table]:
    rows, covers = laws_rows(root, "../")
    out = []
    parts = _chunks(list(zip(rows, covers)))
    for i, part in enumerate(parts):
        out.append(Table("laws", f"laws-{i + 1}", sw("tb.q_laws") + _part(i + 1, len(parts)), _h("tb.h_laws"),
                         [r for r, _ in part], set().union(*(c for _, c in part)), sw("tb.n_laws")))
    return out


# ---- 2. the numbers --------------------------------------------------------------------------------------------------

def _fmt(x: float | None) -> str:
    if x is None:
        return "—"
    return f"{x:.6g}"


def _numbers_tables() -> list[Table]:
    from physics.observer import scoreboard as S
    picked = [r for r in S.table() if r.klass in ("within error", "close", "missed")
              and (r.dataset in ("CODATA", "Planck") or (r.dataset == "PDG" and r.klass == "within error"))]
    picked.sort(key=lambda r: abs(r.sigma) if r.sigma is not None else float("inf"))
    rows = []
    for r in picked[:MAX_ROWS]:
        dev = (f"{r.sigma:+.3g} σ" if r.sigma is not None else f"{r.relative:+.2g} relative" if r.relative is not None else "—")
        what = r.quantity or r.name
        rows.append(Row([what, f"{_fmt(r.ours)} · {_fmt(r.compared if r.compared is not None else r.measured)} ({r.dataset})", dev, r.klass],
                        _test_href(r.test) if r.test else "../status/index.html", r.test or ""))
    return [Table("numbers", "numbers", sw("tb.q_numbers"), _h("tb.h_numbers"), rows, set(), sw("tb.n_numbers"))]


# ---- 3. the three sides, block by block ------------------------------------------------------------------------------

def _three_sides_tables(root: str, site_dir: str) -> list[Table]:
    import build_sheets as B
    out = []
    for t in B.three_sides_tables(root):
        head = [Tex(re.sub(r"\\textbf\{([^}]*)\}", r"\1", h)) for h in t["header"]]
        head[0] = ""
        book = "../" + B._book_page_for(site_dir, t["title"])   # noqa: SLF001
        block, rows, mark = None, [], ""
        def flush():
            if block is not None:
                marks = re.findall(r"[A-Z]{2,4}-(?:NEW-)?\d+", mark)
                href = f"../claims/{marks[0]}.html" if marks else book
                for r in rows:
                    r.href = href
                out.append(Table("three-sides", "three-sides-" + re.sub(r"[^a-z]+", "-", block.lower()).strip("-"),
                                 block[0].upper() + block[1:], head, list(rows), set(),
                                 sw("tb.n_three_sides") + " " + ", ".join(marks)))
        for r in t["rows"]:
            if r[0] == "block":
                flush()
                block, rows, mark = r[1], [], r[2]
            else:
                rows.append(Row([Tex(c) for c in r[1]], book))
        flush()
    return out


# ---- 4. the storeys --------------------------------------------------------------------------------------------------

def _storeys_tables() -> list[Table]:
    from physics.observer.sheets import cheatsheet as C
    rows, covers = [], set()
    for n in sorted(C.SERIES):
        s = C.SERIES.get(n)
        if not s:
            continue
        name = s["name"][0] if s.get("name") else ""
        form = s["form"][0] if s.get("form") else ""
        lives = s["lives here"][0] if s.get("lives here") else ""
        src = (s.get("form") or s.get("name"))[1]
        rows.append(Row([Tex(f"$E_{{{n}}}$ " + name), Tex(form), Tex(lives)],
                        _test_href(src) if src.startswith("test:") else "../sheets/cheatsheet.html", src))
        covers.add(f"series:E{n}")
    low = [r for r, n in zip(rows, sorted(C.SERIES)) if n <= 12]
    high = [r for r, n in zip(rows, sorted(C.SERIES)) if n > 12]
    out = [Table("storeys", "storeys", sw("tb.q_storeys"), _h("tb.h_storeys"), low, {f"series:E{n}" for n in C.SERIES if n <= 12},
                 sw("tb.n_storeys"))]
    if high:
        out.append(Table("storeys", "beyond", sw("tb.q_beyond"), _h("tb.h_storeys"), high,
                         {f"series:E{n}" for n in C.SERIES if n > 12}, sw("tb.n_storeys")))
    return out


# ---- 5. the particle dictionary --------------------------------------------------------------------------------------

def _dictionary_tables() -> list[Table]:
    from physics.observer import dictionary as D
    href = TESTS_URL + "observer/test_dictionary.py"
    rows = []
    for m in D.TEXTBOOK:
        y = ", ".join(str(v) for v in m.hypercharge)
        hand = {1: "left", -1: "right", 0: "—"}[m.hand]
        rows.append(Row([m.name, f"Y = {y}; T = {m.weak_isospin}; colour {', '.join(m.colour)}; {hand}", m.chapter],
                        href, "observer/test_dictionary.py"))
    return [Table("dictionary", "dictionary", sw("tb.q_dictionary"), _h("tb.h_dictionary"), rows, set(), sw("tb.n_dictionary"))]


# ---- 6. the clocks and the alphabet ----------------------------------------------------------------------------------

_LETTER_TEX = {"ℵ": "aleph", "ℷ": "gimel", "ℸ": "daleth", "ℶ": "beth"}


def _clocks_tables() -> list[Table]:
    from physics.observer import dictionary as D
    from physics.observer.sheets import cheatsheet as C
    href = TESTS_URL + "math/test_counts.py"
    big = [r for _g, rs in C.BIG_GROUPS for r in rs]
    rows, covers = [], set()
    for u in D.UNITS:
        rows.append(Row([f"{u.hebrew} {u.name}", str(u.ticks), u.thing + ": " + ", ".join(u.greek)],
                        href, "math/test_counts.py"))
        tex = "\\" + _LETTER_TEX.get(u.hebrew, "")
        covers |= {f"big:{r}" for r in big if tex in r}
    return [Table("clocks", "clocks", sw("tb.q_clocks"), _h("tb.h_clocks"), rows, covers, sw("tb.n_clocks"))]


# ---- 7. the ledger ---------------------------------------------------------------------------------------------------

def _ledger_tables() -> list[Table]:
    from physics import config as K
    counts = K.counts_by_kind()
    rows = [Row([kind, str(counts.get(kind, 0)), ", ".join(s.name for s in K.by_kind(kind)[:4]) + (" …" if counts.get(kind, 0) > 4 else "")],
                CONFIG_URL, "config.py") for kind in ("given", "put in", "borrowed", "interpretation", "numerics", "found", "ansatz")]
    out = [Table("ledger", "ledger", sw("tb.q_ledger"), _h("tb.h_ledger"), rows, set(), sw("tb.n_ledger"))]
    arows = [Row([s.name, ", ".join(s.reaches) or "—", s.to_find], CONFIG_URL, s.name)
             for s in K.by_kind("ansatz")]
    out.append(Table("ledger", "ansatze", sw("tb.q_ansatze"), _h("tb.h_ansatze"), arows, set(), sw("tb.n_ansatze")))
    return out


# ---- 8. not reached --------------------------------------------------------------------------------------------------

def _not_reached_tables() -> list[Table]:
    import targets_watch as TW
    by: dict[str, list[str]] = {}
    for module, fn in TW.targets():
        group = module.removeprefix("physics.tests.").rsplit(".", 1)[0] if "." in module.removeprefix("physics.tests.") else "the package"
        by.setdefault(group, []).append(f"{module}::{fn}")
    rows = []
    for g, specs in sorted(by.items(), key=lambda kv: -len(kv[1])):
        first = specs[0].rsplit("::", 1)[1].removeprefix("test_").replace("_", " ")
        rows.append(Row([g.replace(".", " › "), str(len(specs)), first], _test_href(specs[0]), specs[0]))
    return [Table("not-reached", f"not-reached-{i + 1}", sw("tb.q_not_reached") + _part(i + 1, len(p)), _h("tb.h_not_reached"),
                  part, set(), sw("tb.n_not_reached"))
            for p in [_chunks(rows)] for i, part in enumerate(p)]


# ---- 9. the data sets ------------------------------------------------------------------------------------------------

def _data_tables() -> list[Table]:
    from physics.observer import scoreboard as S
    summ = S.summary()
    pages = {"CODATA": "codata", "PDG": "pdg", "NIST": "nist", "IAEA": "iaea", "Planck": "planck"}
    rows = []
    for ds in S.DATASETS:
        c = summ.get(ds, {})
        rows.append(Row([ds, str(sum(c.values())), f"{c.get('within error', 0)} within error · {c.get('close', 0)} close · {c.get('missed', 0)} missed"],
                        f"../status/{pages[ds]}.html", ds))
    return [Table("data", "data", sw("tb.q_data"), _h("tb.h_data"), rows, set(), sw("tb.n_data"))]


# ---- all, in the page's order ----------------------------------------------------------------------------------------

def tables(root: str = ROOT, site_dir: str = "") -> list[Table]:
    site_dir = site_dir or os.path.join(root, "site")
    more = _sheet_tables()
    return (_laws_tables(root) + more["laws"] + _numbers_tables() + more["numbers"]
            + _three_sides_tables(root, site_dir) + more["three-sides"] + _storeys_tables() + more["storeys"]
            + _dictionary_tables() + _clocks_tables() + more["clocks"] + _ledger_tables() + _not_reached_tables()
            + _data_tables())


def _cells(ts: list[Table], prefix: str = "../"):
    """The cell renderer for these tables: one pandoc pass for every TeX cell, in the order the cells are met."""
    import build_sheets as B
    tex_cells = [c for t in ts for c in list(t.headers) + [x for r in t.rows for x in r.cells] if isinstance(c, Tex)]
    done = iter(B._cells_to_html(list(tex_cells), prefix)) if tex_cells else iter(())   # noqa: SLF001

    def cell(c) -> str:
        if isinstance(c, Link):
            return f"<a href='{html.escape(c.href)}'>{html.escape(c.text)}</a>"
        return next(done) if isinstance(c, Tex) else html.escape(str(c))
    return cell


def _table_html(t: Table, cell, rows: list | None = None) -> str:
    ths = "".join(f"<th scope='col'>{cell(h)}</th>" for h in t.headers)
    trs = []
    for r in (t.rows if rows is None else rows):
        cs = [cell(c) for c in r.cells]
        title = f" title='{html.escape(r.title)}'" if r.title else ""
        first = f"<a href='{html.escape(r.href)}'{title}>{cs[0] or '·'}</a>"
        trs.append(f"<tr><th scope='row'>{first}</th>" + "".join(f"<td>{c}</td>" for c in cs[1:]) + "</tr>")
    return (f"<div class='table-scroll'><table class='data small'><thead><tr>{ths}</tr></thead>"
            f"<tbody>{''.join(trs)}</tbody></table></div>")


def render(ts: list[Table]) -> str:
    """The small tables as HTML sections, one pandoc pass for every TeX cell."""
    cell = _cells(ts)
    out = []
    for t in ts:
        note = f"<p class='meta-line'>{html.escape(t.note)}</p>" if t.note else ""
        out.append(f"<section class='small-table' id='t-{t.key}' data-group='{t.group}'><h3>{html.escape(t.question)}</h3>"
                   f"{_table_html(t, cell)}{note}</section>")
    return "\n".join(out)


def render_folded(t: Table, shown: int, more_label: str, prefix: str = "") -> str:
    """One table read in place: its first `shown` rows open, the rest in a fold under them that continues the same
    table (same columns, the head repeated), so no row is left to another page. No question heading: the page gives it."""
    cell = _cells([t], prefix)
    head = _table_html(t, cell, t.rows[:shown])
    rest = t.rows[shown:]
    if not rest:
        return head
    return (head + f"<details class='table-more'><summary>{html.escape(more_label)}</summary>"
            f"{_table_html(t, cell, rest)}</details>")


# ---- the old sheets' rows as small tables, one question each (coverage, 16 Dec) ---------------------------------------
# The sheets' cells are TeX with the sheet's own macros; \fn{x} names a package value and \val{x} a computed one.

MACHINE_KEYS = ("E0", "E1", "E2", "E3", "E4", "E5", "E6", "E7", "holon", "holons")
MODEM_KEYS = ("waves", "projection", "screen", "lens")
OBSERVER_KEYS = ("E10", "E11", "E13", "E14", "E15", "E16", "einstein", "newton", "quantum", "statistical")


def _sheet_tex(t: str) -> Tex:
    t = re.sub(r"\\fn\{([^{}]*)\}", lambda m: r"\mathtt{" + m.group(1).rsplit(".", 1)[-1].replace("_", r"\_") + "}", t)
    t = re.sub(r"\\val\{(\{[^{}]*\}|[^{}]*)\}", r"\1", t)
    t = re.sub(r"\{\\rm\s*([^{}]*)\}", r"\\mathrm{\1}", t)
    return Tex(t)


def _first(row: dict, keys: tuple) -> tuple[str, str]:
    """the first filled cell of a sheet row among keys: (TeX, source)"""
    for k in keys:
        c = row.get(k)
        if c and c[0] and c[0] != "n/a":
            return c[0], c[1] if len(c) > 1 else ""
    return "", ""


def _across_tables(group: str, key: str, qkey: str, rows_by_name: dict, id_prefix: str) -> list[Table]:
    rows = []
    for name, r in rows_by_name.items():
        cells = [_first(r, ks) for ks in (MACHINE_KEYS, MODEM_KEYS, OBSERVER_KEYS)]
        src = next((s for _t, s in cells if s.startswith("test:")), "")
        href = _test_href(src) if src else "../sheets/cheatsheet.html"
        rows.append((Row([_sheet_tex(name)] + [_sheet_tex(t) if t else "—" for t, _s in cells], href, src), f"{id_prefix}:{name}"))
    parts = _chunks(rows)
    return [Table(group, f"{key}-{i + 1}" if len(parts) > 1 else key, sw(qkey) + _part(i + 1, len(parts)), _h("tb.h_across"),
                  [r for r, _ in p], {c for _, c in p}, sw("tb.n_across")) for i, p in enumerate(parts)]


def _big_across_tables(group: str, key: str, qkey: str, names: list[str]) -> list[Table]:
    from physics.observer.sheets import cheatsheet as C
    rows, covers = [], set()
    for name in names:
        cells = []
        for keys in (MACHINE_KEYS, MODEM_KEYS, OBSERVER_KEYS):
            t = ""
            for k, n, _lab in C.BIG_COLUMNS:
                if k in keys:
                    c = C.big_cell(name, k, n)
                    if c and c[0] and c[0] != C.NA:
                        t = c[0]
                        break
            cells.append(_sheet_tex(t) if t else "—")
        rows.append(Row([_sheet_tex(name)] + cells, "../sheets/cheatsheet-big.html", "One-page table"))
        covers.add(f"big:{name}")
    return [Table(group, key, sw(qkey), _h("tb.h_across"), rows, covers, sw("tb.n_big"))]


def _sheet_tables() -> dict[str, list[Table]]:
    """the old sheets' rows, each group in its small tables, keyed by the page's group they join"""
    from physics.observer.sheets import cheatsheet as C
    from physics.observer.sheets import machine_sheet as M, rotation_sheet as R, views_sheet as V
    out: dict[str, list[Table]] = {g: [] for g in GROUPS}
    # laws: the cube of theories' corners and the laws in between
    crow, ccov = [], set()
    for c in V.corners():
        if c.laws:
            crow.append(Row([", ".join(c.names) or "·", ", ".join(c.laws), str(c.u)], "../sheets/cheatsheet-unskewed.html", "Machine view"))
            ccov |= {f"law:{lw}" for lw in c.laws}
    for i, p in enumerate(parts := _chunks(crow)):
        out["laws"].append(Table("laws", f"views-{i + 1}", sw("tb.q_views") + _part(i + 1, len(parts)), _h("tb.h_views"), p,
                                 ccov if i == 0 else set(), sw("tb.n_views")))
    brow = [Row([b.law, Tex("$" + V.FORM_TEX.get(b.law, "") + "$") if V.FORM_TEX.get(b.law) else "—", b.axis],
                "../sheets/cheatsheet-unskewed.html", "Machine view") for b in V.in_between()]
    out["laws"].append(Table("laws", "in-between", sw("tb.q_between"), _h("tb.h_between"), brow,
                             {f"law:{b.law}" for b in V.in_between()}, sw("tb.n_views")))
    # numbers: the universe in Planck units
    urow = [Row([w.name, Tex(w.formula), f"{w.value:.4g}"], TESTS_URL + "observer/sheets/", w.test) for w in R.universe()]
    out["numbers"].append(Table("numbers", "universe", sw("tb.q_universe"), _h("tb.h_universe"), urow,
                                {f"universe:{w.name}" for w in R.universe()}, sw("tb.n_universe")))
    # the three sides: concepts, things and constants across the sides
    out["three-sides"] += _across_tables("three-sides", "concepts", "tb.q_concepts", C.ROWS, "concept")
    out["three-sides"] += _across_tables("three-sides", "things", "tb.q_things", C.THINGS, "thing")
    out["three-sides"] += _across_tables("three-sides", "constants", "tb.q_constants", C.CONSTANTS, "constant")
    # the storeys: the machine's concepts, where each is born; the storeys beyond spacetime
    first_entry: dict[str, tuple] = {}
    for st, concept, txt, ptrs in M.entries():
        first_entry.setdefault(concept, (st, txt, ptrs))
    mrow = []
    for concept, birth in M.CONCEPTS:
        st, txt, ptrs = first_entry.get(concept, (birth, "", ()))
        src = next((p for p in ptrs if p.startswith("test:")), "")
        mrow.append((Row([_sheet_tex(concept), Tex(f"$E_{{{st}}}$"), _sheet_tex(txt) if txt else "—"],
                         _test_href(src) if src else "../sheets/cheatsheet-unskewed.html", src), f"machine:{concept}"))
    for i, p in enumerate(parts := _chunks(mrow)):
        out["storeys"].append(Table("storeys", f"machine-{i + 1}", sw("tb.q_machine") + _part(i + 1, len(parts)), _h("tb.h_machine"),
                                    [r for r, _ in p], {c for _, c in p}, sw("tb.n_machine")))
    # the clocks and the alphabet: the modem's quantities and where each number is born
    big = [r for _g, rs in C.BIG_GROUPS for r in rs if r not in C.ROWS and r not in C.CONSTANTS]
    letters = tuple("\\" + t for t in _LETTER_TEX.values())
    quantities = [r for r in big if not any(x in r for x in letters) and not r.startswith("$")]
    numbers = [r for r in big if r.startswith("$")]
    out["clocks"] += _big_across_tables("clocks", "quantities", "tb.q_quantities", quantities)
    out["clocks"] += _big_across_tables("clocks", "births", "tb.q_births", numbers)
    return out
