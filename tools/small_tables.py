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
    return [x.strip() for x in sw(key).split(" · ")]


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

def _laws_tables(root: str) -> list[Table]:
    import build_scoreboard
    from physics.observer.sheets import views_sheet as V
    data = build_scoreboard.build_laws_and_observations_data(root)["laws"]
    entries = [e for ch in data["chapters"] for e in ch["entries"] if e.get("fill_slug") in ("whole", "part-proven", "computed")]
    view_laws = {lw for c in V.corners() for lw in c.laws} | {b.law for b in V.in_between()}
    out = []
    parts = _chunks(entries)
    for i, part in enumerate(parts):
        rows, covers = [], set()
        for e in part:
            held = e["fill_label"] + (" · Lean" if e.get("lean_url") else "") + (" · tested" if e.get("tests") else "")
            rows.append(Row([e["name"], e.get("section_short") or e["chapter"], held], f"../claims/{e['id']}.html", e["id"]))
            for lw in view_laws:
                if re.search(r"\b" + re.escape(lw.lower()) + r"\b", e["name"].lower()):
                    covers.add(f"law:{lw}")
        out.append(Table("laws", f"laws-{i + 1}", sw("tb.q_laws") + _part(i + 1, len(parts)), _h("tb.h_laws"), rows, covers,
                         sw("tb.n_laws")))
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
    for n in range(1, 13):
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
    return [Table("storeys", "storeys", sw("tb.q_storeys"), _h("tb.h_storeys"), rows, covers, sw("tb.n_storeys"))]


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
    return (_laws_tables(root) + _numbers_tables() + _three_sides_tables(root, site_dir) + _storeys_tables()
            + _dictionary_tables() + _clocks_tables() + _ledger_tables() + _not_reached_tables() + _data_tables())


def render(ts: list[Table]) -> str:
    """The small tables as HTML sections, one pandoc pass for every TeX cell."""
    import build_sheets as B
    tex_cells = [c for t in ts for c in list(t.headers) + [x for r in t.rows for x in r.cells] if isinstance(c, Tex)]
    done = iter(B._cells_to_html(list(tex_cells), "../")) if tex_cells else iter(())   # noqa: SLF001

    def cell(c) -> str:
        return next(done) if isinstance(c, Tex) else html.escape(str(c))

    out = []
    for t in ts:
        ths = "".join(f"<th scope='col'>{cell(h)}</th>" for h in t.headers)
        trs = []
        for r in t.rows:
            cs = [cell(c) for c in r.cells]
            title = f" title='{html.escape(r.title)}'" if r.title else ""
            first = f"<a href='{html.escape(r.href)}'{title}>{cs[0] or '·'}</a>"
            trs.append(f"<tr><th scope='row'>{first}</th>" + "".join(f"<td>{c}</td>" for c in cs[1:]) + "</tr>")
        note = f"<p class='meta-line'>{html.escape(t.note)}</p>" if t.note else ""
        out.append(f"<section class='small-table' id='t-{t.key}' data-group='{t.group}'><h3>{html.escape(t.question)}</h3>"
                   f"<div class='table-scroll'><table class='data small'><thead><tr>{ths}</tr></thead>"
                   f"<tbody>{''.join(trs)}</tbody></table></div>{note}</section>")
    return "\n".join(out)
