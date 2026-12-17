#!/usr/bin/env python3
"""Write site/dependence.html: which setting of the ledger reaches which part of the package.

The ledger's fuzz run (tools/fuzz_ledger.py) swaps every fuzzable setting of physics.config for each of its
alternatives and runs the tests again. This page reads run 2795's corrected table (DEFAULT_DATA: the incremental fuzz,
which also counts the crashes run 2785 dropped) and the tables beside it (the traced read graph, the mutation score,
the covering array of pairs) at build time. It draws, from the fuzz table,
a heatmap with a row per setting that turns at least one test red (most first) and a column per part of the
package in the sides' order (physics.sides: math, machine, modem, observer; then laws, collision and the rest); a cell
is the number of distinct tests of that part turned red by any alternative of the setting (the union over its
alternatives). Beside it: the settings that moved nothing, the near misses (a target reached at the price of red
tests) and the free hits, if any; from the read graph, each setting's reach; from the covering array, the pairs of
settings that rescue each other (the owner, 18 Dec: "a strong lead, aren't they? Maybe we should sort them like
that"), sorted by how many rescues, and the other interactions; from the corrected table, the mutation score by side.
Every word the page shows comes from paper/site-words.tex (keys dep.*).

    python3 tools/build_dependence_page.py [--site site] [--data sims/runNNNN/ledger_fuzz_incremental.json]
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
from site_common import REPO_URL, mark_tests, nav_section_for, section_line  # noqa: E402
from site_words import sw, sw_html  # noqa: E402
import fuzz_ledger  # noqa: E402  (the run's tool: its table, its kinds, its noise floor)

PAGE = "dependence.html"
DEFAULT_DATA = ROOT / "sims" / "run2795" / "ledger_fuzz_incremental.json"   # the corrected table (run 2795)
PREV_DATA = ROOT / "sims" / "run2785" / "ledger_fuzz.json"                 # the table it corrected
READ_GRAPH, MUTATION, COVERING = "read_graph.json", "mutation_score.json", "covering_array.json"  # beside the data
SINCE = "three_settings_fuzz.json"            # beside the data: the settings no test read, fuzzed again once read
TARGETS_OF_UNTESTED = "test_se_mutation.py"   # the module holding a target per setting no test reads
TOP_OTHER = 8                                 # the other interactions: how many pairs of settings to list
TAG_WORDS = {"numerics": "dep.tag_numerics", "family": "dep.tag_family", "across": "dep.tag_across",
             "side": "dep.tag_side"}           # a rescuing pair's kind
CLASS_WORDS = {"untested": "dep.cls_untested", "read_shadowed": "dep.cls_read_shadowed",
               "read_equivalent_label": "dep.cls_read_equivalent_label", "unwired_label": "dep.cls_unwired_label",
               "within_bounds": "dep.cls_within_bounds"}   # why a setting moved nothing (tools/mutation_score.py)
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


def _rel(p: pathlib.Path) -> str:
    return str(p.resolve().relative_to(ROOT)) if p.resolve().is_relative_to(ROOT) else p.name


def load(path: str | os.PathLike | None = None, prev: str | os.PathLike | None = None) -> dict:
    """The run's table with where it came from (_path, _run, _date), the tables beside it (_beside: read graph,
    mutation score, covering array; empty when absent) and the table it corrected (_prev, empty when absent)."""
    p = pathlib.Path(path or DEFAULT_DATA)
    data = json.loads(p.read_text(encoding="utf-8"))
    data["_path"] = _rel(p)
    data["_run"] = p.parent.name.removeprefix("run")
    data["_date"] = _run_date(p)
    data["_beside"] = {n: json.loads((p.parent / n).read_text(encoding="utf-8")) if (p.parent / n).is_file() else {}
                       for n in (READ_GRAPH, MUTATION, COVERING, SINCE)}
    q = pathlib.Path(prev or PREV_DATA)
    data["_prev"] = json.loads(q.read_text(encoding="utf-8")) if q.is_file() and q.resolve() != p.resolve() else {}
    data["_prev_run"] = q.parent.name.removeprefix("run")
    data["_prev_path"] = _rel(q) if data["_prev"] else ""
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


def _red_alts(data: dict) -> set[tuple[str, str]]:
    return {(r["setting"], r["alt_str"]) for r in data.get("singles", ()) if r["red"]}


def hidden(data: dict) -> dict:
    """The alternatives this run turns red that the table it corrected did not (run 2785 took a crash for no change),
    and how many settings were load-bearing then."""
    prev = data.get("_prev") or {}
    if not prev:
        return {"alts": [], "n_before": 0}
    before = {s for s, _a in _red_alts(prev)}
    return {"alts": sorted(_red_alts(data) - _red_alts(prev)), "n_before": len(before)}


def reach(data: dict) -> dict:
    """Each setting's reach from the traced read graph: the test modules that read it when run, beside the static
    list of its users; the totals of both, and the setting whose traced reach most exceeds its static one."""
    rg = data["_beside"][READ_GRAPH]
    traced = {s: len(v) for s, v in rg.get("setting_to_test_modules", {}).items()}
    static = {m["setting"]: len(m.get("reach", {}).get("union", m.get("used_by", []))) for m in data["settings"]}
    cmp_ = rg.get("comparison_run2785", {})
    widest = max(static, key=lambda s: (traced.get(s, 0) - static[s], s)) if traced else ""
    return {"traced": traced, "n_traced": cmp_.get("total_traced_module_pairs", sum(traced.values())),
            "n_static": cmp_.get("total_static_union_pairs", sum(static.values())), "widest": widest,
            "widest_static": static.get(widest, 0), "widest_traced": traced.get(widest, 0)}


def side_of(data: dict) -> dict[str, str]:
    """Each fuzzable setting's side, as the mutation score assigns it (tools/mutation_score.py): the lowest side of the
    package among the modules it is listed for and the modules that read it in the traced run."""
    import mutation_score
    reads = data["_beside"][READ_GRAPH].get("setting_to_modules", {})
    return {m["setting"]: mutation_score._setting_primary_side(m["setting"], m.get("used_by", []), reads.get(m["setting"], []))
            for m in data["settings"]}


def _family(a: str, b: str) -> str:
    fa, fb = a.split("_", 1)[0], b.split("_", 1)[0]
    return fa if "_" in a and "_" in b and fa == fb else ""


def _tests_of(marks: list[str], kind: str) -> list[str]:
    return [m.split(": ", 1)[1] for m in marks if m.startswith(kind + ": ")]


def rescues(data: dict, sides: dict[str, str]) -> dict:
    """The covering array's rescues: a test that one setting of a pair turns red alone and that passes when both are
    changed together. Grouped by pair of settings, sorted by how many (pair of alternatives, test) rescues; each
    group's kind: both numerics, one family (a shared first word, chart_ ...), across sides or on one side."""
    cov = data["_beside"][COVERING]
    kinds = {m["setting"]: m["kind"] for m in data["settings"]}
    red = {(r["setting"], r["alt_str"]): {_test_id(t) for t in r["red"]} for r in data["singles"]}
    groups: dict[tuple[str, str], list] = defaultdict(list)
    one = both = 0
    for e in cov.get("epistatic_pairs", ()):
        tests = _tests_of(e["mark_interactions"], "rescued")
        if not tests:
            continue
        (s1, a1), (s2, a2) = sorted([(e["s1"], e["a1"]), (e["s2"], e["a2"])])
        groups[(s1, s2)].append({"a1": a1, "a2": a2, "module": e["module"], "tests": tests})
        for t in tests:
            k = (t in red.get((s1, a1), ())) + (t in red.get((s2, a2), ()))
            one += k == 1
            both += k == 2
    out = []
    for (s1, s2), alts in groups.items():
        tags = []
        if kinds.get(s1) == kinds.get(s2) == "numerics":
            tags.append(("numerics", {}))
        if _family(s1, s2):
            tags.append(("family", {"family": _family(s1, s2) + "_"}))
        a, b = sides.get(s1, ""), sides.get(s2, "")
        tags.append(("across", {"a": a, "b": b}) if a != b else ("side", {"side": a}))
        alts.sort(key=lambda x: (-len(x["tests"]), x["a1"], x["a2"], x["module"]))
        out.append({"s1": s1, "s2": s2, "k1": kinds.get(s1, ""), "k2": kinds.get(s2, ""), "alts": alts, "tags": tags,
                    "n": sum(len(x["tests"]) for x in alts)})
    out.sort(key=lambda g: (-g["n"], g["s1"] + "+" + g["s2"]))
    ex, design = cov.get("execution", {}), cov.get("design", {})
    return {"groups": out, "n": one + both, "one": one, "both": both,
            "rows": ex.get("rows_executed", 0), "of": design.get("n_rows", 0)}


def others(data: dict) -> dict:
    """The covering array's other interactions (no rescue): counted, and the pairs of settings with the most."""
    pairs = data["_beside"][COVERING].get("epistatic_pairs", [])
    rest = [e for e in pairs if not _tests_of(e["mark_interactions"], "rescued")]
    together = [e for e in rest if _tests_of(e["mark_interactions"], "synergy_red")]
    per: dict[tuple[str, str], list[int]] = defaultdict(lambda: [0, 0])
    for e in rest:
        k = tuple(sorted((e["s1"], e["s2"])))
        per[k][0 if _tests_of(e["mark_interactions"], "synergy_red") else 1] += 1
    top = sorted(per.items(), key=lambda kv: (-sum(kv[1]), kv[0]))[:TOP_OTHER]
    return {"n_all": len(pairs), "n_rescue": len(pairs) - len(rest), "n_together": len(together),
            "n_numbers": len(rest) - len(together), "n_pairs": len(per), "top": top}


def score_by_side(data: dict, sides: dict[str, str]) -> dict:
    """The mutation score of the corrected table by side: alternatives that turn a test red over those tried."""
    from physics import sides as package_sides
    rows: dict[str, dict] = {}
    for r in data["singles"]:
        row = rows.setdefault(sides.get(r["setting"], ""), {"settings": set(), "lb": set(), "alts": 0, "killed": 0})
        row["settings"].add(r["setting"])
        row["alts"] += 1
        if r["red"]:
            row["killed"] += 1
            row["lb"].add(r["setting"])
    order = list(dict.fromkeys(list(package_sides.SIDES.values()) + sorted(rows)))
    out = [{"side": sd, "settings": len(v["settings"]), "lb": len(v["lb"]), "alts": v["alts"], "killed": v["killed"]}
           for sd in sorted(rows, key=lambda x: (order.index(x) if x in order else len(order), x)) for v in [rows[sd]]]
    killed, alts = sum(r["killed"] for r in out), sum(r["alts"] for r in out)
    return {"rows": out, "killed": killed, "alts": alts}


def untested(data: dict) -> list[dict]:
    """The settings no test read in the run (the mutation score's class 'untested'), each with its targets: the
    physics tests that read it now (the read graph), else the target that waits for one; and, where the setting was
    fuzzed again once read (SINCE), how many tests its alternatives turn red."""
    from site_common import _test_index
    fns = _test_index()["mods"].get(TARGETS_OF_UNTESTED, {})
    reads = data["_beside"][READ_GRAPH].get("setting_to_physics_tests", {})
    since: dict[str, set[str]] = defaultdict(set)
    for r in data["_beside"][SINCE].get("singles", ()):
        since[r["setting"]].update(_test_id(t) for t in r["red"])
    out = []
    for v in data["_beside"][MUTATION].get("slack_verdicts", ()):
        if v["verdict"] == "untested":
            s = v["setting"]
            tests = sorted(reads.get(s, ())) or [f"{TARGETS_OF_UNTESTED}::{f}" for f in fns if f.startswith(f"test_target_{s}_")]
            out.append({"setting": s, "tests": tests, "read": bool(reads.get(s)),
                        "red": len(since[s]) if s in since else None})
    return sorted(out, key=lambda u: u["setting"])


def slack_class(data: dict) -> dict[str, str]:
    """Why a setting moved nothing, as the mutation score classes it (untested, read but shadowed, a label carried,
    a label not wired; or moving numbers within their bounds)."""
    ms = data["_beside"][MUTATION]
    out = {v["setting"]: v["verdict"] for v in ms.get("slack_verdicts", ())}
    out.update({v["setting"]: "within_bounds" for v in ms.get("within_bounds_labels", ())})
    return out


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
    read = a.get("read", {})
    extra = [sw("dep.col_all"), sw("dep.col_reached")] + ([sw("dep.col_read")] if read else [])
    head_h = math.ceil(max(len(s) for s in ps + extra) * 6.3) + 12
    width = x0 + cw * (len(ps) + len(extra)) + 10
    height = head_h + rh * len(rows) + 6
    xs = {p: x0 + i * cw for i, p in enumerate(ps)}
    x_all, x_reach, x_read = (x0 + (len(ps) + i) * cw + 6 for i in range(3))
    out = [f"<svg class='dep' viewBox='0 0 {width} {height}' role='img' aria-labelledby='dep-fig-t' "
           f"xmlns='http://www.w3.org/2000/svg'><title id='dep-fig-t'>{sw_html('dep.fig_label')}</title>"]
    for p in ps:
        cx = xs[p] + cw / 2 + 4
        out.append(f"<text class='colhead' x='{cx:.1f}' y='{head_h - 6}' transform='rotate(-90 {cx:.1f} {head_h - 6})'>{_e(p)}</text>")
    for i, lab in enumerate(extra):
        cx = (x_all, x_reach, x_read)[i] + cw / 2 + 4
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
        if read:
            n = read.get(s, 0)
            out.append(f"<g class='read' data-setting='{_e(s)}' data-n='{n}'>"
                       f"<title>{_e(sw('dep.read_title', setting=s, n=n))}</title>"
                       f"<rect class='rowhit' x='{x_read + 1}' y='{y + 1}' width='{cw - gap}' height='{rh - gap}'/>"
                       f"<text class='num ex' x='{x_read + cw / 2:.1f}' y='{y + rh / 2 + 3.5:.1f}' text-anchor='middle'>{n}</text></g>")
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
            + f"<th class='num'>{sw_html('dep.col_all')}</th><th class='num'>{sw_html('dep.col_reached')}</th>"
            + (f"<th class='num'>{sw_html('dep.col_read')}</th>" if a.get("read") else "") + "</tr>")
    body = "".join(f"<tr><td><code class='nm'>{_e(r['setting'])}</code></td><td>{_e(r['kind'])}</td>"
                   + "".join(f"<td class='num'>{r['cells'][p] or ''}</td>" for p in ps)
                   + f"<td class='num'>{r['total']}</td><td class='num'>{r['reached'] or ''}</td>"
                   + (f"<td class='num'>{a['read'].get(r['setting'], 0)}</td>" if a.get("read") else "") + "</tr>"
                   for r in a["rows"])
    return (f"<details class='dep-table'><summary>{sw_html('dep.table_summary')}</summary>"
            f"<div class='table-scroll'><table class='data dep-t'><thead>{head}</thead><tbody>{body}</tbody></table></div>"
            "</details>")


def quiet_table(a: dict) -> str:
    head = (f"<tr><th>{sw_html('dep.th_setting')}</th><th>{sw_html('dep.th_kind')}</th>"
            f"<th>{sw_html('dep.th_default')}</th><th class='num'>{sw_html('dep.th_moved')}</th>"
            f"<th>{sw_html('dep.th_class')}</th></tr>")
    why = a.get("why", {})
    body = "".join(f"<tr class='quiet' data-setting='{_e(r['setting'])}'><td><code class='nm'>{_e(r['setting'])}</code></td>"
                   f"<td>{_e(r['kind'])}</td><td><code>{_e(r['default'])}</code></td>"
                   f"<td class='num'>{r['moved'] if r['moved'] else sw_html('dep.slack')}</td>"
                   f"<td>{sw_html(CLASS_WORDS[why[r['setting']]]) if why.get(r['setting']) in CLASS_WORDS else ''}</td></tr>" for r in a["quiet"])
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


class _H(str):
    """A placeholder's value that is HTML already (marks, code): put in after the words are escaped."""


def _swh(key: str, **kw: object) -> str:
    """A site word filled and escaped, with the _H values put in as they are."""
    raw = {k: v for k, v in kw.items() if isinstance(v, _H)}
    out = sw_html(key, **{k: (f"\x00{k}\x00" if k in raw else v) for k, v in kw.items()})
    for k, v in raw.items():
        out = out.replace(f"\x00{k}\x00", v)
    return out


def _alt_code(setting: str, alt: str) -> str:
    return f"<code class='alt'>{_e(setting)} = {_e(alt)}</code>"


def _test_refs(tests: list[str]) -> list[str]:
    """Test ids as the mark helper takes them; a module's own failure ('::<module>') cites the module."""
    return [t.split("::")[0] if t.endswith("::<module>") else t for t in tests]


def _kind_svg(kind: str) -> str:
    return f"<svg class='dep-k' viewBox='0 0 12 12' aria-hidden='true'>{_kind_mark(kind, 6, 6, 4.6)}</svg>"


def _tag(name: str, vals: dict) -> str:
    return f"<span class='dep-tag t-{name}'>{sw_html(TAG_WORDS[name], **vals)}</span>"


def rescue_list(r: dict) -> str:
    """The pairs that rescue each other, most rescues first: the pair with its kind, then each pair of alternatives
    changed together with the tests it rescues as marks."""
    items = []
    for g in r["groups"]:
        lines: dict[tuple[str, str], list[str]] = {}       # one line per pair of alternatives, its tests in any module
        for x in g["alts"]:
            lines.setdefault((x["a1"], x["a2"]), []).extend(x["tests"])
        alts = "".join(f"<li>{_swh('dep.rescue_alt', a=_H(_alt_code(g['s1'], a1)), b=_H(_alt_code(g['s2'], a2)))} "
                       f"{mark_tests(_test_refs(t))}</li>" for (a1, a2), t in lines.items())
        tags = "".join(_tag(t, v) for t, v in g["tags"])
        items.append(f"<li class='rescue' data-pair='{_e(g['s1'] + '+' + g['s2'])}' data-n='{g['n']}' "
                     f"data-alts='{len(g['alts'])}' data-tags='{_e(' '.join(t for t, _v in g['tags']))}'>"
                     f"<div class='rp-head'><span class='rp-n' title='{sw_html('dep.rescue_n_title', n=g['n'])}'>{g['n']}</span>"
                     f"<span class='rp-pair'>{_kind_svg(g['k1'])}<code class='nm'>{_e(g['s1'])}</code> + "
                     f"{_kind_svg(g['k2'])}<code class='nm'>{_e(g['s2'])}</code></span>"
                     f"<span class='rp-tags'>{tags}</span></div><ul class='rp-alts'>{alts}</ul></li>")
    return f"<ol class='dep-rescues'>{''.join(items)}</ol>"


def other_table(o: dict) -> str:
    head = (f"<tr><th>{sw_html('dep.th_pair')}</th><th class='num'>{sw_html('dep.th_together')}</th>"
            f"<th class='num'>{sw_html('dep.th_numbers')}</th></tr>")
    body = "".join(f"<tr class='other' data-pair='{_e(a + '+' + b)}'><td><code class='nm'>{_e(a)}</code> + "
                   f"<code class='nm'>{_e(b)}</code></td><td class='num'>{t or ''}</td><td class='num'>{n or ''}</td></tr>"
                   for (a, b), (t, n) in o["top"])
    return f"<div class='table-scroll'><table class='data dep-t'><thead>{head}</thead><tbody>{body}</tbody></table></div>"


def _pct(k: int, n: int) -> str:
    return f"{100 * k / n:.1f}%" if n else "–"


def score_table(sc: dict) -> str:
    head = (f"<tr><th>{sw_html('dep.th_side')}</th><th class='num'>{sw_html('dep.th_settings')}</th>"
            f"<th class='num'>{sw_html('dep.th_lb')}</th><th class='num'>{sw_html('dep.th_alts')}</th>"
            f"<th class='num'>{sw_html('dep.th_killed')}</th><th class='num'>{sw_html('dep.th_score')}</th></tr>")
    body = "".join(f"<tr class='side' data-side='{_e(r['side'])}' data-killed='{r['killed']}' data-alts='{r['alts']}'>"
                   f"<td>{_e(r['side'])}</td><td class='num'>{r['settings']}</td><td class='num'>{r['lb']}</td>"
                   f"<td class='num'>{r['alts']}</td><td class='num'>{r['killed']}</td>"
                   f"<td class='num'>{_pct(r['killed'], r['alts'])}</td></tr>" for r in sc["rows"])
    return f"<div class='table-scroll'><table class='data dep-t dep-score'><thead>{head}</thead><tbody>{body}</tbody></table></div>"


def untested_list(items: list[dict]) -> str:
    lis = "".join(f"<li class='untested' data-setting='{_e(u['setting'])}' data-red='{'' if u['red'] is None else u['red']}'>"
                  f"<code class='nm'>{_e(u['setting'])}</code> {mark_tests(u['tests'])}"
                  + (f" <span class='dep-red'>{sw_html('dep.untested_red', n=u['red'])}</span>" if u["red"] else "") + "</li>"
                  for u in items)
    return f"<ul class='dep-untested'>{lis}</ul>"


def commands(data: dict) -> list[tuple[str, str]]:
    """The commands that repeat the runs: the traced read graph, the fuzz run where the code changed, the covering
    array of pairs (each a site word naming it and the command)."""
    folder = os.path.dirname(data["_path"])
    prev = f" --prev-json {data['_prev_path']}" if data.get("_prev_path") else ""
    py = "PYTHONPATH=src/python python"
    return [("dep.cmd_read", f"{py} tools/read_graph.py --out {folder}/{READ_GRAPH}"),
            ("dep.cmd_fuzz", f"{py} tools/fuzz_ledger.py --incremental --read-graph {folder}/{READ_GRAPH}{prev} "
                             f"--out {data['_path']}"),
            ("dep.cmd_pairs", f"{py} tools/covering_array.py --out {folder}/{COVERING}")]


def render(data: dict) -> str:
    a = analyse(data)
    rc = reach(data)
    a["read"] = rc["traced"]
    sides = side_of(data)
    a["why"] = slack_class(data)
    rs, ot, sc, hid = rescues(data, sides), others(data), score_by_side(data, sides), hidden(data)
    svg, width = heatmap(a)
    new = ledger_now(data)
    ledger_line = (sw_html("dep.ledger_new", n_new=len(new), names=", ".join(new)) if new else sw_html("dep.ledger_same"))
    mv = moved_since(data)
    moved_line = (f"<p class='dep-cap' data-moved='{mv['n_moved']}'>"
                  f"{sw_html('dep.moved_since' if a['n_math'] else 'dep.moved_since_plain', n_math=a['n_math'], **mv)}</p>"
                  ) if mv["n_moved"] else ""
    folder = os.path.dirname(data["_path"])
    n_lb, n_set = len(a["rows"]), len(data["settings"])
    run_line = (sw_html("dep.run_line", run=data["_run"], date=data["_date"], prev=data["_prev_run"], n_settings=n_set,
                        n_alts=len(data["singles"]), n_modules=len(data.get("baseline", {}))) if data.get("_prev")
                else sw_html("dep.run_line_one", run=data["_run"], date=data["_date"], n_settings=n_set,
                             n_alts=len(data["singles"]), n_modules=len(data.get("baseline", {}))))
    cmds = "".join(f"<li>{sw_html(k)} <code>{_e(c)}</code></li>" for k, c in commands(data))
    hidden_line = (f"<p class='dep-cap' data-hidden='{len(hid['alts'])}'>"
                   + _swh("dep.hidden", n_lb=n_lb, n_settings=n_set, n_before=hid["n_before"], prev=data["_prev_run"],
                          n_hidden=len(hid["alts"]), names=_H(", ".join(_alt_code(x, y) for x, y in hid["alts"])))
                   + "</p>") if hid["alts"] else ""
    lb_attr = f" data-lb='{n_lb}' data-lb-before='{hid['n_before']}'" if data.get("_prev") else ""
    read_cap = (f"<p class='dep-cap' data-traced='{rc['n_traced']}' data-static='{rc['n_static']}'>"
                f"{sw_html('dep.cap_read', col=sw('dep.col_read'), run=data['_run'], traced=rc['n_traced'], static=rc['n_static'])} "
                f"{sw_html('dep.cap_read_truer', setting=rc['widest'], n_static=rc['widest_static'], n_traced=rc['widest_traced'])}"
                "</p>") if rc["traced"] else ""
    rescue_sec = ""
    if rs["groups"]:
        one_line = (sw_html("dep.cap_rescue_one", n=rs["n"]) if not rs["both"]
                    else sw_html("dep.cap_rescue_split", n=rs["n"], n_one=rs["one"], n_both=rs["both"]))
        rescue_sec = f"""
<section id="rescues">
<h2>{sw_html('dep.sec_rescue')}</h2>
<p class="dep-cap dep-lead" data-rescues='{rs['n']}' data-one='{rs['one']}' data-both='{rs['both']}'>{sw_html('dep.cap_rescue', n_pairs=len(rs['groups']), n=rs['n'])} {sw_html('dep.cap_rescue_meaning')}</p>
<p class="dep-cap">{one_line}</p>
<p class='dep-cap' data-rows='{rs['rows']}' data-of='{rs['of']}'>{sw_html('dep.cap_rescue_ran', rows=rs['rows'], of=rs['of'])}</p>
{rescue_list(rs)}
</section>

<section id="other">
<h2>{sw_html('dep.sec_other')}</h2>
<details class='dep-other' data-all='{ot['n_all']}' data-rescue='{ot['n_rescue']}' data-together='{ot['n_together']}' data-numbers='{ot['n_numbers']}'>
<summary>{sw_html('dep.other_summary', n_other=ot['n_all'] - ot['n_rescue'], n_pairs=ot['n_pairs'])}</summary>
<p class="dep-cap">{sw_html('dep.cap_other', n_all=ot['n_all'], n_rescue=ot['n_rescue'], n_together=ot['n_together'], n_numbers=ot['n_numbers'])}</p>
<p class="dep-cap">{sw_html('dep.cap_other_top', n=len(ot['top']))}</p>
{other_table(ot)}
</details>
</section>
"""
    un = untested(data)
    score_sec = f"""
<section id="score">
<h2>{sw_html('dep.sec_score')}</h2>
<p class="dep-cap">{sw_html('dep.cap_score', killed=sc['killed'], alts=sc['alts'], pct=_pct(sc['killed'], sc['alts']))}</p>
{score_table(sc)}
<p class="dep-cap">{sw_html('dep.cap_untested_since' if un and all(u['read'] for u in un) else 'dep.cap_untested', n=len(un), run=data['_run'])}</p>
{untested_list(un)}
</section>
""" if sc["rows"] else ""
    body = f"""
<header class="hero">
  <h1>{sw_html('dep.title')}</h1>
  <p class="lead">{sw_html('dep.lead')}</p>
  <p>{sw_html('dep.lead_method')}</p>
  <p class="meta-line"{lb_attr}>{run_line} {ledger_line} {sw_html('dep.rerun')}</p>
  <ul class="dep-cmds">{cmds}</ul>
</header>

<section id="map">
<h2>{sw_html('dep.sec_map')}</h2>
<p class="dep-cap">{sw_html('dep.cap_map', n_lb=n_lb)}</p>
{hidden_line}
<p class="dep-cap">{sw_html('dep.cap_cell')} {sw_html('dep.cap_reached')}</p>
{read_cap}
{legend()}
<figure class="dep-fig" style="--dep-w: {width}px">{svg}</figure>
{table_alt(a)}
{f"<p class='dep-cap'>{sw_html('dep.every_part', names=', '.join(a['every']))}</p>" if a['every'] else ''}
<p class="dep-cap">{sw_html('dep.math_line', n_math=a['n_math'])}</p>
{moved_line}
</section>
{rescue_sec}{score_sec}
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

<section id="code" class="page-foot">
<h2>{sw_html('dep.sec_code')}</h2>
<ul>
  <li>{sw_html('dep.code_run')} {', '.join(_code('tools/' + t) for t in ('fuzz_ledger.py', 'read_graph.py', 'covering_array.py', 'mutation_score.py'))}</li>
  <li>{sw_html('dep.code_data')} {', '.join(_code(folder + '/' + f) for f in (os.path.basename(data['_path']), READ_GRAPH, MUTATION, COVERING, 'lab_notes.md') if (ROOT / folder / f).is_file())}{(', ' + _code(data['_prev_path'])) if data.get('_prev_path') else ''}</li>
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
