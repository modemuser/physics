#!/usr/bin/env python3
"""numwatch: every number of the package watched as an object, with the source left as it is (step 1 of the numbers
plan, 15 Dec). Read-only: no file of the package changes; the output goes to .numwatch/ (git-ignored).

    python tools/numwatch.py census [--compare] [--slow] [--out DIR] [test.module ...]
        The import rewriter compiles each module of physics.* (not physics.tests) from source, in memory, with every
        numeric literal rewritten to __num__(value, site); __num__ counts the hit and returns the value unchanged. It
        runs the modules of physics.tests.run_all (or the test modules named) and writes census.json: per literal site
        (file:line:col) its value, its kind, its hits and the test modules that evaluated it; and dead.txt, the literals
        no test evaluates, grouped by file. It prints the sites, the sites run, the sites never run (the candidates for
        dead code), the hottest sites and the slowdown. --compare first runs the same tests without the rewriter in a
        subprocess and checks that every test ends the same (mark, message, printed output).
    python tools/numwatch.py names [--json]
        A static graph name -> users over the package, its tests and tools/ (and holodeck/): the module-level UPPERCASE
        constants, the public names of physics.math.alphabet and the Settings of physics.config. Lists the names never used,
        those used only in their own module and those used only by tests.
    python tools/numwatch.py sheets [--out DIR]
        Every number shown in a cell of the sheets (physics.observer.sheets.cheatsheet's render and render_big, with
        sheets/cells/*.tsv; physics.observer.sheets.machine_sheet, physics.observer.sheets.views_sheet and physics.observer.sheets.rotation_sheet), by row, each
        classified (rule 10: a number appears only as the output of a tested law):
          produced   produced by a package function at build time (an f-string, str() or format() of a computed value);
          formula    typed in a cell as part of a formula (an exponent, a coefficient, a term with a symbol);
          equal      typed, and equal to a package output (a value a package function returns while the tests the row
                     cites run; else while any test the sheet cites runs);
          none       typed, and matching no package output;
          unplaced   neither recorded as produced nor found in a source string (reported, not guessed).
        Writes sheets.json; prints the summary per sheet and the 20 worst rows.

The kinds of a literal site follow the survey (numbers-inventory.md, section 1), re-implemented as an AST heuristic:
  a  0 and 1 as identities             e  tolerances, numerics by name, 10^k scales
  b  a structural count with a holder   f  indices, slices, axis=
     (8, 9, 15, 30, 60, 120, 240, 248, 1j)  g  plotting, formatting, colours, sheets
  c  a count or ratio with no name      h  a put-in-looking float (not dyadic, not 10^k) outside config and data
  d  exponents, halving, signs          data  config.py, data/*.py (the ledger and the data modules)
"""
from __future__ import annotations

import argparse
import ast
import bisect
import collections
import contextlib
import hashlib
import importlib
import importlib.abc
import importlib.machinery
import io
import json
import math
import os
import pathlib
import re
import subprocess
import sys
import time
from fractions import Fraction
from typing import Any, Callable

ROOT = pathlib.Path(__file__).resolve().parent.parent
SRC = ROOT / "src" / "python"
PKG = SRC / "physics"
TESTS = PKG / "tests"
OUT = ROOT / ".numwatch"
NUMERIC = (int, float, complex)
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))


def log(*a: object) -> None:
    print(*a, flush=True)


# ---- the files -------------------------------------------------------------------------------------------------------

def _walk(base: pathlib.Path, skip: tuple[pathlib.Path, ...] = ()) -> list[pathlib.Path]:
    out: list[pathlib.Path] = []
    for d, dirs, files in os.walk(base):
        dirs[:] = sorted(x for x in dirs if x != "__pycache__" and pathlib.Path(d, x) not in skip)
        out += [pathlib.Path(d, f) for f in sorted(files) if f.endswith(".py")]
    return out


def package_files() -> list[pathlib.Path]:
    """the package's modules, not its tests"""
    return _walk(PKG, (TESTS,))


def test_files() -> list[pathlib.Path]:
    return _walk(TESTS)


def outside_files() -> list[pathlib.Path]:
    """the users outside the package: tools/ (not tools/migrate) and holodeck/"""
    out = _walk(ROOT / "tools", (ROOT / "tools" / "migrate",)) if (ROOT / "tools").is_dir() else []
    return out + (_walk(ROOT / "holodeck") if (ROOT / "holodeck").is_dir() else [])


def rel(p: pathlib.Path | str) -> str:
    return pathlib.Path(p).resolve().relative_to(PKG).as_posix()


def module_of(p: pathlib.Path) -> str:
    """physics.a.b for physics/a/b.py, physics.a for physics/a/__init__.py; tools.x for an outside file"""
    try:
        parts = rel(p)[:-3].split("/")
        head = ["physics"]
    except ValueError:
        parts = pathlib.Path(p).resolve().relative_to(ROOT).as_posix()[:-3].split("/")
        head = []
    if parts[-1] == "__init__":
        parts = parts[:-1]
    return ".".join(head + parts)


# ---- the kinds of a literal site -------------------------------------------------------------------------------------

KINDS = {"a": "0 and 1 as identities", "b": "structural count, a holder exists",
         "c": "structural count or ratio, no shared name", "d": "exponents, halving, signs",
         "e": "tolerances, numerics, 10^k scales", "f": "indices, slices, axis=",
         "g": "plotting, formatting, colours, sheets", "h": "put-in-looking float outside config and data",
         "data": "config, data/*.py"}
HOLDERS = {8, 9, 15, 30, 60, 120, 240, 248}
AXIS_KW = {"axis", "axes", "ndmin"}
DRAW_KW = {"color", "colour", "fontsize", "figsize", "dpi", "linewidth", "lw", "zorder", "markersize", "ms", "fc", "ec"}
PLOT_CALLS = {"plot", "scatter", "text", "figure", "subplots", "savefig", "imshow", "fill_between", "annotate",
              "set_xlim", "set_ylim", "axhline", "axvline", "bar", "barh", "hist", "legend", "set_title", "set_xlabel",
              "set_ylabel",
              "add_patch", "Circle", "Rectangle", "Line2D", "colorbar", "contour", "quiver", "grid", "rgb", "hsv"}
DRAW_FUNC = re.compile(r"render|figure|draw|plot|_tex\b|^tex_|html|svg|colou?r|_page\b", re.I)


def _numerics_names() -> set[str]:
    """the NUMERICS name parts of tests/test_numbers.py (rule 10's numerics settings), read from its source"""
    try:
        tree = ast.parse((TESTS / "test_numbers.py").read_text(encoding="utf-8"))
        for n in tree.body:
            if isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id == "NUMERICS" for t in n.targets):
                return set(ast.literal_eval(n.value))
    except (OSError, SyntaxError, ValueError):
        pass
    return {"tol", "tolerance", "eps", "rtol", "atol", "step", "steps", "dt", "iter", "maxiter", "grid", "size", "seed",
            "samples", "dpi", "digits", "width", "height", "color", "colour"}


NUMERICS = _numerics_names()


def _numerics_name(name: str | None) -> bool:
    return bool(name) and any(part in NUMERICS for part in str(name).lower().split("_"))


def _target_names(t: ast.AST) -> list[str]:
    if isinstance(t, ast.Name):
        return [t.id]
    if isinstance(t, ast.Attribute):
        return [t.attr]
    if isinstance(t, (ast.Tuple, ast.List)):
        return [n for e in t.elts for n in _target_names(e)]
    return []


def _numerics_roots(tree: ast.AST) -> set[int]:
    """ids of the value nodes bound to a numerics name (as tests/test_numbers.py exempts them)"""
    skip: set[int] = set()
    for n in ast.walk(tree):
        if isinstance(n, ast.Assign) and any(_numerics_name(x) for t in n.targets for x in _target_names(t)):
            skip.add(id(n.value))
        elif isinstance(n, (ast.AnnAssign, ast.AugAssign)) and n.value is not None \
                and any(_numerics_name(x) for x in _target_names(n.target)):
            skip.add(id(n.value))
        elif isinstance(n, ast.For) and any(_numerics_name(x) for x in _target_names(n.target)):
            skip.add(id(n.iter))
        elif isinstance(n, ast.keyword) and _numerics_name(n.arg):
            skip.add(id(n.value))
        elif isinstance(n, ast.arguments):
            pos = n.posonlyargs + n.args
            for a, d in zip(pos[len(pos) - len(n.defaults):], n.defaults):
                if _numerics_name(a.arg):
                    skip.add(id(d))
            for a, d in zip(n.kwonlyargs, n.kw_defaults):
                if d is not None and _numerics_name(a.arg):
                    skip.add(id(d))
    return skip


def _fname(f: ast.AST) -> str:
    return f.id if isinstance(f, ast.Name) else f.attr if isinstance(f, ast.Attribute) else ""


def _pow10(v: float) -> bool:
    a = abs(v)
    return a > 0 and a != 1 and math.isfinite(a) and abs(a / 10.0 ** round(math.log10(a)) - 1) < 1e-12


def _dyadic(v: float) -> bool:
    try:
        d = Fraction(repr(v)).denominator             # the number as typed: 0.3 is 3/10
    except (ValueError, OverflowError):
        return False
    return d & (d - 1) == 0


def scan_file(path: pathlib.Path, tree: ast.AST) -> list[dict]:
    """every numeric literal of one module: line, col, value, kind, enclosing function, in a __main__ block; with the
    node's id (to rewrite the same tree)"""
    r = rel(path)
    data = r == "config.py" or r.startswith("data/")
    parent: dict[int, ast.AST] = {}
    for n in ast.walk(tree):
        for ch in ast.iter_child_nodes(n):
            parent[id(ch)] = n
    numerics = _numerics_roots(tree)
    out = []
    for node in ast.walk(tree):
        if not (isinstance(node, ast.Constant) and type(node.value) in NUMERIC):
            continue
        chain = []
        p = parent.get(id(node))
        while p is not None:
            chain.append(p)
            p = parent.get(id(p))
        if any(isinstance(a, ast.pattern) for a in chain):
            continue                                                    # match patterns stay literal
        func = ".".join(reversed([a.name for a in chain
                                  if isinstance(a, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef))]))
        main = any(isinstance(a, ast.If) and "__main__" in ast.unparse(a.test) and "__name__" in ast.unparse(a.test)
                   for a in chain)
        kind = "data" if data else _kind(node, chain, numerics, func)
        out.append({"id": id(node), "line": node.lineno, "col": node.col_offset, "value": node.value, "kind": kind,
                    "func": func, "main": main})
    return out


def _kind(node: ast.Constant, chain: list[ast.AST], numerics: set[int], func: str) -> str:
    v = node.value
    cur: ast.AST = node
    par = chain[0] if chain else None
    k = 0
    while isinstance(par, ast.UnaryOp) and k + 1 < len(chain):
        cur, k = par, k + 1
        par = chain[k]
    # f: an index, a slice, axis=
    c, j = cur, k
    p = par
    while isinstance(p, (ast.Slice, ast.Tuple)) and j + 1 < len(chain):
        c, j = p, j + 1
        p = chain[j]
    if isinstance(p, ast.Subscript) and c is p.slice:
        return "f"
    if isinstance(par, ast.keyword) and par.arg in AXIS_KW:
        return "f"
    if type(v) is not complex and v in (0, 1):
        return "a"
    # d: an exponent, a halving, a sign, a root's argument
    if isinstance(par, ast.BinOp):
        if isinstance(par.op, ast.Pow) and cur is par.right:
            return "d"
        if isinstance(par.op, (ast.Div, ast.FloorDiv)) and cur is par.right and v == 2:
            return "d"
        if isinstance(par.op, ast.Mult) and (v == 0.5 or (cur is not node and v == 1)):
            return "d"
    if isinstance(par, ast.Call) and _fname(par.func) == "sqrt":
        return "d"
    # e: numerics by name, a power of ten
    if any(id(a) in numerics for a in [node, *chain]):
        return "e"
    if type(v) is not complex and _pow10(v):
        return "e"
    # g: drawing and formatting
    for a in chain:
        if isinstance(a, ast.stmt):
            break
        if isinstance(a, ast.Call) and _fname(a.func) in PLOT_CALLS:
            return "g"
        if isinstance(a, ast.keyword) and a.arg in DRAW_KW:
            return "g"
    if v == 255 or DRAW_FUNC.search(func or ""):
        return "g"
    # h: a float that looks put in
    if type(v) is float and not _dyadic(v):
        return "h"
    if v == 1j or (type(v) is not complex and v in HOLDERS):
        return "b"
    return "c"


# ---- the import rewriter ---------------------------------------------------------------------------------------------

class _Loader(importlib.machinery.SourceFileLoader):
    """compiles from source with a transform of the tree; writes no bytecode; puts the rewriter's names in the module"""
    transform: Callable[[pathlib.Path, ast.Module], ast.Module]
    inject: dict[str, Any] = {}

    def get_code(self, fullname: str):                  # type: ignore[override]
        path = self.get_filename(fullname)
        src = self.get_data(path).decode("utf-8")
        tree = ast.parse(src, path)
        tree = ast.fix_missing_locations(type(self).transform(pathlib.Path(path), tree))
        return compile(tree, path, "exec", dont_inherit=True)

    def exec_module(self, module) -> None:              # type: ignore[override]
        module.__dict__.update(type(self).inject)
        super().exec_module(module)


class _Finder(importlib.abc.MetaPathFinder):
    def __init__(self, loader_cls: type[_Loader]):
        self.loader_cls = loader_cls

    def find_spec(self, fullname, path, target=None):  # type: ignore[override]
        if not (fullname == "physics" or fullname.startswith("physics.")):
            return None
        if fullname == "physics.tests" or fullname.startswith("physics.tests."):
            return None
        spec = importlib.machinery.PathFinder.find_spec(fullname, path)
        if spec is None or type(spec.loader) is not importlib.machinery.SourceFileLoader:
            return spec
        spec.loader = self.loader_cls(fullname, spec.origin)
        return spec


def install(transform: Callable[[pathlib.Path, ast.Module], ast.Module], inject: dict[str, Any]) -> None:
    """put the rewriter first on sys.meta_path; physics must not be imported yet"""
    assert "physics" not in sys.modules, "install the rewriter before the first import of physics"
    sys.dont_write_bytecode = True
    cls = type("_RewritingLoader", (_Loader,), {"transform": staticmethod(transform), "inject": inject})
    sys.meta_path.insert(0, _Finder(cls))


# ---- census ----------------------------------------------------------------------------------------------------------

class Census:
    """every literal site of the package, its hits, and the rewrite that counts them"""

    def __init__(self) -> None:
        self.index: dict[tuple[str, int, int], int] = {}
        self.info: list[dict] = []
        self.hits: list[int] = []
        self.loaded: dict[str, set[int]] = {}           # rel -> the site indices of the source as imported

    def _add(self, r: str, s: dict) -> int:
        key = (r, s["line"], s["col"])
        i = self.index.get(key)
        if i is not None and self.info[i]["value"] == repr(s["value"]):
            return i
        i = len(self.info)
        self.index[key] = i
        self.info.append({"file": r, "line": s["line"], "col": s["col"], "value": repr(s["value"]), "kind": s["kind"],
                          "func": s["func"], "main": s["main"]})
        self.hits.append(0)
        return i

    def prepass(self) -> None:
        for p in package_files():
            try:
                tree = ast.parse(p.read_text(encoding="utf-8"), str(p))
            except SyntaxError:
                continue
            for s in scan_file(p, tree):
                self._add(rel(p), s)

    def transform(self, path: pathlib.Path, tree: ast.Module) -> ast.Module:
        r = rel(path)
        ids = {s["id"]: self._add(r, s) for s in scan_file(path, tree)}
        self.loaded[r] = set(ids.values())
        return _NumRewrite(ids).visit(tree)


class _NumRewrite(ast.NodeTransformer):
    def __init__(self, ids: dict[int, int]):
        self.ids = ids

    def visit_match_case(self, node: ast.match_case) -> ast.match_case:   # the pattern stays literal
        if node.guard is not None:
            node.guard = self.visit(node.guard)
        node.body = [self.visit(s) for s in node.body]
        return node

    def visit_Constant(self, node: ast.Constant) -> ast.AST:
        i = self.ids.get(id(node))
        if i is None:
            return node
        return ast.copy_location(ast.Call(ast.Name("__num__", ast.Load()), [node, ast.Constant(i)], []), node)


def _make_num(hits: list[int]) -> Callable[[Any, int], Any]:
    def __num__(v, i, _h=hits):
        _h[i] += 1
        return v
    return __num__


def _suite(modules: list[str]) -> list[tuple[str, Any]]:
    if modules:
        return [(m, importlib.import_module(m)) for m in modules]
    from physics.tests import run_all
    return list(run_all.MODULES)


def run_tests(mod: Any, label: str, slow: bool) -> list[dict]:
    """every test_ function of a module, as physics.tests.run_all runs them; printed output captured"""
    slow_set = set(getattr(mod, "SLOW", []))
    items = sorted(((n, f) for n, f in vars(mod).items() if n.startswith("test_") and callable(f)), key=lambda x: x[0])
    res = []
    for name, fn in items:
        t0 = time.perf_counter()
        buf = io.StringIO()
        if name in slow_set and not slow:
            mark, msg = "skip", "slow"
        else:
            try:
                with contextlib.redirect_stdout(buf):
                    r = fn()
                mark = ("skip" if r == "skip" else
                        "xfail" if isinstance(r, str) and r.startswith("expected failure") else "ok")
                msg = ""
            except Exception as e:                              # noqa: BLE001
                mark, msg = "FAIL", f"{type(e).__name__}: {e}"[:400]
        res.append({"module": label, "test": name, "mark": mark, "msg": msg,
                    "out": hashlib.sha1(buf.getvalue().encode()).hexdigest()[:12],
                    "s": round(time.perf_counter() - t0, 3)})
    return res


def _estimate(out: pathlib.Path, labels: list[str], factor: float) -> str:
    for name in ("census-plain.json", "census.json"):
        f = out / name
        if f.exists():
            try:
                old = json.loads(f.read_text())
            except ValueError:
                continue
            per = collections.Counter()
            for t in old.get("tests", []):
                per[t["module"]] += t["s"]
            known = [per[label] for label in labels if label in per]
            if known:
                base = sum(known) * len(labels) / len(known)
                return f"about {base * factor:.0f} s ({name} of an earlier run x {factor:.2f})"
    return f"unknown ({len(labels)} modules; the survey measured the rewriter at 1.15x of a plain run)"


def census_run(modules: list[str], out: pathlib.Path, slow: bool, plain: bool, quiet: bool,
               plain_tests: list[dict] | None = None) -> dict:
    t_start = time.perf_counter()
    C = None if plain else Census()
    if C is not None:
        C.prepass()
        install(C.transform, {"__num__": _make_num(C.hits)})
    tag = "plain" if plain else "census"
    t0 = time.perf_counter()
    pairs = _suite(modules)
    t_import = time.perf_counter() - t0
    labels = [label for label, _ in pairs]
    if plain_tests is not None:
        per = collections.Counter()
        for t in plain_tests:
            per[t["module"]] += t["s"]
        est = f"about {sum(per.values()) * 1.25:.0f} s (the plain run just done x 1.25)"
    else:
        est = _estimate(out, labels, 1.0 if plain else 1.25)
    if not quiet:
        log(f"[{tag}] {len(pairs)} test modules imported in {t_import:.1f} s; estimate for the tests: {est}")
    mods_of: dict[int, list[int]] = collections.defaultdict(list)
    if C is not None:
        for i, h in enumerate(C.hits):
            if h:
                mods_of[i].append(0)                         # 0: the imports
    tests: list[dict] = []
    t1 = time.perf_counter()
    for k, (label, mod) in enumerate(pairs, start=1):
        snap = C.hits[:] if C is not None else None
        tm = time.perf_counter()
        res = run_tests(mod, label, slow)
        tests += res
        if C is not None and snap is not None:
            h = C.hits
            for i in [i for i, (a, b) in enumerate(zip(h, snap)) if a != b]:
                mods_of[i].append(k)
            for i in range(len(snap), len(h)):
                if h[i]:
                    mods_of[i].append(k)
        if not quiet:
            c = collections.Counter(t["mark"] for t in res)
            el = time.perf_counter() - t1
            log(f"[{tag} {k}/{len(pairs)}] {label}: {c['ok']} ok, {c['xfail']} xfail, {c['FAIL']} FAIL, "
                f"{c['skip']} skip "
                f"({time.perf_counter() - tm:.1f} s; elapsed {el:.0f} s, eta {el / k * (len(pairs) - k):.0f} s)")
    t_tests = time.perf_counter() - t1
    result: dict[str, Any] = {"mode": "plain" if plain else "census", "modules": ["(import)", *labels],
                              "time": {"import": round(t_import, 2), "tests": round(t_tests, 2),
                                       "total": round(time.perf_counter() - t_start, 2)},
                              "tests": tests}
    if C is None:
        return result
    sites = []
    for i, info in enumerate(C.info):
        r = info["file"]
        if r in C.loaded and i not in C.loaded[r]:
            continue                                           # the source changed after the prepass: stale site
        sites.append({**info, "site": f"{r}:{info['line']}:{info['col']}", "imported": r in C.loaded,
                      "hits": C.hits[i], "by": mods_of.get(i, [])})
    result["sites"] = sites
    return result


def _tools_words() -> set[str]:
    words: set[str] = set()
    for p in outside_files():
        try:
            words |= set(re.findall(r"[A-Za-z_]\w*", p.read_text(encoding="utf-8")))
        except OSError:
            pass
    return words


def census_summary(res: dict, plain: dict | None) -> dict:
    sites = res["sites"]
    words = _tools_words()
    files = {s["file"] for s in sites}
    imported = {s["file"] for s in sites if s["imported"]}
    run = [s for s in sites if s["hits"]]
    never = [s for s in sites if not s["hits"]]
    for s in never:
        top = s["func"].split(".")[0] if s["func"] else ""
        s["why"] = ("module not imported" if not s["imported"] else "__main__ block" if s["main"] else
                    "function named in tools/" if top and top in words else "dead candidate")
    why = collections.Counter(s["why"] for s in never)
    dead = [s for s in never if s["why"] == "dead candidate"]
    per_file = collections.defaultdict(lambda: [0, 0, 0])
    for s in sites:
        per_file[s["file"]][0] += 1
        per_file[s["file"]][1] += bool(s["hits"])
    for s in dead:
        per_file[s["file"]][2] += 1
    by_kind = {}
    for k in KINDS:
        ks = [s for s in sites if s["kind"] == k]
        by_kind[k] = {"sites": len(ks), "run": sum(1 for s in ks if s["hits"]),
                      "dead candidates": sum(1 for s in ks if s.get("why") == "dead candidate")}
    hottest = sorted(run, key=lambda s: -s["hits"])[:20]
    summary: dict[str, Any] = {
        "sites": len(sites), "files": len(files), "files_imported": len(imported),
        "sites_in_imported": sum(1 for s in sites if s["imported"]),
        "sites_run": len(run), "sites_never_run": len(never), "never_run_why": dict(why),
        "dead_candidates": len(dead), "evaluations": sum(s["hits"] for s in sites),
        "modules_not_imported": sorted(files - imported),
        "hottest": [(s["site"], s["value"], s["kind"], s["hits"], len(s["by"])) for s in hottest],
        "by_kind": by_kind,
        "dead_files": sorted(((f, a, b, c) for f, (a, b, c) in per_file.items() if c), key=lambda x: -x[3])[:30],
        "time": res["time"],
    }
    if plain is not None:
        summary["time_plain"] = plain["time"]
        summary["slowdown"] = round(res["time"]["total"] / max(plain["time"]["total"], 1e-9), 3)
        summary["slowdown_tests"] = round(res["time"]["tests"] / max(plain["time"]["tests"], 1e-9), 3)
    return summary


def compare(plain: list[dict], rewritten: list[dict]) -> dict:
    a = {(t["module"], t["test"]): t for t in plain}
    b = {(t["module"], t["test"]): t for t in rewritten}
    differ = []
    for key in sorted(set(a) & set(b)):
        x, y = a[key], b[key]
        if (x["mark"], x["msg"]) != (y["mark"], y["msg"]):
            differ.append({"test": "::".join(key), "plain": [x["mark"], x["msg"]], "rewritten": [y["mark"], y["msg"]]})
        elif x["out"] != y["out"]:
            differ.append({"test": "::".join(key), "plain": "printed output", "rewritten": "differs (timings?)"})
    return {"compared": len(set(a) & set(b)), "missing": sorted("::".join(k) for k in set(a) ^ set(b)),
            "differ": differ, "marks_differ": sum(1 for d in differ if d["plain"] != "printed output")}


def write_dead(res: dict, path: pathlib.Path) -> None:
    by_file = collections.defaultdict(list)
    for s in res["sites"]:
        if not s["hits"]:
            by_file[s["file"]].append(s)
    lines = ["# literals no test evaluates, grouped by file: line:col value kind function (why)", ""]
    for f in sorted(by_file, key=lambda f: (-len(by_file[f]), f)):
        ss = by_file[f]
        lines.append(f"{f}  ({len(ss)} never run)")
        for s in sorted(ss, key=lambda s: (s["line"], s["col"])):
            lines.append(f"    {s['line']}:{s['col']}  {s['value']}  {s['kind']}  {s['func'] or '<module>'}  "
                         f"({s['why']})")
    path.write_text("\n".join(lines) + "\n")


def print_census(summary: dict, cmp: dict | None) -> None:
    s = summary
    log(f"\nsites {s['sites']} in {s['files']} files ({s['files_imported']} imported by the tests, "
        f"{s['sites_in_imported']} sites there)")
    log(f"run {s['sites_run']}, never run {s['sites_never_run']}: " +
        ", ".join(f"{k} {v}" for k, v in sorted(s['never_run_why'].items(), key=lambda kv: -kv[1])))
    log(f"evaluations {s['evaluations']:,}; time {s['time']['total']:.1f} s (import {s['time']['import']:.1f}, "
        f"tests {s['time']['tests']:.1f})" + (f"; plain {s['time_plain']['total']:.1f} s, slowdown {s['slowdown']}x "
                                               f"(tests alone {s['slowdown_tests']}x)" if "slowdown" in s else ""))
    if cmp is not None:
        log(f"compared {cmp['compared']} tests with and without the rewriter: {cmp['marks_differ']} end differently, "
            f"{len(cmp['differ']) - cmp['marks_differ']} print differently, {len(cmp['missing'])} missing")
    log("by kind: " + "; ".join(f"{k} {v['sites']} ({v['run']} run, {v['dead candidates']} dead)"
                                for k, v in s["by_kind"].items()))
    log("dead candidates, top files (dead / sites / run):")
    for f, a, b, c in s["dead_files"][:15]:
        log(f"  {c:5d} / {a:5d} / {b:5d}  {f}")
    if s["modules_not_imported"]:
        log(f"modules no test imports ({len(s['modules_not_imported'])}): " + ", ".join(s["modules_not_imported"]))
    log("hottest sites:")
    for site, v, k, n, m in s["hottest"][:15]:
        log(f"  {n:>12,}  {site}  {v}  ({k}; {m} modules)")


def cmd_census(args: argparse.Namespace) -> int:
    out = pathlib.Path(args.out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    if args.plain:
        res = census_run(args.modules, out, args.slow, True, args.quiet)
        (out / "census-plain.json").write_text(json.dumps(res, indent=1))
        return 0
    plain = None
    if args.compare:
        cmd = [sys.executable, str(pathlib.Path(__file__).resolve()), "census", "--plain", "--out", str(out)]
        cmd += (["--slow"] if args.slow else []) + (["--quiet"] if args.quiet else []) + list(args.modules)
        if not args.quiet:
            log("[census] the plain run first, without the rewriter, in a subprocess")
        r = subprocess.run(cmd, cwd=str(SRC))
        if r.returncode:
            log(f"the plain run failed ({r.returncode})")
            return r.returncode
        plain = json.loads((out / "census-plain.json").read_text())
    res = census_run(args.modules, out, args.slow, False, args.quiet, plain["tests"] if plain else None)
    cmp = compare(plain["tests"], res["tests"]) if plain else None
    summary = census_summary(res, plain)
    res["summary"] = summary
    res["comparison"] = cmp
    res["kinds"] = KINDS
    (out / "census.json").write_text(json.dumps(res))
    write_dead(res, out / "dead.txt")
    if not args.quiet:
        print_census(summary, cmp)
        log(f"\nwrote {out / 'census.json'} and {out / 'dead.txt'}")
    return 0


# ---- names -----------------------------------------------------------------------------------------------------------

UPPER = re.compile(r"^_*[A-Z][A-Z0-9_]*$")
_POINTER = re.compile(r"(?:\bfn:)?\b((?:physics\.)?[a-z_][a-z0-9_]*(?:\.[a-z_][a-z0-9_]*)*)\.([A-Za-z_]\w*)\b")


class _File:
    def __init__(self, path: pathlib.Path, role: str):
        self.path, self.role = path, role
        self.module = module_of(path)
        self.is_pkg = path.name == "__init__.py"
        self.tree = ast.parse(path.read_text(encoding="utf-8"), str(path))
        self.modalias: dict[str, str] = {}
        self.fromimp: dict[str, tuple[str, str]] = {}


def _top_statements(body: list[ast.stmt]):
    for st in body:
        yield st
        if isinstance(st, (ast.If, ast.Try, ast.With, ast.For, ast.While)):
            for field in ("body", "orelse", "finalbody", "handlers"):
                for sub in getattr(st, field, []) or []:
                    if isinstance(sub, ast.ExceptHandler):
                        yield from _top_statements(sub.body)
                    elif isinstance(sub, ast.stmt):
                        yield from _top_statements([sub])


def names_report() -> dict:
    """the static graph name -> users: module-level UPPERCASE constants of the package, the public names of the
    alphabet, the Settings of config; with the names never used, used only in their own module, only by tests"""
    files = [_File(p, "package") for p in package_files()]
    files += [_File(p, "tests") for p in test_files() if p.name != "test_numwatch.py"]   # its allow-list names them
    for p in outside_files():
        try:
            files.append(_File(p, "tools"))
        except SyntaxError:
            pass
    modules = {f.module: f for f in files}

    def resolve_from(f: _File, node: ast.ImportFrom) -> str:
        if node.level == 0:
            return node.module or ""
        pkg = f.module if f.is_pkg else f.module.rpartition(".")[0]
        for _ in range(node.level - 1):
            pkg = pkg.rpartition(".")[0]
        return pkg + ("." + node.module if node.module else "")

    for f in files:
        for node in ast.walk(f.tree):
            if isinstance(node, ast.Import):
                for a in node.names:
                    if a.asname:
                        f.modalias[a.asname] = a.name
                    else:
                        f.modalias[a.name.split(".")[0]] = a.name.split(".")[0]
            elif isinstance(node, ast.ImportFrom):
                base = resolve_from(f, node)
                for a in node.names:
                    full = f"{base}.{a.name}"
                    if full in modules:
                        f.modalias[a.asname or a.name] = full
                    elif a.name != "*":
                        f.fromimp[a.asname or a.name] = (base, a.name)

    # the definitions
    defs: dict[tuple[str, str], dict] = {}
    for f in files:
        if f.role != "package":
            continue
        for st in _top_statements(f.tree.body):
            targets = []
            if isinstance(st, ast.Assign):
                targets = [n for t in st.targets for n in _target_names(t) if isinstance(t, (ast.Name, ast.Tuple))]
            elif isinstance(st, ast.AnnAssign) and isinstance(st.target, ast.Name):
                targets = [st.target.id]
            for n in targets:
                if UPPER.match(n) and not n.startswith("__"):
                    defs.setdefault((f.module, n), {"kind": "constant", "file": rel(f.path), "line": st.lineno})
            if f.module == "physics.math.alphabet":
                names = targets if isinstance(st, (ast.Assign, ast.AnnAssign)) else \
                    [st.name] if isinstance(st, (ast.FunctionDef, ast.ClassDef, ast.AsyncFunctionDef)) else []
                for n in names:
                    if not n.startswith("_"):
                        defs[(f.module, n)] = {"kind": "alphabet", "file": rel(f.path), "line": st.lineno}
    settings: dict[str, dict] = {}
    aliases: dict[str, str] = {}
    self_refs: set[int] = set()                     # config's own naming of its settings: not a use
    cfg = modules.get("physics.config")
    if cfg is not None:
        for node in ast.walk(cfg.tree):
            if isinstance(node, ast.Call) and _fname(node.func) == "Setting":
                arg = node.args[0] if node.args else next((k.value for k in node.keywords if k.arg == "name"), None)
                if isinstance(arg, ast.Constant) and isinstance(arg.value, str):
                    settings.setdefault(arg.value, {"kind": "setting", "file": "config.py", "line": node.lineno})
                    self_refs.add(id(arg))
            if isinstance(node, ast.Assign) and isinstance(node.value, ast.Dict) \
                    and any(isinstance(t, ast.Name) and t.id == "_ALIASES" for t in node.targets):
                for k, v in zip(node.value.keys, node.value.values):
                    if isinstance(k, ast.Constant) and isinstance(v, ast.Constant):
                        aliases[str(k.value)] = str(v.value)
                        self_refs |= {id(k), id(v)}

    def origin(module: str, name: str, depth: int = 0) -> tuple[str, str] | None:
        if (module, name) in defs:
            return module, name
        m = modules.get(module)
        if m is None or depth > 6 or name not in m.fromimp:
            return None
        return origin(*m.fromimp[name], depth + 1)

    def chain_module(f: _File, node: ast.AST) -> str | None:
        if isinstance(node, ast.Name):
            return f.modalias.get(node.id)
        if isinstance(node, ast.Attribute):
            m = chain_module(f, node.value)
            if m and f"{m}.{node.attr}" in modules:
                return f"{m}.{node.attr}"
        return None

    users: dict[tuple[str, str], dict[str, set[str]]] = collections.defaultdict(lambda: collections.defaultdict(set))
    set_users: dict[str, dict[str, set[str]]] = collections.defaultdict(lambda: collections.defaultdict(set))

    def use(key: tuple[str, str] | None, f: _File) -> None:
        if key is None:
            return
        role = "own" if f.module == key[0] else f.role
        users[key][role].add(rel(f.path) if f.role != "tools" else f.path.relative_to(ROOT).as_posix())

    def use_setting(name: str, f: _File) -> None:
        name = aliases.get(name, name)
        if name in settings:
            role = "own" if f.module == "physics.config" else f.role
            set_users[name][role].add(rel(f.path) if f.role != "tools" else f.path.relative_to(ROOT).as_posix())

    for f in files:
        for node in ast.walk(f.tree):
            if isinstance(node, ast.ImportFrom):
                base = resolve_from(f, node)
                for a in node.names:
                    if a.name == "*" and base in modules:
                        for (m, n) in list(defs):
                            if m == base and not n.startswith("_"):
                                use((m, n), f)
                    elif f"{base}.{a.name}" not in modules:
                        use(origin(base, a.name), f)
            elif isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load):
                if (f.module, node.id) in defs:
                    use((f.module, node.id), f)
                elif node.id in f.fromimp:
                    use(origin(*f.fromimp[node.id]), f)
            elif isinstance(node, ast.Attribute):
                m = chain_module(f, node.value)
                if m:
                    use(origin(m, node.attr), f)
            elif isinstance(node, ast.Call) and _fname(node.func) in ("getattr", "hasattr") and len(node.args) >= 2 \
                    and isinstance(node.args[1], ast.Constant) and isinstance(node.args[1].value, str):
                m = chain_module(f, node.args[0])
                if m:
                    use(origin(m, node.args[1].value), f)
                else:                                           # a module known only at run time: every holder
                    for key in [k for k in defs if k[1] == node.args[1].value]:
                        use(key, f)
            if isinstance(node, ast.Constant) and isinstance(node.value, str) and id(node) not in self_refs:
                s = node.value
                if s in settings or s in aliases:
                    use_setting(s, f)
                if "=" in s and re.fullmatch(r"(\s*\w+\s*=[^;=]*;?)+", s):
                    for k in re.findall(r"(\w+)\s*=", s):
                        use_setting(k, f)
                if "." in s and len(s) < 400:
                    for mod, name in _POINTER.findall(s):
                        mod = mod if mod.startswith("physics") else "physics." + mod
                        use(origin(mod, name), f)
            if isinstance(node, ast.Call) and _fname(node.func) in ("override", "set", "get", "setting", "reset"):
                for kw in node.keywords:
                    if kw.arg:
                        use_setting(kw.arg, f)
                    elif isinstance(kw.value, ast.Dict):
                        for k in kw.value.keys:
                            if isinstance(k, ast.Constant) and isinstance(k.value, str):
                                use_setting(k.value, f)

    out: dict[str, dict] = {}

    def entry(d: dict, u: dict[str, set[str]]) -> dict:
        return {**d, "own": bool(u.get("own")), "package": sorted(u.get("package", ())),
                "tests": sorted(u.get("tests", ())), "tools": sorted(u.get("tools", ()))}

    for (m, n), d in defs.items():
        out[f"{m.removeprefix('physics.')}.{n}"] = entry(d, users.get((m, n), {}))
    for n, d in settings.items():                       # a Setting is used when a module reads it, not config itself
        u = set_users.get(n, {})
        out[f"config:{n}"] = {**entry(d, {k: v for k, v in u.items() if k != "own"}),
                              "named_in_config": bool(u.get("own"))}

    def no(e: dict, *roles: str) -> bool:
        return not any(e[r] for r in roles)

    return {
        "names": out,
        "unused": sorted(k for k, e in out.items() if no(e, "own", "package", "tests", "tools")),
        "own_only": sorted(k for k, e in out.items() if e["own"] and no(e, "package", "tests", "tools")),
        "tests_only": sorted(k for k, e in out.items() if e["tests"] and no(e, "own", "package", "tools")),
        "tools_only": sorted(k for k, e in out.items() if e["tools"] and no(e, "own", "package", "tests")),
        "counts": dict(collections.Counter(e["kind"] for e in out.values())),
    }


def cmd_names(args: argparse.Namespace) -> int:
    t0 = time.perf_counter()
    r = names_report()
    log(f"names: {len(r['names'])} ({', '.join(f'{k} {v}' for k, v in sorted(r['counts'].items()))}); "
        f"{time.perf_counter() - t0:.1f} s")
    for title, key in (("never used", "unused"), ("used only by tests", "tests_only"),
                       ("used only by tools/", "tools_only")):
        log(f"\n{title} ({len(r[key])}):")
        for n in r[key]:
            e = r["names"][n]
            extra = f"  tests: {', '.join(e['tests'][:3])}" if key == "tests_only" else ""
            log(f"  {n}  ({e['file']}:{e['line']})" + extra)
    log(f"\nused only in their own module: {len(r['own_only'])}")
    if args.json:
        out = pathlib.Path(args.out).resolve()
        out.mkdir(parents=True, exist_ok=True)
        (out / "names.json").write_text(json.dumps(r, indent=1))
        log(f"wrote {out / 'names.json'}")
    return 0


# ---- sheets ----------------------------------------------------------------------------------------------------------

SHEETS = (("cheat sheet", "physics.observer.sheets.cheatsheet", "render", "physics.tests.observer.sheets.test_cheatsheet"),
          ("big sheet", "physics.observer.sheets.cheatsheet", "render_big", "physics.tests.observer.sheets.test_cheatsheet"),
          ("machine sheet", "physics.observer.sheets.machine_sheet", "render", "physics.tests.observer.sheets.test_machine_sheet"),
          ("views sheet", "physics.observer.sheets.views_sheet", "render", "physics.tests.observer.sheets.test_views_sheet"),
          ("rotation sheet", "physics.observer.sheets.rotation_sheet", "render", "physics.tests.observer.sheets.test_rotation_sheet"))
CELLS_DIR = ROOT / "sheets" / "cells"

# what the f-strings, str() and format() of the package produce while the sheets are built
_REC: dict[str, Any] = {"on": True, "fs": {}, "short": {}, "cap": 400_000}


def _is_number(v: Any) -> bool:
    if isinstance(v, (bool, str, bytes)):
        return False
    if isinstance(v, NUMERIC) or isinstance(v, Fraction):
        return True
    mod = type(v).__module__ or ""
    return mod.startswith(("numpy", "sympy", "mpmath", "decimal"))


def __fv__(value: Any, conv: int, spec: str, kind: str) -> tuple[str, str]:
    """one formatted value of an f-string, formatted exactly as the f-string would, with its provenance"""
    x = str(value) if conv == 115 else repr(value) if conv == 114 else ascii(value) if conv == 97 else value
    s = format(x, spec)
    if isinstance(value, str) or isinstance(value, bool):
        flag = "str"
    elif kind in ("table", "const"):
        flag = "table"
    else:
        flag = "produced"
    return s, flag


def __fs__(site: str, *parts: Any) -> str:
    """an f-string joined; the spans of its formatted numbers recorded"""
    out, spans, pos = [], [], 0
    for p in parts:
        if type(p) is tuple:
            s, flag = p
            if flag != "str" and any(ch.isdigit() for ch in s):
                spans.append((pos, pos + len(s), flag, site))
        else:
            s = p
        out.append(s)
        pos += len(s)
    text = "".join(out)
    if spans and _REC["on"] and len(_REC["fs"]) < _REC["cap"]:
        if all(a == 0 and b == len(text) for a, b, _, _ in spans) and len(text) < 4:
            _REC["short"].setdefault(text, site)
        else:
            _REC["fs"].setdefault(text, spans)
    return text


def __sc__(site: str, func: Any, *args: Any) -> Any:
    """str(), repr(), format() or latex() of a value: the output recorded as produced when the value is a number"""
    s = func(*args)
    if _REC["on"] and isinstance(s, str) and args and _is_number(args[0]) and any(ch.isdigit() for ch in s) \
            and len(_REC["fs"]) < _REC["cap"]:
        if len(s) < 4:
            _REC["short"].setdefault(s, site)
        else:
            _REC["fs"].setdefault(s, [(0, len(s), "produced", site)])
    return s


def _literal_display(node: ast.AST) -> bool:
    if isinstance(node, ast.Constant):
        return True
    if isinstance(node, ast.UnaryOp):
        return _literal_display(node.operand)
    if isinstance(node, (ast.Tuple, ast.List, ast.Set)):
        return all(_literal_display(e) for e in node.elts)
    if isinstance(node, ast.Dict):
        return all(k is not None and _literal_display(k) for k in node.keys) \
            and all(_literal_display(v) for v in node.values)
    return False


class _FsRewrite(ast.NodeTransformer):
    def __init__(self, r: str, tables: set[str]):
        self.r, self.tables = r, tables

    def _kind(self, e: ast.AST) -> str:
        if isinstance(e, ast.Constant):
            return "const"
        while isinstance(e, (ast.Subscript, ast.Attribute)):
            e = e.value
        return "table" if isinstance(e, ast.Name) and e.id in self.tables else "expr"

    def visit_JoinedStr(self, node: ast.JoinedStr) -> ast.AST:
        self.generic_visit(node)
        parts: list[ast.expr] = []
        for v in node.values:
            if isinstance(v, ast.FormattedValue):
                spec = v.format_spec if v.format_spec is not None else ast.Constant("")
                args = [v.value, ast.Constant(v.conversion), spec, ast.Constant(self._kind(v.value))]
                parts.append(ast.Call(ast.Name("__fv__", ast.Load()), args, []))
            else:
                parts.append(v)
        call = ast.Call(ast.Name("__fs__", ast.Load()), [ast.Constant(f"{self.r}:{node.lineno}"), *parts], [])
        return ast.copy_location(call, node)

    def visit_Call(self, node: ast.Call) -> ast.AST:
        self.generic_visit(node)
        name = _fname(node.func)
        if name in ("str", "repr", "format", "latex") and 1 <= len(node.args) <= 2 and not node.keywords \
                and not any(isinstance(a, ast.Starred) for a in node.args):
            call = ast.Call(ast.Name("__sc__", ast.Load()),
                            [ast.Constant(f"{self.r}:{node.lineno}"), node.func, *node.args], [])
            return ast.copy_location(call, node)
        return node


def _fs_transform(path: pathlib.Path, tree: ast.Module) -> ast.Module:
    tables = {n for st in _top_statements(tree.body) if isinstance(st, (ast.Assign, ast.AnnAssign))
              and st.value is not None and _literal_display(st.value)
              for n in (_target_names(st.target) if isinstance(st, ast.AnnAssign) else
                        [x for t in st.targets for x in _target_names(t)])}
    return _FsRewrite(rel(path), tables).visit(tree)


# -- numbers in a rendered line of LaTeX

_MASKS = [re.compile(p) for p in (
    r"\\(?:documentclass|usepackage|definecolor|newcommand|renewcommand|setlength|pagestyle|fontsize|hspace|vspace|"
    r"rule|raisebox|resizebox|includegraphics|addlinespace|cline|arrayrulewidth|extrarowheight|tabcolsep|arraystretch|"
    r"texttt|href|label|ref|cite|hyphenpenalty|exhyphenpenalty)\*?(?:\[[^\]]*\])*(?:\{(?:[^{}]|\{[^{}]*\})*\})*",
    r"\\begin\{[a-z*]+\}(?:\[[^\]]*\])*(?:\{(?:[^{}]|\{(?:[^{}]|\{[^{}]*\})*\})*\})*",
    r"\\multicolumn\{\d+\}\{[^{}]*\}",
    r"\\(?:node|draw|fill|path|coordinate|shade|filldraw)\b[^;{]*?(?=\{|;)",
    r"\[[^\[\]$]*=[^\[\]$]*\]",                                               # key=value options
    r"\(\s*-?[\d.]+\s*,\s*-?[\d.]+\s*\)",                                     # coordinates
    r"\bcircle\s*\(\s*[\d.]+\s*\)",                                             # a circle's radius
    r"-?\d+(?:\.\d+)?\s*(?:pt|cm|mm|em|ex|bp|in|sp)\b",                       # lengths
    r"-?[\d.]+\s*\\(?:textwidth|linewidth|textheight|columnwidth|paperwidth)",
    r"![\d.]+",                                                               # colour mixes
    r"_\{(?:[^{}]|\{[^{}]*\})*\}", r"_\\?[A-Za-z]*\d+", r"_\d",               # subscripts are labels
    r"\b(?:run|runs|CRY|BOT|COS|H|CRY-NEW)[\s~-]?\d+(?:[-,]\s*\d+)*",          # records and runs
    r"\bE\d+\b", r"\b[A-Z]\d\b", r"\b[a-z]+\d+[a-z]*\b",                     # names: E8, D4, a3paper
)]
_TOKEN = re.compile(
    r"(?P<sci>\d+(?:\.\d+)?\s*\\times\s*10\^\{?\s*-?\d+\s*\}?)"
    r"|(?P<frac>\\[dt]?frac\s*(?:\{\s*-?\d+\s*\}|\d)\s*(?:\{\s*\d+\s*\}|\d))"
    r"|(?P<sqrt>(?:\d+\s*)?\\sqrt\s*(?:\{\s*\d+\s*\}|\d))"
    r"|(?P<pow>(?<![\w.\\])\d+\^\{?\s*-?\d+(?:/\d+)?\s*\}?)"
    r"|(?P<num>(?<![\w.])\d+(?:\.\d+)?(?!\d))")
_NEUTRAL = {"frac", "dfrac", "tfrac", "sqrt", "times", "cdot", "pm", "mp", "val", "mathbf", "boldsymbol", "bm",
            "textbf",
            "left", "right", "big", "Big", "bigl", "bigr", "quad", "qquad", "hline", "newline", "par", "cellcolor",
            "rowcolor", "color", "textcolor", "cell", "itshape", "bfseries", "small", "footnotesize", "scriptsize",
            "tiny", "large", "Large", "noindent", "centering", "displaystyle", "textstyle", "ldots", "dots", "cdots",
            "infty", "text"}
_DELIM = re.compile(r"=|<|>|,|;|:|\$|\(|\)|\[|\]|\\(?:le|ge|leq|geq|ne|neq|to|approx|mid|sim|simeq|equiv|in|quad|qquad"
                    r"|mathrm\{[^{}]*\}|text\{[^{}]*\}|,|;|!|newline|par|\\)(?![A-Za-z])|&|~")


def _mask(line: str) -> str:
    chars = list(line)
    for rx in _MASKS:
        for m in rx.finditer(line):
            for i in range(m.start(), m.end()):
                chars[i] = "\x00"
    return "".join(chars)


def _value(kind: str, t: str) -> tuple[Any, float]:
    """(exact Fraction or float, absolute tolerance) of a token"""
    nums = [int(x) if "." not in x else x for x in re.findall(r"-?\d+(?:\.\d+)?", t)]
    if kind == "frac":
        tail = t.split("frac", 1)[1]
        a, b = re.findall(r"-?\d+", tail)[:2] if "{" in tail else list(tail.strip())[:2]
        return Fraction(int(a), int(b)), 0.0
    if kind == "sqrt":
        ds = re.findall(r"\d+", t)
        coef, n = (int(ds[0]), int(ds[1])) if len(ds) == 2 else (1, int(ds[0]))
        r = math.isqrt(n)
        return (Fraction(coef * r) if r * r == n else coef * math.sqrt(n)), 0.0
    if kind == "sci":
        m = re.match(r"(\d+(?:\.\d+)?)\s*\\times\s*10\^\{?\s*(-?\d+)", t)
        assert m
        mant, e = m.group(1), int(m.group(2))
        dec = len(mant.split(".")[1]) if "." in mant else 0
        return float(mant) * 10.0 ** e, 0.5 * 10.0 ** (e - dec) * 1.000001
    if kind == "pow":
        m = re.match(r"(\d+)\^\{?\s*(-?\d+)(?:/(\d+))?", t)
        assert m
        b, e, d = int(m.group(1)), int(m.group(2)), m.group(3)
        if d is None:
            return Fraction(b) ** e, 0.0
        return float(b) ** (e / int(d)), 0.0
    s = str(nums[0]) if nums else t
    if "." in s:
        dec = len(s.split(".")[1])
        return float(s), 0.5 * 10.0 ** -dec * 1.000001
    return Fraction(int(s)), 0.0


def _role(masked: str, start: int, end: int, math_mode: bool) -> str:
    """'value' when the term the number stands in holds no symbol, else 'formula'"""
    if not math_mode:
        a, b = start, end
        while a > 0 and masked[a - 1] not in " \t\x00" and not masked[a - 1].isspace():
            a -= 1
        while b < len(masked) and masked[b] not in " \t\x00" and not masked[b].isspace():
            b += 1
        word = masked[a:b]
        return "formula" if re.search(r"[A-Za-z]", re.sub(r"\\[A-Za-z]+", "", word)) and "$" not in word else "value"
    a = 0
    for m in _DELIM.finditer(masked, 0, start):
        a = m.end()
    m = _DELIM.search(masked, end)
    b = m.start() if m else len(masked)
    term = masked[a:start] + masked[end:b]
    for name in re.findall(r"\\([A-Za-z]+)", term):
        if name not in _NEUTRAL:
            return "formula"
    bare = re.sub(r"\\[A-Za-z]+", "", term)
    return "formula" if re.search(r"[A-Za-z]", bare) else "value"


def tokens(line: str) -> list[dict]:
    """the numbers a rendered line shows: text, value, tolerance, role, span"""
    masked = _mask(line)
    # which characters are in math: toggled by unescaped $
    in_math = []
    on = False
    for i, ch in enumerate(line):
        if ch == "$" and (i == 0 or line[i - 1] != "\\"):
            on = not on
        in_math.append(on)
    out = []
    for m in _TOKEN.finditer(masked):
        kind = m.lastgroup or "num"
        s, e = m.start(), m.end()
        text = line[s:e]
        if "\x00" in masked[s:e]:
            continue
        if kind == "num" and re.fullmatch(r"1[6-9]\d\d|20\d\d", text) and not (s < len(in_math) and in_math[s]):
            continue                                                   # a year in the text: a citation, not a number
        try:
            v, tol = _value(kind, text)
        except (ValueError, IndexError, AssertionError, ZeroDivisionError, OverflowError):
            continue
        j = s - 1
        while j >= 0 and masked[j] in " {":
            j -= 1
        sign = -1 if j >= 0 and masked[j] == "-" and (j == 0 or masked[j - 1] in "=({[,$ &" or
                                                      masked[max(0, j - 3):j].endswith(("\\pm", "\\mp"))) else 1
        if kind == "frac" and isinstance(v, Fraction) and v < 0:
            sign, v = -1, -v
        out.append({"text": ("-" if sign < 0 else "") + text, "value": v if sign > 0 else -v, "tol": tol,
                    "span": (s, e), "kind": kind,
                    "role": _role(masked, s, e, in_math[s] if s < len(in_math) else False)})
    return out


# -- where a typed number was typed: the string fragments of the source

def _fragments() -> tuple[list[tuple[str, str]], dict[str, list[tuple[int, int]]]]:
    """every string literal of the package (not docstrings) and every latex cell of sheets/cells, with the numbers'
    positions in them: (fragments, index token text -> [(fragment, position)])"""
    frags: list[tuple[str, str]] = []
    for p in package_files():
        try:
            tree = ast.parse(p.read_text(encoding="utf-8"))
        except SyntaxError:
            continue
        doc = set()
        for n in ast.walk(tree):
            body = getattr(n, "body", None)
            if isinstance(body, list) and body and isinstance(body[0], ast.Expr) \
                    and isinstance(body[0].value, ast.Constant):
                doc.add(id(body[0].value))
        for n in ast.walk(tree):
            if isinstance(n, ast.Constant) and isinstance(n.value, str) and id(n) not in doc \
                    and any(ch.isdigit() for ch in n.value) and len(n.value) < 5000:
                frags.append((n.value, f"{rel(p)}:{n.lineno}"))
    for f in sorted(CELLS_DIR.glob("*.tsv")):
        for k, line in enumerate(f.read_text(encoding="utf-8").splitlines(), 1):
            parts = line.split("\t")
            if len(parts) >= 3 and any(ch.isdigit() for ch in parts[2]):
                frags.append((parts[2], f"sheets/cells/{f.name}:{k}"))
    index: dict[str, list[tuple[int, int]]] = collections.defaultdict(list)
    for fi, (s, _) in enumerate(frags):
        for t in tokens(s):
            index[t["text"].lstrip("-")].append((fi, t["span"][0]))
    return frags, index


def _typed_at(line: str, tok: dict, frags: list[tuple[str, str]], index: dict) -> str | None:
    """the fragment the number was typed in: its text and context on both sides agree with the line, up to six
    characters or the fragment's or the line's edge"""
    s, e = tok["span"]
    text = line[s:e]
    best, best_len = None, -1
    for fi, pos in index.get(text, ()):
        f = frags[fi][0]
        if f[pos:pos + len(text)] != text:
            continue
        left = 0
        while left < 6 and pos - left > 0 and s - left > 0 and f[pos - left - 1] == line[s - left - 1]:
            left += 1
        right = 0
        while right < 6 and pos + len(text) + right < len(f) and e + right < len(line) \
                and f[pos + len(text) + right] == line[e + right]:
            right += 1
        lok = left == 6 or pos - left == 0 or s - left == 0
        rok = right == 6 or pos + len(text) + right == len(f) or e + right == len(line)
        if lok and rok and left + right > best_len:
            best, best_len = frags[fi][1], left + right
    return best


def _typed_by_text(text: str, frags: list[tuple[str, str]], index: dict, sources: tuple[str, ...]) -> str | None:
    """a fragment of the sheet's own module or of sheets/cells that shows the same number, context aside"""
    for fi, _ in index.get(text, ()):
        if frags[fi][1].startswith(sources):
            return frags[fi][1]
    return None


def allowed(v: Any) -> bool:
    """test_numbers' value allow-list: a whole |n| <= 12, +-1/2, a power of ten"""
    try:
        q = Fraction(v) if not isinstance(v, float) else Fraction(repr(v))
    except (ValueError, OverflowError):
        return False
    if q.denominator == 1 and abs(q) <= 12 or abs(q) == Fraction(1, 2):
        return True
    a = abs(float(q))
    return a > 0 and abs(a / 10.0 ** round(math.log10(a)) - 1) < 1e-12


# -- the package's outputs while a test runs

class Pool:
    def __init__(self) -> None:
        self.rats: set[Fraction] = set()
        self.floats: set[float] = set()
        self.full = False
        self._sorted: list[float] | None = None

    def add(self, v: Any, depth: int = 0) -> None:
        t = type(v)
        if t is bool or v is None or t is str:
            return
        if t is int:
            if abs(v) < 10 ** 30:
                self._rat(Fraction(v))
        elif t is float:
            self._float(v)
        elif t is Fraction:
            self._rat(v)
        elif t is complex:
            self._float(v.real)
            self._float(v.imag)
        elif t in (tuple, list) and depth < 2 and len(v) <= 32:
            for x in v:
                self.add(x, depth + 1)
        elif t is dict and depth < 2 and len(v) <= 32:
            for x in v.values():
                self.add(x, depth + 1)
        else:
            mod = t.__module__ or ""
            try:
                if mod.startswith("numpy"):
                    import numpy as np
                    if isinstance(v, np.ndarray):
                        if v.size <= 64 and v.dtype.kind in "iufc" and depth < 2:
                            for x in v.ravel().tolist():
                                self.add(x, depth + 1)
                    elif isinstance(v, np.integer):
                        self._rat(Fraction(int(v)))
                    elif isinstance(v, np.floating):
                        self._float(float(v))
                    elif isinstance(v, np.complexfloating):
                        self._float(float(v.real))
                        self._float(float(v.imag))
                elif mod.startswith("sympy"):
                    if getattr(v, "is_Rational", False):
                        self._rat(Fraction(int(v.p), int(v.q)))
                    elif getattr(v, "is_Float", False):
                        self._float(float(v))
                    elif getattr(v, "is_number", False) and len(v.args) <= 6:
                        self._float(float(v))
                elif mod.startswith("mpmath"):
                    self._float(float(v))
            except (TypeError, ValueError, OverflowError, AttributeError):
                pass

    def _rat(self, q: Fraction) -> None:
        q = abs(q)
        self.rats.add(q)
        try:
            self._float(float(q))
        except OverflowError:
            pass

    def _float(self, x: float) -> None:
        if math.isfinite(x) and not self.full:
            self.floats.add(abs(x))
            self._sorted = None
            if len(self.floats) > 300_000:
                self.full = True

    def has(self, v: Any, tol: float) -> bool:
        if isinstance(v, Fraction) and abs(v) in self.rats:
            return True
        x = abs(float(v))
        if self._sorted is None:
            self._sorted = sorted(self.floats)
        eps = max(tol, 1e-12 * max(x, 1e-300))
        i = bisect.bisect_left(self._sorted, x - eps)
        return i < len(self._sorted) and self._sorted[i] <= x + eps


def _pointer_tests(ptrs: list[str]) -> list[tuple[str, str, str]]:
    out = []
    for p in ptrs:
        m = re.fullmatch(r"test:([\w/]+)\.py::(\w+)", p.strip())
        if m:
            out.append((p, "physics.tests." + m.group(1).replace("/", "."), m.group(2)))
    return out


def collect_pools(ptrs: list[str], quiet: bool, est_s: dict[str, float]) -> dict[str, Pool]:
    """run each test the sheets cite, recording every number a package function returns"""
    pkg_files = {str(p) for p in package_files()}
    mon = sys.monitoring
    tool = mon.PROFILER_ID
    current: list[Pool | None] = [None]

    def on_return(code, offset, retval):
        if code.co_filename not in pkg_files:
            return mon.DISABLE
        p = current[0]
        if p is not None:
            p.add(retval)
        return None

    mon.use_tool_id(tool, "numwatch")
    mon.register_callback(tool, mon.events.PY_RETURN, on_return)
    mon.set_events(tool, mon.events.PY_RETURN)
    pools: dict[str, Pool] = {}
    todo = _pointer_tests(sorted(set(ptrs)))
    est = sum(est_s.get(f, 0.5) for _, _, f in todo)
    if not quiet:
        log(f"[sheets] {len(todo)} tests cited; estimate about {est * 1.5:.0f} s (their census times x 1.5, 0.5 s "
            f"for a test with no time)")
    t0 = time.perf_counter()
    try:
        for k, (p, modname, fn) in enumerate(todo, 1):
            pool = Pool()
            pools[p] = pool
            tm = time.perf_counter()
            status = "ok"
            try:
                mod = importlib.import_module(modname)
                f = getattr(mod, fn)
                if fn in set(getattr(mod, "SLOW", [])) or "compile" in fn:
                    status = "skipped (slow or compiles)"
                else:
                    current[0] = pool
                    with contextlib.redirect_stdout(io.StringIO()):
                        f()
            except Exception as e:                              # noqa: BLE001
                status = f"{type(e).__name__}"
            finally:
                current[0] = None
            if not quiet and (k % 10 == 0 or k == len(todo) or time.perf_counter() - tm > 5):
                el = time.perf_counter() - t0
                log(f"[sheets {k}/{len(todo)}] {modname.removeprefix('physics.tests.')}::{fn}: {status}, "
                    f"{len(pool.rats)} exact and {len(pool.floats)} decimal outputs ({time.perf_counter() - tm:.1f} s; "
                    f"elapsed {el:.0f} s, eta {el / k * (len(todo) - k):.0f} s)")
    finally:
        mon.set_events(tool, 0)
        mon.register_callback(tool, mon.events.PY_RETURN, None)
        mon.free_tool_id(tool)
    return pools


def _cells(modules: dict[str, Any]) -> list[tuple[str, tuple[str, ...]]]:
    """(latex, pointers) of every cell the sheet modules hold: tuples of a latex string and pointer strings, in their
    module-level containers; machine_sheet.entries(); sheets/cells/*.tsv"""
    out: list[tuple[str, tuple[str, ...]]] = []

    def is_ptr(s: Any) -> bool:
        return isinstance(s, str) and s.startswith(("test:", "fn:"))

    def walk(x: Any, depth: int) -> None:
        if depth > 6:
            return
        if isinstance(x, dict):
            for v in x.values():
                walk(v, depth + 1)
        elif isinstance(x, (tuple, list)):
            strs = [y for y in x if isinstance(y, str)]
            ptrs = [y for y in strs if is_ptr(y)]
            ptrs += [z for y in x if isinstance(y, tuple) for z in y if is_ptr(z)]
            texts = [y for y in strs if not is_ptr(y) and len(y) >= 6]
            if ptrs and texts:
                for t in texts:
                    out.append((t, tuple(ptrs)))
            for y in x:
                if isinstance(y, (dict, tuple, list)):
                    walk(y, depth + 1)

    for mod in modules.values():
        for name, v in vars(mod).items():
            if not name.startswith("__") and isinstance(v, (dict, tuple, list)):
                walk(v, 0)
    ms = modules.get("physics.observer.sheets.machine_sheet")
    if ms is not None and hasattr(ms, "entries"):
        for e in ms.entries():
            out.append((e[2], tuple(e[3])))
    for f in sorted(CELLS_DIR.glob("*.tsv")):
        for line in f.read_text(encoding="utf-8").splitlines():
            parts = line.split("\t")
            if len(parts) >= 4 and not line.startswith(("#", "row\t")):
                out.append((parts[2], (parts[3].strip(),)))
    cs = modules.get("physics.observer.sheets.cheatsheet")
    if cs is not None and hasattr(cs, "split_cell"):
        extra = []
        for t, p in out:
            try:
                a, b = cs.split_cell(t)
            except Exception:                                   # noqa: BLE001
                continue
            extra += [(x, p) for x in (a, b) if x and len(x) >= 6]
        out += extra
    return out


def _row_label(line: str) -> str:
    m = re.search(r"\bat\s*\([^)]*\)\s*\{(.*)", line)
    s = m.group(1) if m else line.split("&")[0]
    s = re.sub(r"\\(?:cellcolor|rowcolor|color|textcolor)\{[^{}]*\}", "", s)
    s = re.sub(r"\s+", " ", s).strip()
    return s[:70] or line.strip()[:70]


def sheets_run(out: pathlib.Path, quiet: bool, reuse: bool = False) -> dict:
    install(_fs_transform, {"__fs__": __fs__, "__fv__": __fv__, "__sc__": __sc__})
    t0 = time.perf_counter()
    modules: dict[str, Any] = {}
    rendered: dict[str, str] = {}
    for name, modname, fn, _ in SHEETS:
        mod = modules.setdefault(modname, importlib.import_module(modname))
        rendered[name] = getattr(mod, fn)()
    _REC["on"] = False
    if not quiet:
        log(f"[sheets] rendered {len(rendered)} sheets in {time.perf_counter() - t0:.1f} s; "
            f"{len(_REC['fs'])} formatted strings with numbers recorded")
    frags, index = _fragments()
    cells = _cells(modules)
    produced = sorted(_REC["fs"].items(), key=lambda kv: -len(kv[0]))
    own_sources = {name: (modname.removeprefix("physics.").replace(".", "/") + ".py", "sheets/cells/")
                   for name, modname, _, _ in SHEETS}
    rows: dict[str, list[dict]] = {}
    for name, modname, fn, testmod in SHEETS:
        text = rendered[name]
        body = text.split(r"\begin{document}", 1)[-1]
        lines = body.splitlines()
        rs = []
        for k, line in enumerate(lines, 1):
            toks = tokens(line)
            if not toks:
                continue
            spans: list[tuple[int, int, str, str]] = []
            for s_text, sps in produced:
                if len(s_text) < 4:
                    continue
                start = line.find(s_text)
                while start >= 0:
                    spans += [(start + a, start + b, flag, site) for a, b, flag, site in sps]
                    start = line.find(s_text, start + 1)
            ptrs = sorted({p for t, ps in cells if len(t) >= 8 and t in line for p in ps})
            for tok in toks:
                s, e = tok["span"]
                hit = [sp for sp in spans if sp[0] <= s and e <= sp[1]] \
                    or [sp for sp in spans if sp[0] < e and s < sp[1]]
                if hit and any(h[2] == "produced" for h in hit):
                    tok["class"], tok["src"] = "produced", next(h[3] for h in hit if h[2] == "produced")
                elif hit:
                    tok["class"], tok["src"] = "typed", next(h[3] for h in hit) + " (a literal table)"
                else:
                    src = _typed_at(line, tok, frags, index)
                    if src is not None:
                        tok["class"], tok["src"] = "typed", src
                    elif (src := _typed_by_text(line[s:e], frags, index, own_sources[name])) is not None:
                        tok["class"], tok["src"] = "typed", src + " (by its text: the cell was rearranged)"
                    elif line[s:e] in _REC["short"]:
                        tok["class"], tok["src"] = "produced", _REC["short"][line[s:e]] + " (by its text)"
                    else:
                        tok["class"], tok["src"] = "unplaced", ""
            rs.append({"line": k, "row": _row_label(line), "ptrs": ptrs, "tokens": toks})
        rows[name] = rs
    # the sources of the cells: sheets/cells/*.tsv, each line a row
    for f in sorted(CELLS_DIR.glob("*.tsv")):
        rs = []
        for k, line in enumerate(f.read_text(encoding="utf-8").splitlines(), 1):
            parts = line.split("\t")
            if len(parts) < 4 or line.startswith(("#", "row\t")):
                continue
            toks = tokens(parts[2])
            for tok in toks:
                tok["class"], tok["src"] = "typed", f"sheets/cells/{f.name}:{k}"
            if toks:
                rs.append({"line": k, "row": f"{parts[0]} @ {parts[1]}"[:70], "ptrs": [parts[3].strip()],
                           "tokens": toks})
        rows[f"cells/{f.name}"] = rs
    # the outputs: run the tests the rows cite, and each sheet's own test module
    sheet_ptrs: dict[str, set[str]] = {}
    for name, modname, fn, testmod in SHEETS:
        own = set()
        try:
            tm = importlib.import_module(testmod)
            own = {f"test:{testmod.removeprefix('physics.tests.').replace('.', '/')}.py::{n}" for n in vars(tm)
                   if n.startswith("test_") and callable(vars(tm)[n])}
        except Exception:                                       # noqa: BLE001
            pass
        sheet_ptrs[name] = own | {p for r in rows[name] for p in r["ptrs"]}
    for name in rows:
        if name.startswith("cells/"):
            sheet_ptrs[name] = {p for r in rows[name] for p in r["ptrs"]}
    est_s: dict[str, float] = {}
    cj = out / "census.json"
    if cj.exists():
        try:
            for t in json.loads(cj.read_text()).get("tests", []):
                est_s[t["test"]] = t["s"]
        except ValueError:
            pass
    want = sorted(set().union(*sheet_ptrs.values()))
    cache = out / "sheets-pools.pickle"
    pools = None
    if reuse and cache.exists():
        import pickle
        old = pickle.loads(cache.read_bytes())
        if {q for q, _, _ in _pointer_tests(want)} <= set(old):
            pools = old
            if not quiet:
                log(f"[sheets] the outputs of {len(want)} cited tests reused from {cache}")
    if pools is None:
        import pickle
        pools = collect_pools(want, quiet, est_s)
        cache.write_bytes(pickle.dumps(pools))
    allpool_rats = set().union(*(p.rats for p in pools.values())) if pools else set()
    allpool = Pool()
    allpool.rats = allpool_rats
    allpool.floats = set().union(*(p.floats for p in pools.values())) if pools else set()
    sheet_pool = {}
    for name, ps in sheet_ptrs.items():
        sp = Pool()
        sp.rats = set().union(*(pools[p].rats for p in ps if p in pools)) if ps else set()
        sp.floats = set().union(*(pools[p].floats for p in ps if p in pools)) if ps else set()
        sheet_pool[name] = sp
    for name, rs in rows.items():
        for r in rs:
            rp = [pools[p] for p in r["ptrs"] if p in pools]
            for tok in r["tokens"]:
                if tok["class"] != "typed":
                    continue
                if tok["role"] == "formula":
                    tok["class"] = "formula"
                    continue
                v, tol = tok["value"], tok["tol"]
                where = ("row" if any(p.has(v, tol) for p in rp) else "sheet" if sheet_pool[name].has(v, tol)
                         else "any sheet" if allpool.has(v, tol) else None)
                tok["class"], tok["match"] = ("equal", where) if where else ("none", None)
    return {"rows": rows, "rendered_s": round(time.perf_counter() - t0, 1), "pointers": len(pools)}


CLASSES = ("produced", "formula", "equal", "none", "unplaced")


def sheets_summary(res: dict) -> dict:
    per_sheet = {}
    worst = []
    for name, rs in res["rows"].items():
        c = collections.Counter(t["class"] for r in rs for t in r["tokens"])
        m = collections.Counter(t.get("match") for r in rs for t in r["tokens"] if t["class"] == "equal")
        big = collections.Counter(t["class"] for r in rs for t in r["tokens"] if not allowed(t["value"]))
        per_sheet[name] = {"rows": len(rs), "numbers": sum(c.values()), **{k: c[k] for k in CLASSES},
                           "equal_at": dict(m), "beyond_allow_list": {k: big[k] for k in CLASSES}}
        for r in rs:
            rc = collections.Counter(t["class"] for t in r["tokens"])
            typed_big = [t["text"] for t in r["tokens"] if t["class"] == "equal" and not allowed(t["value"])]
            worst.append({"sheet": name, "line": r["line"], "row": r["row"], **{k: rc[k] for k in CLASSES},
                          "typed_beyond": len(typed_big), "typed_beyond_numbers": typed_big[:8],
                          "none_numbers": [t["text"] for t in r["tokens"] if t["class"] == "none"][:8],
                          "unplaced_numbers": [t["text"] for t in r["tokens"] if t["class"] == "unplaced"][:5]})
    worst.sort(key=lambda w: (-w["none"], -w["unplaced"], -w["typed_beyond"], -w["equal"], w["sheet"], w["line"]))
    return {"per_sheet": per_sheet, "worst": worst[:20]}


def cmd_sheets(args: argparse.Namespace) -> int:
    out = pathlib.Path(args.out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    res = sheets_run(out, args.quiet, args.reuse)
    summary = sheets_summary(res)

    def clean(x: Any) -> Any:
        if isinstance(x, Fraction):
            return str(x)
        if isinstance(x, float):
            return repr(x)
        if isinstance(x, dict):
            return {k: clean(v) for k, v in x.items()}
        if isinstance(x, (list, tuple)):
            return [clean(v) for v in x]
        return x

    (out / "sheets.json").write_text(json.dumps(clean({**res, "summary": summary}), indent=1))
    log("\nper sheet: rows, numbers: produced / formula / equal (row, sheet, any) / none / unplaced")
    for name, s in summary["per_sheet"].items():
        eq = s["equal_at"]
        log(f"  {name:38s} {s['rows']:4d} rows {s['numbers']:5d}: {s['produced']:4d} / {s['formula']:4d} / "
            f"{s['equal']:4d} ({eq.get('row', 0)}, {eq.get('sheet', 0)}, {eq.get('any sheet', 0)}) / {s['none']:4d} / "
            f"{s['unplaced']:4d}")
        b = s["beyond_allow_list"]
        log(f"  {'':38s} {'':9s} beyond the allow-list: " + " / ".join(f"{b[k]}" for k in CLASSES))
    log("\nthe 20 worst rows (typed numbers matching no package output first, then typed numbers beyond the "
        "allow-list that equal an output and could be produced by it):")
    for w in summary["worst"]:
        log(f"  {w['sheet']}:{w['line']}  {w['row'][:60]!r}: none {w['none']} {w['none_numbers']}, unplaced "
            f"{w['unplaced']} {w['unplaced_numbers']}, equal {w['equal']} (beyond the allow-list "
            f"{w['typed_beyond']} {w['typed_beyond_numbers']}), produced {w['produced']}, "
            f"formula {w['formula']}")
    log(f"\nwrote {out / 'sheets.json'}")
    return 0


# ---- main ------------------------------------------------------------------------------------------------------------

def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("census", help="count every literal of physics.* while the tests run")
    c.add_argument("modules", nargs="*", help="test modules (default: physics.tests.run_all's)")
    c.add_argument("--compare", action="store_true", help="run without the rewriter first and compare every test")
    c.add_argument("--slow", action="store_true", help="also the tests a module lists in SLOW")
    c.add_argument("--plain", action="store_true", help=argparse.SUPPRESS)
    c.add_argument("--quiet", action="store_true", help="no progress lines")
    c.add_argument("--out", default=str(OUT))
    n = sub.add_parser("names", help="the static name -> users graph")
    n.add_argument("--json", action="store_true")
    n.add_argument("--out", default=str(OUT))
    s = sub.add_parser("sheets", help="every number shown in a sheet cell, classified")
    s.add_argument("--out", default=str(OUT))
    s.add_argument("--quiet", action="store_true")
    s.add_argument("--reuse", action="store_true", help="reuse the cited tests' outputs of the last run (sheets-pools)")
    args = ap.parse_args(argv)
    return {"census": cmd_census, "names": cmd_names, "sheets": cmd_sheets}[args.cmd](args)


if __name__ == "__main__":
    sys.exit(main())
