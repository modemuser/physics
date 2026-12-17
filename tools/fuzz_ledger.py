#!/usr/bin/env python3
"""Informed fuzzing of the settings ledger (run 2785, CRY-NEW-569).

Runs each fuzzable Setting in `src/python/physics/config.py` across its `alternatives` in fresh subprocesses
(`PHYSICS_NO_DISK_CACHE=1`, `PHYSICS_SET=...`) over the test modules its `used_by` / name reaches, capturing
both marks (`ok`, `xfail`, `FAIL`, `reached`) and quantitative assertion values via an in-memory AST `assert`
rewriting import hook. Writes `sims/run2785/ledger_fuzz.json`, `sims/run2785/ledger_fuzz.md`, and
`sims/run2785/relations.md`.

Usage:
    PYTHONPATH=src/python .venv/bin/python tools/fuzz_ledger.py --baseline-only
    PYTHONPATH=src/python .venv/bin/python tools/fuzz_ledger.py --workers 8
    PYTHONPATH=src/python .venv/bin/python tools/fuzz_ledger.py --only bit_reading
    PYTHONPATH=src/python .venv/bin/python tools/fuzz_ledger.py --analyze-only
"""
from __future__ import annotations

import argparse
import ast
from collections import Counter, defaultdict, deque
from concurrent.futures import ThreadPoolExecutor, as_completed
import contextlib
import importlib
import importlib.machinery
import importlib.util
import io
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
SRC_PYTHON = ROOT / "src" / "python"
PKG_DIR = SRC_PYTHON / "physics"
TOOLS_DIR = ROOT / "tools"
DEFAULT_OUT = ROOT / "sims" / "run2785" / "ledger_fuzz.json"
DEFAULT_MD = ROOT / "sims" / "run2785" / "ledger_fuzz.md"
DEFAULT_REL = ROOT / "sims" / "run2785" / "relations.md"
HEADLINES_JSON = ROOT / "registry" / "headlines.json"

FUZZABLE_KINDS: tuple[str, ...] = ("put in", "interpretation", "ansatz", "numerics")
EXCLUDED_SELF_TESTS: set[str] = {
    "physics.tests.test_ledger_fuzz",
    "physics.tests.test_ledger_fuzz_pins",
}
BASELINE_TIMEOUT_EXCLUDES: set[str] = {
    "physics.tests.observer.atoms.test_nist_pins",
    "physics.tests.observer.atoms.test_many_electron",
    "physics.tests.observer.atoms.field.test_field",
}
CORE_PROBE_SETTINGS: tuple[str, ...] = (
    "reflection_order",
    "tick_element",
    "bit_reading",
    "meeting_rules",
    "gravity_halvings",
    "reading_share",
    "ring_place_set_aside",
    "weak_per_day",
    "strong_per_day",
    "mass_angle",
)
DELTA_MIN = 0.01
EPS_MIN = 0.01


# --------------------------------------------------------------------------- worker: AST assert-rewriting hook

class _AssertionTracker:
    """Collects aggregated numeric statistics per (test_name, lineno, idx) inside one worker subprocess."""

    def __init__(self) -> None:
        self.sites: dict[str, dict[str, Any]] = {}

    @staticmethod
    def _to_scalar(val: Any) -> float | None:
        if isinstance(val, bool) or val is None:
            return None
        if isinstance(val, (int, float)):
            f = float(val)
            return f if math.isfinite(f) else None
        try:
            import numpy as np
            if isinstance(val, np.bool_):
                return None
            if isinstance(val, (np.integer, np.floating)):
                f = float(val)
                return f if math.isfinite(f) else None
            if isinstance(val, np.ndarray) and val.dtype.kind in ("i", "u", "f") and val.size > 0:
                f = float(np.mean(val))
                return f if math.isfinite(f) else None
        except Exception:
            pass
        try:
            from fractions import Fraction
            if isinstance(val, Fraction):
                f = float(val)
                return f if math.isfinite(f) else None
        except Exception:
            pass
        try:
            if hasattr(val, "is_real") and bool(val.is_real):
                f = float(val)
                return f if math.isfinite(f) else None
        except Exception:
            pass
        return None

    @staticmethod
    def _diff_scalar(left: Any, right: Any) -> float | None:
        try:
            import numpy as np
            if isinstance(left, np.ndarray) or isinstance(right, np.ndarray):
                a = np.asarray(left, dtype=float)
                b = np.asarray(right, dtype=float)
                if a.size > 0 and b.size > 0:
                    f = float(np.max(np.abs(a - b)))
                    return f if math.isfinite(f) else None
        except Exception:
            pass
        ls = _AssertionTracker._to_scalar(left)
        rs = _AssertionTracker._to_scalar(right)
        if ls is not None and rs is not None:
            f = abs(ls - rs)
            return f if math.isfinite(f) else None
        return None

    def record(self, test_name: str, lineno: int, idx: int, kind: str,
               left: Any, right: Any, tol: Any = None) -> None:
        try:
            ls = self._to_scalar(left)
            rs = self._to_scalar(right)
            ts = self._to_scalar(tol)
            ds = self._diff_scalar(left, right)
            if ls is None and rs is None and ds is None:
                return
            key = f"{test_name}:{lineno}:{idx}"
            entry = self.sites.get(key)
            if entry is None:
                self.sites[key] = {
                    "test": test_name,
                    "line": lineno,
                    "idx": idx,
                    "kind": kind,
                    "count": 1,
                    "left": ls,
                    "right": rs,
                    "tol": ts,
                    "diff": ds,
                    "sum_left": ls if ls is not None else 0.0,
                    "n_left": 1 if ls is not None else 0,
                    "max_diff": ds,
                }
            else:
                entry["count"] += 1
                if ls is not None:
                    entry["sum_left"] += ls
                    entry["n_left"] += 1
                if ds is not None and (entry["max_diff"] is None or ds > entry["max_diff"]):
                    entry["max_diff"] = ds
        except Exception:
            pass

    def record_isclose(self, test_name: str, lineno: int, idx: int,
                       left: Any, right: Any, rel_tol: Any = None, abs_tol: Any = None) -> None:
        try:
            rs = self._to_scalar(right)
            rt = self._to_scalar(rel_tol)
            at = self._to_scalar(abs_tol)
            tol: float | None = None
            if rt is not None or at is not None:
                ls = self._to_scalar(left)
                ref = max(abs(ls or 0.0), abs(rs or 0.0))
                tol = max((rt or 0.0) * ref, at or 0.0)
            self.record(test_name, lineno, idx, "isclose", left, right, tol)
        except Exception:
            pass

    def record_band(self, test_name: str, lineno: int, idx: int,
                    lo: Any, mid: Any, hi: Any) -> None:
        try:
            los = self._to_scalar(lo)
            his = self._to_scalar(hi)
            if los is not None and his is not None:
                center = 0.5 * (los + his)
                half = abs(0.5 * (his - los))
                self.record(test_name, lineno, idx, "band", mid, center, half)
        except Exception:
            pass

    def export(self) -> dict[str, dict[str, Any]]:
        out: dict[str, dict[str, Any]] = {}
        for key, e in self.sites.items():
            mean_left = (e["sum_left"] / e["n_left"]) if e["n_left"] else None
            out[key] = {
                "test": e["test"],
                "line": e["line"],
                "kind": e["kind"],
                "count": e["count"],
                "left": e["left"],
                "mean_left": mean_left,
                "right": e["right"],
                "tol": e["tol"],
                "diff": e["diff"],
                "max_diff": e["max_diff"],
            }
        return out


def _is_abs_diff_call(node: ast.AST) -> tuple[ast.AST, ast.AST] | None:
    if not isinstance(node, ast.Call) or len(node.args) != 1 or node.keywords:
        return None
    fn = node.func
    is_abs = (isinstance(fn, ast.Name) and fn.id == "abs") or (
        isinstance(fn, ast.Attribute) and fn.attr == "abs"
    )
    if not is_abs:
        return None
    arg = node.args[0]
    if isinstance(arg, ast.BinOp) and isinstance(arg.op, ast.Sub):
        return arg.left, arg.right
    return None


def _isclose_name(fn: ast.AST) -> str | None:
    if isinstance(fn, ast.Name) and fn.id in ("isclose", "allclose"):
        return fn.id
    if isinstance(fn, ast.Attribute) and fn.attr in ("isclose", "allclose"):
        return fn.attr
    return None


class _AssertRewriter(ast.NodeTransformer):
    """Rewrites `assert` inside `def test_*` functions to log numeric left/right/tol without double evaluation."""

    def __init__(self) -> None:
        self._test_stack: list[str] = []
        self._counter = 0

    def _next_id(self) -> int:
        self._counter += 1
        return self._counter

    def visit_FunctionDef(self, node: ast.FunctionDef) -> ast.AST:
        pushed = False
        if node.name.startswith("test_") or not self._test_stack:
            self._test_stack.append(node.name)
            pushed = True
        try:
            return self.generic_visit(node)
        finally:
            if pushed:
                self._test_stack.pop()

    def visit_AsyncFunctionDef(self, node: ast.AsyncFunctionDef) -> ast.AST:
        return node

    def _make_assert(self, ok_name: str, msg: ast.expr | None, lineno: int) -> ast.Assert:
        stmt = ast.Assert(test=ast.Name(id=ok_name, ctx=ast.Load()), msg=msg)
        stmt.lineno = lineno
        stmt.col_offset = 0
        return stmt

    def _rewrite_clause(self, expr: ast.expr, msg: ast.expr | None, lineno: int,
                        test_name: str) -> list[ast.stmt]:
        if isinstance(expr, ast.BoolOp) and isinstance(expr.op, ast.And):
            stmts: list[ast.stmt] = []
            for v in expr.values:
                stmts.extend(self._rewrite_clause(v, msg, lineno, test_name))
            return stmts

        idx = self._next_id()

        # 1. abs(x - y) < tol  or  tol > abs(x - y)
        if isinstance(expr, ast.Compare) and len(expr.ops) == 1:
            op = expr.ops[0]
            left, right = expr.left, expr.comparators[0]
            flipped = False
            pair = _is_abs_diff_call(left)
            if pair is not None and isinstance(op, (ast.Lt, ast.LtE)):
                x_node, y_node, tol_node = pair[0], pair[1], right
            else:
                pair2 = _is_abs_diff_call(right)
                if pair2 is not None and isinstance(op, (ast.Gt, ast.GtE)):
                    x_node, y_node, tol_node = pair2[0], pair2[1], left
                    flipped = True
                else:
                    pair2 = None
                    x_node = y_node = tol_node = None  # type: ignore[assignment]
            if (pair is not None and isinstance(op, (ast.Lt, ast.LtE))) or (pair2 is not None):
                vx, vy, vt, vok = f"_fz_x_{idx}", f"_fz_y_{idx}", f"_fz_t_{idx}", f"_fz_ok_{idx}"
                diff_expr = ast.Call(
                    func=ast.Name(id="abs", ctx=ast.Load()),
                    args=[ast.BinOp(left=ast.Name(id=vx, ctx=ast.Load()), op=ast.Sub(),
                                    right=ast.Name(id=vy, ctx=ast.Load()))],
                    keywords=[],
                )
                cmp_op = {ast.Gt: ast.Lt(), ast.GtE: ast.LtE()}.get(type(op), op) if flipped else op
                ok_expr = ast.Compare(left=diff_expr, ops=[cmp_op],
                                      comparators=[ast.Name(id=vt, ctx=ast.Load())])
                log_call = ast.Expr(value=ast.Call(
                    func=ast.Attribute(value=ast.Name(id="__fuzz_tracker__", ctx=ast.Load()),
                                       attr="record", ctx=ast.Load()),
                    args=[ast.Constant(test_name), ast.Constant(lineno), ast.Constant(idx),
                          ast.Constant("abs_diff"), ast.Name(id=vx, ctx=ast.Load()),
                          ast.Name(id=vy, ctx=ast.Load()), ast.Name(id=vt, ctx=ast.Load())],
                    keywords=[],
                ))
                return [
                    ast.Assign(targets=[ast.Name(id=vx, ctx=ast.Store())], value=x_node),
                    ast.Assign(targets=[ast.Name(id=vy, ctx=ast.Store())], value=y_node),
                    ast.Assign(targets=[ast.Name(id=vt, ctx=ast.Store())], value=tol_node),
                    ast.Assign(targets=[ast.Name(id=vok, ctx=ast.Store())], value=ok_expr),
                    log_call,
                    self._make_assert(vok, msg, lineno),
                ]

        # 2. math.isclose / np.isclose / np.allclose
        if isinstance(expr, ast.Call) and _isclose_name(expr.func) is not None and len(expr.args) >= 2:
            if not any(isinstance(a, ast.Starred) for a in expr.args) and not any(k.arg is None for k in expr.keywords):
                va, vb, vok = f"_fz_a_{idx}", f"_fz_b_{idx}", f"_fz_ok_{idx}"
                stmts = [
                    ast.Assign(targets=[ast.Name(id=va, ctx=ast.Store())], value=expr.args[0]),
                    ast.Assign(targets=[ast.Name(id=vb, ctx=ast.Store())], value=expr.args[1]),
                ]
                call_args: list[ast.expr] = [ast.Name(id=va, ctx=ast.Load()), ast.Name(id=vb, ctx=ast.Load())]
                for j, a in enumerate(expr.args[2:], 2):
                    vj = f"_fz_arg_{idx}_{j}"
                    stmts.append(ast.Assign(targets=[ast.Name(id=vj, ctx=ast.Store())], value=a))
                    call_args.append(ast.Name(id=vj, ctx=ast.Load()))
                call_kws: list[ast.keyword] = []
                rel_node: ast.expr = ast.Constant(None)
                abs_node: ast.expr = ast.Constant(None)
                for kw in expr.keywords:
                    vk = f"_fz_kw_{idx}_{kw.arg}"
                    stmts.append(ast.Assign(targets=[ast.Name(id=vk, ctx=ast.Store())], value=kw.value))
                    call_kws.append(ast.keyword(arg=kw.arg, value=ast.Name(id=vk, ctx=ast.Load())))
                    if kw.arg in ("rel_tol", "rtol"):
                        rel_node = ast.Name(id=vk, ctx=ast.Load())
                    elif kw.arg in ("abs_tol", "atol"):
                        abs_node = ast.Name(id=vk, ctx=ast.Load())
                stmts.append(ast.Assign(
                    targets=[ast.Name(id=vok, ctx=ast.Store())],
                    value=ast.Call(func=expr.func, args=call_args, keywords=call_kws),
                ))
                stmts.append(ast.Expr(value=ast.Call(
                    func=ast.Attribute(value=ast.Name(id="__fuzz_tracker__", ctx=ast.Load()),
                                       attr="record_isclose", ctx=ast.Load()),
                    args=[ast.Constant(test_name), ast.Constant(lineno), ast.Constant(idx),
                          ast.Name(id=va, ctx=ast.Load()), ast.Name(id=vb, ctx=ast.Load()),
                          rel_node, abs_node],
                    keywords=[],
                )))
                stmts.append(self._make_assert(vok, msg, lineno))
                return stmts

        # 3. Chained 2-op bounds: lo < x < hi
        if isinstance(expr, ast.Compare) and len(expr.ops) == 2 and all(
            isinstance(o, (ast.Lt, ast.LtE, ast.Gt, ast.GtE)) for o in expr.ops
        ):
            v0, v1, v2, vok = f"_fz_0_{idx}", f"_fz_1_{idx}", f"_fz_2_{idx}", f"_fz_ok_{idx}"
            return [
                ast.Assign(targets=[ast.Name(id=v0, ctx=ast.Store())], value=expr.left),
                ast.Assign(targets=[ast.Name(id=v1, ctx=ast.Store())], value=expr.comparators[0]),
                ast.Assign(targets=[ast.Name(id=v2, ctx=ast.Store())], value=expr.comparators[1]),
                ast.Assign(targets=[ast.Name(id=vok, ctx=ast.Store())],
                           value=ast.Compare(left=ast.Name(id=v0, ctx=ast.Load()), ops=expr.ops,
                                             comparators=[ast.Name(id=v1, ctx=ast.Load()),
                                                          ast.Name(id=v2, ctx=ast.Load())])),
                ast.Expr(value=ast.Call(
                    func=ast.Attribute(value=ast.Name(id="__fuzz_tracker__", ctx=ast.Load()),
                                       attr="record_band", ctx=ast.Load()),
                    args=[ast.Constant(test_name), ast.Constant(lineno), ast.Constant(idx),
                          ast.Name(id=v0, ctx=ast.Load()), ast.Name(id=v1, ctx=ast.Load()),
                          ast.Name(id=v2, ctx=ast.Load())],
                    keywords=[],
                )),
                self._make_assert(vok, msg, lineno),
            ]

        # 4. Binary numeric comparisons: left op right
        if isinstance(expr, ast.Compare) and len(expr.ops) == 1 and isinstance(
            expr.ops[0], (ast.Lt, ast.LtE, ast.Gt, ast.GtE, ast.Eq, ast.NotEq)
        ):
            vl, vr, vok = f"_fz_l_{idx}", f"_fz_r_{idx}", f"_fz_ok_{idx}"
            return [
                ast.Assign(targets=[ast.Name(id=vl, ctx=ast.Store())], value=expr.left),
                ast.Assign(targets=[ast.Name(id=vr, ctx=ast.Store())], value=expr.comparators[0]),
                ast.Assign(targets=[ast.Name(id=vok, ctx=ast.Store())],
                           value=ast.Compare(left=ast.Name(id=vl, ctx=ast.Load()), ops=expr.ops,
                                             comparators=[ast.Name(id=vr, ctx=ast.Load())])),
                ast.Expr(value=ast.Call(
                    func=ast.Attribute(value=ast.Name(id="__fuzz_tracker__", ctx=ast.Load()),
                                       attr="record", ctx=ast.Load()),
                    args=[ast.Constant(test_name), ast.Constant(lineno), ast.Constant(idx),
                          ast.Constant("cmp"), ast.Name(id=vl, ctx=ast.Load()),
                          ast.Name(id=vr, ctx=ast.Load())],
                    keywords=[],
                )),
                self._make_assert(vok, msg, lineno),
            ]

        stmt = ast.Assert(test=expr, msg=msg)
        stmt.lineno = lineno
        stmt.col_offset = 0
        return [stmt]

    def visit_Assert(self, node: ast.Assert) -> ast.AST | list[ast.stmt]:
        if not self._test_stack or not self._test_stack[-1].startswith("test_"):
            return node
        stmts = self._rewrite_clause(node.test, node.msg, node.lineno, self._test_stack[-1])
        for s in stmts:
            ast.copy_location(s, node)
            ast.fix_missing_locations(s)
        return stmts


class _HookLoader:
    def __init__(self, fullname: str, path: Path, tracker: _AssertionTracker) -> None:
        self.fullname = fullname
        self.path = path
        self.tracker = tracker

    def create_module(self, spec: importlib.machinery.ModuleSpec) -> None:
        return None

    def exec_module(self, module: Any) -> None:
        src = self.path.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(self.path))
        tree = _AssertRewriter().visit(tree)
        ast.fix_missing_locations(tree)
        module.__dict__["__fuzz_tracker__"] = self.tracker
        code = compile(tree, str(self.path), "exec")
        exec(code, module.__dict__)


class _HookFinder:
    def __init__(self, target_module: str, target_path: Path, tracker: _AssertionTracker) -> None:
        self.target_module = target_module
        self.target_path = target_path
        self.tracker = tracker

    def find_spec(self, fullname: str, path: Any = None, target: Any = None) -> importlib.machinery.ModuleSpec | None:
        if fullname != self.target_module:
            return None
        return importlib.util.spec_from_file_location(
            fullname, str(self.target_path), loader=_HookLoader(fullname, self.target_path, self.tracker)
        )


def parse_marks(stdout: str) -> dict[str, str]:
    """Parse `run_module` / `test_config` / `test_paper` stdout into {test_name: 'ok'|'xfail'|'FAIL'|'reached'}."""
    out: dict[str, str] = {}
    last = ""
    for line in stdout.splitlines():
        parts = line.split()
        if len(parts) >= 2 and parts[0] in ("ok", "xfail", "FAIL", "skip"):
            out[parts[1]] = parts[0]
            last = parts[1]
        elif last and "TargetReached" in line and out.get(last) == "FAIL":
            out[last] = "reached"
    return out


def _module_file(mod_name: str) -> Path:
    parts = mod_name.split(".")[1:]
    cand = PKG_DIR.joinpath(*parts[:-1], parts[-1] + ".py")
    if cand.is_file():
        return cand
    init = PKG_DIR.joinpath(*parts, "__init__.py")
    if init.is_file():
        return init
    raise FileNotFoundError(f"Cannot locate source for {mod_name}")


def run_worker(module_name: str, no_hook: bool = False) -> int:
    t0 = time.perf_counter()
    if str(SRC_PYTHON) not in sys.path:
        sys.path.insert(0, str(SRC_PYTHON))
    import physics.cache as _pcache
    import physics.config as _cfg
    if module_name != "physics.tests.test_cache":
        _init_vals = {k: s.value for k, s in _cfg.SETTINGS.items()}

        def _worker_is_initial_state() -> bool:
            for k, v in _init_vals.items():
                s = _cfg.SETTINGS.get(k)
                if s is None or type(s.value) is not type(v) or s.value != v:
                    return False
            return True

        _pcache._is_default_state = _worker_is_initial_state  # type: ignore[assignment]
    tracker = _AssertionTracker()
    target_path = _module_file(module_name)
    finder = _HookFinder(module_name, target_path, tracker)
    if not no_hook:
        sys.meta_path.insert(0, finder)  # type: ignore[arg-type]

    buf = io.StringIO()
    err_msg = ""
    rc = 0
    try:
        with contextlib.redirect_stdout(buf), contextlib.redirect_stderr(buf):
            mod = importlib.import_module(module_name)
            if hasattr(mod, "main") and callable(mod.main):
                rc = int(mod.main() or 0)
            else:
                from physics.tests.targets import run_module
                rc = int(run_module(vars(mod)))
    except SystemExit as se:
        rc = int(se.code) if isinstance(se.code, int) else 1
    except Exception as exc:
        rc = 1
        err_msg = f"{type(exc).__name__}: {exc}"
    finally:
        if not no_hook and finder in sys.meta_path:
            sys.meta_path.remove(finder)  # type: ignore[arg-type]

    stdout = buf.getvalue()
    marks = parse_marks(stdout)
    if not marks:
        marks = {"<module>": "FAIL" if rc or err_msg else "ok"}
    payload = {
        "module": module_name,
        "rc": rc,
        "elapsed": round(time.perf_counter() - t0, 4),
        "marks": marks,
        "assertions": tracker.export(),
        "error": err_msg or (stdout[-500:] if rc and not any(v == "FAIL" for v in marks.values()) else ""),
    }
    sys.stdout.write("__FUZZ_JSON__ " + json.dumps(payload, separators=(",", ":")) + "\n")
    sys.stdout.flush()
    return 0


# --------------------------------------------------------------------------- static reach & subprocess runner

def _load_touched_tests():
    spec = importlib.util.spec_from_file_location("tools_touched_tests", TOOLS_DIR / "touched_tests.py")
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def level2_test_modules() -> set[str]:
    tt = _load_touched_tests()
    out: set[str] = set()
    for p in (PKG_DIR / "tests").rglob("test_*.py"):
        for line in p.read_text(encoding="utf-8", errors="replace").splitlines():
            if line.split("=")[0].strip() == "LEVEL":
                try:
                    val = int(line.split("=")[1].split("#")[0].strip())
                    if val >= 2:
                        out.add(tt._path_to_module(p.relative_to(PKG_DIR)))
                except ValueError:
                    pass
    return out


def _iter_module_import_nodes(tree: ast.Module, include_nested: bool) -> list[ast.stmt]:
    """Return AST import statements for a file; if not include_nested, skip FunctionDef/AsyncFunctionDef/ClassDef."""
    if include_nested:
        return [n for n in ast.walk(tree) if isinstance(n, (ast.Import, ast.ImportFrom))]
    out: list[ast.stmt] = []

    def walk_body(stmts: list[ast.stmt]) -> None:
        for st in stmts:
            if isinstance(st, (ast.Import, ast.ImportFrom)):
                out.append(st)
            elif isinstance(st, (ast.If, ast.With, ast.AsyncWith, ast.For, ast.AsyncFor, ast.While)):
                walk_body(st.body)
                walk_body(getattr(st, "orelse", []))
            elif isinstance(st, ast.Try):
                walk_body(st.body)
                for h in st.handlers:
                    walk_body(h.body)
                walk_body(st.orelse)
                walk_body(st.finalbody)
            elif hasattr(ast, "TryStar") and isinstance(st, ast.TryStar):
                walk_body(st.body)
                for h in st.handlers:
                    walk_body(h.body)
                walk_body(st.orelse)
                walk_body(st.finalbody)

    walk_body(tree.body)
    return out


def _build_refined_import_graph(tt: Any) -> dict[str, list[str]]:
    """Keep all imports (top-level + function-body) inside tests, and top-level-only imports in library code."""
    py_files: dict[Path, str] = {}
    is_pkg: set[str] = set()
    for p in sorted(PKG_DIR.rglob("*.py")):
        if "__pycache__" in p.parts:
            continue
        mod = tt._path_to_module(p.relative_to(PKG_DIR))
        py_files[p] = mod
        if p.name == "__init__.py":
            is_pkg.add(mod)

    all_modules = set(py_files.values())
    importers: dict[str, set[str]] = {m: set() for m in all_modules}
    for p, mod in py_files.items():
        pkg_name = mod if mod in is_pkg else mod.rsplit(".", 1)[0]
        try:
            tree = ast.parse(p.read_text(encoding="utf-8", errors="ignore"), filename=str(p))
        except SyntaxError:
            continue
        deps: set[str] = set()
        for node in _iter_module_import_nodes(tree, include_nested=tt._is_test_module(mod)):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    cur = alias.name
                    while cur:
                        if cur in all_modules:
                            deps.add(cur)
                        if "." not in cur:
                            break
                        cur = cur.rsplit(".", 1)[0]
            elif isinstance(node, ast.ImportFrom):
                mod_name = tt._resolve_relative(pkg_name, node.level, node.module) if node.level > 0 else (node.module or "")
                if not mod_name:
                    continue
                if mod_name in all_modules:
                    deps.add(mod_name)
                for alias in node.names:
                    if alias.name == "*":
                        continue
                    cand = f"{mod_name}.{alias.name}"
                    if cand in all_modules:
                        deps.add(cand)
        for dep in deps:
            if dep != mod:
                importers[dep].add(mod)
    return {m: sorted(srcs) for m, srcs in sorted(importers.items()) if srcs}


def compute_static_reach() -> tuple[dict[str, dict[str, Any]], list[str], list[str]]:
    """Return (reach_by_setting, all_modules, excluded_modules) without importing any test modules."""
    if str(SRC_PYTHON) not in sys.path:
        sys.path.insert(0, str(SRC_PYTHON))
    from physics import config

    tt = _load_touched_tests()
    full_graph = tt.build_import_graph(ROOT)
    refined_graph = _build_refined_import_graph(tt)
    excluded = sorted(level2_test_modules() | EXCLUDED_SELF_TESTS)
    excluded_set = set(excluded) | BASELINE_TIMEOUT_EXCLUDES

    py_texts: dict[str, str] = {}
    for p in PKG_DIR.rglob("*.py"):
        if "__pycache__" in p.parts or p.name == "config.py":
            continue
        py_texts[tt._path_to_module(p.relative_to(PKG_DIR))] = p.read_text(encoding="utf-8", errors="replace")

    def resolve_used_by(ref: str) -> str | None:
        parts = ref.split(".")
        for k in range(len(parts), 0, -1):
            cand = PKG_DIR.joinpath(*parts[:k])
            if cand.with_suffix(".py").is_file() or (cand / "__init__.py").is_file():
                return "physics." + ".".join(parts[:k])
        return None

    def rev_closure(seeds: set[str], g: dict[str, list[str]]) -> set[str]:
        seen = set(seeds)
        q = deque(seeds)
        tests = {s for s in seeds if tt._is_test_module(s)}
        while q:
            cur = q.popleft()
            for imp in g.get(cur, ()):
                if tt._is_test_module(imp):
                    tests.add(imp)
                if imp not in seen:
                    seen.add(imp)
                    q.append(imp)
        return tests - excluded_set

    reach: dict[str, dict[str, Any]] = {}
    all_mods: set[str] = set()
    for s in config.DEFAULTS.values():
        if s.kind not in FUZZABLE_KINDS:
            continue
        ub_seeds = {m for u in s.used_by if (m := resolve_used_by(u)) is not None}
        txt_seeds = {m for m, t in py_texts.items() if f'"{s.name}"' in t or f"'{s.name}'" in t}
        ub_tests = rev_closure(ub_seeds, refined_graph)
        txt_tests = rev_closure(txt_seeds, refined_graph)
        union_tests = sorted(ub_tests | txt_tests)
        full_tests = rev_closure(ub_seeds | txt_seeds, full_graph)
        all_mods.update(union_tests)
        reach[s.name] = {
            "used_by": sorted(ub_tests),
            "text": sorted(txt_tests),
            "union": union_tests,
            "extra_text": sorted(txt_tests - ub_tests),
            "full_ast_count": len(full_tests),
        }
    return reach, sorted(all_mods), excluded


def run_module_subprocess(module_name: str, physics_set: str | None, timeout: int,
                          no_hook: bool = False) -> dict[str, Any]:
    env = dict(
        os.environ,
        PHYSICS_NO_DISK_CACHE="1",
        OMP_NUM_THREADS="1",
        OPENBLAS_NUM_THREADS="1",
        MKL_NUM_THREADS="1",
        VECLIB_MAXIMUM_THREADS="1",
    )
    env["PYTHONPATH"] = os.pathsep.join(p for p in (str(SRC_PYTHON), env.get("PYTHONPATH", "")) if p)
    if physics_set:
        env["PHYSICS_SET"] = physics_set
    else:
        env.pop("PHYSICS_SET", None)
    cmd = [sys.executable, str(Path(__file__).resolve()), "--worker", module_name]
    if no_hook:
        cmd.append("--no-hook")
    t0 = time.perf_counter()
    try:
        proc = subprocess.run(cmd, env=env, cwd=str(ROOT), capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return {
            "module": module_name,
            "rc": -1,
            "elapsed": round(time.perf_counter() - t0, 4),
            "marks": {"<module>": "TIMEOUT"},
            "assertions": {},
            "error": f"TimeoutExpired after {timeout}s",
        }
    for line in reversed(proc.stdout.splitlines()):
        if line.startswith("__FUZZ_JSON__ "):
            try:
                return json.loads(line[len("__FUZZ_JSON__ "):])
            except ValueError as exc:
                return {
                    "module": module_name,
                    "rc": proc.returncode or 1,
                    "elapsed": round(time.perf_counter() - t0, 4),
                    "marks": {"<module>": "FAIL"},
                    "assertions": {},
                    "error": f"JSON decode error: {exc}",
                }
    return {
        "module": module_name,
        "rc": proc.returncode or 1,
        "elapsed": round(time.perf_counter() - t0, 4),
        "marks": {"<module>": "FAIL"},
        "assertions": {},
        "error": (proc.stderr or proc.stdout)[-500:],
    }


def _atomic_write_json(path: Path, data: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp = tempfile.mkstemp(dir=path.parent, prefix=".tmp_fuzz_", suffix=".json")
    tmp_path = Path(tmp)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            json.dump(data, fh, indent=1, sort_keys=False)
        os.replace(tmp_path, path)
    except BaseException:
        tmp_path.unlink(missing_ok=True)
        raise


def _delta_value(base_entry: dict[str, Any], alt_entry: dict[str, Any]) -> float | None:
    """Delta = (x(alt) - x(default)) / scale, using tol when positive else |x(default)|."""
    bx = base_entry.get("mean_left")
    ax = alt_entry.get("mean_left")
    if bx is None or ax is None:
        return None
    tol = base_entry.get("tol")
    if tol is not None and tol > 0:
        scale = float(tol)
    elif abs(float(bx)) > 0:
        scale = abs(float(bx))
    else:
        scale = 1.0
    val = (float(ax) - float(bx)) / scale
    return val if math.isfinite(val) else None


def _compare_module(base_mod: dict[str, Any], alt_mod: dict[str, Any],
                    mod_name: str) -> dict[str, Any]:
    bm = base_mod.get("marks", {})
    am = alt_mod.get("marks", {})
    red: list[str] = []
    reached: list[str] = []
    other_marks: list[str] = []

    if "<module>" in am and am["<module>"] in ("FAIL", "TIMEOUT") and "<module>" not in bm:
        red.append(f"{mod_name}::<module> ({am['<module>']})")
    else:
        for test in sorted(set(bm) | set(am)):
            b, a = bm.get(test), am.get(test)
            if a == b:
                continue
            if a == "reached":
                reached.append(f"{mod_name}::{test}")
            elif a in ("FAIL", "TIMEOUT"):
                red.append(f"{mod_name}::{test} ({b} -> {a})")
            else:
                other_marks.append(f"{mod_name}::{test} ({b} -> {a})")

    ba = base_mod.get("assertions", {})
    aa = alt_mod.get("assertions", {})
    deltas: dict[str, float] = {}
    for k, be in ba.items():
        ae = aa.get(k)
        if ae is None:
            continue
        d = _delta_value(be, ae)
        if d is not None and abs(d) > 1e-12:
            deltas[f"{mod_name}::{k}"] = d
    return {
        "elapsed": alt_mod.get("elapsed", 0.0),
        "red": red,
        "reached": reached,
        "other_marks": other_marks,
        "deltas": deltas,
        "n_asserts_seen": len(aa),
        "error": alt_mod.get("error", ""),
    }


# --------------------------------------------------------------------------- analysis & reports

def _shared_functions(s1_name: str, s2_name: str, settings_meta: dict[str, dict[str, Any]]) -> list[str]:
    u1 = set(settings_meta[s1_name]["used_by"])
    u2 = set(settings_meta[s2_name]["used_by"])
    direct = sorted(u1 & u2)
    if direct:
        return direct
    m1 = {u.rsplit(".", 1)[0] for u in u1}
    m2 = {u.rsplit(".", 1)[0] for u in u2}
    return sorted(m1 & m2)


def _connected_components(nodes: list[str], edges: list[tuple[str, str]]) -> list[list[str]]:
    adj: dict[str, set[str]] = {n: set() for n in nodes}
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    seen: set[str] = set()
    comps: list[list[str]] = []
    for n in nodes:
        if n in seen:
            continue
        comp: list[str] = []
        q = deque([n])
        seen.add(n)
        while q:
            cur = q.popleft()
            comp.append(cur)
            for nxt in sorted(adj[cur]):
                if nxt not in seen:
                    seen.add(nxt)
                    q.append(nxt)
        comps.append(sorted(comp))
    comps.sort(key=lambda c: (-len(c), c[0]))
    return comps


def _test_to_spine_sections(test_modules: list[str]) -> dict[str, list[str]]:
    """Map `physics.tests.*` modules to `registry/headlines.json` section keys via `registry/results/*.jsonl` citations."""
    out: dict[str, set[str]] = {m: set() for m in test_modules}
    rec_to_secs: dict[str, set[str]] = defaultdict(set)
    if HEADLINES_JSON.is_file():
        hdata = json.loads(HEADLINES_JSON.read_text(encoding="utf-8"))
        for sec in hdata if isinstance(hdata, list) else hdata.get("sections", []):
            key = str(sec.get("key", ""))
            if not key:
                continue
            for rid in sec.get("records", []):
                rec_to_secs[str(rid)].add(key)
            for part in sec.get("parts", []):
                for rid in part.get("records", []):
                    rec_to_secs[str(rid)].add(key)

    # Precompute short module stems & relative paths for matching against JSONL statements
    stems: dict[str, list[str]] = defaultdict(list)
    rel_paths: dict[str, str] = {}
    for m in test_modules:
        short = m.removeprefix("physics.tests.")
        rel = short.replace(".", "/") + ".py"
        rel_paths[rel] = m
        stems[short.rsplit(".", 1)[-1]].append(m)

    results_dir = ROOT / "registry" / "results"
    if results_dir.is_dir():
        import re
        test_re = re.compile(r"\btest_[a-zA-Z0-9_]+\b")
        for jf in sorted(results_dir.glob("*.jsonl")):
            for line in jf.read_text(encoding="utf-8", errors="replace").splitlines():
                if not line.strip():
                    continue
                try:
                    rec = json.loads(line)
                except ValueError:
                    continue
                secs: set[str] = set()
                if rec.get("section"):
                    secs.add(str(rec["section"]))
                for asec in rec.get("also_in_sections", []) or []:
                    secs.add(str(asec))
                secs.update(rec_to_secs.get(str(rec.get("id", "")), ()))
                if not secs:
                    continue
                blob = " ".join(str(rec.get(k, "")) for k in ("title", "statement", "open"))
                for rel, mod in rel_paths.items():
                    if rel in blob:
                        out[mod].update(secs)
                for tok in test_re.findall(blob):
                    for mod in stems.get(tok, ()):
                        out[mod].update(secs)
    return {m: sorted(s) for m, s in out.items()}


def _numbers_surprise(value: Any) -> str:
    """Compute numbers.py hits/chance for scalar numeric candidate alternatives where applicable."""
    try:
        from fractions import Fraction
        if isinstance(value, bool) or isinstance(value, (str, dict, tuple)):
            if isinstance(value, str):
                try:
                    x = float(Fraction(value))
                except Exception:
                    return "-"
            else:
                return "-"
        else:
            x = float(value)
        if not (math.isfinite(x) and x > 0):
            return "-"
        from physics.modem.demodulation import numbers
        hits = numbers.hits(x, tolerance=1e-2, max_size=5)
        if not hits:
            return "0 hits (tol=1e-2, size<=5)"
        best = hits[0]
        p = numbers.chance(x, tolerance=1e-2, size=best.size, trials=4000, max_size=5)
        return f"nearest {best} (size {best.size}, chance {p:.3f})"
    except Exception:
        return "-"


def analyze_and_write_reports(data: dict[str, Any], md_path: Path, rel_path: Path) -> dict[str, Any]:
    import numpy as np

    settings_meta = {row["setting"]: row for row in data["settings"]}
    singles = data.get("singles", [])
    by_setting: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for row in singles:
        by_setting[row["setting"]].append(row)

    # Classify settings and build response sets F_s
    load_bearing: list[dict[str, Any]] = []
    labels: list[str] = []
    candidates: list[dict[str, Any]] = []
    F_s: dict[str, set[str]] = {}
    F_marks: dict[str, set[str]] = {}
    setting_deltas: dict[str, dict[str, float]] = {}

    for name in settings_meta:
        rows = by_setting.get(name, [])
        all_red: set[str] = set()
        all_reached: set[str] = set()
        all_moved_asserts: set[str] = set()
        max_delta_by_key: dict[str, float] = {}
        alt_summaries = []
        for r in rows:
            reds = r.get("red", [])
            reached = r.get("reached", [])
            deltas = {k: dv for k, dv in r.get("deltas", {}).items() if abs(dv) >= DELTA_MIN}
            all_red.update(reds)
            all_reached.update(reached)
            all_moved_asserts.update(deltas.keys())
            for k, dv in deltas.items():
                if k not in max_delta_by_key or abs(dv) > abs(max_delta_by_key[k]):
                    max_delta_by_key[k] = dv
            alt_summaries.append((r["alt_str"], len(reds), len(reached), len(deltas)))
            if reached and not reds:
                candidates.append({
                    "setting": name,
                    "kind": settings_meta[name]["kind"],
                    "alt": r["alt_str"],
                    "reached": reached,
                    "tries": len(rows),
                    "surprise": _numbers_surprise(r["alt"]),
                })
        F_marks[name] = {x.split(" (")[0] for x in all_red} | all_reached
        F_s[name] = F_marks[name] | all_moved_asserts
        setting_deltas[name] = max_delta_by_key
        if all_red:
            load_bearing.append({
                "setting": name,
                "kind": settings_meta[name]["kind"],
                "n_red": len(all_red),
                "n_reached": len(all_reached),
                "n_asserts": len(all_moved_asserts),
                "alts": alt_summaries,
                "red_tests": sorted(all_red),
            })
        elif not all_reached:
            labels.append(name)

    load_bearing.sort(key=lambda r: (-r["n_red"], -r["n_asserts"], r["setting"]))

    # Slack & hidden couplings
    slack: list[dict[str, Any]] = []
    hidden_couplings: list[dict[str, Any]] = []
    for name, meta in settings_meta.items():
        ub_mods = set(meta["reach"]["used_by"])
        txt_mods = set(meta["reach"]["text"])
        resp_mods = {item.split("::")[0] for item in F_s[name]}
        if not F_s[name]:
            slack.append({"setting": name, "kind": meta["kind"], "n_static_mods": len(meta["reach"]["union"])})
        outside_ub = sorted(resp_mods - ub_mods)
        if outside_ub:
            hidden_couplings.append({
                "setting": name,
                "kind": meta["kind"],
                "outside_used_by": outside_ub,
                "outside_all_static": sorted(resp_mods - (ub_mods | txt_mods)),
            })

    # Setting Jaccard overlaps J(s, s')
    active_settings = sorted(s for s, fs in F_s.items() if fs)
    overlaps: list[dict[str, Any]] = []
    edges_05: list[tuple[str, str]] = []
    edges_02: list[tuple[str, str]] = []
    for i, s1 in enumerate(active_settings):
        for s2 in active_settings[i + 1:]:
            inter = F_s[s1] & F_s[s2]
            if not inter:
                continue
            union = F_s[s1] | F_s[s2]
            j = len(inter) / len(union)
            if j > 0.5:
                edges_05.append((s1, s2))
                overlaps.append({
                    "s1": s1, "s2": s2, "jaccard": round(j, 4),
                    "inter": len(inter), "union": len(union),
                    "shared_code": _shared_functions(s1, s2, settings_meta),
                })
            if j >= 0.25:
                edges_02.append((s1, s2))
    overlaps.sort(key=lambda r: (-r["jaccard"], -r["inter"], r["s1"], r["s2"]))
    setting_clusters = _connected_components(active_settings, edges_05)
    broad_clusters = _connected_components(active_settings, edges_02)

    # Transposed: test modules that move together
    F_test: dict[str, set[str]] = defaultdict(set)
    for s, fs in F_s.items():
        for item in fs:
            mod = item.split("::")[0]
            F_test[mod].add(s)
    moved_tests = sorted(F_test)
    test_edges: list[tuple[str, str]] = []
    for i, t1 in enumerate(moved_tests):
        for t2 in moved_tests[i + 1:]:
            inter = F_test[t1] & F_test[t2]
            if not inter:
                continue
            j = len(inter) / len(F_test[t1] | F_test[t2])
            if j > 0.5:
                test_edges.append((t1, t2))
    test_clusters = _connected_components(moved_tests, test_edges)
    test_sections = _test_to_spine_sections(moved_tests)

    # SVD / rank of response matrix Delta (active settings x moved assertions)
    all_keys = sorted({k for dm in setting_deltas.values() for k in dm})
    rank_info: dict[str, Any] = {"n_settings": 0, "n_assertions": len(all_keys), "singular_values": []}
    if active_settings and all_keys:
        s_rows = [s for s in active_settings if setting_deltas[s]]
        if s_rows:
            M = np.zeros((len(s_rows), len(all_keys)), dtype=float)
            for i, s in enumerate(s_rows):
                dm = setting_deltas[s]
                for j, k in enumerate(all_keys):
                    if k in dm:
                        M[i, j] = math.asinh(dm[k])
            sv = np.linalg.svd(M, compute_uv=False)
            tol = 1e-6 * sv[0] if len(sv) and sv[0] > 0 else 1e-12
            eff_rank = int(np.sum(sv > tol))
            cum = np.cumsum(sv ** 2) / max(float(np.sum(sv ** 2)), 1e-30)
            rank_99 = int(np.searchsorted(cum, 0.99) + 1) if len(cum) else 0
            rank_95 = int(np.searchsorted(cum, 0.95) + 1) if len(cum) else 0
            # Find near-collinear setting pairs (cosine > 0.99)
            norms = np.linalg.norm(M, axis=1)
            collinear = []
            for i in range(len(s_rows)):
                if norms[i] == 0:
                    continue
                for j in range(i + 1, len(s_rows)):
                    if norms[j] == 0:
                        continue
                    cos = float(np.dot(M[i], M[j]) / (norms[i] * norms[j]))
                    if abs(cos) > 0.98:
                        collinear.append((s_rows[i], s_rows[j], round(cos, 4)))
            rank_info = {
                "n_settings": len(s_rows),
                "n_assertions": len(all_keys),
                "numerical_rank": eff_rank,
                "rank_99": rank_99,
                "rank_95": rank_95,
                "singular_values": [round(float(x), 4) for x in sv[:30]],
                "collinear_pairs": collinear[:25],
            }

    # Epistasis summary from pairs
    epistatic_pairs: list[dict[str, Any]] = []
    additive_pairs: list[dict[str, Any]] = []
    for p in data.get("pairs", []):
        max_eps = p.get("max_abs_epistasis", 0.0)
        mark_inter = p.get("mark_interactions", [])
        n_sig_eps = sum(1 for v in p.get("top_epistasis", {}).values() if abs(v) >= EPS_MIN)
        entry = {
            "s1": p["s1"], "a1": p["a1_str"], "s2": p["s2"], "a2": p["a2_str"],
            "max_abs_epistasis": round(float(max_eps), 4),
            "n_nonzero_eps": n_sig_eps if max_eps >= EPS_MIN else 0,
            "mark_interactions": mark_inter,
        }
        if max_eps >= EPS_MIN or mark_inter:
            epistatic_pairs.append(entry)
        else:
            additive_pairs.append(entry)
    epistatic_pairs.sort(key=lambda r: (-r["max_abs_epistasis"], -len(r["mark_interactions"]), r["s1"], r["s2"]))

    # Write ledger_fuzz.md
    md_lines = [
        "# Ledger Fuzzing Summary (`sims/run2785/ledger_fuzz.json`)",
        "",
        f"- **Baseline modules**: {len(data.get('baseline', {}))}",
        f"- **Fuzzable settings**: {len(settings_meta)} ({len(singles)} setting-alternative pairs)",
        f"- **Load-bearing settings**: {len(load_bearing)}",
        f"- **Only-a-label settings**: {len(labels)} ({len(slack)} slack, {len(labels) - len(slack)} moving numeric assertions within passing bounds at |Delta| >= {DELTA_MIN})",
        f"- **Candidate transitions (0 red, >=1 reached)**: {len(candidates)} across {len({c['setting'] for c in candidates})} settings",
        f"- **Noise floor**: `|Delta| >= {DELTA_MIN}`, `|eps| >= {EPS_MIN}` (excludes `<= 0.00286` unseeded `eigsh` ULP jitter)",
        "",
        "## Top 15 Load-Bearing Settings",
        "",
        "| Setting | Kind | Max red tests | Reached | Moved assertions |",
        "|---|---|---:|---:|---:|",
    ]
    for r in load_bearing[:15]:
        md_lines.append(f"| `{r['setting']}` | {r['kind']} | {r['n_red']} | {r['n_reached']} | {r['n_asserts']} |")
    md_lines.extend(["", "## Only-a-Label Settings (No Mark Changed)", ""])
    for name in sorted(labels):
        n_mov = len(setting_deltas[name])
        note = f"moves {n_mov} assertions (max|Delta|={max(abs(v) for v in setting_deltas[name].values()):.2f}) within bounds" if n_mov else "slack (0 shifted assertions above noise)"
        md_lines.append(f"- `{name}` ({settings_meta[name]['kind']}): default `{settings_meta[name]['default_str']}` — {note}")
    md_lines.extend(["", "## Candidate Alternatives (0 Red, >=1 Reached)", ""])
    if candidates:
        md_lines.append("| Setting | Alternative | Tries | Reached targets | `numbers.py` surprise |")
        md_lines.append("|---|---|---:|---|---|")
        for c in candidates:
            md_lines.append(f"| `{c['setting']}` | `{c['alt']}` | {c['tries']} | {', '.join(c['reached'])} | {c['surprise']} |")
    else:
        md_lines.append("None (every alternative that reached an expected failure also broke passing tests, or reached none).")
    md_path.write_text("\n".join(md_lines) + "\n", encoding="utf-8")

    # Write relations.md
    rel_lines = [
        "# Ledger Relations (`sims/run2785/relations.md`)",
        "",
        "## 1. Overlaps J(s, s') > 0.5 and Shared Structure",
        "",
        "| Setting 1 | Setting 2 | J(s, s') | |F1 ∩ F2| / |F1 ∪ F2| | Shared functions / modules |",
        "|---|---|---:|---:|---|",
    ]
    for o in overlaps[:50]:
        shared = ", ".join(o["shared_code"][:4]) or "(shared downstream test/import chain)"
        rel_lines.append(f"| `{o['s1']}` | `{o['s2']}` | {o['jaccard']:.3f} | {o['inter']}/{o['union']} | {shared} |")

    rel_lines.extend([
        "",
        "## 2. Setting Clusters (connected components at J > 0.5, plus J >= 0.25)",
        "",
        f"Clusters at J > 0.5 ({len(setting_clusters)} components, {sum(1 for c in setting_clusters if len(c) > 1)} multi-setting):",
    ])
    for i, c in enumerate(setting_clusters, 1):
        if len(c) > 1:
            rel_lines.append(f"- Cluster {i} ({len(c)}): {', '.join(f'`{x}`' for x in c)}")
    rel_lines.append("")
    rel_lines.append(f"Coarser clusters at J >= 0.25 ({len(broad_clusters)} components):")
    for i, c in enumerate(broad_clusters, 1):
        if len(c) > 1:
            rel_lines.append(f"- Broad cluster {i} ({len(c)}): {', '.join(f'`{x}`' for x in c)}")

    rel_lines.extend([
        "",
        "## 3. Transposed Test Clusters vs Spine Sections",
        "",
        f"Moved test modules ({len(moved_tests)} modules; {len(test_clusters)} clusters at J > 0.5):",
    ])
    sec_to_clusters: dict[str, set[int]] = defaultdict(set)
    cross_chapter_clusters: list[tuple[int, list[str], list[str]]] = []
    for i, c in enumerate(test_clusters, 1):
        secs_in_c = sorted({sec for m in c for sec in test_sections.get(m, [])})
        for sec in secs_in_c:
            sec_to_clusters[sec].add(i)
        if len(c) > 1 and len(secs_in_c) > 1:
            cross_chapter_clusters.append((i, c, secs_in_c))
        if i <= 25:
            short = ", ".join(x.removeprefix("physics.tests.") for x in c[:8])
            more = f" (+{len(c) - 8} more)" if len(c) > 8 else ""
            sec_lbl = f" [sections: {', '.join(secs_in_c[:5])}{'...' if len(secs_in_c) > 5 else ''}]" if secs_in_c else " [sections: unmapped]"
            rel_lines.append(f"- Test cluster {i} ({len(c)}): {short}{more}{sec_lbl}")

    split_sections = sorted((sec, sorted(cids)) for sec, cids in sec_to_clusters.items() if len(cids) > 1)
    rel_lines.extend(["", "Disagreements between dynamical test clusters and spine chapters:"])
    if cross_chapter_clusters:
        for cid, c, secs in cross_chapter_clusters[:15]:
            rel_lines.append(f"- Cross-chapter cluster {cid} ({len(c)} modules) spans {len(secs)} spine sections: {', '.join(secs[:8])}")
    else:
        rel_lines.append("- None: every multi-module test cluster maps to at most one mapped spine section.")
    if split_sections:
        for sec, cids in split_sections[:15]:
            rel_lines.append(f"- Split spine section `{sec}` appears in {len(cids)} separate clusters: {cids[:8]}")

    rel_lines.extend([
        "",
        "## 4. Hidden Couplings (Response Outside `used_by`)",
        "",
    ])
    if hidden_couplings:
        for h in hidden_couplings:
            mods = ", ".join(m.removeprefix("physics.tests.") for m in h["outside_used_by"][:8])
            more = f" (+{len(h['outside_used_by']) - 8} more)" if len(h["outside_used_by"]) > 8 else ""
            out_all = f" [outside ALL static reach: {', '.join(h['outside_all_static'])}]" if h["outside_all_static"] else ""
            rel_lines.append(f"- `{h['setting']}` ({h['kind']}): {len(h['outside_used_by'])} modules outside `used_by`: {mods}{more}{out_all}")
    else:
        rel_lines.append("None detected inside the union-fuzzed set (every union-run response fell inside `used_by`).")

    probe_rows = data.get("hidden_probe", [])
    filtered_probe_hits = 0
    if probe_rows:
        rel_lines.extend(["", f"Dynamic out-of-union probe (`--probe-hidden` on fast <= 1.5s modules for 10 core settings; filtered at |Delta| >= {DELTA_MIN}):", ""])
        for pr in probe_rows:
            raw_hits = pr.get("hits", [])
            sig_hits = [
                h for h in raw_hits
                if h.get("red") or h.get("reached") or any(abs(v) >= DELTA_MIN for v in h.get("deltas", {}).values())
            ]
            filtered_probe_hits += len(sig_hits)
            hit_str = "; ".join(f"{h['module']} (red={len(h['red'])}, reached={len(h['reached'])}, deltas={len(h['deltas'])})" for h in sig_hits[:6])
            sub_note = f" ({len(raw_hits)} ULP-only < {DELTA_MIN})" if raw_hits and not sig_hits else ""
            rel_lines.append(
                f"- `{pr['setting']}={pr['alt_str']}`: probed {pr['n_probed']} out-of-union modules -> "
                f"{len(sig_hits)} hits{sub_note}" + (f" [{hit_str}]" if sig_hits else "")
            )

    rel_lines.extend([
        "",
        "## 5. Slack (Static Reach Without Any Dynamic Response)",
        "",
    ])
    for sl in slack:
        rel_lines.append(f"- `{sl['setting']}` ({sl['kind']}): {sl['n_static_mods']} statically reachable modules, 0 mark/assertion shifts")

    rel_lines.extend([
        "",
        "## 6. Rank and Singular Values of Delta (asinh-scaled settings x assertions)",
        "",
        f"- Active settings with numeric Delta: {rank_info['n_settings']}",
        f"- Moved assertion sites: {rank_info['n_assertions']}",
        f"- Numerical rank: {rank_info.get('numerical_rank', 0)} (99% energy rank: {rank_info.get('rank_99', 0)}, 95% energy rank: {rank_info.get('rank_95', 0)})",
        f"- Top singular values: {rank_info.get('singular_values', [])}",
    ])
    if rank_info.get("collinear_pairs"):
        rel_lines.append("- Near-collinear pairs (|cos| > 0.98):")
        for s1, s2, cos in rank_info["collinear_pairs"]:
            rel_lines.append(f"  - `{s1}` ~ `{s2}` (cos = {cos})")

    rel_lines.extend([
        "",
        "## 7. Epistatic Pairs eps(s, s') = Delta(s, s') - Delta(s) - Delta(s')",
        "",
        f"- Noise filter: `|Delta| >= {DELTA_MIN}`, `|eps| >= {EPS_MIN}` (raw sub-threshold pairs `<= 0.003` are `eigsh` ULP noise)",
        f"- Pairs tested: {len(data.get('pairs', []))} ({len(epistatic_pairs)} epistatic, {len(additive_pairs)} additive)",
    ])
    for ep in epistatic_pairs[:30]:
        mi = f"; marks: {', '.join(ep['mark_interactions'][:4])}" if ep["mark_interactions"] else ""
        rel_lines.append(f"- `{ep['s1']}={ep['a1']}` x `{ep['s2']}={ep['a2']}`: max|eps|={ep['max_abs_epistasis']}, nonzero={ep['n_nonzero_eps']}{mi}")
    rel_path.write_text("\n".join(rel_lines) + "\n", encoding="utf-8")

    return {
        "load_bearing": len(load_bearing),
        "labels": len(labels),
        "candidates": len(candidates),
        "overlaps_gt_05": len(overlaps),
        "hidden_couplings": len(hidden_couplings),
        "hidden_probe_hits": filtered_probe_hits,
        "slack": len(slack),
        "rank": rank_info,
        "epistatic_pairs": len(epistatic_pairs),
    }


# --------------------------------------------------------------------------- orchestrator

def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Informed fuzzing of physics.config ledger.")
    ap.add_argument("--worker", help="Internal: run one test module under the AST assertion hook.")
    ap.add_argument("--no-hook", action="store_true", help="Worker option: disable AST assertion rewriting.")
    ap.add_argument("--workers", type=int, default=8, help="Parallel subprocess workers (default 8).")
    ap.add_argument("--timeout", type=int, default=180, help="Per-module subprocess timeout seconds (default 180).")
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT, help="Output JSON path.")
    ap.add_argument("--only", help="Comma-separated setting names to run (default: all fuzzable).")
    ap.add_argument("--baseline-only", action="store_true", help="Run baseline + print cost estimate, then exit.")
    ap.add_argument("--pairs", action="store_true", help="Run overlapping pair epistasis after singles.")
    ap.add_argument("--max-pairs", type=int, default=80, help="Maximum overlapping pairs to test (default 80).")
    ap.add_argument("--probe-hidden", action="store_true", help="Probe fast (<=1.5s) out-of-union modules for 10 core settings.")
    ap.add_argument("--analyze-only", action="store_true", help="Recompute reports from existing JSON.")
    args = ap.parse_args(argv)

    if args.worker:
        return run_worker(args.worker, no_hook=args.no_hook)

    if str(SRC_PYTHON) not in sys.path:
        sys.path.insert(0, str(SRC_PYTHON))
    from physics import config

    if args.analyze_only:
        data = json.loads(args.out.read_text(encoding="utf-8"))
        summary = analyze_and_write_reports(data, args.out.with_suffix(".md"), args.out.parent / "relations.md")
        print("Analysis complete:", summary, flush=True)
        return 0

    t_start = time.perf_counter()
    reach, all_mods, excluded = compute_static_reach()

    # Load or initialize resumable state
    if args.out.is_file():
        data = json.loads(args.out.read_text(encoding="utf-8"))
    else:
        data = {
            "version": 1,
            "excluded_modules": excluded,
            "settings": [],
            "baseline": {},
            "singles": [],
            "pairs": [],
        }

    settings_meta: list[dict[str, Any]] = []
    for s in config.DEFAULTS.values():
        if s.kind not in FUZZABLE_KINDS:
            continue
        settings_meta.append({
            "setting": s.name,
            "kind": s.kind,
            "default_str": config.format_setting_value(s.value),
            "used_by": list(s.used_by),
            "alternatives": [config.format_setting_value(a) for a in s.alternatives],
            "reach": reach[s.name],
        })
    data["excluded_modules"] = excluded
    data["excluded_timeout_modules"] = sorted(BASELINE_TIMEOUT_EXCLUDES)
    data["static_graph_mode"] = "refined_top_level_library_all_test_ast"
    data["settings"] = settings_meta

    # 1. Baseline
    baseline: dict[str, Any] = data.get("baseline", {})
    all_mods_set = set(all_mods)
    missing_base = [m for m in all_mods if m not in baseline]
    if missing_base:
        print(f"Running baseline on {len(missing_base)} modules with {args.workers} workers...", flush=True)
        with ThreadPoolExecutor(max_workers=args.workers) as pool:
            futs = {pool.submit(run_module_subprocess, m, None, args.timeout): m for m in missing_base}
            done = 0
            for fut in as_completed(futs):
                res = fut.result()
                m = res["module"]
                baseline[m] = res
                done += 1
                if res.get("rc", 0) != 0 or done % 40 == 0 or done == len(missing_base):
                    n_fail = sum(1 for v in res.get("marks", {}).values() if v in ("FAIL", "TIMEOUT"))
                    print(f"  [base {done}/{len(missing_base)}] {m} ({res['elapsed']:.2f}s, asserts={len(res.get('assertions', {}))}, fails={n_fail})", flush=True)
        data["baseline"] = baseline
        _atomic_write_json(args.out, data)

    # Check baseline health + cost estimate
    base_fails = [m for m, r in baseline.items() if any(v in ("FAIL", "TIMEOUT") for v in r.get("marks", {}).values())]
    mod_times = {m: float(baseline[m].get("elapsed", 1.0)) for m in baseline}
    only_filter = {x.strip() for x in args.only.split(",")} if args.only else None

    target_pairs: list[tuple[Any, Any]] = []
    est_cpu = 0.0
    est_jobs = 0
    for s in config.DEFAULTS.values():
        if s.kind not in FUZZABLE_KINDS:
            continue
        if only_filter and s.name not in only_filter:
            continue
        mods = reach[s.name]["union"]
        per_alt_cpu = sum(mod_times.get(m, 1.0) for m in mods)
        for alt in s.alternatives:
            target_pairs.append((s, alt))
            est_cpu += per_alt_cpu
            est_jobs += len(mods)

    est_wall = est_cpu / max(1, args.workers)
    print(
        f"Cost estimate: {len({s.name for s, _ in target_pairs})} settings, {len(target_pairs)} (setting, alt) pairs, "
        f"{est_jobs} jobs, ~{est_cpu:.0f} CPU-s (~{est_wall / 60:.1f} min wall at {args.workers} workers); "
        f"baseline modules={len(baseline)}, baseline_fail_modules={len(base_fails)} {base_fails[:5]}",
        flush=True,
    )
    if args.baseline_only:
        return 0

    # 2. Single-setting sweep (resumable)
    done_keys = {(r["setting"], r["alt_str"]) for r in data.get("singles", [])}
    singles: list[dict[str, Any]] = data.get("singles", [])
    total = len(target_pairs)
    for idx, (s, alt) in enumerate(target_pairs, 1):
        alt_str = config.format_setting_value(alt)
        if (s.name, alt_str) in done_keys:
            continue
        mods = reach[s.name]["union"]
        pset = f"{s.name}={alt_str}"
        t_pair = time.perf_counter()
        red_all: list[str] = []
        reached_all: list[str] = []
        other_all: list[str] = []
        deltas_all: dict[str, float] = {}
        per_mod: dict[str, Any] = {}
        if mods:
            with ThreadPoolExecutor(max_workers=args.workers) as pool:
                futs = {pool.submit(run_module_subprocess, m, pset, args.timeout): m for m in mods}
                for fut in as_completed(futs):
                    res = fut.result()
                    m = res["module"]
                    cmp_res = _compare_module(baseline[m], res, m)
                    red_all.extend(cmp_res["red"])
                    reached_all.extend(cmp_res["reached"])
                    other_all.extend(cmp_res["other_marks"])
                    deltas_all.update(cmp_res["deltas"])
                    per_mod[m] = {"elapsed": cmp_res["elapsed"], "n_red": len(cmp_res["red"]),
                                  "n_reached": len(cmp_res["reached"]), "n_deltas": len(cmp_res["deltas"])}
        dt = time.perf_counter() - t_pair
        row = {
            "setting": s.name,
            "kind": s.kind,
            "alt": alt if isinstance(alt, (bool, int, float, str)) else alt_str,
            "alt_str": alt_str,
            "elapsed": round(dt, 3),
            "n_modules": len(mods),
            "red": sorted(red_all),
            "reached": sorted(reached_all),
            "other_marks": sorted(other_all),
            "deltas": deltas_all,
            "per_module": per_mod,
        }
        singles.append(row)
        data["singles"] = singles
        _atomic_write_json(args.out, data)
        print(
            f"[{idx}/{total}] {s.name}={alt_str[:40]} -> red={len(red_all)} reached={len(reached_all)} "
            f"moved_asserts={len(deltas_all)} ({dt:.1f}s)",
            flush=True,
        )

    # 2b. Out-of-union dynamic hidden-coupling probe on fast modules for 10 core settings
    if args.probe_hidden:
        fast_mods = sorted(
            m for m, b in baseline.items()
            if float(b.get("elapsed", 999.0)) <= 1.5
            and not any(v in ("FAIL", "TIMEOUT") for v in b.get("marks", {}).values())
        )
        done_probe = {r["setting"] for r in data.get("hidden_probe", [])}
        probe_list: list[dict[str, Any]] = data.get("hidden_probe", [])
        for s_name in CORE_PROBE_SETTINGS:
            if only_filter and s_name not in only_filter:
                continue
            if s_name in done_probe or s_name not in config.DEFAULTS:
                continue
            s_obj = config.DEFAULTS[s_name]
            if not getattr(s_obj, "alternatives", ()):
                continue
            alt = s_obj.alternatives[0]
            alt_str = config.format_setting_value(alt)
            in_union = set(reach[s_name]["union"])
            outside = [m for m in fast_mods if m not in in_union]
            pset = f"{s_name}={alt_str}"
            t_pr = time.perf_counter()
            hits: list[dict[str, Any]] = []
            if outside:
                with ThreadPoolExecutor(max_workers=args.workers) as pool:
                    futs = {pool.submit(run_module_subprocess, m, pset, args.timeout): m for m in outside}
                    for fut in as_completed(futs):
                        res = fut.result()
                        m = res["module"]
                        cmp_res = _compare_module(baseline[m], res, m)
                        if cmp_res["red"] or cmp_res["reached"] or cmp_res["deltas"]:
                            hits.append({
                                "module": m,
                                "red": cmp_res["red"],
                                "reached": cmp_res["reached"],
                                "deltas": cmp_res["deltas"],
                            })
            hits.sort(key=lambda h: h["module"])
            probe_list.append({
                "setting": s_name,
                "alt_str": alt_str,
                "n_probed": len(outside),
                "elapsed": round(time.perf_counter() - t_pr, 3),
                "hits": hits,
            })
            data["hidden_probe"] = probe_list
            _atomic_write_json(args.out, data)
            print(f"[probe] {s_name}={alt_str[:30]} over {len(outside)} out-of-union fast mods -> {len(hits)} hits", flush=True)

    # 3. Informed pairs (epistasis)
    if args.pairs:
        by_set_best: dict[str, dict[str, Any]] = {}
        for r in singles:
            cur = by_set_best.get(r["setting"])
            score = (len(r["red"]) + len(r["reached"]), len(r["deltas"]))
            if cur is None or score > (len(cur["red"]) + len(cur["reached"]), len(cur["deltas"])):
                by_set_best[r["setting"]] = r
        active = [s for s, r in by_set_best.items() if r["red"] or r["reached"] or r["deltas"]]
        F_map = {
            s: ({x.split(" (")[0] for x in by_set_best[s]["red"]}
                | set(by_set_best[s]["reached"])
                | set(by_set_best[s]["deltas"].keys()))
            for s in active
        }
        cand_pairs: list[tuple[float, str, str, list[str]]] = []
        for i, s1 in enumerate(active):
            for s2 in active[i + 1:]:
                inter = F_map[s1] & F_map[s2]
                if not inter:
                    continue
                j = len(inter) / len(F_map[s1] | F_map[s2])
                overlap_mods = sorted({x.split("::")[0] for x in inter})
                cand_pairs.append((j, s1, s2, overlap_mods))
        cand_pairs.sort(key=lambda x: (-x[0], -len(x[3]), x[1], x[2]))
        cand_pairs = cand_pairs[:args.max_pairs]

        done_pairs = {(p["s1"], p["a1_str"], p["s2"], p["a2_str"]) for p in data.get("pairs", [])}
        pairs_list: list[dict[str, Any]] = data.get("pairs", [])
        print(f"Running {len(cand_pairs)} overlapping pairs for epistasis...", flush=True)
        for pidx, (j_score, s1, s2, mods) in enumerate(cand_pairs, 1):
            r1, r2 = by_set_best[s1], by_set_best[s2]
            a1_str, a2_str = r1["alt_str"], r2["alt_str"]
            if (s1, a1_str, s2, a2_str) in done_pairs:
                continue
            pset = f"{s1}={a1_str};{s2}={a2_str}"
            t_p = time.perf_counter()
            d_both: dict[str, float] = {}
            red_both: list[str] = []
            reached_both: list[str] = []
            with ThreadPoolExecutor(max_workers=args.workers) as pool:
                futs = {pool.submit(run_module_subprocess, m, pset, args.timeout): m for m in mods}
                for fut in as_completed(futs):
                    res = fut.result()
                    m = res["module"]
                    cmp_res = _compare_module(baseline[m], res, m)
                    d_both.update(cmp_res["deltas"])
                    red_both.extend(cmp_res["red"])
                    reached_both.extend(cmp_res["reached"])
            d1 = r1["deltas"]
            d2 = r2["deltas"]
            all_k = set(d_both) | (set(d1) & {k for k in d1 if k.split("::")[0] in mods}) | (set(d2) & {k for k in d2 if k.split("::")[0] in mods})
            eps_map: dict[str, float] = {}
            for k in all_k:
                e_val = d_both.get(k, 0.0) - d1.get(k, 0.0) - d2.get(k, 0.0)
                if abs(e_val) > 1e-4:
                    eps_map[k] = round(e_val, 6)
            # Mark-level interactions (e.g. red alone -> green together, or reached only together)
            m1_red = {x.split(" (")[0] for x in r1["red"] if x.split("::")[0] in mods}
            m2_red = {x.split(" (")[0] for x in r2["red"] if x.split("::")[0] in mods}
            mb_red = {x.split(" (")[0] for x in red_both}
            m1_rch, m2_rch, mb_rch = set(r1["reached"]), set(r2["reached"]), set(reached_both)
            mark_inter: list[str] = []
            for t in sorted((m1_red | m2_red) - mb_red):
                mark_inter.append(f"rescued: {t}")
            for t in sorted(mb_red - (m1_red | m2_red)):
                mark_inter.append(f"synergy_red: {t}")
            for t in sorted(mb_rch - (m1_rch | m2_rch)):
                mark_inter.append(f"synergy_reached: {t}")
            max_eps = max((abs(v) for v in eps_map.values()), default=0.0)
            pairs_list.append({
                "s1": s1, "a1_str": a1_str, "s2": s2, "a2_str": a2_str,
                "jaccard_single": round(j_score, 4),
                "n_modules": len(mods),
                "elapsed": round(time.perf_counter() - t_p, 3),
                "max_abs_epistasis": max_eps,
                "n_nonzero_eps": len(eps_map),
                "top_epistasis": dict(sorted(eps_map.items(), key=lambda kv: -abs(kv[1]))[:20]),
                "mark_interactions": mark_inter,
            })
            data["pairs"] = pairs_list
            _atomic_write_json(args.out, data)
            print(f"[pair {pidx}/{len(cand_pairs)}] {s1} x {s2} -> max|eps|={max_eps:.3g} ({len(eps_map)} nonzero, {len(mark_inter)} mark_inter)", flush=True)

    summary = analyze_and_write_reports(data, args.out.with_suffix(".md"), args.out.parent / "relations.md")
    print(f"Done in {time.perf_counter() - t_start:.1f}s: {summary}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
