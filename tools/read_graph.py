#!/usr/bin/env python3
"""Traced read graph of physics.config settings across reachable level-1 test modules (run 2795).

Instruments `physics.config.get`, `physics.config.setting`, `physics.config.SETTINGS`, `physics.config.DEFAULTS`,
`physics.cache.disk_cache`, `functools.lru_cache`, `functools.cache`, and `builtins.__import__` so one pass over
all reachable non-LEVEL=2 test modules records, per test function and per physics.* module, every setting read
(directly or through cached/imported calls).

Usage:
    PYTHONPATH=src/python .venv/bin/python tools/read_graph.py --workers 8
    PYTHONPATH=src/python .venv/bin/python tools/read_graph.py --worker physics.tests.observer.particles.test_koide_table
    PYTHONPATH=src/python .venv/bin/python tools/read_graph.py --analyze-only
"""
from __future__ import annotations

import argparse
import ast
import builtins
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
import contextlib
import functools
import importlib
import importlib.util
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import threading
import time
from typing import Any, Callable

ROOT = Path(__file__).resolve().parents[1]
SRC_PYTHON = ROOT / "src" / "python"
PKG_DIR = SRC_PYTHON / "physics"
TOOLS_DIR = ROOT / "tools"
DEFAULT_OUT = ROOT / "sims" / "run2795" / "read_graph.json"
DEFAULT_MD = ROOT / "sims" / "run2795" / "read_graph.md"
RUN2785_JSON = ROOT / "sims" / "run2785" / "ledger_fuzz.json"

EXCLUDED_SELF_TESTS: set[str] = {
    "physics.tests.test_ledger_fuzz",
    "physics.tests.test_ledger_fuzz_pins",
    "physics.tests.test_se_read_graph",
    "physics.tests.test_se_mutation",
    "physics.tests.test_se_coupling",
    "physics.tests.test_se_dsm",
    "physics.tests.test_se_impact",
    "physics.tests.test_se_temporal",
    "physics.tests.test_se_covering_array",
    "physics.tests.test_se_rescue_relations",
    "physics.tests.test_run_all",
}
BASELINE_TIMEOUT_EXCLUDES: set[str] = {
    "physics.tests.observer.atoms.test_nist_pins",
    "physics.tests.observer.atoms.test_many_electron",
    "physics.tests.observer.atoms.field.test_field",
}


# --------------------------------------------------------------------------- discovery helpers

def _load_fuzz_ledger() -> Any:
    spec = importlib.util.spec_from_file_location("tools_fuzz_ledger_rg", TOOLS_DIR / "fuzz_ledger.py")
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _load_touched_tests() -> Any:
    spec = importlib.util.spec_from_file_location("tools_touched_tests_rg", TOOLS_DIR / "touched_tests.py")
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def reachable_test_modules() -> list[str]:
    """Return every test_* module under src/python/physics/tests excluding LEVEL>=2, self-tests, and timeouts."""
    tt = _load_touched_tests()
    fl = _load_fuzz_ledger()
    excluded = set(fl.level2_test_modules()) | EXCLUDED_SELF_TESTS | BASELINE_TIMEOUT_EXCLUDES
    mods: list[str] = []
    for p in sorted((PKG_DIR / "tests").rglob("test_*.py")):
        if "__pycache__" in p.parts:
            continue
        mod = tt._path_to_module(p.relative_to(PKG_DIR))
        if mod not in excluded:
            mods.append(mod)
    return sorted(mods)


# --------------------------------------------------------------------------- in-process tracer

class _CaptureFrame:
    """Mutable record for one active capture scope (test function, cache miss, or module import)."""

    def __init__(self, name: str) -> None:
        self.name = name
        self.reads: set[str] = set()
        self.dict_reads: set[str] = set()
        self.bulk_scan: bool = False


class _TrackedSettingsDict(dict):  # type: ignore[type-arg]
    """Dictionary proxy installed at config.SETTINGS / config.DEFAULTS to catch direct dict reads & bulk scans."""

    def __init__(self, initial: dict[Any, Any], tracer: "_ReadTracer") -> None:
        super().__init__(initial)
        self._tracer = tracer

    def __getitem__(self, key: Any) -> Any:
        self._tracer._record_dict_read(key)
        return super().__getitem__(key)

    def get(self, key: Any, default: Any = None) -> Any:
        self._tracer._record_dict_read(key)
        return super().get(key, default)

    def __contains__(self, key: object) -> bool:
        if isinstance(key, str):
            self._tracer._record_dict_read(key)
        return super().__contains__(key)

    def __iter__(self) -> Any:
        self._tracer._mark_bulk_scan()
        return super().__iter__()

    def keys(self) -> Any:
        self._tracer._mark_bulk_scan()
        return super().keys()

    def values(self) -> Any:
        self._tracer._mark_bulk_scan()
        return super().values()

    def items(self) -> Any:
        self._tracer._mark_bulk_scan()
        return super().items()


def _safe_call_key(args: tuple[Any, ...], kwargs: dict[str, Any]) -> Any:
    try:
        key = (args, tuple(sorted(kwargs.items())))
        hash(key)
        return key
    except TypeError:
        return (repr(args), repr(sorted(kwargs.items())))


class _ReadTracer:
    """Instruments config.get/setting/SETTINGS/DEFAULTS, disk_cache, lru_cache, cache, and __import__."""

    def __init__(self) -> None:
        if str(SRC_PYTHON) not in sys.path:
            sys.path.insert(0, str(SRC_PYTHON))
        import physics.cache as pcache
        import physics.config as pconfig

        self._config = pconfig
        self._cache = pcache
        self._local = threading.local()
        self._lock = threading.RLock()
        self._installed = False

        self.caller_reads: dict[str, set[str]] = defaultdict(set)
        self._mod_import_reads: dict[str, set[str]] = {}
        self._root_frame = _CaptureFrame("<root>")

        # Saved originals for clean uninstall
        self._orig_get: Any = None
        self._orig_setting: Any = None
        self._orig_set: Any = None
        self._orig_settings_dict: Any = None
        self._orig_defaults_dict: Any = None
        self._orig_is_default_state: Any = None
        self._orig_disk_cache: Any = None
        self._orig_lru_cache: Any = None
        self._orig_cache: Any = None
        self._orig_import: Any = None
        self._orig_import_module: Any = None

    def _stack(self) -> list[_CaptureFrame]:
        st = getattr(self._local, "stack", None)
        if st is None:
            st = [self._root_frame]
            self._local.stack = st
        return st  # type: ignore[no-any-return]

    def _paused(self) -> bool:
        return getattr(self._local, "pause_depth", 0) > 0

    @contextlib.contextmanager
    def _pause(self) -> Any:
        self._local.pause_depth = getattr(self._local, "pause_depth", 0) + 1
        try:
            yield
        finally:
            self._local.pause_depth -= 1

    def _canon(self, name: str) -> str:
        try:
            return str(self._config._canonical_name(name))
        except Exception:
            return str(name)

    def _calling_physics_module(self) -> str | None:
        try:
            frame = sys._getframe(2)
        except ValueError:
            return None
        while frame is not None:
            mod_name = frame.f_globals.get("__name__", "")
            if (
                isinstance(mod_name, str)
                and mod_name.startswith("physics.")
                and mod_name not in ("physics.config", "physics.cache")
                and not mod_name.startswith("physics.tests")
            ):
                return mod_name
            frame = frame.f_back  # type: ignore[assignment]
        return None

    def _record_read(self, name: str, via_dict: bool = False) -> None:
        if not self._installed or self._paused():
            return
        canon = self._canon(name)
        if canon not in self._orig_defaults_dict:
            return
        frame = self._stack()[-1]
        frame.reads.add(canon)
        if via_dict:
            frame.dict_reads.add(canon)
        caller = self._calling_physics_module()
        if caller is not None:
            with self._lock:
                self.caller_reads[caller].add(canon)

    def _record_dict_read(self, key: Any) -> None:
        if isinstance(key, str):
            self._record_read(key, via_dict=True)

    def _mark_bulk_scan(self) -> None:
        if not self._installed or self._paused():
            return
        self._stack()[-1].bulk_scan = True

    @contextlib.contextmanager
    def capture(self, name: str) -> Any:
        frame = _CaptureFrame(name)
        st = self._stack()
        st.append(frame)
        try:
            yield frame
        finally:
            st.pop()
            parent = st[-1]
            parent.reads.update(frame.reads)
            parent.dict_reads.update(frame.dict_reads)
            if frame.bulk_scan:
                parent.bulk_scan = True

    def _wrap_cached_decorator(self, orig_deco: Any, is_disk: bool) -> Any:
        tracer = self

        def decorate_fn(fn: Callable[..., Any], inner_maker: Callable[[Callable[..., Any]], Any]) -> Any:
            cache_reads: dict[Any, frozenset[str]] = {}
            miss_active = threading.local()

            @functools.wraps(fn)
            def inner_fn(*args: Any, **kwargs: Any) -> Any:
                miss_active.flag = True
                key = _safe_call_key(args, kwargs)
                frame = _CaptureFrame(f"cache:{fn.__qualname__}")
                st = tracer._stack()
                st.append(frame)
                try:
                    return fn(*args, **kwargs)
                finally:
                    st.pop()
                    frozen = frozenset(frame.reads)
                    with tracer._lock:
                        cache_reads[key] = frozen
                    st[-1].reads.update(frozen)
                    st[-1].dict_reads.update(frame.dict_reads)

            cached_wrapper = inner_maker(inner_fn)
            orig_clear = getattr(cached_wrapper, "cache_clear", None)

            @functools.wraps(fn)
            def outer_wrapper(*args: Any, **kwargs: Any) -> Any:
                miss_active.flag = False
                res = cached_wrapper(*args, **kwargs)
                if not getattr(miss_active, "flag", False):
                    key = _safe_call_key(args, kwargs)
                    with tracer._lock:
                        recorded = cache_reads.get(key)
                    if recorded:
                        tracer._stack()[-1].reads.update(recorded)
                return res

            def wrapped_clear() -> None:
                with tracer._lock:
                    cache_reads.clear()
                if callable(orig_clear):
                    orig_clear()

            if callable(orig_clear):
                outer_wrapper.cache_clear = wrapped_clear  # type: ignore[attr-defined]
            if hasattr(cached_wrapper, "cache_info"):
                outer_wrapper.cache_info = cached_wrapper.cache_info  # type: ignore[attr-defined]
            if is_disk or getattr(cached_wrapper, "__disk_cache__", False):
                outer_wrapper.__disk_cache__ = True  # type: ignore[attr-defined]
            outer_wrapper.__wrapped__ = fn  # type: ignore[attr-defined]
            return outer_wrapper

        if is_disk:
            def wrapped_disk_cache(fn: Callable[..., Any] | None = None, *,
                                   maxsize: int | None = None, pure_args: bool = False) -> Any:
                if fn is None:
                    return lambda f: decorate_fn(
                        f, lambda g: orig_deco(g, maxsize=maxsize, pure_args=pure_args)
                    )
                return decorate_fn(fn, lambda g: orig_deco(g, maxsize=maxsize, pure_args=pure_args))

            return wrapped_disk_cache

        def wrapped_lru(maxsize: Any = 128, typed: bool = False) -> Any:
            if callable(maxsize):
                fn = maxsize
                return decorate_fn(fn, lambda g: orig_deco(maxsize=128, typed=typed)(g))
            return lambda fn: decorate_fn(fn, lambda g: orig_deco(maxsize=maxsize, typed=typed)(g))

        return wrapped_lru

    def install(self) -> None:
        if self._installed:
            return
        tracer = self
        cfg = self._config
        pc = self._cache

        self._orig_get = cfg.get
        self._orig_setting = cfg.setting
        self._orig_set = cfg.set
        self._orig_settings_dict = cfg.SETTINGS
        self._orig_defaults_dict = cfg.DEFAULTS
        self._orig_is_default_state = pc._is_default_state
        self._orig_disk_cache = pc.disk_cache
        self._orig_lru_cache = functools.lru_cache
        self._orig_cache = functools.cache
        self._orig_import = builtins.__import__
        self._orig_import_module = importlib.import_module

        @functools.wraps(self._orig_setting)
        def tracked_setting(name: str) -> Any:
            tracer._record_read(name)
            with tracer._pause():
                return tracer._orig_setting(name)

        @functools.wraps(self._orig_get)
        def tracked_get(name: str) -> Any:
            tracer._record_read(name)
            with tracer._pause():
                val = tracer._orig_setting(name).value
                if isinstance(val, cfg.OfTurn):
                    tracer._record_read_force("turn")
                    return val.at(tracer._orig_setting("turn").value)
                return val

        @functools.wraps(self._orig_set)
        def tracked_set(name: str, value: Any) -> Any:
            tracer._record_read(name)
            with tracer._pause():
                return tracer._orig_set(name, value)

        @functools.wraps(self._orig_is_default_state)
        def tracked_is_default_state() -> bool:
            with tracer._pause():
                return bool(tracer._orig_is_default_state())

        def tracked_import(name: str, globals: Any = None, locals: Any = None,
                           fromlist: Any = (), level: int = 0) -> Any:
            pkg_hint = globals.get("__package__", "") if isinstance(globals, dict) else ""
            is_phys = name.startswith("physics") or (
                level > 0 and isinstance(pkg_hint, str) and pkg_hint.startswith("physics")
            )
            if not is_phys:
                return tracer._orig_import(name, globals, locals, fromlist, level)

            if level > 0 and isinstance(pkg_hint, str) and pkg_hint:
                parts = pkg_hint.split(".")
                up = level - 1
                base = ".".join(parts[: len(parts) - up] if up else parts)
                full = f"{base}.{name}" if name else base
            else:
                full = name

            targets = [full]
            if fromlist:
                for sub in fromlist:
                    if isinstance(sub, str) and sub != "*":
                        targets.append(f"{full}.{sub}")

            full_mod = sys.modules.get(full)
            has_unloaded = (full_mod is None) or (
                bool(fromlist)
                and hasattr(full_mod, "__path__")
                and any(
                    isinstance(sub, str) and sub != "*"
                    and f"{full}.{sub}" not in sys.modules
                    and not hasattr(full_mod, sub)
                    for sub in fromlist
                )
            )
            if not has_unloaded:
                mod = tracer._orig_import(name, globals, locals, fromlist, level)
                for t in targets:
                    with tracer._lock:
                        cached_reads = tracer._mod_import_reads.get(t)
                    if cached_reads:
                        tracer._stack()[-1].reads.update(cached_reads)
                return mod

            unloaded_targets = [t for t in targets if t not in sys.modules]
            frame = _CaptureFrame(f"import:{full}")
            st = tracer._stack()
            st.append(frame)
            try:
                mod = tracer._orig_import(name, globals, locals, fromlist, level)
            finally:
                st.pop()
                with tracer._lock:
                    for t in unloaded_targets:
                        if t in sys.modules:
                            prev = tracer._mod_import_reads.get(t, set())
                            prev.update(frame.reads)
                            tracer._mod_import_reads[t] = prev
                st[-1].reads.update(frame.reads)
                st[-1].dict_reads.update(frame.dict_reads)
            return mod

        @functools.wraps(self._orig_import_module)
        def tracked_import_module(name: str, package: str | None = None) -> Any:
            full = importlib.util.resolve_name(name, package) if name.startswith(".") and package else name
            if not full.startswith("physics"):
                return tracer._orig_import_module(name, package)
            if full in sys.modules:
                mod = tracer._orig_import_module(name, package)
                with tracer._lock:
                    cached_reads = tracer._mod_import_reads.get(full)
                if cached_reads:
                    tracer._stack()[-1].reads.update(cached_reads)
                return mod
            frame = _CaptureFrame(f"import_module:{full}")
            st = tracer._stack()
            st.append(frame)
            try:
                mod = tracer._orig_import_module(name, package)
            finally:
                st.pop()
                with tracer._lock:
                    prev = tracer._mod_import_reads.get(full, set())
                    prev.update(frame.reads)
                    tracer._mod_import_reads[full] = prev
                st[-1].reads.update(frame.reads)
                st[-1].dict_reads.update(frame.dict_reads)
            return mod

        cfg.setting = tracked_setting
        cfg.get = tracked_get
        cfg.set = tracked_set
        cfg.SETTINGS = _TrackedSettingsDict(self._orig_settings_dict, self)
        cfg.DEFAULTS = _TrackedSettingsDict(self._orig_defaults_dict, self)
        pc._is_default_state = tracked_is_default_state
        pc.disk_cache = self._wrap_cached_decorator(self._orig_disk_cache, is_disk=True)
        functools.lru_cache = self._wrap_cached_decorator(self._orig_lru_cache, is_disk=False)  # type: ignore[assignment]
        functools.cache = lambda user_function: functools.lru_cache(maxsize=None)(user_function)  # type: ignore[assignment]
        builtins.__import__ = tracked_import  # type: ignore[assignment]
        importlib.import_module = tracked_import_module  # type: ignore[assignment]
        self._installed = True

    def _record_read_force(self, name: str) -> None:
        """Record a read even while inside tracked_get's inner pause block (for OfTurn -> turn)."""
        canon = self._canon(name)
        if canon in self._orig_defaults_dict:
            self._stack()[-1].reads.add(canon)
            caller = self._calling_physics_module()
            if caller is not None:
                with self._lock:
                    self.caller_reads[caller].add(canon)

    def uninstall(self) -> None:
        if not self._installed:
            return
        cfg = self._config
        pc = self._cache
        cfg.get = self._orig_get
        cfg.setting = self._orig_setting
        cfg.set = self._orig_set
        cfg.SETTINGS = self._orig_settings_dict
        cfg.DEFAULTS = self._orig_defaults_dict
        pc._is_default_state = self._orig_is_default_state
        pc.disk_cache = self._orig_disk_cache
        functools.lru_cache = self._orig_lru_cache
        functools.cache = self._orig_cache
        builtins.__import__ = self._orig_import
        importlib.import_module = self._orig_import_module
        self._installed = False


def install_tracer() -> _ReadTracer:
    tracer = _ReadTracer()
    tracer.install()
    return tracer


# --------------------------------------------------------------------------- worker execution

def run_worker(module_name: str) -> int:
    t0 = time.perf_counter()
    if str(SRC_PYTHON) not in sys.path:
        sys.path.insert(0, str(SRC_PYTHON))
    tracer = install_tracer()
    fl = _load_fuzz_ledger()

    test_reads: dict[str, list[str]] = {}
    test_dict_reads: dict[str, list[str]] = {}
    test_bulk_scan: dict[str, bool] = {}

    buf = io.StringIO()
    err_msg = ""
    rc = 0
    import_reads: list[str] = []
    import_dict_reads: list[str] = []
    import_bulk = False

    try:
        with contextlib.redirect_stdout(buf), contextlib.redirect_stderr(buf):
            with tracer.capture(f"module:{module_name}") as mod_cap:
                mod = importlib.import_module(module_name)
            import_reads = sorted(mod_cap.reads)
            import_dict_reads = sorted(mod_cap.dict_reads)
            import_bulk = mod_cap.bulk_scan

            # Wrap every test_* callable in mod.__dict__ to trace each test individually
            for attr_name, fn in list(vars(mod).items()):
                if not (attr_name.startswith("test_") and callable(fn)):
                    continue

                def _make_wrapped(tname: str, orig_fn: Callable[..., Any]) -> Callable[..., Any]:
                    @functools.wraps(orig_fn)
                    def _wrapped(*args: Any, **kwargs: Any) -> Any:
                        with tracer.capture(tname) as tcap:
                            try:
                                return orig_fn(*args, **kwargs)
                            finally:
                                test_reads[tname] = sorted(tcap.reads)
                                test_dict_reads[tname] = sorted(tcap.dict_reads)
                                test_bulk_scan[tname] = tcap.bulk_scan

                    if hasattr(orig_fn, "_expected_failure_reason"):
                        _wrapped._expected_failure_reason = orig_fn._expected_failure_reason  # type: ignore[attr-defined]
                    return _wrapped

                setattr(mod, attr_name, _make_wrapped(attr_name, fn))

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
        tracer.uninstall()

    stdout = buf.getvalue()
    marks = fl.parse_marks(stdout)
    if not marks:
        marks = {"<module>": "FAIL" if rc or err_msg else "ok"}

    # Merge import-level reads into each test's total reads (and track direct vs total)
    full_test_reads: dict[str, list[str]] = {}
    all_tests = set(test_reads) | {k for k in marks if k != "<module>"}
    for tname in sorted(all_tests):
        combined = set(import_reads) | set(test_reads.get(tname, ()))
        full_test_reads[tname] = sorted(combined)

    payload = {
        "module": module_name,
        "rc": rc,
        "elapsed": round(time.perf_counter() - t0, 4),
        "marks": marks,
        "import_reads": import_reads,
        "import_dict_reads": import_dict_reads,
        "import_bulk_scan": import_bulk,
        "test_reads": full_test_reads,
        "test_direct_reads": {k: sorted(v) for k, v in sorted(test_reads.items())},
        "test_dict_reads": {k: sorted(set(import_dict_reads) | set(test_dict_reads.get(k, ()))) for k in sorted(all_tests)},
        "test_bulk_scan": {k: (import_bulk or test_bulk_scan.get(k, False)) for k in sorted(all_tests)},
        "caller_reads": {k: sorted(v) for k, v in sorted(tracer.caller_reads.items())},
        "error": err_msg or (stdout[-500:] if rc and not any(v == "FAIL" for v in marks.values()) else ""),
    }
    sys.stdout.write("__READ_GRAPH_JSON__ " + json.dumps(payload, separators=(",", ":")) + "\n")
    sys.stdout.flush()
    return 0


def run_module_subprocess(module_name: str, timeout: int) -> dict[str, Any]:
    env = dict(
        os.environ,
        OMP_NUM_THREADS="1",
        OPENBLAS_NUM_THREADS="1",
        MKL_NUM_THREADS="1",
        VECLIB_MAXIMUM_THREADS="1",
    )
    if module_name != "physics.tests.test_cache":
        env["PHYSICS_NO_DISK_CACHE"] = "1"
    else:
        env.pop("PHYSICS_NO_DISK_CACHE", None)
    env.pop("PHYSICS_SET", None)
    env["PYTHONPATH"] = os.pathsep.join(p for p in (str(SRC_PYTHON), env.get("PYTHONPATH", "")) if p)
    cmd = [sys.executable, str(Path(__file__).resolve()), "--worker", module_name]
    t0 = time.perf_counter()
    try:
        proc = subprocess.run(cmd, env=env, cwd=str(ROOT), capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return {
            "module": module_name,
            "rc": -1,
            "elapsed": round(time.perf_counter() - t0, 4),
            "marks": {"<module>": "TIMEOUT"},
            "import_reads": [],
            "test_reads": {},
            "test_direct_reads": {},
            "test_dict_reads": {},
            "test_bulk_scan": {},
            "caller_reads": {},
            "error": f"TimeoutExpired after {timeout}s",
        }
    for line in reversed(proc.stdout.splitlines()):
        if line.startswith("__READ_GRAPH_JSON__ "):
            try:
                return json.loads(line[len("__READ_GRAPH_JSON__ "):].replace(f"{ROOT}/", ""))   # no path of this machine
            except ValueError as exc:
                return {
                    "module": module_name,
                    "rc": proc.returncode or 1,
                    "elapsed": round(time.perf_counter() - t0, 4),
                    "marks": {"<module>": "FAIL"},
                    "import_reads": [],
                    "test_reads": {},
                    "test_direct_reads": {},
                    "test_dict_reads": {},
                    "test_bulk_scan": {},
                    "caller_reads": {},
                    "error": f"JSON decode error: {exc}",
                }
    return {
        "module": module_name,
        "rc": proc.returncode or 1,
        "elapsed": round(time.perf_counter() - t0, 4),
        "marks": {"<module>": "FAIL"},
        "import_reads": [],
        "test_reads": {},
        "test_direct_reads": {},
        "test_dict_reads": {},
        "test_bulk_scan": {},
        "caller_reads": {},
        "error": (proc.stderr or proc.stdout).replace(f"{ROOT}/", "")[-500:],
    }


# --------------------------------------------------------------------------- aggregation & run2785 comparison

def _current_test_fn_map() -> dict[str, list[str]]:
    """Map bare `test_*` function names to all current `physics.tests.*::test_*` identifiers."""
    tt = _load_touched_tests()
    out: dict[str, list[str]] = defaultdict(list)
    for p in sorted((PKG_DIR / "tests").rglob("test_*.py")):
        if "__pycache__" in p.parts:
            continue
        mod = tt._path_to_module(p.relative_to(PKG_DIR))
        try:
            tree = ast.parse(p.read_text(encoding="utf-8", errors="ignore"))
        except SyntaxError:
            continue
        for node in tree.body:
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) and node.name.startswith("test_"):
                out[node.name].append(f"{mod}::{node.name}")
    return dict(out)


def _atomic_write_json(path: Path, data: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp = tempfile.mkstemp(dir=path.parent, prefix=".tmp_rg_", suffix=".json")
    tmp_path = Path(tmp)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            json.dump(data, fh, indent=1, sort_keys=False)
        os.replace(tmp_path, path)
    except BaseException:
        tmp_path.unlink(missing_ok=True)
        raise


def build_report(raw_modules: dict[str, dict[str, Any]], reachable: list[str], md_path: Path) -> dict[str, Any]:
    if str(SRC_PYTHON) not in sys.path:
        sys.path.insert(0, str(SRC_PYTHON))
    from physics import config

    all_settings = list(config.DEFAULTS.keys())
    fuzzable_kinds = {"put in", "interpretation", "ansatz", "numerics"}
    fuzzable_settings = [k for k, s in config.DEFAULTS.items() if s.kind in fuzzable_kinds]

    test_to_settings: dict[str, list[str]] = {}
    test_module_to_settings: dict[str, list[str]] = {}
    setting_to_tests: dict[str, set[str]] = {k: set() for k in all_settings}
    setting_to_test_modules: dict[str, set[str]] = {k: set() for k in all_settings}
    module_to_settings: dict[str, set[str]] = defaultdict(set)
    setting_to_modules: dict[str, set[str]] = {k: set() for k in all_settings}
    bulk_scan_tests: set[str] = set()
    bulk_scan_modules: set[str] = set()

    for mod_name in sorted(raw_modules):
        rec = raw_modules[mod_name]
        mod_settings: set[str] = set(rec.get("import_reads", []))
        for tname, reads in rec.get("test_reads", {}).items():
            tid = f"{mod_name}::{tname}"
            rset = sorted(set(reads))
            test_to_settings[tid] = rset
            mod_settings.update(rset)
            for s in rset:
                if s in setting_to_tests:
                    setting_to_tests[s].add(tid)
                    setting_to_test_modules[s].add(mod_name)
        if rec.get("import_bulk_scan"):
            bulk_scan_modules.add(mod_name)
        for tname, is_bulk in rec.get("test_bulk_scan", {}).items():
            if is_bulk:
                bulk_scan_tests.add(f"{mod_name}::{tname}")
                bulk_scan_modules.add(mod_name)
        test_module_to_settings[mod_name] = sorted(mod_settings)
        for phys_mod, sset in rec.get("caller_reads", {}).items():
            module_to_settings[phys_mod].update(sset)
            for s in sset:
                if s in setting_to_modules:
                    setting_to_modules[s].add(phys_mod)

    unread_all = sorted(s for s in all_settings if not setting_to_tests[s])
    unread_fuzzable = sorted(s for s in fuzzable_settings if not setting_to_tests[s])
    unread_by_kind: dict[str, list[str]] = defaultdict(list)
    for s in unread_all:
        unread_by_kind[config.DEFAULTS[s].kind].append(s)

    # Physics-only reads (excluding bulk-scan meta-tests and test_cache)
    setting_to_physics_tests: dict[str, list[str]] = {}
    setting_to_physics_test_modules: dict[str, list[str]] = {}
    for s in all_settings:
        ptests = sorted(
            tid for tid in setting_to_tests[s]
            if tid not in bulk_scan_tests
            and tid.partition("::")[0] not in bulk_scan_modules
            and tid.partition("::")[0] != "physics.tests.test_cache"
        )
        setting_to_physics_tests[s] = ptests
        setting_to_physics_test_modules[s] = sorted({t.partition("::")[0] for t in ptests})
    unread_fuzzable_by_physics = sorted(s for s in fuzzable_settings if not setting_to_physics_tests[s])

    # Compare with run 2785 static reach and red sets
    cmp_2785: dict[str, Any] = {}
    if RUN2785_JSON.is_file():
        r2785 = json.loads(RUN2785_JSON.read_text(encoding="utf-8"))
        fn_map = _current_test_fn_map()
        settings_meta_2785 = {row["setting"]: row for row in r2785.get("settings", [])}
        module_split_map: dict[str, list[str]] = {
            "physics.tests.math.e8.test_icosian": [
                "physics.tests.machine.test_icosian_machine",
                "physics.tests.modem.test_icosian_modem",
            ],
            "physics.tests.math.kind.test_particles": [
                "physics.tests.modem.test_particles_modem",
                "physics.tests.observer.particles.test_particles_observer",
            ],
        }

        moved_map: dict[str, list[str]] = {}
        per_setting_cmp: dict[str, dict[str, Any]] = {}
        red_in_traced = 0
        red_in_module_cache = 0
        red_in_bulk = 0
        red_moved_traced = 0
        red_timeout = 0
        red_unexplained: list[dict[str, str]] = []
        total_static_pairs = 0
        total_traced_pairs = 0
        total_used_by_pairs = 0
        traced_outside_static: list[dict[str, Any]] = []

        red_by_setting: dict[str, set[str]] = defaultdict(set)
        red_timeouts_by_setting: dict[str, set[str]] = defaultdict(set)
        for row in r2785.get("singles", []):
            sname = row["setting"]
            for red_str in row.get("red", []):
                tid = red_str.split(" (")[0]
                if "(TIMEOUT)" in red_str:
                    red_timeouts_by_setting[sname].add(tid)
                red_by_setting[sname].add(tid)

        for sname in sorted(fuzzable_settings):
            meta = settings_meta_2785.get(sname, {})
            reach = meta.get("reach", {})
            static_union = set(reach.get("union", []))
            static_ub = set(reach.get("used_by", []))
            traced_mods = setting_to_test_modules.get(sname, set())
            traced_tests = setting_to_tests.get(sname, set())
            traced_non_bulk = {m for m in traced_mods if m not in bulk_scan_modules}

            total_static_pairs += len(static_union)
            total_used_by_pairs += len(static_ub)
            total_traced_pairs += len(traced_mods)

            outside_st = sorted(traced_non_bulk - static_union)
            if outside_st:
                traced_outside_static.append({"setting": sname, "modules": outside_st})

            s_red_traced = 0
            s_red_mod_cache = 0
            s_red_bulk = 0
            s_red_moved = 0
            s_red_timeout = 0
            s_unexplained: list[str] = []
            for raw_tid in sorted(red_by_setting.get(sname, ())):
                mod, _, fn = raw_tid.partition("::")
                fn_clean = fn.rstrip(":")
                tid = f"{mod}::{fn_clean}"
                if tid in traced_tests or (fn_clean == "<module>" and mod in traced_mods):
                    red_in_traced += 1
                    s_red_traced += 1
                elif mod in traced_mods:
                    red_in_module_cache += 1
                    s_red_mod_cache += 1
                elif tid in bulk_scan_tests or mod in bulk_scan_modules or mod == "physics.tests.test_cache":
                    red_in_bulk += 1
                    s_red_bulk += 1
                elif raw_tid in red_timeouts_by_setting.get(sname, ()):
                    red_timeout += 1
                    s_red_timeout += 1
                else:
                    cands = fn_map.get(fn_clean, [])
                    split_mods = module_split_map.get(mod, []) if fn_clean == "<module>" else []
                    if any(c in traced_tests for c in cands):
                        red_moved_traced += 1
                        s_red_moved += 1
                        moved_map[raw_tid] = [c for c in cands if c in traced_tests]
                    elif any(c.partition("::")[0] in traced_mods for c in cands):
                        red_moved_traced += 1
                        s_red_moved += 1
                        moved_map[raw_tid] = [c for c in cands if c.partition("::")[0] in traced_mods]
                    elif any(sm in traced_mods for sm in split_mods):
                        red_moved_traced += 1
                        s_red_moved += 1
                        moved_map[raw_tid] = [sm for sm in split_mods if sm in traced_mods]
                    elif any(c.partition("::")[0] in bulk_scan_modules for c in cands):
                        red_in_bulk += 1
                        s_red_bulk += 1
                        moved_map[raw_tid] = cands
                    else:
                        s_unexplained.append(raw_tid)
                        red_unexplained.append({"setting": sname, "test": raw_tid})

            per_setting_cmp[sname] = {
                "static_used_by": len(static_ub),
                "static_union": len(static_union),
                "traced_modules": len(traced_mods),
                "traced_non_bulk_modules": len(traced_non_bulk),
                "traced_tests": len(traced_tests),
                "traced_physics_tests": len(setting_to_physics_tests.get(sname, ())),
                "red_total": len(red_by_setting.get(sname, ())),
                "red_in_traced": s_red_traced,
                "red_in_module_cache": s_red_mod_cache,
                "red_in_bulk_scan": s_red_bulk,
                "red_moved_traced": s_red_moved,
                "red_timeout": s_red_timeout,
                "red_unexplained": s_unexplained,
            }

        cmp_2785 = {
            "total_static_used_by_pairs": total_used_by_pairs,
            "total_static_union_pairs": total_static_pairs,
            "total_traced_module_pairs": total_traced_pairs,
            "compression_vs_union": round(1.0 - (total_traced_pairs / max(1, total_static_pairs)), 4),
            "red_in_traced": red_in_traced,
            "red_in_module_cache": red_in_module_cache,
            "red_in_bulk_scan": red_in_bulk,
            "red_moved_and_in_traced": red_moved_traced,
            "red_timeout": red_timeout,
            "red_unexplained": red_unexplained,
            "traced_outside_static_union": traced_outside_static,
            "moved_red_test_map": moved_map,
            "per_setting": per_setting_cmp,
        }

    total_cpu = round(sum(float(r.get("elapsed", 0.0)) for r in raw_modules.values()), 2)
    failed_mods = sorted(m for m, r in raw_modules.items() if r.get("rc", 0) != 0)

    out = {
        "version": 1,
        "reachable_modules": reachable,
        "failed_modules": failed_mods,
        "total_cpu_seconds": total_cpu,
        "bulk_scan_modules": sorted(bulk_scan_modules),
        "bulk_scan_tests": sorted(bulk_scan_tests),
        "test_to_settings": dict(sorted(test_to_settings.items())),
        "test_module_to_settings": dict(sorted(test_module_to_settings.items())),
        "setting_to_tests": {k: sorted(v) for k, v in sorted(setting_to_tests.items())},
        "setting_to_test_modules": {k: sorted(v) for k, v in sorted(setting_to_test_modules.items())},
        "setting_to_physics_tests": setting_to_physics_tests,
        "setting_to_physics_test_modules": setting_to_physics_test_modules,
        "module_to_settings": {k: sorted(v) for k, v in sorted(module_to_settings.items())},
        "setting_to_modules": {k: sorted(v) for k, v in sorted(setting_to_modules.items())},
        "unread_fuzzable_settings": unread_fuzzable,
        "unread_fuzzable_by_physics_tests": unread_fuzzable_by_physics,
        "unread_all_settings": unread_all,
        "unread_by_kind": {k: sorted(v) for k, v in sorted(unread_by_kind.items())},
        "comparison_run2785": cmp_2785,
        "per_module_raw": raw_modules,
    }

    # Write Markdown summary
    lines = [
        "# Traced Read Graph (`sims/run2795/read_graph.json`)",
        "",
        f"- **Reachable level-1 test modules traced**: {len(reachable)} (failed/timeout: {len(failed_mods)})",
        f"- **Test functions traced**: {len(test_to_settings)}",
        f"- **Total CPU time across workers**: {total_cpu:.1f} s",
        f"- **Bulk-scan meta-test modules**: {', '.join(sorted(bulk_scan_modules)) or 'none'}",
        f"- **Unread fuzzable settings (all tests) ({len(unread_fuzzable)}/{len(fuzzable_settings)})**: "
        + (", ".join(f"`{s}`" for s in unread_fuzzable) or "none"),
        f"- **Unread fuzzable settings (physics tests only, excl. bulk meta-tests) ({len(unread_fuzzable_by_physics)}/{len(fuzzable_settings)})**: "
        + (", ".join(f"`{s}`" for s in unread_fuzzable_by_physics) or "none"),
        f"- **Unread settings across all {len(all_settings)} settings ({len(unread_all)})**: "
        + ", ".join(f"{k}={len(v)}" for k, v in sorted(unread_by_kind.items())),
    ]
    if cmp_2785:
        lines.extend([
            "",
            "## Comparison with Run 2785 Static Reach & Red Sets",
            "",
            f"- **Static `used_by` pairs**: {cmp_2785['total_static_used_by_pairs']}",
            f"- **Static `union` pairs**: {cmp_2785['total_static_union_pairs']}",
            f"- **Traced `(setting, test_module)` pairs**: {cmp_2785['total_traced_module_pairs']} "
            f"({100 * cmp_2785['compression_vs_union']:.1f}% reduction vs static union)",
            f"- **Run 2785 red tests inside traced read sets**: {cmp_2785['red_in_traced']} direct + "
            f"{cmp_2785['red_in_module_cache']} same-module manual cache + "
            f"{cmp_2785['red_moved_and_in_traced']} moved by `clean/math-pure` + "
            f"{cmp_2785['red_in_bulk_scan']} bulk-scan/cache meta-tests + "
            f"{cmp_2785['red_timeout']} run-2785 timeouts",
            f"- **Unexplained red tests outside traced read sets**: {len(cmp_2785['red_unexplained'])}",
        ])
        if cmp_2785["red_unexplained"]:
            for u in cmp_2785["red_unexplained"][:20]:
                lines.append(f"  - UNEXPLAINED: `{u['setting']}` -> `{u['test']}`")
        lines.extend(["", "## Top 15 Settings by Traced Test Modules (vs Static Union)", "",
                      "| Setting | Static `used_by` | Static `union` | Traced modules | Traced tests | Red in run 2785 |",
                      "|---|---:|---:|---:|---:|---:|"])
        ranked = sorted(
            cmp_2785["per_setting"].items(),
            key=lambda kv: (-kv[1]["traced_modules"], -kv[1]["traced_tests"], kv[0]),
        )
        for sname, row in ranked[:15]:
            lines.append(
                f"| `{sname}` | {row['static_used_by']} | {row['static_union']} | "
                f"{row['traced_modules']} | {row['traced_tests']} | {row['red_total']} |"
            )

    md_path.parent.mkdir(parents=True, exist_ok=True)
    md_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return out


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Trace physics.config reads across reachable test modules.")
    ap.add_argument("--worker", help="Internal: trace one test module.")
    ap.add_argument("--workers", type=int, default=8, help="Parallel subprocess workers (default 8).")
    ap.add_argument("--timeout", type=int, default=180, help="Per-module timeout seconds (default 180).")
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT, help="Output JSON path.")
    ap.add_argument("--only", help="Comma-separated module names to run.")
    ap.add_argument("--analyze-only", action="store_true", help="Rebuild summary and JSON maps from existing raw data.")
    args = ap.parse_args(argv)

    if args.worker:
        return run_worker(args.worker)

    if args.analyze_only:
        existing = json.loads(args.out.read_text(encoding="utf-8"))
        out = build_report(existing["per_module_raw"], existing["reachable_modules"], args.out.with_suffix(".md"))
        _atomic_write_json(args.out, out)
        print("Re-analyzed read graph:", len(out["reachable_modules"]), "modules", flush=True)
        return 0

    t_start = time.perf_counter()
    reachable = reachable_test_modules()
    only = {x.strip() for x in args.only.split(",")} if args.only else None
    todo = [m for m in reachable if only is None or m in only]

    raw: dict[str, dict[str, Any]] = {}
    if args.out.is_file():      # with --only the modules named are traced again, the others keep what they have
        try:
            prev = json.loads(args.out.read_text(encoding="utf-8"))
            raw = {m: r for m, r in prev.get("per_module_raw", {}).items() if only is None or m not in only}
        except Exception:
            raw = {}

    missing = [m for m in todo if m not in raw]
    if missing:
        print(f"Tracing {len(missing)} test modules with {args.workers} workers...", flush=True)
        with ThreadPoolExecutor(max_workers=args.workers) as pool:
            futs = {pool.submit(run_module_subprocess, m, args.timeout): m for m in missing}
            done = 0
            for fut in as_completed(futs):
                res = fut.result()
                m = res["module"]
                raw[m] = res
                done += 1
                if res.get("rc", 0) != 0 or done % 25 == 0 or done == len(missing):
                    n_s = len({s for rs in res.get("test_reads", {}).values() for s in rs})
                    print(
                        f"  [trace {done}/{len(missing)}] {m} ({res['elapsed']:.2f}s, rc={res.get('rc')}, settings={n_s})",
                        flush=True,
                    )

    out = build_report(raw, reachable, args.out.with_suffix(".md"))
    out["wall_seconds"] = round(time.perf_counter() - t_start, 2)
    _atomic_write_json(args.out, out)
    cmp_data = out.get("comparison_run2785", {})
    print(
        f"Done in {out['wall_seconds']:.1f}s ({out['total_cpu_seconds']:.1f}s CPU): "
        f"{len(reachable)} modules, {len(out['test_to_settings'])} tests, "
        f"unread_fuzzable={len(out['unread_fuzzable_settings'])}, "
        f"unexplained_red={len(cmp_data.get('red_unexplained', []))}",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
