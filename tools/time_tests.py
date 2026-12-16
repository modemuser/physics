#!/usr/bin/env python3
"""time_tests: run every test module under src/python/physics/tests in its own fresh subprocess,
reporting per-module wall time (import + run) and counts (ok, xfail, fail, skip) sorted slowest first.

    .venv/bin/python tools/time_tests.py
    .venv/bin/python tools/time_tests.py --no-disk-cache --out path/to/out.txt
    .venv/bin/python tools/time_tests.py -j 4
"""
from __future__ import annotations

import argparse
import importlib
import json
import os
import pathlib
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor, as_completed

ROOT = pathlib.Path(__file__).resolve().parents[1]
SRC = ROOT / "src" / "python"
TESTS = SRC / "physics" / "tests"

_WORKER = r"""
import contextlib, importlib, io, json, os, sys, time
mod_name = sys.argv[1]
sink = io.StringIO()
t0 = time.perf_counter()
with contextlib.redirect_stdout(sink):
    mod = importlib.import_module(mod_name)
imp_s = time.perf_counter() - t0
slow = set(getattr(mod, "SLOW", []))
core_slow = os.environ.get("CORE_SLOW") == "1"
items = [(n, f) for n, f in sorted(vars(mod).items()) if n.startswith("test_") and callable(f)]
ok = xfail = fail = skip = 0
t1 = time.perf_counter()
for name, fn in items:
    if name in slow and not core_slow:
        skip += 1
        continue
    try:
        with contextlib.redirect_stdout(sink):
            r = fn()
        if r == "skip":
            skip += 1
        elif isinstance(r, str) and r.startswith("expected failure:"):
            xfail += 1
        else:
            ok += 1
    except BaseException:
        fail += 1
run_s = time.perf_counter() - t1
print(json.dumps({"module": mod_name, "import_s": imp_s, "run_s": run_s, "wall_s": imp_s + run_s,
                  "ok": ok, "xfail": xfail, "fail": fail, "skip": skip}))
"""


def test_modules() -> list[str]:
    out = []
    for f in sorted(TESTS.rglob("test_*.py")):
        out.append("physics.tests." + ".".join(f.relative_to(TESTS).with_suffix("").parts))
    return out


def _run_one(mod_name: str, env: dict[str, str]) -> dict:
    t0 = time.perf_counter()
    proc = subprocess.run(
        [sys.executable, "-c", _WORKER, mod_name],
        cwd=ROOT,
        env=env,
        capture_output=True,
        text=True,
    )
    elapsed = time.perf_counter() - t0
    if proc.returncode != 0 or not proc.stdout.strip():
        return {
            "module": mod_name,
            "import_s": 0.0,
            "run_s": elapsed,
            "wall_s": elapsed,
            "ok": 0,
            "xfail": 0,
            "fail": 1,
            "skip": 0,
            "error": (proc.stderr or proc.stdout).strip().splitlines()[-1:] or ["worker failed"],
        }
    return json.loads(proc.stdout.strip().splitlines()[-1])


def format_report(rows: list[dict]) -> str:
    ordered = sorted(rows, key=lambda r: (-r["wall_s"], r["module"]))
    lines = []
    for r in ordered:
        line = (f"{r['wall_s']:7.3f}s  import={r['import_s']:6.3f}s  run={r['run_s']:6.3f}s  "
                f"ok={r['ok']:3d} xfail={r['xfail']:2d} fail={r['fail']:2d} skip={r['skip']:2d}  {r['module']}")
        if r.get("error"):
            line += f"  [ERR: {r['error']}]"
        lines.append(line)
    tw = sum(r["wall_s"] for r in ordered)
    ti = sum(r["import_s"] for r in ordered)
    tr = sum(r["run_s"] for r in ordered)
    lines.append(
        f"TOTAL  wall={tw:.3f}s  import={ti:.3f}s  run={tr:.3f}s  modules={len(ordered)}  "
        f"ok={sum(r['ok'] for r in ordered)} xfail={sum(r['xfail'] for r in ordered)} "
        f"fail={sum(r['fail'] for r in ordered)} skip={sum(r['skip'] for r in ordered)}"
    )
    return "\n".join(lines) + "\n"


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Time every test module in its own subprocess.")
    ap.add_argument("-j", type=int, default=1, help="parallel workers (default 1)")
    ap.add_argument("--no-disk-cache", action="store_true", help="set PHYSICS_NO_DISK_CACHE=1")
    ap.add_argument("--out", type=pathlib.Path, help="write report to this file as well as stdout")
    a = ap.parse_args(argv)

    env = dict(os.environ)
    env["PYTHONPATH"] = str(SRC) + (os.pathsep + env["PYTHONPATH"] if env.get("PYTHONPATH") else "")
    if a.no_disk_cache:
        env["PHYSICS_NO_DISK_CACHE"] = "1"

    mods = test_modules()
    rows: list[dict] = []
    if a.j <= 1:
        for i, m in enumerate(mods, 1):
            r = _run_one(m, env)
            rows.append(r)
            print(f"[{i:3d}/{len(mods)}] {r['wall_s']:6.2f}s {m}", file=sys.stderr, flush=True)
    else:
        with ThreadPoolExecutor(max_workers=a.j) as pool:
            futs = {pool.submit(_run_one, m, env): m for m in mods}
            for i, fut in enumerate(as_completed(futs), 1):
                r = fut.result()
                rows.append(r)
                print(f"[{i:3d}/{len(mods)}] {r['wall_s']:6.2f}s {r['module']}", file=sys.stderr, flush=True)

    text = format_report(rows)
    if a.out is not None:
        a.out.parent.mkdir(parents=True, exist_ok=True)
        a.out.write_text(text, encoding="utf-8")
    sys.stdout.write(text)
    return 1 if any(r["fail"] for r in rows) else 0


if __name__ == "__main__":
    sys.exit(main())
