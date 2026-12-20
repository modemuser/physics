#!/usr/bin/env python3
"""targets_watch: run every expected failure of the package, and only those, so a target that is reached is seen at once
(procedure, rule 18, 15 Dec).

Rule 1 runs only the tests a change touches; a change in one module can make a target in a module it does not touch
pass, and a full suite is rare. A marked test that passes raises TargetReached (physics/tests/targets.py); this tool
finds every marked test by reading the test files (the reading test_paper and appendix B use, test_one_text's
included), imports each test module in its own worker, calls each marked test and reports

    ok        still failing, as expected (the mark's reason follows)
    REACHED   the body passes: the target is reached, remove its mark (and update the letter and appendix B)
    ERROR     the module does not import, or the test raises what the mark does not catch

    python tools/targets_watch.py            # all of them, in parallel; exit 1 on any REACHED or ERROR
    python tools/targets_watch.py --fast     # skip the targets named in SLOW
    python tools/targets_watch.py --list     # list them, read without import
    python tools/targets_watch.py -j 4       # workers (default: the machine's cores)
    python tools/targets_watch.py -v         # print each target's line, not only REACHED and ERROR

tests/test_targets.py::test_every_target_is_watched checks that the list is exactly the package's expected failures.
"""
from __future__ import annotations

import argparse
import ast
import contextlib
import importlib
import io
import os
import pathlib
import signal
import sys
import time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed

ROOT = pathlib.Path(__file__).resolve().parents[1]
PIDFILE = ROOT / ".targets_watch.pid"   # one watch per checkout (16 Dec): a new one ends the one before it
SRC = ROOT / "src" / "python"
TESTS = SRC / "physics" / "tests"

# Targets skipped by --fast (cleared 16 Dec after deferring import-time compute and adding @disk_cache: all 10 former
# entries now import in <0.85s, run warm in 0.68s-6.16s, and finish under 33s cold). A name here must be a target.
SLOW: dict[tuple[str, str], str] = {}


def targets() -> list[tuple[str, str]]:
    """[(dotted test module, test function)] for every test_ function under physics/tests whose decorator is
    expected_failure, read by ast as test_paper.expected_failures_by_module reads them (test_targets.py's fixtures left
    out)."""
    out = []
    for f in sorted(TESTS.rglob("test_*.py")):
        if f.name == "test_targets.py":
            continue
        module = "physics.tests." + ".".join(f.relative_to(TESTS).with_suffix("").parts)
        out += [(module, x.name) for x in ast.walk(ast.parse(f.read_text())) if isinstance(x, ast.FunctionDef)
                and x.name.startswith("test_") and any("expected_failure" in ast.unparse(d) for d in x.decorator_list)]
    return out


def _run_module(module: str, names: list[str]) -> list[tuple[str, str, str, float, str]]:
    """Import one test module and call each of its marked tests: [(module, name, status, seconds, detail)]."""
    if str(SRC) not in sys.path:
        sys.path.insert(0, str(SRC))
    sink = io.StringIO()
    t0 = time.perf_counter()
    try:
        with contextlib.redirect_stdout(sink):
            mod = importlib.import_module(module)
        from physics.tests.targets import MARK, TargetReached
    except BaseException as e:      # noqa: BLE001 - an import that fails is an ERROR for each of its targets
        dt = time.perf_counter() - t0
        return [(module, n, "ERROR", dt, f"import: {type(e).__name__}: {e}") for n in names]
    out = [(module, "(import)", "import", time.perf_counter() - t0, "")]
    for n in names:
        t1 = time.perf_counter()
        fn = getattr(mod, n, None)
        if fn is None or not hasattr(fn, MARK):
            out.append((module, n, "ERROR", 0.0, "not found as a marked test after import"))
            continue
        try:
            with contextlib.redirect_stdout(sink):
                got = fn()
            if isinstance(got, str) and got.startswith("expected failure: "):
                out.append((module, n, "ok", time.perf_counter() - t1, got[len("expected failure: "):]))
            else:
                out.append((module, n, "ERROR", time.perf_counter() - t1, f"returned {got!r}"))
        except TargetReached as e:
            out.append((module, n, "REACHED", time.perf_counter() - t1, str(e)))
        except BaseException as e:  # noqa: BLE001
            out.append((module, n, "ERROR", time.perf_counter() - t1, f"{type(e).__name__}: {e}"))
    return out


def _is_a_watch(pid: int) -> bool:
    import subprocess
    cmd = subprocess.run(["ps", "-o", "command=", "-p", str(pid)], capture_output=True, text=True).stdout
    return "targets_watch" in cmd


def take_the_watch(pidfile: pathlib.Path = PIDFILE, me: int | None = None) -> int | None:
    """Make this process the checkout's one watch: end the watch named in pidfile (its whole process group, workers
    included) if it is alive and not this process, and write this process's id there. Returns the id ended, or None.
    A later watch checks a later tree, so it covers what the earlier one would have found."""
    me = os.getpid() if me is None else me
    old = None
    try:
        old = int(pidfile.read_text().split()[0])
    except (OSError, ValueError, IndexError):
        pass
    ended = None
    if old and old != me and not _is_a_watch(old):
        old = None                         # a stale id now worn by another process: never touch it
    if old and old != me:
        try:
            os.killpg(old, signal.SIGTERM)
            ended = old
        except (ProcessLookupError, PermissionError):
            try:
                os.kill(old, signal.SIGTERM)
                ended = old
            except (ProcessLookupError, PermissionError):
                pass
    pidfile.write_text(f"{me}\n")
    return ended


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--fast", action="store_true", help="skip the targets named in SLOW")
    ap.add_argument("--list", action="store_true", help="list the targets, read without import")
    ap.add_argument("-j", type=int, default=os.cpu_count() or 1, help="workers")
    ap.add_argument("-v", action="store_true", help="a line for every target")
    a = ap.parse_args()
    listed = targets()
    if a.list:
        for m, n in listed:
            print(f"{m}::{n}" + ("   [SLOW]" if (m, n) in SLOW else ""))
        print(f"{len(listed)} targets in {len({m for m, _ in listed})} modules, {len(SLOW)} named SLOW")
        return 0
    with contextlib.suppress(OSError):
        os.setpgrp()                       # this watch and its workers are one group, ended together
    ended = take_the_watch()
    if ended:
        print(f"targets_watch: ended the earlier watch {ended} (this one checks a later tree)", flush=True)
    skipped = [t for t in listed if a.fast and t in SLOW]
    run = [t for t in listed if t not in skipped]
    by_module: dict[str, list[str]] = {}
    for m, n in run:
        by_module.setdefault(m, []).append(n)
    t0 = time.perf_counter()
    rows: list[tuple[str, str, str, float, str]] = []
    with ProcessPoolExecutor(max_workers=max(1, a.j)) as pool:
        jobs = [pool.submit(_run_module, m, ns) for m, ns in sorted(by_module.items(), key=lambda kv: -len(kv[1]))]
        for job in as_completed(jobs):
            rows += job.result()
    wall = time.perf_counter() - t0
    imports = {m: dt for m, n, s, dt, _ in rows if s == "import"}
    results = sorted((r for r in rows if r[2] != "import"), key=lambda r: (r[0], r[1]))
    for m, n, s, dt, detail in results:
        if a.v or s != "ok":
            print(f"{s:<8} {m}::{n}  {dt:6.2f}s  -- {detail}", flush=True)
    counts = Counter(r[2] for r in results)
    slowest = sorted(results, key=lambda r: -r[3])[:5]
    print("slowest calls: " + ", ".join(f"{m.rsplit('.', 1)[1]}::{n} {dt:.1f}s" for m, n, _s, dt, _ in slowest))
    heavy = sorted(imports.items(), key=lambda kv: -kv[1])[:3]
    print("slowest imports: " + ", ".join(f"{m.rsplit('.', 1)[1]} {dt:.1f}s" for m, dt in heavy))
    print(f"targets: {len(listed)}; ok {counts['ok']}, REACHED {counts['REACHED']}, ERROR {counts['ERROR']}"
          + (f", skipped (SLOW) {len(skipped)}" if skipped else "") + f"; wall {wall:.1f}s with {a.j} workers")
    return 1 if counts["REACHED"] or counts["ERROR"] else 0


if __name__ == "__main__":
    sys.exit(main())
