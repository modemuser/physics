#!/usr/bin/env python3
"""The two sweeps over every module that reads a meeting (run 2799, moved out of the test suite from
tests/machine/test_knock_sweeps.py).

Each sweep runs every module of KNOCK_MODULES in its own subprocess with the disk cache off, so nothing computed under
one setting is read back under another:

  1. the knock-out table (run 2728, run 2799): each module unpatched and with each meeting removed, the raster's, the
     chronons', the modem's and all three; the table claims that knocking out all three turns some test red (the
     meetings are load-bearing) and that each knock-out leaves some module wholly green;
  2. the sweep both ways (run 2731, run 2799): each module under the put-in meeting modes and under the found rule
     (PHYSICS_SET="meeting_rules=found"); it claims that the switch changes some test's mark (the found rule is read)
     and leaves some module unchanged.

Run all 25 modules side by side:
  PYTHONPATH=src/python .venv/bin/python tools/knock_sweeps.py --out sims/run2799
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
import pathlib
import signal
import subprocess
import sys
import time
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parents[1]
SRC_PYTHON = ROOT / "src" / "python"

CHILD_TIMEOUT = 600  # number: seconds; a sweep's child (one test module, cold) took at most about 110 s alone: five times that. A child past it has hung
TIMED_OUT = "<timeout:"

KNOCK_MODULES: tuple[str, ...] = (
    "observer.atoms.test_binding",
    "collision.test_raster_guards",
    "laws.test_edge_cases",
    "machine.test_arrow",
    "machine.test_conservation",
    "machine.test_cpt",
    "machine.test_cpt_sweep",
    "machine.test_hidden_choices",
    "modem.modulation.test_loop",
    "modem.screen.test_meetings",
    "modem.modulation.test_one_arrow",
    "modem.screen.test_raster",
    "modem.screen.test_reflect",
    "machine.test_stateless",
    "machine.test_chronon",
    "modem.stack.test_e12_tick",
    "modem.test_light",
    "modem.screen.test_places",
    "modem.test_recoil",
    "modem.test_seesaw",
    "observer.spacetime.test_gravity",
    "observer.test_universe",
    "observer.matter.thermo.test_temperature",
    "observer.nuclei.test_nucleus_views",
    "modem.screen.test_photon",
)


def timed_out(rows: Any) -> list[str]:
    """The rows of a sweep's table that name a child stopped at its timeout."""
    if isinstance(rows, dict):
        return [r for v in rows.values() for r in timed_out(v)]
    return [r for r in rows if r.startswith(TIMED_OUT)]


def marks(stdout: str) -> dict[str, str]:
    """run_module's lines to {test: mark}; a FAIL whose traceback is TargetReached (an expected failure whose target is
    now reached) is 'reached'."""
    out: dict[str, str] = {}
    last = ""
    for line in stdout.splitlines():
        parts = line.split()
        if len(parts) >= 2 and parts[0] in ("ok", "xfail", "FAIL"):
            out[parts[1]] = parts[0]
            last = parts[1]
        elif last and "TargetReached" in line and out.get(last) == "FAIL":
            out[last] = "reached"
    if not out:
        out["<module>"] = "FAIL"
    return out


def run_child(args: list[str], env: dict[str, str], module: str, what: str,
              timeout: float | None = None) -> dict[str, str]:
    """One child of a sweep (run_knocked's, run_module_with's): its marks, and one flushed line
    `child <module> <what> <seconds> s` as it ends. A child still running after `timeout` seconds (CHILD_TIMEOUT) is
    killed with everything it started, not waited on, and is one FAIL whose name says which child it was
    ('<timeout:module:what:600s>'); check_knock_out_table and check_sweep refuse a table holding one."""
    limit = CHILD_TIMEOUT if timeout is None else timeout
    t0 = time.monotonic()
    proc = subprocess.Popen(args, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                            start_new_session=True)
    try:
        out, _ = proc.communicate(timeout=limit)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        proc.communicate()
        print(f"child {module} {what} TIMEOUT after {limit:g} s: killed, a FAIL", flush=True)
        return {f"{TIMED_OUT}{module}:{what}:{limit:g}s>": "FAIL"}
    print(f"child {module} {what} {time.monotonic() - t0:.1f} s", flush=True)
    return marks(out)


def _child_env(rules: str = "put in") -> dict[str, str]:
    env = dict(os.environ, PHYSICS_NO_DISK_CACHE="1")
    env.pop("PHYSICS_SET", None)
    if rules != "put in":
        env["PHYSICS_SET"] = f"meeting_rules={rules}"
    env["PYTHONPATH"] = os.pathsep.join(p for p in (str(SRC_PYTHON), env.get("PYTHONPATH", "")) if p)
    return env


def run_knocked(module: str, what: str = "") -> dict[str, str]:
    """Run one test module in a subprocess, with a knock-out or none: {test: 'ok' | 'xfail' | 'FAIL' | 'reached'}."""
    args = [sys.executable, "-m", "physics.tests.machine.test_light_lead", "--knock", what or "none",
            "physics.tests." + module]
    return run_child(args, _child_env("put in"), module, what or "none")


def run_module_with(module: str, rules: str) -> dict[str, str]:
    """One test module in a subprocess under `rules` ('put in' or 'found')."""
    args = [sys.executable, "-m", "physics.tests.machine.test_light_lead", "--knock", "none",
            "physics.tests." + module]
    return run_child(args, _child_env(rules), module, rules)


def knock_out_table(whats: tuple[str, ...] = ("raster", "chronons", "modem", "all"),
                    modules: tuple[str, ...] | None = None,
                    workers: int = 8) -> dict[str, dict[str, list[str]]]:
    """For each knock-out, module by module: the tests that turn red (ok or xfail before, FAIL after) and those whose
    expected failure passes with the meeting removed ('reached'), as 'test: before -> after'."""
    mods = KNOCK_MODULES if modules is None else modules
    jobs = [(mod, w) for mod in mods for w in ("", *whats)]
    with ThreadPoolExecutor(max_workers=workers) as pool:
        results = dict(zip(jobs, pool.map(lambda job: run_knocked(job[0], job[1]), jobs)))
    table: dict[str, dict[str, list[str]]] = {w: {} for w in whats}
    for mod in mods:
        base = results[(mod, "")]
        for w in whats:
            after = results[(mod, w)]
            table[w][mod] = [f"{k}: {base.get(k)} -> {v}" for k, v in after.items()
                             if v in ("FAIL", "reached") and base.get(k) != v]
    return table


def check_knock_out_table(table: dict[str, dict[str, list[str]]]) -> None:
    """What the table claims: knocking out all three meetings turns some test red (the meetings are load-bearing) and
    each knock-out leaves some module wholly green. No child was stopped at its timeout."""
    assert not timed_out(table), timed_out(table)
    assert any(table["all"].values()), table["all"]
    for w, mods in table.items():
        assert any(not r for r in mods.values()), w


def sweep(modules: tuple[str, ...] | None = None,
          workers: int = 8) -> dict[str, dict[str, list[str]]]:
    """Module by module, the tests whose mark changes from the put-in modes to the found rule."""
    mods = KNOCK_MODULES if modules is None else modules
    jobs = [(mod, rule) for mod in mods for rule in ("put in", "found")]
    with ThreadPoolExecutor(max_workers=workers) as pool:
        results = dict(zip(jobs, pool.map(lambda job: run_module_with(job[0], job[1]), jobs)))
    out: dict[str, dict[str, list[str]]] = {}
    for mod in mods:
        base, after = results[(mod, "put in")], results[(mod, "found")]
        rows: dict[str, list[str]] = {"reached": [], "red": [], "stopped": [], "other": []}
        for k in sorted(set(base) | set(after)):
            b, a = base.get(k), after.get(k)
            if a == b:
                continue
            kind = "reached" if a == "reached" else "red" if a == "FAIL" else "stopped" if a is None else "other"
            rows[kind].append(f"{k}: {b} -> {a}")
        out[mod] = rows
    return out


def check_sweep(table: dict[str, dict[str, list[str]]]) -> None:
    """What the sweep claims: the switch changes some test's mark (the found rule is read) and leaves some module
    unchanged. No child was stopped at its timeout."""
    assert not timed_out(table), timed_out(table)
    assert any(r["reached"] or r["red"] or r["stopped"] for r in table.values()), table
    assert any(not any(r.values()) for r in table.values()), table


def run_all_sweeps(workers: int = 8, out_dir: pathlib.Path | None = None) -> dict[str, Any]:
    """Run both sweeps side by side (shared unpatched/put-in baseline, 6 conditions x 25 modules = 150 runs)."""
    whats = ("raster", "chronons", "modem", "all")
    jobs: list[tuple[str, str, str]] = []
    for mod in KNOCK_MODULES:
        jobs.append((mod, "none", "put in"))
        for w in whats:
            jobs.append((mod, w, "put in"))
        jobs.append((mod, "none", "found"))

    def _run_job(job: tuple[str, str, str]) -> dict[str, str]:
        mod, what, rules = job
        args = [sys.executable, "-m", "physics.tests.machine.test_light_lead", "--knock", what,
                "physics.tests." + mod]
        return run_child(args, _child_env(rules), mod, f"{what}:{rules}" if rules != "put in" else what)

    t0 = time.monotonic()
    with ThreadPoolExecutor(max_workers=workers) as pool:
        results = dict(zip(jobs, pool.map(_run_job, jobs)))
    elapsed = time.monotonic() - t0

    knock_table: dict[str, dict[str, list[str]]] = {w: {} for w in whats}
    found_table: dict[str, dict[str, list[str]]] = {}
    for mod in KNOCK_MODULES:
        base = results[(mod, "none", "put in")]
        for w in whats:
            after = results[(mod, w, "put in")]
            knock_table[w][mod] = [f"{k}: {base.get(k)} -> {v}" for k, v in after.items()
                                   if v in ("FAIL", "reached") and base.get(k) != v]
        after_found = results[(mod, "none", "found")]
        rows: dict[str, list[str]] = {"reached": [], "red": [], "stopped": [], "other": []}
        for k in sorted(set(base) | set(after_found)):
            b, a = base.get(k), after_found.get(k)
            if a == b:
                continue
            kind = "reached" if a == "reached" else "red" if a == "FAIL" else "stopped" if a is None else "other"
            rows[kind].append(f"{k}: {b} -> {a}")
        found_table[mod] = rows

    check_knock_out_table(knock_table)
    check_sweep(found_table)

    payload = {
        "modules": list(KNOCK_MODULES),
        "elapsed_seconds": round(elapsed, 2),
        "workers": workers,
        "knock_out_table": knock_table,
        "sweep_both_ways": found_table,
    }
    if out_dir is not None:
        out_dir.mkdir(parents=True, exist_ok=True)
        (out_dir / "results.json").write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

        ko_lines = ["Knock-out table (25 modules x {none, raster, chronons, modem, all}, disk cache off):"]
        for w, mods in knock_table.items():
            changed = {m: r for m, r in mods.items() if r}
            ko_lines.append(f"\n[{w}] ({len(changed)} of {len(mods)} modules changed)")
            for m, r in changed.items():
                ko_lines.append(f"  {m}: {r}")
        (out_dir / "knock_out_table.txt").write_text("\n".join(ko_lines) + "\n", encoding="utf-8")

        sw_lines = ["Sweep both ways (25 modules: put in vs meeting_rules=found, disk cache off):"]
        for mod, rows in found_table.items():
            sw_lines.append(f"{mod} {rows}")
        (out_dir / "sweep_both_ways.txt").write_text("\n".join(sw_lines) + "\n", encoding="utf-8")

    return payload


def main() -> int:
    parser = argparse.ArgumentParser(description="Run the knock-out and found-rule sweeps side by side.")
    parser.add_argument("--workers", type=int, default=min(8, os.cpu_count() or 4))
    parser.add_argument("--out", type=pathlib.Path, default=None)
    args = parser.parse_args()
    payload = run_all_sweeps(workers=args.workers, out_dir=args.out)
    print(f"done in {payload['elapsed_seconds']} s ({args.workers} workers)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
