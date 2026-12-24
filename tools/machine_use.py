#!/usr/bin/env python3
"""Which side's code a test really runs: the machine (E8 and the tick), the modem, or the observer's laws alone.

The question (a reader's, 20 Dec): take E8 and the ticks away and keep the ledger; which reached results still come
out? This tool answers with what runs, not with what is imported: each test is run in a process of its own, with the
disk cache off, and every function of the package that starts is noted once (sys.monitoring, PY_START; module bodies
and the tests' own code are left out). A file of the package belongs to one part:

    machine    physics/math (E8, its lattice, a root's kind, the counts) and physics/machine (the tick, the chronon)
    modem      physics/modem (modulation, demodulation, projection, the screen, the stack, the translation)
    observer   physics/observer (spacetime, atoms, nuclei, molecules, particles, the dictionary, ...)
    shared     the settings, the measured data, the cache, the bus, the turn and the units: everyone's

A test's class is the deepest part it runs: machine before modem before observer. What the classes say:
'observer': the test starts no function of E8, the tick or the modem while it runs. One thing is not seen: a value
made when a module loads (a constant computed from the machine at import) and only read by the test. 'machine' and
'modem' are upper bounds: the test runs their code, which is not yet proof that its result needs it.

    python3 tools/machine_use.py                       the reached and partly reached established results
    python3 tools/machine_use.py --claims              the claims of the summary (paper/summary.tex), test by test
    python3 tools/machine_use.py MODULE TEST           one test, as JSON
    python3 tools/machine_use.py --out FILE --jobs 4   where the table goes, how many at once
"""
from __future__ import annotations

import argparse
import ast
import collections
import concurrent.futures as cf
import json
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PKG = os.path.join(ROOT, "src", "python")
TIME_LIMIT = 1800               # seconds for one test, cold
SHARED_MATH = ("physics/math/alphabet.py", "physics/math/units.py", "physics/math/__init__.py")
ORDER = ("machine", "modem", "observer")
REACHED = ("filled", "part")
ID_RE = re.compile(r"\b(?:H|ONE|CRY|EIN|QUA|STA|WAL|MAT|BOT|COS)[-_](?:NEW[-_])?\d{2,4}\b")


def part_of(rel: str) -> str:
    """The part a file of the package belongs to (rel: its path from src/python, with forward slashes)."""
    rel = rel.replace(os.sep, "/")
    if rel in SHARED_MATH:
        return "shared"
    if rel.startswith(("physics/math/", "physics/machine/")):
        return "machine"
    if rel.startswith("physics/modem/"):
        return "modem"
    if rel.startswith("physics/observer/"):
        return "observer"
    return "shared"


def class_of(parts: dict[str, int]) -> str:
    """The deepest part a test runs; a test that runs only what everyone shares counts with the observer."""
    for name in ORDER:
        if parts.get(name, 0) > 0:
            return name
    return "observer"


_DRIVER = r"""
import importlib, json, os, sys, traceback
pkg, module, test = sys.argv[1], sys.argv[2], sys.argv[3]
sys.path.insert(0, pkg)
root = os.path.join(pkg, "physics") + os.sep
tests = os.path.join(root, "tests") + os.sep
seen = {}
mon = sys.monitoring
TOOL = mon.PROFILER_ID
mon.use_tool_id(TOOL, "machine_use")

def started(code, _offset):
    f = code.co_filename
    if f.startswith(root) and not f.startswith(tests) and code.co_name != "<module>":
        seen.setdefault(os.path.relpath(f, pkg).replace(os.sep, "/"), set()).add(code.co_qualname)
    return mon.DISABLE

mon.register_callback(TOOL, mon.events.PY_START, started)
mod = importlib.import_module(module)        # imports first: a module's own body is not the test's work
fn = getattr(mod, test)
mon.set_events(TOOL, mon.events.PY_START)
outcome, said = "passed", ""
try:
    res = fn()
    if isinstance(res, str):
        outcome, said = ("skipped" if res.startswith("skip") else "expected failure" if res.startswith("expected failure") else "passed"), res[:200]
except BaseException as e:
    outcome, said = "failed", (type(e).__name__ + ": " + str(e))[:300]
mon.set_events(TOOL, 0)
print("MACHINE_USE " + json.dumps({"outcome": outcome, "said": said, "functions": {f: sorted(q) for f, q in sorted(seen.items())}}))
"""


# Machines that are not ours, each a setting of the process (config's PHYSICS_SET): the sharp form of the count. A
# result whose test stays green under them does not need our tick; one that turns red does.
WRONG_MACHINES = {
    "the reflections in the diagram's order": "reflection_order=(0, 1, 2, 3, 4, 5, 6, 7, 8)",
    "E8's own Coxeter element as the tick": "tick_element=eight reflections",
}


def trace(module: str, test: str, time_limit: int = TIME_LIMIT, setting: str | None = None) -> dict:
    """Run one test in a process of its own, cold (no disk cache), and say which of the package's functions started;
    with `setting` (PHYSICS_SET's form, name=value), under that setting."""
    env = dict(os.environ, PHYSICS_NO_DISK_CACHE="1", PYTHONPATH=PKG)
    env.pop("PHYSICS_SET", None)
    if setting:
        env["PHYSICS_SET"] = setting
    try:
        r = subprocess.run([sys.executable, "-c", _DRIVER, PKG, module, test], capture_output=True, text=True,
                           env=env, cwd=PKG, timeout=time_limit)
    except subprocess.TimeoutExpired:
        return {"module": module, "test": test, "outcome": "timeout", "said": f"over {time_limit} s", "files": [],
                "parts": {}, "functions": {}}
    line = next((ln for ln in reversed(r.stdout.splitlines()) if ln.startswith("MACHINE_USE ")), None)
    if line is None:
        return {"module": module, "test": test, "outcome": "error", "said": (r.stderr or r.stdout)[-300:], "files": [],
                "parts": {}, "functions": {}}
    got = json.loads(line[len("MACHINE_USE "):])
    parts: collections.Counter = collections.Counter()
    for f, names in got["functions"].items():
        parts[part_of(f)] += len(names)
    return {"module": module, "test": test, "outcome": got["outcome"], "said": got["said"],
            "files": sorted(got["functions"]), "parts": dict(parts), "functions": got["functions"]}


def tests_by_id() -> dict[str, set[tuple[str, str]]]:
    """Every test of the package under each id its name or its docstring carries (H-001, ONE-412, CRY-635, ...)."""
    out: dict[str, set[tuple[str, str]]] = collections.defaultdict(set)
    base = os.path.join(PKG, "physics", "tests")
    for dp, _dn, fn in os.walk(base):
        for n in fn:
            if not n.endswith(".py"):
                continue
            p = os.path.join(dp, n)
            try:
                tree = ast.parse(open(p, encoding="utf-8").read())
            except SyntaxError:
                continue
            module = os.path.relpath(p, PKG)[:-3].replace(os.sep, ".")
            for node in tree.body:
                if isinstance(node, ast.FunctionDef) and node.name.startswith("test_"):
                    for i in set(ID_RE.findall(node.name + " " + (ast.get_docstring(node) or ""))):
                        out[i.replace("_", "-")].add((module, node.name))
    return out


def tests_by_name() -> dict[str, set[tuple[str, str]]]:
    """Every test of the package under its own name (a record cites a test by name)."""
    out: dict[str, set[tuple[str, str]]] = collections.defaultdict(set)
    base = os.path.join(PKG, "physics", "tests")
    for dp, _dn, fn in os.walk(base):
        for n in fn:
            if not n.endswith(".py"):
                continue
            p = os.path.join(dp, n)
            try:
                tree = ast.parse(open(p, encoding="utf-8").read())
            except SyntaxError:
                continue
            module = os.path.relpath(p, PKG)[:-3].replace(os.sep, ".")
            for node in tree.body:
                if isinstance(node, ast.FunctionDef) and node.name.startswith("test_"):
                    out[node.name].add((module, node.name))
    return out


def _records() -> dict[str, dict]:
    out = {}
    base = os.path.join(ROOT, "registry", "results")
    for n in sorted(os.listdir(base)):
        if n.endswith(".jsonl"):
            for line in open(os.path.join(base, n), encoding="utf-8"):
                line = line.strip()
                if line:
                    r = json.loads(line)
                    out[r["id"]] = r
    return out


def established_tests(states: tuple[str, ...] = REACHED) -> dict[str, dict]:
    """The established results in the given states, each with its tests: those that carry its id or one of its
    records' ids, and those its records cite by name. With no test, what its evidence is: Lean alone, or a run from
    before the package (sims/runNNNN, its own script), or nothing found."""
    by, names, recs = tests_by_id(), tests_by_name(), _records()
    out = {}
    for item in json.load(open(os.path.join(ROOT, "registry", "established.json"), encoding="utf-8")):
        if item["state"] not in states:
            continue
        ts = set(by.get(item["id"], ()))
        lean = runs = False
        for rid in item.get("records") or []:
            ts |= by.get(rid, set())
            rec = recs.get(rid)
            if rec is None:
                continue
            for name in set(re.findall(r"\btest_\w+", json.dumps(rec, ensure_ascii=False))):
                ts |= names.get(name, set())
            lean = lean or bool(rec.get("lean"))
            runs = runs or bool(rec.get("runs"))
        evidence = "tests" if ts else "Lean" if lean else "a run before the package" if (runs or item.get("runs")) else "nothing found"
        out[item["id"]] = {"name": item["name"], "state": item["state"], "tests": sorted(ts), "evidence": evidence}
    return out


def summary_claims() -> list[tuple[str, str, str]]:
    """The summary's claims with their tests: every '% claim: <claim> | <module>::<test>' line of paper/summary.tex."""
    out = []
    for line in open(os.path.join(ROOT, "paper", "summary.tex"), encoding="utf-8"):
        m = re.match(r"%\s*claim:\s*(.*?)\s*\|\s*([\w.]+)::(\w+)\s*$", line)
        if m:
            out.append((m.group(1), m.group(2), m.group(3)))
    return out


def claims_table(jobs: int = 4, time_limit: int = TIME_LIMIT) -> dict:
    """Every claim of the summary with the class of each of its tests."""
    claims = summary_claims()
    todo = sorted({(m, t) for _c, m, t in claims})
    traced = {}
    with cf.ThreadPoolExecutor(jobs) as ex:
        for mt, got in zip(todo, ex.map(lambda mt: trace(mt[0], mt[1], time_limit), todo)):
            traced[mt] = got
            print(f"{class_of(got['parts']) if got['outcome'] == 'passed' else got['outcome']:9s} {mt[0]}.{mt[1]}", flush=True)
    rows = [{"claim": c, "module": m, "test": t, "outcome": traced[(m, t)]["outcome"],
             "class": class_of(traced[(m, t)]["parts"]), "parts": traced[(m, t)]["parts"],
             "machine_files": [f for f in traced[(m, t)]["files"] if part_of(f) == "machine"],
             "modem_files": [f for f in traced[(m, t)]["files"] if part_of(f) == "modem"]} for c, m, t in claims]
    return {"rows": rows, "counts": dict(collections.Counter(r["class"] for r in rows if r["outcome"] == "passed"))}


def wrong_machine_table(jobs: int = 4, time_limit: int = TIME_LIMIT) -> dict:
    """Every claim of the summary under each wrong machine: 'moves' when its test no longer passes under at least one,
    'stays' when it passes under all."""
    claims = summary_claims()
    todo = sorted({(m, t) for _c, m, t in claims})
    got: dict = {mt: {} for mt in todo}
    for name, setting in WRONG_MACHINES.items():
        with cf.ThreadPoolExecutor(jobs) as ex:
            for mt, g in zip(todo, ex.map(lambda mt: trace(mt[0], mt[1], time_limit, setting), todo)):
                got[mt][name] = {"outcome": g["outcome"], "said": g["said"][:200]}
                print(f"{g['outcome']:16s} {name[:20]:20s} {mt[0]}.{mt[1]}", flush=True)
    rows = [{"claim": c, "module": m, "test": t, "under": got[(m, t)],
             "verdict": "stays" if all(v["outcome"] == "passed" for v in got[(m, t)].values()) else "moves"}
            for c, m, t in claims]
    return {"machines": WRONG_MACHINES, "rows": rows, "counts": dict(collections.Counter(r["verdict"] for r in rows))}


def table(jobs: int = 4, time_limit: int = TIME_LIMIT) -> dict:
    """Every reached or partly reached established result with its tests' classes, and the counts."""
    est = established_tests()
    todo = sorted({t for v in est.values() for t in v["tests"]})
    traced: dict[tuple[str, str], dict] = {}
    with cf.ThreadPoolExecutor(jobs) as ex:
        for (module, test), got in zip(todo, ex.map(lambda mt: trace(mt[0], mt[1], time_limit), todo)):
            traced[(module, test)] = got
            print(f"{class_of(got['parts']) if got['outcome'] == 'passed' else got['outcome']:9s} {module}.{test}", flush=True)
    rows, counts = [], {s: collections.Counter() for s in REACHED}
    for i, v in est.items():
        ran = [traced[tuple(t)] for t in v["tests"]]
        good = [g for g in ran if g["outcome"] == "passed"]
        if not v["tests"]:
            cls = "no test: " + v["evidence"]
        elif not good:
            cls = "no passing test"
        else:
            # a result is as deep as its deepest test: one test on the machine is enough to say it is run there
            cls = next(c for c in ORDER if any(class_of(g["parts"]) == c for g in good))
        counts[v["state"]][cls] += 1
        rows.append({"id": i, "name": v["name"], "state": v["state"], "class": cls,
                     "tests": [{"module": g["module"], "test": g["test"], "outcome": g["outcome"],
                                "class": class_of(g["parts"]), "parts": g["parts"]} for g in ran]})
    return {"rows": rows, "counts": {s: dict(c) for s, c in counts.items()}, "tests_traced": len(todo)}


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("module", nargs="?")
    ap.add_argument("test", nargs="?")
    ap.add_argument("--out")
    ap.add_argument("--wrong", action="store_true", help="the summary's claims under machines that are not ours")
    ap.add_argument("--claims", action="store_true", help="the summary's claims instead of the established results")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--time-limit", type=int, default=TIME_LIMIT)
    a = ap.parse_args()
    if a.module and a.test:
        got = trace(a.module, a.test, a.time_limit)
        got.pop("functions")
        print(json.dumps(dict(got, **{"class": class_of(got["parts"])}), indent=1))
        return 0
    t = (wrong_machine_table(a.jobs, a.time_limit) if a.wrong else claims_table(a.jobs, a.time_limit) if a.claims
         else table(a.jobs, a.time_limit))
    if a.out:
        with open(a.out, "w", encoding="utf-8") as f:
            json.dump(t, f, indent=1, ensure_ascii=False)
    print(json.dumps(t["counts"]))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
