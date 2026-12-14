"""Run every test the suite skips as slow (SLOW lists, CORE_SLOW=1), each in its own process, three at a time, with a
time limit; write ok / FAIL / TIMEOUT and seconds to slow.txt (run 2445)."""
import importlib, os, pkgutil, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
import physics.tests as T

jobs = []
for m in pkgutil.walk_packages(T.__path__, "physics.tests."):
    try:
        mod = importlib.import_module(m.name)
    except Exception:
        continue
    for name in getattr(mod, "SLOW", []):
        jobs.append((m.name, name))
jobs.append(("physics.tests.test_paper", "test_sharing_a_modem"))

def run(job):
    mod, name = job
    t0 = time.time()
    code = f"import {mod} as m; r = m.{name}(); print('RESULT', r)"
    try:
        p = subprocess.run([sys.executable, "-c", code], capture_output=True, text=True, timeout=1800,
                           env={**os.environ, "CORE_SLOW": "1"})
        mark = "ok" if p.returncode == 0 else "FAIL"
        if "RESULT skip" in p.stdout: mark = "skip"
        tail = (p.stderr.strip().splitlines() or [""])[-1][:300]
    except subprocess.TimeoutExpired:
        mark, tail = "TIMEOUT", "over 1800 s"
    line = f"{mark:7s} {time.time() - t0:7.1f}s  {mod}.{name}  {tail if mark != 'ok' else ''}"
    print(line, flush=True)
    return line

with ThreadPoolExecutor(3) as ex:
    lines = list(ex.map(run, jobs))
open(os.path.join(os.path.dirname(__file__), "slow.txt"), "w").write("\n".join(lines) + "\n")
