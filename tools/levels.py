#!/usr/bin/env python3
"""levels: run every test module of level <= N on the current tree and write a dated summary (procedure, rule 6).

Two levels (the owner, 16 Dec): 1, every train: the laws, the guards and fixed pins into every slow measured table; 2, before
publishing or to see what moved: every measured table whole (NIST, IAEA, PDG, CODATA). A module states `LEVEL = 2` at
its top level with its reason in a comment on the same line (tools/test_levels.py checks it); no LEVEL is level 1.

    python tools/levels.py --level 2         # everything; summary in $HOME/.cache/physics/levels/<date>-L2.txt
    python tools/levels.py --level 1         # level 1 only
    python tools/levels.py --only 2          # the level-2 modules alone
    python tools/levels.py --list            # the modules that state a level above 1, with their reasons
    python tools/levels.py --level 2 --fresh # ignore the pass cache (a test that passed on the same inputs is not rerun)
    python tools/levels.py --level 2 -j 2    # workers (default PHYSICS_COMMIT_WORKERS, else 4)

It holds the machine's test lock (one tester at a time, as tools/commit.py and the train do). Exit 1 on any red.
"""
from __future__ import annotations

import argparse
import datetime
import pathlib
import re
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import commit  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parents[1]
SRC = ROOT / "src" / "python"
TESTS = SRC / "physics" / "tests"
OUT = pathlib.Path.home() / ".cache" / "physics" / "levels"
LEVEL_LINE = re.compile(r"^LEVEL\s*=\s*(\d+)\s*(?:#\s*(.*))?$")


def modules(tests: pathlib.Path = TESTS) -> list[str]:
    """Every test module under physics/tests, dotted."""
    return ["physics.tests." + ".".join(f.relative_to(tests).with_suffix("").parts)
            for f in sorted(tests.rglob("test_*.py"))]


def declared(tests: pathlib.Path = TESTS) -> dict[str, tuple[int, str]]:
    """{module: (level, the reason in the comment on its LEVEL line)} for every module that states a level above 1."""
    out = {}
    for f in sorted(tests.rglob("test_*.py")):
        for line in f.read_text(encoding="utf-8").splitlines():
            m = LEVEL_LINE.match(line)
            if m and int(m.group(1)) > 1:
                mod = "physics.tests." + ".".join(f.relative_to(tests).with_suffix("").parts)
                out[mod] = (int(m.group(1)), (m.group(2) or "").strip())
    return out


def write_summary(rows: list[tuple[str, int, float, str]], level: int, skipped: dict[str, int],
                  out_dir: pathlib.Path = OUT, date: str | None = None, only: bool = False) -> pathlib.Path:
    """The dated summary: one line a module (ok, cached, FAIL with its last lines), the counts, and what was left out."""
    date = date or datetime.date.today().isoformat()
    out_dir.mkdir(parents=True, exist_ok=True)
    path = out_dir / f"{date}-L{level}.txt"
    bad = [r for r in rows if r[1] != 0]
    lines = [f"levels: {'only' if only else '<='} level {level}, {date}, {len(rows)} modules: "
             f"{len(rows) - len(bad)} green, {len(bad)} red, {sum(1 for r in rows if r[3] == 'cached pass')} from the pass cache"]
    for mod, rc, dt, out in sorted(rows):
        mark = "ok" if rc == 0 else "FAIL"
        lines.append(f"{mark:<5} {mod}  {dt:7.1f}s" + ("  (cached)" if out == "cached pass" else ""))
        if rc:
            lines += ["      " + x for x in out.splitlines()[-8:]]
    if skipped:
        lines.append(f"not run ({len(skipped)}): " + ", ".join(f"{m} (level {lv})" for m, lv in sorted(skipped.items())))
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return path


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--level", type=int, choices=commit.LEVELS, default=1, help="run every module of level <= N")
    ap.add_argument("--only", type=int, choices=commit.LEVELS, help="run the modules of exactly this level")
    ap.add_argument("--list", action="store_true", help="list the modules that state a level above 1, with the reason")
    ap.add_argument("--fresh", action="store_true", help="do not use the pass cache")
    ap.add_argument("-j", type=int, default=None, help="workers")
    a = ap.parse_args(argv)
    if a.list:
        d = declared()
        for mod, (lv, why) in sorted(d.items()):
            print(f"L{lv}  {mod}  -- {why or '(NO REASON GIVEN)'}")
        print(f"{len(d)} modules above level 1")
        return 0
    level = a.only or a.level
    keep, skipped = [], {}
    for m in modules():
        lv = commit.module_level(m, SRC)
        if (lv == a.only) if a.only else (lv <= level):
            keep.append(m)
        else:
            skipped[m] = lv
    print(f"levels: {len(keep)} modules to run ({'only' if a.only else '<='} level {level}), {len(skipped)} left out",
          flush=True)
    with commit.machine_test_lock(holder=f"tools/levels.py --level {level}"):
        rows = commit.run_touched_tests(keep, root=ROOT, workers=a.j, use_cache=not a.fresh)
    path = write_summary(rows, level, skipped if not a.only else {}, only=bool(a.only))
    bad = [m for m, rc, _dt, _o in rows if rc]
    for m in bad:
        print(f"levels: RED {m}")
    print(f"levels: {len(rows) - len(bad)} green, {len(bad)} red; summary {path}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
