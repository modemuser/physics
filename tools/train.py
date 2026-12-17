#!/usr/bin/env python3
"""The merge train (rule 6): land every waiting branch at once, testing the combined change once.

    python tools/train.py                    # every branch named train/*, oldest first, onto cloud
    python tools/train.py train/a train/b    # these, in this order
    python tools/train.py --dry-run          # assemble and test, do not land
    python tools/train.py --level 2          # also the level-2 modules (every measured table whole)

A run commits its work on its own branch train/<run> with plain git (no tests). The train merges the branches onto
the base in a worktree of its own, runs the touched tests of the whole change ONCE (pass cache, at most 4 workers, a
hung module stopped), and fast-forwards the base. A red test drops only the branches whose own change touches it; a
branch that conflicts waits; the rest land. A landed branch is deleted. Nothing is pushed.

Levels (rule 6): the train runs the touched modules of level 1 (the laws, the guards, the pins into each slow table);
with --level 2 also those that state LEVEL = 2 (every measured table whole). A module it skips is named with its level
in the output, never silently, and is not run, so the pass cache never records it as passed."""
from __future__ import annotations

import dataclasses
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Callable

ROOT = Path(__file__).resolve().parent.parent
Touched = Callable[[list[str], Path], list[str]]
Run = Callable[[list[str], Path], set[str]]
LevelOf = Callable[[str, Path], int]


@dataclasses.dataclass
class Ride:
    tip: str = ""
    landed: list[str] = dataclasses.field(default_factory=list)
    dropped: dict[str, str] = dataclasses.field(default_factory=dict)
    ran: list[str] = dataclasses.field(default_factory=list)
    skipped: dict[str, int] = dataclasses.field(default_factory=dict)     # module: its level, above the train's


def _author() -> str:
    """The commit author's name, as CITATION.cff gives it (given names, then family names)."""
    cff = (ROOT / "CITATION.cff").read_text(encoding="utf-8")
    given, family = (re.search(rf"{k}-names:\s*(.+)", cff).group(1).strip() for k in ("given", "family"))
    return f"{given} {family}"


def _git(cwd: Path, *args: str, check: bool = True) -> subprocess.CompletedProcess[str]:
    return subprocess.run(["git", "-c", f"user.name={_author()}", "-c", "user.email=physics@misera.org", *args],
                          cwd=cwd, capture_output=True, text=True, check=check)


def _changed(cwd: Path, a: str, b: str) -> list[str]:
    return _git(cwd, "diff", "--name-only", a, b).stdout.split()


def _assemble(wt: Path, base: str, branches: list[str], ride: Ride) -> list[str]:
    """Merge each branch in order onto base in wt; a conflicting branch is set aside. Returns the branches in."""
    _git(wt, "checkout", "-q", "--detach", base)
    inside = []
    for br in branches:
        r = _git(wt, "merge", "--no-ff", "--no-edit", "-q", br, check=False)
        if r.returncode != 0:
            _git(wt, "merge", "--abort", check=False)
            ride.dropped[br] = "conflict: " + " ".join(_git(wt, "diff", "--name-only", "--diff-filter=U").stdout.split()
                                                       or [(r.stdout + r.stderr).strip()[:200]])
        else:
            inside.append(br)
    return inside


def _module_level(mod: str, root: Path) -> int:
    sys.path.insert(0, str(ROOT / "tools"))
    import commit  # noqa: PLC0415
    return commit.module_level(mod, root / "src" / "python")


def by_level(mods: list[str], root: Path, level: int, level_of: LevelOf = _module_level) -> tuple[list[str], dict[str, int]]:
    """(the modules of level <= level, {each other module: its level})."""
    keep, skipped = [], {}
    for m in mods:
        lv = level_of(m, root)
        if lv <= level:
            keep.append(m)
        else:
            skipped[m] = lv
    return keep, skipped


def ride(base: str, branches: list[str], repo: Path, touched: Touched, run: Run, land: bool = True, level: int = 1,
         level_of: LevelOf = _module_level) -> Ride:
    out = Ride()
    base_sha = _git(repo, "rev-parse", base).stdout.strip()
    passed: set[str] = set()
    with tempfile.TemporaryDirectory(prefix="train-") as d:
        wt = Path(d) / "wt"
        _git(repo, "worktree", "add", "-q", "--detach", str(wt), base_sha)
        try:
            cars = _assemble(wt, base_sha, branches, out)
            while True:
                tip = _git(wt, "rev-parse", "HEAD").stdout.strip()
                mods, skipped = by_level([m for m in touched(_changed(wt, base_sha, tip), wt) if m not in passed],
                                         wt, level, level_of)
                new = {m: lv for m, lv in skipped.items() if m not in out.skipped}
                if new:
                    print(f"train: level {level} skips {len(new)} touched module(s) of a higher level (--level "
                          f"{max(new.values())} runs them): " + ", ".join(f"{m} (level {lv})" for m, lv in sorted(new.items())),
                          flush=True)
                out.skipped.update(skipped)
                failed = run(mods, wt) if mods else set()
                out.ran += mods
                passed |= set(mods) - failed
                if not failed:
                    break
                guilty = [br for br in cars if set(touched(_changed(wt, base_sha, br), wt)) & failed]
                if not guilty:      # red on its own, whatever the train carries: nothing lands
                    for br in cars:
                        out.dropped[br] = "red not of the train's making: " + ", ".join(sorted(failed))
                    cars = []
                    tip = base_sha
                    break
                for br in guilty:
                    out.dropped[br] = "red: " + ", ".join(sorted(set(touched(_changed(wt, base_sha, br), wt)) & failed))
                cars = _assemble(wt, base_sha, [b for b in cars if b not in guilty], out)
            out.tip, out.landed = tip, cars
        finally:
            _git(repo, "worktree", "remove", "--force", str(wt), check=False)
    if land and out.landed:
        _land(repo, base, out)
    return out


def _land(repo: Path, base: str, out: Ride) -> None:
    """Fast-forward base: by merge in the checkout that has base checked out, else by moving the ref."""
    wts = _git(repo, "worktree", "list", "--porcelain").stdout.split("\n\n")
    holder = next((Path(w.split("\n")[0].split(" ", 1)[1]) for w in wts if f"branch refs/heads/{base}" in w), None)
    if holder is not None:
        # a run's working copy left in the shared checkout, equal to what the train carries, is no conflict: stage it
        # so the fast-forward keeps it; a copy that differs (someone's work in progress) stops the landing
        dirty = set(_git(holder, "diff", "--name-only").stdout.split())
        for path in sorted(dirty & set(_changed(holder, "HEAD", out.tip))):
            blob = _git(holder, "hash-object", "--", path, check=False).stdout.strip()
            if blob and blob == _git(holder, "rev-parse", f"{out.tip}:{path}", check=False).stdout.strip():
                _git(holder, "add", "--", path)
        r = _git(holder, "merge", "--ff-only", "-q", out.tip, check=False)
        if r.returncode != 0:
            raise SystemExit(f"train: tested tip {out.tip} not landed: could not fast-forward {base} in {holder}: {(r.stdout + r.stderr).strip()}")
    else:
        _git(repo, "update-ref", f"refs/heads/{base}", out.tip)
    for br in out.landed:
        _git(repo, "branch", "-D", br, check=False)


def _real_touched(base_sha: str) -> Touched:
    sys.path.insert(0, str(ROOT / "tools"))
    import touched_tests  # noqa: PLC0415

    def touched(paths: list[str], root: Path) -> list[str]:
        diff = _git(root, "diff", base_sha, "HEAD", "--", *paths).stdout if paths else ""
        return touched_tests.touched_for_files(paths, diff, root=root) if paths else []
    return touched


def _real_run(mods: list[str], root: Path) -> set[str]:
    sys.path.insert(0, str(ROOT / "tools"))
    import commit  # noqa: PLC0415
    with commit.machine_test_lock(holder="the merge train"):
        print(f"train: running {len(mods)} touched test(s) once for the whole train", flush=True)
        results = commit.run_touched_tests(mods, root=root)
    bad = {m for m, rc, _dt, _o in results if rc != 0}
    for m, rc, dt, o in results:
        if rc != 0:
            print(f"train: RED {m} ({dt:.0f} s)\n" + "\n".join(o.splitlines()[-8:]), flush=True)
    return bad


def main(argv: list[str]) -> int:
    dry = "--dry-run" in argv
    level = 1
    if "--level" in argv:
        i = argv.index("--level")
        try:
            level = int(argv[i + 1])
        except (IndexError, ValueError):
            print("train: --level takes 1 or 2")
            return 2
        argv = argv[:i] + argv[i + 2:]
    names = [a for a in argv if not a.startswith("--")]
    base = "cloud"
    if not names:
        fmt = "%(committerdate:unix) %(refname:short)"
        rows = _git(ROOT, "for-each-ref", f"--format={fmt}", "refs/heads/train/").stdout.split("\n")
        names = [r.split(" ", 1)[1] for r in sorted(x for x in rows if x)]
    if not names:
        print("train: no branch waiting")
        return 0
    base_sha = _git(ROOT, "rev-parse", base).stdout.strip()
    print(f"train: {len(names)} car(s) onto {base} {base_sha[:8]}: {', '.join(names)}", flush=True)
    out = ride(base, names, ROOT, _real_touched(base_sha), _real_run, land=not dry, level=level)
    print(f"train: landed {len(out.landed)}: {', '.join(out.landed) or '-'}; tip {out.tip[:8]}"
          + (" (dry run, not landed)" if dry else ""))
    if out.skipped:
        print(f"train: not run at level {level}: " + ", ".join(f"{m} (level {lv})" for m, lv in sorted(out.skipped.items())))
    for br, why in out.dropped.items():
        print(f"train: WAITS {br}: {why}")
    return 0 if not out.dropped else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
