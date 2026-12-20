#!/usr/bin/env python3
"""commit: make a commit the way the method's rules say (rules 6 and 7 of procedure/rules.toml).

    python tools/commit.py "message" [paths...]     add the paths (if given) and commit them, or commit what is staged
    python tools/commit.py --dry-run "message" [paths...]
    python tools/commit.py --no-tests "message" [paths...]

  * the author and committer are the author of CITATION.cff with the public address (rule 7);
  * a message with an attribution trailer or a generated-with line is refused, and so is an empty one (rule 7);
  * a run folder from 2700 in the commit must have its lab notes' sections: searched first, predictions before
    results, results, slips (rule 6; tools/procedure.py reads them);
  * before committing a package change, runs touched tests (tools/touched_tests.py) in parallel and refuses if any
    fail; --no-tests skips them with a warning and records [--no-tests] in the commit message (rule 6);
  * after a commit that touches src/python/physics, tools/targets_watch.py --fast runs and its last line is printed;
    a REACHED or an ERROR is shown loudly and the exit code is 1 (rule 6).
Nothing is pushed.
"""
from __future__ import annotations

import concurrent.futures
import contextlib
import fcntl
import signal
import os
import re
import signal
import subprocess
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import procedure  # noqa: E402
import touched_tests  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
ADDRESS = "physics@misera.org"            # the public contact address (CONTRIBUTING.md)
PACKAGE = "src/python/physics/"
DEFAULT_MAX_WORKERS = 4
WORKERS_ENV = "PHYSICS_COMMIT_WORKERS"

# An attribution trailer, a generated-with line, the robot mark. The trailer's word is built in two pieces, as
# tools/check_forbidden.py builds its own list: written whole, this file would trip the list it holds to.
SIGNATURE = re.compile(r"(?im)^\s*co-auth" + r"ored-by\s*:|^\W*generated with\b|\U0001F916")


def refusals(message: str) -> list[str]:
    """Why a commit message is refused: empty, or carrying a signature (rule 7). An empty list lets it through."""
    if not message.strip():
        return ["an empty message"]
    return [f"a signature: {m.group(0).strip()!r}" for m in SIGNATURE.finditer(message)]


def author() -> tuple[str, str]:
    """(name, address): the first author of CITATION.cff, given names then family names, and the public address."""
    cff = (ROOT / "CITATION.cff").read_text()
    given = re.search(r"(?m)^\s*-?\s*given-names:\s*(\S.*?)\s*$", cff)
    family = re.search(r"(?m)^\s*-?\s*family-names:\s*(\S.*?)\s*$", cff)
    if not (given and family):
        raise SystemExit("commit: CITATION.cff names no author")
    return f"{given.group(1)} {family.group(1)}", ADDRESS


def touches_package(paths: list[str]) -> bool:
    return any(p.startswith(PACKAGE) for p in paths)


def watch_command() -> list[str]:
    return [sys.executable, "tools/targets_watch.py", "--fast"]


def is_loud(line: str) -> bool:
    """A watch line that reports a reached target or an error: a count of REACHED or ERROR above nought (either order
    of word and count), or the word alone."""
    counts = re.findall(r"\b(?:REACHED|ERROR)\b\s*(\d+)|(\d+)\s+(?:REACHED|ERROR)\b", line)
    if counts:
        return any(int(a or b) > 0 for a, b in counts)
    return "REACHED" in line or "ERROR" in line


def lab_notes_gaps(paths: list[str]) -> list[str]:
    """The runs from 2700 among the paths whose lab notes lack a section."""
    out: list[str] = []
    for run in sorted({n for n in (procedure.run_number(p) for p in paths) if n is not None}):
        if run < procedure.FIRST_CHECKED_RUN:
            continue
        notes = ROOT / "sims" / f"run{run}" / "lab_notes.md"
        lack = ["lab_notes.md"] if not notes.is_file() else procedure.lab_notes_missing(notes.read_text())
        if lack:
            out.append(f"run{run}: lacks {', '.join(lack)}")
    return out


def _git(*args: str, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
    return subprocess.run(["git", "-C", str(ROOT), *args], capture_output=True, text=True, env=env)


MODULE_TIMEOUT = 1200   # seconds: a touched test module that runs longer has hung; it is stopped and counts as failed


def _top_level_number(mod: str, src: Path, name: str) -> int | float | None:
    """A module's own `<name> = <number>` at its top level, read by ast without importing it; None if it has none."""
    import ast
    path = Path(src) / (mod.replace(".", "/") + ".py")
    try:
        tree = ast.parse(path.read_text(encoding="utf-8"))
    except (OSError, SyntaxError):
        return None
    for node in tree.body:
        if (isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name)
                and node.targets[0].id == name and isinstance(node.value, ast.Constant)
                and isinstance(node.value.value, (int, float)) and not isinstance(node.value.value, bool)):
            return node.value.value
    return None


def module_time_limit(mod: str, src: Path) -> float:
    """A module's time limit: its own `TIME_LIMIT = <seconds>` at the top level (a slow sweep, not a hung one), else
    MODULE_TIMEOUT."""
    v = _top_level_number(mod, src, "TIME_LIMIT")
    return MODULE_TIMEOUT if v is None else float(v)


LEVELS = (1, 2)


def module_level(mod: str, src: Path) -> int:
    """A module's level (procedure, rule 6): its own `LEVEL = 2` at the top level (every measured table whole, run
    before publishing), else 1 (the laws, the guards and the pins into each slow table: every train)."""
    v = _top_level_number(mod, src, "LEVEL")
    return int(v) if v in LEVELS else 1


def _run_one_test(task: tuple[str, str, str], timeout: float | None = None) -> tuple[str, int, float, str]:
    """Run one test module via python -m <module> inside <root> with <src_dir> first on PYTHONPATH."""
    mod, root_s, src_s = task
    if timeout is None:
        timeout = module_time_limit(mod, Path(src_s))
    env = dict(os.environ)
    prev = env.get("PYTHONPATH", "")
    env["PYTHONPATH"] = f"{src_s}{os.pathsep}{prev}" if prev else src_s
    t0 = time.perf_counter()
    proc = subprocess.Popen([sys.executable, "-m", mod], cwd=root_s, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, text=True, start_new_session=True)
    try:
        out, err = proc.communicate(timeout=timeout)
        rc = proc.returncode
    except subprocess.TimeoutExpired:
        # a hung module (and everything it started) is stopped, so the commit and its lock never wait for ever
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        out, err = proc.communicate()
        rc, err = 124, (err or "") + f"\ncommit: {mod} stopped after {timeout:.0f} s (hung, or slower than its TIME_LIMIT)"
    dt = time.perf_counter() - t0
    return mod, rc, dt, ((out or "") + (err or "")).strip()


LOCK = Path.home() / ".cache" / "physics-commit-tests.lock"


LOCK_HELD_ENV = "PHYSICS_TEST_LOCK_HELD"


@contextlib.contextmanager
def machine_test_lock(path: Path = LOCK, wait_note: bool = True, holder: str = ""):
    """One commit's touched tests at a time on this machine, whatever the checkout (the owner, 16 Dec: ten agents and no
    progress): each commit already uses every core, so commits that test at once only fight; the next waits its turn."""
    held = os.environ.get(LOCK_HELD_ENV, "")
    if held == str(path.resolve()):          # started by the holder's own tests (test_touched runs commits): no wait
        yield
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "a+") as fh:
        try:
            fcntl.flock(fh, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            if wait_note:
                fh.seek(0)
                who = fh.read().strip() or "another commit"
                print(f"commit: waiting for {who} (one commit tests at a time on this machine)", flush=True)
            fcntl.flock(fh, fcntl.LOCK_EX)
        fh.seek(0)
        fh.truncate()
        fh.write(f"pid {os.getpid()}, {holder or 'a commit'}, since {time.strftime('%H:%M:%S')}\n")
        fh.flush()
        before = os.environ.get(LOCK_HELD_ENV)
        os.environ[LOCK_HELD_ENV] = str(path.resolve())     # children inherit it
        try:
            yield
        finally:
            if before is None:
                os.environ.pop(LOCK_HELD_ENV, None)
            else:
                os.environ[LOCK_HELD_ENV] = before
            fcntl.flock(fh, fcntl.LOCK_UN)


def run_touched_tests(modules: list[str], root: Path = ROOT, workers: int | None = None) -> list[tuple[str, int, float, str]]:
    """Run touched test modules in parallel workers (as targets_watch does)."""
def effective_workers(n_tasks: int, workers: int | None = None) -> int:
    """Worker count for touched tests: explicit argument, then PHYSICS_COMMIT_WORKERS env, else min(cpus, 4)."""
    if n_tasks <= 0:
        return 1
    if workers is not None:
        cap = max(1, workers)
    else:
        raw = os.environ.get(WORKERS_ENV, "").strip()
        if raw.isdigit() and int(raw) > 0:
            cap = int(raw)
        else:
            cap = min(os.cpu_count() or 1, DEFAULT_MAX_WORKERS)
    return min(n_tasks, cap) or 1


def run_touched_tests(
    modules: list[str],
    root: Path = ROOT,
    workers: int | None = None,
    cache_dir: Path | None = None,
    use_cache: bool = True,
) -> list[tuple[str, int, float, str]]:
    """Run touched test modules in parallel workers, skipping modules whose content hash already passed."""
    if not modules:
        return []
    caching = use_cache and os.environ.get("PHYSICS_NO_DISK_CACHE", "") != "1"
    passes: dict[str, str] = {}
    hashes: dict[str, str] = {}
    cache_file: Path | None = None
    results_by_mod: dict[str, tuple[str, int, float, str]] = {}

    if caching:
        cache_file = touched_tests.pass_cache_path(root=root, cache_dir=cache_dir)
        passes = touched_tests.load_pass_cache(cache_file)
        fwd = touched_tests.forward_import_graph(root=root)
        for m in modules:
            h = touched_tests.test_content_hash(m, root=root, fwd_graph=fwd)
            hashes[m] = h
            if passes.get(m) == h:
                results_by_mod[m] = (m, 0, 0.0, "cached pass")

    to_run = [m for m in modules if m not in results_by_mod]
    if to_run:
        src_s = str(root / "src" / "python")
        root_s = str(root)
        tasks = [(m, root_s, src_s) for m in to_run]
        w = effective_workers(len(tasks), workers)
        if w > 1:
            try:
                with concurrent.futures.ProcessPoolExecutor(max_workers=w) as pool:
                    ran = list(pool.map(_run_one_test, tasks))
            except (OSError, PermissionError):
                ran = [_run_one_test(t) for t in tasks]
        else:
            ran = [_run_one_test(t) for t in tasks]
        changed_cache = False
        for res in ran:
            mod, rc, _dt, _out = res
            results_by_mod[mod] = res
            if caching and rc == 0 and mod in hashes:
                passes[mod] = hashes[mod]
                changed_cache = True
        if caching and changed_cache and cache_file is not None:
            touched_tests.save_pass_cache(cache_file, passes)

    return [results_by_mod[m] for m in modules]


def untested_since(refs: str, staged: list[str], cwd: Path | None = None) -> list[str]:
    """The staged paths whose content differs from every tree in `refs` (comma-separated; for a merge, both parents):
    a file that equals one side's was tested there, so only what the merge itself made new needs its touched tests
    (the owner, 16 Dec: another agent had run more of them)."""
    differ = None
    for ref in refs.split(","):
        r = subprocess.run(["git", "diff", "--cached", "--name-only", ref], capture_output=True, text=True, cwd=cwd or ROOT)
        names = set(r.stdout.split())
        differ = names if differ is None else differ & names
    return [p for p in staged if p in (differ or set())]


def main(argv: list[str]) -> int:
    dry = "--dry-run" in argv
    no_tests = "--no-tests" in argv
    tested_at = next((a.split("=", 1)[1] for a in argv if a.startswith("--tested-at=")), None)
    args = [a for a in argv if a not in ("--dry-run", "--no-tests") and not a.startswith("--tested-at=")]
    unknown = [a for a in args if a.startswith("--")]
    if unknown:
        print(f"commit: unknown option {', '.join(unknown)}; the options are --dry-run, --no-tests, --tested-at=REF[,REF]")
        print(__doc__)
        return 2
    if not args:
        print(__doc__)
        return 2
    message, paths = args[0], args[1:]
    why = refusals(message)
    if why:
        print("commit: refused, the message carries " + "; ".join(why))
        return 2
    if paths and not dry:
        added = _git("add", "--", *paths)
        if added.returncode:
            print(added.stderr.strip())
            return 2
    staged = _git("diff", "--cached", "--name-only", *(["--", *paths] if paths else [])).stdout.split()
    if dry and paths:
        staged = sorted(set(staged) | set(paths))
    if not staged:
        print("commit: nothing staged")
        return 2
    gaps = lab_notes_gaps(staged)
    if gaps:
        print("commit: refused, lab notes incomplete (rule 6): " + "; ".join(gaps))
        return 2
    name, email = author()
    if dry:
        print(f"commit (dry run): {len(staged)} path(s) as {name} <{email}>; watch: {touches_package(staged)}")
        if touches_package(staged):
            touched = touched_tests.touched_for_working_tree(paths=staged, root=ROOT)
            print(f"touched tests ({len(touched)}): {', '.join(touched) if touched else 'none'}")
        return 0
    commit_msg = message
    to_test = untested_since(tested_at, staged) if tested_at else staged
    if tested_at:
        print(f"commit: {len(staged) - len(to_test)} of {len(staged)} path(s) as tested at {tested_at}; testing the other {len(to_test)}", flush=True)
    touched_pre = touched_tests.touched_for_working_tree(paths=to_test, root=ROOT) if to_test and touches_package(to_test) else []
    if touched_pre:
        if no_tests:
            print(f"commit: WARNING --no-tests set; skipping {len(touched_pre)} touched test(s): {', '.join(touched_pre)}")
            commit_msg = f"{message}\n\n[--no-tests]" if "\n" in message else f"{message} [--no-tests]"
        else:
            workers = effective_workers(len(touched_pre))
            with machine_test_lock(holder=repr(message.splitlines()[0][:70])):
                print(f"commit: running {len(touched_pre)} touched test(s) (up to {workers} workers): {', '.join(touched_pre)}", flush=True)
                t0 = time.perf_counter()
                results = run_touched_tests(touched_pre, root=ROOT, workers=workers)
                wall = time.perf_counter() - t0
            failed = [r for r in results if r[1] != 0]
            cached = sum(1 for _m, rc, dt, out in results if rc == 0 and dt == 0.0 and out == "cached pass")
            print(f"commit: touched tests: {len(touched_pre) - len(failed)}/{len(touched_pre)} passed in {wall:.2f}s ({workers} workers, {cached} cached)", flush=True)
            if failed:
                bar = "!" * 100
                print(bar)
                for mod, rc, dt, out in failed:
                    tail = "\n".join(out.splitlines()[-15:]) if out else "(no output)"
                    print(f"FAIL {mod} (exit {rc}, {dt:.2f}s):\n{tail}")
                print(bar)
                print(f"commit: refused, {len(failed)} touched test(s) failed (use --no-tests to override)")
                return 1
    env = {**os.environ, "GIT_AUTHOR_NAME": name, "GIT_AUTHOR_EMAIL": email,
           "GIT_COMMITTER_NAME": name, "GIT_COMMITTER_EMAIL": email}
    done = _git("commit", "-m", commit_msg, *(["--", *paths] if paths else []), env=env)
    print((done.stdout + done.stderr).strip())
    if done.returncode:
        return done.returncode
    changed = _git("diff-tree", "--no-commit-id", "--name-only", "-r", "HEAD").stdout.split()
    if not touches_package(changed):
        return 0
    touched = touched_tests.touched_for_commit("HEAD", root=ROOT)
    print(f"commit: touched tests ({len(touched)}): {', '.join(touched) if touched else 'none'}")
    print("commit: the package changed; running the targets watch (rule 6) ...", flush=True)
    watch = subprocess.run(watch_command(), cwd=ROOT, capture_output=True, text=True)
    lines = [x for x in (watch.stdout + watch.stderr).splitlines() if x.strip()]
    last = lines[-1] if lines else "(the watch printed nothing)"
    if watch.returncode == -signal.SIGTERM:
        print("commit: the targets watch was ended by a later commit's watch, which checks a later tree")
        return 0
    if watch.returncode or is_loud(last):
        bar = "!" * 100
        print(f"{bar}\n{chr(10).join(x for x in lines if 'REACHED' in x or 'ERROR' in x) or last}\n{bar}")
        return 1
    print(last)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
