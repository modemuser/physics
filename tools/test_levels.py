"""Two levels of tests (procedure, rule 6, the owner, 16 Dec): 1, every train: the laws, the guards and fixed pins into every
slow measured table (a few points that pin it, each with its measured value and source); 2, before publishing or to see
what moved: every measured table whole (NIST, IAEA, PDG, CODATA). A module states `LEVEL = 2` at its top level, with
the reason in a comment on the same line; no LEVEL is level 1.

    python tools/test_levels.py
"""
from __future__ import annotations

import contextlib
import io
import pathlib
import subprocess
import sys
import tempfile

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import commit  # noqa: E402
import levels  # noqa: E402
import train  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parents[1]


def _src(d: str, files: dict[str, str]) -> pathlib.Path:
    src = pathlib.Path(d, "src")
    for name, text in files.items():
        p = src / (name.replace(".", "/") + ".py")
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)
    return src


def test_module_level_reads_level_and_defaults_to_one() -> None:
    with tempfile.TemporaryDirectory() as d:
        src = _src(d, {"a": "x = 1\n", "b": "LEVEL = 2  # a table whole\n", "c": "TIME_LIMIT = 60\nLEVEL = 2  # whole\n",
                       "e": "def f():\n    LEVEL = 2\n"})
        assert commit.module_level("a", src) == 1
        assert commit.module_level("b", src) == 2
        assert commit.module_level("c", src) == 2 and commit.module_time_limit("c", src) == 60.0
        assert commit.module_level("e", src) == 1, "only a top-level LEVEL counts"
        assert commit.module_level("missing", src) == 1


def _git(repo: pathlib.Path, *args: str) -> str:
    return subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@t", *args], cwd=repo, check=True,
                          capture_output=True, text=True).stdout.strip()


def _repo(d: str) -> pathlib.Path:
    repo = pathlib.Path(d, "r")
    repo.mkdir()
    _git(repo, "init", "-q", "-b", "cloud")
    for f in ("a.py", "b.py", "c.py"):
        (repo / f).write_text("x = 1\n")
    _git(repo, "add", ".")
    _git(repo, "commit", "-qm", "base")
    _git(repo, "checkout", "-q", "-b", "train/one", "cloud")
    for f in ("a.py", "b.py", "c.py"):
        (repo / f).write_text("x = 2\n")
    _git(repo, "commit", "-qam", "one")
    _git(repo, "checkout", "-q", "cloud")
    return repo


LEVELS = {"a.py": 1, "b.py": 2, "c.py": 2}


def _ride(level: int | None) -> tuple[train.Ride, list[list[str]], str]:
    with tempfile.TemporaryDirectory() as d:
        repo = _repo(d)
        runs: list[list[str]] = []

        def run(mods: list[str], root: pathlib.Path) -> set[str]:
            runs.append(sorted(mods))
            return set()

        buf = io.StringIO()
        kw = {} if level is None else {"level": level}
        with contextlib.redirect_stdout(buf):
            out = train.ride("cloud", ["train/one"], repo, touched=lambda paths, root: sorted(paths), run=run,
                             land=False, level_of=lambda m, root: LEVELS[m], **kw)
        return out, runs, buf.getvalue()


def test_the_train_runs_level_one_by_default_and_names_what_it_skips() -> None:
    out, runs, said = _ride(None)
    assert runs == [["a.py"]], runs
    assert out.skipped == {"b.py": 2, "c.py": 2}, out.skipped
    assert "b.py" not in out.ran and "c.py" not in out.ran, "a skipped module is not counted as run"
    for m, lv in out.skipped.items():
        assert f"{m} (level {lv})" in said, said


def test_the_train_with_level_2_runs_every_level() -> None:
    out, runs, said = _ride(2)
    assert runs == [["a.py", "b.py", "c.py"]] and out.skipped == {} and "skips" not in said, (runs, out.skipped)


def test_the_pass_cache_never_records_a_skipped_module() -> None:
    # the real runner: a level-2 module skipped by the train is not handed to commit.run_touched_tests at all, so its
    # pass cache has no line for it; a level-1 module that passed has one
    with tempfile.TemporaryDirectory() as d:
        root = pathlib.Path(d)
        pkg = root / "src" / "python"
        pkg.mkdir(parents=True)
        (pkg / "one.py").write_text("x = 1\n")
        (pkg / "two.py").write_text("LEVEL = 2  # a table whole\n")
        cache = root / "cache"
        ran: list[str] = []
        real = commit.run_touched_tests

        def run(mods: list[str], r: pathlib.Path) -> set[str]:
            ran.extend(mods)
            res = real(mods, root=r, workers=1, cache_dir=cache)
            return {m for m, rc, _dt, _o in res if rc}

        keep, skipped = train.by_level(["one", "two"], root, 1)
        assert keep == ["one"] and skipped == {"two": 2}, (keep, skipped)
        run(keep, root)
        text = "".join(p.read_text() for p in cache.rglob("*") if p.is_file())
        assert ran == ["one"] and "one" in text and "two" not in text, (ran, text)


def test_levels_list_names_every_level_two_module_with_a_reason() -> None:
    declared = levels.declared()
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        assert levels.main(["--list"]) == 0
    listed = buf.getvalue()
    assert declared, "no module declares a level above 1"
    for mod, (lv, why) in declared.items():
        assert lv == 2, (mod, lv)
        assert why.strip(), f"{mod}: LEVEL = {lv} with no reason in a comment on its line"
        assert mod in listed and f"L{lv}" in listed, (mod, listed[:500])


def test_every_level_line_states_why() -> None:
    # read the lines themselves, not levels.py's reading: a LEVEL line with no comment is refused
    bad = []
    for f in sorted((ROOT / "src" / "python" / "physics" / "tests").rglob("test_*.py")):
        for line in f.read_text().splitlines():
            if line.split("=")[0].strip() == "LEVEL":
                code, _, why = line.partition("#")
                if not why.strip() or code.split("=")[1].strip() not in ("1", "2"):
                    bad.append(f"{f.relative_to(ROOT)}: {line}")
    assert not bad, bad


def _pins_of(f: pathlib.Path) -> str | None:
    import ast
    for node in ast.parse(f.read_text(encoding="utf-8")).body:
        if (isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name)
                and node.targets[0].id == "PINS_OF" and isinstance(node.value, ast.Constant)):
            return str(node.value.value)
    return None


def test_every_level_two_table_has_level_one_pins_and_every_pin_module_names_one() -> None:
    # rule 6: a table that runs whole only at level 2 keeps fixed pins at level 1 (a module beside it whose PINS_OF names
    # it), and a pin module names an existing level-2 table; the pins themselves are level 1
    tests = ROOT / "src" / "python" / "physics" / "tests"
    files = {f.stem: f for f in tests.rglob("test_*.py")}
    two = {mod.rsplit(".", 1)[1] for mod, (lv, _why) in levels.declared(tests).items() if lv == 2}
    pins = {stem: p for stem, f in files.items() if (p := _pins_of(f))}
    bad = [f"{stem}: PINS_OF = {p!r} is not a level-2 module" for stem, p in sorted(pins.items()) if p not in two]
    bad += [f"{stem}: a pin module stands at level 2" for stem in sorted(pins) if stem in two]
    bad += [f"{stem}: pins {pins[stem]} from another folder" for stem in sorted(pins)
            if pins[stem] in files and files[pins[stem]].parent != files[stem].parent]
    bad += [f"{t}: level 2 with no pin module naming it" for t in sorted(two - set(pins.values()))]
    assert not bad, bad


def test_the_level_runner_writes_a_dated_summary() -> None:
    with tempfile.TemporaryDirectory() as d:
        out_dir = pathlib.Path(d)
        rows = [("physics.tests.a", 0, 1.0, "cached pass"), ("physics.tests.b", 1, 2.0, "boom\nlast line")]
        path = levels.write_summary(rows, level=1, skipped={"physics.tests.c": 2}, out_dir=out_dir, date="2026-12-16")
        assert path == out_dir / "2026-12-16-L1.txt", path
        text = path.read_text()
        assert "physics.tests.a" in text and "FAIL" in text and "physics.tests.c" in text and "level 2" in text, text


def main() -> int:
    for name, fn in sorted(globals().items()):
        if name.startswith("test_"):
            fn()
            print("ok", name)
    return 0


if __name__ == "__main__":
    sys.exit(main())
