"""The merge train (rule 6): waiting branches are merged onto the base in one worktree, the touched tests of the whole
change run ONCE, a red test drops only the branches whose own change touches it, the rest land."""
from __future__ import annotations

import pathlib
import subprocess
import sys
import tempfile

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import train  # noqa: E402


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
    for br, f, text in (("train/one", "a.py", "x = 2\n"), ("train/two", "b.py", "x = 3\n"),
                        ("train/clash", "a.py", "x = 9\n")):
        _git(repo, "checkout", "-q", "-b", br, "cloud")
        (repo / f).write_text(text)
        _git(repo, "commit", "-qam", br)
    _git(repo, "checkout", "-q", "cloud")
    return repo


def test_the_tests_run_once_for_the_whole_train() -> None:
    with tempfile.TemporaryDirectory() as d:
        repo = _repo(d)
        runs: list[list[str]] = []

        def run(mods: list[str], root: pathlib.Path) -> set[str]:
            runs.append(sorted(mods))
            return set()

        out = train.ride("cloud", ["train/one", "train/two"], repo, touched=lambda paths, root: sorted(paths),
                         run=run, land=False)
        assert out.landed == ["train/one", "train/two"] and out.dropped == {}, out
        assert runs == [["a.py", "b.py"]], runs        # one run, the union of what the train touches


def test_a_red_test_drops_only_the_branch_that_touches_it() -> None:
    with tempfile.TemporaryDirectory() as d:
        repo = _repo(d)
        runs: list[list[str]] = []

        def run(mods: list[str], root: pathlib.Path) -> set[str]:
            runs.append(sorted(mods))
            return {"b.py"} & set(mods)

        out = train.ride("cloud", ["train/one", "train/two"], repo, touched=lambda paths, root: sorted(paths),
                         run=run, land=False)
        assert out.landed == ["train/one"] and set(out.dropped) == {"train/two"}, out
        assert runs[1:] == [], f"what passed is not run again: {runs}"
        assert _git(repo, "show", f"{out.tip}:a.py") == "x = 2" and _git(repo, "show", f"{out.tip}:b.py") == "x = 1"


def test_a_branch_that_conflicts_waits_and_the_rest_land() -> None:
    with tempfile.TemporaryDirectory() as d:
        repo = _repo(d)
        out = train.ride("cloud", ["train/one", "train/clash", "train/two"], repo,
                         touched=lambda paths, root: [], run=lambda mods, root: set(), land=False)
        assert out.landed == ["train/one", "train/two"] and "conflict" in out.dropped["train/clash"], out


def test_landing_moves_the_base_branch() -> None:
    with tempfile.TemporaryDirectory() as d:
        repo = _repo(d)
        out = train.ride("cloud", ["train/one"], repo, touched=lambda paths, root: [], run=lambda m, r: set(),
                         land=True)
        assert _git(repo, "rev-parse", "cloud") == out.tip and (repo / "a.py").read_text() == "x = 2\n"
        assert "train/one" not in _git(repo, "branch", "--list", "train/one"), "a landed car's branch is removed"


def test_a_dirty_copy_equal_to_the_train_does_not_stop_the_landing() -> None:
    # a run left its working copy in the shared checkout, the same as its car: the landing goes through
    with tempfile.TemporaryDirectory() as d:
        repo = _repo(d)
        (repo / "a.py").write_text("x = 2\n")
        out = train.ride("cloud", ["train/one"], repo, touched=lambda paths, root: [], run=lambda m, r: set(),
                         land=True)
        assert _git(repo, "rev-parse", "cloud") == out.tip and _git(repo, "status", "--short") == ""


def main() -> int:
    for name, fn in sorted(globals().items()):
        if name.startswith("test_"):
            fn()
            print("ok", name)
    return 0


if __name__ == "__main__":
    sys.exit(main())
