"""The commit tool, tools/commit.py, as a tool: what it refuses, whose name it writes, and the targets watch it runs.

How work is committed is the organisation of the work (CONTRIBUTING.md), not the method: these tests check the tool and
are named by no principle of METHOD.md.

    test_the_commit_tool_refuses_a_trailer             an attribution trailer or a generated-with line is refused
    test_the_commit_tool_takes_the_authors_name_from_the_citation
    test_the_commit_tool_watches_the_targets_after_a_package_commit
    test_no_commit_on_this_branch_carries_a_trailer    since the merge base with main (or the last 200)
"""
from __future__ import annotations

import importlib.util
import re
import subprocess
import sys
from pathlib import Path
from types import ModuleType
from typing import Any, Callable, cast

from physics.tests.targets import run_module

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]                       # the repository (this file is src/python/physics/tests/)
TOOLS = ROOT / "tools"


def _load(name: str) -> ModuleType:
    path = TOOLS / f"{name}.py"
    assert path.exists(), f"no {path.relative_to(ROOT)}"
    if str(TOOLS) not in sys.path:
        sys.path.insert(0, str(TOOLS))
    spec = importlib.util.spec_from_file_location(f"tools_{name}", path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _fn(mod: ModuleType, name: str) -> Callable[..., Any]:
    f = getattr(mod, name, None)
    assert callable(f), f"{mod.__name__} has no {name}"
    return cast(Callable[..., Any], f)


def test_the_commit_tool_refuses_a_trailer() -> None:
    commit = _load("commit")
    refusals = _fn(commit, "refusals")
    # the trailer is built in two pieces, as tools/check_forbidden.py builds its own list: whole, the word is refused
    trailer = "Co-" + "Authored-By: Someone <someone@example.invalid>"
    assert refusals("A plain message\n\nWith a body.") == []
    assert refusals(f"A message\n\n{trailer}") != []
    assert refusals("A message\n\n\U0001F916 Generated with a tool (https://example.invalid)") != []
    assert refusals("A message\n\nGenerated with something") != []
    assert refusals("Tables generated with the package") == []       # ordinary words, not a trailer line
    assert refusals("") != []                                         # an empty message is refused too


def test_the_commit_tool_takes_the_authors_name_from_the_citation() -> None:
    commit = _load("commit")
    name, email = cast(tuple[str, str], _fn(commit, "author")())
    cff = (ROOT / "CITATION.cff").read_text()
    given = re.search(r"given-names:\s*(\S.*)", cff)
    family = re.search(r"family-names:\s*(\S.*)", cff)
    assert given and family
    assert name == f"{given.group(1).strip()} {family.group(1).strip()}"
    assert email == "physics@misera.org"


def test_the_commit_tool_watches_the_targets_after_a_package_commit() -> None:
    commit = _load("commit")
    touches = _fn(commit, "touches_package")
    assert touches(["src/python/physics/observer/atoms/lamb.py"]) and touches(["docs/MAP.md", "src/python/physics/config.py"])
    assert not touches(["docs/MAP.md", "sims/run2703/lab_notes.md", "src/lean/Physics/E8/Basic.lean"])
    cmd = [str(x) for x in _fn(commit, "watch_command")()]
    assert cmd[-2:] == ["tools/targets_watch.py", "--fast"] or cmd[-2:] == [str(TOOLS / "targets_watch.py"), "--fast"], cmd
    loud = _fn(commit, "is_loud")
    assert loud("targets: 66; ok 64, REACHED 1, ERROR 0; wall 9.8s") and loud("targets: 66; ok 65, REACHED 0, ERROR 1")
    assert loud("1 REACHED, 0 ERROR") and not loud("targets: 66; ok 60, REACHED 0, ERROR 0, skipped (SLOW) 6; wall 9.8s")


def _git(*args: str) -> str | None:
    try:
        out = subprocess.run(["git", "-C", str(ROOT), *args], capture_output=True, text=True, timeout=60)
    except (OSError, subprocess.TimeoutExpired):
        return None
    return out.stdout if out.returncode == 0 else None


def test_no_commit_on_this_branch_carries_a_trailer() -> str | None:
    """Every commit since the merge base with main (or, without main, the last 200) passes the commit tool's reading."""
    if _git("rev-parse", "HEAD") is None:
        return "skip"                                  # not a git checkout
    base = (_git("merge-base", "HEAD", "main") or _git("merge-base", "HEAD", "origin/main") or "").strip()
    span = [f"{base}..HEAD"] if base else ["-200"]
    log = _git("log", "--format=%H%x00%B%x01", *span) or ""
    refusals = _fn(_load("commit"), "refusals")
    found: list[str] = []
    for entry in log.split("\x01"):
        if "\x00" not in entry:
            continue
        sha, body = entry.strip().split("\x00", 1)
        if [r for r in refusals(body) if "empty" not in r]:
            found.append(sha[:10])
    assert found == [], f"commits the commit tool would refuse: {found}"


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
