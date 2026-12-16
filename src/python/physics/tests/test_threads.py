"""Threads (16 Dec): a step in code that reaches a target but was chosen, not forced. Not a put-in (a number with its
price) and not a result: a string to pull. Each lives in config.THREADS with the step, where it is in the code, the
target it reaches and what would pull it (force it from the structure)."""
from __future__ import annotations

import ast
import importlib
import pathlib

from physics import config
from physics.tests.targets import run_module

TESTS = pathlib.Path(__file__).resolve().parent


def _test_function(name: str) -> tuple[pathlib.Path, ast.FunctionDef]:
    for f in TESTS.rglob("test_*.py"):
        for node in ast.walk(ast.parse(f.read_text(encoding="utf-8"))):
            if isinstance(node, ast.FunctionDef) and node.name == name:
                return f, node
    raise AssertionError(f"no test named {name}")


def test_every_thread_says_its_step_its_target_and_its_pull() -> None:
    assert config.THREADS, "no threads registered"
    names = [t.name for t in config.THREADS]
    assert len(names) == len(set(names)), names
    for t in config.THREADS:
        assert t.step and t.reaches and t.pull and t.where, t


def test_every_thread_is_marked_where_it_is_in_the_code() -> None:
    """The function a thread names exists, and its docstring says 'thread: <name>', so a reader of the code sees it."""
    for t in config.THREADS:
        mod, fn = t.where.rsplit(".", 1)
        f = getattr(importlib.import_module(mod), fn)
        assert f"thread: {t.name}" in (f.__doc__ or ""), (t.name, t.where)


def test_every_thread_reaches_its_target() -> None:
    """A thread is a step that reaches a target: the target test exists and carries no expected-failure mark (a step
    that reaches nothing is a lead, not a thread)."""
    for t in config.THREADS:
        _, node = _test_function(t.reaches)
        assert not any("expected_failure" in ast.unparse(d) for d in node.decorator_list), (t.name, t.reaches)


def test_the_gravity_full_turn_is_a_thread() -> None:
    """Run 2760: gravity's coupling reaches CODATA with one more full turn of the proton's screening, chosen."""
    assert "gravity_full_turn" in {t.name for t in config.THREADS}


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
