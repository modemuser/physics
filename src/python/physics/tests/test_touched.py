"""Tests for tools/touched_tests.py (Rule 1 incremental test selector)."""
from __future__ import annotations

import importlib.util
import os
import pathlib
import subprocess
import sys
import tempfile
from types import ModuleType

from physics.tests.targets import run_module

ROOT = pathlib.Path(__file__).resolve().parents[4]
TOOL = ROOT / "tools" / "touched_tests.py"


def _load_tool() -> ModuleType:
    assert TOOL.is_file(), f"missing {TOOL}"
    spec = importlib.util.spec_from_file_location("tools_touched_tests", TOOL)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _make_tree(tmp: pathlib.Path) -> pathlib.Path:
    pkg = tmp / "src" / "python" / "physics"
    (pkg / "sub").mkdir(parents=True)
    (pkg / "tests" / "sub").mkdir(parents=True)
    (pkg / "__init__.py").write_text("", encoding="utf-8")
    (pkg / "leaf.py").write_text("X = 1\n", encoding="utf-8")
    (pkg / "mid.py").write_text("from physics import leaf\nY = leaf.X + 1\n", encoding="utf-8")
    (pkg / "sub" / "__init__.py").write_text("from . import helper\n", encoding="utf-8")
    (pkg / "sub" / "helper.py").write_text("import physics.mid as mid\n", encoding="utf-8")
    (pkg / "other.py").write_text("Z = 3\n", encoding="utf-8")
    (pkg / "boom.py").write_text('raise RuntimeError("must not import")\n', encoding="utf-8")
    (pkg / "tests" / "__init__.py").write_text("", encoding="utf-8")
    (pkg / "tests" / "test_leaf.py").write_text("from physics import leaf\n", encoding="utf-8")
    (pkg / "tests" / "test_mid.py").write_text("import physics.mid\n", encoding="utf-8")
    (pkg / "tests" / "test_sub_pkg.py").write_text("from .. import sub\n", encoding="utf-8")
    (pkg / "tests" / "test_unrelated.py").write_text("from physics import other\n", encoding="utf-8")
    (pkg / "tests" / "test_sides.py").write_text("def test_sides(): pass\n", encoding="utf-8")
    return tmp


def test_leaf_change_selects_direct_and_transitive_tests() -> None:
    tool = _load_tool()
    with tempfile.TemporaryDirectory() as td:
        tmp = _make_tree(pathlib.Path(td))
        got = tool.touched_for_files(["src/python/physics/leaf.py"], root=tmp)
        assert got == [
            "physics.tests.test_leaf",
            "physics.tests.test_mid",
            "physics.tests.test_sub_pkg",
        ], got


def test_test_change_selects_itself() -> None:
    tool = _load_tool()
    with tempfile.TemporaryDirectory() as td:
        tmp = _make_tree(pathlib.Path(td))
        got = tool.touched_for_files(["src/python/physics/tests/test_unrelated.py"], root=tmp)
        assert got == ["physics.tests.test_unrelated"], got


def test_import_line_change_adds_test_sides() -> None:
    tool = _load_tool()
    with tempfile.TemporaryDirectory() as td:
        tmp = _make_tree(pathlib.Path(td))
        import_diff = (
            "diff --git a/src/python/physics/other.py b/src/python/physics/other.py\n"
            "--- a/src/python/physics/other.py\n"
            "+++ b/src/python/physics/other.py\n"
            "@@ -1 +1,2 @@\n"
            "+from physics import leaf\n"
        )
        got_with = tool.touched_for_files(["src/python/physics/other.py"], diff_text=import_diff, root=tmp)
        assert got_with == ["physics.tests.test_sides", "physics.tests.test_unrelated"], got_with

        comment_diff = (
            "diff --git a/src/python/physics/other.py b/src/python/physics/other.py\n"
            "--- a/src/python/physics/other.py\n"
            "+++ b/src/python/physics/other.py\n"
            "@@ -1 +1,2 @@\n"
            "+# import note only\n"
        )
        got_without = tool.touched_for_files(["src/python/physics/other.py"], diff_text=comment_diff, root=tmp)
        assert got_without == ["physics.tests.test_unrelated"], got_without


def test_import_graph_is_ast_only_and_cached() -> None:
    tool = _load_tool()
    with tempfile.TemporaryDirectory() as td:
        tmp = _make_tree(pathlib.Path(td))
        # Must not raise RuntimeError from boom.py top level
        graph = tool.build_import_graph(root=tmp)
        assert "physics.boom" not in graph or isinstance(graph, dict)

    # Real repo caching via physics.cache._cache_dir() and PHYSICS_NO_DISK_CACHE=1
    with tempfile.TemporaryDirectory() as cache_td:
        env = dict(os.environ)
        env["PHYSICS_CACHE_DIR"] = cache_td
        env.pop("PHYSICS_NO_DISK_CACHE", None)
        p1 = subprocess.run(
            [sys.executable, str(TOOL), "--commit", "88142648"],
            cwd=ROOT,
            env=env,
            capture_output=True,
            text=True,
            check=True,
        )
        cached = list(pathlib.Path(cache_td).rglob("import_graph_*.json"))
        assert len(cached) == 1, cached
        p2 = subprocess.run(
            [sys.executable, str(TOOL), "--commit", "88142648"],
            cwd=ROOT,
            env=env,
            capture_output=True,
            text=True,
            check=True,
        )
        assert p1.stdout == p2.stdout and "physics.tests.machine.test_stateless" in p1.stdout

    with tempfile.TemporaryDirectory() as nocache_td:
        env2 = dict(os.environ)
        env2["PHYSICS_CACHE_DIR"] = nocache_td
        env2["PHYSICS_NO_DISK_CACHE"] = "1"
        subprocess.run(
            [sys.executable, str(TOOL), "--commit", "88142648"],
            cwd=ROOT,
            env=env2,
            capture_output=True,
            text=True,
            check=True,
        )
        assert list(pathlib.Path(nocache_td).rglob("import_graph_*.json")) == []


def test_commit_dry_run_prints_touched_tests() -> None:
    _load_tool()
    proc = subprocess.run(
        [sys.executable, str(ROOT / "tools" / "commit.py"), "--dry-run", "test message", "src/python/physics/alphabet.py"],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    out = proc.stdout
    assert "touched tests" in out.lower(), out
    assert "physics.tests.test_alphabet" in out, out
    assert "physics.tests.test_turn" in out, out


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
