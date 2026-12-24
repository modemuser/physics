"""Tests for tools/touched_tests.py (Rule 1 incremental test selector)."""
from __future__ import annotations

import importlib.util
import os
import pathlib
import shutil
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


def test_a_deleted_test_module_is_not_run() -> None:
    """A test file removed by the change (moved elsewhere) is no test to run; what imported it still is."""
    tool = _load_tool()
    with tempfile.TemporaryDirectory() as td:
        tmp = _make_tree(pathlib.Path(td))
        got = tool.touched_for_files(["src/python/physics/tests/test_gone.py"], root=tmp)
        assert got == [], got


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


_A_COMMIT = "88142648"  # a commit of the history that touched physics.machine: the tool is run on it


def _has_the_commit() -> bool:
    """Whether this checkout holds _A_COMMIT (a shallow one, as CI's, does not)."""
    return subprocess.run(["git", "cat-file", "-e", _A_COMMIT + "^{commit}"], cwd=ROOT, capture_output=True).returncode == 0


def test_import_graph_is_ast_only_and_cached() -> str | None:
    tool = _load_tool()
    with tempfile.TemporaryDirectory() as td:
        tmp = _make_tree(pathlib.Path(td))
        # Must not raise RuntimeError from boom.py top level
        graph = tool.build_import_graph(root=tmp)
        assert "physics.boom" not in graph or isinstance(graph, dict)

    # Real repo caching via physics.cache._cache_dir() and PHYSICS_NO_DISK_CACHE=1
    if not _has_the_commit():
        return "skip"                        # a shallow checkout: the history the tool is run on is not here
    with tempfile.TemporaryDirectory() as cache_td:
        env = dict(os.environ)
        env["PHYSICS_CACHE_DIR"] = cache_td
        env.pop("PHYSICS_NO_DISK_CACHE", None)
        p1 = subprocess.run(
            [sys.executable, str(TOOL), "--commit", _A_COMMIT],
            cwd=ROOT,
            env=env,
            capture_output=True,
            text=True,
            check=True,
        )
        cached = list(pathlib.Path(cache_td).rglob("import_graph_*.json"))
        assert len(cached) == 1, cached
        p2 = subprocess.run(
            [sys.executable, str(TOOL), "--commit", _A_COMMIT],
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
            [sys.executable, str(TOOL), "--commit", _A_COMMIT],
            cwd=ROOT,
            env=env2,
            capture_output=True,
            text=True,
            check=True,
        )
        assert list(pathlib.Path(nocache_td).rglob("import_graph_*.json")) == []
    return None


def _make_git_repo(tmp: pathlib.Path) -> pathlib.Path:
    """Create a minimal git repo with copied commit/touched_tests/procedure tools and a stub target watch."""
    tools_dir = tmp / "tools"
    tools_dir.mkdir(parents=True)
    for name in ("commit.py", "touched_tests.py", "procedure.py", "citations.py"):
        shutil.copy2(ROOT / "tools" / name, tools_dir / name)
    (tools_dir / "targets_watch.py").write_text(
        "import sys\nprint('targets: 0; ok 0, REACHED 0, ERROR 0; wall 0.0s with 1 workers')\nsys.exit(0)\n",
        encoding="utf-8",
    )
    (tmp / "CITATION.cff").write_text(
        "authors:\n  - given-names: Test\n    family-names: User\n",
        encoding="utf-8",
    )
    (tmp / "procedure").mkdir()
    (tmp / "procedure" / "rules.toml").write_text("", encoding="utf-8")

    pkg = tmp / "src" / "python" / "physics"
    tests = pkg / "tests"
    tests.mkdir(parents=True)
    (pkg / "__init__.py").write_text("", encoding="utf-8")
    (pkg / "mod.py").write_text("VALUE = 1\n", encoding="utf-8")
    (tests / "__init__.py").write_text("", encoding="utf-8")
    (tests / "test_mod.py").write_text(
        "import sys\nfrom physics import mod\nif mod.VALUE != 1:\n    raise AssertionError(f'expected 1 got {mod.VALUE}')\nprint('ok test_mod')\n",
        encoding="utf-8",
    )

    subprocess.run(["git", "-C", str(tmp), "init"], check=True, capture_output=True, text=True)
    subprocess.run(["git", "-C", str(tmp), "config", "user.name", "Test User"], check=True, capture_output=True, text=True)
    subprocess.run(["git", "-C", str(tmp), "config", "user.email", "physics@misera.org"], check=True, capture_output=True, text=True)
    subprocess.run(["git", "-C", str(tmp), "add", "."], check=True, capture_output=True, text=True)
    subprocess.run(["git", "-C", str(tmp), "commit", "-m", "initial"], check=True, capture_output=True, text=True)
    return tmp


def test_commit_refuses_when_touched_test_fails() -> None:
    with tempfile.TemporaryDirectory() as td:
        repo = _make_git_repo(pathlib.Path(td))
        head_before = subprocess.run(["git", "-C", str(repo), "rev-parse", "HEAD"], check=True, capture_output=True, text=True).stdout.strip()
        (repo / "src" / "python" / "physics" / "mod.py").write_text("VALUE = 2\n", encoding="utf-8")
        proc = subprocess.run(
            [sys.executable, str(repo / "tools" / "commit.py"), "break mod", "src/python/physics/mod.py"],
            cwd=repo,
            capture_output=True,
            text=True,
        )
        head_after = subprocess.run(["git", "-C", str(repo), "rev-parse", "HEAD"], check=True, capture_output=True, text=True).stdout.strip()
        out = proc.stdout + proc.stderr
        assert proc.returncode != 0, out
        assert head_after == head_before, "commit should have been refused"


def test_commit_succeeds_when_touched_test_passes() -> None:
    with tempfile.TemporaryDirectory() as td:
        repo = _make_git_repo(pathlib.Path(td))
        head_before = subprocess.run(["git", "-C", str(repo), "rev-parse", "HEAD"], check=True, capture_output=True, text=True).stdout.strip()
        (repo / "src" / "python" / "physics" / "mod.py").write_text("VALUE = 1\nEXTRA = 2\n", encoding="utf-8")
        proc = subprocess.run(
            [sys.executable, str(repo / "tools" / "commit.py"), "ok mod", "src/python/physics/mod.py"],
            cwd=repo,
            capture_output=True,
            text=True,
        )
        head_after = subprocess.run(["git", "-C", str(repo), "rev-parse", "HEAD"], check=True, capture_output=True, text=True).stdout.strip()
        out = proc.stdout + proc.stderr
        assert proc.returncode == 0, out
        assert head_after != head_before
        assert "touched tests" in out.lower(), out


def test_commit_no_tests_escape_warns_and_records_in_message() -> None:
    with tempfile.TemporaryDirectory() as td:
        repo = _make_git_repo(pathlib.Path(td))
        head_before = subprocess.run(["git", "-C", str(repo), "rev-parse", "HEAD"], check=True, capture_output=True, text=True).stdout.strip()
        (repo / "src" / "python" / "physics" / "mod.py").write_text("VALUE = 2\n", encoding="utf-8")
        proc = subprocess.run(
            [sys.executable, str(repo / "tools" / "commit.py"), "--no-tests", "skip failing test", "src/python/physics/mod.py"],
            cwd=repo,
            capture_output=True,
            text=True,
        )
        head_after = subprocess.run(["git", "-C", str(repo), "rev-parse", "HEAD"], check=True, capture_output=True, text=True).stdout.strip()
        msg = subprocess.run(["git", "-C", str(repo), "log", "-1", "--pretty=%B"], check=True, capture_output=True, text=True).stdout
        out = proc.stdout + proc.stderr
        assert proc.returncode == 0, out
        assert head_after != head_before
        assert "warning" in out.lower() and "--no-tests" in out, out
        assert "--no-tests" in msg, msg


def test_commit_dry_run_prints_touched_tests() -> None:
    _load_tool()
    proc = subprocess.run(
        [sys.executable, str(ROOT / "tools" / "commit.py"), "--dry-run", "test message", "src/python/physics/math/alphabet.py"],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    out = proc.stdout
    assert "touched tests" in out.lower(), out
    assert "physics.tests.math.test_alphabet" in out, out
    assert "physics.tests.math.test_turn" in out, out


CONFIG = "src/python/physics/config.py"


def _config_diff(line_no: int, text: str = "            # touched") -> str:
    return (f"diff --git a/{CONFIG} b/{CONFIG}\n--- a/{CONFIG}\n+++ b/{CONFIG}\n"
            f"@@ -{line_no - 1},0 +{line_no},1 @@\n+{text}\n")


def _line_of(name: str) -> int:
    for i, line in enumerate((ROOT / CONFIG).read_text(encoding="utf-8").splitlines(), 1):
        if f'name="{name}"' in line:
            return i
    raise AssertionError(name)


def test_a_config_change_touches_the_tests_of_its_settings_only() -> None:
    """16 Dec: config.py is imported by nearly every module, so a change to one setting selected ~215 test modules and
    runs committed with --no-tests. A change inside one Setting selects the modules that name that setting (and those
    its used_by lists), the tests that import them, and test_config: not the whole package."""
    tool = _load_tool()
    diff = _config_diff(_line_of("law_bcs_reduced_pairing") + 1)
    assert tool.config_settings_changed(diff, root=ROOT) == {"law_bcs_reduced_pairing"}
    touched = tool.touched_for_files([CONFIG], diff_text=diff, root=ROOT)
    assert "physics.tests.test_config" in touched
    assert "physics.tests.observer.matter.thermo.test_superconductivity" in touched
    assert len(touched) < 40, len(touched)


def test_a_config_change_outside_any_setting_touches_everything_that_imports_config() -> None:
    tool = _load_tool()
    diff = _config_diff(3, "# a change at the top of config, outside any Setting")
    assert tool.config_settings_changed(diff, root=ROOT) is None
    assert len(tool.touched_for_files([CONFIG], diff_text=diff, root=ROOT)) > 100
def _load_commit() -> ModuleType:
    p = ROOT / "tools" / "commit.py"
    assert p.is_file(), f"missing {p}"
    spec = importlib.util.spec_from_file_location("tools_commit", p)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_content_hash_changes_on_transitive_import() -> None:
    tt = _load_tool()
    with tempfile.TemporaryDirectory() as td:
        tmp = pathlib.Path(td)
        pkg = tmp / "src" / "python" / "physics"
        tests = pkg / "tests"
        tests.mkdir(parents=True)
        (pkg / "__init__.py").write_text("", encoding="utf-8")
        (pkg / "helper.py").write_text("H = 1\n", encoding="utf-8")
        (pkg / "mod.py").write_text("from physics import helper\nVALUE = helper.H\n", encoding="utf-8")
        (pkg / "other.py").write_text("Z = 9\n", encoding="utf-8")
        (tests / "__init__.py").write_text("", encoding="utf-8")
        (tests / "test_mod.py").write_text("from physics import mod\nassert mod.VALUE > 0\n", encoding="utf-8")
        h0 = tt.test_content_hash("physics.tests.test_mod", root=tmp)
        (pkg / "other.py").write_text("Z = 99\n", encoding="utf-8")
        h_unrel = tt.test_content_hash("physics.tests.test_mod", root=tmp)
        assert h_unrel == h0, "unrelated file should not change content hash"
        (pkg / "helper.py").write_text("H = 2\n", encoding="utf-8")
        h_dep = tt.test_content_hash("physics.tests.test_mod", root=tmp)
        assert h_dep != h0, "transitive dependency edit must change content hash"
        (tests / "test_mod.py").write_text("from physics import mod\nassert mod.VALUE >= 1\n", encoding="utf-8")
        h_self = tt.test_content_hash("physics.tests.test_mod", root=tmp)
        assert h_self != h_dep, "test file edit must change content hash"


def test_commit_pass_cache_skips_unchanged_and_revalidates_on_change() -> None:
    cm = _load_commit()
    with tempfile.TemporaryDirectory() as td:
        tmp = pathlib.Path(td)
        repo = _make_git_repo(tmp)
        pkg = repo / "src" / "python" / "physics"
        log_file = tmp / "run_count.log"
        (pkg / "helper.py").write_text("H = 1\n", encoding="utf-8")
        (pkg / "mod.py").write_text("from physics import helper\nVALUE = helper.H\n", encoding="utf-8")
        (pkg / "tests" / "test_mod.py").write_text(
            f"import pathlib\nfrom physics import mod\n"
            f"pathlib.Path({str(log_file)!r}).open('a').write('run\\n')\n"
            f"assert mod.VALUE >= 1\nprint('ok test_mod')\n",
            encoding="utf-8",
        )
        r1 = cm.run_touched_tests(["physics.tests.test_mod"], root=repo)
        assert r1[0][1] == 0, r1
        assert len(log_file.read_text().splitlines()) == 1
        # Unchanged second run must hit pass cache without running subprocess
        r2 = cm.run_touched_tests(["physics.tests.test_mod"], root=repo)
        assert r2[0][1] == 0, r2
        assert len(log_file.read_text().splitlines()) == 1, "unchanged test re-executed instead of hitting cache"
        # Edit transitive import -> invalidates cache and re-runs
        # Python tells a stale .pyc by the source's second and size: a second edit of the same length within the same
        # second would run the old bytecode (seen on a fast runner, 24 Dec), so the new source is dated later
        later = (pkg / "helper.py").stat().st_mtime + 2
        (pkg / "helper.py").write_text("H = 2\n", encoding="utf-8")
        os.utime(pkg / "helper.py", (later, later))
        r3 = cm.run_touched_tests(["physics.tests.test_mod"], root=repo)
        assert r3[0][1] == 0, r3
        assert len(log_file.read_text().splitlines()) == 2, "transitive change did not invalidate cache"
        # Edit test itself -> invalidates cache and re-runs
        (pkg / "tests" / "test_mod.py").write_text(
            f"import pathlib\nfrom physics import mod\n"
            f"pathlib.Path({str(log_file)!r}).open('a').write('run\\n')\n"
            f"assert mod.VALUE == 2\nprint('ok test_mod')\n",
            encoding="utf-8",
        )
        r4 = cm.run_touched_tests(["physics.tests.test_mod"], root=repo)
        assert r4[0][1] == 0, r4
        assert len(log_file.read_text().splitlines()) == 3


def test_commit_pass_cache_never_caches_failure() -> None:
    cm = _load_commit()
    with tempfile.TemporaryDirectory() as td:
        tmp = pathlib.Path(td)
        repo = _make_git_repo(tmp)
        pkg = repo / "src" / "python" / "physics"
        log_file = tmp / "fail_count.log"
        (pkg / "mod.py").write_text("VALUE = 2\n", encoding="utf-8")
        (pkg / "tests" / "test_mod.py").write_text(
            f"import pathlib\nfrom physics import mod\n"
            f"pathlib.Path({str(log_file)!r}).open('a').write('run\\n')\n"
            f"assert mod.VALUE == 1\n",
            encoding="utf-8",
        )
        r1 = cm.run_touched_tests(["physics.tests.test_mod"], root=repo)
        assert r1[0][1] != 0
        r2 = cm.run_touched_tests(["physics.tests.test_mod"], root=repo)
        assert r2[0][1] != 0
        assert len(log_file.read_text().splitlines()) == 2, "failing test should never be cached"


def test_commit_default_workers_capped_at_four_and_env_override() -> None:
    cm = _load_commit()
    assert cm.DEFAULT_MAX_WORKERS == 4, cm.DEFAULT_MAX_WORKERS
    old = os.environ.pop("PHYSICS_COMMIT_WORKERS", None)
    try:
        assert cm.effective_workers(20) <= 4
        os.environ["PHYSICS_COMMIT_WORKERS"] = "2"
        assert cm.effective_workers(20) == 2
        assert cm.effective_workers(1) == 1
    finally:
        if old is not None:
            os.environ["PHYSICS_COMMIT_WORKERS"] = old
        else:
            os.environ.pop("PHYSICS_COMMIT_WORKERS", None)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
