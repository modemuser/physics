#!/usr/bin/env python3
"""touched_tests: list every test module under src/python/physics/tests/ touched by changed files (Rule 1).

    .venv/bin/python tools/touched_tests.py
    .venv/bin/python tools/touched_tests.py --commit <rev>

Walks the AST import graph of src/python/physics/ (without importing any module), takes the transitive reverse
closure from changed modules to physics.tests.*.test_* modules, includes directly changed tests, and adds
physics.tests.test_sides whenever a diff adds or removes an import line inside src/python/physics/.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from collections import deque
from pathlib import Path
from typing import Iterable

ROOT = Path(__file__).resolve().parents[1]
PKG_PREFIX = "src/python/physics/"
_IMPORT_LINE_RE = re.compile(r"^\s*(?:import\s+\S|from\s+\S+\s+import\s+\S)")


def _path_to_module(rel_in_pkg: Path) -> str:
    parts = rel_in_pkg.parts
    if parts[-1] == "__init__.py":
        return "physics" if len(parts) == 1 else "physics." + ".".join(parts[:-1])
    stem = parts[-1][:-3]
    return "physics." + ".".join((*parts[:-1], stem))


def _tests_hash(pkg_dir: Path) -> str:
    h = hashlib.sha256()
    tests_dir = pkg_dir / "tests"
    if not tests_dir.is_dir():
        return "0" * 16
    for p in sorted(tests_dir.rglob("*.py")):
        if "__pycache__" in p.parts:
            continue
        h.update(p.relative_to(pkg_dir).as_posix().encode("utf-8"))
        h.update(b"\0")
        h.update(p.read_bytes())
        h.update(b"\0")
    return h.hexdigest()[:16]


def _resolve_relative(pkg_name: str, level: int, module: str | None) -> str:
    parts = pkg_name.split(".")
    up = level - 1
    if up > len(parts):
        return ""
    base_parts = parts[: len(parts) - up] if up else parts
    base = ".".join(base_parts)
    if module:
        return f"{base}.{module}" if base else module
    return base


def _compute_graphs(pkg_dir: Path) -> tuple[dict[str, list[str]], dict[str, list[str]]]:
    py_files: dict[Path, str] = {}
    is_pkg: set[str] = set()
    for p in sorted(pkg_dir.rglob("*.py")):
        if "__pycache__" in p.parts:
            continue
        rel = p.relative_to(pkg_dir)
        mod = _path_to_module(rel)
        py_files[p] = mod
        if p.name == "__init__.py":
            is_pkg.add(mod)

    all_modules = set(py_files.values())
    importers: dict[str, set[str]] = {m: set() for m in all_modules}
    forward: dict[str, set[str]] = {m: set() for m in all_modules}

    for p, mod in py_files.items():
        pkg_name = mod if mod in is_pkg else mod.rsplit(".", 1)[0]
        try:
            tree = ast.parse(p.read_text(encoding="utf-8", errors="ignore"), filename=str(p))
        except SyntaxError:
            continue

        deps: set[str] = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    cur = alias.name
                    while cur:
                        if cur in all_modules:
                            deps.add(cur)
                        if "." not in cur:
                            break
                        cur = cur.rsplit(".", 1)[0]
            elif isinstance(node, ast.ImportFrom):
                if node.level > 0:
                    mod_name = _resolve_relative(pkg_name, node.level, node.module)
                else:
                    mod_name = node.module or ""
                if not mod_name:
                    continue
                if mod_name in all_modules:
                    deps.add(mod_name)
                for alias in node.names:
                    if alias.name == "*":
                        continue
                    cand = f"{mod_name}.{alias.name}"
                    if cand in all_modules:
                        deps.add(cand)

        for dep in deps:
            if dep != mod:
                importers[dep].add(mod)
                forward[mod].add(dep)

    rev = {m: sorted(srcs) for m, srcs in sorted(importers.items()) if srcs}
    fwd = {m: sorted(deps) for m, deps in sorted(forward.items())}
    return rev, fwd


def _compute_import_graph(pkg_dir: Path) -> dict[str, list[str]]:
    return _compute_graphs(pkg_dir)[0]


def forward_import_graph(root: Path = ROOT) -> dict[str, list[str]]:
    """Build the AST forward-import graph (module -> direct physics.* dependencies)."""
    pkg_dir = root / "src" / "python" / "physics"
    if not pkg_dir.is_dir():
        return {}
    return _compute_graphs(pkg_dir)[1]


def _module_file(pkg_dir: Path, mod: str) -> Path | None:
    if mod == "physics":
        cand = pkg_dir / "__init__.py"
        return cand if cand.is_file() else None
    if not mod.startswith("physics."):
        return None
    parts = mod.split(".")[1:]
    for cand in (pkg_dir.joinpath(*parts[:-1], parts[-1] + ".py"), pkg_dir.joinpath(*parts, "__init__.py")):
        if cand.is_file():
            return cand
    return None


def test_content_hash(module: str, root: Path = ROOT, fwd_graph: dict[str, list[str]] | None = None) -> str:
    """SHA-256 over Python version + test file bytes + all transitively imported physics.* files."""
    pkg_dir = root / "src" / "python" / "physics"
    fwd = fwd_graph if fwd_graph is not None else forward_import_graph(root=root)
    visited: set[str] = set()
    q: deque[str] = deque([module])
    while q:
        cur = q.popleft()
        if cur in visited:
            continue
        visited.add(cur)
        for nxt in fwd.get(cur, ()):
            if nxt not in visited:
                q.append(nxt)
        # Include ancestor package __init__.py modules executed when importing cur.
        parent = cur.rsplit(".", 1)[0] if "." in cur else ""
        while parent:
            if parent not in visited and _module_file(pkg_dir, parent) is not None:
                q.append(parent)
            if "." not in parent:
                break
            parent = parent.rsplit(".", 1)[0]
    h = hashlib.sha256()
    h.update(f"py{sys.version_info.major}.{sys.version_info.minor}\0".encode("utf-8"))
    for mod in sorted(visited):
        fp = _module_file(pkg_dir, mod)
        if fp is None:
            continue
        rel = fp.relative_to(pkg_dir).as_posix()
        h.update(rel.encode("utf-8"))
        h.update(b"\0")
        h.update(fp.read_bytes())
        h.update(b"\0")
    return h.hexdigest()


def pass_cache_path(root: Path = ROOT, cache_dir: Path | None = None) -> Path:
    """Return the external pass-cache JSON path (never polluting git status)."""
    if cache_dir is not None:
        return Path(cache_dir) / "touched_pass_cache.json"
    env_dir = os.environ.get("PHYSICS_CACHE_DIR", "").strip()
    if env_dir:
        return Path(env_dir) / "touched_pass_cache.json"
    if root.resolve() == ROOT.resolve():
        src_py = str(ROOT / "src" / "python")
        if src_py not in sys.path:
            sys.path.insert(0, src_py)
        from physics import cache as phys_cache  # noqa: E402

        return phys_cache._cache_dir() / "touched_pass_cache.json"
    if (root / ".git").is_dir():
        return root / ".git" / "touched_pass_cache.json"
    return root / ".touched_pass_cache.json"


def load_pass_cache(path: Path) -> dict[str, str]:
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
        if isinstance(data, dict) and isinstance(data.get("passes"), dict):
            return {str(k): str(v) for k, v in data["passes"].items()}
    except (OSError, ValueError, TypeError):
        pass
    return {}


def save_pass_cache(path: Path, passes: dict[str, str]) -> None:
    try:
        path.parent.mkdir(parents=True, exist_ok=True)
        fd, tmp = tempfile.mkstemp(dir=path.parent, prefix=".tmp_pass_", suffix=".json")
        tmp_path = Path(tmp)
        try:
            with os.fdopen(fd, "w", encoding="utf-8") as fh:
                json.dump({"version": 1, "passes": passes}, fh, sort_keys=True)
            os.replace(tmp_path, path)
        except BaseException:
            tmp_path.unlink(missing_ok=True)
            raise
    except OSError:
        pass


def build_import_graph(root: Path = ROOT) -> dict[str, list[str]]:
    """Build or load the AST reverse-import graph (module -> direct importers)."""
    pkg_dir = root / "src" / "python" / "physics"
    if not pkg_dir.is_dir():
        return {}

    use_cache = root.resolve() == ROOT.resolve() and os.environ.get("PHYSICS_NO_DISK_CACHE", "") != "1"
    cache_file: Path | None = None
    if use_cache:
        src_py = str(ROOT / "src" / "python")
        if src_py not in sys.path:
            sys.path.insert(0, src_py)
        from physics import cache as phys_cache  # noqa: E402

        th = _tests_hash(pkg_dir)
        cache_file = phys_cache._cache_dir() / f"import_graph_{th}.json"
        if cache_file.is_file():
            try:
                data = json.loads(cache_file.read_text(encoding="utf-8"))
                if isinstance(data, dict):
                    return {str(k): [str(x) for x in v] for k, v in data.items()}
            except (OSError, ValueError, TypeError):
                pass

    graph = _compute_import_graph(pkg_dir)
    if cache_file is not None:
        try:
            cache_file.parent.mkdir(parents=True, exist_ok=True)
            fd, tmp = tempfile.mkstemp(dir=cache_file.parent, prefix=".tmp_", suffix=".json")
            tmp_path = Path(tmp)
            try:
                with os.fdopen(fd, "w", encoding="utf-8") as fh:
                    json.dump(graph, fh, sort_keys=True)
                os.replace(tmp_path, cache_file)
            except BaseException:
                tmp_path.unlink(missing_ok=True)
                raise
        except OSError:
            pass
    return graph


def diff_changes_imports(diff_text: str) -> bool:
    """Return True iff any added or removed hunk line inside src/python/physics/*.py is an import statement."""
    in_pkg_py = False
    for line in diff_text.splitlines():
        if line.startswith("diff --git "):
            in_pkg_py = False
            continue
        if line.startswith("+++ ") or line.startswith("--- "):
            path = line[4:].strip()
            if path.startswith(("a/", "b/")):
                path = path[2:]
            if path.startswith(PKG_PREFIX) and path.endswith(".py"):
                in_pkg_py = True
            continue
        if not in_pkg_py or not line.startswith(("+", "-")):
            continue
        if _IMPORT_LINE_RE.match(line[1:]):
            return True
    return False


CONFIG_PATH = "src/python/physics/config.py"
_HUNK_RE = re.compile(r"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@")
_NAME_RE = re.compile(r'name="([^"]+)"')
_DOTTED_RE = re.compile(r'"((?:[a-z_][a-z0-9_]*\.)+[a-z_][a-z0-9_]*)"')


def _config_hunks(diff_text: str) -> tuple[list[int], list[str]] | None:
    """(new-side line numbers changed, the changed lines) of config.py in diff_text; None if config.py is not in it."""
    in_cfg, seen, lines, changed = False, False, [], []
    for line in diff_text.splitlines():
        if line.startswith("diff --git "):
            in_cfg = line.rstrip().endswith("b/" + CONFIG_PATH)
            seen = seen or in_cfg
            continue
        if not in_cfg or line.startswith(("+++ ", "--- ")):
            continue
        m = _HUNK_RE.match(line)
        if m:
            start, count = int(m.group(3)), int(m.group(4) or "1")
            lines.extend(range(start, start + count) if count else [start])
            continue
        if line.startswith(("+", "-")):
            changed.append(line[1:])
    return (lines, changed) if seen else None


def config_settings_changed(diff_text: str, root: Path = ROOT) -> set[str] | None:
    """The names of the Settings a diff of config.py changes; None when a change lies outside every Setting (then
    everything that imports config is touched, as before)."""
    hunks = _config_hunks(diff_text)
    if hunks is None:
        return None
    lines, changed = hunks
    src = (root / CONFIG_PATH).read_text(encoding="utf-8").splitlines()
    starts = [i for i, l in enumerate(src, 1) if l.strip() == "Setting("]
    names: set[str] = {m.group(1) for l in changed for m in [_NAME_RE.search(l)] if m}
    for n in lines:
        before = [s for s in starts if s <= n]
        if not before:
            return None
        start = before[-1]
        end = next((s for s in starts if s > start), len(src) + 1)
        block_end = next((i for i in range(start, min(end, len(src) + 1)) if src[i - 1].strip() == "),"), end - 1)
        if n > block_end:
            return None
        found = next((m.group(1) for l in src[start - 1:block_end] for m in [_NAME_RE.search(l)] if m), None)
        if found is None:
            return None
        names.add(found)
    return names


def _config_seeds(diff_text: str, root: Path) -> set[str] | None:
    """The modules a config change reaches: those that name a changed setting, and those its changed used_by lists."""
    names = config_settings_changed(diff_text, root=root)
    if names is None:
        return None
    pkg_dir = root / "src" / "python" / "physics"
    seeds: set[str] = {"physics.tests.test_config"}
    for path in pkg_dir.rglob("*.py"):
        rel = path.relative_to(pkg_dir)
        if "__pycache__" in rel.parts or rel.as_posix() == "config.py":
            continue
        text = path.read_text(encoding="utf-8", errors="replace")
        if any(f'"{n}"' in text or f"'{n}'" in text for n in names):
            seeds.add(_path_to_module(rel))
    hunks = _config_hunks(diff_text) or ([], [])
    for dotted in {m for l in hunks[1] for m in _DOTTED_RE.findall(l)}:
        parts = dotted.split(".")
        for k in range(len(parts), 0, -1):
            cand = pkg_dir.joinpath(*parts[:k])
            if cand.with_suffix(".py").is_file() or (cand / "__init__.py").is_file():
                seeds.add("physics." + ".".join(parts[:k]))
                break
    return seeds


def _is_test_module(mod: str) -> bool:
    return mod.startswith("physics.tests.") and mod.rsplit(".", 1)[-1].startswith("test_")


def touched_for_files(changed_paths: Iterable[str], diff_text: str = "", root: Path = ROOT) -> list[str]:
    """Return sorted physics.tests.* module names affected by changed_paths and diff_text."""
    pkg_dir = root / "src" / "python" / "physics"
    seeds: set[str] = set()
    touched: set[str] = set()

    for raw in changed_paths:
        norm = Path(raw).as_posix().lstrip("./")
        if not (norm.startswith(PKG_PREFIX) and norm.endswith(".py")):
            continue
        if norm == CONFIG_PATH and diff_text:
            narrow = _config_seeds(diff_text, root)
            if narrow is not None:          # a change inside Settings: only what reads them
                seeds |= narrow
                touched |= {m for m in narrow if _is_test_module(m)}
                continue
        rel = Path(norm[len(PKG_PREFIX) :])
        mod = _path_to_module(rel)
        seeds.add(mod)
        if _is_test_module(mod) and (root / norm).is_file():     # a removed test file is no test to run
            touched.add(mod)

    if seeds and pkg_dir.is_dir():
        graph = build_import_graph(root=root)
        seen = set(seeds)
        q: deque[str] = deque(seeds)
        while q:
            cur = q.popleft()
            for imp in graph.get(cur, ()):
                if _is_test_module(imp):
                    touched.add(imp)
                if imp not in seen:
                    seen.add(imp)
                    q.append(imp)

    if diff_text and diff_changes_imports(diff_text):
        touched.add("physics.tests.test_sides")

    return sorted(touched)


def _git(root: Path, *args: str) -> str:
    proc = subprocess.run(["git", "-C", str(root), *args], capture_output=True, text=True)
    if proc.returncode:
        raise RuntimeError((proc.stderr or proc.stdout).strip() or f"git {' '.join(args)} failed")
    return proc.stdout


def touched_for_working_tree(paths: list[str] | None = None, root: Path = ROOT) -> list[str]:
    """Touched tests for working tree changes against HEAD (optionally restricted to paths)."""
    if paths is not None:
        changed = [p for p in paths if p.startswith(PKG_PREFIX) and p.endswith(".py")]
        if not changed:
            return []
        diff = _git(root, "diff", "--unified=0", "HEAD", "--", *changed)
        return touched_for_files(changed, diff_text=diff, root=root)
    names = _git(root, "diff", "--name-only", "HEAD", "--", PKG_PREFIX).splitlines()
    untracked = _git(root, "ls-files", "--others", "--exclude-standard", "--", PKG_PREFIX).splitlines()
    diff = _git(root, "diff", "--unified=0", "HEAD", "--", PKG_PREFIX)
    return touched_for_files([*names, *untracked], diff_text=diff, root=root)


def touched_for_commit(commit: str = "HEAD", root: Path = ROOT) -> list[str]:
    """Touched tests for a single commit."""
    names = _git(root, "diff-tree", "--no-commit-id", "--name-only", "-r", "-m", "--root", commit, "--", PKG_PREFIX).splitlines()
    diff = _git(root, "show", "--unified=0", "--format=", commit, "--", PKG_PREFIX)
    return touched_for_files(names, diff_text=diff, root=root)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="List tests touched by changed package files.")
    ap.add_argument("--commit", help="inspect this commit instead of working tree vs HEAD")
    a = ap.parse_args(argv)
    mods = touched_for_commit(a.commit, root=ROOT) if a.commit else touched_for_working_tree(root=ROOT)
    for m in mods:
        print(m)
    return 0


if __name__ == "__main__":
    sys.exit(main())
