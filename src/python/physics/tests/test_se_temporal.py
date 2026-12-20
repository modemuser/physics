"""Temporal coupling (git change coupling and registry co-citation) on the package (run 2795).

Targets:
  - Tornhill's change coupling: shared commits / min(commits_a, commits_b), filtering bulk commits, minimum shared
    commits, Fisher exact p-value, and lift; comparing pairs against the AST import graph (direct, transitive,
    test_mirror, or unlinked).
  - sims/run2795/temporal_coupling.json exists, holds package pairs, unlinked clusters, repo-wide cross-layer pairs,
    and registry co-citation pairs.
"""
from __future__ import annotations

import importlib.util
import json
from pathlib import Path
from typing import Any

from physics.tests.targets import run_module  # pyright: ignore[reportUnknownVariableType]

ROOT = Path(__file__).resolve().parents[4]
TOOL_PATH = ROOT / "tools" / "temporal_coupling.py"
TEMPORAL_JSON = ROOT / "sims" / "run2795" / "temporal_coupling.json"


def _load_tool() -> Any:
    assert TOOL_PATH.is_file(), f"missing {TOOL_PATH}"
    spec = importlib.util.spec_from_file_location("tools_temporal_coupling", TOOL_PATH)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_tornhill_coupling_formula_bulk_filter_and_p_value() -> None:
    """Synthetic commits verify shared / min(c_a, c_b), bulk-commit filtering, and Fisher exact enrichment."""
    tc = _load_tool()
    commits: list[set[str]] = [
        {"a.py", "b.py"},
        {"a.py", "b.py"},
        {"a.py", "b.py", "c.py"},
        {"a.py", "d.py"},
        {"c.py", "e.py"},
        {"f.py", "g.py"},
        {"f.py", "h.py"},
        {"g.py", "h.py"},
        {"a.py", "b.py", "c.py", "d.py", "e.py", "f.py", "g.py", "h.py"},  # bulk (> max_files=4)
    ]
    res = tc.compute_change_coupling(
        commits,
        max_files=4,
        min_shared=3,
        min_coupling=0.5,
        max_p=0.1,
        min_lift=1.2,
    )
    pairs = {(p["a"], p["b"]): p for p in res["pairs"]}
    assert ("a.py", "b.py") in pairs
    ab = pairs[("a.py", "b.py")]
    assert ab["shared"] == 3
    assert ab["count_a"] == 4
    assert ab["count_b"] == 3
    assert abs(ab["coupling"] - 1.0) < 1e-9
    assert ab["p_value"] < 0.1
    assert ("f.py", "g.py") not in pairs


def test_import_relation_classification_and_unlinked_clusters() -> None:
    """Pairs are classified as direct_import, transitive_import, test_mirror, or unlinked."""
    tc = _load_tool()
    fwd = {
        "physics.a": ["physics.b"],
        "physics.b": ["physics.c"],
        "physics.tests.test_a": ["physics.a"],
    }
    assert tc.classify_import_relation("physics.a", "physics.b", fwd) == "direct_import"
    assert tc.classify_import_relation("physics.a", "physics.c", fwd) == "transitive_import"
    assert tc.classify_import_relation("physics.a", "physics.tests.test_a", fwd) == "test_mirror"
    assert tc.classify_import_relation("physics.c", "physics.d", fwd) == "unlinked"


def test_temporal_coupling_data_pinned() -> str | None:
    """Live `temporal_coupling.analyze()` and `sims/run2795/temporal_coupling.json` satisfy Tornhill thresholds and cluster invariants."""
    from physics.tests.targets import shallow_checkout
    if shallow_checkout():
        return "skip"                             # the couplings are counted over the commits of the history
    tc = _load_tool()
    live = tc.analyze()
    assert TEMPORAL_JSON.is_file(), f"missing {TEMPORAL_JSON}"
    data = json.loads(TEMPORAL_JSON.read_text(encoding="utf-8"))

    for label, payload in (("live", live), ("pinned", data)):
        for key in ("git_package", "git_repo_cross_layer", "registry_cocitation", "unlinked_clusters", "sensitivity"):
            assert key in payload, (label, key)
        pkg = payload["git_package"]
        assert pkg["n_commits_kept"] > 100, label
        assert pkg["n_pairs"] == len(pkg["pairs"]) > 0, label
        for p in pkg["pairs"]:
            assert p["shared"] >= tc.DEFAULT_MIN_SHARED, (label, p)
            assert p["coupling"] >= tc.DEFAULT_MIN_COUPLING - 1e-9, (label, p)
            assert p["lift"] >= tc.DEFAULT_MIN_LIFT - 1e-9, (label, p)
            assert p["p_value"] <= tc.DEFAULT_MAX_P + 1e-9, (label, p)
            assert p["relation"] in ("direct_import", "transitive_import", "test_mirror", "unlinked"), (label, p)
        assert payload["unlinked_clusters"] == tc._unlinked_clusters(pkg["pairs"], min_coupling=0.5), label
        reg = payload["registry_cocitation"]
        assert reg["n_records_with_multi_mods"] > 0 and reg["n_pairs"] == len(reg["pairs"]) > 0, label

    assert live["git_package"]["n_commits_kept"] >= data["git_package"]["n_commits_kept"]
    return None


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
