#!/usr/bin/env python3
"""Temporal coupling (Tornhill's git change coupling & registry co-citation) on the package (run 2795).

Identifies files that change together beyond chance in git history (excluding bulk commits) and records
cited together in `registry/results/*.jsonl`, then compares those pairs against the package's AST import graph
(`direct_import`, `transitive_import`, `test_mirror`, or `unlinked`). Leads only — never acted on automatically.

Usage:
    PYTHONPATH=src/python .venv/bin/python tools/temporal_coupling.py
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict, deque
import importlib.util
import json
import math
from pathlib import Path
import re
import subprocess
import sys
import time
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
SRC_PYTHON = ROOT / "src" / "python"
PKG_DIR = SRC_PYTHON / "physics"
TOOLS_DIR = ROOT / "tools"
DEFAULT_OUT = ROOT / "sims" / "run2795" / "temporal_coupling.json"
DEFAULT_MD = ROOT / "sims" / "run2795" / "temporal_coupling.md"

DEFAULT_MAX_FILES = 25
DEFAULT_MIN_SHARED = 3
DEFAULT_MIN_COUPLING = 0.4
DEFAULT_MAX_P = 0.01
DEFAULT_MIN_LIFT = 2.0


def _load_touched_tests() -> Any:
    spec = importlib.util.spec_from_file_location("tools_touched_tests_tc", TOOLS_DIR / "touched_tests.py")
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _fisher_right_tail(n_commits: int, ca: int, cb: int, shared: int) -> float:
    """Exact one-sided hypergeometric p-value P(X >= shared) given N commits and marginals ca, cb."""
    if n_commits <= 0 or ca <= 0 or cb <= 0 or shared <= 0:
        return 1.0
    denom = math.comb(n_commits, cb)
    if denom == 0:
        return 1.0
    hi = min(ca, cb)
    if shared > hi:
        return 0.0
    total = 0
    for k in range(shared, hi + 1):
        if cb - k <= n_commits - ca:
            total += math.comb(ca, k) * math.comb(n_commits - ca, cb - k)
    return min(1.0, total / denom)


def compute_change_coupling(
    commits: list[set[str]],
    *,
    max_files: int = DEFAULT_MAX_FILES,
    min_shared: int = DEFAULT_MIN_SHARED,
    min_coupling: float = DEFAULT_MIN_COUPLING,
    max_p: float = DEFAULT_MAX_P,
    min_lift: float = DEFAULT_MIN_LIFT,
) -> dict[str, Any]:
    """Compute Tornhill's change coupling over a sequence of per-commit file sets."""
    kept = [c for c in commits if 2 <= len(c) <= max_files]
    n_kept = len(kept)
    file_counts: Counter[str] = Counter()
    pair_counts: Counter[tuple[str, str]] = Counter()
    for fset in kept:
        slist = sorted(fset)
        for f in slist:
            file_counts[f] += 1
        for i, a in enumerate(slist):
            for b in slist[i + 1:]:
                pair_counts[(a, b)] += 1

    pairs: list[dict[str, Any]] = []
    for (a, b), shared in pair_counts.items():
        if shared < min_shared:
            continue
        ca, cb = file_counts[a], file_counts[b]
        coupling = shared / min(ca, cb)
        if coupling < min_coupling - 1e-12:
            continue
        expected = (ca * cb) / max(1, n_kept)
        lift = shared / expected if expected > 0 else 0.0
        if lift < min_lift - 1e-12:
            continue
        pval = _fisher_right_tail(n_kept, ca, cb, shared)
        if pval > max_p + 1e-12:
            continue
        pairs.append({
            "a": a,
            "b": b,
            "shared": shared,
            "count_a": ca,
            "count_b": cb,
            "coupling": round(coupling, 4),
            "jaccard": round(shared / (ca + cb - shared), 4),
            "lift": round(lift, 3),
            "p_value": float(f"{pval:.3e}"),
        })
    pairs.sort(key=lambda r: (-r["coupling"], -r["shared"], r["p_value"], r["a"], r["b"]))
    return {
        "n_commits_total": len(commits),
        "n_commits_kept": n_kept,
        "max_files": max_files,
        "n_files_active": len(file_counts),
        "n_pairs": len(pairs),
        "pairs": pairs,
    }


def _reach_from(start: str, fwd: dict[str, list[str]]) -> set[str]:
    seen: set[str] = set()
    q = deque(fwd.get(start, ()))
    while q:
        cur = q.popleft()
        if cur not in seen:
            seen.add(cur)
            q.extend(fwd.get(cur, ()))
    return seen


def classify_import_relation(mod_a: str, mod_b: str, fwd: dict[str, list[str]]) -> str:
    """Classify pair relation against forward AST import graph."""
    if mod_b in fwd.get(mod_a, ()) or mod_a in fwd.get(mod_b, ()):
        if (".tests." in mod_a) != (".tests." in mod_b):
            return "test_mirror"
        return "direct_import"
    ra = _reach_from(mod_a, fwd)
    rb = _reach_from(mod_b, fwd)
    if mod_b in ra or mod_a in rb:
        if (".tests." in mod_a) != (".tests." in mod_b):
            return "test_mirror"
        return "transitive_import"
    # Check if one is the corresponding test of the other by naming convention
    if (".tests." in mod_a) != (".tests." in mod_b):
        sa = mod_a.replace("physics.tests.", "physics.")
        sb = mod_b.replace("physics.tests.", "physics.")
        if sa.rsplit(".", 1)[-1].removeprefix("test_") == sb.rsplit(".", 1)[-1].removeprefix("test_"):
            return "test_mirror"
    return "unlinked"


def _path_to_mod(rel_path: str) -> str | None:
    prefix = "src/python/physics/"
    if not (rel_path.startswith(prefix) and rel_path.endswith(".py")):
        return None
    sub = rel_path[len(prefix):-3]
    parts = sub.split("/")
    if parts[-1] == "__init__":
        return "physics" if len(parts) == 1 else "physics." + ".".join(parts[:-1])
    return "physics." + ".".join(parts)


def parse_git_commits(root: Path = ROOT) -> tuple[list[set[str]], list[set[str]]]:
    """Return (all_repo_commits, package_py_commits) mapped forward through renames to HEAD paths."""
    tracked = set(
        subprocess.check_output(["git", "-C", str(root), "ls-files"], text=True, encoding="utf-8").splitlines()
    )
    raw = subprocess.check_output(
        ["git", "-C", str(root), "log", "--no-merges", "--find-renames", "--name-status", "--pretty=format:__COMMIT__%H"],
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    alias: dict[str, str] = {}
    repo_commits: list[set[str]] = []
    pkg_commits: list[set[str]] = []
    cur_files: set[str] = set()
    in_commit = False

    def flush() -> None:
        if not in_commit:
            return
        kept_repo = {f for f in cur_files if f in tracked}
        if kept_repo:
            repo_commits.append(kept_repo)
        kept_pkg = {f for f in kept_repo if f.startswith("src/python/physics/") and f.endswith(".py")}
        if kept_pkg:
            pkg_commits.append(kept_pkg)

    for line in raw.splitlines():
        if line.startswith("__COMMIT__"):
            flush()
            cur_files = set()
            in_commit = True
            continue
        if not line.strip():
            continue
        parts = line.split("\t")
        status = parts[0]
        if status.startswith("R") and len(parts) >= 3:
            old_p, new_p = parts[1], parts[2]
            canon = alias.get(new_p, new_p)
            alias[old_p] = canon
            cur_files.add(canon)
        elif len(parts) >= 2:
            p = parts[-1]
            cur_files.add(alias.get(p, p))
    flush()
    return repo_commits, pkg_commits


def _unlinked_clusters(pairs: list[dict[str, Any]], min_coupling: float = 0.5) -> list[list[str]]:
    adj: dict[str, set[str]] = defaultdict(set)
    for p in pairs:
        if p["relation"] == "unlinked" and p["coupling"] >= min_coupling:
            adj[p["a"]].add(p["b"])
            adj[p["b"]].add(p["a"])
    seen: set[str] = set()
    comps: list[list[str]] = []
    for n in sorted(adj):
        if n in seen:
            continue
        comp: list[str] = []
        q = deque([n])
        seen.add(n)
        while q:
            cur = q.popleft()
            comp.append(cur)
            for nxt in sorted(adj[cur]):
                if nxt not in seen:
                    seen.add(nxt)
                    q.append(nxt)
        comps.append(sorted(comp))
    comps.sort(key=lambda c: (-len(c), c[0]))
    return comps


def compute_registry_cocitation(fwd: dict[str, list[str]], root: Path = ROOT) -> dict[str, Any]:
    """Extract registry record co-citations among physics.* modules."""
    pkg_dir = root / "src" / "python" / "physics"
    tt = _load_touched_tests()
    all_mods: set[str] = set()
    short_to_mods: dict[str, list[str]] = defaultdict(list)
    for p in pkg_dir.rglob("*.py"):
        if "__pycache__" in p.parts:
            continue
        mod = tt._path_to_module(p.relative_to(pkg_dir))
        all_mods.add(mod)
        short = mod.removeprefix("physics.")
        short_to_mods[short].append(mod)

    mod_re = re.compile(r"\b(?:physics\.)?(?:math|machine|modem|observer|tests)(?:\.[a-zA-Z0-9_]+)+\b")
    slash_re = re.compile(r"\b(?:physics/)?(?:math|machine|modem|observer|tests)(?:/[a-zA-Z0-9_]+)+\.py\b")
    rec_sets: list[set[str]] = []
    results_dir = root / "registry" / "results"
    if results_dir.is_dir():
        for jf in sorted(results_dir.glob("*.jsonl")):
            for line in jf.read_text(encoding="utf-8", errors="replace").splitlines():
                if not line.strip():
                    continue
                try:
                    rec = json.loads(line)
                except ValueError:
                    continue
                blob = " ".join(str(rec.get(k, "")) for k in ("title", "statement", "open"))
                found: set[str] = set()
                for tok in mod_re.findall(blob):
                    cand = tok if tok.startswith("physics.") else f"physics.{tok}"
                    parts = cand.split(".")
                    for k in range(len(parts), 1, -1):
                        sub = ".".join(parts[:k])
                        if sub in all_mods:
                            found.add(sub)
                            break
                for stok in slash_re.findall(blob):
                    norm = stok.removeprefix("physics/")[:-3].replace("/", ".")
                    cand = f"physics.{norm}"
                    if cand in all_mods:
                        found.add(cand)
                if len(found) >= 2:
                    rec_sets.append(found)

    res = compute_change_coupling(
        rec_sets,
        max_files=25,
        min_shared=2,
        min_coupling=0.4,
        max_p=0.05,
        min_lift=1.5,
    )
    for p in res["pairs"]:
        p["relation"] = classify_import_relation(p["a"], p["b"], fwd)
    res["n_records_with_multi_mods"] = len(rec_sets)
    return res


def analyze(root: Path = ROOT, max_files: int = DEFAULT_MAX_FILES) -> dict[str, Any]:
    t0 = time.perf_counter()
    tt = _load_touched_tests()
    fwd = tt.forward_import_graph(root=root)

    repo_commits, pkg_commits = parse_git_commits(root=root)
    pkg_res = compute_change_coupling(pkg_commits, max_files=max_files)
    for p in pkg_res["pairs"]:
        ma = _path_to_mod(p["a"])
        mb = _path_to_mod(p["b"])
        p["mod_a"] = ma
        p["mod_b"] = mb
        p["relation"] = classify_import_relation(ma, mb, fwd) if (ma and mb) else "unlinked"

    unlinked_pairs = [p for p in pkg_res["pairs"] if p["relation"] == "unlinked"]
    pkg_non_test_unlinked = [
        p for p in unlinked_pairs
        if not p["a"].startswith("src/python/physics/tests/") and not p["b"].startswith("src/python/physics/tests/")
    ]
    clusters = _unlinked_clusters(pkg_res["pairs"], min_coupling=0.5)

    repo_res = compute_change_coupling(repo_commits, max_files=max_files, min_shared=4, min_coupling=0.5)
    cross_layer = [
        p for p in repo_res["pairs"]
        if p["a"].split("/", 1)[0] != p["b"].split("/", 1)[0]
    ]

    sensitivity: dict[str, dict[str, int]] = {}
    for mf in (15, 25, 50):
        s_res = compute_change_coupling(pkg_commits, max_files=mf)
        sensitivity[f"max_{mf}"] = {
            "commits_kept": s_res["n_commits_kept"],
            "pairs": s_res["n_pairs"],
        }

    reg_res = compute_registry_cocitation(fwd, root=root)
    rel_counts = Counter(p["relation"] for p in pkg_res["pairs"])

    return {
        "version": 1,
        "elapsed_seconds": round(time.perf_counter() - t0, 3),
        "git_package": {
            **pkg_res,
            "relation_counts": dict(sorted(rel_counts.items())),
            "n_unlinked": len(unlinked_pairs),
            "n_unlinked_non_test": len(pkg_non_test_unlinked),
            "unlinked_non_test_top": pkg_non_test_unlinked[:40],
        },
        "unlinked_clusters": clusters,
        "git_repo_cross_layer": {
            "n_commits_total": repo_res["n_commits_total"],
            "n_commits_kept": repo_res["n_commits_kept"],
            "n_cross_layer_pairs": len(cross_layer),
            "top_pairs": cross_layer[:50],
        },
        "registry_cocitation": reg_res,
        "sensitivity": sensitivity,
    }


def write_outputs(data: dict[str, Any], out_json: Path, out_md: Path) -> None:
    out_json.parent.mkdir(parents=True, exist_ok=True)
    out_json.write_text(json.dumps(data, indent=1) + "\n", encoding="utf-8")

    pkg = data["git_package"]
    reg = data["registry_cocitation"]
    cross = data["git_repo_cross_layer"]
    lines = [
        "# Temporal Coupling (`sims/run2795/temporal_coupling.json`)",
        "",
        "Leads only — never acted on automatically.",
        "",
        f"- **Package git commits**: {pkg['n_commits_total']} total, {pkg['n_commits_kept']} kept (`<= {pkg['max_files']}` files)",
        f"- **Significant package pairs**: {pkg['n_pairs']} (`{pkg['relation_counts']}`)",
        f"- **Unlinked pairs (no import path in either direction)**: {pkg['n_unlinked']} total, {pkg['n_unlinked_non_test']} non-test library pairs",
        f"- **Unlinked clusters (coupling >= 0.5)**: {len(data['unlinked_clusters'])}",
        f"- **Repo cross-layer pairs (`shared >= 4, coupling >= 0.5`)**: {cross['n_cross_layer_pairs']}",
        f"- **Registry co-citation pairs**: {reg['n_pairs']} across {reg['n_records_with_multi_mods']} multi-module records",
        f"- **Sensitivity to bulk cap**: {data['sensitivity']}",
        "",
        "## Top Unlinked Package Library Pairs (No Import Path)",
        "",
        "| File A | File B | Shared | Coupling | Lift | p-value |",
        "|---|---|---:|---:|---:|---:|",
    ]
    for p in pkg["unlinked_non_test_top"][:25]:
        sa = p["a"].removeprefix("src/python/physics/")
        sb = p["b"].removeprefix("src/python/physics/")
        lines.append(f"| `{sa}` | `{sb}` | {p['shared']} | {p['coupling']:.3f} | {p['lift']:.1f} | {p['p_value']:.2e} |")

    lines.extend([
        "",
        "## Unlinked Clusters (`coupling >= 0.5`)",
        "",
    ])
    for idx, cl in enumerate(data["unlinked_clusters"][:15], 1):
        short = [x.removeprefix("src/python/physics/") for x in cl]
        lines.append(f"- Cluster {idx} ({len(cl)}): " + ", ".join(f"`{x}`" for x in short))

    lines.extend([
        "",
        "## Top Registry Co-Citation Pairs (Unlinked)",
        "",
        "| Module A | Module B | Shared | Coupling | Relation |",
        "|---|---|---:|---:|---|",
    ])
    unlinked_reg = [p for p in reg["pairs"] if p["relation"] == "unlinked"]
    for p in unlinked_reg[:20]:
        lines.append(f"| `{p['a']}` | `{p['b']}` | {p['shared']} | {p['coupling']:.3f} | {p['relation']} |")

    out_md.write_text("\n".join(lines) + "\n", encoding="utf-8")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Analyze git temporal coupling and registry co-citation.")
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT, help="Output JSON path.")
    ap.add_argument("--max-files", type=int, default=DEFAULT_MAX_FILES, help="Exclude commits touching more than N files.")
    args = ap.parse_args(argv)
    data = analyze(root=ROOT, max_files=args.max_files)
    write_outputs(data, args.out, args.out.with_suffix(".md"))
    pkg = data["git_package"]
    print(
        f"Temporal coupling done in {data['elapsed_seconds']}s: "
        f"{pkg['n_pairs']} pkg pairs ({pkg['n_unlinked']} unlinked, {pkg['n_unlinked_non_test']} non-test), "
        f"{len(data['unlinked_clusters'])} clusters, {data['registry_cocitation']['n_pairs']} registry pairs.",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
