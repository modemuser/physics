"""Read the registry for the experiment tests: the established results (registry/established.json) and the named laws (records with a name and no part_of)."""
from __future__ import annotations

import json
from pathlib import Path
from typing import Any, cast

ROOT = Path(__file__).resolve().parents[4]   # the repository (this file is src/python/physics/tests/registry.py)


def established() -> list[dict[str, Any]]:
    data = json.loads((ROOT / "registry" / "established.json").read_text())
    return cast(list[dict[str, Any]], data)


def crystal() -> dict[str, dict[str, Any]]:
    out: dict[str, dict[str, Any]] = {}
    for line in (ROOT / "registry" / "results" / "crystal.jsonl").read_text().splitlines():
        if line.strip():
            r = cast(dict[str, Any], json.loads(line))
            out[str(r["id"])] = r
    return out


def named_laws() -> list[dict[str, Any]]:
    """Records of the clean crystal with a name and no part_of."""
    return [r for r in crystal().values() if r.get("name") and not r.get("part_of")]
