"""Read the registry for the experiment tests: the established results (registry/established.json) and the named laws (records with a name and no part_of)."""
from __future__ import annotations

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]   # the repository (this file is src/python/physics/tests/registry.py)


def established() -> list[dict]:
    return json.loads((ROOT / "registry" / "established.json").read_text())


def crystal() -> dict[str, dict]:
    out = {}
    for line in (ROOT / "registry" / "results" / "crystal.jsonl").read_text().splitlines():
        if line.strip():
            r = json.loads(line)
            out[r["id"]] = r
    return out


def named_laws() -> list[dict]:
    """Records of the clean crystal with a name and no part_of."""
    return [r for r in crystal().values() if r.get("name") and not r.get("part_of")]
