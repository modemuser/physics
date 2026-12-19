"""The ONE series (the owner, 19 Dec): the records of this line of work carry the ids ONE-001, ONE-002, ... with no gap,
in the order of the placeholders they were written under; the placeholder each came from is kept in
registry/one-ids.json. Earlier series (CRY-nnn, BOT-nnn, ...) keep their ids. A new record on a branch is ONE-NEW-n
and takes the next ONE-nnn at the merge. The run folders (sims/) are renamed with the rest: a
run's notes point to the record as it is called now, and the mapping keeps what it was called then.

Run: python tools/test_one_ids.py
"""
from __future__ import annotations

import glob
import json
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MAPPING = os.path.join(ROOT, "registry", "one-ids.json")
OLD = re.compile(r"CRY(-|_|\\_)(\\allowbreak\{\})?NEW")


def _records() -> list[dict]:
    out = []
    for path in sorted(glob.glob(os.path.join(ROOT, "registry", "results", "*.jsonl"))):
        with open(path, encoding="utf-8") as f:
            out += [json.loads(line) for line in f if line.strip()]
    return out


def _mapping() -> dict[str, str]:
    assert os.path.isfile(MAPPING), "registry/one-ids.json is missing: the placeholder each ONE id came from"
    with open(MAPPING, encoding="utf-8") as f:
        return json.load(f)


def test_the_series_is_dense_and_in_the_placeholders_order() -> None:
    m = _mapping()
    assert m and all(re.fullmatch(r"CRY-NEW-\d+", k) for k in m), "keys are the placeholders"
    by_n = sorted(m, key=lambda k: int(k.rsplit("-", 1)[1]))
    assert [m[k] for k in by_n] == [f"ONE-{i:03d}" for i in range(1, len(m) + 1)], "not dense in the placeholders' order"


def test_the_records_are_the_series() -> None:
    ids = {r["id"] for r in _records() if r["id"].startswith("ONE-") and "-NEW-" not in r["id"]}
    dense = {f"ONE-{i:03d}" for i in range(1, len(ids) + 1)}
    assert ids == dense, sorted(ids ^ dense)[:10]
    # the mapping keeps the placeholder of the first ids only; a later record took the series' next id at its merge
    assert set(_mapping().values()) <= ids, sorted(set(_mapping().values()) - ids)[:10]
    assert not [r["id"] for r in _records() if OLD.search(r["id"])], "a record still carries a placeholder id"


def test_no_file_names_a_placeholder() -> None:
    files = subprocess.run(["git", "grep", "-l", "-E", OLD.pattern, "--", ".", ":!registry/one-ids.json",
                            ":!tools/test_one_ids.py"], cwd=ROOT, capture_output=True, text=True).stdout.split()
    assert not files, f"{len(files)} files still name CRY-NEW: {files[:8]}"


def test_every_test_named_for_a_record_names_one_that_exists() -> None:
    ids = {r["id"] for r in _records()}
    names = subprocess.run(["git", "grep", "-h", "-o", "-E", r"def test_ONE_[0-9]+", "--", "src/python"], cwd=ROOT,
                           capture_output=True, text=True).stdout.split("\n")
    wanted = {"ONE-" + n.rsplit("_", 1)[1] for n in names if n}
    assert wanted and wanted <= ids, sorted(wanted - ids)[:10]


def test_the_registry_check_passes_without_the_branch_flag() -> None:
    r = subprocess.run([sys.executable, "scripts/registry.py", "check"], cwd=ROOT, capture_output=True, text=True)
    assert r.returncode == 0, r.stdout[-600:]


def test_a_new_record_is_one_new_and_the_next_id_is_the_series_next() -> None:
    text = open(os.path.join(ROOT, "CONTRIBUTING.md"), encoding="utf-8").read()
    assert "`ONE-NEW-1`" in text and "CRY-NEW" not in text
    r = subprocess.run([sys.executable, "scripts/registry.py", "next", "crystal"], cwd=ROOT, capture_output=True, text=True)
    n = len({x["id"] for x in _records() if x["id"].startswith("ONE-") and "-NEW-" not in x["id"]})
    assert r.stdout.strip() == f"ONE-{n + 1:03d}", r.stdout


def main() -> int:
    bad = 0
    for name, fn in sorted(globals().items()):
        if name.startswith("test_") and callable(fn):
            try:
                fn(); print("ok", name)
            except AssertionError as e:
                bad += 1; print("FAIL", name, str(e)[:300])
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
