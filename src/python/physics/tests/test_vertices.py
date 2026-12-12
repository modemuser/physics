"""Tests for physics.vertices: the meetings of three, the corners of Feynman diagrams (run 2280).
Run: .venv/bin/python -m physics.tests.test_vertices

  - 2240 triples a + b + c = 0; in the tick's frame 23 rows, each on the Standard Model's list or marked beyond it
  - the W meets only left-handed things (and the X); gluons only quarks (and the X); gauge corners keep the family
  - mass corners never join two fermions of one family inside one E8
  - old labels: the W meets only left fermions, Higgs roots and roots beyond the Standard Model
"""
from __future__ import annotations

from collections import Counter

from .. import vertices as v

SLOW: list[str] = []


def test_count() -> None:
    assert len(v.triples()) == 2240


def test_every_row_mapped() -> None:
    rows = v.compare("tick")
    assert len(rows) == 23 and all(st != "unmapped" for _, _, _, st, _ in rows)
    tot: Counter[str] = Counter()
    for _, n, _, st, _ in rows:
        tot[st] += n
    assert tot == Counter({"SM": 202, "SM, Higgs": 660, "beyond": 1378})


def test_w_and_gluon_meet() -> None:
    assert set(v.meets("W")) == {"Q", "Qbar", "L", "Lbar", "X"}
    assert set(v.meets("gluon")) == {"Q", "Qbar", "u^c", "ubar(u)", "d^c", "dbar", "X"}
    old = set(v.meets("W_boson", "old"))
    assert not old & {"e^c", "nu^c", "u^c", "d^c", "-e^c", "-nu^c", "-u^c", "-d^c"}


def test_gauge_keeps_family_mass_never_same() -> None:
    for key, n, same, st, _ in v.compare("tick"):
        if st == "SM":
            assert key == ("gluon", "gluon", "gluon") or same == n
    fam = v.yukawa_families()
    assert fam == {"down": Counter({"outside": 360}), "up": Counter({"different": 240}), "lepton": Counter({"outside": 120})}


def run() -> None:
    for name, f in list(globals().items()):
        if name.startswith("test_") and callable(f):
            f()
            print("ok", name)


if __name__ == "__main__":
    run()
