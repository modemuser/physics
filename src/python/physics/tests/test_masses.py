"""Tests for physics.particles.masses (run 2311): the day's masses on the ring of five."""
from __future__ import annotations

import math
from collections import Counter

import numpy as np

from physics import particles as P
from physics.e8 import ROOTS
from physics.particles import feynman as F, masses as MS

PHI = (1 + math.sqrt(5)) / 2


def test_the_tick_moves_the_ring_by_one_and_keeps_names() -> None:
    sh = [MS.ring_shift(r) for r in ROOTS]
    assert Counter(s[1] for s in sh if s) == {1: 220}
    assert all(s[0] == P.particle(r).name for r, s in zip(ROOTS, sh) if s)


def test_electron_masses_are_the_ring_modes() -> None:
    """m^2 = 9 * {2 (k = 0), 15 + 4 phi (|k| = 1), 19 - 4 phi (|k| = 2)}; five L(-1) without a partner, one per mode."""
    M = F.corner_matrix(MS.standing_higgs(), True)
    D = MS.day(M)
    e = MS.select(lambda p: p.name == "e")
    L = MS.select(lambda p: p.name == "L" and p.charge == -1)
    ms = MS.masses_by_mode(D, e, L)
    want = {0: 18.0, 1: 9 * (15 + 4 * PHI), -1: 9 * (15 + 4 * PHI), 2: 9 * (19 - 4 * PHI), -2: 9 * (19 - 4 * PHI)}
    massive = [m for m in ms if m.m > 1e-9]
    assert sorted(m.k_left for m in massive) == [-2, -1, 0, 1, 2]
    assert all(abs(m.m ** 2 - want[m.k_left]) < 1e-8 for m in massive)
    assert sorted(m.k_left for m in ms if m.m <= 1e-9) == [-2, -1, 0, 1, 2]


def test_only_the_five_carrier_mixes_the_ring_modes() -> None:
    M = F.corner_matrix(MS.standing_higgs(), True)
    e = MS.select(lambda p: p.name == "e")
    L = MS.select(lambda p: p.name == "L" and p.charge == -1)
    for d in (1, 2, 3):
        MS.masses_by_mode(MS.day(M, 0.0, d), e, L)          # raises if the modes mix
    try:
        MS.masses_by_mode(MS.day(M, 0.0, 5), e, L)
        raise AssertionError("the five-carrier should mix the ring modes")
    except ValueError:
        pass


if __name__ == "__main__":
    for n in ("test_the_tick_moves_the_ring_by_one_and_keeps_names", "test_electron_masses_are_the_ring_modes",
              "test_only_the_five_carrier_mixes_the_ring_modes"):
        globals()[n](); print("ok", n)
