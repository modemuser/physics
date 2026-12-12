"""Run 2334: the first molecule on the net (physics.matter.molecule)."""
from __future__ import annotations

import sys

from physics.matter import molecule as M

L, AB = 96, 8.0


def test_h2plus_binds_near_two_radii_and_h2_binds_only_in_the_singlet() -> None:
    """At R = 1.87 a (14 sites on the axis) H2+ lies 0.21 |e_1s| below an atom and a proton; at R = 1.60 a the H2
    singlet lies 0.19 below two atoms and the triplet 0.42 above."""
    ref = M.atom_reference(L, AB)
    e1 = ref["e_1s"]
    r14 = M.h2((14, 0, 0), L, AB)
    assert -0.23 < (r14["h2plus_g"] - e1) / abs(e1) < -0.19
    assert r14["h2plus_u"] > e1
    r12 = M.h2((12, 0, 0), L, AB)
    assert -0.21 < (r12["singlet"] - 2 * e1) / abs(e1) < -0.17
    assert (r12["triplet"] - 2 * e1) / abs(e1) > 0.3


def main() -> int:
    test_h2plus_binds_near_two_radii_and_h2_binds_only_in_the_singlet()
    print("ok test_h2plus_binds_near_two_radii_and_h2_binds_only_in_the_singlet")
    return 0


if __name__ == "__main__":
    sys.exit(main())
