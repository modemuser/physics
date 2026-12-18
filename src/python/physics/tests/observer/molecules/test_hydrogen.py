"""Run 2334: the first molecule on the net (physics.observer.molecules.hydrogen)."""
from __future__ import annotations

import sys

import numpy as np

from physics.observer.molecules import hydrogen as M

L, AB = 96, 8.0  # run 2334 grid (1.5x net_box_L=64, 2x a_B=4.0): a ~ 7.48 sites resolves R = 1.60..1.87 a on BCC sites (12,0,0), (14,0,0) with < 0.004 |e_1s| box-image tail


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


def test_let_go_the_protons_swing_and_stay_bound() -> None:
    """Run 2335: released on run 2334's singlet curve with m_p/2, the protons swing about R_e and the lowest of 9
    vibrational levels lies 0.0165 |e_1s| above the bottom of a 0.19 well: bound without being held."""
    import json
    import os
    here = os.path.dirname(__file__)
    d = json.load(open(os.path.join(here, "..", "..", "..", "..", "..", "..", "sims", "run2334", "results.json")))
    rows = sorted((r for r in d["rows"] if r["b"][1] == 0), key=lambda r: r["R_a"])
    out = M.let_go(np.array([r["R_a"] for r in rows]), np.array([r["singlet"] for r in rows]))
    assert 1.1 < out["swing"][0] and out["swing"][1] < 2.0
    assert out["levels"] == 9 and 0.010 < out["zero_point"] < 0.025 and out["D_0"] > 0.15
    assert 3000 < out["omega_e_cm"] < 4400


def main() -> int:
    test_h2plus_binds_near_two_radii_and_h2_binds_only_in_the_singlet()
    print("ok test_h2plus_binds_near_two_radii_and_h2_binds_only_in_the_singlet")
    test_let_go_the_protons_swing_and_stay_bound()
    print("ok test_let_go_the_protons_swing_and_stay_bound")
    return 0


if __name__ == "__main__":
    sys.exit(main())
