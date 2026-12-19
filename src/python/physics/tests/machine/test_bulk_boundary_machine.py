"""The bulk and its boundary quasicrystal (run 2730, CRY-NEW-526).

The machine's part of tests/math/e8/test_bulk_boundary.py (18 Dec: math reads nothing of physics, and a test that reads
the machine stands under tests/machine); the math stays in tests/math/e8/test_bulk_boundary.py."""
from __future__ import annotations

import sys

import numpy as np

from physics.math import alphabet
from physics.math.e8 import bulk as B
from physics.tests.targets import run_module
from physics.tests.math.e8.test_bulk_boundary import bdf_cell_matrix


# ------------------------------------------------------------------------------ 4. self-sameness from E8

def test_e8s_golden_multiplication_squared_is_bdfs_inflation_of_e10s_tiling() -> None:
    """Target (BDF Fig. 3: the {7,3} cells inflate as (2, 3) -> (223, 23), self-same under it, BDF sec. II): E8's
    multiplication by phi (math.e8.icosian, an integer matrix with Phi^2 = Phi + 1) squared, on the Z[phi]-line of a root
    e (basis Phi e, e), is BDF's {7,3} cell matrix [[2, 1], [1, 1]] exactly; the {7,3} tiling is E10's (the
    previous tests). Its inverse is integral (det 1): the deflation is lossless."""
    from physics.machine import tick
    M2 = B.golden_line_inflation(2, tick.applied())
    assert M2 == bdf_cell_matrix(7, 3)
    assert all(B.golden_line_inflation(2, tick.applied(), root=i) == M2 for i in range(8))
    inv = B.golden_line_inflation(-2, tick.applied())
    assert (np.array(M2) @ np.array(inv) == np.eye(2, dtype=int)).all()
    assert all(isinstance(x, int) for row in inv for x in row)


def test_the_353_rings_grow_by_phi_to_the_eighth() -> None:
    """Target (BDF sec. VIII; Nemeth 2017): vertex completion in the {3,5,3} honeycomb from one icosahedron grows by
    N_(k+1)/N_k -> phi^8 (phi^8 + phi^-8 = 47), a power of the golden ratio, a Pisot number. Computed on the Coxeter
    group [3,5,3] over Z[phi] at layers=3 (asymptotic subleading transient O(phi^-16) ~ 4.5e-4, within 1e-3); phi^8 is
    the eigenvalue of E8's Phi^8."""
    from physics.machine import tick
    rings = B.honeycomb_rings((3, 5, 3), layers=3)
    n = [sum(r.values()) for r in rings]
    target = alphabet.phi() ** 8
    assert abs(n[-1] / n[-2] - target) / target < 1e-3, n  # tolerance: finite layers=3 transient O(phi^-16) ~ 4.5e-4
    assert abs(B.largest_eigenvalue(B.golden_line_inflation(8, tick.applied())) - target) < 1e-9  # tolerance: eigensolver float rounding


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
