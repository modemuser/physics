"""The bulk and its boundary quasicrystal (run 2730, CRY-NEW-526).

The modem's part of tests/math/e8/test_bulk_boundary.py (18 Dec: math reads nothing of physics, and a test that reads
the modem stands under tests/modem); the math stays in tests/math/e8/test_bulk_boundary.py."""
from __future__ import annotations

import math
import sys

import numpy as np

from physics.math import alphabet
from physics.tests.targets import run_module


# ------------------------------------------------------------------------------ 5. the Weyl transformation

def test_bdfs_global_coordinate_is_the_modems_projection() -> None:
    """Target (BDF eq. 12): ds^2 = (d rho^2 + sin^2 rho dOmega^2)/cos^2 rho is the hyperbolic metric
    dr^2 + sinh^2 r dOmega^2 with cos rho cosh r = 1, sin rho = tanh r: the modem's u = sin theta = tanh phi
    (modem.projection) with theta = rho and phi = r, the geodesic depth."""
    from physics.modem import projection as P
    for u in np.linspace(-0.95, 0.95, 39):
        rho, r = P.theta_of_u(float(u)), P.phi_of_u(float(u))
        assert abs(math.cos(rho) * math.cosh(r) - 1) < 1e-12
        assert abs(math.sinh(r) - math.tan(rho)) < 1e-9                       # sin^2 rho / cos^2 rho = sinh^2 r
        h = 1e-6
        dr = (P.phi_of_u(math.sin(rho + h)) - P.phi_of_u(math.sin(rho - h))) / (2 * h)
        assert abs(dr - 1 / math.cos(rho)) < 1e-5                             # d rho^2 / cos^2 rho = dr^2


def test_bdfs_weyl_transformation_is_a_shift_of_the_modems_depth() -> None:
    """Target (BDF eqs. 13, 14): approaching the boundary at rho = turn/4 - eps f(x), the profile f -> f/Omega
    multiplies the induced metric by Omega^2. In the modem's terms: the depth phi -> phi + ln Omega; the surface's
    metric sinh^2 phi grows by Omega^2 as phi -> oo, and the clock N = exp(-2 phi) falls by Omega^2."""
    from physics.modem import projection as P
    for Om in (1.5, 2.0, alphabet.phi() ** 2):
        for u in (0.999, 0.99999, 0.9999999):
            r = P.phi_of_u(u)
            r2 = r + math.log(Om)
            assert abs(math.sinh(r2) ** 2 / math.sinh(r) ** 2 / Om ** 2 - 1) < 4 * (1 - u)
            eps, eps2 = math.acos(u), math.acos(math.tanh(r2))               # turn/4 - rho = arccos(sin rho)
            assert abs(eps / eps2 / Om - 1) < 4 * (1 - u)
    h = P.from_counts(1, 4)                                                    # E = 1, Q = 4: u = 3/5
    assert h.N is not None and abs(float(h.N) - math.exp(-2 * h.phi)) < 1e-12


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
