"""Coulomb from the net: relativity falls out of the walk, and what the net's core costs at the real alpha (run 2536)."""
from __future__ import annotations

import math

from physics import codata
from physics.atoms import coulomb_from_the_net as CN

ALPHA = codata.value("fine-structure constant")[0]
QUARTER, EIGHTH = math.pi / 4, math.pi / 8


def test_the_walk_runs_light_at_one_step_a_tick() -> None:
    """Along a link direction omega = q^2/(2t) - q^4 (1/(24 t) + 1/(8 t^3)) + O(q^6), t = tan m: halving q cuts the
    remainder 64-fold. The -q^4/(8 t^3) is relativity's -p^4/(8 M^3 c^2) with M = t and c = 1; lambda_C = 1/t."""
    for m in (QUARTER, EIGHTH):
        rest = [CN.dispersion_along_a_link_direction(q, m) - CN.dispersion_series(q, m) for q in (0.08, 0.04)]
        assert abs(rest[0] / rest[1] / 64 - 1) < 0.03, rest
    assert abs(CN.compton_length(QUARTER) - 1) < 1e-12


def test_the_nets_ground_lies_deeper_by_c_over_a_B_squared() -> None:
    """delta_1s = E_1s/E1c - 1: 0.50 at a_B = 4 (run 1933's core); a_B^2 delta settles near 4 at m = pi/4 (a_B = 8, 12, 16)."""
    assert abs(CN.core_shift(4.0, QUARTER) - 0.5014) < 2e-3
    for a in (8.0, 12.0, 16.0):
        assert 3.9 < a * a * CN.core_shift(a, QUARTER) < 4.4


def test_relativity_falls_out_of_the_walk_five_quarters_alpha_squared() -> None:
    """C(m) = 5/(4 tan^2 m) + C_lat: between m = pi/8 and pi/4 the relativistic part moves by 5/4 (cot^2(pi/8) - 1) =
    6.03, the net's part not at all. Measured: 6.93 at a_B = 12, 6.21 at a_B = 16, closing in on 6.03."""
    want = CN.relativistic_part(EIGHTH) - CN.relativistic_part(QUARTER)
    assert abs(want - 1.25 * (1 / math.tan(EIGHTH) ** 2 - 1)) < 1e-12 and abs(want - 6.03) < 0.01
    gap = {a: a * a * (CN.core_shift(a, EIGHTH) - CN.core_shift(a, QUARTER)) for a in (12.0, 16.0)}
    assert abs(gap[16.0] - want) < abs(gap[12.0] - want)
    assert abs(gap[16.0] / want - 1) < 0.04, gap


def test_the_nets_own_part_is_the_same_at_both_mass_angles() -> None:
    """C_lat = a_B^2 delta - 5/(4 tan^2 m) at a_B = 16: 2.87 at pi/4, 3.05 at pi/8, within 10 per cent of each other."""
    c4, c8 = CN.lattice_part(16.0, QUARTER), CN.lattice_part(16.0, EIGHTH)
    assert 2.5 < c4 < 3.3 and 2.5 < c8 < 3.3
    assert abs(c8 / c4 - 1) < 0.10


def test_hydrogen_bounds_the_step_below_four_femtometres() -> None:
    """At the real alpha the net's share of the 1s is C_lat alpha^2 tan^2 m; hydrogen's s levels leave half a per cent of
    the 1s Lamb shift (1.2e-8 of the Rydberg). With C_lat = 2.9: tan m <= 9e-3, a step at most 1/110 of the electron's
    reduced Compton length, 3.4 fm (CODATA)."""
    allowed = CN.allowed_share(ALPHA)
    assert 1.0e-8 < allowed < 1.5e-8
    C_lat = 0.5 * (CN.lattice_part(16.0, QUARTER) + CN.lattice_part(16.0, EIGHTH))
    t = CN.largest_tan_m(ALPHA, C_lat)
    assert abs(CN.net_share_at(ALPHA, math.atan(t), C_lat) / allowed - 1) < 1e-9
    assert 8e-3 < t < 1e-2
    assert 3.0e-15 < CN.largest_step_m(ALPHA, C_lat) < 4.0e-15


def main() -> int:
    for name, fn in list(globals().items()):
        if name.startswith("test_") and callable(fn):
            fn()
            print("ok", name, flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
