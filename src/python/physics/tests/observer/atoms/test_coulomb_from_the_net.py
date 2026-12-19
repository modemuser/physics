"""Coulomb from the net: relativity falls out of the walk, and what the net's core costs at the real alpha (run 2536)."""
from __future__ import annotations

import math
import os

from physics.math import alphabet
from physics.data import codata
from physics.observer.atoms import coulomb_from_the_net as CN

ALPHA = codata.value("fine-structure constant")[0]
QUARTER, EIGHTH = alphabet.turn() / 8, alphabet.turn() / 8 / 2     # the mass angles pi/4 and pi/8: an eighth, a sixteenth of the turn
SLOW: list[str] = ["test_with_two_chiralities_the_1s_is_brown_and_ravenhalls_not_klein_gordons"]


def test_the_walk_runs_light_at_one_step_a_tick() -> None:
    """Along a link direction omega = q^2/(2t) - q^4 (1/(24 t) + 1/(8 t^3)) + O(q^6), t = tan m: halving q cuts the
    remainder 64-fold. The -q^4/(8 t^3) is relativity's -p^4/(8 M^3 c^2) with M = t and c = 1; lambda_C = 1/t."""
    for m in (QUARTER, EIGHTH):
        rest = [CN.dispersion_along_a_link_direction(q, m) - CN.dispersion_series(q, m) for q in (0.08, 0.04)]
        assert abs(rest[0] / rest[1] / 64 - 1) < 0.03, rest
    assert abs(CN.compton_length(QUARTER) - 1) < 1e-12


def test_the_1s_needs_one_place_an_orbit_of_the_cube() -> None:
    """The net and -g K(r) keep the cube's 48 symmetries about the heavy place; the 1s is their trivial representation.
    The orbits 0 <= x <= y <= z <= L/2 cover the L^3/4 places once each, and the 1s solved on the orbits is the 1s
    solved on every place (a_B = 4, L = 48 at m = pi/4; a_B = 3, L = 32 at m = pi/8)."""
    from physics.observer.atoms import on_the_net
    for side in (32, 48, 50):
        orbits, places = on_the_net.net_orbit_count(side)
        assert places == side ** 3 // 4 and orbits < places // 24
    for a, m, side in ((4.0, QUARTER, 48), (3.0, EIGHTH, 32)):
        assert abs(CN.core_shift(a, m, side) - CN.core_shift_by_places(a, m, side)) < 1e-10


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


def test_with_two_chiralities_the_1s_is_brown_and_ravenhalls_not_klein_gordons() -> None:
    """Run 2537, alpha = 0.3: on the no-pair two-chirality walk the 1s, its momentum cutoff removed (linear in
    1/(q_c a_B)^2 from n_max = 19, 22 in a box of 14 a_B; the same limits as from 30, 34 in run 2265's 22 a_B, five
    times faster), is 0.0377 at m = 0.2 and 0.0331 at m = 0.1. delta = delta_0 + C alpha^2 tan^2 m
    gives delta_0 = 0.0316 against Brown and Ravenhall's 0.0317 (Dirac's 0.0236, Klein and Gordon's 0.140), C = 1.65.
    With spin the walk's ground is the no-pair Dirac 1s; the scalar walk's was Klein and Gordon's (run 2536).
    tolerance: 0.03 (3 per cent) covers finite momentum-cutoff extrapolation (n_max = 19, 22) and linear m -> 0 extrapolation in tan^2 m; 0.002 and 2e-4 cover 3- and 4-decimal rounding of textbook Klein-Gordon and Dirac 1s values at alpha = 0.3."""
    a = 0.3
    d2, d1 = CN.cutoff_limit(a, 0.2), CN.cutoff_limit(a, 0.1)
    t2, t1 = math.tan(0.2) ** 2, math.tan(0.1) ** 2
    K = (d2 - d1) / (t2 - t1)
    d0 = d1 - K * t1
    br, dirac, kg = CN.brown_ravenhall_1s(a), CN.dirac_1s(a), CN.klein_gordon_1s(a)
    assert dirac < br < kg and abs(kg - 0.140) < 0.002 and abs(dirac - 0.0236) < 2e-4
    assert abs(d0 / br - 1) < 0.03, (d0, br)
    assert 1.3 < K / (a * a) < 2.0, K / (a * a)


def test_on_a_small_ball_the_spin_walks_1s_reaches_brown_and_ravenhalls() -> None:
    """Target: Brown and Ravenhall's no-pair Dirac 1s at alpha = 0.3 (delta_0 = 0.0317; Dirac's 0.0236, Klein and
    Gordon's 0.140). Fast level-1 pin of SLOW test_with_two_chiralities_the_1s_is_brown_and_ravenhalls_not_klein_gordons:
    the cutoff removed from n_max = 10, 12 (in place of 19, 22) at m = 0.2 and 0.1, then m -> 0, reaches it within five
    per cent.
    tolerance: 0.05 (5 per cent) covers the coarser n_max = (10, 12) momentum-cutoff extrapolation and linear m -> 0 extrapolation in the fast level-1 pin."""
    a = 0.3
    d2, d1 = CN.cutoff_limit(a, 0.2, n_maxs=(10, 12)), CN.cutoff_limit(a, 0.1, n_maxs=(10, 12))
    t2, t1 = math.tan(0.2) ** 2, math.tan(0.1) ** 2
    d0 = d1 - (d2 - d1) / (t2 - t1) * t1
    br, dirac, kg = CN.brown_ravenhall_1s(a), CN.dirac_1s(a), CN.klein_gordon_1s(a)
    assert dirac < br < kg and abs(kg - 0.140) < 0.002 and abs(dirac - 0.0236) < 2e-4
    assert abs(d0 / br - 1) < 0.05, (d0, br)


def main() -> int:
    for name, fn in list(globals().items()):
        if name.startswith("test_") and callable(fn) and (name not in SLOW or os.environ.get("CORE_SLOW") == "1"):
            fn()
            print("ok", name, flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
