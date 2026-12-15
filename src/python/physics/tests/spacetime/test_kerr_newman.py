"""One spinning charge, two g's (run 2707; physics.spacetime.kerr_newman).

The chapter (targets first, each with its source):
    (a) Carter, Phys. Rev. 174, 1559 (1968), doi:10.1103/PhysRev.174.1559: the Kerr-Newman exterior's magnetic moment
        is mu = Q a, so g = 2 M mu/(Q J) = 2                                       test_kerr_newman_moment_is_q_a
    (b) Dirac, Proc. R. Soc. A 117, 610 (1928), doi:10.1098/rspa.1928.0023: the electron's g = 2 at tree level;
        the measured g - 2 is particles.anomalous_moment's target (expected failure there, lined up here)
                                                                                    test_walk_g_is_diracs,
                                                                                    test_anomaly_lines_up_with_anomalous_moment
    (c) Lense and Thirring 1918 with the equivalence principle: spin and orbital angular momentum drag alike, the
        gravitational spin/orbit ratio is 1                                         test_spin_drags_like_orbit
    (d) Newman et al., J. Math. Phys. 6, 918 (1965), doi:10.1063/1.1704351: r_+- = M +- sqrt(M^2 - a^2 - Q^2); the
        clock stops only for a^2 + Q^2 <= M^2                                       test_kerr_newman_clock_stops,
                                                                                    test_no_stop_beyond_extremal
    (e) the electron (CODATA 2022): a/M ~ 1e44 and Q/M ~ 1e21 in geometric units; the clock never stops; the
        package's electron is a regular object with g = 2 and the Kerr-Newman far fields: electric Q/r^2, magnetic
        dipole Q a, gravitomagnetic -2 J sin^2(theta)/r                             test_electron_has_no_stop,
                                                                                    test_electron_is_regular_with_kn_far_fields
"""
from __future__ import annotations

import math
import sys

from physics.data import codata
from physics.particles import anomalous_moment as A
from physics.spacetime import kerr_newman as KN
from physics.tests.targets import expected_failure, run_module


def _constants() -> tuple:
    v = lambda k: codata.value(k)[0]
    return tuple(v(k) for k in ("Newtonian constant of gravitation", "speed of light in vacuum", "reduced Planck constant",
                                "electron mass", "elementary charge", "vacuum electric permittivity"))


def test_kerr_newman_moment_is_q_a() -> None:
    """(a) far from Kerr-Newman, A_phi -> -Q a sin^2(theta)/r: mu = Q a, g = 2."""
    assert KN.kn_dipole_over_qa() == 1
    assert KN.kn_g() == 2


def test_walk_g_is_diracs() -> None:
    """(b) the walk's link current: sum x x j = 2S/tan m against L/tan m, g = 2 at every mass angle."""
    for m in (0.1, 0.3, 0.6):
        assert abs(KN.g_em(m) - 2) < 1e-5


def test_anomaly_lines_up_with_anomalous_moment() -> None:
    """(b) the electron's g at tree level is the anomalous-moment module's Dirac g (one code, not two)."""
    assert abs(KN.g_em(0.3) - A.dirac_g(0.3)) < 1e-12


@expected_failure(KN.drag_reason())
def test_spin_drags_like_orbit() -> None:
    """(c) the same state's gravitational spin/orbit drag ratio is 1, at every mass angle."""
    for m in (0.1, 0.3, 0.6):
        assert abs(KN.g_grav(m) - 1) < 1e-5, KN.g_grav(m)


def test_symmetric_source_gives_two_r_over_one_plus_r() -> None:
    """Fact (run 2186's formula, now in the package): with the symmetric source (m j_N + pi)/2 the ratio is 2r/(1+r),
    r = m/tan m; the momentum density carries no spin."""
    from physics import config
    with config.override(spin_drag_source="symmetric"):
        for m in (0.1, 0.3, 0.6):
            r = m / math.tan(m)
            assert abs(KN.g_grav(m) - 2 * r / (1 + r)) < 1e-5
            assert abs(KN.momentum_spin_moment(m)) < 1e-9


def test_kerr_newman_clock_stops() -> None:
    """(d) the clock stops at r_+ = M + sqrt(M^2 - a^2 - Q^2), every polar angle."""
    for a, q in ((0.0, 0.0), (0.3, 0.4), (0.6, 0.7)):
        rp = 1 + math.sqrt(1 - a * a - q * q)
        assert abs(KN.clock_stop(1.0, a, q) - rp) < 1e-12
        for th in (0.3, 1.0, math.pi / 2):
            assert abs(KN.clock_sq(1.0, a, q, rp, th)) < 1e-12
            assert KN.clock_sq(1.0, a, q, rp * 1.01, th) > 0


def test_no_stop_beyond_extremal() -> None:
    """(d) a^2 + Q^2 > M^2: no stop."""
    assert KN.clock_stop(1.0, 0.0, 1.0) == 1.0
    assert KN.clock_stop(1.0, 0.6, 0.81) is None


def test_electron_has_no_stop() -> None:
    """(e) the electron in geometric units: a/M ~ 1e44, Q/M ~ 1e21; the clock never stops."""
    M, a, Q = KN.electron_geometric(*_constants())
    assert 43 < math.log10(a / M) < 45 and 20 < math.log10(Q / M) < 22
    assert KN.clock_stop(M, a, Q) is None


def test_electron_is_regular_with_kn_far_fields() -> None:
    """(e) the package's electron: no stop, g = 2, far fields electric Q/r^2, magnetic dipole Q a, gravitomagnetic
    -2 J sin^2(theta)/r, and its source a normed walker whose link fluxes are bounded (nothing singular)."""
    e = KN.electron(_constants())
    assert e["clock_stop"] is None
    assert abs(e["g"] - 2) < 1e-5
    assert e["electric_power"] == -2 and abs(e["dipole_over_qa"] - 1) < 1e-5 and e["gravitomagnetic"] == -2
    assert e["max_link_flux"] <= 1


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
