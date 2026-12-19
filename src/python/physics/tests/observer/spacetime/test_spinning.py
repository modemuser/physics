"""The spinning dark sphere (run 2706): what does a turning body do to the clock and the ruler around it?

The chapter (targets first, each with its source):
    (a) Kerr, Phys. Rev. Lett. 11, 237 (1963), doi:10.1103/PhysRevLett.11.237: the horizon sits at
        r_+- = M +- sqrt(M^2 - a^2) and exists only for a <= M                     test_clock_stops_at_kerrs_horizon,
                                                                                   test_no_stop_beyond_extremal
    (b) [outside only] Lense and Thirring 1918; Gravity Probe B, Everitt et al., Phys. Rev. Lett. 106, 221101 (2011),
        doi:10.1103/PhysRevLett.106.221101: frame dragging 37.2 +- 7.2 mas/yr (GR 39.2)   test_far_field_is_lense_thirring,
                                                                                   test_gravity_probe_b_frame_dragging
    (c) [outside only, does not touch the stop] Kerr's l=m=2 ringdown at a = 0.69 (Leaver, Proc. R. Soc. A 402, 285 (1985); fit of Berti, Cardoso, Will,
        Phys. Rev. D 73, 064030 (2006): M w = 1.5251 - 1.1568 (1 - a)^0.1292)        test_kerr_ringdown_at_gw150914_spin
    (d) GW150914's ringdown is Kerr's (Abbott et al., Phys. Rev. Lett. 116, 221101 (2016)): the remnant's
        (M, a) from GWTC-1 are the Kerr fit; covered by (c) at that spin            test_kerr_ringdown_at_gw150914_spin
    (e) Abedi, Dykaar, Afshordi, Phys. Rev. D 96, 082004 (2017): echo delay 0.2925 +- 0.0092 s with spin
                                                                                   test_abedi_delay_with_spin
    (e') the same with a surface put in (config echo_surface 'one link') echo_surface_links Planck lengths out
                                                    test_abedi_delay_with_spin_from_a_surface_one_planck_length_out
    (f) Friedman, Commun. Math. Phys. 63, 243 (1978); Cardoso, Pani, Cadoni, Cavaglia, Class. Quantum Grav. 25,
        195010 (2008): a spinning object with an ergoregion and no horizon is unstable; the spinning dark sphere
        must be stable: every mode decays                                          test_spinning_dark_sphere_is_stable
Facts:
    Schwarzschild's limit of the Kerr modes is Leaver's 0.37367 - 0.08896 i         test_kerr_modes_reduce_to_leaver
    an ergoregion exists outside the stop for a > 0                                 test_ergoregion_outside_the_stop
"""
from __future__ import annotations

import math
import sys

from physics.math import alphabet
from physics import config
from physics.data import codata
from physics.observer.spacetime import spinning
from physics.data import gpb, gwtc
from physics.tests.targets import expected_failure, refused, run_module


def _c() -> float:
    return codata.value("speed of light in vacuum")[0]


def test_clock_stops_at_kerrs_horizon() -> None:
    """(a) the clock N stops at Kerr's r_+ = M + sqrt(M^2 - a^2), at every polar angle."""
    for a in (0.0, 0.3, 0.69, 0.99):
        rp = 1 + math.sqrt(1 - a * a)
        assert abs(spinning.clock_stop(1.0, a) - rp) < 1e-12
        for th in (0.3, 1.0, alphabet.turn() / 4):
            assert spinning.clock_sq(1.0, a, rp, th) == 0 or abs(spinning.clock_sq(1.0, a, rp, th)) < 1e-12
            assert spinning.clock_sq(1.0, a, rp * 1.01, th) > 0


def test_no_stop_beyond_extremal() -> None:
    """(a) a <= M: beyond it the clock never stops (no dark sphere)."""
    assert spinning.clock_stop(1.0, 1.0) == 1.0
    assert spinning.clock_stop(1.0, 1.01) is None


def test_far_field_is_lense_thirring() -> None:
    """(b) a turning ring of the package's moving sources (two_bodies' boosted rest field, h_0i = -k U V_i) gives far
    away g_t phi = -2 J sin^2(theta)/r, Lense and Thirring's (and Kerr's far field)."""
    assert spinning.ring_far_field_coefficient() == -2


def test_gravity_probe_b_frame_dragging() -> None:
    """(b) Everitt et al. 2011: 37.2 +- 7.2 mas/yr; the package's drift within one sigma, and within 2 per cent of GR's
    39.2."""
    G = codata.value("Newtonian constant of gravitation")[0]
    rate = spinning.gpb_frame_dragging(G, _c())          # rad/s
    mas = gpb.frame_dragging("mas_per_rad")[0] * gpb.frame_dragging("julian_year")[0]
    v, e, _ = gpb.frame_dragging("gpb_frame_dragging")
    gr, _, _ = gpb.frame_dragging("gpb_frame_dragging_gr")
    assert abs(rate * mas - v) < e and abs(rate * mas / gr - 1) < 2e-2


def test_kerr_modes_reduce_to_leaver() -> None:
    """a = 0: Leaver's Schwarzschild l=2 mode M w = 0.37367 - 0.08896 i (Leaver, Proc. R. Soc. A 402, 285 (1985)),
    and echoes.ringdown(2) (WKB 3rd order) agrees with it to half a per cent."""
    from physics.observer.spacetime import echoes
    # source: Leaver 1985, Proc. R. Soc. A 402, 285, Table 1 (0.37367 - 0.08896 i; not yet in physics.data)
    leaver_r, leaver_i = 0.37367, -0.08896
    w = spinning.kerr_ringdown(0.0)
    # tolerance: 1e-4, within Leaver's 5-decimal table precision (+-5e-6; solver matches to < 3e-6)
    assert abs(w.real - leaver_r) < 1e-4 and abs(w.imag - leaver_i) < 1e-4
    w_wkb = echoes.ringdown(l=2)
    # tolerance: 5e-3 (0.5%), 3rd-order WKB truncation error on Schwarzschild l=2 (0.14% real, 0.29% imag)
    assert abs(w_wkb.real / leaver_r - 1) < 5e-3 and abs(w_wkb.imag / leaver_i - 1) < 5e-3


def test_kerr_ringdown_at_gw150914_spin() -> None:
    """(c), (d) the package's l=m=2 mode (real and imaginary parts) at GWTC-1's a_f equals Berti, Cardoso, Will's fit
    (Phys. Rev. D 73, 064030 (2006), Table VIII) to a per cent."""
    a, _, _ = gwtc.gw("GW150914", "final_spin")
    # source: Berti, Cardoso, Will 2006, PRD 73, 064030, Table VIII fit for l=m=2, n=0 (not yet in physics.data)
    kerr_r = 1.5251 - 1.1568 * (1 - a) ** 0.1292
    kerr_q = 0.7000 + 1.4187 * (1 - a) ** (-0.4990)
    kerr_i = -kerr_r / (2 * kerr_q)
    w = spinning.kerr_ringdown(a)
    # tolerance: 1e-2 (1%), accuracy of Berti et al. 2006 analytic fit across spin (0.48% real, 0.75% imag at a=0.69)
    assert abs(w.real / kerr_r - 1) < 1e-2 and abs(w.imag / kerr_i - 1) < 1e-2


@expected_failure("a wave freezes at the clock's stop and never returns (observer.spacetime.freeze): no echoes, no delay; only a "
                  "surface put in outside the stop would give one (0.2974 s at one link, run 2706's notes)")
def test_abedi_delay_with_spin() -> None:
    """(e) Abedi et al.: 0.2925 +- 0.0092 s; the package's spinning delay within one sigma."""
    with refused(ValueError):                                   # "no surface outside the clock's stop: no echoes"
        dt = spinning.echo_delay_seconds("GW150914", codata.value("Planck length")[0], _c())
    v, p, _ = gwtc.gw("GW150914", "abedi_echo_delay")
    assert abs(dt - v) < p


def test_abedi_delay_with_spin_from_a_surface_one_planck_length_out() -> None:
    """(e') Abedi et al.: 0.2925 +- 0.0092 s. With a surface put in (config echo_surface 'one link') at the proper
    distance config echo_surface_links links (a link the Planck length) outside the stop of GWTC-1's spinning remnant,
    the package's delay must sit within one sigma (run 2706's notes: 0.2974 s at one link). The default package has no
    surface: (e) stays an expected failure."""
    with config.override(echo_surface="one link"):
        dt = spinning.echo_delay_seconds("GW150914", codata.value("Planck length")[0], _c())
    v, p, _ = gwtc.gw("GW150914", "abedi_echo_delay")
    assert abs(dt - v) < p


def test_spinning_dark_sphere_is_stable() -> None:
    """(f) with an ergoregion, stability needs that nothing comes back out of the stop: a wave stepped on the clock
    freezes there (observer.spacetime.freeze), and with that boundary condition every l=m=2 mode (n = 0, 1) at a = 0.69 and 0.9
    decays (Im w < 0)."""
    assert spinning.stop_returns_nothing()
    for a in (0.69, 0.9):
        for n in (0, 1):
            assert spinning.kerr_ringdown(a, n=n).imag < 0


def test_ergoregion_outside_the_stop() -> None:
    """g_tt = 0 at r_E = M + sqrt(M^2 - a^2 cos^2 theta) >= r_+, equal at the poles."""
    a = 0.69
    assert spinning.ergo_radius(1.0, a, alphabet.turn() / 4) == 2.0
    assert abs(spinning.ergo_radius(1.0, a, 0.0) - spinning.clock_stop(1.0, a)) < 1e-12


def test_infall_own_time_is_finite_on_the_clock_and_ruler() -> None:
    """A question (run 2706): a body dropped from rest at 6M, on the package's clock and ruler (geodesic), reaches the
    stop in a finite own time, the cycloid's sqrt(R0^3/8M)(eta + sin eta) = 14.83 M (GR's)."""
    import math as m
    eta = m.acos(-1 / 3)
    gr = m.sqrt(6 ** 3 / 8) * (eta + m.sin(eta))
    assert abs(spinning.infall_proper_time(1.0, 6.0, 2.0) / gr - 1) < 1e-8


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
