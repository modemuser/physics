"""Echoes from the dark sphere: does the clock's stop reflect a merger's ringdown (run 2705)?

The dark sphere is where the clock N = alpha/omega = (2 rho - M)/(2 rho + M) stops (rho = M/2, areal radius 2M). A
surface a proper distance l outside it that sends a share R of a wave back would repeat the ringdown as echoes, delay
Delta t = 2 (r_*(3M) - r_*(surface)) with light's time dt = psi^2/N drho, about 8M ln(M/l).

The chapter (targets first, each with its source):
    (a) LIGO/Virgo: no significant echoes in the observed ringdowns
        (Abbott et al., Phys. Rev. D 103, 122002 (2021), doi:10.1103/PhysRevD.103.122002;
         Westerweck et al., Phys. Rev. D 97, 124037 (2018), doi:10.1103/PhysRevD.97.124037)   test_no_significant_echoes
    (b) Abedi, Dykaar, Afshordi, Phys. Rev. D 96, 082004 (2017), doi:10.1103/PhysRevD.96.082004: tentative echoes in
        GW150914 at Delta t = 0.2925 +- 0.0092 s, p = 0.011 (three events)              test_abedi_echo_delay
    (c) GW150914's ringdown is Kerr's (Abbott et al., Phys. Rev. Lett. 116, 221101 (2016),
        doi:10.1103/PhysRevLett.116.221101), remnant from GWTC-1 (Phys. Rev. X 9, 031040 (2019)); Kerr's l=m=2 mode by
        Berti, Cardoso, Will, Phys. Rev. D 73, 064030 (2006)                               test_ringdown_is_kerrs
    (d) Schwarzschild's l=2 fundamental mode, Leaver, Proc. R. Soc. A 402, 285 (1985), doi:10.1098/rspa.1985.0119:
        M omega = 0.37367 - 0.08896 i                                                     test_leaver_quasinormal_mode
    (e) Oshita, Wang, Afshordi, JCAP 04 (2020) 016, doi:10.1088/1475-7516/2020/04/016: a surface near the horizon
        reflects with the Boltzmann weight R = exp(-omega/(2 T_H)), T_H = 1/(8 pi M) (Hawking, Commun. Math. Phys.
        43, 199 (1975)); config echo_reflectivity                       test_the_surface_reflects_with_boltzmanns_weight
    (a') LVK's no significant echoes holds even with a surface put in one link out (config echo_surface 'one link'):
        the reflectivity (config echo_reflectivity) keeps the first echo under a per cent
                                                                  test_no_significant_echoes_with_a_surface_put_in
Facts of the package:
    light's time in the package's clock and ruler is the tortoise coordinate              test_light_time_is_tortoise
    the delay tends to 4M ln(M/eps_R), eps_R = l^2/(8M)                                   test_delay_small_surface
    by default the package has no surface: a wave freezes at the stop (run 2706)      test_default_no_surface
    a put-in surface's thermal reflectivity: the outside reader's weight's square root    test_thermal_reflectivity
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction

from physics import config
from physics.data import codata
from physics.observer.spacetime import echoes
from physics.data import gwtc
from physics.tests.targets import expected_failure, refused, run_module


def _c() -> float:
    return codata.value("speed of light in vacuum")[0]


# ---------------------------------------------------------------- targets

def test_no_significant_echoes() -> None:
    """(a) LVK: no significant echoes. The package's echo signal, at its own settings, is below any detection: the
    first echo's amplitude against the ringdown is under a per cent (Westerweck et al.: the claimed ones are noise)."""
    first = echoes.echo_amplitudes(M=1.0, n=1)[0]
    assert first < 1e-2


@expected_failure("a wave freezes at the clock's stop and never returns (observer.spacetime.freeze, run 2706): no echoes, no "
                  "delay; with a surface put in one link (l_P) out, non-spinning, Delta t = 0.25 s, spinning 0.2974 s")
def test_abedi_echo_delay() -> None:
    """(b) Abedi et al.: GW150914 echoes at Delta t = 0.2925 +- 0.0092 s. The package's delay must sit within one sigma."""
    with refused(ValueError):                                   # "no surface outside the clock's stop: no echoes"
        dt = echoes.echo_delay_seconds("GW150914", codata.value("Planck length")[0], _c())
    v, p, _ = gwtc.gw("GW150914", "abedi_echo_delay")
    assert abs(dt - v) < p


def test_ringdown_is_kerrs() -> None:
    """(c) GW150914's ringdown is Kerr's: the package's l=m=2 frequency and damping for GWTC-1's remnant equal Kerr's
    M omega_R = 1.5251 - 1.1568 (1 - a)^0.1292 and Q = 0.7000 + 1.4187 (1 - a)^(-0.4990), M omega_I = -M omega_R / (2 Q)
    (Berti, Cardoso, Will 2006, Table VIII) to a per cent."""
    a, _, _ = gwtc.gw("GW150914", "final_spin")
    kerr_r = 1.5251 - 1.1568 * (1 - a) ** 0.1292
    kerr_q = 0.7000 + 1.4187 * (1 - a) ** (-0.4990)
    kerr_i = -kerr_r / (2 * kerr_q)
    w = echoes.kerr_ringdown(a)
    assert abs(w.real / kerr_r - 1) < 1e-2 and abs(w.imag / kerr_i - 1) < 1e-2


def test_leaver_quasinormal_mode() -> None:
    """(d) Leaver 1985: Schwarzschild's l=2, n=0 mode M omega = 0.37367 - 0.08896 i, from the package's clock and ruler
    (Regge-Wheeler potential in light's time, WKB to third order) to half a per cent."""
    w = echoes.ringdown(l=2)
    assert abs(w.real / 0.37367 - 1) < 5e-3 and abs(w.imag / -0.08896 - 1) < 5e-3


def test_the_surface_reflects_with_boltzmanns_weight() -> None:
    """(e) Oshita, Wang, Afshordi 2020: a surface outside a dark sphere of mass M reflects a wave of pitch omega with
    the amplitude R = exp(-omega/(2 T_H)), Hawking's temperature T_H = 1/(8 pi M) (G = c = hbar = k = 1). The package's
    reflectivity (by config echo_reflectivity) equals it at Schwarzschild's l=2 mode and at two other pitches, to 1e-9."""
    for M, omega in ((1.0, echoes.ringdown(2).real), (1.0, 0.1), (2.0, 0.3)):
        hawking_temperature = 1 / (8 * math.pi * M)     # the paper's pi
        assert abs(echoes.reflectivity(M, omega) / math.exp(-omega / (2 * hawking_temperature)) - 1) < 1e-9


def test_no_significant_echoes_with_a_surface_put_in() -> None:
    """(a') LVK: no significant echoes (Abbott et al. 2021; Westerweck et al. 2018). With a surface put in one link out
    (config echo_surface 'one link'), the first echo against the ringdown, A_1 = |T|^2 R, must still be under a per
    cent; the barrier alone lets through |T|^2 = 0.37 at the l=2 mode, so the bound holds only by the surface's
    reflectivity (config echo_reflectivity)."""
    with config.override(echo_surface="one link"):
        first = echoes.echo_amplitudes(M=1.0, n=1)[0]
    assert 0 < first < 1e-2


# ---------------------------------------------------------------- facts

def test_light_time_is_tortoise() -> None:
    """int psi^2/N drho between two places equals r_* = R + 2M ln(R/2M - 1) between their areal radii."""
    M = Fraction(1)
    for r1, r2 in ((Fraction(3, 4), Fraction(2)), (Fraction(51, 100), Fraction(3, 4))):
        a = echoes.light_time(M, r1, r2)
        b = echoes.tortoise(M, echoes.areal(M, r2)) - echoes.tortoise(M, echoes.areal(M, r1))
        assert abs(a / b - 1) < 1e-9


def test_delay_small_surface() -> None:
    """Delta t(l) - 8M ln(M/l) tends to a constant as l -> 0 (the 4M ln(M/eps_R) law, eps_R = l^2/(8M))."""
    d = [echoes.delay(1.0, l) - 8 * math.log(1 / l) for l in (1e-6, 1e-9, 1e-12)]
    assert abs(d[1] - d[2]) < 1e-6 and abs(d[0] - d[1]) < 1e-3


def test_default_no_surface() -> None:
    """The package's own setting: no surface, so no echo."""
    assert config.get("echo_surface") == "none"
    assert echoes.echo_amplitudes(M=1.0, n=3) == [0.0, 0.0, 0.0]


def test_thermal_reflectivity() -> None:
    """For a surface put in: R(omega) = exp(-TURN omega/(2 kappa)) = exp(-omega/(2 T_H)), the square root of the outside
    reader's weight exp(-TURN E/kappa) between the pitches -E and +E (outside only, run 2710; Oshita, Wang, Afshordi
    2020); at Schwarzschild's l=2 mode about one per cent."""
    from physics.math import alphabet
    from physics.modem import translation
    from physics.observer.spacetime import horizons
    for M, omega in ((1.0, echoes.ringdown(2).real), (1.0, 0.1), (2.0, 0.3)):
        kappa = float(translation.surface_gravity(Fraction(M)))
        t_h = horizons.hawking_temperature(Fraction(M))
        R = echoes.thermal_reflectivity(M=M, omega=omega)
        assert abs(R / math.sqrt(horizons.reader_weight(omega, kappa)) - 1) < 1e-12
        assert abs(R / math.exp(-alphabet.turn() * omega / (2 * kappa)) - 1) < 1e-12
        assert abs(R / math.exp(-omega / (2 * t_h)) - 1) < 1e-12
    assert 1e-3 < echoes.thermal_reflectivity(M=1.0, omega=echoes.ringdown(2).real) < 2e-2


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
