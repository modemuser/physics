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
from physics.tests.targets import expected_failure, run_module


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
    dt = echoes.echo_delay_seconds("GW150914", codata.value("Planck length")[0], _c())
    v, p, _ = gwtc.gw("GW150914", "abedi_echo_delay")
    assert abs(dt - v) < p


def test_ringdown_is_kerrs() -> None:
    """(c) GW150914's ringdown is Kerr's: the package's l=m=2 frequency for GWTC-1's remnant equals Kerr's
    M omega = 1.5251 - 1.1568 (1 - a)^0.1292 (Berti, Cardoso, Will 2006) to a per cent."""
    a, _, _ = gwtc.gw("GW150914", "final_spin")
    kerr = 1.5251 - 1.1568 * (1 - a) ** 0.1292
    assert abs(echoes.kerr_ringdown(a).real / kerr - 1) < 1e-2


def test_leaver_quasinormal_mode() -> None:
    """(d) Leaver 1985: Schwarzschild's l=2, n=0 mode M omega = 0.37367 - 0.08896 i, from the package's clock and ruler
    (Regge-Wheeler potential in light's time, WKB to third order) to half a per cent."""
    w = echoes.ringdown(l=2)
    assert abs(w.real / 0.37367 - 1) < 5e-3 and abs(w.imag / -0.08896 - 1) < 5e-3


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
    R = echoes.thermal_reflectivity(M=1.0, omega=echoes.ringdown(2).real)
    assert 1e-3 < R < 2e-2


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
