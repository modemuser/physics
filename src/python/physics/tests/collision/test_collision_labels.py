"""Labels a proton collision will read (run 2715): targets that are reached if the package's labels are right.

    the R ratio       R = sigma(e+e- -> hadrons)/sigma(e+e- -> mu+mu-) = N_c sum_q Q_q^2 (1 + alpha_s/pi + ...)
                      (the textbook form at leading order with its first QCD correction), the sum over the quarks
                      open at the energy, against the PDG's compilation (data.pdg_r_ratio) in three windows:
                        below charm      the inclusive points below the J/psi             u, d, s:       2
                        charm to bottom  above the psi(4415), below the Upsilon(1S)       + c:           10/3
                        above bottom     above the Upsilon(11020), s < (alpha_s/pi) M_Z^2 + b:           11/3
                      The window edges are the PDG's masses (data.pdg); the last keeps the Z's share (of order
                      s/M_Z^2 and its square) at or below the uncomputed (alpha_s/pi)^2. The quark charges and the
                      count of colours are the package's (hadrons.r_ratio); alpha_s is the package's (1/10 at M_Z, run
                      at one loop, particles.quark_colour); charm and bottom are an up-type and a down-type quark of
                      other ring places (the charge does not depend on the place).
    three colours     the measured R in each window, over sum Q^2 (1 + alpha_s/pi), is nearest the package's count
                      of colours.
    three quarks      the Gross-Llewellyn Smith integral int F3 dx = N_q (1 - alpha_s/pi) (CCFR 1998, data.ccfr1998),
                      over (1 - alpha_s/pi), is nearest the number of quarks the package's proton is made of.
    charges           the charge and the baryon number of every hadron of u, d, s quarks in the PDG's table of Monte
                      Carlo numbers (data.pdg_mc: numbers below 10 000) come from the package's quark content.

How a window's R is compared. Each experiment's points are averaged as residuals R - R_package(sqrt s) with their
statistical errors; its systematic (the mean of its points', normalisation and point-to-point in quadrature,
data.pdg_r_ratio.errors) is added in full, as a common error that does not average down; the experiments are then
averaged with these errors. The truncation, R_0 (alpha_s/pi)^2 at the window's lowest energy, is added in
quadrature. Within that error is the scoreboard's 'within error': one standard error.
"""
from __future__ import annotations

import math
import sys
from collections import defaultdict
from fractions import Fraction

from physics import alphabet, particles as P
from physics.data import ccfr1998, pdg as M, pdg_mc as MC, pdg_r_ratio as RR
from physics.particles import hadrons as H, invariants as I
from physics.particles import quark_angle as K, quark_colour as QC
from physics.tests.targets import expected_failure, run_module

CHARM, BOTTOM = ("u", 1), ("d", 2)                       # an up-type and a down-type quark of other ring places
FLAVOUR = {1: H.DOWN, 2: H.UP, 3: H.STRANGE}             # the PDG's quark codes d, u, s
MEV_PER_GEV = 1000


def _alpha_s(sqrt_s_gev: float) -> float:
    """the package's alpha_s at sqrt(s): 1/10 at the Z mass (config strong_per_day), run at one loop"""
    return 1 / K.inverse_alpha_s(sqrt_s_gev * MEV_PER_GEV, QC.thresholds(), QC.strong_anchor())


def _gev(pdgid: str) -> float:
    return M.mass(pdgid).value / MEV_PER_GEV


def windows() -> dict[str, tuple[float, float, tuple[H.Flavour, ...]]]:
    """name -> (lowest sqrt s, highest, the open flavours), GeV, edges from the PDG's masses"""
    mz = _gev("S044")
    top = mz * math.sqrt(_alpha_s(mz) / alphabet.half_turn())
    return {"below charm": (0.0, _gev("M070"), (H.UP, H.DOWN, H.STRANGE)),
            "charm to bottom": (_gev("M073"), _gev("M049"), (H.UP, H.DOWN, H.STRANGE, CHARM)),
            "above bottom": (_gev("M093"), top, (H.UP, H.DOWN, H.STRANGE, CHARM, BOTTOM))}


def r_package(sqrt_s: float, flavours: tuple[H.Flavour, ...]) -> float:
    """N_c sum Q^2 (1 + alpha_s/pi), the package's labels and alpha_s"""
    return float(H.r_ratio(*flavours)) * (1 + _alpha_s(sqrt_s) / alphabet.half_turn())


def window(name: str) -> dict[str, float]:
    """the window's mean residual R - R_package, its error (experiments and truncation), the package's mean R and
    the number of points and experiments"""
    lo, hi, flavours = windows()[name]
    pts = [p for p in RR.inclusive() if lo < p.ecm < hi]
    by: dict[str, list[RR.Point]] = defaultdict(list)
    for p in pts:
        by[p.code].append(p)
    num = den = pred = 0.0
    for ps in by.values():
        n = d = 0.0
        for p in ps:
            stat, _ = RR.errors(p)
            n += (p.R - r_package(p.ecm, flavours)) / stat ** 2
            d += 1 / stat ** 2
        common = sum(RR.errors(p)[1] for p in ps) / len(ps)
        err2 = 1 / d + common ** 2
        num += (n / d) / err2
        den += 1 / err2
    pred = sum(r_package(p.ecm, flavours) for p in pts) / len(pts)
    a_low = _alpha_s(min(p.ecm for p in pts)) / alphabet.half_turn()
    truncation = float(H.r_ratio(*flavours)) * a_low ** 2
    return {"residual": num / den, "error": math.sqrt(1 / den + truncation ** 2), "package": pred,
            "points": len(pts), "experiments": len(by)}


def _within(name: str) -> bool:
    w = window(name)
    return abs(w["residual"]) <= w["error"]


def _r_today(name: str) -> str:
    w = window(name)
    return (f"R in the window {name}: the PDG's {w['points']} points ({w['experiments']} experiments) sit "
            f"{w['residual']:+.3f} +- {w['error']:.3f} from the package's {w['package']:.3f} "
            f"({w['residual'] / w['error']:+.1f} standard errors), with the package's alpha_s, 1/10 at M_Z run at one "
            f"loop: {_alpha_s(windows()[name][1]):.3f} at the window's top")


# ------------------------------------------------------------------------------------------------ the R ratio

def test_the_r_ratio_counts_the_package_charges() -> None:
    """The package's leading counts: N_c sum Q^2 = 2 for u, d, s; 10/3 with charm; 11/3 with bottom (three colours,
    charges 2/3 and -1/3)."""
    got = [H.r_ratio(*w[2]) for w in windows().values()]
    assert got == [2, Fraction(10, 3), Fraction(11, 3)]


@expected_failure(_r_today("below charm"))
def test_the_r_ratio_below_charm_is_the_pdgs() -> None:
    """Target (PDG's R compilation, data.pdg_r_ratio): below the J/psi, R = N_c sum Q^2 (1 + alpha_s/pi) over u, d, s
    lies within one standard error of the inclusive measurements."""
    assert _within("below charm")


def test_the_r_ratio_from_charm_to_bottom_is_the_pdgs() -> None:
    """Target (PDG's R compilation, data.pdg_r_ratio): above the psi(4415) and below the Upsilon(1S), R = N_c sum Q^2
    (1 + alpha_s/pi) over u, d, s, c lies within one standard error of the measurements."""
    assert _within("charm to bottom")


@expected_failure(_r_today("above bottom"))
def test_the_r_ratio_above_bottom_is_the_pdgs() -> None:
    """Target (PDG's R compilation, data.pdg_r_ratio): above the Upsilon(11020) and below the Z's share, R = N_c sum
    Q^2 (1 + alpha_s/pi) over u, d, s, c, b lies within one standard error of the measurements."""
    assert _within("above bottom")


def test_the_r_ratio_counts_three_colours() -> None:
    """Target (PDG's R compilation): in every window the measured R over sum Q^2 (1 + alpha_s/pi) is nearest the
    package's count of colours, three (the textbook reading of R: the colours are counted by e+e- -> hadrons)."""
    for name, (_, _, flavours) in windows().items():
        w = window(name)
        per_colour = w["package"] / len(P.COLOUR)
        assert round((w["package"] + w["residual"]) / per_colour) == len(P.COLOUR), name


# ------------------------------------------------------------------------------------------------ three quarks

def test_the_gls_integral_counts_three_quarks() -> None:
    """Target (CCFR 1998, Table III, data.ccfr1998): in each of the six bins of Q^2 the measured Gross-Llewellyn Smith
    integral over (1 - alpha_s/pi), the package's alpha_s at sqrt(Q^2), is nearest the number of quarks in the
    package's proton (hadrons.baryon(u, u, d)): three valence quarks."""
    n_q = len(H.baryon(H.UP, H.UP, H.DOWN))
    for q2, gls, _, _ in ccfr1998.gls():
        assert round(gls / (1 - _alpha_s(math.sqrt(q2)) / alphabet.half_turn())) == n_q, q2


# ------------------------------------------------------------------------------------------------ charges

def _hadrons_of_light_quarks() -> list[MC.State]:
    return [s for s in MC.states() if MC.ground_state(s.mcid) and abs(s.mcid) > 100
            and all(abs(q) in FLAVOUR for q in MC.quarks(s.mcid))]


def _built(mcid: int) -> list[P.Particle]:
    qs = MC.quarks(mcid)
    if len(qs) == 3:
        return H.baryon(*(FLAVOUR[q] for q in qs))
    q, qb = qs
    return H.meson(FLAVOUR[q], FLAVOUR[-qb])


def test_the_hadron_charges_and_baryon_numbers_are_the_pdgs() -> None:
    """Target (PDG 2026, the table of masses, widths and Monte Carlo numbers, data.pdg_mc): every hadron of u, d and
    s quarks the table lists with a number below 10 000 (the mesons pi, K, K_S, K_L, eta, eta', rho, omega, K*, phi
    and those of spin 2 to 4 numbered alike, the baryon octet and decuplet, and excited baryons that keep the pre-2012
    numbers; 76 charge states), built by the package from the quark
    content its number gives (hadrons.baryon, hadrons.meson, s the d of another ring place), has the PDG's charge and
    the baryon number its number gives (one for three quarks, none for a quark and an antiquark)."""
    states = _hadrons_of_light_quarks()
    assert len(states) == 76
    for s in states:
        ps = _built(s.mcid)
        assert I.charge(ps) == s.charge, (s.name, s.mcid)
        assert I.baryon(ps) == MC.baryon_number(s.mcid), (s.name, s.mcid)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
