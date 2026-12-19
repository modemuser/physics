"""Labels a proton collision will read (run 2715), and the strong coupling R reads (run 2717): targets that are reached if
the package's labels and coupling are right.

    the R ratio       R = sigma(e+e- -> hadrons)/sigma(e+e- -> mu+mu-), the established QCD series to its published
                      orders (run 2717, observer.particles.r_series):
                          R = N_c sum_q Q_q^2 [1 + a + c_2 a^2 + c_3 a^3] + (sum_q Q_q)^2 c_3^SI a^3,  a = alpha_s/pi,
                      the sums over the quarks open at the energy, against the PDG's compilation (data.pdg_r_ratio) in
                      three windows:
                        below charm      the inclusive points below the J/psi             u, d, s:       2
                        charm to bottom  above the psi(4415), below the Upsilon(1S)       + c:           10/3
                        above bottom     above the Upsilon(11020), s < (alpha_s/pi) M_Z^2 + b:           11/3
                      The window edges are the PDG's masses (data.pdg); the last keeps the Z's share (of order
                      s/M_Z^2) at or below a = alpha_s/pi (the edges are run 2715's, kept so the targets' points stay
                      the same). The quark charges and the count of colours are the package's (hadrons.r_ratio);
                      alpha_s is the package's (1/10 at M_Z, run at one loop, observer.particles.quark_colour); charm and bottom
                      are an up-type and a down-type quark of other ring places (the charge does not depend on the place).
    the series        established (rule 22, a limit-kind test): the package's c_2, c_3 and c_3^SI are the PDG's QCD
                      review, eq. (9.9) (RPP 2024), and the totals for n_f = 4, 5 of Baikov, Chetyrkin, Kuhn and
                      Rittinger 2012, eqs. (14), (15); at a = 0 R is the parton count N_c sum Q^2, at one order the
                      textbook N_c sum Q^2 (1 + a). The b_i of the running are the PDG's eq. (9.3).
    alpha_s(M_Z)      the package's strong coupling at the Z mass against the PDG's world average, 0.1180 +- 0.0009
                      (RPP 2024, sec. 9.4.8, eq. 9.25; data.pdg.review): the coupling R reads.
    three colours     the measured R in each window, over the package's R per colour, is nearest the package's count
                      of colours.
    three quarks      the Gross-Llewellyn Smith integral int F3 dx = N_q (1 - alpha_s/pi) (CCFR 1998, data.ccfr1998),
                      over (1 - alpha_s/pi), is nearest the number of quarks the package's proton is made of.
    charges           the charge and the baryon number of every hadron of u, d, s quarks in the PDG's table of Monte
                      Carlo numbers (data.pdg_mc: numbers below 10 000) come from the package's quark content.

How a window's R is compared. Each experiment's points are averaged as residuals R - R_package(sqrt s) with their
statistical errors; its systematic (the mean of its points', normalisation and point-to-point in quadrature,
data.pdg_r_ratio.errors) is added in full, as a common error that does not average down; the experiments are then
averaged with these errors. The truncation, the size of the first term not computed, R_0 |c_n| a^(n+1) at the window's
lowest energy for the series to order n (R_0 a^2 at one order, as run 2715), is added in quadrature. Within that error is the scoreboard's 'within error': one standard error.
"""
from __future__ import annotations

import math
import sys
from collections import defaultdict
from fractions import Fraction

from physics.math import alphabet, kind as P
from physics.data import ccfr1998, pdg as M, pdg_mc as MC, pdg_r_ratio as RR
from physics.observer.particles import hadrons as H
from physics.math.kind import invariants as I
from physics.observer.particles import quark_angle as K, quark_colour as QC, r_series as RS
from physics.tests.targets import expected_failure, run_module

CHARM, BOTTOM = ("u", 1), ("d", 2)                       # an up-type and a down-type quark of other ring places
FLAVOUR = {1: H.DOWN, 2: H.UP, 3: H.STRANGE}             # the PDG's quark codes d, u, s
MEV_PER_GEV = 1000


def _alpha_s_anchor() -> float:
    """the package's anchor coupling strong_per_day / day (1/10 from QC.strong_anchor())"""
    return 1 / float(QC.strong_anchor()[1])


def _alpha_s(sqrt_s_gev: float) -> float:
    """the package's alpha_s at sqrt(s): 1/10 at the Z mass (config strong_per_day), run at one loop"""
    return 1 / K.inverse_alpha_s(sqrt_s_gev * MEV_PER_GEV, QC.thresholds(), QC.strong_anchor())


def _alpha_s_pdg(loops: int):
    """the PDG's world average alpha_s(M_Z) (data.pdg.review), run from the Z mass at the given loops of the
    established running (observer.particles.r_series.alpha_s, the package's thresholds)"""
    anchor = (M.mass("S044").value, M.review("alpha_s_mz").value)
    return lambda sqrt_s_gev: RS.alpha_s(sqrt_s_gev * MEV_PER_GEV, anchor, QC.thresholds(), loops)


def _gev(pdgid: str) -> float:
    return M.mass(pdgid).value / MEV_PER_GEV


def windows() -> dict[str, tuple[float, float, tuple[H.Flavour, ...]]]:
    """name -> (lowest sqrt s, highest, the open flavours), GeV, edges from the PDG's masses"""
    mz = _gev("S044")
    top = mz * math.sqrt(_alpha_s(mz) / alphabet.half_turn())
    return {"below charm": (0.0, _gev("M070"), (H.UP, H.DOWN, H.STRANGE)),
            "charm to bottom": (_gev("M073"), _gev("M049"), (H.UP, H.DOWN, H.STRANGE, CHARM)),
            "above bottom": (_gev("M093"), top, (H.UP, H.DOWN, H.STRANGE, CHARM, BOTTOM))}


def r_package(sqrt_s: float, flavours: tuple[H.Flavour, ...], order: int = RS.ORDER, alpha=_alpha_s) -> float:
    """the established series to `order` (observer.particles.r_series.r_ratio), the package's labels and, unless another
    coupling is passed, the package's alpha_s"""
    return RS.r_ratio(flavours, alpha(sqrt_s) / alphabet.half_turn(), order)


def window(name: str, order: int = RS.ORDER, alpha=_alpha_s, codes: tuple[str, ...] | None = None) -> dict[str, float]:
    """the window's mean residual R - R_package, its error (experiments and truncation), the package's mean R and
    the number of points and experiments; the series to `order`, the coupling `alpha` (the package's unless passed),
    the experiments `codes` (all unless passed)"""
    lo, hi, flavours = windows()[name]
    r_package_ = lambda e, f: r_package(e, f, order, alpha)
    pts = [p for p in RR.inclusive() if lo < p.ecm < hi and (codes is None or p.code in codes)]
    by: dict[str, list[RR.Point]] = defaultdict(list)
    for p in pts:
        by[p.code].append(p)
    num = den = pred = 0.0
    for ps in by.values():
        n = d = 0.0
        for p in ps:
            stat, _ = RR.errors(p)
            n += (p.R - r_package_(p.ecm, flavours)) / stat ** 2
            d += 1 / stat ** 2
        common = sum(RR.errors(p)[1] for p in ps) / len(ps)
        err2 = 1 / d + common ** 2
        num += (n / d) / err2
        den += 1 / err2
    pred = sum(r_package_(p.ecm, flavours) for p in pts) / len(pts)
    a_low = alpha(min(p.ecm for p in pts)) / alphabet.half_turn()
    truncation = float(H.r_ratio(*flavours)) * abs(RS.coefficients(len(flavours))[order - 1]) * a_low ** (order + 1)
    return {"residual": num / den, "error": math.sqrt(1 / den + truncation ** 2), "package": pred,
            "points": len(pts), "experiments": len(by)}


def _within(name: str, order: int = RS.ORDER, alpha=_alpha_s) -> bool:
    w = window(name, order, alpha)
    return abs(w["residual"]) <= w["error"]


def _sigmas(name: str, order: int, alpha=_alpha_s, codes: tuple[str, ...] | None = None) -> str:
    w = window(name, order, alpha, codes)
    return f"{w['residual']:+.3f} +- {w['error']:.3f} ({w['residual'] / w['error']:+.1f})"


def _r_today(name: str) -> str:
    """run 2717: the residual at the three orders with the package's alpha_s, and at the third with the PDG's"""
    w = window(name)
    return (f"R in the window {name}: the PDG's {w['points']} points ({w['experiments']} experiments) sit "
            f"{_sigmas(name, RS.ORDER)} from the package's {w['package']:.3f} with the series to a^{RS.ORDER} and the "
            f"package's alpha_s (1/10 at M_Z, one loop: {_alpha_s(windows()[name][1]):.3f} at the window's top); at one "
            f"and two orders {_sigmas(name, 1)}, {_sigmas(name, 2)}: the orders do not close it. With the PDG's "
            f"alpha_s(M_Z) at the same orders and the same running: {_sigmas(name, RS.ORDER, _alpha_s_pdg(1))}; at "
            f"three loops of running {_sigmas(name, RS.ORDER, _alpha_s_pdg(RS.ORDER))}: the coupling is the cause "
            + ("" if _within(name, RS.ORDER, _alpha_s_pdg(RS.ORDER)) else
               f"of the larger part (what is left, established QCD's own, is "
               f"test_the_r_ratio_{name.replace(' ', '_')}_with_the_pdgs_alpha_s_is_the_pdgs) ")
            + "and the target that fails is test_the_package_alpha_s_at_the_z_is_the_pdgs")


# ------------------------------------------------------------------------------------------------ the R ratio

def test_the_r_series_is_the_published_one() -> None:
    """Established (rule 22; the PDG's QCD review, RPP 2024, eq. (9.9), from Gorishny, Kataev and Larin 1991,
    doi:10.1016/0370-2693(91)90149-K, and Surguladze and Samuel 1991, doi:10.1103/PhysRevLett.66.560; Baikov,
    Chetyrkin, Kuhn and Rittinger 2012, arXiv:1206.1288, eqs. (13) to (15)): the coefficients of a = alpha_s/pi in
    R/(N_c sum Q^2) are c_1 = 1, c_2 = 1.9857 - 0.1152 n_f, c_3 = -6.63694 - 1.20013 n_f - 0.00518 n_f^2 - 1.240 eta
    with eta = (sum Q)^2/(N_c sum Q^2), each to its printed digits (one unit of the last); with the singlet, the totals
    for u, d, s, c are 1.5245 and -11.686 (-11.52 - 0.16527), for u, d, s, c, b -12.80 (-12.767 - 0.037562). Baikov's
    eq. (15) prints c_2 = 1.40902 for n_f = 5, where its own eq. (13) and the PDG's (9.9a) give 1.4092 (365/24 - 11
    zeta_3 - 5 (11/12 - 2/3 zeta_3) = 1.40923): a misprint in the source, so n_f = 5's c_2 is held by (9.9a) above."""
    last_digit = lambda printed: 10 ** -len(printed.split(".")[1])
    # tolerance: one unit of the last printed decimal in PDG RPP 2024 eq. (9.9) and Baikov et al. (2012) eqs. (13)-(15)
    pdg = {2: ("1.9857", "-0.1152", "0"), 3: ("-6.63694", "-1.20013", "-0.00518")}
    for n, printed in pdg.items():
        for got, want in zip(RS.coefficient_in_n_f(n), printed):
            assert abs(got - float(want)) <= last_digit(want if "." in want else want + ".0"), (n, got, want)
    assert abs(RS.coefficient_in_n_f(1)[0] - 1) == 0 and RS.coefficient_in_n_f(1)[1:] == (0, 0)
    assert abs(RS.singlet_coefficient() - (-1.240)) <= 1e-3
    u, d, s = H.UP, H.DOWN, H.STRANGE
    baikov = {(u, d, s, CHARM): (("1.5245", "-11.686"), "-11.52", "-0.16527"),
              (u, d, s, CHARM, BOTTOM): ((None, "-12.80"), "-12.767", "-0.037562")}
    for flavours, ((c2, c3), ns, si) in baikov.items():
        tot = RS.total_coefficients(flavours)
        assert c2 is None or abs(tot[1] - float(c2)) <= last_digit(c2), (tot, c2)
        assert abs(tot[2] - float(c3)) <= last_digit(c3), (tot, c3)
        assert abs(RS.coefficients(len(flavours))[2] - float(ns)) <= last_digit(ns)
        assert abs(tot[2] - RS.coefficients(len(flavours))[2] - float(si)) <= last_digit(si)


def test_the_r_series_has_the_parton_count_and_the_textbook_first_order() -> None:
    """Established limits: at a = 0 the series is the parton count N_c sum Q^2 (hadrons.r_ratio) in every window; at
    one order it is the textbook N_c sum Q^2 (1 + a); for u, d, s the singlet term is absent at every a (sum Q = 0)."""
    for _, _, flavours in windows().values():
        r0 = float(H.r_ratio(*flavours))
        for order in range(1, RS.ORDER + 1):
            assert RS.r_ratio(flavours, 0.0, order) == r0
        a = 1 / len(P.COLOUR) / alphabet.half_turn()
        assert abs(RS.r_ratio(flavours, a, 1) - r0 * (1 + a)) < 1e-12
    a = 1 / alphabet.half_turn()
    ns = 2 * (1 + sum(c * a ** (k + 1) for k, c in enumerate(RS.coefficients(3))))
    assert abs(RS.r_ratio((H.UP, H.DOWN, H.STRANGE), a, RS.ORDER) - ns) < 1e-12


def test_the_running_is_the_pdgs_and_at_one_loop_the_packages() -> None:
    """Established (the PDG's QCD review, eq. (9.3)): mu^2 d alpha_s/d mu^2 = -(b_0 alpha^2 + b_1 alpha^3 + b_2 alpha^4)
    with b_0 = (33 - 2 n_f)/(12 pi), b_1 = (153 - 19 n_f)/(24 pi^2), b_2 = (2857 - 5033 n_f/9 + 325 n_f^2/27)/(128 pi^3);
    b_0 is the package's, counted on the gluon roots (quark_angle.strong_b0); at one loop the established ODE
    integration agrees with the package's exact closed form (quark_angle.inverse_alpha_s) within 1e-9 ODE solver
    precision at every scale from 1 GeV to the top's mass."""
    pi = alphabet.half_turn()
    for nf in range(len(P.COLOUR) * 2 + 1):
        b0, b1, b2 = RS.beta(nf)
        assert abs(b0 - (33 - 2 * nf) / (12 * pi)) < 1e-12  # tolerance: float rounding
        assert abs(b1 - (153 - 19 * nf) / (24 * pi ** 2)) < 1e-12  # tolerance: float rounding
        assert abs(b2 - (2857 - 5033 * nf / 9 + 325 * nf ** 2 / 27) / (128 * pi ** 3)) < 1e-12  # tolerance: float rounding
    anchor = QC.strong_anchor()
    for gev in (1.0, 2.0, 3.0, 5.0, 10.0, 30.0, 91.0, 170.0):
        mu = gev * MEV_PER_GEV
        # tolerance: 1e-9 ODE solver precision (solve_ivp) vs exact 1-loop closed form quark_angle.inverse_alpha_s
        assert abs(RS.alpha_s(mu, (anchor[0], 1 / float(anchor[1])), QC.thresholds(), 1) - _alpha_s(gev)) < 1e-9, gev


def test_the_heavy_quark_decoupling_matching_is_the_pdgs() -> None:
    """Established (PDG QCD review, RPP 2024 eqs. (9.4), (9.7); Chetyrkin, Kniehl, Steinhauser 1997, PRL 79, 2184):
    alpha_s^(n_f-1)(m_h) = zeta_g^2 alpha_s^(n_f)(m_h), with zeta_g^2 = 1 at one loop, 1 + (11/72)(alpha_s/pi)^2 at
    two loops in MS-bar at m_h(m_h) (1 - (7/24)(alpha_s/pi)^2 at the pole mass), and the three-loop CKS term
    (564731/124416 - (82043/27648) zeta_3 - (2633/31104) n_l)(alpha_s/pi)^3; quark_colour.thresholds() includes m_t
    so n_f = 6 above it; alpha_s with matching is reversible across m_t and scale_for_alpha_s inverts it."""
    from scipy.special import zeta
    pi = alphabet.half_turn()
    a_t = 0.108
    api = a_t / pi
    assert RS.decoupling_factor(a_t, 5, loops=1) == 1.0
    assert abs(RS.decoupling_factor(a_t, 5, loops=2, scheme="msbar") - (1 + 11 / 72 * api ** 2)) < 1e-14
    assert abs(RS.decoupling_factor(a_t, 5, loops=2, scheme="pole") - (1 - 7 / 24 * api ** 2)) < 1e-14
    cks3 = 564731 / 124416 - 82043 / 27648 * float(zeta(3)) - 2633 / 31104 * 5
    assert abs(RS.decoupling_factor(a_t, 5, loops=3, scheme="msbar") - (1 + 11 / 72 * api ** 2 + cks3 * api ** 3)) < 1e-14
    th = QC.thresholds()
    assert len(th) == 3 and th[2] == M.mass("Q007").value
    pdg_anchor = (M.mass("S044").value, M.review("alpha_s_mz").value)
    for loops in (1, 2, 3):
        for scheme in ("msbar", "pole") if loops <= 2 else ("msbar",):
            up = RS.alpha_s(350.0 * MEV_PER_GEV, pdg_anchor, th, loops=loops, matching_loops=loops, scheme=scheme)
            back = RS.alpha_s(pdg_anchor[0], (350.0 * MEV_PER_GEV, up), th, loops=loops, matching_loops=loops, scheme=scheme)
            assert abs(back - pdg_anchor[1]) < 1e-12, (loops, scheme, back, pdg_anchor[1])
            anchor_alpha = _alpha_s_anchor()
            mu_star = RS.scale_for_alpha_s(anchor_alpha, pdg_anchor, th, loops=loops, matching_loops=loops, scheme=scheme)
            check = RS.alpha_s(mu_star, pdg_anchor, th, loops=loops, matching_loops=loops, scheme=scheme)
            assert abs(check - anchor_alpha) < 1e-10, (loops, scheme, mu_star, check)


def test_the_inversion_of_pdg_alpha_s_to_one_tenth() -> None:
    """Inversion of PDG alpha_s^(5)(M_Z) = 0.1180 +- 0.0009 (n_f = 5 below m_t, n_f = 6 above) to 1/alpha_s(mu_*) = 10
    at 1-, 2-, and 3-loop running (continuous and matched)."""
    pdg = M.review("alpha_s_mz")
    mz = M.mass("S044").value
    th = QC.thresholds()
    anchor_alpha = _alpha_s_anchor()
    for loops in (1, 2, 3):
        lo_mu = RS.scale_for_alpha_s(anchor_alpha, (mz, pdg.value - pdg.error_negative), th, loops=loops, matching_loops=loops)
        mid_mu = RS.scale_for_alpha_s(anchor_alpha, (mz, pdg.value), th, loops=loops, matching_loops=loops)
        hi_mu = RS.scale_for_alpha_s(anchor_alpha, (mz, pdg.value + pdg.error_positive), th, loops=loops, matching_loops=loops)
        assert lo_mu < mid_mu < hi_mu
        assert abs(RS.alpha_s(mid_mu, (mz, pdg.value), th, loops=loops, matching_loops=loops) - anchor_alpha) < 1e-10


def test_the_ansatz_scale_two_mt_msbar_gives_pdg_alpha_s_and_closes_r_above_bottom() -> None:
    """Target (PDG RPP 2024 eq. 9.25, alpha_s(M_Z) = 0.1180 +- 0.0009; PDG R compilation above bottom):
    with the ansatz candidate that 1/alpha_s = day/strong_per_day = 10 is read at 2 m_t(m_t) (MS-bar top-pair threshold,
    not forced by E8/E9/modem; strong_reading in config stays 'm_Z'), 3-loop MS-bar running with n_f = 5, 6 and 3-loop
    decoupling matching gives alpha_s^(5)(M_Z) = 0.11815 (+0.16 sigma) and brings R above bottom to +0.0716 +- 0.0805 (+0.89 sigma)."""
    pdg = M.review("alpha_s_mz")
    mz = M.mass("S044").value
    mc, mb, _ = QC.thresholds()
    mt_msbar = M.value("Q007TP2").value * MEV_PER_GEV
    th_msbar = (mc, mb, mt_msbar)
    a_mz = RS.alpha_s(mz, (2 * mt_msbar, _alpha_s_anchor()), th_msbar, loops=RS.ORDER, matching_loops=RS.ORDER, scheme="msbar")
    assert abs(a_mz - pdg.value) <= pdg.error_positive, (a_mz, pdg.value, (a_mz - pdg.value) / pdg.error_positive)
    alpha_run = lambda e: RS.alpha_s(e * MEV_PER_GEV, (mz, a_mz), th_msbar, loops=RS.ORDER, matching_loops=RS.ORDER)
    assert _within("above bottom", RS.ORDER, alpha_run)


def test_the_ansatz_scale_ring_fifth_turn_gives_pdg_alpha_s_and_closes_r_above_bottom() -> None:
    """Target (PDG RPP 2024 eq. 9.25, alpha_s(M_Z) = 0.1180 +- 0.0009; PDG R compilation above bottom):
    with the ansatz candidate that 1/alpha_s = 10 is read one fifth of a Mercator turn above M_Z, M_Z exp(2 pi/5) =
    320.40 GeV (a ring step, not forced by E8/E9/modem; strong_reading in config stays 'm_Z'), 3-loop MS-bar running
    with n_f = 5, 6 and 3-loop decoupling matching gives alpha_s^(5)(M_Z) = 0.11792 (-0.09 sigma) and brings R above
    bottom to +0.0722 +- 0.0805 (+0.90 sigma)."""
    pdg = M.review("alpha_s_mz")
    mz = M.mass("S044").value
    mc, mb, _ = QC.thresholds()
    mt_msbar = M.value("Q007TP2").value * MEV_PER_GEV
    th_msbar = (mc, mb, mt_msbar)
    mu_fifth = mz * math.exp(alphabet.turn() / 5)
    a_mz = RS.alpha_s(mz, (mu_fifth, _alpha_s_anchor()), th_msbar, loops=RS.ORDER, matching_loops=RS.ORDER, scheme="msbar")
    assert abs(a_mz - pdg.value) <= pdg.error_positive, (a_mz, pdg.value, (a_mz - pdg.value) / pdg.error_positive)
    alpha_run = lambda e: RS.alpha_s(e * MEV_PER_GEV, (mz, a_mz), th_msbar, loops=RS.ORDER, matching_loops=RS.ORDER)
    assert _within("above bottom", RS.ORDER, alpha_run)


def _forced_scales_today() -> str:
    pdg = M.review("alpha_s_mz")
    mz = M.mass("S044").value
    mc, mb, _ = QC.thresholds()
    th_msbar = (mc, mb, M.value("Q007TP2").value * MEV_PER_GEV)
    from physics.math.counts import DAY, YEAR
    scales = (("M_Z", mz), ("4 M_Z", mz * (YEAR / DAY)), ("M_Z phi", mz * alphabet.phi()), ("DAY M_Z", mz * DAY))
    parts = []
    for name, s in scales:
        a = RS.alpha_s(mz, (s, _alpha_s_anchor()), th_msbar, loops=RS.ORDER, matching_loops=RS.ORDER, scheme="msbar")
        parts.append(f"{name}: {a:.5f} ({(a - pdg.value) / pdg.error_positive:+.1f} sigma)")
    return ("run 2765: no scale forced by E8, E9 or the modem gives alpha_s^(5)(M_Z) within 1 sigma of PDG 0.1180 +- "
            "0.0009 (strong_reading = 'm_Z' is an interpretation, -20.0 sigma); " + "; ".join(parts)
            + "; 2 m_t(m_t) (+0.16 sigma) and M_Z exp(2 pi/5) (-0.09 sigma) are ansatz candidates, not forced")


@expected_failure(_forced_scales_today)
def test_a_forced_structural_scale_with_one_tenth_gives_pdg_alpha_s() -> None:
    """Target (PDG RPP 2024 eq. 9.25): a scale forced by the E8/E9/modem structure (not chosen post hoc from the
    running) at which 1/alpha_s = day/strong_per_day = 10 gives alpha_s^(5)(M_Z) = 0.1180 +- 0.0009 at 3-loop."""
    pdg = M.review("alpha_s_mz")
    mz = M.mass("S044").value
    mc, mb, _ = QC.thresholds()
    th_msbar = (mc, mb, M.value("Q007TP2").value * MEV_PER_GEV)
    from physics import config
    from physics.math.counts import DAY, YEAR
    forced_scales = (mz, mz * (YEAR / DAY), mz * DAY, mz * YEAR, mz * alphabet.phi())
    anchor_alpha = _alpha_s_anchor()
    hit = any(abs(RS.alpha_s(mz, (s, anchor_alpha), th_msbar, loops=RS.ORDER, matching_loops=RS.ORDER, scheme="msbar")
                  - pdg.value) <= pdg.error_positive for s in forced_scales)
    assert config.setting("strong_reading").kind == "found" and hit


@expected_failure(lambda: f"run 2717: the package's alpha_s(M_Z) = strong_per_day/day = {_alpha_s(_gev('S044')):.4f} "
                  f"(config strong_per_day = 3, put in; strong_reading = m_Z) against the PDG's "
                  f"{M.review('alpha_s_mz').value} +- {M.review('alpha_s_mz').error_positive}: "
                  f"{(_alpha_s(_gev('S044')) - M.review('alpha_s_mz').value) / M.review('alpha_s_mz').error_positive:+.0f} "
                  f"standard errors; this is the cause of the R window above bottom not reached and of the larger part of the one "
                  f"below charm (test_the_r_ratio_below_charm_is_the_pdgs, test_the_r_ratio_above_bottom_is_the_pdgs)")
def test_the_package_alpha_s_at_the_z_is_the_pdgs() -> None:
    """Target (PDG, RPP 2024, sec. 9.4.8, eq. (9.25), data.pdg.review('alpha_s_mz')): the package's strong coupling at
    the Z mass is the world average alpha_s(M_Z^2) = 0.1180 +- 0.0009 within its error."""
    pdg = M.review("alpha_s_mz")
    assert abs(_alpha_s(_gev("S044")) - pdg.value) <= pdg.error_positive


def test_the_r_ratio_counts_the_package_charges() -> None:
    """The package's leading counts: N_c sum Q^2 = 2 for u, d, s; 10/3 with charm; 11/3 with bottom (three colours,
    charges 2/3 and -1/3)."""
    got = [H.r_ratio(*w[2]) for w in windows().values()]
    assert got == [2, Fraction(10, 3), Fraction(11, 3)]


@expected_failure(lambda: _r_today("below charm"))
def test_the_r_ratio_below_charm_is_the_pdgs() -> None:
    """Target (PDG's R compilation, data.pdg_r_ratio): below the J/psi, R from the established series over u, d, s
    with the package's alpha_s lies within one standard error of the inclusive measurements."""
    assert _within("below charm")


def test_the_r_ratio_from_charm_to_bottom_is_the_pdgs() -> None:
    """Target (PDG's R compilation, data.pdg_r_ratio): above the psi(4415) and below the Upsilon(1S), R from the
    established series over u, d, s, c with the package's alpha_s lies within one standard error of the measurements."""
    assert _within("charm to bottom")


@expected_failure(lambda: _r_today("above bottom"))
def test_the_r_ratio_above_bottom_is_the_pdgs() -> None:
    """Target (PDG's R compilation, data.pdg_r_ratio): above the Upsilon(11020) and below the Z's share, R from the
    established series over u, d, s, c, b with the package's alpha_s lies within one standard error of the measurements."""
    assert _within("above bottom")


def _pdg_today(name: str) -> str:
    """run 2717: the window with the PDG's alpha_s at three loops, in all and by experiment"""
    pdg = _alpha_s_pdg(RS.ORDER)
    lo, hi, _ = windows()[name]
    codes = sorted({p.code for p in RR.inclusive() if lo < p.ecm < hi})
    each = "; ".join(f"{c} {_sigmas(name, RS.ORDER, pdg, (c,))}" for c in codes)
    return (f"R in the window {name} with the PDG's alpha_s(M_Z) run at three loops and the series to a^3: "
            f"{_sigmas(name, RS.ORDER, pdg)} by experiment {each}")


def _test_the_window_with_the_pdgs_alpha_s(name: str) -> None:
    assert _within(name, RS.ORDER, _alpha_s_pdg(RS.ORDER)), _pdg_today(name)


@expected_failure(lambda: _pdg_today("below charm") + ": established QCD with the measured coupling does not reach this window "
                  "within one standard error either; KEDR alone is reached, the excess is the BES points of 1999 to 2001")
def test_the_r_ratio_below_charm_with_the_pdgs_alpha_s_is_the_pdgs() -> None:
    """Established physics against the measurement (rule 22, run 2717): below the J/psi, with the PDG's alpha_s(M_Z)
    (data.pdg.review) run at three loops (observer.particles.r_series.alpha_s) and the series to a^3 over u, d, s, R lies
    within one standard error of the PDG's compilation. It pins the windows' method: where established QCD with the
    measured coupling reaches the data, a window the package misses points at the package's coupling."""
    _test_the_window_with_the_pdgs_alpha_s("below charm")


def test_the_r_ratio_from_charm_to_bottom_with_the_pdgs_alpha_s_is_the_pdgs() -> None:
    """Established physics against the measurement (rule 22, run 2717): above the psi(4415) and below the Upsilon(1S),
    with the PDG's alpha_s(M_Z) run at three loops and the series to a^3 over u, d, s, c, R lies within one standard
    error of the PDG's compilation."""
    _test_the_window_with_the_pdgs_alpha_s("charm to bottom")


def test_the_r_ratio_above_bottom_with_the_pdgs_alpha_s_is_the_pdgs() -> None:
    """Established physics against the measurement (rule 22, run 2717): above the Upsilon(11020) and below the Z's
    share, with the PDG's alpha_s(M_Z) run at three loops and the series to a^3 over u, d, s, c, b, R lies within one
    standard error of the PDG's compilation."""
    _test_the_window_with_the_pdgs_alpha_s("above bottom")


def test_the_r_ratio_counts_three_colours() -> None:
    """Target (PDG's R compilation): in every window the measured R over the package's R per colour is nearest the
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
