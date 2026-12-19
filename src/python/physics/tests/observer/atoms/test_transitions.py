"""Hydrogen's and deuterium's measured transition frequencies against the package (run 2708).

The targets are the measured frequencies CODATA 2022 takes as its input data for the Rydberg constant (Table XI of
Mohr, Newell, Taylor and Tiesinga, Rev. Mod. Phys. 97, 025002, 2025): 29 rows, each one experiment with its own
standard uncertainty, read by physics.data.codata_transitions. The package's frequency of a row is CODATA's
observational equation (Table XVII) on the package's levels,

    nu = [E(upper) - E(lower)]/h,   E(n, l, j) = -mu u^2/(1 + sqrt(1 - u^2)) + level_shift(n, l, j),

u = tanh y the lens's speed of the level (modem.projection.lens.level_speed: Dirac's level mu sech y, its binding written without
the cancellation of two numbers near one), level_shift what the lens leaves out (observer.atoms.lamb: the recoil, the Lamb shift
to two loops and alpha (Z alpha)^6, Salpeter's recoil, the nucleus's size), the scale alpha^2 m_e/2 from the measured
alpha and m_e (config hydrogen_scale) or CODATA's R_inf.

Run directly: python -m physics.tests.observer.atoms.test_transitions [--table]
"""
from __future__ import annotations

import sys

from physics.data import codata_transitions as T
from physics.tests.targets import expected_failure, run_module


# ------------------------------------------------------------------------------------------------------ the data

def test_the_data_are_every_row_of_codata_2022s_table_of_measured_transitions() -> None:
    """CODATA 2022, Table XI: 29 measured intervals, A1 to A29, hydrogen's 21 and deuterium's 8 (A5, D's 1S-2S less
    H's, counted with deuterium), each with a value, a standard uncertainty that matches the printed relative one, a
    lab, a first author, a year, a journal and a DOI; the intervals taken off are a quarter of 1S-2S or 1S-3S of the
    same isotope (A1-A4, A20, A21, A24, A25) or H's 1S-2S (A5)."""
    from fractions import Fraction
    rows = T.rows()
    assert [t.label for t in rows] == [f"A{k}" for k in range(1, len(rows) + 1)] and len(rows) == 29
    assert sum(t.isotope == "H" for t in rows) == 21 and sum(t.isotope == "D" for t in rows) == 8
    for t in rows:
        assert t.value > 0 and t.uncertainty > 0, t.label
        assert abs(t.uncertainty / t.value / t.rel_uncertainty - 1) < 0.05, (t.label, t.uncertainty / t.value)
        assert t.lab and t.first_author and 1979 <= t.year <= 2022 and t.journal and t.doi.startswith("10."), t
    quarter = {t.label for t in rows if t.less and t.less[0] == Fraction(1, 4)}
    assert quarter == {"A1", "A2", "A3", "A4", "A20", "A21", "A24", "A25"}
    assert T.row("A5").less == (1, "H", "1S1/2", "2S1/2") and T.row("A5").isotope == "D"
    assert "CODATA 2022" in T.edition() and "10.1103/RevModPhys.97.025002" in T.edition()


def test_the_one_s_two_s_row_is_matveevs() -> None:
    """The finest row: hydrogen's 1S1/2 - 2S1/2, 2 466 061 413 187.018(11) kHz (Matveev et al., MPQ, Phys. Rev. Lett.
    110, 230801, 2013), 4.4e-15; Parthey et al. 2011 (A6) read 17 Hz higher."""
    t = T.row("A7")
    assert (t.isotope, t.lower, t.upper, t.first_author, t.year) == ("H", "1S1/2", "2S1/2", "Matveev", 2013)
    assert t.value_text == "2 466 061 413 187.018(11)" and t.doi == "10.1103/PhysRevLett.110.230801"


# ------------------------------------------------------------------------------------------------- the package

def test_the_lenss_binding_without_cancellation_is_diracs_level() -> None:
    """The level's binding mu u^2/(1 + sqrt(1 - u^2)) is the lens's mu (1 - sech y), u = tanh y, to the rounding of
    the latter (mu x 1e-16, 5e-11 eV, 12 kHz): the same law, written so that a difference of two levels keeps its
    digits (0.3 Hz at hydrogen's 13.6 eV)."""
    import math
    from physics.observer.atoms import transitions as X
    from physics.modem.projection import lens
    mu, alpha = X.reduced_mass("H"), X.alpha()
    for n, j in ((1, 0.5), (2, 0.5), (3, 1.5), (8, 2.5)):
        y = math.atanh(lens.level_speed(n, j, alpha))
        assert abs(X.binding(n, j, "H") - lens.seen_binding(mu, y)) < mu * 1e-15, (n, j)


def test_a_binding_difference_keeps_its_digits_to_a_hertz() -> None:
    """Run 2709. The difference of two levels' bindings, the package's (observer.atoms.transitions.binding, the stable form
    mu u^2/(1 + sqrt(1 - u^2))), agrees with the same law evaluated to 50 digits (mpmath) at the same speeds u to
    better than 1 Hz: 2S - 1S, 3S - 1S, 8D5/2 - 2S, 2P3/2 - 2S1/2 and 12D5/2 - 2S of hydrogen and deuterium. The form
    mu (sech y_2 - sech y_1) lost up to 19 kHz to rounding (run 2708)."""
    import mpmath
    from physics.observer.atoms import transitions as X
    from physics.data import codata
    from physics.modem.projection import lens
    hz = codata.value("Planck constant in eV/Hz")[0]
    for iso in ("H", "D"):
        mu = X.reduced_mass(iso)
        for (n1, j1), (n2, j2) in (((1, 0.5), (2, 0.5)), ((1, 0.5), (3, 0.5)), ((2, 0.5), (8, 2.5)),
                                   ((2, 0.5), (2, 1.5)), ((2, 0.5), (12, 2.5))):
            u1, u2 = (mpmath.mpf(lens.level_speed(n, j, X.alpha())) for n, j in ((n1, j1), (n2, j2)))
            with mpmath.workdps(50):
                exact = mpmath.mpf(mu) * (mpmath.sqrt(1 - u2 * u2) - mpmath.sqrt(1 - u1 * u1))
                ours = X.binding(n1, j1, iso) - X.binding(n2, j2, iso)
                assert abs(float(ours - exact)) < hz, (iso, n1, n2, float(ours - exact) / hz)


def _pulls(isotope: str, scale: str | None = None) -> list[tuple[str, float, float, float]]:
    """(label, measured kHz, package kHz, pull) of every row of an isotope; scale None the package's default"""
    from physics import config
    from physics.observer.atoms import transitions as X
    out = []
    for t in (r for r in T.rows() if r.isotope == isotope):
        if scale is None:
            nu = X.observed(t)
        else:
            with config.override(hydrogen_scale=scale):
                nu = X.observed(t)
        out.append((t.label, t.value, nu, (nu - t.value) / t.uncertainty))
    return out


def test_rows_of_one_interval_lie_apart_beyond_their_joint_error() -> None:
    """Four pairs of rows in Table XI measure one interval each and lie further apart than their errors added: 1S-3S,
    Grinin 2020 (A9) and Fleurbaey 2018 (A22), 2.1 combined standard deviations, as CODATA says; 2S-8D5/2,
    de Beauvoir 1997 (A12) and Brandt 2022 (A23), 2.0; the Lamb shift 2S-2P1/2, Newton 1979 (A26) and Lundeen 1981
    (A27) each against Bezginov 2019 (A29), 1.6 and 1.6. Their one-sigma bands do not overlap, so no set of levels
    lies within one sigma of both rows of a pair. The two 1S-2S rows (A6, A7) lie 1.1 apart, their bands overlap."""
    import math
    assert _apart() == ["A9/A22", "A12/A23", "A26/A29", "A27/A29"]
    for a, b, apart in (("A9", "A22", 2.1), ("A12", "A23", 2.0), ("A26", "A29", 1.6), ("A27", "A29", 1.6),
                        ("A6", "A7", 1.1)):
        x, y = T.row(a), T.row(b)
        assert (x.isotope, x.lower, x.upper) == (y.isotope, y.lower, y.upper)
        assert round(abs(x.value - y.value) / math.hypot(x.uncertainty, y.uncertainty), 1) == apart, (a, b)


def _apart() -> list[str]:
    """pairs of rows of one interval whose one-sigma bands do not overlap (observer.atoms.transitions.apart_pairs)"""
    from physics.observer.atoms import transitions as X
    return [f"{a}/{b}" for a, b, _ in X.apart_pairs()]


def _hydrogen_today() -> str:
    """today's reach on hydrogen's rows, computed"""
    try:
        a, b = _pulls("H"), _pulls("H", "Rydberg constant")
    except (ImportError, AttributeError) as e:
        return f"no package frequencies yet ({e})"
    out = lambda rows: ", ".join(f"{k} {p:+.3g}" for k, _, _, p in rows if abs(p) > 1)
    within = lambda rows: sum(abs(p) <= 1 for *_, p in rows)
    from physics import config
    from physics.observer.atoms import lamb, transitions as X
    with config.override(hydrogen_scale="Rydberg constant"):
        gap = lamb.rydberg_scale(X.alpha(), X.electron_mass()) - 1
    one_two = {k: nu - m for k, m, nu, _ in a}["A7"], {k: nu - m for k, m, nu, _ in b}["A7"]
    a7 = T.row("A7")
    return (f"{within(a)} of {len(a)} within (scale alpha^2 m_e/2); out, as pulls: {out(a)}. With CODATA's R_inf "
            f"(partly circular: CODATA fits it from these rows) {within(b)} of {len(b)}; out: {out(b)}. 1S-2S (A7) "
            f"lies {one_two[0]:+.1f} kHz (scale A, which alone is {-gap * a7.value:+.1f} kHz: alpha^2 m_e/2 sits "
            f"{gap:.2g} below R_inf by the printed digits) and {one_two[1]:+.1f} kHz (R_inf) from the measured, "
            f"against {a7.uncertainty * 1e3:.0f} Hz: the terms "
            f"left out (three loops, the nucleus's self energy, the hadronic pairs, CODATA's G_REC and the nuclear "
            f"terms at alpha^5 and beyond, eqs. 51, 56-62) are kHz. And no levels can reach it: rows of one "
            f"interval lie apart beyond "
            f"their joint one-sigma ({', '.join(_apart())}); CODATA's own adjustment expanded all 29 errors by "
            f"{T.expansion_factor()}")


@expected_failure(_hydrogen_today)
def test_target_every_measured_hydrogen_transition_is_the_packages_within_its_error() -> None:
    """Target (CODATA 2022, Table XI): each of hydrogen's 21 measured intervals (1S-2S, 1S-3S, 2S-4P, 2S-8S/8D/12D,
    the differences with a quarter of 1S-2S or 1S-3S, the Lamb shift 2S-2P1/2 and 2S-2P3/2), from the package (the
    lens's Dirac levels plus observer.atoms.lamb.level_shift, scale from the measured alpha and m_e), within the row's own
    experimental uncertainty."""
    rows = _pulls("H")
    assert len(rows) == 21
    assert all(abs(p) <= 1 for _, _, _, p in rows), [(k, round(p, 1)) for k, _, _, p in rows if abs(p) > 1]


def _deuterium_today() -> str:
    """today's reach on deuterium's rows, computed"""
    try:
        rows = _pulls("D")
        from physics.data import codata
    except (ImportError, AttributeError) as e:
        return f"no package frequencies yet ({e})"
    r_d = codata.value("deuteron rms charge radius")[0]
    show = lambda pairs: ", ".join(f"{k} {p:+.3g}" for k, p in pairs)
    return (f"{sum(abs(p) <= 1 for *_, p in rows)} of {len(rows)} within; pulls {show((k, p) for k, _, _, p in rows)}, "
            f"as kHz {show((k, nu - m) for k, m, nu, _ in rows)}; with the deuteron's own radius "
            f"({r_d * 1e15:.4f} fm), its spin-one recoil (CODATA 2022 eq. 31) and its polarizability (eq. 55). "
            f"Left out: the Friar radii at alpha^5 (eq. 53, 0.1 to 0.2 kHz at 1S), the nuclear terms at alpha^6 and "
            f"beyond (eqs. 56-62), the hadronic pairs, three loops: what A5, D's 1S-2S less H's to 15 Hz, measures")


@expected_failure(_deuterium_today)
def test_target_every_measured_deuterium_transition_is_the_packages_within_its_error() -> None:
    """Target (CODATA 2022, Table XI): each of deuterium's 8 measured intervals (2S-8S/8D/12D, the differences with a
    quarter of 1S-2S, and the isotope shift of 1S-2S, D less H), from the package with the deuteron's mass and charge
    radius, within the row's own experimental uncertainty."""
    rows = _pulls("D")
    assert len(rows) == 8
    assert all(abs(p) <= 1 for _, _, _, p in rows), [(k, round(p, 1)) for k, _, _, p in rows if abs(p) > 1]


# ------------------------------------------------------------------------------------------- the Birge ratio
# R_B = sqrt((1/N) sum_i ((nu_i^package - nu_i^measured)/sigma_i)^2) (run 2709). The facts below check how each form
# is computed; the package's values stand in the targets' reasons (computed), the targets state where R_B must come.

def test_the_birge_ratio_of_the_lines_is_the_root_mean_square_pull() -> None:
    """Run 2709. (a) The lines as they are, the scale from config hydrogen_scale: R_B is the root mean square of each
    isotope's pulls (21 hydrogen rows, 8 deuterium), each pull (package - measured)/sigma of one row of Table XI."""
    import math
    from physics.observer.atoms import transitions as X
    for iso, n in (("H", 21), ("D", 8)):
        rows = _pulls(iso)
        assert [k for k, *_ in rows] == [k for k, *_ in X.pulls(iso)] and len(rows) == n
        assert abs(X.birge_lines(iso) / math.sqrt(sum(p * p for *_, p in rows) / n) - 1) < 1e-12


def test_the_shape_divides_the_scale_out() -> None:
    """Run 2709. (b) The shape: each row a ratio to hydrogen's 1S-2S (A7, Matveev 2013, the finest row),
    r_i = nu_i/nu_A7, sigma_r^2 = (sigma_i/nu_A7)^2 + (nu_i sigma_A7/nu_A7^2)^2 (the reference's correlation between
    rows neglected: its 11 Hz scaled by nu_i/nu_A7 is below every other row's error). Fit-free: one row, not a fitted
    factor. Every level carries the scale (config hydrogen_scale) as one factor, so the shape is the same under either
    scale, to the floating-point rounding of frequencies of 1e12 kHz (1e-4 of a pull). The scale fitted out instead,
    the one weighted factor s = sum nu m/sigma^2 / sum nu^2/sigma^2 over N - 1 degrees of freedom, gives hydrogen's
    within a per cent, since the 1S-2S rows pin s."""
    from physics import config
    from physics.observer.atoms import transitions as X
    h = X.birge_shape("H")
    d = X.birge_shape("D")
    assert [k for k, _ in X.shape_pulls("H")] == [k for k, *_ in X.pulls("H") if k != X.REFERENCE]
    assert len(X.shape_pulls("D")) == 8
    with config.override(hydrogen_scale="Rydberg constant"):
        assert abs(X.birge_shape("H") / h - 1) < 1e-4
        assert abs(X.birge_shape("D") / d - 1) < 1e-4
    assert abs(X.birge_fitted("H") / h - 1) < 0.01, (X.birge_fitted("H"), h)


def test_the_datas_own_birge_ratio() -> None:
    """Run 2709. How far the measured rows lie from one another, no theory: the rows that measure one interval
    ({A6, A7} 1S-2S, {A9, A22} 1S-3S, {A12, A23} 2S-8D5/2, {A26, A27, A29} the Lamb shift 2S-2P1/2), each group's
    chi^2 about its weighted mean, R_B = sqrt(sum chi^2/sum (k - 1)) = sqrt(14.5/5) = 1.705; the four pairs whose
    one-sigma bands do not overlap (A9/A22 2.12, A12/A23 1.98, A26/A29 1.59, A27/A29 1.59), sqrt of the mean z^2
    = 1.835.
    Beside them CODATA 2022's expansion factor 1.7 (Sec. XV), applied to all 29 rows (and to the theory's 25 additive
    corrections and the 6 muonic Lamb shifts) to bring every residual of its whole adjustment to 2 or less. The
    grouped number is the data's own: each row counted once, the degrees of freedom right; it is CODATA's 1.7."""
    from physics.observer.atoms import transitions as X
    from physics.data import codata_transitions as T
    assert X.data_groups() == [["A6", "A7"], ["A9", "A22"], ["A12", "A23"], ["A26", "A27", "A29"]]
    assert round(X.birge_data(), 3) == 1.705 and round(X.birge_pairs(), 3) == 1.835
    assert [f"{a}/{b}" for a, b, _ in X.apart_pairs()] == ["A9/A22", "A12/A23", "A26/A29", "A27/A29"]
    assert T.expansion_factor() == 1.7 and round(X.birge_data(), 1) == T.expansion_factor()


def test_nists_rows_in_the_shape_form() -> None:
    """Run 2709. (c) NIST's 66 rows of hydrogen (65 levels above the ground named by n, l, j, and the ionization
    limit), each a ratio to NIST's 2s1/2 (which is the measured 1S-2S), errors propagated as in (b): 65 ratios, the
    same under either scale."""
    from physics import config
    from physics.observer.atoms import transitions as X
    rows = X.nist_rows()
    assert len(rows) == 66 and rows[-1][0] == "limit" and sum(k == "2s1/2" for k, *_ in rows) == 1
    c = X.birge_nist_shape()
    assert len(X.nist_shape_pulls()) == 65
    with config.override(hydrogen_scale="Rydberg constant"):
        assert abs(X.birge_nist_shape() / c - 1) < 1e-4


def test_the_order_and_the_digits_are_read_from_the_same_rows() -> None:
    """Run 2709. (d) Order: NIST's 66 rows in NIST's order (NIST lists by energy) against the package's: Spearman's
    rank correlation and the pairs, of 2145, the package puts the other way round. (e) Digits: -log10 of the relative
    deviation |nu^package - nu^measured|/nu^measured of hydrogen's 1S-2S (A7) and the median over its 21 rows; and
    the median relative deviation over NIST's 66."""
    import math
    import statistics
    from physics.observer.atoms import transitions as X
    from physics.data import codata_transitions as T
    rows = X.nist_rows()
    assert max(rows, key=lambda r: r[1])[0] == "limit" == max(rows, key=lambda r: r[3])[0]
    rho, inverted, pairs = X.order_against_nist()
    assert pairs == 66 * 65 // 2 and -1 <= rho <= 1 and 0 <= inverted <= pairs
    d = X.digits()
    rel = {k: abs(dk) / T.row(k).value for k, dk, _ in X.pulls("H")}
    assert d["1S-2S"] == -math.log10(rel["A7"])
    assert d["median H"] == statistics.median(-math.log10(x) for x in rel.values())
    assert d["median NIST"] == statistics.median(abs(p - v) / v for _, v, _, p in rows)


def _birge_today() -> str:
    """today's Birge ratios, computed: (a) the lines, (b) the shape, (c) NIST's shape; the data's own"""
    try:
        from physics import config
        from physics.observer.atoms import transitions as X
        from physics.data import codata_transitions as T
        with config.override(hydrogen_scale="Rydberg constant"):
            b_lines = X.birge_lines("H")
        worst = lambda rows: ", ".join(f"{k} {p:+.3g}" for k, p in sorted(rows, key=lambda r: -abs(r[1]))[:4])
        d = X.digits()
        return (f"R_B: (a) the lines, hydrogen {X.birge_lines('H'):.4g} (scale alpha^2 m_e/2; {b_lines:.4g} with "
                f"CODATA's R_inf), deuterium {X.birge_lines('D'):.4g}; (b) the shape, hydrogen {X.birge_shape('H'):.4g}"
                f" ({sum(abs(p) <= 1 for _, p in X.shape_pulls('H'))} of 20 within; the scale fitted out "
                f"{X.birge_fitted('H'):.4g}; largest {worst(X.shape_pulls('H'))}), deuterium {X.birge_shape('D'):.4g}"
                f" ({worst(X.shape_pulls('D'))}); (c) NIST's 66 rows in the shape form {X.birge_nist_shape():.4g} "
                f"({sum(abs(p) <= 1 for _, p in X.nist_shape_pulls())} of 65 within; largest "
                f"{worst(X.nist_shape_pulls())}). The data's own {X.birge_data():.4g} (rows of one interval about "
                f"their weighted means), {X.birge_pairs():.4g} (the four pairs apart); CODATA's expansion factor "
                f"{T.expansion_factor()}. Digits: 1S-2S {d['1S-2S']:.3g}, median over hydrogen's rows "
                f"{d['median H']:.3g}; NIST's median relative deviation {d['median NIST']:.3g}")
    except (ImportError, AttributeError) as e:
        return f"no Birge ratio yet ({e})"


_BIRGE_CACHE: str | None = None


def _birge_reason() -> str:
    global _BIRGE_CACHE
    if _BIRGE_CACHE is None:
        _BIRGE_CACHE = _birge_today()
    return _BIRGE_CACHE


@expected_failure(_birge_reason)
def test_target_the_packages_shape_birge_ratio_on_hydrogen_is_no_larger_than_the_datas_own() -> None:
    """Target (CODATA 2022, Table XI): with the scale divided out (ratios to 1S-2S), hydrogen's measured rows lie
    about the package no further than the rows of one interval lie about each other: R_B(shape, H) <= R_B(data),
    the data's own Birge ratio (1.705, CODATA's expansion factor 1.7)."""
    from physics.observer.atoms import transitions as X
    assert X.birge_shape("H") <= X.birge_data()


@expected_failure(_birge_reason)
def test_target_the_packages_lines_birge_ratio_on_hydrogen_is_no_larger_than_the_datas_own() -> None:
    """Target (CODATA 2022, Table XI): the lines as they are, the scale from the measured alpha and m_e:
    R_B(lines, H) <= R_B(data)."""
    from physics.observer.atoms import transitions as X
    assert X.birge_lines("H") <= X.birge_data()


@expected_failure(_birge_reason)
def test_target_the_packages_shape_birge_ratio_on_deuterium_is_no_larger_than_the_datas_own() -> None:
    """Target (CODATA 2022, Table XI): deuterium's 8 rows as ratios to hydrogen's 1S-2S: R_B(shape, D) <= R_B(data)."""
    from physics.observer.atoms import transitions as X
    assert X.birge_shape("D") <= X.birge_data()


@expected_failure(_birge_reason)
def test_target_nists_hydrogen_levels_in_the_shape_form_lie_within_their_errors() -> None:
    """Target (NIST ASD, H I): NIST's 66 rows as ratios to its 2s1/2, against the package's, R_B <= 1."""
    from physics.observer.atoms import transitions as X
    assert X.birge_nist_shape() <= 1


def _order_today() -> str:
    try:
        from physics.observer.atoms import transitions as X
        rho, inverted, pairs = X.order_against_nist()
        rows = X.nist_rows()
    except (ImportError, AttributeError) as e:
        return f"no order yet ({e})"
    import math
    out = [f"{a[0]}/{b[0]} (NIST {a[1] - b[1]:+.2g} +- {math.hypot(a[2], b[2]):.2g}, package {a[3] - b[3]:+.2g} "
           f"cm^-1, {((a[3] - b[3]) - (a[1] - b[1])) / math.hypot(a[2], b[2]):+.2g} sigma)"
           for i, a in enumerate(rows) for b in rows[i + 1:] if (a[1] - b[1]) * (a[3] - b[3]) < 0]
    return (f"Spearman {rho:.6f}; {inverted} of {pairs} pairs the other way round, each two levels Dirac leaves "
            f"degenerate (same n and j), split by the Lamb shift by about 1e-5 cm^-1, at NIST's own uncertainty of the "
            f"split: {'; '.join(out)}")


@expected_failure(_order_today)
def test_target_the_package_puts_nists_hydrogen_levels_in_nists_order() -> None:
    """Target (NIST ASD, H I): NIST's 66 rows of hydrogen in the package's order are in NIST's: no pair the other way
    round."""
    from physics.observer.atoms import transitions as X
    rho, inverted, pairs = X.order_against_nist()
    assert inverted == 0


def _per_hundredth_fm(t) -> float:
    """how far a row's package frequency moves, kHz, when each nucleus's radius grows by 0.01 fm: the size term
    (2/3)(Z alpha)^4 mu^3 r_N^2/n^3 goes as r_N^2, so d nu = 2 (0.01 fm/r_N) times its share of nu, isotope by
    isotope"""
    from physics.data import codata
    from physics.observer.atoms import lamb, transitions as X
    def grow(n, l, j, iso) -> float:
        nucleus = X.NUCLEUS[iso]
        r = codata.value(f"{nucleus} rms charge radius")[0]
        return 2 * lamb.finite_size(n, l, 1, X.alpha(), X.reduced_mass(iso), nucleus) * 1e-17 / r
    return X.observed(t, part=grow)


def table() -> str:
    """the rows, measured against the package: difference (kHz) and pull, scale A (alpha^2 m_e/2) and B (CODATA's
    R_inf), and the move per 0.01 fm of the radius"""
    a = {k: (m, nu, p) for iso in ("H", "D") for k, m, nu, p in _pulls(iso)}
    b = {k: (m, nu, p) for iso in ("H", "D") for k, m, nu, p in _pulls(iso, "Rydberg constant")}
    lines = ["| row | interval | measured (kHz) | lab, year | A: package - measured (kHz) | A: pull | B: diff (kHz) "
             "| B: pull | per +0.01 fm (kHz) |", "|---" * 9 + "|"]
    for t in T.rows():
        iv = f"{t.isotope} {t.lower}-{t.upper}" + (f" - {t.less[0]} {t.less[1]} {t.less[2]}-{t.less[3]}" if t.less else "")
        (m, nu, p), (_, nub, pb) = a[t.label], b[t.label]
        lines.append(f"| {t.label} | {iv} | {t.value_text} | {t.first_author} {t.lab} {t.year} | {nu - m:+.3f} | "
                     f"{p:+.3g} | {nub - m:+.3f} | {pb:+.3g} | {_per_hundredth_fm(t):+.3f} |")
    return "\n".join(lines)


def main() -> int:
    if "--table" in sys.argv:
        print(table())
        return 0
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
