"""Hydrogen's and deuterium's measured transition frequencies against the package (run 2708).

The targets are the measured frequencies CODATA 2022 takes as its input data for the Rydberg constant (Table XI of
Mohr, Newell, Taylor and Tiesinga, Rev. Mod. Phys. 97, 025002, 2025): 29 rows, each one experiment with its own
standard uncertainty, read by physics.data.codata_transitions. The package's frequency of a row is CODATA's
observational equation (Table XVII) on the package's levels,

    nu = [E(upper) - E(lower)]/h,   E(n, l, j) = -mu u^2/(1 + sqrt(1 - u^2)) + level_shift(n, l, j),

u = tanh y the lens's speed of the level (modem.lens.level_speed: Dirac's level mu sech y, its binding written without
the cancellation of two numbers near one), level_shift what the lens leaves out (atoms.lamb: the recoil, the Lamb shift
to two loops and alpha (Z alpha)^6, Salpeter's recoil, the nucleus's size), the scale alpha^2 m_e/2 from the measured
alpha and m_e (config hydrogen_scale) or CODATA's R_inf.

Run directly: python -m physics.tests.atoms.test_transitions [--table]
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
    from physics.atoms import transitions as X
    from physics.modem import lens
    mu, alpha = X.reduced_mass("H"), X.alpha()
    for n, j in ((1, 0.5), (2, 0.5), (3, 1.5), (8, 2.5)):
        y = math.atanh(lens.level_speed(n, j, alpha))
        assert abs(X.binding(n, j, "H") - lens.seen_binding(mu, y)) < mu * 1e-15, (n, j)


def _pulls(isotope: str, scale: str | None = None) -> list[tuple[str, float, float, float]]:
    """(label, measured kHz, package kHz, pull) of every row of an isotope; scale None the package's default"""
    from physics import config
    from physics.atoms import transitions as X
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
    """pairs of rows of one interval whose one-sigma bands do not overlap"""
    rows = T.rows()
    same = lambda x, y: (x.isotope, x.lower, x.upper, x.less) == (y.isotope, y.lower, y.upper, y.less)
    return [f"{x.label}/{y.label}" for i, x in enumerate(rows) for y in rows[i + 1:]
            if same(x, y) and abs(x.value - y.value) > x.uncertainty + y.uncertainty]


def _hydrogen_today() -> str:
    """today's reach on hydrogen's rows, computed"""
    try:
        a, b = _pulls("H"), _pulls("H", "Rydberg constant")
    except (ImportError, AttributeError) as e:
        return f"no package frequencies yet ({e})"
    out = lambda rows: ", ".join(f"{k} {p:+.3g}" for k, _, _, p in rows if abs(p) > 1)
    within = lambda rows: sum(abs(p) <= 1 for *_, p in rows)
    from physics import config
    from physics.atoms import lamb, transitions as X
    with config.override(hydrogen_scale="Rydberg constant"):
        gap = lamb.rydberg_scale(X.alpha(), X.electron_mass()) - 1
    one_two = {k: nu - m for k, m, nu, _ in a}["A7"], {k: nu - m for k, m, nu, _ in b}["A7"]
    a7 = T.row("A7")
    return (f"{within(a)} of {len(a)} within (scale alpha^2 m_e/2); out, as pulls: {out(a)}. With CODATA's R_inf "
            f"(partly circular: CODATA fits it from these rows) {within(b)} of {len(b)}; out: {out(b)}. 1S-2S (A7) "
            f"lies {one_two[0]:+.1f} kHz (scale A, which alone is {-gap * a7.value:+.1f} kHz: alpha^2 m_e/2 sits "
            f"{gap:.2g} below R_inf by the printed digits) and {one_two[1]:+.1f} kHz (R_inf) from the measured, "
            f"against {a7.uncertainty * 1e3:.0f} Hz: the terms "
            f"left out (three loops, the nucleus's self energy, hadronic pairs, the size at next order, the l > 0 "
            f"recoil of CODATA eq. 30) are kHz. And no levels can reach it: rows of one interval lie apart beyond "
            f"their joint one-sigma ({', '.join(_apart())}); CODATA's own adjustment expanded all 29 errors by 1.7")


@expected_failure(_hydrogen_today())
def test_target_every_measured_hydrogen_transition_is_the_packages_within_its_error() -> None:
    """Target (CODATA 2022, Table XI): each of hydrogen's 21 measured intervals (1S-2S, 1S-3S, 2S-4P, 2S-8S/8D/12D,
    the differences with a quarter of 1S-2S or 1S-3S, the Lamb shift 2S-2P1/2 and 2S-2P3/2), from the package (the
    lens's Dirac levels plus atoms.lamb.level_shift, scale from the measured alpha and m_e), within the row's own
    experimental uncertainty."""
    rows = _pulls("H")
    assert len(rows) == 21
    assert all(abs(p) <= 1 for _, _, _, p in rows), [(k, round(p, 1)) for k, _, _, p in rows if abs(p) > 1]


def _deuterium_today() -> str:
    """today's reach on deuterium's rows, computed; and the rows with the deuteron's radius in the package's size term"""
    try:
        rows = _pulls("D")
        from physics.data import codata
        from physics.atoms import lamb, transitions as X
    except (ImportError, AttributeError) as e:
        return f"no package frequencies yet ({e})"
    r_p, r_d = (codata.value(f"{x} rms charge radius")[0] for x in ("proton", "deuteron"))
    size = lambda n, l, j, iso: lamb.finite_size(n, l, 1, X.alpha(), X.reduced_mass(iso))
    def deuteron_size(t) -> float:                        # the size term's share of t's deuterium intervals, kHz
        nu = X.frequency(t.isotope, t.lower, t.upper, size)
        if t.less and t.less[1] == "D":
            nu -= float(t.less[0]) * X.frequency(*t.less[1:], part=size)
        return nu
    by = {t.label: t for t in T.rows()}
    with_rd = [(k, (nu + deuteron_size(by[k]) * (r_d * r_d / (r_p * r_p) - 1) - m) / by[k].uncertainty)
               for k, m, nu, _ in rows]
    show = lambda pairs: ", ".join(f"{k} {p:+.3g}" for k, p in pairs)
    return (f"{sum(abs(p) <= 1 for *_, p in rows)} of {len(rows)} within; pulls {show((k, p) for k, _, _, p in rows)}. "
            f"atoms.lamb.finite_size reads the proton's radius ({r_p * 1e15:.4f} fm) whatever the nucleus: the "
            f"deuteron's ({r_d * 1e15:.4f} fm) is not taken. With the deuteron's radius in the same size term the "
            f"pulls would be {show(with_rd)}; still left out: the deuteron's polarizability, the l-dependent recoil "
            f"of CODATA eq. 31 (a spin-one nucleus), and the terms hydrogen lacks")


@expected_failure(_deuterium_today())
def test_target_every_measured_deuterium_transition_is_the_packages_within_its_error() -> None:
    """Target (CODATA 2022, Table XI): each of deuterium's 8 measured intervals (2S-8S/8D/12D, the differences with a
    quarter of 1S-2S, and the isotope shift of 1S-2S, D less H), from the package with the deuteron's mass and charge
    radius, within the row's own experimental uncertainty."""
    rows = _pulls("D")
    assert len(rows) == 8
    assert all(abs(p) <= 1 for _, _, _, p in rows), [(k, round(p, 1)) for k, _, _, p in rows if abs(p) > 1]


def _per_hundredth_fm(t) -> float:
    """how far a row's package frequency moves, kHz, when the nucleus's radius grows by 0.01 fm: the size term
    (2/3)(Z alpha)^4 mu^3 r^2/n^3 goes as r^2, so d nu = 2 (0.01 fm/r) times its share of nu"""
    from physics.data import codata
    from physics.atoms import lamb, transitions as X
    size = lambda n, l, j, iso: lamb.finite_size(n, l, 1, X.alpha(), X.reduced_mass(iso))
    r = codata.value("proton rms charge radius")[0]
    return 2 * X.observed(t, part=size) * 1e-17 / r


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
