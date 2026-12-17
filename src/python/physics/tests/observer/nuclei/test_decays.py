"""How each nucleus decays: the package's Q-values, its mode, the path it walks on the chart, and its half-life.

The chapter, as tests. The TARGETS first (measured, IAEA LiveChart through physics.data.iaea; rule 14: a target the
package does not reach is an expected failure whose reason gives today's distance):

    every measured nucleus decays the way the IAEA records it: stable, beta-minus, electron capture or beta-plus, alpha
    every beta emitter goes the measured way (beta-minus against capture or beta-plus)
    the package's Q-values of beta-minus, capture and alpha are the IAEA's
    the measured alpha half-lives within one decade (Gamow's tunnelling, borrowed, on the package's Q)
    the measured beta half-lives within one decade (Fermi's integral with Sargent's typical log ft, borrowed)

Then the guards: the Q formula gives the IAEA's own Q from the IAEA's own masses; every decay is a straight step on the
chart turned by 45 degrees (A/2 across, N - Z up); the path of a nucleus follows the package's modes to its end; the
half-life laws carry their numbers in config.

Run:  PYTHONPATH=. python -m physics.tests.observer.nuclei.test_decays
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction

from physics import config
from physics.data import iaea
from physics.observer.nuclei import decays as D
from physics.tests.targets import expected_failure, run_module


# ================================================================================================ the targets

def _modes_today() -> str:
    c = D.mode_counts()
    return (f"the package's mode (largest positive Q) is the IAEA's for {c['matched']} of {c['compared']} measured "
            f"nuclei; by mode " + ", ".join(f"{m} {k['matched']}/{k['compared']}" for m, k in c["by_mode"].items()))


@expected_failure(_modes_today)
def test_target_every_measured_nucleus_decays_the_measured_way() -> None:
    """Target (IAEA): for every nucleus with a measured binding (Z, N >= 2) whose first decay the IAEA records as
    stable, beta-minus, electron capture or beta-plus, or alpha, the package's mode is that one."""
    c = D.mode_counts()
    assert c["compared"] > 2000
    assert c["matched"] == c["compared"], (c["matched"], c["compared"])


def _beta_today() -> str:
    c = D.mode_counts()
    return f"the package's beta direction is the IAEA's for {c['beta_matched']} of {c['beta_compared']} beta emitters"


@expected_failure(_beta_today)
def test_target_every_beta_emitter_goes_the_measured_way() -> None:
    """Target (IAEA): for every measured beta emitter (first mode beta-minus, or capture and beta-plus) the package's
    Q of that direction is positive and the other one's is not larger."""
    c = D.mode_counts()
    assert c["beta_compared"] > 2000
    assert c["beta_matched"] == c["beta_compared"]


def _q_today() -> str:
    s = D.q_scores()
    return "median |package Q - IAEA Q|: " + ", ".join(f"{m} {v['median_abs_MeV']:.2f} MeV over {v['n']}"
                                                       for m, v in s.items())


@expected_failure(_q_today)
def test_target_the_package_q_values_are_the_measured_ones() -> None:
    """Target (IAEA qbm, qec, qa): the package's Q-values of beta-minus, capture and alpha are the IAEA's to within
    three of the IAEA's standard uncertainties, for every nucleus where both are given."""
    for mode, s in D.q_scores().items():
        assert s["n"] > 1000, mode
        assert s["within_3_sigma"] == s["n"], (mode, s)


def _half_lives_today(kind: str) -> str:
    s = D.half_life_scores()[kind]
    return (f"{kind}: {s['n']} measured, within one decade {s['within_1']} ({s['within_1'] / s['n']:.0%}), within two "
            f"{s['within_2']} ({s['within_2'] / s['n']:.0%}), median miss {s['median_decades']:.1f} decades, Spearman "
            f"{s['spearman']:.2f}; {s['no_prediction']} the package does not let decay this way")


@expected_failure(lambda: _half_lives_today("alpha"))
def test_target_alpha_half_lives_within_one_decade() -> None:
    """Target (IAEA half_life_sec): for every nucleus whose first measured decay is alpha, the package's alpha
    half-life (Gamow's tunnelling on the package's Q_alpha) is the measured partial half-life within one decade."""
    s = D.half_life_scores()["alpha"]
    assert s["n"] > 300
    assert s["within_1"] == s["n"]


@expected_failure(lambda: _half_lives_today("beta"))
def test_target_beta_half_lives_within_one_decade() -> None:
    """Target (IAEA half_life_sec): for every nucleus whose first measured decay is beta-minus, or capture and
    beta-plus, the package's half-life of that mode (Fermi's integral on the package's Q, Sargent's typical log ft)
    is the measured partial half-life within one decade."""
    s = D.half_life_scores()["beta"]
    assert s["n"] > 1500
    assert s["within_1"] == s["n"]


# ================================================================================================ the guards

def test_the_q_formula_gives_the_iaea_q_from_the_iaea_masses() -> None:
    """The Q formula with the IAEA's bindings in place of the package's gives the IAEA's own Q-values (atomic masses:
    Q_beta- = B' - B + m_n - m_p - m_e, Q_EC = B' - B - (m_n - m_p - m_e), Q_alpha = B' + B(He-4) - B), to 5 keV
    plus three of the file's uncertainties, wherever the file gives the Q and both bindings."""
    measured = {"B-": iaea.beta_energies(), "EC": iaea.capture_energies(), "A": iaea.alpha_energies()}
    checked = 0
    for (Z, N) in iaea.bindings():
        if Z < 2 or N < 2:
            continue
        q = D.q_values_from(iaea.binding, Z, N)
        for mode, table in measured.items():
            if (Z, N) in table and not math.isnan(q[mode]):
                val, unc = table[(Z, N)]
                tol = 0.005 + 3 * (0.0 if math.isnan(unc) else unc)
                bind_unc = iaea.bindings()
                dz, dn = D.STEPS[mode]
                tol += 3 * (bind_unc[(Z, N)][1] + bind_unc.get((Z + dz, N + dn), (0, 0))[1])
                assert abs(q[mode] - val) < tol, (Z, N, mode, q[mode], val)
                checked += 1
    assert checked > 5000, checked


def test_every_decay_is_a_straight_step_on_the_turned_chart() -> None:
    """On the chart turned by 45 degrees, x = A/2 (deuterons; half steps for odd A) and y = N - Z (twice T_z), every
    decay is a straight step: beta-minus (0, -2), capture and beta-plus (0, +2), alpha (-2, 0); mirror nuclei are
    reflections across N - Z = 0 and isobars are columns."""
    want = {"B-": (0, -2), "EC": (0, 2), "A": (-2, 0)}
    for Z, N in ((26, 30), (92, 146), (7, 8), (55, 82)):
        x, y = D.place(Z, N)
        for mode, (dz, dn) in D.STEPS.items():
            x2, y2 = D.place(Z + dz, N + dn)
            assert (x2 - x, y2 - y) == want[mode], mode
        assert D.place(N, Z) == (x, -y)
    assert D.place(7, 8) == (Fraction(15, 2), 1)


def test_the_path_follows_the_package_modes_to_its_end() -> None:
    """The decay path of uranium-238 on the package: each step is the package's mode of the nucleus it leaves and its
    straight step; the path ends at a nucleus the package holds still (no positive Q) or leaves the chart."""
    p = D.path(92, 146)
    assert p[0][:2] == (92, 146)
    for (z, n, mode), (z2, n2, _m2) in zip(p, p[1:]):
        assert mode == D.predicted_mode(z, n)
        assert (z2 - z, n2 - n) == D.STEPS[mode]
    z, n, last = p[-1]
    assert last == D.predicted_mode(z, n)
    assert last == "stable" or last is None or len(p) == D.MAX_PATH


def test_the_half_life_laws_carry_their_numbers_in_config() -> None:
    """The two textbook laws that turn the package's Q into a half-life are borrowed Settings with what would find
    them, and every number they use beyond measured constants is a Setting of its own: Gamow's tunnelling (alpha; its
    radii from the IAEA's charge radii, its assault from the alpha's own speed, no number added) and Fermi's integral
    with Sargent's typical log ft (beta; one borrowed number, Singh et al. 1998)."""
    names = D.HALF_LIFE_SETTINGS
    for name in names:
        s = config.setting(name)
        assert s.kind == "borrowed", name
        assert len(s.to_find) > 10, name
        assert any(u.startswith("observer.nuclei.decays.") for u in s.used_by), name
    assert set(D.BORROWED_LAWS) == set(names)
    assert D.borrowed_numbers() == ["beta_log_ft"]


def test_the_package_mode_count_is_printed() -> None:
    """A fact, printed for the status page and the report: how many measured nuclei the package sends the measured
    way (the scene of 9 Dec claimed 1838 of 1863 for the beta direction on the old chart)."""
    c = D.mode_counts()
    print(f"  modes: {c['matched']}/{c['compared']}; beta direction: {c['beta_matched']}/{c['beta_compared']}")
    for kind in ("alpha", "beta"):
        print("  half-lives,", _half_lives_today(kind))
    assert 0 < c["matched"] <= c["compared"]


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
