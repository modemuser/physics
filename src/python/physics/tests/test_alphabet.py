"""The alphabet (physics.alphabet, 14 Dec): the four durations live in one place, and the package writes them by name."""
from __future__ import annotations

import ast
import math
import os
import sys
from fractions import Fraction

from physics import alphabet as A

SLOW: list[str] = []

# file:line of an integer literal 30 or 120 in the package that is not the day or the year, each with its reason
ALLOWED: dict[str, str] = {
    'atoms/hydrogen.py: def generate_candidates(bases: dict[str, float], k_min: int = -30, k_max: int = 30) -> list[tuple[str, int, float]]:': "k from -30 to 30: the range of powers searched for a base",
    'atoms/hydrogen.py: for k in range(-30, 31):': "k from -30 to 30: the range of powers searched for a shared k",
    'atoms/walkers/feynman_kac.py: if n_steps <= 120:': "120 steps: where the walk sum turns from step-by-step to spectral",
    'atoms/walkers/feynman_kac.py: g_sym_30_real = walk_green_sum(L, 30, symmetric=True)': "a walk sum of 30 steps, checked against its spectral form",
    'atoms/walkers/feynman_kac.py: s30_k[gen] = (1.0 - lam_sym[gen] ** 30) / (1.0 - lam_sym[gen]) + 0.5 * (lam_sym[gen] ** 30)': "the same 30-step sum in Fourier space",
    'atoms/walkers/feynman_kac.py: for n_st in (30, 100, 300, 1000, 4000):': "30 steps: the first of the step counts in the convergence list",
    'atoms/walkers/feynman_kac.py: if l1_diff < 1e-10 and step_idx >= 30:': "at least 30 steps before the imaginary-time walk may stop",
    'atoms/walkers/signed.py: _run_he_logged(224, 0.15, 5.0, 120),': "120: a random seed of a helium run",
    'e8/lattice.py: cnt = [0] * 120': "the 120 lines: E8's 240 roots up to sign",
    'e8/lattice.py: for ln_idx in range(120):': "the 120 lines",
    'e8/lattice.py: rhs = [0] * 120 + [1]': "the 120 lines",
    'e8/lattice.py: a_mat = np.zeros((len(f_list), 120), dtype=np.float64)': "the 120 lines",
    'e8/lattice.py: return rank, 120 - rank': "the 120 lines",
    'e8/series.py: (1, 2, 4): [2, 8, 12, 14, 18, 20, 24, 30],': "the degrees of E8's invariants, 2 ... 30, listed by value",
    'e8/series.py: roots = [complex(r) for r in f.nroots(n=30)]': "30 digits for sympy's nroots",
    'e8/series.py: return max(complex(r).real for r in f.nroots(n=30) if abs(complex(r).imag) < 1e-20)': "30 digits for sympy's nroots",
    'light/views.py: r_sites: tuple[int, ...] = (10, 20, 30, 40),': "30 sites: one of the distances the Coulomb law is evaluated at",
    'modem/modulation.py: DIVISORS_30: tuple[int, ...] = (1, 2, 3, 5, 6, 10, 15, 30)': "the divisors of the day listed by value (DIVISORS_30)",
    'modem/numbers.py: INTEGERS = tuple(range(1, 13)) + (16, 24, 30, 60, 120, 240, 248)': "a list of whole numbers to compare with, listed by value",
    'nuclei/census.py: assert len(closed_fours) == 30': "30 closed fours: a count of nucleon quadruples",
    "nuclei/chart.py: for name, Z, N in (('helium-4', 2, 2), ('oxygen-16', 8, 8), ('calcium-40', 20, 20), ('iron-56', 26, 30), ('lead-208', 82, 126),": "iron-56's 30 neutrons",
    'nuclei/nucleus_views.py: q_alpha_fe56 = gs[(24, 28)] + b_he4 - gs[(26, 30)]': "iron-56's 30 neutrons",
    'machine_sheet.py: return sp.Float(S.stretch_exact(int(m.group(1))), 30)': "30 digits for sympy's Float",
    'machine_sheet.py: z = complex(sp.N(v, 30))': "30 digits for sympy's N",
    'nuclei/chart_shake.py: NAMED: dict[str, tuple[int, int]] = {"helium-4": (2, 2), "carbon-12": (6, 6), "oxygen-16": (8, 8), "iron-56": (26, 30),': "iron-56's 30 neutrons",
    'nuclei/chart_shake.py: REGIONS: dict[str, tuple[int, int]] = {"A < 56": (0, 56), "56 <= A < 120": (56, 120), "A >= 120": (120, 10 ** 6)}': 'mass number 120: a region boundary of the chart',
    'unskew.py: holon = {round(abs(float(sp.N(x.value, 30))), 12) for kk in ("holon", "holons") for x in read.get((cp.row, kk), [])': "30 digits for sympy's N",
    'unskew.py: return (n.kind, None if n.value is None else round(float(sp.N(n.value, 30)), 12), n.text if n.value is None else "")': "30 digits for sympy's N",
    'unskew.py: return frozenset(round(abs(float(sp.N(v, 30))), 12) for v in vals)': "30 digits for sympy's N",
    'unskew.py: val = round(abs(float(sp.N(x.value, 30))), 12)': "30 digits for sympy's N",
    'thermo/information.py: for _ in range(120):': "120 halvings of a bisection",
}


def test_the_letters_and_their_relations() -> None:
    """ℵ = 1, ℷ = ℸ/3 = 10, ℸ = 30, ℶ = 4ℸ = 120; the machine's DAY, YEAR, HOUR are the letters, and the unit labels
    carry the letters' tick counts."""
    from physics import labels
    from physics.machine import tick
    assert (A.ALEPH, A.GIMEL, A.DALETH, A.BETH) == (1, 10, 30, 120)
    assert A.GIMEL * 3 == A.DALETH and 4 * A.DALETH == A.BETH
    assert tick.DAY is A.DALETH and tick.YEAR is A.BETH and tick.HOUR is A.GIMEL
    assert {u.hebrew: u.ticks for u in labels.UNITS} == A.LETTERS


def test_the_old_aliases_are_gone() -> None:
    """BODY and THIRD were second names of the year and the hour; one name each is left."""
    from physics.machine import tick
    assert not hasattr(tick, "BODY") and not hasattr(tick, "THIRD")


def test_the_shares_of_a_chronon() -> None:
    """alpha = E_o/B, omega = E_e/B; u = omega - alpha, N = alpha/omega, 4 alpha omega = 1 - u^2 = N psi^2,
    psi = 2 omega; at the sides (10, 5) alpha omega = 2/9; projection reads the same functions."""
    from physics.modem import projection as P
    al, om = A.shares(10, 5)
    assert (al, om) == (Fraction(1, 3), Fraction(2, 3)) and al * om == Fraction(2, 9)
    u = A.u_from_shares(al, om)
    assert u == Fraction(1, 3) and A.alpha_omega_from_u(u) == (al, om)
    assert A.clock(u) == al / om and A.psi(u) == 2 * om and A.ruler(u) == (2 * om) ** 2
    assert A.interval(u) == 4 * al * om == 1 - u * u
    assert A.inv_T(al, om) == math.log(al / om) == -math.log(2)
    assert (P.u_from_shares, P.clock, P.ruler, P.interval) == (A.u_from_shares, A.clock, A.ruler, A.interval)


def test_the_laws_with_the_ticks_are_one_module() -> None:
    """The old homes call into modem.tick_laws and give the same numbers."""
    from physics.modem import projection as P, tick_laws as T, windows
    from physics.nuclei import few_body
    from physics.spacetime import cosmos
    assert windows.energy_gev(A.GIMEL, 1.0) == T.window_energy(A.GIMEL, 1.0) == 3.0
    assert few_body.walk_scale(1.0) == T.walk_scale(1.0)
    assert P.fine_structure(Fraction(-1, 4)) == T.fine_structure(Fraction(-1, 4)) == Fraction(1, 128)
    assert T.fine_structure(Fraction(0)) == Fraction(1, A.BETH)
    assert P.weak_coupling() == T.weak_coupling() == Fraction(1, A.DALETH)
    assert P.strong_coupling() == T.strong_coupling() == Fraction(1, A.GIMEL)
    assert P.body() == T.year() == A.BETH
    assert P.gravitational_coupling(Fraction(-1, 4)) == T.gravitational_coupling(Fraction(-1, 4)) == Fraction(1, 2 ** 127)
    assert cosmos.count(Fraction(1, 2)) == T.universe_count(Fraction(1, 2)) == 16 * A.BETH * 4


def bare_days_and_years() -> list[str]:
    """file and line text (not its number, so edits elsewhere keep the key) of every integer literal 30 or 120 in the package outside the tests, the sheet, config and the
    alphabet."""
    root = os.path.dirname(os.path.abspath(A.__file__))
    skip = {os.path.join(root, f) for f in ("cheatsheet.py", "config.py", "alphabet.py")}
    out = []
    for d, dns, fs in os.walk(root):
        dns[:] = [x for x in dns if x not in ("tests", "__pycache__")]
        for f in sorted(fs):
            p = os.path.join(d, f)
            if not f.endswith(".py") or p in skip:
                continue
            for n in ast.walk(ast.parse(open(p).read())):
                if isinstance(n, ast.Constant) and type(n.value) is int and n.value in (30, 120):
                    line = open(p).read().split("\n")[n.lineno - 1].strip()
                    out.append(f"{os.path.relpath(p, root)}: {line}")
    return sorted(set(out))


def test_no_bare_day_or_year() -> None:
    """A 30 or 120 in the package is written ℸ or ℶ by name (physics.alphabet, machine.tick); what remains is a
    number of another meaning, listed in ALLOWED with its reason."""
    found = bare_days_and_years()
    assert set(found) <= set(ALLOWED), sorted(set(found) - set(ALLOWED))
    assert set(ALLOWED) <= set(found), sorted(set(ALLOWED) - set(found))


def main() -> int:
    for t in (test_the_letters_and_their_relations, test_the_old_aliases_are_gone, test_the_shares_of_a_chronon,
              test_the_laws_with_the_ticks_are_one_module, test_no_bare_day_or_year):
        t()
        print(f"ok {t.__name__}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
