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
    "atoms/hydrogen.py:757": "k from -30 to 30: the range of powers searched for a base",
    "atoms/hydrogen.py:812": "k from -30 to 30: the range of powers searched for a shared k",
    "atoms/walkers/feynman_kac.py:187": "120 steps: where the walk sum turns from step-by-step to spectral",
    "atoms/walkers/feynman_kac.py:292": "a walk sum of 30 steps, checked against its spectral form",
    "atoms/walkers/feynman_kac.py:300": "the same 30-step sum in Fourier space",
    "atoms/walkers/feynman_kac.py:320": "30 steps: the first of the step counts in the convergence list",
    "atoms/walkers/feynman_kac.py:864": "at least 30 steps before the imaginary-time walk may stop",
    "atoms/walkers/signed.py:739": "120: a random seed of a helium run",
    "e8/lattice.py:57": "the 120 lines: E8's 240 roots up to sign",
    "e8/lattice.py:71": "the 120 lines",
    "e8/lattice.py:78": "the 120 lines",
    "e8/lattice.py:100": "the 120 lines",
    "e8/lattice.py:104": "the 120 lines",
    "e8/series.py:79": "the degrees of E8's invariants, 2 ... 30, listed by value",
    "e8/series.py:322": "30 digits for sympy's nroots",
    "e8/series.py:332": "30 digits for sympy's nroots",
    "light/views.py:164": "30 sites: one of the distances the Coulomb law is evaluated at",
    "modem/modulation.py:34": "the divisors of the day listed by value (DIVISORS_30)",
    "modem/numbers.py:21": "a list of whole numbers to compare with, listed by value",
    "nuclei/census.py:89": "30 closed fours: a count of nucleon quadruples",
    "nuclei/chart.py:255": "iron-56's 30 neutrons",
    "nuclei/nucleus_views.py:123": "iron-56's 30 neutrons",
    "thermo/information.py:178": "120 halvings of a bisection",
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
    """file:line of every integer literal 30 or 120 in the package outside the tests, the sheet, config and the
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
                    out.append(f"{os.path.relpath(p, root)}:{n.lineno}")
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
