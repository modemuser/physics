"""The alphabet (physics.math.alphabet, 14 Dec): the four durations live in one place, and the package writes them by name."""
from __future__ import annotations

import ast
import math
import os
import sys
from fractions import Fraction

from physics.math import alphabet as A
from physics.modem.projection.reading_point import reading_point

SLOW: list[str] = []

# file:line of an integer literal 30 or 120 in the package that is not the day or the year, each with its reason; since
# 15 Dec (physics.math.counts) such a line carries its reason in a '# number: <reason>' marker instead (tests/test_numbers.py,
# test_module_code_types_no_named_count), so the list is empty and only shrinks
ALLOWED: dict[str, str] = {}


def test_the_letters_and_their_relations() -> None:
    """ℵ = 1, ℷ = ℸ/3 = 10, ℸ = 30, ℶ = 4ℸ = 120; the machine's DAY, YEAR, HOUR are the letters, and the unit labels
    carry the letters' tick counts."""
    from physics.observer import dictionary
    from physics.machine import tick
    from physics.math import counts
    assert (A.ALEPH, A.GIMEL, A.DALETH, A.BETH) == (1, 10, 30, 120)
    assert A.GIMEL * 3 == A.DALETH and 4 * A.DALETH == A.BETH
    assert tick.DAY is A.DALETH and counts.YEAR is A.BETH and counts.HOUR is A.GIMEL
    assert {u.hebrew: u.ticks for u in dictionary.UNITS} == A.LETTERS


def test_the_old_aliases_are_gone() -> None:
    """BODY and THIRD were second names of the year and the hour; one name each is left."""
    from physics.machine import tick
    assert not hasattr(tick, "BODY") and not hasattr(tick, "THIRD")


def test_alpha_and_omega_are_the_tick_shares() -> None:
    """The owner's rule (15 Dec, CRY-NEW-433): alpha and omega are the TICK shares only. On every one of the 240 roots,
    of its day's E empty ticks and Q ticks with a bit (modem.demodulation.two_pairs.ticks), the alphabet's alpha = E/(E+Q),
    omega = Q/(E+Q); its side shares, of the squared bits E_e, E_o on even and odd ticks (modem.demodulation.two_pairs.sides),
    are sigma_e = E_e/B, sigma_o = E_o/B, B = E_e + E_o, under their own names; side_shares_from_u inverts the side u."""
    from physics.math.e8 import ROOTS
    from physics.modem.demodulation import two_pairs as TP
    assert not hasattr(A, "shares")                    # the old name that held the side shares under alpha, omega
    for r in ROOTS:
        E, Q = TP.ticks(r)
        assert (A.alpha(E, Q), A.omega(E, Q)) == A.tick_shares(E, Q) == (Fraction(E, E + Q), Fraction(Q, E + Q))
        assert A.tick_shares(E, Q) == TP.tick_shares(r)
        Ee, Eo = TP.sides(r)
        B = Ee + Eo
        assert (A.sigma_e(Ee, Eo), A.sigma_o(Ee, Eo)) == A.side_shares(Ee, Eo) == (Fraction(Ee, B), Fraction(Eo, B))
        assert A.side_shares(Ee, Eo) == TP.side_shares(r)
        assert A.side_shares_from_u(TP.side_u(r)) == A.side_shares(Ee, Eo)
        assert A.alpha_omega_from_u(TP.tick_u(r)) == A.tick_shares(E, Q)


def test_the_shares_of_a_chronon() -> None:
    """The shares' formulas, for any two shares of one whole (alpha, omega slots): u = omega - alpha,
    N = alpha/omega, 4 alpha omega = 1 - u^2 = N psi^2, psi = 2 omega. Read on the sides (10, 5) in the slots
    (sigma_o, sigma_e): sigma_e sigma_o = 2/9, u_s = 1/3; projection reads the same functions."""
    from physics.modem import projection as P
    se, so = A.side_shares(10, 5)
    assert (so, se) == (Fraction(1, 3), Fraction(2, 3)) and so * se == Fraction(2, 9)
    u = A.u_from_shares(so, se)
    assert u == Fraction(1, 3) and A.side_shares_from_u(u) == (se, so) and A.alpha_omega_from_u(u) == (so, se)
    assert A.clock(u) == so / se and A.psi(u) == 2 * se and A.ruler(u) == (2 * se) ** 2
    assert A.interval(u) == 4 * so * se == 1 - u * u
    assert A.inv_T(so, se) == math.log(so / se) == -math.log(2)
    assert (P.u_from_shares, P.clock, P.ruler, P.interval) == (A.u_from_shares, A.clock, A.ruler, A.interval)


def test_the_laws_with_the_ticks_are_one_module() -> None:
    """The old homes call into modem.modulation.tick_laws and give the same numbers."""
    from physics.modem import projection as P
    from physics.modem.modulation import tick_laws as T, windows
    from physics.observer.nuclei import few_body
    from physics.observer import cosmos
    assert windows.energy_gev(A.GIMEL, 1.0) == T.window_energy(A.GIMEL, 1.0) == 3.0
    assert few_body.walk_scale(1.0) == T.walk_scale(1.0)
    assert P.fine_structure(reading_point()) == T.fine_structure(reading_point()) == Fraction(1, 128)
    assert T.fine_structure(Fraction(0)) == Fraction(1, A.BETH)
    assert P.weak_coupling() == T.weak_coupling() == Fraction(1, A.DALETH)
    assert P.strong_coupling() == T.strong_coupling() == Fraction(1, A.GIMEL)
    assert P.body() == T.year() == A.BETH
    assert P.gravitational_coupling(reading_point()) == T.gravitational_coupling(reading_point()) == Fraction(1, 2 ** 127)
    assert cosmos.count(Fraction(1, 2)) == T.universe_count(Fraction(1, 2)) == 16 * A.BETH * 4


def bare_days_and_years() -> list[str]:
    """file and line text (not its number, so edits elsewhere keep the key) of every integer literal 30 or 120 in the package outside the tests, the sheet, config and the
    alphabet."""
    root = os.path.dirname(os.path.dirname(os.path.abspath(A.__file__)))
    skip = {os.path.join(root, f) for f in ("observer/sheets/cheatsheet.py", "config.py", "math/alphabet.py")}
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
                    if "# number:" in line and line.split("# number:", 1)[1].strip():
                        continue                                    # a 30 or 120 of another meaning, said on its line
                    out.append(f"{os.path.relpath(p, root)}: {line}")
    return sorted(set(out))


def test_no_bare_day_or_year() -> None:
    """A 30 or 120 in the package is written ℸ or ℶ by name (physics.math.counts, physics.math.alphabet); what remains is a
    number of another meaning, with its reason in a '# number:' marker on its line (or listed in ALLOWED)."""
    found = bare_days_and_years()
    assert set(found) <= set(ALLOWED), sorted(set(found) - set(ALLOWED))
    assert set(ALLOWED) <= set(found), sorted(set(ALLOWED) - set(found))


def main() -> int:
    for t in (test_the_letters_and_their_relations, test_the_old_aliases_are_gone, test_alpha_and_omega_are_the_tick_shares,
              test_the_shares_of_a_chronon,
              test_the_laws_with_the_ticks_are_one_module, test_no_bare_day_or_year):
        t()
        print(f"ok {t.__name__}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
