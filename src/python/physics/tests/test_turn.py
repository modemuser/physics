"""The full turn is one shared object (the owner, 15 Dec; run 2596).

The 2 pi is one object, the full turn, read from config Setting "turn" by one accessor (physics.alphabet.turn), with i
the quarter turn (physics.alphabet.quarter_turn):

    e^(i turn) = 1,     i = e^(i turn/4),     i^2 = -1,     four quarter turns are the turn.

The counted day: thirty ticks return all 240 roots, signs included, S^DAY = 1. The modem reads the tick's power
continuously, each tick an angle turn/DAY:

    S^u = sum_j P_j e^(i turn j u/DAY),   P_j = (1/DAY) sum_s e^(-i turn j s/DAY) S^s,

so at u = DAY it is the counted day, e^(i turn j) = 1 on every j. Only the full turn is counted: the tick's half day
S^15 is not -1 (it negates 2 of the 240 roots), while E8's Coxeter element c = s_1 ... s_8 has c^15 = -1, Euler's half
turn. A recorded fact, not a defect.

The guard: no bare 2 pi in the package (2 * math.pi, 2j * np.pi, math.tau, 2 * pi after `from math import pi`, ...);
every one reads the accessor. config.py holds the given's own value and is the one place not scanned.

The cascade: under config.override(turn=other) every law that carries a full turn moves with it, as 1/turn or as turn;
a law that does not keeps a private turn, and the test names it.
"""
from __future__ import annotations

import ast
import cmath
import math
import os
import sys
import time
import traceback
from fractions import Fraction
from typing import Callable

import numpy as np

from physics import alphabet as A
from physics import config

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))          # the package, physics/
NOT_SCANNED = {os.path.join(ROOT, "config.py")}                              # the given's own value


# ---------------------------------------------------------------- Euler and the quarter turn

def test_euler_and_the_quarter_turn() -> None:
    """e^(i turn) = 1; i = e^(i turn/4), i^2 = -1; four quarter turns are one turn; turn = 2 pi exactly at the given."""
    T = A.turn()
    assert T == config.get("turn")
    assert abs(cmath.exp(1j * T) - 1) < 1e-15
    i = A.quarter_turn()
    assert abs(i - 1j) < 1e-15 and abs(i * i + 1) < 1e-15 and abs(i ** 4 - 1) < 1e-15
    assert abs(cmath.phase(i) * 4 - T) < 1e-15
    import sympy as sp
    assert A.turn_exact() == 2 * sp.pi


def test_the_turn_is_read_at_call_time() -> None:
    """The accessor captures nothing at import: an override is seen at once, and the quarter turn follows it."""
    T0 = A.turn()
    with config.override(turn=T0 * 3 / 2):
        assert A.turn() == T0 * 3 / 2
        assert abs(cmath.phase(A.quarter_turn()) - T0 * 3 / 8) < 1e-15
    assert A.turn() == T0


# ---------------------------------------------------------------- the counted day

def test_the_counted_day_returns_every_root() -> None:
    """W^DAY is the identity on all 240 roots, and no fewer ticks return them all: the day is counted."""
    from physics import e8
    from physics.machine import tick
    W = tick.tick_matrix()
    R = np.array(e8.ROOTS, dtype=np.int64).T
    assert (np.linalg.matrix_power(W, tick.DAY) @ R == R).all()
    assert tick.tick_order() == tick.DAY
    assert all(not (np.linalg.matrix_power(W, n) @ R == R).all() for n in range(1, tick.DAY))


def test_the_counted_day_signs_included() -> None:
    """The lifted tick S on the 240 root vectors, signs included: S^DAY = 1."""
    from physics.machine.tick import DAY
    from physics.particles import feynman
    S = feynman.signed_tick(DAY)
    assert (np.linalg.matrix_power(S, DAY) == np.eye(len(S), dtype=np.int64)).all()


def test_the_modems_continuous_power() -> None:
    """S^u = sum_j P_j e^(i turn j u/DAY): u = 0 is 1, u = 1 is S, u = DAY is 1 (the counted day read as
    e^(i turn) = 1); each projector P_j carries the angle turn j/DAY a tick, S P_j = e^(i turn j/DAY) P_j."""
    from physics.machine.tick import DAY
    from physics.particles import anomalous_moment as AM, feynman
    S = feynman.signed_tick(DAY).astype(complex)
    one = np.eye(len(S))
    assert np.abs(AM.continuous_power(0) - one).max() < 1e-12
    assert np.abs(AM.continuous_power(1) - S).max() < 1e-12
    assert np.abs(AM.continuous_power(DAY) - one).max() < 1e-12
    T = A.turn()
    P = AM.tick_projectors()
    assert np.abs(sum(P) - one).max() < 1e-12
    for j, Pj in enumerate(P):
        assert np.abs(S @ Pj - cmath.exp(1j * T * j / DAY) * Pj).max() < 1e-12, j


def test_only_the_full_turn_is_counted() -> None:
    """The tick's half day W^15 is not -1: it negates exactly 2 of the 240 roots. E8's Coxeter element
    c = s_1 ... s_8 has c^15 = -1 (Euler's half turn). Recorded, not a defect: the day counts the full turn only."""
    from physics import e8
    from physics.machine import tick
    half = tick.DAY // 2
    W = tick.tick_matrix()
    R = np.array(e8.ROOTS, dtype=np.int64).T
    Wh = np.linalg.matrix_power(W, half)
    eye = np.eye(len(W), dtype=np.int64)
    assert not (Wh == -eye).all()
    assert int(((Wh @ R) == -R).all(axis=0).sum()) == 2
    c = e8.word(range(1, len(e8.THETA) + 1))
    assert (np.linalg.matrix_power(c, half) == -eye).all()


# ---------------------------------------------------------------- the guard

def _is_pi(n: ast.AST) -> bool:
    return (isinstance(n, ast.Attribute) and n.attr == "pi") or (isinstance(n, ast.Name) and n.id == "pi")


def _is_two(n: ast.AST) -> bool:
    if isinstance(n, ast.UnaryOp) and isinstance(n.op, (ast.USub, ast.UAdd)):
        n = n.operand
    return (isinstance(n, ast.Constant) and not isinstance(n.value, bool)
            and isinstance(n.value, (int, float, complex)) and n.value in (2, 2j))


def _factors(n: ast.AST) -> list[ast.AST]:
    """The factors of a product, through unary signs and the numerators of divisions."""
    if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Mult):
        return _factors(n.left) + _factors(n.right)
    if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Div):
        return _factors(n.left)
    if isinstance(n, ast.UnaryOp) and isinstance(n.op, (ast.USub, ast.UAdd)):
        return _factors(n.operand)
    return [n]


MODULE_NAMES = {"math", "cmath", "np", "numpy", "sp", "sympy", "mpmath", "mp", "scipy", "torch"}


def bare_turns() -> list[str]:
    """file:line text of every bare full turn in the package outside the tests and config: a product with a 2 (or 2j)
    and a pi in its factors, pi + pi, math.tau and its kin, tau imported from math, a typed 6.283..."""
    out = []
    for d, dns, fs in os.walk(ROOT):
        dns[:] = [x for x in dns if x not in ("tests", "__pycache__")]
        for f in sorted(fs):
            p = os.path.join(d, f)
            if not f.endswith(".py") or p in NOT_SCANNED:
                continue
            src = open(p).read()
            lines = src.split("\n")
            for n in ast.walk(ast.parse(src)):
                hit = False
                if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Mult):
                    fs_ = _factors(n)
                    hit = any(_is_pi(x) for x in fs_) and any(_is_two(x) for x in fs_)
                elif isinstance(n, ast.BinOp) and isinstance(n.op, ast.Add):
                    hit = _is_pi(n.left) and _is_pi(n.right)
                elif isinstance(n, ast.Attribute):
                    hit = n.attr == "tau" and isinstance(n.value, ast.Name) and n.value.id in MODULE_NAMES
                elif isinstance(n, ast.ImportFrom):
                    hit = n.module in ("math", "cmath", "numpy") and any(a.name == "tau" for a in n.names)
                elif isinstance(n, ast.Constant) and isinstance(n.value, float):
                    hit = abs(n.value - 2 * math.pi) < 1e-3
                if hit:
                    out.append(f"{os.path.relpath(p, ROOT)}:{n.lineno}: {lines[n.lineno - 1].strip()}")
    return sorted(set(out))


def test_the_guard_sees_every_spelling() -> None:
    """The scanner's own check: each spelling of a full turn is caught, a half or a quarter turn is not."""
    caught = ["2 * math.pi", "2*np.pi", "2.0 * math.pi * k / L", "math.pi * 2", "np.pi*2", "2j * np.pi * k",
              "-2j * math.pi * k / 3", "1j * 2 * np.pi", "x * 2 * pi", "2 * (k * math.pi / L)", "math.tau",
              "np.pi + np.pi", "2 * sp.pi", "6.283185307179586"]
    missed = ["math.pi / 2", "math.pi", "4 * math.pi", "2 * x", "tau * 2"]

    def hits(expr: str) -> bool:
        for n in ast.walk(ast.parse(expr)):
            if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Mult):
                f = _factors(n)
                if any(_is_pi(x) for x in f) and any(_is_two(x) for x in f):
                    return True
            if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Add) and _is_pi(n.left) and _is_pi(n.right):
                return True
            if isinstance(n, ast.Attribute) and n.attr == "tau" and isinstance(n.value, ast.Name) and n.value.id in MODULE_NAMES:
                return True
            if isinstance(n, ast.Constant) and isinstance(n.value, float) and abs(n.value - 2 * math.pi) < 1e-3:
                return True
        return False
    assert all(hits(e) for e in caught), [e for e in caught if not hits(e)]
    assert not any(hits(e) for e in missed), [e for e in missed if hits(e)]


def test_no_bare_turn_in_the_package() -> None:
    """Every full turn in the package reads physics.alphabet.turn (or turn_exact, quarter_turn): none is typed."""
    found = bare_turns()
    assert found == [], "\n".join(found)


# ---------------------------------------------------------------- the cascade

def _power_laws() -> dict[str, tuple[Callable[[], float], int]]:
    """law -> (its value, the power of the turn it carries): -1 moves as 1/turn, +1 as turn."""
    from physics import si
    from physics.modem import dictionary, screening, unification
    from physics.particles import pmns_guesses as G, pmns_turn, quark_angle
    from physics.spacetime import horizons
    from physics.thermo import information
    M, a, H, E = Fraction(3), 0.5, 2.0, 0.25
    kappa = float(dictionary.surface_gravity(M))

    def from_share(s: float) -> float:                   # the temperature a share 1/(e^(E/T) + 1) carries
        return E / math.log(1 / s - 1)

    def hawking_bit() -> float:
        (row,) = [r for r in information.consistency_table(M_horizon=1.0) if r["id"] == "H-028"]
        return row["eps_value"]

    def pmns_complementarity_turn() -> float:            # theta_12 of the guess + turn/DAY, less theta_12
        c, _ = pmns_turn.complementarity()
        return c - math.asin(math.sqrt(G.angles(pmns_turn.guess_matrix())["s12"]))

    def running(f: Callable[[float], float], at: float, base: float) -> Callable[[], float]:
        return lambda: f(at) - base                    # the running part, b0 ln(mu/mu0)/turn

    m = unification.Meeting(1, 2, Fraction(1, 3), Fraction(1), (Fraction(1),) * 3, (Fraction(1),) * 3)
    return {
        "si.value('hbar') = h/turn": (lambda: si.value("hbar"), -1),
        "horizons.hawking_temperature": (lambda: horizons.hawking_temperature(M), -1),
        "horizons.unruh_temperature": (lambda: horizons.unruh_temperature(a), -1),
        "horizons.gibbons_hawking_temperature": (lambda: horizons.gibbons_hawking_temperature(H), -1),
        "horizons.thermal_share": (lambda: from_share(horizons.thermal_share(E, kappa)), -1),
        "horizons.reader_temperature": (lambda: horizons.reader_temperature(kappa), -1),
        "dictionary.horizon_mode_share": (lambda: from_share(dictionary.horizon_mode_share(E, kappa)), -1),
        "dictionary.temperature": (lambda: float(dictionary.temperature(M)) / math.pi, -1),
        "information.consistency_table H-028 (ln 2 kappa/turn)": (hawking_bit, -1),
        "screening.strong_inverse_coupling (b0 ln/turn)":
            (lambda: screening.strong_inverse_coupling(91.0, 10.0, 0.0, thresholds=(), light=3), -1),
        "quark_angle.inverse_alpha_s (b0 ln/turn)":
            (lambda: quark_angle.inverse_alpha_s(2000.0, (), anchor=(1000.0, 0.0)), -1),
        "unification.mass_at: ln(M/M_Z) = turn t": (lambda: math.log(unification.mass_at(m, 1.0)), +1),
        "pmns_guesses.rotation: the angle turn theta": (lambda: math.acos(G.rotation(0, 1, 0.05, 0.0)[0, 0].real), +1),
        "pmns_guesses.rotation: the phase turn psi": (lambda: -cmath.phase(G.rotation(0, 1, 0.05, 0.05)[0, 1]), +1),
        "pmns_turn.complementarity: the turn's thirtieth": (pmns_complementarity_turn, +1),
    }


def test_the_cascade_every_full_turn_follows_the_one_turn() -> None:
    """Under config.override(turn=other) each law moves as turn^p (p = -1 or +1); Schwinger's read-out
    a_2 = r + (DAY/turn) sum_k y_k e^(i turn k/60) follows the turn in its prefactor and in its roots of unity.
    A law that does not follow keeps a private turn: named."""
    from physics.machine.tick import DAY
    from physics.particles import anomalous_moment as AM
    laws = _power_laws()
    T0 = A.turn()
    other = T0 * 3 / 2
    base = {k: f() for k, (f, _) in laws.items()}
    e = AM.lines()["e"][0]
    r, y = AM.one_loop_modem(e, AM.return_period(e)[0])

    def schwinger(T: float) -> complex:
        return float(r) + DAY / T * sum(float(c) * cmath.exp(1j * T * k / AM.ORDER) for k, c in enumerate(y))
    s0 = AM.one_loop_modem_value(e, AM.return_period(e)[0])
    with config.override(turn=other):
        moved = {k: f() for k, (f, _) in laws.items()}
        s1 = AM.one_loop_modem_value(e, AM.return_period(e)[0])
    private = [k for k, (_, p) in laws.items() if abs(moved[k] / base[k] / (other / T0) ** p - 1) > 1e-12]
    if abs(s0 - schwinger(T0)) > 1e-12 * abs(s0) or abs(s1 - schwinger(other)) > 1e-12 * abs(s1):
        private.append("anomalous_moment.one_loop_modem_value")
    assert private == [], f"a private turn in: {private}"
    assert A.turn() == T0


def main() -> int:
    failed = 0
    for k, t in list(globals().items()):
        if k.startswith("test_") and callable(t):
            t0 = time.time()
            try:
                t()
                print(f"ok {k} ({time.time() - t0:.2f}s)", flush=True)
            except Exception:
                failed += 1
                print("FAIL", k, flush=True)
                traceback.print_exc(limit=3)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
