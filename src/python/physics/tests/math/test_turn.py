"""The full turn is one shared object (the owner, 15 Dec; run 2596).

The 2 pi is one object, the full turn, read from config Setting "turn" by one accessor (physics.math.alphabet.turn), with i
the quarter turn (physics.math.alphabet.quarter_turn):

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

Since run 2601 the chronon's i, the base e and the golden phi are one object each (alphabet.i, spiral, e, phi): no i, e
or phi is spelled in the package outside the alphabet, the day's roots of unity hold -1 and not i, and the machine side
reads no turn and no e except where STOREY_ALLOWLIST says why.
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

from physics.math import alphabet as A
from physics import config

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))          # the package, physics/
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
    """w^DAY is the identity on all 240 roots, and no fewer ticks return them all: the day is counted."""
    from physics.math import e8
    from physics.machine import tick
    w = tick.tick_matrix()
    R = np.array(e8.ROOTS, dtype=np.int64).T
    assert (np.linalg.matrix_power(w, tick.DAY) @ R == R).all()
    assert tick.tick_order() == tick.DAY
    assert all(not (np.linalg.matrix_power(w, n) @ R == R).all() for n in range(1, tick.DAY))


def test_the_counted_day_signs_included() -> None:
    """The lifted tick S on the 240 root vectors, signs included: S^DAY = 1."""
    from physics.machine.tick import DAY
    from physics.modem.screen import feynman
    S = feynman.signed_tick(DAY)
    assert (np.linalg.matrix_power(S, DAY) == np.eye(len(S), dtype=np.int64)).all()


def test_the_modems_continuous_power() -> None:
    """S^u = sum_j P_j e^(i turn j u/DAY): u = 0 is 1, u = 1 is S, u = DAY is 1 (the counted day read as
    e^(i turn) = 1); each projector P_j carries the angle turn j/DAY a tick, S P_j = e^(i turn j/DAY) P_j."""
    from physics.machine.tick import DAY
    from physics.observer.particles import anomalous_moment as AM
    from physics.modem.screen import feynman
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
    """The tick's half day w^15 is not -1: it negates exactly 2 of the 240 roots. E8's Coxeter element
    c = s_1 ... s_8 has c^15 = -1 (Euler's half turn). Recorded, not a defect: the day counts the full turn only."""
    from physics.math import e8
    from physics.machine import tick
    half = tick.DAY // 2
    w = tick.tick_matrix()
    R = np.array(e8.ROOTS, dtype=np.int64).T
    wh = np.linalg.matrix_power(w, half)
    eye = np.eye(len(w), dtype=np.int64)
    assert not (wh == -eye).all()
    assert int(((wh @ R) == -R).all(axis=0).sum()) == 2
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
    """Every full turn in the package reads physics.math.alphabet.turn (or turn_exact, quarter_turn): none is typed."""
    found = bare_turns()
    assert found == [], "\n".join(found)


# ---------------------------------------------------------------- the guard against any pi (run 2598)
#
# The owner, 15 Dec: "Shouldn't we guard against any pi?" Every pi is a fraction of the one turn: pi the half turn,
# pi/2 the quarter, pi/4 the eighth (the mass angle), 4 pi two turns. So no pi of a library anywhere in the package or
# its tests: not math.pi, np.pi, cmath.pi, sp.pi (or sp.S.Pi), mp.pi, scipy.constants.pi, not `from x import pi`, not a
# typed 3.14159..., and no np.unwrap without period=turn() (its default period is a library's 2 pi). Library functions
# that use pi inside (math.degrees, special functions) are not pi in our text.

PI_NOT_SCANNED = {os.path.join(ROOT, "math/alphabet.py"): "the turn's own accessors",
                  os.path.join(ROOT, "config.py"): "the given's own value",
                  os.path.join(ROOT, "tests", "math/test_turn.py"): "the guard names what it guards"}
PI_LIBRARIES = MODULE_NAMES | {"constants"}
PI_IMPORT_ROOTS = {"math", "cmath", "numpy", "sympy", "mpmath", "scipy", "torch"}
PAPERS_PI_MARK = "# the paper's pi"
# "tests/<path>: <the stripped line>" -> why the test keeps the paper's pi: an outside formula compared as written.
PAPERS_PI: dict[str, str] = {
    "tests/modem/demodulation/test_meeting_weights.py: want = 9 * math.pi / (4 * (math.pi ** 2 - 9)) / alpha     # the paper's pi":
        "Pirenne (1946), Ore and Powell (1949): the positronium rate ratio at leading order, 9 pi / (4 (pi^2 - 9)) alpha^-1, as published",
    "tests/modem/demodulation/test_meeting_headings.py: want = 9 * math.pi / (4 * (math.pi ** 2 - 9)) / _alpha_codata()     # the paper's pi":
        "Pirenne (1946), Ore and Powell (1949): the positronium rate ratio at leading order, 9 pi / (4 (pi^2 - 9)) alpha^-1, as published",
    "tests/modem/demodulation/test_meeting_headings.py: return H.lights_at_rest(3, K_NET) / (4 * math.pi ** 2 * K_NET ** 2)     # the paper's pi":
        "the textbook's invariant three-body volume for massless bodies, R_3 = pi^2 M^2 / 8, compared with the net's count",
    "tests/established/test_est_thermodynamics.py: s_si = kb * 4 * math.pi * r_s ** 2 * c ** 3 / (4 * g * hbar)     # the paper's pi":
        "Bekenstein and Hawking (1973/75): S = k_B A c^3/(4 G hbar) with A = 4 pi r_s^2, the SI's area as published",
    "tests/established/test_est_thermodynamics.py: assert _rel(bits.kelvin(bits.hawking_energy_per_bit(m)), hbar * c ** 3 / (8 * math.pi * g * m * kb)) < 1e-12     # the paper's pi":
        "Hawking (1974): T_H = hbar c^3/(8 pi G M k_B) as published, compared with the package's energy per bit",
    "tests/laws/test_established.py: assert abs(net.trapping_infinite(60) - (0.5 + 3 / math.pi ** 2 - 2 / math.pi)) < 1e-4     # the paper's pi":
        'Inui, Konishi, Konno (2004): the trapping limit 1/2 + 3/pi^2 - 2/pi as published; the package integrates the zone',
    "tests/laws/test_established.py: want = [1, 2 * c(math.pi / 5), 2 * c(math.pi / 30), 4 * c(math.pi / 5) * c(7 * math.pi / 30), 4 * c(math.pi / 5) * c(2 * math.pi / 15),     # the paper's pi":
        "Zamolodchikov (1989): the E8 masses as published cosines of pi/5, pi/30; the package's eigenvector carries no turn",
    "tests/laws/test_established.py: 4 * c(math.pi / 5) * c(math.pi / 30), 8 * c(math.pi / 5) ** 2 * c(7 * math.pi / 30), 8 * c(math.pi / 5) ** 2 * c(2 * math.pi / 15)]     # the paper's pi":
        "Zamolodchikov (1989): the E8 masses as published cosines of pi/5, pi/30; the package's eigenvector carries no turn",
    "tests/laws/test_views_of_the_basics.py: assert math.isclose(HBAR * 2 * math.pi, H, rel_tol=1e-8)     # the paper's pi":
        "CODATA: hbar 2 pi = h, the measured chronons' pi",
    'tests/laws/test_views_of_the_basics.py: assert within_uncertainty(E_CH ** 2 / (4 * math.pi * EPS0 * HBAR * C), "fine-structure constant", k=5)     # the paper\'s pi':
        'CODATA: alpha = e^2/(4 pi eps0 hbar c) from measured e, eps0, hbar, c',
    "tests/laws/test_views_of_the_basics.py: lB = E_CH ** 2 / (4 * math.pi * EPS0 * KB * T)     # the paper's pi":
        'CODATA: the Bjerrum length e^2/(4 pi eps0 kT) from measured constants',
    "tests/laws/test_views_of_the_basics.py: assert close(E_CH ** 2 / (4 * math.pi * EPS0 * r * r), ALPHA_EM * HBAR * C / (r * r), 1e-8)     # the paper's pi":
        "CODATA: Coulomb's e^2/(4 pi eps0 r^2) against measured alpha",
    'tests/laws/test_views_of_the_basics.py: assert abs(math.pi * ALPHA_EM / cv("weak mixing angle") / (math.sqrt(2) * mW ** 2) / GF - 1) < 0.05     # the paper\'s pi':
        'PDG and CODATA: m_W^2 = pi alpha/(sqrt2 G_F sin^2 theta_W) from measured values',
    'tests/laws/test_views_of_the_basics.py: assert close(2 * math.pi ** 5 * KB ** 4 / (15 * H ** 3 * C ** 2), cv("Stefan-Boltzmann constant"), 1e-8)     # the paper\'s pi':
        'CODATA: Stefan-Boltzmann sigma = 2 pi^5 k^4/(15 h^3 c^2) from measured k, h, c',
    "tests/modem/translation/test_action.py: assert math.isclose(h / hbar, 2 * math.pi, rel_tol=1e-9)     # the paper's pi":
        "CODATA: h/hbar = 2 pi, the measured chronons' pi",
    "tests/observer/particles/test_anomalous_moment.py: return (Fraction(197, 144) + math.pi ** 2 / 12 - math.pi ** 2 / 2 * math.log(2) + 0.75 * zeta3) / math.pi ** 2  # the paper's pi":
        'Petermann, Sommerfield (1957): the two-loop closed form as published',
    "tests/observer/sheets/test_rotation_sheet.py: assert math.isclose(e / q.size, math.sqrt(4 * math.pi * alpha), rel_tol=1e-9)     # the paper's pi":
        'CODATA: e = sqrt(4 pi alpha) Planck charges from measured e, alpha',
    "tests/observer/sheets/test_rotation_sheet.py: assert math.isclose(q.value, math.sqrt(4 * math.pi * alpha), rel_tol=1e-9)     # the paper's pi":
        'CODATA: e = sqrt(4 pi alpha) Planck charges from measured e, alpha',
    "tests/observer/test_si.py: assert abs(e ** 2 / (4 * math.pi * eps0 * hbar * c) - a) < 3 * da     # the paper's pi":
        'CODATA: alpha = e^2/(4 pi eps0 hbar c) from measured e, eps0, hbar, c',
    "tests/observer/spacetime/test_relativity_bounds.py: k = 2 * math.pi / PB.value(\"nagel_laser_wavelength\") * ell     # the paper's pi":
        "Nagel et al. (2015): the laser's wave number 2 pi/lambda from its measured wavelength, the measured chronons' pi",
}


def _chain_root(n: ast.AST) -> str | None:
    while isinstance(n, ast.Attribute):
        n = n.value
    return n.id if isinstance(n, ast.Name) else None


def pi_spelling(n: ast.AST) -> str | None:
    """The spelling of a library pi at this node, or None."""
    if isinstance(n, ast.Attribute) and n.attr in ("pi", "Pi") and _chain_root(n.value) in PI_LIBRARIES:
        return "attribute"
    if (isinstance(n, ast.ImportFrom) and n.module and n.module.split(".")[0] in PI_IMPORT_ROOTS
            and any(a.name in ("pi", "Pi") for a in n.names)):
        return "import"
    if isinstance(n, ast.Constant) and isinstance(n.value, float) and abs(n.value - math.pi) < 1e-3:
        return "literal"
    if (isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute) and n.func.attr == "unwrap"
            and _chain_root(n.func.value) in PI_LIBRARIES and not any(k.arg == "period" for k in n.keywords)):
        return "unwrap"
    return None


def library_pis() -> tuple[list[str], list[str]]:
    """(the package's hits, the tests' hits) as 'path:line: text'; a test's line keeps its text for the allowlist."""
    pkg, tst = [], []
    for d, dns, fs in os.walk(ROOT):
        dns[:] = [x for x in dns if x != "__pycache__"]
        for f in sorted(fs):
            p = os.path.join(d, f)
            if not f.endswith(".py") or p in PI_NOT_SCANNED:
                continue
            src = open(p).read()
            lines = src.split("\n")
            rel = os.path.relpath(p, ROOT)
            for n in ast.walk(ast.parse(src)):
                if pi_spelling(n):
                    (tst if rel.startswith("tests" + os.sep) else pkg).append(f"{rel}:{n.lineno}: {lines[n.lineno - 1].strip()}")
    return sorted(set(pkg)), sorted(set(tst))


def test_the_pi_guard_sees_every_spelling() -> None:
    """The scanner's own check: every spelling of a library pi is caught; the turn's fractions, a pi that is a local
    name or an attribute of our own objects, a library function and np.unwrap with the turn's period are not."""
    caught = ["math.pi", "np.pi / 2", "numpy.pi", "cmath.pi", "sp.pi", "sympy.pi", "sp.S.Pi", "mp.pi", "mpmath.mp.pi",
              "scipy.constants.pi", "constants.pi", "x * math.pi ** 3", "from math import pi",
              "from numpy import pi as PI", "from scipy.constants import pi", "from mpmath import pi",
              "from sympy import pi, sqrt", "3.14159", "3.141592653589793", "np.unwrap(x)", "numpy.unwrap(x, axis=0)"]
    missed = ["turn() / 2", "A.half_turn()", "A.turn_exact() / 2", "self.pi", "pts.pi", "pi = pts[i]",
              "math.degrees(x)", "np.unwrap(x, period=A.turn())", "3.0", "0.25", "from physics.math.alphabet import turn"]

    def hits(src: str) -> bool:
        return any(pi_spelling(n) for n in ast.walk(ast.parse(src)))
    assert all(hits(e) for e in caught), [e for e in caught if not hits(e)]
    assert not any(hits(e) for e in missed), [e for e in missed if hits(e)]


def test_no_pi_in_the_package() -> None:
    """Every pi of the package is a fraction of the one turn (alphabet.turn, half_turn, turn_exact): none is a
    library's."""
    pkg, _ = library_pis()
    assert pkg == [], "\n".join(pkg)


def test_every_pi_in_the_tests_is_a_papers() -> None:
    """A test keeps a library pi only where it compares with an outside formula as written in a paper: its line carries
    the mark and stands in PAPERS_PI with its reason; no entry is stale."""
    _, tst = library_pis()
    keys = {h.split(":", 1)[0] + ": " + h.split(": ", 1)[1] for h in tst}
    unmarked = [h for h in tst if PAPERS_PI_MARK not in h]
    unlisted = sorted(k for k in keys if k not in PAPERS_PI)
    stale = sorted(k for k in PAPERS_PI if k not in keys)
    assert unmarked == [] and unlisted == [] and stale == [], "\n".join(
        ["unmarked:"] + unmarked + ["not in PAPERS_PI:"] + unlisted + ["stale:"] + stale)
    assert all(r.strip() for r in PAPERS_PI.values())


def test_each_fraction_of_the_turn_is_exact() -> None:
    """The refactor is exact: at the given each fraction of the turn the package uses is the library's pi times the
    same fraction to the last bit (turn = 2 pi exactly, and halving is exact in floating point)."""
    T, h = A.turn(), A.half_turn()
    assert h == math.pi and T / 2 == math.pi
    for k in (2, 3, 4, 6, 8, 12):
        assert T / k == 2 * math.pi / k and T / (2 * k) == math.pi / k, k
        assert h / k == math.pi / k, k
    for k in (2, 3, 4, 8, 16):
        assert k * T == 2 * k * math.pi and k * h == k * math.pi, k
    for p in (2, 3, 4, 5):
        assert h ** p == math.pi ** p, p
    import sympy as sp
    assert A.turn_exact() / 2 == sp.pi and A.half_turn_exact() == sp.pi
    assert A.turn_atoms() == {sp.pi}


# ---------------------------------------------------------------- the cascade

def _power_laws() -> dict[str, tuple[Callable[[], float], int]]:
    """law -> (its value, the power of the turn it carries): -1 moves as 1/turn, +1 as turn."""
    from physics.observer import si
    from physics.modem import translation
    from physics.modem.translation import screening, unification
    from physics.observer.particles import pmns_guesses as G, pmns_turn, quark_angle
    from physics.observer.spacetime import horizons
    from physics.observer.matter.thermo import information
    M, a, H, E = Fraction(3), 0.5, 2.0, 0.25
    kappa = float(translation.surface_gravity(M))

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
        "translation.horizon_mode_share": (lambda: from_share(translation.horizon_mode_share(E, kappa)), -1),
        "translation.temperature": (lambda: float(translation.temperature(M)) / A.half_turn(), -1),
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
    from physics.observer.particles import anomalous_moment as AM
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


def _fraction_laws() -> dict[str, tuple[Callable[[], float], int]]:
    """law -> (its value, the power of the turn it carries) for the laws whose pi is a half, a quarter or an eighth of
    the turn (run 2598), and for one law in which the turns cancel (power 0)."""
    import cmath as cm
    from physics.observer import pipeline
    from physics.math import units
    from physics.observer.atoms import on_the_net
    from physics.modem.demodulation import numbers
    from physics.modem import projection
    from physics.modem.translation import screening
    from physics.observer.nuclei import day_split
    from physics.observer.particles import pmns_guesses as G
    from physics.observer.spacetime import gravity, horizons, net
    from physics.observer.matter.thermo import modem_information as MI
    m = 0.4

    def green_at_origin() -> float:
        return float(gravity.net_green_box(8)[net.box(8).origin])
    return {
        "config mass_angle = turn/8": (lambda: config.get("mass_angle"), +1),
        "config g = turn/8": (lambda: config.get("g"), +1),
        "config electric_coupling = turn/8": (lambda: config.get("electric_coupling"), +1),
        "pipeline.Viewpoint().angle_b = turn/16": (lambda: pipeline.Viewpoint().angle_b, +1),
        "projection.lam_from_theta(0) = turn/8": (lambda: projection.lam_from_theta(0.0), +1),
        "gravity.net_green_box: (1 - P) G = (turn/4) delta": (green_at_origin, +1),
        "gravity.walk_turn_back_clock: the band edge m (1 + 1/N) = turn/2":
            (lambda: m * (1 + 1 / gravity.walk_turn_back_clock(m)), +1),
        "pmns_guesses.pdg_matrix: delta in half turns": (lambda: -cm.phase(G.pdg_matrix(0.3, 0.5, 0.02, 0.3)[0, 2]), +1),
        "screening.pair_screening: alpha/(3 pi)": (lambda: screening.pair_screening(1e4, 1.0, 1.0, 0.01), -1),
        "units.parsec_m: (648000/pi) au": (units.parsec_m, -1),
        "numbers.proton_electron_ratio: 6 pi^5": (numbers.proton_electron_ratio, +5),
        "day_split.watson_fcc: pi^-4": (day_split.watson_fcc, -4),
        "on_the_net.watson_g0: pi^-3": (on_the_net.watson_g0, -3),
        "horizons.area_coefficient: eta = 1/4 at any turn": (lambda: horizons.area_coefficient(Fraction(1)), 0),
        "modem_information.hole_nats: 4 pi N^2 alpha_G": (lambda: MI.hole_nats(1e3), +1),
    }


def test_the_cascade_half_quarter_and_eighth_turns_follow_the_one_turn() -> None:
    """Under config.override(turn=other) each law whose pi is a fraction of the turn moves as turn^p: the mass angle and
    the couplings given in config as an eighth of the turn move with it (kind unchanged); the half turns of the QED
    running, the band edge, the PMNS phase, the parsec, the Watson integrals and 6 pi^5 move as their powers; the
    horizon's eta = 1/4 does not move (its turns cancel: T = kappa/turn against dA = pi d(A/pi))."""
    laws = _fraction_laws()
    T0 = A.turn()
    other = T0 * 3 / 2
    base = {k: f() for k, (f, _) in laws.items()}
    with config.override(turn=other):
        moved = {k: f() for k, (f, _) in laws.items()}
    private = [k for k, (_, p) in laws.items() if abs(moved[k] / base[k] / (other / T0) ** p - 1) > 1e-12]
    assert private == [], f"a private turn in: {private}"
    assert A.turn() == T0 and config.get("mass_angle") == math.pi / 4


# ---------------------------------------------------------------- the chronon's i, the base e, the golden phi (run 2601)
#
# The owner, 15 Dec: "the I is the one thing connecting everything. It's the spiral part of complex time in the
# chronon, and it carries through the whole structure ... let's do the same what we just did for pi. Let's do it for I
# and for E as well, I guess. And perhaps phi."
#
#     i            the chronon's own unit with square -1 (alphabet.i, i_exact), in the chronon's complex form
#     spiral(x)    e^(i turn x), x a fraction of the turn: the chronon's spiral; spiral(1/4) = i is Euler's link
#     e            the base of the modem's continuous power (alphabet.e, e_exact)
#     phi          forced, not given: 2 cos(turn/10) = phi, phi^2 = phi + 1, a number of the day's field Q(zeta_DAY);
#                  sqrt5 = 2 phi - 1 (alphabet.phi, phi_exact)
#
# The machine (e8, machine, stack, the machine side of particles, and the storey numbers of unskew and machine_sheet)
# may use whole numbers, fractions, phi, -1 and i; it may not read the turn, pi or e: those enter at the modem.

LIBRARIES = MODULE_NAMES | {"constants", "S"}
IEP_NOT_SCANNED = {os.path.join(ROOT, "math/alphabet.py"): "the accessors of i, e and phi",
                   os.path.join(ROOT, "config.py"): "the given's own value"}


def _callee(n: ast.AST) -> str | None:
    """The bare name a call calls: `sqrt` for math.sqrt(..), np.sqrt(..), sqrt(..)."""
    if not isinstance(n, ast.Call):
        return None
    f = n.func
    return f.attr if isinstance(f, ast.Attribute) else (f.id if isinstance(f, ast.Name) else None)


def _number_value(n: ast.AST):
    """The value of a numeric literal, with its sign, or None."""
    sign = 1
    if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub):
        n, sign = n.operand, -1
    if isinstance(n, ast.Constant) and isinstance(n.value, (int, float, complex)) and not isinstance(n.value, bool):
        return sign * n.value
    return None


def i_spelling(n: ast.AST) -> str | None:
    """The spelling of an i at this node: an imaginary literal (1j, 2j, 0.1j; 0j is a zero, not an i), complex(a, b)
    with b not a literal nought, sympy's I, sqrt(-1), cmath.rect (a spiral in polar form)."""
    if isinstance(n, ast.Constant) and isinstance(n.value, complex) and n.value.imag != 0:
        return "literal"
    if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "complex":
        im = n.args[1] if len(n.args) > 1 else next((k.value for k in n.keywords if k.arg == "imag"), None)
        if im is not None and _number_value(im) != 0:
            return "complex(re, im)"
    if isinstance(n, ast.Attribute) and n.attr in ("I", "ImaginaryUnit") and _chain_root(n.value) in LIBRARIES:
        return "sympy"
    if (isinstance(n, ast.ImportFrom) and n.module and n.module.split(".")[0] == "sympy"
            and any(a.name in ("I", "ImaginaryUnit") for a in n.names)):
        return "import"
    if _callee(n) == "sqrt" and n.args and _number_value(n.args[0]) == -1:
        return "sqrt(-1)"
    if _callee(n) == "rect" and isinstance(n.func, ast.Attribute) and _chain_root(n.func) == "cmath":
        return "rect"
    return None


def e_spelling(n: ast.AST) -> str | None:
    """The spelling of e at this node: math.e and its kin, sympy's E and Exp1, an import of them, exp(1), a typed
    2.718..."""
    if isinstance(n, ast.Attribute) and isinstance(n.value, ast.Name):
        if n.attr == "e" and n.value.id in {"math", "cmath", "np", "numpy", "mpmath", "mp", "torch"}:
            return "attribute"
        if n.attr in ("E", "Exp1") and n.value.id in ("sp", "sympy", "S"):
            return "sympy"
    if isinstance(n, ast.Attribute) and n.attr == "Exp1" and _chain_root(n.value) in LIBRARIES:
        return "sympy"
    if isinstance(n, ast.ImportFrom) and n.module:
        root = n.module.split(".")[0]
        if root in ("math", "cmath", "numpy", "mpmath", "torch") and any(a.name == "e" for a in n.names):
            return "import"
        if root == "sympy" and any(a.name in ("E", "Exp1") for a in n.names):
            return "import"
    if _callee(n) == "exp" and len(n.args) == 1 and _number_value(n.args[0]) == 1:
        return "exp(1)"
    if isinstance(n, ast.Constant) and isinstance(n.value, float) and abs(n.value - 2.718281828459045) < 1e-4:
        return "literal"
    return None


def phi_spelling(n: ast.AST) -> str | None:
    """The spelling of the golden ratio or sqrt5 at this node: a typed 1.618..., 0.618... or 2.236..., sympy's
    GoldenRatio, mpmath's phi, scipy's golden, sqrt(5), 5 ** 0.5."""
    if isinstance(n, ast.Constant) and isinstance(n.value, float) and any(
            abs(n.value - v) < 1e-6 for v in (1.618033988749895, 0.6180339887498949, 2.23606797749979)):
        return "literal"
    if isinstance(n, ast.Attribute) and _chain_root(n.value) in LIBRARIES | {"mpmath", "mp"}:
        if n.attr == "GoldenRatio" or (n.attr == "phi" and _chain_root(n.value) in ("mpmath", "mp")) \
                or n.attr in ("golden", "golden_ratio"):
            return "attribute"
    if isinstance(n, ast.ImportFrom) and n.module and n.module.split(".")[0] in ("sympy", "mpmath", "scipy") \
            and any(a.name in ("GoldenRatio", "phi", "golden", "golden_ratio") for a in n.names):
        return "import"
    if _callee(n) == "sqrt" and n.args and _number_value(n.args[0]) == 5:
        return "sqrt(5)"
    if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Pow) and _number_value(n.left) == 5 \
            and _number_value(n.right) == 0.5:
        return "5 ** 0.5"
    return None


SPELLINGS: dict[str, Callable[[ast.AST], str | None]] = {"i": i_spelling, "e": e_spelling, "phi": phi_spelling}


def spelled(kind: str) -> list[str]:
    """'path:line: text' of every i, e or phi spelled in the package outside the tests and the alphabet."""
    look = SPELLINGS[kind]
    out = []
    for d, dns, fs in os.walk(ROOT):
        dns[:] = [x for x in dns if x not in ("tests", "__pycache__")]
        for f in sorted(fs):
            p = os.path.join(d, f)
            if not f.endswith(".py") or p in IEP_NOT_SCANNED:
                continue
            src = open(p).read()
            lines = src.split("\n")
            for n in ast.walk(ast.parse(src)):
                if look(n):
                    out.append(f"{os.path.relpath(p, ROOT)}:{n.lineno}: {lines[n.lineno - 1].strip()}")
    return sorted(set(out))


def test_the_i_e_and_phi_guards_see_every_spelling() -> None:
    """The scanners' own check: every spelling is caught; a zero 0j, complex(x, 0.0), a local name, our own objects'
    attributes, the accessors and an exp of a variable are not."""
    cases = {
        "i": (["1j", "2j * x", "0.1j", "-1j * s", "x / 1j", "complex(0, 1)", "complex(a, b)", "complex(0, imag=1)",
               "sp.I", "sympy.I", "sp.S.ImaginaryUnit", "from sympy import I", "cmath.sqrt(-1)", "np.emath.sqrt(-1)",
               "sp.sqrt(-1)", "cmath.rect(1.0, x)"],
              ["0j", "1 + 0j", "complex(x, 0.0)", "complex(x)", "A.i()", "alphabet.spiral(x)", "I", "x.imag",
               "np.sqrt(-x)", "self.I"]),
        "e": (["math.e", "np.e", "numpy.e", "cmath.e", "mpmath.e", "sp.E", "sympy.E", "sp.S.Exp1", "from math import e",
               "from sympy import E", "math.exp(1)", "np.exp(1.0)", "sp.exp(1)", "2.718281828459045", "2.71828"],
              ["A.e()", "alphabet.e_exact()", "np.exp(x)", "math.exp(-1)", "self.e", "e", "I.e", "2.0"]),
        "phi": (["1.618033988749895", "0.6180339887", "2.23606797749979", "sp.GoldenRatio", "sp.S.GoldenRatio",
                 "mpmath.phi", "scipy.constants.golden", "from sympy import GoldenRatio", "math.sqrt(5)",
                 "np.sqrt(5.0)", "sp.sqrt(5)", "sqrt(5)", "5 ** 0.5", "5.0 ** 0.5"],
                ["A.phi()", "2 * A.phi_exact() - 1", "math.sqrt(3)", "math.sqrt(5 * x)", "x ** 0.5", "1.6", "phi",
                 "self.phi", "math.sqrt(5.0 / 3.0)"]),
    }
    for kind, (caught, missed) in cases.items():
        look = SPELLINGS[kind]

        def hits(src: str) -> bool:
            return any(look(n) for n in ast.walk(ast.parse(src)))
        assert all(hits(s) for s in caught), (kind, [s for s in caught if not hits(s)])
        assert not any(hits(s) for s in missed), (kind, [s for s in missed if hits(s)])


def test_no_i_e_or_phi_spelled_in_the_package() -> None:
    """Every i of the package is the chronon's (alphabet.i, spiral, i_exact), every e the modem's base (alphabet.e,
    e_exact), every phi and sqrt5 the day's golden ratio (alphabet.phi, phi_exact; sqrt5 = 2 phi - 1)."""
    found = {k: spelled(k) for k in SPELLINGS}
    assert all(v == [] for v in found.values()), "\n".join(f"{k}: {h}" for k, v in found.items() for h in v)


def test_the_chronons_i() -> None:
    """A chronon is a quaternion: its units 1, e_x, e_y, e_z multiply as Hamilton's (whole numbers), the same table as
    the walk's quaternion on the four links (observer.quantum.walk, modem.translation.walk_spin). Its i is its first unit with square -1,
    e_x, read in the chronon's complex form q = (q0 + q1 i) + (q2 + q3 i) j as the complex number q0 + q1 i;
    i^2 = -1, and the form is multiplicative on the complex slice span(1, e_x)."""
    import sympy as sp
    from physics.modem.translation import walk_spin
    from physics.observer.quantum import walk
    one, ex, ey, ez = A.CHRONON_UNITS
    minus = tuple(-c for c in one)
    assert A.chronon_product(ex, ex) == A.chronon_product(ey, ey) == A.chronon_product(ez, ez) == minus
    assert A.chronon_product(ex, ey) == ez and A.chronon_product(ey, ex) == tuple(-c for c in ez)
    for a in A.CHRONON_UNITS:
        for b in A.CHRONON_UNITS:
            want = np.array(A.chronon_product(a, b), dtype=float)
            assert (walk._qmul(np.array(a, float), np.array(b, float)) == want).all()
            assert (walk_spin._qmul(np.array(a, float), np.array(b, float)) == want).all()
    i = A.i()
    assert isinstance(i, complex) and i.real == 0 and i * i == -1 and i ** 4 == 1
    assert i == complex(*ex[:2])

    def form(q: tuple) -> complex:
        return complex(q[0], q[1])
    for p in ((1, 2, 0, 0), (-3, 1, 0, 0), (0, 1, 0, 0)):
        for q in ((2, -5, 0, 0), (0, 1, 0, 0), (4, 0, 0, 0)):
            assert form(A.chronon_product(p, q)) == form(p) * form(q)
    assert A.i_exact() ** 2 == -1 and complex(A.i_exact()) == i
    assert sp.simplify(A.i_exact() - sp.sqrt(-1)) == 0


def test_the_chronons_i_is_e8s() -> None:
    """E8's roots are the icosians (math.e8.icosian, from the tick and the hub-less turn): with a root e as the unit, the
    roots x with x x = -e (the unit's opposite) are the chronon's i's of E8, as many as the day has ticks; each L_x is a
    whole-number matrix with L_x^2 = -1, and its eigenvalues are the alphabet's +-i, each on half of the eight."""
    from physics.math import e8
    from physics.math.e8.icosian import Icosians
    from physics.machine.tick import DAY
    I8 = Icosians()
    opposite = tuple(-int(c) for c in I8.e)
    xs = [r for r in e8.ROOTS if I8.mul(r, r) == opposite]
    assert len(xs) == DAY
    i = A.i()
    for x in xs[:3]:
        L = I8.left(x)
        assert (L @ L == -np.eye(8, dtype=np.int64)).all()
        ev = np.linalg.eigvals(L.astype(float))
        assert sum(abs(z - i) < 1e-12 for z in ev) == 4 and sum(abs(z + i) < 1e-12 for z in ev) == 4


def test_eulers_link_of_the_turn_and_the_chronons_i() -> None:
    """spiral(x) = e^(i turn x): spiral(1/4) = i (Euler: the quarter turn is the chronon's i), spiral(1/2) = -1,
    spiral(1) = 1; quarter_turn() is spiral(1/4); the spiral takes arrays; e^(i turn x) with the alphabet's e. Under
    another turn the spiral follows the turn and the chronon's i does not move."""
    T, i = A.turn(), A.i()
    assert abs(A.spiral(Fraction(1, 4)) - i) < 1e-15 and A.quarter_turn() == A.spiral(Fraction(1, 4))
    assert abs(A.spiral(Fraction(1, 2)) + 1) < 1e-15 and abs(A.spiral(1) - 1) < 1e-15
    for x in (Fraction(1, 30), 0.3, -2.5):
        assert abs(A.spiral(x) - A.e() ** (i * T * float(x))) < 1e-14
        assert abs(A.spiral(x) - cmath.exp(1j * T * float(x))) < 1e-15
    xs = np.arange(30) / 30
    assert np.abs(A.spiral(xs) - np.exp(1j * T * xs)).max() < 1e-15
    with config.override(turn=T * 3 / 2):
        assert A.i() == i and abs(A.spiral(Fraction(1, 4)) - cmath.exp(1j * T * 3 / 8)) < 1e-15
    assert abs(A.spiral(Fraction(1, 4)) - i) < 1e-15


def test_e_is_the_modems_base() -> None:
    """e: ln e = 1, exactly e_exact = exp(1); the modem's continuous power reads e, the machine counts no e."""
    import sympy as sp
    assert math.log(A.e()) == 1 and A.e() == math.e
    assert A.e_exact() == sp.exp(1) and sp.log(A.e_exact()) == 1


def test_phi_is_forced_by_the_day() -> None:
    """phi is no given: phi^2 = phi + 1; 2 cos(turn/10) = phi and 2 cos(turn/5) = phi - 1 (the clock of five's
    eigenvalue, in the day's field Q(zeta_DAY): the conductor 5 of Q(sqrt5) divides DAY); sqrt5 = 2 phi - 1 exactly;
    the icosians' centre Phi (an integer matrix) has Phi^2 = Phi + 1 and acts as phi on the screen plane."""
    import sympy as sp
    from physics.math.e8 import first_numbers as F
    from physics.math.e8.icosian import phi_matrix
    from physics.machine.tick import DAY
    p, P = A.phi(), A.phi_exact()
    assert abs(p * p - p - 1) < 1e-15 and sp.expand(P ** 2 - P - 1) == 0
    assert abs(2 * math.cos(A.turn() / 10) - p) < 1e-15 and abs(2 * math.cos(A.turn() / 5) - (p - 1)) < 1e-15
    assert sp.simplify(2 * sp.cos(A.turn_exact() / 10) - P) == 0
    assert 2 * P - 1 == sp.sqrt(5) and 2 * p - 1 == math.sqrt(5)
    assert DAY % F.conductor(5) == 0
    Phi = phi_matrix()
    assert (Phi @ Phi == Phi + np.eye(8, dtype=np.int64)).all()
    assert F.clock_cosine(1, 10) == P and F.clock_cosine(1, 5) == P - 1


def test_i_is_not_among_the_days_roots() -> None:
    """The day returns every root, w^DAY = 1, so every power of the tick has its eigenvalues among the DAY-th roots of
    unity. -1 is one of them (x + 1 divides the tick's polynomial; w^15 negates two roots), i is not: 4 does not divide
    DAY, gcd(x^DAY - 1, x^2 + 1) = 1, Phi_4 = x^2 + 1 divides no characteristic polynomial of a power of the tick, and
    the day's field Q(zeta_DAY) holds no square root of -1 (its conductor 4 does not divide DAY). So the i comes from
    the chronon, not from the day. Among the storeys' clocks it is first built at E5 (D5's clock of eight)."""
    import sympy as sp
    from physics.math.e8 import first_numbers as F
    from physics.machine import tick
    x = sp.Symbol("x")
    DAY = tick.DAY
    w = sp.Matrix(tick.tick_matrix().tolist())
    assert sp.gcd(x ** DAY - 1, x ** 2 + 1) == 1 and DAY % 4 != 0
    P = sp.eye(8)
    for k in range(DAY):
        cp = P.charpoly(x).as_expr()
        assert sp.gcd(cp, x ** 2 + 1) == 1, k
        P = P * w
    assert P == sp.eye(8)
    assert sp.rem(w.charpoly(x).as_expr(), x + 1, x) == 0
    assert DAY % F.conductor(-1) != 0 and F.birth(-1) == 5 and DAY % F.conductor(5) == 0


# ---------------------------------------------------------------- the storeys: the machine reads no turn and no e

TURN_READERS = {"turn", "half_turn", "quarter_turn", "turn_exact", "half_turn_exact", "turn_atoms", "turn_cache",
                "spiral", "e", "e_exact"}
# The machine side: E8 and its series (math side), the machine, E9's stack, the machine side of particles (the names
# of the roots; physics.sides), and the two sheets' storey numbers (unskew.own_numbers, machine_sheet).
MACHINE_EXTRA = ("physics.observer.sheets.unskew", "physics.observer.sheets.machine_sheet")
# (module, function) -> why the machine leans on the continuum there. The allowlist is a result.
STOREY_ALLOWLIST: dict[tuple[str, str], str] = {
    ("physics.math.e8.bracket", "best_annihilation"):
        "the meeting's angle theta in U = exp(i theta Omega) is a real number the bracket does not fix: the scan covers "
        "one period of U, a fraction of the turn only through the turn",
    ("physics.math.e8.bracket", "cardy_ratio"):
        "Cardy's and Rademacher's leading term exp(4 pi sqrt(Delta x)) is the continuum's asymptotic, read on the "
        "observer's side to compare the counted grades with it",
    ("physics.math.e8.series", "_continuum_angle"):
        "above E9 the Coxeter element's unit-circle eigenvalues are Salem conjugates that no clock returns: their angle "
        "is a real number, a fraction of the turn only through the turn",
    ("physics.math.e8.reach", "turn"):
        "reads alphabet.turn() at call time for the continuum Haar measure on SU(2) = S^3 and random SU(2) sampling",
    ("physics.math.kind.goldstones", "lightest_allowed"):
        "the modem's running of 1/alpha(0), (w/3 pi) ln(mu^2/m^2): a logarithm of masses, kept in particles (machine "
        "side in physics.sides) though it is the modem's",
    ("physics.math.kind.goldstones", "most_allowed_at"):
        "the same running of 1/alpha(0), read as how many states the room allows",
    ("physics.observer.sheets.unskew", "_Parser.atom"): "reads the written pi of a sheet's formula as the half turn",
    ("physics.observer.sheets.unskew", "_kind"): "a written number is transcendental when it carries the turn's pi or e",
    ("physics.observer.sheets.unskew", "audit"): "caches the audit of the written formulas on the turn (their pi reads the turn)",
    ("physics.observer.sheets.machine_sheet", "value"): "reads the written pi and e of a sheet's formula",
    ("physics.observer.sheets.machine_sheet", "conductor"): "reads a written cosine's argument as a fraction of the turn",
    ("physics.observer.sheets.machine_sheet", "transcendental"): "a written number is transcendental when it carries the turn or e",
}


def _alphabet_names(tree: ast.AST) -> set[str]:
    """The names a module imports from physics.math.alphabet that read the turn or e, and the module's aliases of it."""
    names, aliases = set(), set()
    for n in ast.walk(tree):
        if isinstance(n, ast.ImportFrom) and n.module == "physics.math.alphabet":
            names |= {a.asname or a.name for a in n.names if a.name in TURN_READERS}
        if isinstance(n, ast.ImportFrom) and n.module == "physics.math" and any(a.name == "alphabet" for a in n.names):
            aliases |= {a.asname or a.name for a in n.names if a.name == "alphabet"}
        if isinstance(n, ast.Import):
            aliases |= {a.asname for a in n.names if a.name == "physics.math.alphabet" and a.asname}
    return names | {f"{a}.{r}" for a in aliases for r in TURN_READERS}


def turn_reads(src: str) -> list[tuple[str, int]]:
    """(the function, line) of every read of the turn or e in a module's source: alphabet.turn(), a decorator
    @alphabet.turn_cache, a name imported from the alphabet; at module level the function is '<module>'."""
    tree = ast.parse(src)
    names = _alphabet_names(tree)
    out: list[tuple[str, int]] = []

    def visit(n: ast.AST, where: list[str]) -> None:
        if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            inner = where + [n.name]
            for d in getattr(n, "decorator_list", []):
                visit(d, inner)
            for c in n.body:
                visit(c, inner)
            return
        text = None
        if isinstance(n, ast.Attribute) and isinstance(n.value, ast.Name):
            text = f"{n.value.id}.{n.attr}"
        elif isinstance(n, ast.Name):
            text = n.id
        if text in names:
            out.append((".".join(where) or "<module>", n.lineno))
        for c in ast.iter_child_nodes(n):
            visit(c, where)
    visit(tree, [])
    return out


def machine_modules() -> dict[str, str]:
    from physics import sides
    return {m: p for m, p in sides.modules().items()
            if m.startswith(("physics.math.e8", "physics.machine", "physics.modem.stack")) or m in MACHINE_EXTRA
            or (m.startswith("physics.math.kind") and sides.side(m) in ("math", "machine"))}


def test_the_storey_guard_sees_every_read() -> None:
    """The scanner's own check: a call of a turn reader, a decorator, an imported name, an alias and a read inside a
    method are caught, with their function; i, phi and a local turn are not."""
    src = ("from physics.math import alphabet\nfrom physics.math.alphabet import turn as T, phi\nimport physics.math.alphabet as AB\n"
           "def f():\n    return alphabet.turn()\n@alphabet.turn_cache(maxsize=1)\ndef g():\n    return T() + phi()\n"
           "class C:\n    def m(self):\n        return AB.spiral(1) * alphabet.e()\n"
           "def ok(turn):\n    return alphabet.i() * alphabet.phi() * turn\n")
    got = sorted(turn_reads(src))
    assert got == [("C.m", 11), ("C.m", 11), ("f", 5), ("g", 6), ("g", 8)], got


def test_the_machine_reads_no_turn_and_no_e() -> None:
    """No module of the machine side reads the turn, pi or e (they enter at the modem), except where it is listed in
    STOREY_ALLOWLIST with its reason; no entry is stale."""
    found: dict[tuple[str, str], list[int]] = {}
    for m, p in machine_modules().items():
        for fn, line in turn_reads(open(p).read()):
            found.setdefault((m, fn), []).append(line)
    unlisted = sorted(f"{m}.{fn}: lines {ls}" for (m, fn), ls in found.items() if (m, fn) not in STOREY_ALLOWLIST)
    stale = sorted(f"{m}.{fn}" for (m, fn) in STOREY_ALLOWLIST if (m, fn) not in found)
    assert unlisted == [] and stale == [], "\n".join(["read the turn:"] + unlisted + ["stale:"] + stale)
    assert all(r.strip() for r in STOREY_ALLOWLIST.values())


def test_the_machines_numbers_do_not_move_with_the_turn() -> None:
    """Under another turn the machine's numbers stay: the Coxeter plane's radii (math.e8.lattice, modem.modulation.two_ticks), the
    diagrams' largest eigenvalues 2 cos(turn/2h) (math.e8.first_numbers), the Coxeter element's smallest angle as a
    fraction of the day up to E9 (math.e8.series), the storeys' own numbers with their clock cosines (unskew.own_numbers)."""
    from physics.observer.sheets import unskew
    from physics.math.e8 import first_numbers as F, lattice, series as S
    from physics.modem.modulation import two_ticks

    def read() -> list:
        return ([lattice.coxeter_orbit_radii(), two_ticks.coxeter_radii(two_ticks.fused_in_tick_order())]
                + [float(F.largest_eigenvalue(n)) for n in range(1, 9)]
                + [S.spectral(n) for n in range(4, 10)] + [unskew.own_numbers(n) for n in (3, 4, 8)])
    base = read()
    with config.override(turn=A.turn() * 3 / 2):
        moved = read()
    assert moved == base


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
