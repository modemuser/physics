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

Since 18 Dec (math reads nothing of physics, tests/test_sides.py) the tests of this chapter that read the machine, the
modem or the observer stand in tests/machine/test_turn_machine.py, tests/modem/test_turn_modem.py and
tests/observer/test_turn_observer.py; here stays what is math alone.
"""
from __future__ import annotations

import ast
import cmath
import math
import os
import sys
from fractions import Fraction
from typing import Callable

import numpy as np

from physics.math import alphabet as A
from physics import config
from physics.tests.targets import run_module


ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))          # the package, physics/


NOT_SCANNED = {os.path.join(ROOT, "config.py")}                              # the given's own value


# ---------------------------------------------------------------- Euler and the quarter turn

def test_euler_and_the_quarter_turn() -> None:
    """e^(i turn) = 1; i = e^(i turn/4), i^2 = -1; four quarter turns are one turn; turn = 2 pi exactly at the given."""
    T = A.turn()
    assert T == config.get("turn")
    # tolerance: 1e-15 allows IEEE-754 float64 rounding in Euler's identity
    assert abs(cmath.exp(1j * T) - 1) < 1e-15
    i = A.quarter_turn()
    # tolerance: 1e-15 allows IEEE-754 float64 rounding on quarter-turn powers and phase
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
                  os.path.join(ROOT, "tests", "math/test_turn.py"): "the guard names what it guards",
                  os.path.join(ROOT, "tests", "observer/test_turn_observer.py"): "the guard's observer part (18 Dec)"}


PI_LIBRARIES = MODULE_NAMES | {"constants"}


PI_IMPORT_ROOTS = {"math", "cmath", "numpy", "sympy", "mpmath", "scipy", "torch"}


PAPERS_PI_MARK = "# the paper's pi"


# "tests/<path>: <the stripped line>" -> why the test keeps the paper's pi: an outside formula compared as written.
PAPERS_PI: dict[str, str] = {
    "tests/machine/test_published_relatives.py: assert abs(vals[-1] - 2 * math.cos(math.pi / DAY)) < TOL     # the paper's pi":
        "the largest eigenvalue of E8's Cartan graph as published, 2 cos(pi/h) with h = 30, compared with the package's",
    "tests/machine/test_published_relatives.py: steps = math.acos(max(-1.0, min(1.0, cosine))) * DAY / math.pi     # the paper's pi":
        "the published fusion angles of the E8 mass spectrum in units of pi/h, compared as written",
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
    "tests/observer/test_si.py: assert abs(e ** 2 / (4 * math.pi * eps0 * hbar * c) - a) < 3 * da     # the paper's pi":
        'CODATA: alpha = e^2/(4 pi eps0 hbar c) from measured e, eps0, hbar, c',
    "tests/observer/spacetime/test_relativity_bounds.py: k = 2 * math.pi / PB.value(\"nagel_laser_wavelength\") * ell     # the paper's pi":
        "Nagel et al. (2015): the laser's wave number 2 pi/lambda from its measured wavelength, the measured chronons' pi",
    "tests/observer/spacetime/test_echoes.py: hawking_temperature = 1 / (8 * math.pi * M)     # the paper's pi":
        "Oshita, Wang and Afshordi (2020): Hawking's temperature T_H = 1/(8 pi M) as the paper writes it, G = c = hbar = k = 1",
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


def test_eulers_link_of_the_turn_and_the_chronons_i() -> None:
    """spiral(x) = e^(i turn x): spiral(1/4) = i (Euler: the quarter turn is the chronon's i), spiral(1/2) = -1,
    spiral(1) = 1; quarter_turn() is spiral(1/4); the spiral takes arrays; e^(i turn x) with the alphabet's e. Under
    another turn the spiral follows the turn and the chronon's i does not move."""
    T, i = A.turn(), A.i()
    # tolerance: 1e-15 allows IEEE-754 float64 rounding on spiral evaluations; 1e-14 on e ** (i T x) covers multi-ULP complex pow rounding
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


# ---------------------------------------------------------------- the storeys: the machine reads no turn and no e

TURN_READERS = {"turn", "half_turn", "quarter_turn", "turn_exact", "half_turn_exact", "turn_atoms", "turn_cache",
                "spiral", "e", "e_exact"}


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


def test_the_storey_guard_sees_every_read() -> None:
    """The scanner's own check: a call of a turn reader, a decorator, an imported name, an alias and a read inside a
    method are caught, with their function; i, phi and a local turn are not."""
    src = ("from physics.math import alphabet\nfrom physics.math.alphabet import turn as T, phi\nimport physics.math.alphabet as AB\n"
           "def f():\n    return alphabet.turn()\n@alphabet.turn_cache(maxsize=1)\ndef g():\n    return T() + phi()\n"
           "class C:\n    def m(self):\n        return AB.spiral(1) * alphabet.e()\n"
           "def ok(turn):\n    return alphabet.i() * alphabet.phi() * turn\n")
    got = sorted(turn_reads(src))
    assert got == [("C.m", 11), ("C.m", 11), ("f", 5), ("g", 6), ("g", 8)], got


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
