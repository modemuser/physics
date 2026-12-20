"""The big sheet in the axes' frame (run 2557): rows on the axes, columns on the storeys and the cube, numbers by birth.

The big sheet (physics.observer.sheets.cheatsheet.render_big) was built toward textbook physics in the SI basis. Here it is read in the
frame of physics.math.units: four axes T, L, M, Theta of length one, the constants roots of D4 over them.

- A row is a vector over (T, L, M, Theta), taken from units.SI and units.derived(): time T, length L, velocity c's root
  L - T, energy 2L + M - 2T, momentum energy over velocity, area 2L. Counts (the alphabet, the shares, the couplings,
  the ratios, the numbers, information, entropy in k_B) stand at the origin. Charge is half a vector,
  (-1, 3/2, 1/2, 0), with alpha^(1/2) (Coulomb). Its shell is its squared length. A row that holds no single
  quantity (light, the laws with the ticks, gravity) has no vector: it says what it is and gives the vectors of
  what it holds.
- A column is a storey E0..E16 (holon and holons at E8, waves and projection at E9, screen and lens at E12) and a
  corner of the cube, the values 0, 1 or infinity of c, hbar, G, k_B. Storeys and layers stand at the centre (all
  1). The views take the corners of their laws in physics.math.cube (Einstein and Schwarzschild: G; Newton: G, with c to
  infinity, the slow limit; Dirac and Schroedinger: hbar; the ideal gas and equipartition: k_B).
- A blue constant of a cell is read as whole, fraction, quadratic surd, transcendental, algebraic (a stretch lambda_n
  of a storey above E9, checked against physics.math.e8.series), measured (a put-in dagger, or a decimal its cell compares
  with data) or symbol only, each kind with the storey where it is first built (physics.math.e8.first_numbers): 0 and 1 at
  E0, other whole numbers at E1 (counting, with opposites), fractions at E3 (series.first_fraction), sqrt q at
  first_storey(q) (born there, each storey alone: first_numbers.birth), pi, logarithms and e at the projection (E9). What the parser cannot read goes on a list, unread.

audit() places every cell and lists the numbers shown below the storey where their kind is first built (out of order),
and the numbers in the storey columns that are neither the storey's own nor measured (no anchor). A storey's own
numbers are what the package computes for E_n: 0 and 1; its rank, form (det, inertia, and from E9 the directions beside
E8), group order, Coxeter number, positive roots, clocks, their lcm and exponents, the clock values cos(2 pi k/d) and
2 cos(2 pi k/d), the diagram's largest eigenvalue, the square roots first built there or held by its own clocks, the
fraction 1/2 at the first fraction's storey, and its stretch lambda_n. A number and its opposite count as one (E1
brings opposites).
"""
from __future__ import annotations

import re
from fractions import Fraction
from functools import lru_cache
from math import gcd
from typing import NamedTuple

import sympy as sp

from physics.math import alphabet
from physics.cache import freeze
from physics.observer.sheets import cheatsheet as C
from physics.math import cube
from physics.math import units as U
from physics.math.e8 import first_numbers as F
from physics.math.e8 import series as S
from physics.math.counts import RANK, REFLECTIONS

Vec = tuple  # four entries over the axes (T, L, M, Theta), whole or half-odd
INF = float("inf")
CONSTANTS = ("c", "hbar", "G", "k_B")
CENTRE = {k: 1 for k in CONSTANTS}
TOP = 16                                                       # the sheet's last storey


# ---- rows on the axes ---------------------------------------------------------------------------------------------

def _f(v) -> Vec:
    return tuple(Fraction(x) for x in v)


def _base(unit: str) -> Vec:
    """an SI base unit (M, L, T, Theta) over the axes"""
    return _f(U.over_axes(tuple(int(u == unit) for u in U.SI_UNITS), U.SI_AXES))


def _add(*vs) -> Vec:
    return tuple(sum(x) for x in zip(*vs))


def _scale(v: Vec, k) -> Vec:
    return tuple(k * x for x in v)


ORIGIN: Vec = _f((0, 0, 0, 0))
TIME, LENGTH, MASS, THETA = _base("T"), _base("L"), _base("M"), _base("Theta")
VELOCITY = _f(U.root("c"))
ENERGY = _f(U.derived()["J"][0])
MOMENTUM = _add(ENERGY, _scale(VELOCITY, -1))                  # p = E / c
AREA = _scale(LENGTH, 2)
CHARGE, CHARGE_ALPHA = U.derived()["C"]
ACCELERATION = _add(VELOCITY, _scale(TIME, -1))
POTENTIAL = _scale(VELOCITY, 2)                                # G M / r: a velocity squared
_SYMBOL = {r"$c$": "c", r"$\hbar$": "hbar", r"$k_B$": "k_B", r"$G$": "G"}


class RowVector(NamedTuple):
    vector: Vec | None
    shell: Fraction | None = None          # squared length
    alpha: Fraction = Fraction(0)          # power of alpha the vector carries (charge: 1/2)
    root: Vec | None = None                # a constant times its power of c: a root of D4
    reason: str = ""
    parts: dict | None = None              # for a row with no single quantity: the vectors of what it holds


def _rv(v: Vec, alpha=Fraction(0), root=None, reason="") -> RowVector:
    return RowVector(v, sum((x * x for x in v), Fraction(0)), Fraction(alpha), root, reason)


_TICK_LAWS = {
    r"energy $E_k$": ("a law: E_k = m c^2 daleth / k, one energy for each letter k of the alphabet",
                      {"energy": ENERGY}),
    r"scale $\kappa$": ("a law: kappa = m c^2 / daleth, an energy, and u = sqrt(3 daleth / 2) hbar / m c, a length",
                        {"energy": ENERGY, "length": LENGTH}),
    r"charge $\alpha_{em}$": ("a law: alpha_em = (1 - u^2) / beth, the coupling read on the year", {"coupling": ORIGIN}),
    r"weak, strong $\alpha_W$, $\alpha_s$": ("a law: alpha_W = 1 / daleth and alpha_s = 1 / gimel, two couplings read "
                                             "on the day and the hour", {"coupling": ORIGIN}),
    r"gravity $\alpha_G$": ("a law: alpha_G = alpha_em 2^(-beth), the coupling of gravity in the charge's",
                            {"coupling": ORIGIN, "G": _f(U.over_axes(U.SI["G"], U.SI_AXES))}),
    r"universe $N\alpha_G^2$": ("a law: N alpha_G^2 = 16 beth, a count of bodies times a coupling squared",
                                {"count": ORIGIN}),
}
_NO_SINGLE = {
    "light": ("a null pair of chronons, u = +-1 and m = 0: energy and momentum in equal parts, E = p c",
              {"energy": ENERGY, "momentum": MOMENTUM}),
    "gravity": ("the coupling alpha_G (a count), the potential G M / r (a velocity squared, the clock's u) and the pull "
                "M / rho^2 (an acceleration) stand in one row", {"coupling": ORIGIN, "potential": POTENTIAL,
                                                                 "pull": ACCELERATION}),
    **_TICK_LAWS,
}
_CONCEPT = {"time": TIME, "distance": LENGTH, "velocity": VELOCITY, "energy": ENERGY, "momentum": MOMENTUM,
            "mass": MASS, "area": AREA, "temperature": THETA}
_ORIGIN_GROUPS = ("the alphabet", "the shares", "the mass ratios", "the numbers, where each is built")
_ORIGIN_ROWS = {"information": "bits: a count", "entropy": "in k_B: a count of nats",
                r"$\alpha$": "a coupling: a count", r"$\sin^2\theta_W$": "a mixing: a count",
                r"$\alpha_s$": "a coupling: a count"}


def big_rows() -> list[str]:
    return [r for _, rs in C.BIG_GROUPS for r in rs]


def _group(row: str) -> str:
    return next(t for t, rs in C.BIG_GROUPS if row in rs)


def row_vector(row: str) -> RowVector:
    """a row of the big sheet over the axes (T, L, M, Theta)"""
    if row in _NO_SINGLE:
        reason, parts = _NO_SINGLE[row]
        return RowVector(None, reason=reason, parts=parts)
    if row in _CONCEPT:
        return _rv(_CONCEPT[row])
    if row == "charge":
        return _rv(_f(CHARGE), CHARGE_ALPHA, reason="half a vector: a charge squared is an energy times a length")
    if row in _SYMBOL:
        name = _SYMBOL[row]
        return _rv(_f(U.over_axes(U.SI[name], U.SI_AXES)), root=_f(U.root(name, U.SI_AXES)))
    if row in _ORIGIN_ROWS:
        return _rv(ORIGIN, reason=_ORIGIN_ROWS[row])
    g = _group(row)
    if g in _ORIGIN_GROUPS:
        return _rv(ORIGIN, reason={"the alphabet": "a count of ticks", "the shares": "a share of a tick",
                                   "the mass ratios": "a ratio of masses"}.get(g, "a number"))
    raise KeyError(row)


# ---- columns on the storeys and the cube --------------------------------------------------------------------------

class Place(NamedTuple):
    storey: int | None
    corner: dict
    several: bool = False                  # holons: several E8s


_LAYER_STOREY = {k: n for n, ks in C.LAYERS_AT.items() for k in ks}
VIEW_LAWS = {"einstein": ("Einstein", "Schwarzschild"), "newton": ("Newton",), "quantum": ("Dirac", "Schroedinger"),
             "statistical": ("ideal gas", "equipartition")}
SLOW = {"newton"}                          # the slow limit: c to infinity


def column_place(key: str) -> Place:
    if key in VIEW_LAWS:
        on = [0, 0, 0]
        for law in VIEW_LAWS[key]:
            on = [a | b for a, b in zip(on, cube.corner(law))]
        corner = {"c": INF if key in SLOW else 1, **{a: x for a, x in zip(cube.AXES, on)}}
        return Place(None, {k: corner[k] for k in CONSTANTS})
    if key in _LAYER_STOREY:
        return Place(_LAYER_STOREY[key], dict(CENTRE), key == "holons")
    m = re.fullmatch(r"E(\d+)", key)
    if m:
        return Place(int(m.group(1)), dict(CENTRE))
    raise KeyError(key)


# ---- the numbers of a cell ----------------------------------------------------------------------------------------

class Number(NamedTuple):
    text: str
    kind: str                              # whole, fraction, quadratic surd, transcendental, algebraic, measured, symbol only
    value: sp.Expr | None
    birth: int | None                      # the storey where the kind is first built (None: measured, symbol, never)
    detail: str = ""


class _Unread(Exception):
    pass


TRANSCENDENTAL_AT = int(F.NUMBERS["pi"][0][1:])
FRACTION_AT = S.first_fraction()
MEASURED_WORDS = ("measured", "CODATA", "PDG", "per cent", "NIST", "IAEA", "Planck 2018")


def _norm(s: str) -> str:
    s = s.replace(r"\tfrac", r"\frac").replace(r"\dfrac", r"\frac").replace(r"\left", "").replace(r"\right", "")
    for sp_ in (r"\,", r"\;", r"\!", "\\ "):
        s = s.replace(sp_, "")
    return s.replace(" ", "")


def _tokens(s: str) -> list[str]:
    out, i = [], 0
    while i < len(s):
        if s[i] == "\\":
            m = re.match(r"\\([A-Za-z]+|.)", s[i:])
            out.append(m.group(0))
            i += len(m.group(0))
        else:
            out.append(s[i])
            i += 1
    return out


class _Parser:
    """a small LaTeX reader for the sheet's constants: numbers, \\frac, \\sqrt, ^, /, \\pi, \\varphi, \\ln, \\log_b,
    \\cos; anything else raises _Unread"""
    ATOMS = {r"\frac", r"\sqrt", r"\pi", r"\varphi", r"\phi", r"\ln", r"\log", r"\cos", r"\sin"}

    def __init__(self, s: str):
        self.t, self.i, self.exp, self.decimal = _tokens(s), 0, 0, False

    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else None

    def take(self, want=None):
        x = self.peek()
        if x is None or (want is not None and x != want):
            raise _Unread(f"expected {want!r}, found {x!r}")
        self.i += 1
        return x

    def run(self) -> sp.Expr:
        v = self.expr()
        if self.peek() is not None:
            raise _Unread(f"left over: {''.join(self.t[self.i:])}")
        return v

    def expr(self):
        sign = 1
        if self.peek() in ("-", "+"):
            sign = -1 if self.take() == "-" else 1
        v = sign * self.term()
        while self.peek() in ("+", "-"):
            v = v + self.term() if self.take() == "+" else v - self.term()
        return v

    def _starts_atom(self, x) -> bool:
        return x is not None and (x.isdigit() or x in ("{", "(") or x in self.ATOMS)

    def term(self):
        v = self.power()
        while True:
            x = self.peek()
            if x == "/":
                self.take()
                v = v / self.power()
            elif self._starts_atom(x):
                v = v * self.power()
            else:
                return v

    def power(self):
        v = self.atom()
        if self.peek() == "^":
            self.take()
            self.exp += 1
            e = self.arg(signed=True)
            self.exp -= 1
            v = v ** e
        return v

    def number(self):
        s = ""
        while self.peek() is not None and (self.peek().isdigit() or self.peek() == "."):
            s += self.take()
        if "." in s and not self.exp:
            self.decimal = True
        return sp.Rational(s)

    def arg(self, signed=False):
        """a macro's argument: a group, one digit, or one macro"""
        x = self.peek()
        if x == "{":
            self.take()
            v = self.expr()
            self.take("}")
            return v
        if signed and x == "-":
            self.take()
            return -sp.Integer(self.take())
        if x is not None and x.isdigit():
            return sp.Integer(self.take())
        if x in self.ATOMS:
            return self.atom()
        raise _Unread(f"argument {x!r}")

    def atom(self):
        x = self.peek()
        if x is None:
            raise _Unread("end")
        if x.isdigit():
            return self.number()
        if x in ("{", "("):
            self.take()
            v = self.expr()
            self.take("}" if x == "{" else ")")
            return v
        self.take()
        if x == r"\frac":
            a = self.arg()
            return a / self.arg()
        if x == r"\sqrt":
            return sp.sqrt(self.arg())
        if x == r"\pi":
            return alphabet.half_turn_exact()          # pi, the half turn
        if x in (r"\varphi", r"\phi"):
            return alphabet.phi_exact()
        if x == r"\ln":
            return sp.log(self.atom())
        if x == r"\log":
            self.take("_")
            b = self.arg()
            return sp.log(self.atom()) / sp.log(b)
        if x in (r"\cos", r"\sin"):
            a = self.atom()
            return sp.cos(a) if x == r"\cos" else sp.sin(a)
        raise _Unread(f"token {x!r}")


def _parse(s: str) -> tuple[sp.Expr, bool]:
    p = _Parser(s)
    return p.run(), p.decimal


def _split(s: str) -> list[str]:
    """split at commas outside braces and parentheses"""
    out, depth, cur = [], 0, ""
    for ch in s:
        if ch in "{(":
            depth += 1
        elif ch in "})":
            depth -= 1
        if ch == "," and depth == 0:
            out.append(cur)
            cur = ""
        else:
            cur += ch
    return out + [cur]


def _elements(rhs: str, pm: bool = False) -> list[tuple[str, bool]]:
    """the numbers of a value: (text, with its opposite)"""
    out = []
    for part in _split(rhs):
        p = part
        here = pm
        for mark in (r"\pm", r"\mp"):
            if p.startswith(mark):
                p, here = p[len(mark):], True
        if p.startswith("(") and p.endswith(")") and p.count("(") == 1:
            out += _elements(p[1:-1], here)
        elif p:
            out.append((p, here))
    return out


def blue_pieces(constants: str) -> list[str]:
    """the formulas of a cell's constants, without the put-in dagger"""
    return [_norm(m) for m in re.findall(r"\$([^$]+)\$", constants) if m.strip() != r"^\dagger"]


def _squarefree(n: int) -> int:
    f = sp.factorint(abs(n))
    return (1 if n > 0 else -1) * int(sp.prod([q for q, e in f.items() if e % 2]))


def _kind(v: sp.Expr) -> tuple[str, int | None, str]:
    v = sp.expand(sp.radsimp(v))
    if v.has(sp.cos) or v.has(sp.sin):
        raise _Unread("a cosine that does not reduce")
    if v.has(*alphabet.turn_atoms()) or v.has(sp.log) or v.has(sp.exp) or v.has(alphabet.e_exact()):
        return "transcendental", TRANSCENDENTAL_AT, ""
    if v.is_Integer:
        return "whole", 0 if v in (0, 1) else 1, ""
    if v.is_Rational:
        return "fraction", FRACTION_AT, ""
    qs = set()
    for a in v.atoms(sp.Pow):
        if not (a.base.is_Rational and a.exp.is_Rational and a.exp.q == 2):
            raise _Unread(f"not a square root of a fraction: {a}")
        b = sp.Rational(a.base)
        qs.add(_squarefree(int(b.p * b.q)))
    if not qs or v.free_symbols:
        raise _Unread(f"not read: {v}")
    births = [first_storey(q) for q in qs]
    if None in births:
        return "quadratic surd", None, f"sqrt {sorted(qs)}: built by no storey up to E{TOP}"
    return "quadratic surd", max(births), f"sqrt {sorted(qs)}"      # every real sqrt q comes after the first fraction


def first_storey(q: int) -> int | None:
    """the storey where sqrt q is born, each storey alone, up to the sheet's last (first_numbers.birth, the one rule)"""
    return F.birth(q, TOP)


@lru_cache(maxsize=None)
def _stretch(n: int) -> float:
    return S.stretch_exact(n)


def _unbrace(tex: str) -> str:
    """a number the package wrote (cheatsheet.fill sets it in braces, {14}) read as the plain number; the braces of a
    command's argument (\\frac{9}{40}, \\sqrt{2}, 2^{-120}) stay"""
    return re.sub(r"(?<![\\A-Za-z0-9^_}])\{(-?\d+(?:\.\d+)?)\}", r"\1", tex)


def cell_numbers(cell: tuple[str, str], text: str = "") -> tuple[list[Number], list[tuple[str, str]]]:
    """the blue constants of a cell (mathematics, constants) as numbers, and the pieces that cannot be read, each with
    why; text is the cell's whole LaTeX (a decimal the cell compares with data is measured)"""
    constants = _unbrace(cell[1])
    put_in = r"^\dagger" in constants
    cue = any(w in text for w in MEASURED_WORDS)
    nums: list[Number] = []
    unread: list[tuple[str, str]] = []
    for piece in blue_pieces(constants):
        lhs, rhs = (piece.rsplit("=", 1) if "=" in piece else ("", piece))
        if rhs.startswith(r"\times"):
            rhs = rhs[len(r"\times"):]
        if not re.search(r"\d|\\pi|\\varphi|\\phi", rhs):
            nums.append(Number(piece, "symbol only", None, None))
            continue
        bare = re.fullmatch(r"-?\d+\.\d+", rhs) is not None
        lam = re.fullmatch(r"\\lambda_\{?(\d+)\}?", lhs)
        if bare and lam:
            n, digits = int(lam.group(1)), len(rhs.split(".")[1])
            if put_in:
                nums.append(Number(rhs, "measured", sp.Rational(rhs), None, "put in"))
            elif n >= 10 and abs(_stretch(n) - float(rhs)) <= 0.5 * 10 ** -digits:
                nums.append(Number(rhs, "algebraic", sp.Rational(rhs), n, f"the stretch lambda_{n}, a Salem number"))
            else:
                unread.append((piece, f"lambda_{n} = {rhs} is not the package's stretch"))
            continue
        if bare and lhs:
            try:
                v, dec = _parse(lhs)
                if not dec:
                    kind, birth, detail = _kind(v)
                    nums.append(Number(lhs, "measured" if put_in else kind, v, None if put_in else birth, detail))
                    continue
            except (_Unread, ZeroDivisionError, TypeError):
                pass
        for el, pm in _elements(rhs):
            if bare or re.fullmatch(r"-?\d+\.\d+", el):
                if put_in or cue:
                    nums.append(Number(el, "measured", sp.Rational(el), None, "put in" if put_in else "compared with data"))
                else:
                    unread.append((el, "a rounded decimal"))
                continue
            try:
                v, dec = _parse(el)
                if dec:
                    raise _Unread("a decimal inside an expression")
                kind, birth, detail = _kind(v)
            except (_Unread, ZeroDivisionError, TypeError) as e:
                if put_in:
                    nums.append(Number(el, "measured", None, None, "put in"))
                else:
                    unread.append((el, str(e) or type(e).__name__))
                continue
            if put_in:
                kind, birth, detail = "measured", None, "put in"
            nums.append(Number(el, kind, v, birth, detail))
            if pm and v != 0:
                nums.append(Number(el[1:] if el.startswith("-") else "-" + el, kind, -v, birth, detail))
    return nums, unread


def _key(n: Number):
    return (n.kind, None if n.value is None else round(float(sp.N(n.value, 30)), 12), n.text if n.value is None else "")  # number: 30 digits for sympy's N


# ---- a storey's own numbers ---------------------------------------------------------------------------------------

def _lcm(xs) -> int:
    out = 1
    for x in xs:
        out = out * x // gcd(out, x)
    return out


def _born_values() -> dict[str, sp.Expr]:
    """the named numbers of first_numbers.NUMBERS that a storey builds (sqrt5 = 2 phi - 1)"""
    return {"1/2": sp.Rational(1, 2), "phi": alphabet.phi_exact(), "sqrt5": 2 * alphabet.phi_exact() - 1,
            "sqrt2": sp.sqrt(2), "sqrt3": sp.sqrt(3), "sqrt6": sp.sqrt(6), "sqrt15": sp.sqrt(15)}


@lru_cache(maxsize=None)
def own_numbers(n: int) -> frozenset[float]:
    """the numbers the package computes for E_n itself (absolute values, rounded to 12 places); its clocks' numbers
    zeta_d^k + zeta_d^-k and their halves (2 cos and cos of k/d of the turn through the modem) exact from the clocks
    (first_numbers.clock_cosine), with no turn read"""
    vals: set = {0, 1}
    if n:
        det, inert = S.det_exact(n), S.inertia(n)
        vals |= {n, det, *inert}
        if n >= REFLECTIONS:
            vals.add(inert[0] - RANK)                                   # the directions beside E8
        if n <= RANK:
            h = S.coxeter_order(n)
            vals |= {S.group_order(n), h, n * h // 2, F.largest_eigenvalue(n)}
        clocks = [d for d in S.clocks(n) if d > 1]
        if clocks:
            L = _lcm(clocks)
            vals.add(L)
            for d in clocks:
                for k in range(1, d):
                    if gcd(k, d) == 1:
                        vals |= {k * L // d, F.clock_cosine(k, d) / 2, F.clock_cosine(k, d)}
        vals |= {sp.sqrt(q) for q in S.real_quadratics(n)}
        vals |= {sp.sqrt(q) for q in range(2, 400) if _squarefree(q) == q and first_storey(q) == n}
        vals |= {v for k, v in _born_values().items() if F.NUMBERS[k][0] == f"E{n}"}
        if n == FRACTION_AT:
            vals.add(sp.Rational(1, 2))
    return frozenset(round(abs(float(sp.N(v, 30))), 12) for v in vals)  # number: 30 digits for sympy's N


# ---- the audit ----------------------------------------------------------------------------------------------------

class CellPlace(NamedTuple):
    row: str
    column: str
    vector: Vec | None
    storey: int | None
    corner: dict
    constants: str
    numbers: tuple
    unread: tuple
    dropped_duplicates: int
    source: str                            # own (cheatsheet.py) or run table (sheets/cells)


class OutOfOrder(NamedTuple):
    row: str
    column: str
    text: str
    kind: str
    birth: int | None                      # None: built by no storey up to E16
    storey: int


class NoAnchor(NamedTuple):
    row: str
    column: str
    text: str
    kind: str
    in_holon_row: bool                     # the same number stands in the row's holon or holons cell


class Audit(NamedTuple):
    cells: list
    out_of_order: list
    no_anchor: list
    per_row: dict
    per_column: dict
    unread: list
    counts: dict


def _raw(row: str, key: str, n: int | None) -> str:
    """every LaTeX the sheet holds for a cell (its words included)"""
    out = []
    for src in (C.BIG_ROWS.get(row), C.ROWS.get(row), C.CONSTANTS.get(row)):
        x = (src or {}).get(key)
        if isinstance(x, tuple):
            out.append(x[0])
    if n is not None and row in C.UNITS_QUANTITIES and C.UNITS[n].get(row):
        out.append(C.UNITS[n][row][0])
    if (row, key) in C.EXTRA:
        out.append(C.EXTRA[row, key][0])
    return C.fill(" ".join(out))                                       # as drawn: the pointers filled


def _storey_column(key: str) -> bool:
    return re.fullmatch(r"E\d+", key) is not None


@alphabet.turn_cache(maxsize=1)
def audit() -> Audit:
    rows, cols = big_rows(), C.BIG_COLUMNS
    cells, ooo, noa, unread_all = [], [], [], []
    filled = cannot = open_ = 0
    per_row = {r: {"cells": 0, "numbers": 0} for r in rows}
    per_col = {k: {"cells": 0, "numbers": 0} for k, _, _ in cols}
    read: dict[tuple[str, str], list[Number]] = {}
    for r in rows:
        rv = row_vector(r).vector
        for k, n, _ in cols:
            c = C.big_cell(r, k, n)
            if c is None:
                open_ += 1
                continue
            if c == ("---", ""):
                cannot += 1
                continue
            filled += 1
            nums, unread = cell_numbers(c, _raw(r, k, n))
            seen, kept = set(), []
            for x in nums:
                if _key(x) not in seen:
                    seen.add(_key(x))
                    kept.append(x)
            read[r, k] = kept
            place = column_place(k)
            own = C._big_cell_own(r, k, n)
            cells.append(CellPlace(r, k, rv, place.storey, place.corner, c[1], tuple(kept), tuple(unread),
                                   len(nums) - len(kept), "own" if own is not None else "run table"))
            unread_all += [(r, k, t, why) for t, why in unread]
            counted = [x for x in kept if x.kind != "symbol only"]
            per_row[r]["cells"] += 1
            per_col[k]["cells"] += 1
            per_row[r]["numbers"] += len(counted)
            per_col[k]["numbers"] += len(counted)
    for cp in cells:
        s = cp.storey
        if s is None:
            continue
        holon = {round(abs(float(sp.N(x.value, 30))), 12) for kk in ("holon", "holons") for x in read.get((cp.row, kk), [])  # number: 30 digits for sympy's N
                 if x.value is not None}
        for x in cp.numbers:
            if x.kind in ("measured", "symbol only"):
                continue
            if x.birth is None or x.birth > s:
                ooo.append(OutOfOrder(cp.row, cp.column, x.text, x.kind, x.birth, s))
                continue
            if not _storey_column(cp.column):
                continue
            if x.kind == "algebraic" and x.birth == s:
                continue
            val = round(abs(float(sp.N(x.value, 30))), 12)  # number: 30 digits for sympy's N
            if val not in own_numbers(s):
                noa.append(NoAnchor(cp.row, cp.column, x.text, x.kind, val in holon))
    counts = {"rows": len(rows), "columns": len(cols), "filled": filled, "cannot be": cannot, "open": open_,
              "numbers": sum(v["numbers"] for v in per_row.values()), "out of order": len(ooo),
              "no anchor": len(noa), "unread": len(unread_all)}
    return freeze(Audit(cells, ooo, noa, per_row, per_col, unread_all, counts))
