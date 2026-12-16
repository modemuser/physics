"""The eleven kinematical algebras and the axes of the cube as three points (run 2546). Exact (sympy).

Ten generators: rotations J_i, boosts K_i, translations P_i, time H (i = 1, 2, 3). Rotations act as usual,
[J_i, J_j] = e_ijk J_k, [J_i, K_j] = e_ijk K_k, [J_i, P_j] = e_ijk P_k, [J_i, H] = 0, and a kinematical algebra
(space isotropic, parity and time reversal automorphisms; Bacry and Levy-Leblond 1968) has five more brackets

    [K_i, K_j] = alpha e_ijk J_k   [K_i, P_j] = beta delta_ij H   [K_i, H] = gamma P_i
    [H, P_i]   = delta K_i         [P_i, P_j] = eps e_ijk J_k

Jacobi fixes alpha = -beta gamma and eps = -beta delta, so (beta, gamma, delta) is the algebra; it is also the
algebra's 1+1 part span(K_1, P_1, H), which closes. Two algebras are one kinematics when a rescaling K -> aK, P -> bP,
H -> hH carries one to the other: the class is the zero pattern of (beta, gamma, delta) with the signs of the
products of the nonzero ones. Boosts are non-compact iff beta gamma >= 0 ((ad K_1)^2 = beta gamma on span(H, P_1)).
That leaves eleven: the vertices of the cube of contractions of de Sitter and anti de Sitter.

    table(alpha, beta, gamma, delta, eps)  the brackets of the ten generators
    jacobi_defects(t), jacobi_fixes()      Jacobi checked; alpha and eps solved from it
    cayley_klein(g4, g0, g1)               so(g), g = diag(g4, g0, g1, g1, g1) on (X4, t, x), as 5x5 matrices
    contract(p, vertex)                    the Inonu-Wigner limit at a vertex of the cube (space-time, speed-space,
                                           speed-time)
    kind, name, ELEVEN, REPRESENTATIVE     the classes and their names
    physical(c, R, sigma, frame)           the brackets in units: K the boost by a speed v ("v") or by b = v/c^2 ("b")
    c_axis(), R_AXIS, r_limits(end)        the three points of each axis
    swap, swap_is_isomorphism, DUALITY     x -> 1/x: time and space exchanged (H <-> P in 1+1)
    LIMITS                                 what sits at 0 and infinity of c, R, hbar, G, k_B, and on what it rests
"""
from __future__ import annotations

from itertools import product
from typing import Iterable

import sympy as sp

GENERATORS = ("J1", "J2", "J3", "K1", "K2", "K3", "P1", "P2", "P3", "H")
ONE_PLUS_ONE = ("K1", "P1", "H")
BETA, GAMMA, DELTA = sp.symbols("beta gamma delta", real=True)
_ALPHA, _EPS = sp.symbols("alpha eps", real=True)

Table = dict[tuple[str, str], dict[str, sp.Expr]]
Params = tuple[sp.Expr, sp.Expr, sp.Expr, sp.Expr, sp.Expr]


def _eps3(i: int, j: int, k: int) -> int:
    return int(sp.LeviCivita(i, j, k))


def table(alpha, beta, gamma, delta, eps) -> Table:
    """Every ordered pair of generators -> its bracket as {generator: coefficient} (zero entries dropped)."""
    t: Table = {(x, y): {} for x in GENERATORS for y in GENERATORS}

    def put(x: str, y: str, z: str, v) -> None:
        v = sp.sympify(v)
        if v != 0:
            t[(x, y)][z] = t[(x, y)].get(z, 0) + v
            t[(y, x)][z] = t[(y, x)].get(z, 0) - v

    for i, j, k in product((1, 2, 3), repeat=3):
        e = _eps3(i, j, k)
        if e == 0:
            continue
        put(f"J{i}", f"J{j}", f"J{k}", sp.Rational(e, 2))   # each unordered pair visited twice
        put(f"J{i}", f"K{j}", f"K{k}", e)
        put(f"J{i}", f"P{j}", f"P{k}", e)
        put(f"K{i}", f"K{j}", f"J{k}", sp.Rational(e, 2) * alpha)
        put(f"P{i}", f"P{j}", f"J{k}", sp.Rational(e, 2) * eps)
    for i in (1, 2, 3):
        put(f"K{i}", f"P{i}", "H", beta)
        put(f"K{i}", "H", f"P{i}", gamma)
        put("H", f"P{i}", f"K{i}", delta)
    return {k: {z: c for z, c in v.items() if sp.simplify(c) != 0} for k, v in t.items()}


def bracket(t: Table, u: dict[str, sp.Expr], v: dict[str, sp.Expr]) -> dict[str, sp.Expr]:
    out: dict[str, sp.Expr] = {}
    for x, a in u.items():
        for y, b in v.items():
            for z, c in t[(x, y)].items():
                out[z] = out.get(z, 0) + a * b * c
    return {z: c for z, c in out.items() if sp.simplify(c) != 0}


def jacobi_defects(t: Table, gens: Iterable[str] = GENERATORS) -> list[tuple[str, str, str, dict]]:
    g = list(gens)
    bad = []
    for a in range(len(g)):
        for b in range(a + 1, len(g)):
            for c in range(b + 1, len(g)):
                x, y, z = ({g[a]: 1}, {g[b]: 1}, {g[c]: 1})
                s: dict[str, sp.Expr] = {}
                for p, q, r in ((x, y, z), (y, z, x), (z, x, y)):
                    for w, v in bracket(t, p, bracket(t, q, r)).items():
                        s[w] = s.get(w, 0) + v
                s = {w: sp.expand(v) for w, v in s.items() if sp.expand(v) != 0}
                if s:
                    bad.append((g[a], g[b], g[c], s))
    return bad


def jacobi_fixes() -> tuple[sp.Expr, sp.Expr]:
    """alpha and eps as Jacobi forces them, from symbolic (beta, gamma, delta)."""
    eqs = {v for *_, s in jacobi_defects(table(_ALPHA, BETA, GAMMA, DELTA, _EPS)) for v in s.values()}
    sol = sp.solve(list(eqs), [_ALPHA, _EPS], dict=True)
    assert len(sol) == 1
    return sp.simplify(sol[0][_ALPHA]), sp.simplify(sol[0][_EPS])


def full(beta, gamma, delta) -> Params:
    return (-beta * gamma, beta, gamma, delta, -beta * delta)


def patterns() -> list[tuple[int, int, int]]:
    return list(product((-1, 0, 1), repeat=3))


def closes(t: Table, gens: Iterable[str]) -> bool:
    g = set(gens)
    return all(set(t[(x, y)]) <= g for x in g for y in g)


def is_automorphism(t: Table, signs: dict[str, int]) -> bool:
    s = {x: signs.get(x, 1) for x in GENERATORS}
    return all({z: s[z] * c for z, c in t[(x, y)].items()} == {z: s[x] * s[y] * c for z, c in t[(x, y)].items()}
               for x in GENERATORS for y in GENERATORS)


# ---- so(g) as 5x5 matrices: de Sitter and anti de Sitter ----
_IDX = {"X4": 0, "t": 1, "x1": 2, "x2": 3, "x3": 4}


def _m(a: int, b: int, g) -> sp.Matrix:
    m = sp.zeros(5, 5)
    m[a, b], m[b, a] = g[b], -g[a]
    return m


def cayley_klein(g4, g0, g1) -> Params:
    """so(g) for g = diag(g4, g0, g1, g1, g1) on (X4, t, x1..x3): H = M_(X4,t), P_i = M_(X4,x_i), K_i = M_(t,x_i),
    J_i = M_(x_j,x_k); M_ab = E_ab g_b - E_ba g_a. All g nonzero. The brackets are read off the matrices and checked
    to be the table of the returned (alpha, .., eps) in full."""
    g = [sp.sympify(g4), sp.sympify(g0), sp.sympify(g1), sp.sympify(g1), sp.sympify(g1)]
    gens = {"H": _m(0, 1, g), "J1": _m(3, 4, g), "J2": _m(4, 2, g), "J3": _m(2, 3, g)}
    for i in (1, 2, 3):
        gens[f"P{i}"], gens[f"K{i}"] = _m(0, 1 + i, g), _m(1, 1 + i, g)
    pairs = [(a, b) for a in range(5) for b in range(a + 1, 5)]

    def br(x: str, y: str) -> dict[str, sp.Expr]:
        m, out = gens[x] * gens[y] - gens[y] * gens[x], {}
        for n, w in gens.items():          # each generator fills one pair (a, b) above the diagonal
            (a, b), = [(a, b) for a, b in pairs if w[a, b] != 0]
            c = sp.simplify(m[a, b] / w[a, b])
            if c != 0:
                out[n] = c
        return out

    j = br("J1", "J2")["J3"]          # g1 times a sign; normalise rotations to [J1, J2] = J3
    for n in ("J1", "J2", "J3"):
        gens[n] = gens[n] / j
    p = (br("K1", "K2").get("J3", 0), br("K1", "P1").get("H", 0), br("K1", "H").get("P1", 0),
         br("H", "P1").get("K1", 0), br("P1", "P2").get("J3", 0))
    p = tuple(sp.simplify(v) for v in p)
    t = table(*p)
    assert all({z: sp.simplify(c) for z, c in br(x, y).items()} == t[(x, y)] for x in GENERATORS for y in GENERATORS)
    return p  # type: ignore[return-value]


def rescale(p: Params, a, b, h) -> Params:
    """New generators K' = aK, P' = bP, H' = hH (J fixed)."""
    al, be, ga, de, ep = p
    return (a**2 * al, a * b * be / h, a * h * ga / b, h * b * de / a, b**2 * ep)


# ---- the cube of contractions ----
CUBE_VERTICES = tuple(product((0, 1), repeat=3))   # (space-time, speed-space, speed-time)


def contract(p: Params, vertex: tuple[int, int, int]) -> Params:
    """Inonu-Wigner: K, P, H scaled by e^nK, e^nP, e^nH with nK = v2 + v3, nP = v1 + v2, nH = v1 + v3; e -> 0 keeps
    the brackets of power zero (no power is negative)."""
    v1, v2, v3 = vertex
    nk, np_, nh = v2 + v3, v1 + v2, v1 + v3
    powers = (2 * nk, nk + np_ - nh, nk + nh - np_, nh + np_ - nk, 2 * np_)
    assert min(powers) >= 0
    return tuple(c if n == 0 else sp.Integer(0) for c, n in zip(p, powers))  # type: ignore[return-value]


def _sgn(x) -> int:
    return int(sp.sign(sp.simplify(x)))


def kind(beta, gamma, delta) -> tuple[int, ...]:
    """The class up to rescaling: which of beta, gamma, delta vanish, and the signs of their products."""
    return (int(beta != 0), int(gamma != 0), int(delta != 0),
            _sgn(beta * gamma), _sgn(gamma * delta), _sgn(beta * delta))


def boosts_noncompact(beta, gamma, delta=None) -> bool:
    return _sgn(beta * gamma) >= 0


def time_square(beta, gamma, delta) -> int:
    """The sign of (ad H)^2 on span(K_1, P_1): -gamma delta. Positive: time translations expand (real exponents);
    negative: they oscillate."""
    return _sgn(-gamma * delta)


_VERTEX_NAMES = {(0, 0, 0): ("de Sitter", "anti de Sitter"), (1, 0, 0): ("Poincare",) * 2,
                 (0, 1, 0): ("Newton-Hooke expanding", "Newton-Hooke oscillating"),
                 (0, 0, 1): ("para-Poincare (dS)", "para-Poincare (AdS)"), (1, 1, 0): ("Galilei",) * 2,
                 (1, 0, 1): ("Carroll",) * 2, (0, 1, 1): ("para-Galilei",) * 2, (1, 1, 1): ("static",) * 2}


def _names() -> dict[tuple[int, ...], str]:
    out: dict[tuple[int, ...], str] = {}
    for s, sigma in enumerate((1, -1)):
        p = cayley_klein(sigma, -1, 1)
        for v in CUBE_VERTICES:
            k, n = kind(*contract(p, v)[1:4]), _VERTEX_NAMES[v][s]
            assert out.get(k, n) == n, (k, n, out.get(k))
            out[k] = n
    return out


_TABLES_CACHE: dict[str, object] | None = None


def _tables() -> dict[str, object]:
    global _TABLES_CACHE
    if _TABLES_CACHE is None:
        name_of_kind = _names()
        kind_of = {n: k for k, n in name_of_kind.items()}
        eleven = sorted(set(name_of_kind.values()))
        rep: dict[tuple[int, ...], tuple[int, int, int]] = {}
        for _p in patterns():
            rep.setdefault(kind(*_p), _p)
        duality = {n: name_of_kind.get(kind(*swap(*rep[kind_of[n]]))) for n in eleven}
        _TABLES_CACHE = {
            "NAME_OF_KIND": name_of_kind,
            "KIND_OF": kind_of,
            "ELEVEN": eleven,
            "REPRESENTATIVE": rep,
            "DUALITY": duality,
        }
    return _TABLES_CACHE


def __getattr__(name: str):
    tables = _tables()
    if name in tables:
        return tables[name]
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def name(beta, gamma, delta) -> str | None:
    """The kinematics' name, None for the three with compact boosts (so(5), so(4,1) with compact boosts, iso(4))."""
    return _tables()["NAME_OF_KIND"].get(kind(beta, gamma, delta))


# ---- in units: the c axis ----
def physical(c, R, sigma: int, frame: str = "v") -> Params:
    """so(g) for g = diag(sigma, -c^2, 1, 1, 1) (sigma = +1 de Sitter, -1 anti de Sitter, radius R) with K the boost by
    a speed (frame "v": dt = -x/c^2, dx = -t) or by b = v/c^2 (frame "b", K_b = c^2 K_v: dt = -x), P and H the
    translations (M/R). R = oo: the flat limit."""
    cs, rs = sp.symbols("c_ R_", positive=True)
    p = rescale(cayley_klein(sigma, -cs**2, 1), -1 / cs**2, 1 / rs, 1 / rs)
    if frame == "b":
        p = rescale(p, cs**2, 1, 1)
    p = tuple(sp.simplify(v.subs(cs, c)) for v in p)
    if R == sp.oo:
        return tuple(sp.limit(v, rs, sp.oo) for v in p)  # type: ignore[return-value]
    return tuple(sp.simplify(v.subs(rs, R)) for v in p)  # type: ignore[return-value]


def _limit(p: Iterable[sp.Expr], s: sp.Symbol, end) -> tuple[sp.Expr, ...]:
    return tuple(sp.limit(v, s, end, "+" if end == 0 else "-") for v in p)


def c_axis() -> dict[str, dict]:
    """The three points of the c axis, flat and curved. c -> infinity at fixed v and fixed time radius tau = R/c;
    c -> 0 at fixed b = v/c^2 and fixed R."""
    c, tau, R = sp.symbols("c tau R", positive=True)
    out = {}
    for label, sigma in (("flat", 0), ("dS", 1), ("AdS", -1)):
        s = sigma or 1
        if sigma == 0:
            at_inf = _limit(physical(c, sp.oo, s), c, sp.oo)
            at_one = physical(1, sp.oo, s)
            at_zero = _limit(physical(c, sp.oo, s, "b"), c, 0)
        else:
            at_inf = _limit(physical(c, c * tau, s), c, sp.oo)
            at_one = physical(1, 1, s)
            at_zero = _limit(physical(c, R, s, "b"), c, 0)
        out[label] = {0: name(*at_zero[1:4]), 1: name(*at_one[1:4]), sp.oo: name(*at_inf[1:4])}
    return out


def f2_point(n: str) -> tuple[int, int]:
    """Which of [K, P] (beta) and [K, H] (gamma) survive: a nonzero vector of F2^2 on the c axis."""
    k = _tables()["KIND_OF"][n]
    return (k[0], k[1])


def u_of_x(x) -> sp.Expr:
    """The modem's u = tanh(phi) of x = e^(2 phi): u = (x - 1)/(x + 1); 0, 1, oo go to -1, 0, 1."""
    if x == sp.oo:
        return sp.Integer(1)
    return sp.simplify((sp.sympify(x) - 1) / (sp.sympify(x) + 1))


# ---- x -> 1/x: time and space exchanged ----
def swap(beta, gamma, delta) -> tuple[sp.Expr, sp.Expr, sp.Expr]:
    """H <-> P_1 in the 1+1 part: [K, P] = beta H, [K, H] = gamma P, [H, P] = delta K become (gamma, beta, -delta)."""
    return (gamma, beta, -delta)


def swap_is_isomorphism(beta, gamma, delta) -> bool:
    """phi: K1 -> K1, P1 -> H, H -> P1 carries the 1+1 algebra (beta, gamma, delta) onto (gamma, beta, -delta):
    phi([X, Y]_A) = [phi X, phi Y]_B for every pair."""
    a, b = table(*full(beta, gamma, delta)), table(*full(*swap(beta, gamma, delta)))
    phi = {"K1": "K1", "P1": "H", "H": "P1"}
    return all({phi[z]: c for z, c in a[(x, y)].items()} == b[(phi[x], phi[y])]
               for x in ONE_PLUS_ONE for y in ONE_PLUS_ONE)


# (DUALITY is exposed lazily via __getattr__)


def centre_dim(t: Table, gens: Iterable[str] = GENERATORS) -> int:
    g = list(gens)
    rows = []
    for y in g:
        for z in GENERATORS:
            rows.append([t[(x, y)].get(z, 0) for x in g])
    return len(g) - sp.Matrix(rows).rank()


def boost_on_translations(t: Table, i: int) -> sp.Matrix:
    """ad K_i on span(H, P_1, P_2, P_3), columns the images."""
    basis = ("H", "P1", "P2", "P3")
    return sp.Matrix([[t[(f"K{i}", y)].get(z, 0) for y in basis] for z in basis])


# ---- the curvature axis ----
def r_limits(end) -> set[str]:
    """Limits R -> end of de Sitter in units (c = 1), translations P, H rescaled by R^n (n = -3..3), boosts and
    rotations fixed; a limit counts when every bracket stays finite."""
    R = sp.symbols("R", positive=True)
    p = physical(1, R, 1)
    out = set()
    for n in range(-3, 4):
        q = _limit(rescale(p, 1, R**n, R**n), R, end)
        if all(v.is_finite for v in q):
            out.add(name(*q[1:4]))
    return out


R_AXIS = {s: name(*physical(1, sp.oo if s == 0 else 1, s or 1)[1:4]) for s in (-1, 0, 1)}


# ---- what sits at 0 and infinity of each constant ----
_STATUSES = ("computed", "literature, checked", "literature, from memory", "open")
LIMITS: dict[str, dict] = {
    "c": {
        0: ("Carroll: [K, P] = H stays, [K, H] -> 0; light cones close, a body moves only along time; with curvature "
            "para-Poincare at fixed R", "computed",
            "c_axis(); Levy-Leblond 1965 (from memory); Duval, Gibbons, Horvathy, Zhang 2014, arXiv:1402.0657 (checked)"),
        sp.oo: ("Galilei: [K, H] = P stays, [K, P] -> 0; absolute time; with curvature Newton-Hooke at fixed R/c",
                "computed", "c_axis(); Bacry, Levy-Leblond 1968, doi:10.1063/1.1664490 (checked)"),
    },
    "R": {
        0: ("no kinematics: [H, P] and [P, P] grow as 1/R^2; with P, H in units of R it is de Sitter again: the axis "
            "has the signs of 1/R^2 (AdS, flat, dS) as its three points", "computed", "r_limits(0), R_AXIS"),
        sp.oo: ("flat: Poincare (the space-time contraction)", "computed", "r_limits(oo), R_AXIS"),
    },
    "hbar": {
        0: ("classical: the Moyal bracket goes to the Poisson bracket", "literature, checked",
            "Moyal 1949, doi:10.1017/s0305004100000487"),
        sp.oo: ("open", "open", ""),
    },
    "G": {
        0: ("flat and decoupled: matter does not curve space-time; the c-G-hbar cube", "literature, checked",
            "Okun 1991, doi:10.1070/pu1991v034n09abeh002475; Okun, arXiv:hep-ph/0112339 (both checked)"),
        sp.oo: ("ultra-local: the strong-coupling limit of general relativity, neighbouring points decouple and the "
                "light cones close: the Carroll limit of the c axis", "literature, checked",
                "Isham 1976, doi:10.1098/rspa.1976.0138; Henneaux, Pilati, Teitelboim 1982, "
                "doi:10.1016/0370-2693(82)91019-x (checked); Henneaux 1979 (from memory)"),
    },
    "k_B": {
        0: ("thermodynamics without fluctuations: <dS^2> = k_B C_p -> 0", "literature, from memory",
            "Einstein 1910; Landau and Lifshitz, Statistical Physics, section 112"),
        sp.oo: ("open", "open", ""),
    },
}
assert all(s in _STATUSES for ends in LIMITS.values() for _, s, _ in ends.values())
