"""Colour as the quarks' extra motion in Koide's table, and the clock of two (run 2610).

The cells. A lepton of one charge has three cells, its families j (ring places 1, 2, 3); a quark nine, (j, c) with c
its colour slot. The family cycle P is the fused hour on the family weights (observer.particles.koide_table); the colour cycle C
is the hour w^HOUR on the colour slots (observer.particles.rolling_triangle.colour_turn), c -> c + 1 at every family place.

The form. A table on the nine cells commuting with P (x) 1 and 1 (x) C is sum_(a, b) c_ab P^a C^b (the commutant has
dimension 9). On the joint mode v_k (x) y_l (P v_k = z^k v_k, C y_l = z^l y_l, z = spiral(1/3)) its eigenvalue is
sum c_ab z^(ak + bl). The colour-singlet modes (l = 0) see C as 1: there the table is the circulant

    d 1 + c P + conj(c) P^-1,   d = sum_b c_0b,   c = sum_b c_1b,   Q = (1 + 2|c|^2/d^2)/3.

Every eigenvalue is threefold (three colour triplets) when the table is a function of one family-moving step P C^b.

The steps from the package. The rolling R = w^(DAY/2 + 1) (run 2608) carries the quark cells round an orbit of fifteen
(five places by three colours) and the lepton cells round an orbit of five. Where its triangle clicks onto the three
family places its corners are (1, c), (2, c + 1), (3, c + 2): the orbits of the joint step P (x) C. Its first return to
the family cells is one cycle of nine for the quarks (cube 1 (x) C^2) and P for the leptons.

The events of two (CRY-664, run 2609) round a step g: each pair (x, g x) of an orbit at half share s = 1/sqrt2, the
rest of the orbit idle; round an orbit of n they sum to (n - 2) 1 + s (u g + conj(u) g^-1). The tables:

    family   the events round P (x) 1                    (each colour on its own)
    joint    the events round P (x) C                    (the rolling's triangle at its clicks)
    both     the mean of family and joint
    nine     the events round the rolling's first return (a nine-gon, n - 2 = 7)

and two views of a nine-cell table as a family table: the colour singlet (its restriction to family (x) (1, 1, 1)/sqrt3,
an invariant subspace, so its eigenvalues are eigenvalues of the table) and the colour average (the partial trace over
colour over three, an average and no spectrum of the table). On the singlet family, joint and both give exactly the
lepton circulant d = 1, c = s u: moving through colour adds nothing to |c|/d = 1/sqrt2. For any mean of family-moving
steps the singlet's |c|/d is s |mean of the phases| <= s.

The phase per family step, three rules from the package's counts: tick, the side product sigma_e sigma_o at the
sector's side |u| (run 2609); shared, that over the clocks the joint step advances (family and colour: 2; leptons 1);
rolling, that times the rolling steps of one family loop over the steps of the cell's own orbit (5/15 quarks, 5/5
leptons).

The clock of two (F6). The tick is 1 + w_2 + w_3 + w_5 on the eight directions. w^(DAY/2) is the clock of two alone: the
reflection in the W root. It fixes every right-handed root and exchanges the doublet's members. The hand
<a, (w - w^-1) b> has no part on it (w = w^-1 = -1 there): on every Dirac entry the hand is the clock of five's. In the
lifted tick its sign is +1 on u, u^c and -1 on d, d^c, e, e^c. The day is unchanged by it; its odd ticks are its image
of the even ticks; the Dirac tables sit on the even ticks, and each right-handed row joins the doublet pair's mode of
its own sign. The cycle invariant chi = -1 does not follow that sign.

Measured triples enter only in one_scale_ratios and asks, which no table reads.
"""
from __future__ import annotations

import math
from collections import Counter
from collections.abc import Mapping
from fractions import Fraction
from functools import lru_cache

import numpy as np
import sympy as sp
from numpy.typing import NDArray

from physics.math import alphabet
from physics.math import kind as P
from physics.cache import freeze
from physics.math.e8 import ROOTS, act, inner
from physics.modem.modulation import two_ticks as T
from physics.machine.tick import DAY
from physics.observer.particles import rolling_triangle as RT
from physics.modem.modulation import ramanujan
from physics.observer.particles import family_ladder as FL
from physics.modem.screen import feynman
from physics.observer.particles import hand_pairing as HP
from physics.observer.particles import koide_table as K
from physics.observer.particles import masses as Ms
from physics.data import pdg as PM
from physics.observer.particles import mixing as X
from physics.observer.particles import quark_angle as QA
from physics.observer import dictionary

FAMILIES = X.FAMILIES
COLOURS = X.COLOURS
SECTORS = ("leptons", "down", "up")
QUARKS = ("down", "up")
BRANCHES = HP.BRANCHES
TABLES = ("family", "joint", "both", "nine")
PHASES = ("tick", "shared", "rolling")
VIEWS = ("singlet", "average")
CLOCK_PARTS = (1, *T.CLOCKS)                   # the steady line and the clocks of two, three, five
DEGENERATE_TOL = 10 ** -9
REL_STEP = 10 ** -6                      # the linear step for propagating the PDG errors


# ---- the cells and the steps ------------------------------------------------------------------------------------------

def cells(sector: str) -> tuple[tuple[int, int | None], ...]:
    if sector == "leptons":
        return tuple((j, None) for j in FAMILIES)
    return tuple((j, c) for j in FAMILIES for c in COLOURS)


def _index(sector: str) -> dict:
    return {x: k for k, x in enumerate(cells(sector))}


def cell_root(sector: str, j: int, c: int | None):
    """The one-place root of a cell: the quark doublet's member of the sector's charge, the lepton's right-handed e."""
    if sector == "leptons":
        return RT.one_place_root("leptons", j).root
    return FL.doublet(sector, j, c).root


def _cell_of(sector: str, root) -> tuple[int, int | None]:
    p = P.particle(root)
    (place,) = p.places
    return place, (None if sector == "leptons" else X.colour_of(p))


def _perm(sector: str, image: dict) -> sp.Matrix:
    idx = _index(sector)
    n = len(idx)
    M = sp.zeros(n, n)
    for x, y in image.items():
        M[idx[y], idx[x]] = 1
    return M


def _next_family(j: int) -> int:
    Pf = K.family_cycle()
    (k,) = [i + 1 for i in range(len(FAMILIES)) if Pf[i, j - 1]]
    return k


def family_step(sector: str) -> sp.Matrix:
    """P (x) 1: (j, c) -> (w* j, c)."""
    return _perm(sector, {(j, c): (_next_family(j), c) for j, c in cells(sector)})


@lru_cache(maxsize=None)
def _colour_images(sector: str) -> tuple:
    out = {}
    for j, c in cells(sector):
        out[(j, c)] = _cell_of(sector, act(RT.colour_turn(), cell_root(sector, j, c)))
    return tuple(out.items())


def colour_step(sector: str) -> sp.Matrix:
    """The hour w^HOUR on the cells: 1 (x) C for the quarks."""
    return _perm(sector, dict(_colour_images(sector)))


def colour_cycle() -> sp.Matrix:
    """C on the colour slots, read at the first family's cells."""
    img = dict(_colour_images("down"))
    M = sp.zeros(len(COLOURS), len(COLOURS))
    for c in COLOURS:
        j, c2 = img[(FAMILIES[0], c)]
        M[c2, c] = 1
    return M


@lru_cache(maxsize=None)
def rolling_orbit(sector: str) -> tuple[tuple[int, int | None], ...]:
    """The cells R^t visits from the first family's cell (colour slot COLOURS[0]), t = 0 .. orbit - 1."""
    r0 = cell_root(sector, FAMILIES[0], COLOURS[0])
    out, x = [], r0
    while True:
        out.append(_cell_of(sector, x))
        x = act(RT.rolling(), x)
        if x == r0:
            return tuple(out)


def orbit_length(sector: str) -> int:
    return len(rolling_orbit(sector))


def family_loop_steps(sector: str) -> int:
    """The rolling steps from the first family's place back to it (one roll round the pentagon)."""
    orb = rolling_orbit(sector)
    return next(t for t in range(1, len(orb) + 1) if orb[t % len(orb)][0] == FAMILIES[0])


def _corners(sector: str, s: int) -> tuple:
    orb = rolling_orbit(sector)
    return tuple(orb[(s + d) % len(orb)] for d in range(len(FAMILIES)))


def click_steps(sector: str) -> tuple[int, ...]:
    """The steps of one roll where the triangle's three corners sit on the three family places."""
    return tuple(s for s in range(orbit_length(sector))
                 if {x[0] for x in _corners(sector, s)} == set(FAMILIES))


def joint_step(sector: str) -> sp.Matrix:
    """The rolling's triangle at its clicks: each corner to the next, the last to the first."""
    image = {}
    for s in click_steps(sector):
        cs = _corners(sector, s)
        for k, x in enumerate(cs):
            image[x] = cs[(k + 1) % len(cs)]
    return _perm(sector, image)


def rolling_return(sector: str) -> sp.Matrix:
    """The rolling's first return to the family cells."""
    orb = rolling_orbit(sector)
    n = len(orb)
    image = {}
    for t, x in enumerate(orb):
        if x[0] in FAMILIES:
            image[x] = next(orb[(t + k) % n] for k in range(1, n + 1) if orb[(t + k) % n][0] in FAMILIES)
    return _perm(sector, image)


def permutation_order(M: sp.Matrix) -> int:
    A, n = M, 1
    while A != sp.eye(M.rows):
        A, n = A * M, n + 1
    return n


def steps(sector: str, name: str) -> list[sp.Matrix]:
    return {"family": [family_step(sector)], "joint": [joint_step(sector)],
            "both": [family_step(sector), joint_step(sector)], "nine": [rolling_return(sector)]}[name]


# ---- F1: the form --------------------------------------------------------------------------------------------------

def word(a: int, b: int) -> sp.Matrix:
    """P^a (x) C^b."""
    return sp.kronecker_product(K.family_cycle() ** a, colour_cycle() ** b)


def commutant_basis() -> list[sp.Matrix]:
    """The nullspace of X -> ([X, P (x) 1], [X, 1 (x) C]), as nine-by-nine tables."""
    n = len(cells("down"))
    eye = sp.eye(n)
    gens = (sp.kronecker_product(K.family_cycle(), sp.eye(len(COLOURS))),
            sp.kronecker_product(sp.eye(len(FAMILIES)), colour_cycle()))
    L = sp.Matrix.vstack(*[sp.kronecker_product(A.T, eye) - sp.kronecker_product(eye, A) for A in gens])
    return [sp.Matrix(n, n, lambda i, j, v=v: v[j * n + i]) for v in L.nullspace()]


def commuting_form(c: dict) -> sp.Matrix:
    return sum((c[(a, b)] * word(a, b) for (a, b) in c), sp.zeros(len(cells("down"))))


def colour_mode(l: int) -> sp.Matrix:
    """y_l = (z^(-cl))_c along C's cycle from slot COLOURS[0]: C y_l = z^l y_l."""
    C = colour_cycle()
    order, c = [COLOURS[0]], COLOURS[0]
    while len(order) < len(COLOURS):
        (c,) = [i for i in COLOURS if C[i, c]]
        order.append(c)
    v = [sp.Integer(0)] * len(COLOURS)
    for k, slot in enumerate(order):
        v[slot] = K.spiral_exact(Fraction(-k * l, len(COLOURS)))
    return sp.Matrix(v)


def joint_mode(k: int, l: int) -> sp.Matrix:
    return sp.kronecker_product(K.mode(k), colour_mode(l))


def joint_eigenvalue(c: dict, k: int, l: int) -> sp.Expr:
    return sum(c[(a, b)] * K.spiral_exact(Fraction(a * k + b * l, len(FAMILIES))) for (a, b) in c)


def hermitian_coefficients(x) -> dict:
    """c_ab with c_(-a, -b) = conj(c_ab), from nine real numbers."""
    I = alphabet.i_exact()
    n = len(FAMILIES)
    c, free = {}, iter(x)
    c[(0, 0)] = next(free)
    for (a, b) in ((0, 1), (1, 0), (1, 1), (1, 2)):
        z = next(free) + I * next(free)
        c[(a, b)], c[((-a) % n, (-b) % n)] = z, sp.conjugate(z)
    return c


def singlet_parts(c: dict) -> tuple:
    """(d, c) of the colour singlet's circulant: sum_b c_0b, sum_b c_1b."""
    return (sum(c[(0, b)] for b in COLOURS), sum(c[(1, b)] for b in COLOURS))


def colour_threefold(T_: sp.Matrix) -> bool:
    """Every eigenvalue of the table three times (three colour triplets)."""
    ev = np.sort(np.linalg.eigvalsh(np.array(T_.evalf().tolist(), dtype=complex)))
    n = len(COLOURS)
    groups = [ev[k:k + n] for k in range(0, len(ev), n)]
    return all(np.ptp(g) < DEGENERATE_TOL for g in groups) and \
        all(groups[k + 1][0] - groups[k][-1] > DEGENERATE_TOL for k in range(len(groups) - 1))


# ---- F2: the events of two on the cells -------------------------------------------------------------------------------

def _orbits(g: sp.Matrix) -> list[list[int]]:
    seen, out = set(), []
    for x in range(g.rows):
        if x in seen:
            continue
        orb, y = [x], next(i for i in range(g.rows) if g[i, x])
        while y != x:
            orb.append(y)
            y = next(i for i in range(g.rows) if g[i, y])
        seen |= set(orb)
        out.append(orb)
    return out


def events_table(g: sp.Matrix, delta) -> sp.Matrix:
    """Sum over g's orbits of the events of two on (x, g x) at half share, the rest of the orbit idle."""
    u = K.spiral_exact(sp.sympify(delta) / alphabet.turn_exact())
    s = K.half_share()
    n = g.rows
    total = sp.zeros(n, n)
    for orb in _orbits(g):
        for k, x in enumerate(orb):
            y = orb[(k + 1) % len(orb)]
            E = sp.zeros(n, n)
            for z in orb:
                if z not in (x, y):
                    E[z, z] = 1
            E[x, x], E[x, y], E[y, x], E[y, y] = s, s * sp.conjugate(u), s * u, -s
            total += E
    return total.applyfunc(sp.expand)


def table_at(sector: str, name: str, delta) -> sp.Matrix:
    """The mean, over the construction's steps, of the events round each."""
    st = steps(sector, name)
    return sum((events_table(g, delta) for g in st), sp.zeros(st[0].rows)) / len(st)


def effective(T_: sp.Matrix, sector: str, view: str) -> sp.Matrix:
    """The family table of a cell table: the colour singlet or the colour average (the table itself for leptons)."""
    if sector == "leptons":
        return T_
    n = len(COLOURS)
    if view == "singlet":
        S = sp.kronecker_product(sp.eye(len(FAMILIES)), sp.ones(n, 1) / sp.sqrt(n))
        return (S.H * T_ * S).applyfunc(sp.expand)
    out = sp.zeros(len(FAMILIES))
    for c in COLOURS:
        e = sp.zeros(n, 1)
        e[c] = 1
        S = sp.kronecker_product(sp.eye(len(FAMILIES)), e)
        out += S.T * T_ * S
    return (out / n).applyfunc(sp.expand)


def is_circulant(T_: sp.Matrix) -> bool:
    Pf = K.family_cycle()
    return all(sp.simplify(sp.expand_complex(v)) == 0 for v in (T_ * Pf - Pf * T_))


def q_of_parts(d, c) -> Fraction:
    r = sp.simplify(sp.expand_complex(c * sp.conjugate(c)) / sp.sympify(d) ** 2)
    return Fraction(str(sp.nsimplify((1 + 2 * r) / len(FAMILIES))))


def rise_over_leptons() -> dict[tuple[str, str], sp.Expr]:
    """|c|/d of each circulant effective table (symbolic phase) minus the leptons' s."""
    g = sp.symbols("g", real=True)
    s = K.half_share()
    out = {}
    for name in TABLES:
        for view in VIEWS:
            T_ = effective(table_at("down", name, g), "down", view)
            if not is_circulant(T_):
                continue
            d, c = K.circulant_parts(T_)
            out[(name, view)] = sp.simplify(sp.sqrt(sp.simplify(sp.expand_complex(c * sp.conjugate(c)))) / d) - s
    return out


# ---- F3: the phase ---------------------------------------------------------------------------------------------------

def clocks_advanced(sector: str) -> int:
    """How many of the cell's coordinates (family, colour) the joint step moves."""
    J, idx = joint_step(sector), _index(sector)
    x = cells(sector)[0]
    (y,) = [z for z in cells(sector) if J[idx[z], idx[x]]]
    return sum(1 for a, b in zip(x, y) if a is not None and a != b)


def phase(sector: str, rule: str) -> Fraction:
    d = K.phase(sector)
    if rule == "tick":
        return d
    if rule == "shared":
        return d / clocks_advanced(sector)
    if rule == "rolling":
        return d * Fraction(family_loop_steps(sector), orbit_length(sector))
    raise ValueError(rule)


def table(sector: str, name: str, rule: str) -> sp.Matrix:
    d = phase(sector, rule)
    return table_at(sector, name, sp.Rational(d.numerator, d.denominator))


# ---- F5: the masses -------------------------------------------------------------------------------------------------

@lru_cache(maxsize=None)
def _row(sector: str, name: str, rule: str, view: str) -> Mapping:
    E = effective(table(sector, name, rule), sector, view)
    N = np.array(E.evalf().tolist(), dtype=complex)
    lam = np.sort(np.linalg.eigvalsh(N))
    m = np.sort(lam ** 2)
    circ = is_circulant(E)
    rho = arg = None
    if circ:
        d, c = N[0, 0].real, N[_next_family(FAMILIES[0]) - 1, 0]
        rho, arg = abs(c) / d, float(np.angle(c))
    _, r, delta = QA.koide_parameters(list(lam))
    return freeze({"masses": tuple(m), "ratios": (m[1] / m[0], m[2] / m[1]), "Q": float(np.sum(lam ** 2) / np.sum(lam) ** 2),
                   "r": r, "delta": delta, "circulant": circ, "rho": rho, "arg": arg})


def grid(sector: str) -> dict[tuple[str, str, str], dict]:
    return {(n, r, v): _row(sector, n, r, v) for n in TABLES for r in PHASES for v in VIEWS}


def masses(sector: str, name: str, rule: str, view: str) -> tuple[float, ...]:
    return _row(sector, name, rule, view)["masses"]


def one_scale_ratios(branch: str) -> tuple[tuple[float, float], tuple[float, float]]:
    """((m2/m1, error), (m3/m2, error)) of a measured triple run to one scale, errors propagated linearly from the
    PDG errors (symmetrised)."""
    ids = QA.TRIPLES[branch]
    base = {q: PM.mass(pid).value for pid, q in QA.QUARK.items()}

    def ratios(mq: dict) -> tuple[float, float]:
        run = QA.common_scale_masses(masses=mq)
        m = sorted(run[QA.QUARK[pid]] for pid in ids)
        return m[1] / m[0], m[2] / m[1]

    r0 = ratios(base)
    var = [0.0, 0.0]
    for pid in ids:
        q = QA.QUARK[pid]
        rec = PM.mass(pid)
        sigma = (rec.error_positive + rec.error_negative) / 2
        h = base[q] * REL_STEP
        r1 = ratios(dict(base, **{q: base[q] + h}))
        for k in range(len(var)):
            var[k] += ((r1[k] - r0[k]) / h * sigma) ** 2
    return tuple((r0[k], math.sqrt(var[k])) for k in range(len(var)))


def asks() -> dict[str, tuple[float, float]]:
    """(|c|/d, delta) the measured triples ask at one scale (koide_table.measured_demand): a guide no table reads."""
    return {b: K.measured_demand(b, "common") for s in QUARKS for b in BRANCHES[s]}


# ---- F6: the clock of two ---------------------------------------------------------------------------------------------

def clock_of_two() -> NDArray[np.int64]:
    return np.linalg.matrix_power(T.tick(), T.HALF)


def two_clock_census() -> Counter:
    """(name, fixed as a point) -> count over the 240 roots."""
    w2 = clock_of_two()
    return Counter((dictionary.name(P.particle(r)), act(w2, r) == tuple(r)) for r in ROOTS)


def negated_names() -> dict[str, int]:
    w2 = clock_of_two()
    return dict(Counter(dictionary.name(P.particle(r)) for r in ROOTS if act(w2, r) == tuple(-x for x in r)))


def swaps_doublet_members() -> bool:
    w2 = clock_of_two()
    return all(act(w2, FL.doublet("up", j, c).root) == FL.doublet("down", j, c).root
               and act(w2, FL.doublet("down", j, c).root) == FL.doublet("up", j, c).root
               for j in FAMILIES for c in COLOURS)


@lru_cache(maxsize=1)
def _powers() -> tuple[sp.ImmutableMatrix, ...]:
    w = sp.ImmutableMatrix(T.tick().tolist())
    out = [sp.ImmutableMatrix(sp.eye(w.rows))]
    for _ in range(DAY - 1):
        out.append(w * out[-1])
    return tuple(out)


@lru_cache(maxsize=None)
def clock_projector(d: int) -> sp.ImmutableMatrix:
    """sum_t c_d(t) w^t / DAY: the projector on the tick's clock of d (Ramanujan's sums)."""
    pw = _powers()
    return freeze(sum((ramanujan(d, t) * pw[t] for t in range(DAY)), sp.zeros(pw[0].rows)) / DAY)


def projectors_sum_to_one() -> bool:
    return sum((clock_projector(d) for d in CLOCK_PARTS), sp.zeros(_powers()[0].rows)) == sp.eye(_powers()[0].rows)


def _hand_part(a, b, d: int) -> int:
    pw = _powers()
    v = (pw[1] - pw[-1]) * clock_projector(d) * sp.Matrix(b)
    return inner(tuple(a), tuple(int(x) for x in v))


def _colour0(sector: str) -> int | None:
    return None if sector == "leptons" else COLOURS[0]


def table_hands(sector: str) -> dict[tuple[int, int], int]:
    return FL.table_hands(sector, _colour0(sector))


def table_hand_parts(sector: str) -> dict[int, dict[tuple[int, int], int]]:
    """d -> (i, j) -> the clock d's part of h(family j's doublet, family i's right-handed root)."""
    c = _colour0(sector)
    return {d: {(i, j): _hand_part(FL.doublet(sector, j, c).root, FL.right(sector, i, c).root, d)
                for i in FAMILIES for j in FAMILIES if i != j} for d in CLOCK_PARTS}


@lru_cache(maxsize=1)
def lifted_two() -> NDArray[np.int64]:
    """The lifted tick's w^(DAY/2) on the 240 root vectors."""
    return freeze(np.linalg.matrix_power(feynman.tick(), T.HALF))


def lifted_two_is_an_involution() -> bool:
    S = lifted_two()
    return bool((S @ S == np.eye(len(ROOTS), dtype=S.dtype)).all())


def _image(root) -> tuple[tuple, int]:
    S = lifted_two()
    i = Ms.INDEX[tuple(root)]
    j = int(np.flatnonzero(S[:, i])[0])
    return ROOTS[j], int(S[j, i])


def fixed_root_signs() -> dict[str, set[int]]:
    out: dict[str, set[int]] = {}
    for r in ROOTS:
        img, sgn = _image(r)
        if img == tuple(r):
            out.setdefault(dictionary.name(P.particle(r)), set()).add(sgn)
    return out


@lru_cache(maxsize=1)
def _day_by_parity() -> tuple[NDArray, NDArray]:
    S = feynman.tick().astype(float)
    M = feynman.standing_corners(Ms.standing_higgs()).astype(float)
    parts = [np.zeros_like(M), np.zeros_like(M)]
    A, Ainv = np.eye(len(ROOTS)), np.eye(len(ROOTS))
    for t in range(DAY):
        parts[t % 2] += ramanujan(1, t) * (Ainv @ M @ A)
        A, Ainv = S @ A, Ainv @ S.T
    return freeze((parts[0], parts[1]))


def day_is_two_invariant() -> bool:
    E, O = _day_by_parity()
    S = lifted_two().astype(float)
    D = E + O
    return bool(np.allclose(O, S.T @ E @ S) and np.allclose(S.T @ D @ S, D))


def _rows_cols(sector: str):
    c = _colour0(sector)
    return ([FL.right(sector, j, c).root for j in FAMILIES], [FL.doublet(sector, j, c).root for j in FAMILIES])


def _block(D: NDArray, rows, cols) -> NDArray:
    return D[np.ix_([Ms.INDEX[r] for r in rows], [Ms.INDEX[q] for q in cols])]


def dirac_block(sector: str) -> NDArray:
    """The sector's Dirac table in the day: rows family i's right-handed root, columns family j's doublet member."""
    E, O = _day_by_parity()
    return _block(E + O, *_rows_cols(sector))


def dirac_tables_by_parity(sector: str) -> tuple[NDArray, NDArray]:
    E, O = _day_by_parity()
    rows, cols = _rows_cols(sector)
    return _block(E, rows, cols), _block(O, rows, cols)


def row_mode_sign(sector: str) -> int:
    """sigma with (row of D on the doublet pairs) S = sigma (row): the clock of two's sign on the row, read on the day."""
    E, O = _day_by_parity()
    D = E + O
    rows, cols = _rows_cols(sector)
    pair = [q for q in cols] + [_image(q)[0] for q in cols]
    S = lifted_two().astype(float)
    idx = [Ms.INDEX[q] for q in pair]
    Sb = S[np.ix_(idx, idx)]
    out = set()
    for r in rows:
        v = D[Ms.INDEX[r], idx]
        for sgn in (1, -1):
            if np.allclose(v @ Sb, sgn * v) and np.any(np.abs(v) > DEGENERATE_TOL):
                out.add(sgn)
    (sigma,) = out
    return sigma


def two_on_doublet_pair(sector: str) -> sp.Matrix:
    """The lifted clock of two on (q, sign q') for family 1's doublet member q of the sector and its partner q'."""
    q = FL.doublet(sector, FAMILIES[0], COLOURS[0]).root
    q2, sgn = _image(q)
    back, sgn2 = _image(q2)
    if back != q:
        raise ValueError("the clock of two does not close on the doublet pair")
    # S q = sgn q2, S q2 = sgn2 q; in the basis (q, sgn q2): S q = (sgn q2), S (sgn q2) = sgn sgn2 q
    return sp.Matrix([[0, sgn * sgn2], [1, 0]])


def chi(M: NDArray) -> float:
    return float((M[0, 1] * M[1, 2] * M[2, 0] / (M[0, 2] * M[2, 1] * M[1, 0])).real)


def mode_table(sector: str) -> NDArray:
    """The table of each row against the doublet pair's mode of the row's sign, (q + sigma sign_q q')/sqrt2."""
    E, O = _day_by_parity()
    D = E + O
    rows, cols = _rows_cols(sector)
    sigma = row_mode_sign(sector)
    out = np.zeros((len(rows), len(cols)))
    for b, q in enumerate(cols):
        q2, sgn = _image(q)
        for a, r in enumerate(rows):
            out[a, b] = (D[Ms.INDEX[r], Ms.INDEX[q]] + sigma * sgn * D[Ms.INDEX[r], Ms.INDEX[q2]]) / math.sqrt(K.PAIR)
    return out


def dirac_q(sector: str) -> float:
    """Koide's Q of the Dirac table's masses (its singular values)."""
    m = np.linalg.svd(dirac_block(sector), compute_uv=False)
    return float(np.sum(m) / np.sum(np.sqrt(m)) ** 2)
