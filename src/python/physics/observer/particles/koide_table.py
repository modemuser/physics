"""Koide's wheel as a table with a diagonal (run 2609).

The form. A 3 x 3 table that commutes with the cycle P of the three families (the fused hour w* carries family
1 -> 2 -> 3; P^3 = 1) and is Hermitian is a circulant

    T = d 1 + c P + conj(c) P^-1,   T v_k = (d + 2|c| cos(arg c + k turn/3)) v_k,   v_k = (z^(-jk))_j,  z = spiral(1/3),

and with sqrt m_k its eigenvalues

    tr T = 3d,  tr T^2 = 3d^2 + 6|c|^2,  Q = tr T^2/(tr T)^2 = (1 + 2|c|^2/d^2)/3:

Koide's Q = 2/3 is |c|/d = 1/sqrt2, the staying part ||d 1||_F^2 = 3d^2 equal to the moving part
||c P + conj(c) P^-1||_F^2 = 6|c|^2 (equipartition). For the sum of three events of two this is CRY-725's hop share
one half in each event.

The Dirac table (mixing.family_matrix) is this circulant with d = 0: zero diagonal, |entries| = ENTRY, cycle invariant
-1 = c^3/conj(c)^3 = spiral(6 arg c/turn), so arg c = turn/12 (mod turn/6). With separate phases on its rows and
columns it is circulant(0, ENTRY spiral(1/12)); with one basis on both sides it is i times that circulant. No family is
joined to its own singlet there (run 2604): the staying part is missing.

The family triangle (modem.translation.family_wheel, run 2603) as tables. Each left kind is x + lambda_j, x off the family plane,
|x|^2 = 4/3, |lambda|^2 = 2/3 (a root is 2, a weight of the 3 of the family A2 is 2/3; for the simplex of the n of
A_(n-1) the ratio |lambda|^2/|x|^2 is (n - 1)/(n + 1), one half only at n = 3). Four tables of the same triangle:

    real Gram         <x + lambda_j, x + lambda_k>              d = 2, c = 1                  Q = 1/2
    Hermitian Gram    |x|^2 + lambda_j conj(lambda_k)           d = 2, |c|^2 = 4/3            Q = 5/9
    Gram with hand    <v_j, v_k> + i h(v_j, v_k)                no circulant (h not cyclic)   Q = 11/18
    centre and arm    |x| 1 + |lambda| (u P + conj(u) P^-1)     |c|/d = |lambda|/|x| = 1/sqrt2  Q = 2/3

The Hermitian Gram is the event of two whose axis is the corner x + lambda_j (hop share |lambda|^2/|v|^2 = 1/3,
Q = (1 + 2p)/3 = 5/9); the centre-and-arm table puts the centre's length on the diagonal and the arm's full length on
each hand. Only the last is Koide's.

The events of two (CRY-664). The event of two on a pair of families is the Hermitian involution s [[1, conj(u)],
[u, -1]]; H^2 = 1 with the diagonal and the off-diagonal of one size fixes s^2 = 1/2, the half share. Round the family
cycle, H_(1,2) + H_(2,3) + H_(3,1) = 1 + s (u P + conj(u) P^-1): the identity is the family idle in each event, the
+-s on the diagonal cancel round the one sense of the cycle. It equals the centre-and-arm table divided by |x|: the
event's s and the triangle's |lambda|/|x| are one number, 1/sqrt2, from two counts (two in a pair; three families).

The phase. u = spiral(delta/turn) with delta = sigma_e sigma_o = (1 - u_pair^2)/4 at the joined pairs' side |u_pair|
(observer.particles.hand_pairing, run 2576): the product of the fused pair's side shares, in radians, 2/9 for the leptons. It
reads the sides, not the ticks: the tick shares of the same pair give alpha omega = 6/25 (tests/modem/demodulation/test_two_pairs.py).
delta/turn is no ratio of whole numbers: the phase enters as the sides' product in radians, not as a part of the turn.

The table of a sector (table) is the events of two at the sector's own phase: the table hand_pairing's "triangle" law
names (r = 1 for every sector). The choice of this construction among the four above is the run's: it is the one
whose Q is 2/3 for every phase, and the Gram tables are kept beside it with their Q.

Measured triples enter only in measured_demand, a guide that no table reads.
"""
from __future__ import annotations

import math
from fractions import Fraction
from functools import lru_cache
from typing import Sequence

import numpy as np
import sympy as sp
from numpy.typing import NDArray

from physics.math import alphabet, counts
from physics import config
from physics.modem.translation import trinification as TR
from physics.modem.translation import families_from_the_side as FS
from physics.modem.translation import family_wheel as FW
from physics.observer.particles import family_ladder as FL
from physics.observer.particles import hand_pairing as HP
from physics.data import pdg as PM
from physics.observer.particles import mixing as X
from physics.observer.particles import quark_angle as QA

FAMILIES = X.FAMILIES
PAIR = counts.PAIR                       # an event of two joins two families
SECTORS = ("leptons", "down", "up")


def spiral_exact(x) -> sp.Expr:
    """e^(i TURN x) as an exact sympy expression, x a fraction of the turn (alphabet's i and turn)."""
    return sp.exp(alphabet.i_exact() * alphabet.turn_exact() * x)


# ---- the family cycle and the circulant --------------------------------------------------------------------------------

@lru_cache(maxsize=1)
def _cycle() -> tuple[tuple[int, ...], ...]:
    lam = FS.family_weights()
    w = sp.Matrix(TR.fused_hour().tolist())
    rows = [[0] * len(FAMILIES) for _ in FAMILIES]
    for j in FAMILIES:
        img = tuple(Fraction(str(v)) for v in w * sp.Matrix([sp.Rational(str(c)) for c in lam[j]]))
        (k,) = [k for k in FAMILIES if tuple(lam[k]) == img]
        rows[k - 1][j - 1] = 1
    return tuple(tuple(r) for r in rows)


def family_cycle() -> sp.Matrix:
    """P with P e_j = e_(w* j): the fused hour's action on the three family weights (1 -> 2 -> 3 -> 1)."""
    return sp.Matrix(_cycle())


def circulant(d, c) -> sp.Matrix:
    """d 1 + c P + conj(c) P^-1."""
    P = family_cycle()
    return d * sp.eye(len(FAMILIES)) + c * P + sp.conjugate(c) * P.T


def circulant_numeric(d: complex, c: complex) -> NDArray[np.complex128]:
    P = np.array(_cycle(), dtype=complex)
    return d * np.eye(len(FAMILIES)) + c * P + np.conj(c) * P.T


def circulant_parts(T: sp.Matrix) -> tuple:
    """(d, c) of a circulant: d the diagonal, c the coefficient of P (the entry at (P e_1, e_1))."""
    P = family_cycle()
    j = 0
    (k,) = [i for i in range(len(FAMILIES)) if P[i, j]]
    return sp.simplify(T[0, 0]), sp.simplify(T[k, j])


def commuting_hermitian_form() -> sp.Matrix:
    """The general Hermitian 3 x 3 table commuting with P, solved: T P = P T on a table of free real and imaginary
    parts."""
    n = len(FAMILIES)
    re = sp.symbols(f"r0:{n * n}", real=True)
    im = sp.symbols(f"m0:{n * n}", real=True)
    I = alphabet.i_exact()
    T = sp.Matrix(n, n, lambda a, b: re[a * n + b] + I * im[a * n + b])
    eqs = list(T * family_cycle() - family_cycle() * T) + list(T - T.H)
    parts = [x for z in eqs for x in (sp.re(z), sp.im(z))]
    sol = sp.solve(parts, list(re) + list(im), dict=True)
    return T.subs(sol[0])


def mode(k: int) -> sp.Matrix:
    """v_k = (z^(-jk))_j, z = spiral(1/3), j = 0, 1, 2 along the cycle from family 1: P v_k = z^k v_k, so T v_k has the
    eigenvalue d + 2|c| cos(arg c + k turn/3). The coordinator's (1, z^k, z^2k) is v_(-k): the same three modes, the
    label k -> -k is the hand."""
    order = cycle_order()
    v = [sp.Integer(0)] * len(FAMILIES)
    for j, fam in enumerate(order):
        v[fam - 1] = spiral_exact(Fraction(-j * k, len(FAMILIES)))
    return sp.Matrix(v)


def cycle_order() -> tuple[int, ...]:
    """The families in the order the cycle visits them from family 1."""
    P = family_cycle()
    out, j = [FAMILIES[0]], FAMILIES[0]
    while len(out) < len(FAMILIES):
        (j,) = [i + 1 for i in range(len(FAMILIES)) if P[i, j - 1]]
        out.append(j)
    return tuple(out)


def circulant_eigenvalue(d, c, k: int) -> sp.Expr:
    """d + 2|c| cos(arg c + k turn/3) = d + 2 Re(c spiral(k/3)), the eigenvalue on v_k."""
    third = Fraction(k, len(FAMILIES))
    return sp.expand_complex(d + c * spiral_exact(third) + sp.conjugate(c) * spiral_exact(-third))


def koide_q(T: sp.Matrix) -> sp.Expr:
    """tr T^2/(tr T)^2: Q of the masses (eigenvalues of T)^2."""
    return sp.simplify(sp.expand_complex((T * T).trace()) / sp.expand_complex(T.trace()) ** 2)


def q_of_ratio(ratio_squared):
    """(1 + 2|c|^2/d^2)/3."""
    return (1 + 2 * ratio_squared) / len(FAMILIES)


def staying_weight(T: sp.Matrix) -> sp.Expr:
    """||diag T||_F^2."""
    return sp.simplify(sum(sp.expand_complex(T[i, i] * sp.conjugate(T[i, i])) for i in range(T.rows)))


def moving_weight(T: sp.Matrix) -> sp.Expr:
    """||T - diag T||_F^2."""
    return sp.simplify(sum(sp.expand_complex(T[i, j] * sp.conjugate(T[i, j]))
                           for i in range(T.rows) for j in range(T.cols) if i != j))


# ---- the Dirac table as a circulant ----------------------------------------------------------------------------------

def dirac_table(sector: str) -> NDArray[np.complex128]:
    """mixing.family_matrix in whole numbers (family_ladder.family_table)."""
    return np.array(FL.family_table(sector).tolist(), dtype=complex)


def dirac_circulant(sector: str) -> tuple[complex, complex]:
    """(d, c) = (0, ENTRY spiral(phase)) with c^3/conj(c)^3 the table's cycle invariant: the phase is the invariant's
    fraction of the turn over 2 * 3."""
    M = dirac_table(sector)
    chi = FL.cycle_invariant(FL.family_table(sector))
    psi = (math.atan2(0.0, float(chi)) / alphabet.turn()) % 1           # -1 -> 1/2
    size = {abs(M[i, j]) for i in range(len(FAMILIES)) for j in range(len(FAMILIES)) if i != j}
    (a,) = {float(round(x.real)) for x in size}
    return 0, a * alphabet.spiral(psi / (PAIR * len(FAMILIES)))


def row_column_rephasing(M: NDArray, C: NDArray) -> tuple[NDArray, NDArray]:
    """Diagonal phases D1, D2 with D1 M D2 = C on the off-diagonal (both with zero diagonal and entries of one size;
    possible exactly when the cycle invariants agree)."""
    n = len(FAMILIES)
    ph = {(i, j): C[i, j] / M[i, j] for i in range(n) for j in range(n) if i != j}
    a = [1 + 0j] + [0j] * (n - 1)                     # row phases
    b = [0j] * n                                      # column phases
    b[1], b[2] = ph[0, 1], ph[0, 2]
    a[1] = ph[1, 2] / b[2]
    a[2] = ph[2, 1] / b[1]
    b[0] = ph[1, 0] / a[1]
    return np.diag(a), np.diag(b)


def one_basis_cycle_phase(T: NDArray) -> float:
    """arg(T_12 T_23 T_31)/turn mod 1: kept by D T D^-1 for every diagonal D."""
    z = T[0, 1] * T[1, 2] * T[2, 0]
    return (float(np.angle(z)) / alphabet.turn()) % 1


# ---- the family triangle as tables -----------------------------------------------------------------------------------

def kinds() -> list[FW.Triangle]:
    return FW.family_triangles()


def triangle_lengths() -> tuple[Fraction, Fraction]:
    """(|x|^2, |lambda|^2), one pair for every left kind."""
    pairs = {(Fraction(str(FW.norm(t.centre))), Fraction(str(FW.norm(t.lambdas[0])))) for t in kinds()}
    (p,) = pairs
    return p


def arm_to_centre_squared(n: int) -> Fraction:
    """|lambda|^2/|x|^2 for the simplex of the n of A_(n-1) on roots of norm 2: (n - 1)/n over 2 - (n - 1)/n."""
    w = Fraction(n - 1, n)
    return w / (PAIR - w)


def _ordered_roots(t: FW.Triangle) -> list[sp.Matrix]:
    return [FW.vec(t.roots[f - 1]) for f in FAMILIES]


def gram_table(t: FW.Triangle | None = None) -> sp.Matrix:
    """<x + lambda_j, x + lambda_k>."""
    R = _ordered_roots(t or kinds()[0])
    return sp.Matrix(len(R), len(R), lambda a, b: FW.inner(R[a], R[b]))


def _area(a, b) -> sp.Expr:
    """The oriented area of two vectors of the family plane, positive when b is a's image under the cycle."""
    size = sp.sqrt(FW.norm(a) * FW.norm(b) - FW.inner(a, b) ** 2)
    lam = FS.family_weights()
    P = family_cycle()
    fam = {tuple(v): j for j, v in lam.items()}
    j, k = fam[tuple(a)], fam[tuple(b)]
    if j == k:
        return sp.Integer(0)
    return size if P[k - 1, j - 1] else -size


def hermitian_gram_table() -> sp.Matrix:
    """|x|^2 + <lambda_j, lambda_k> + i eps(lambda_j, lambda_k): the family plane complexified."""
    x2, _ = triangle_lengths()
    lam = FS.family_weights()
    I = alphabet.i_exact()
    n = len(FAMILIES)
    return sp.Matrix(n, n, lambda a, b: sp.Rational(x2.numerator, x2.denominator) + FW.inner(lam[a + 1], lam[b + 1])
                     - I * _area(lam[a + 1], lam[b + 1]))


def hand_gram_table(t: FW.Triangle) -> sp.Matrix:
    """<v_j, v_k> + i h(v_j, v_k), h the tick's hand (family_ladder.hand)."""
    R = [t.roots[f - 1] for f in FAMILIES]
    I = alphabet.i_exact()
    G = gram_table(t)
    return sp.Matrix(len(R), len(R), lambda a, b: G[a, b] + I * FL.hand(R[a], R[b]))


def centre_and_arm_table(delta) -> sp.Matrix:
    """|x| 1 + |lambda| (u P + conj(u) P^-1), u = spiral(delta/turn), delta in radians."""
    x2, l2 = triangle_lengths()
    x = sp.sqrt(sp.Rational(x2.numerator, x2.denominator))
    lam = sp.sqrt(sp.Rational(l2.numerator, l2.denominator))
    return circulant(x, lam * spiral_exact(delta / alphabet.turn_exact()))


# ---- the events of two (CRY-664) ---------------------------------------------------------------------------------------

def half_share() -> sp.Expr:
    """s with s [[1, conj u], [u, -1]] squared = 1: s^2 (1 + |u|^2) = 1, |u| = 1, s = 1/sqrt(PAIR)."""
    s = sp.symbols("s", positive=True)
    (root,) = sp.solve(sp.Eq(s ** 2 * PAIR, 1), s)
    return root


def event_angle() -> sp.Expr:
    """The event of two's own angle: its weight s on staying and on swapping is cos of it, arccos s."""
    return sp.acos(half_share())


def foot_cos_squared(roots: Sequence) -> sp.Expr:
    """Foot's reading (hep-ph/9402242): cos^2 of the angle between the root masses and the symmetric vector
    (1, ..., 1), (sum r)^2 / (n sum r^2); it is 1/(n Q)."""
    return sp.simplify(sp.expand_complex(sum(roots) ** 2) / (len(roots) * sp.expand_complex(sum(r ** 2 for r in roots))))


def foot_angle(roots: Sequence[float]) -> float:
    """Foot's angle in radians, numerically."""
    v = np.asarray(roots, dtype=float)
    return float(np.arccos(v.sum() / (math.sqrt(len(v)) * np.linalg.norm(v))))


def event_of_two(u) -> sp.Matrix:
    """s [[1, conj(u)], [u, -1]]."""
    return half_share() * sp.Matrix([[1, sp.conjugate(u)], [u, -1]])


def events_table(delta) -> sp.Matrix:
    """Sum over the cycle's pairs (j, w* j) of the event of two on (j, w* j), the identity on the idle family."""
    u = spiral_exact(delta / alphabet.turn_exact())
    n = len(FAMILIES)
    order = cycle_order()
    total = sp.zeros(n, n)
    for step in range(n):
        j, k = order[step] - 1, order[(step + 1) % n] - 1
        H = event_of_two(u)
        E = sp.eye(n)
        E[j, j], E[j, k], E[k, j], E[k, k] = H[0, 0], H[0, 1], H[1, 0], H[1, 1]
        total += E
    return total.applyfunc(sp.expand)


# ---- the phase and the sector's table --------------------------------------------------------------------------------

def phase(sector: str) -> Fraction:
    """delta = sigma_e sigma_o, the side product at the joined pairs' |u| (hand_pairing), in radians."""
    (d,) = HP.rule_delta(sector)
    return d


def phase_of_the_turn(sector: str) -> sp.Expr:
    """delta/turn, exact."""
    d = phase(sector)
    return sp.Rational(d.numerator, d.denominator) / alphabet.turn_exact()


TABLE_LAWS = {"events": events_table, "centre_and_arm": centre_and_arm_table}
PHASE_UNITS = {"radian": lambda d: d, "turn": lambda d: d * alphabet.turn_exact()}


def table(sector: str) -> sp.Matrix:
    """The sector's table at the sector's phase, by the law config.get("family_root_table") names (an interpretation,
    counted once: the three events of two round the family cycle, or the same table from the triangle's lengths), the
    phase read in the unit config.get("family_phase_unit") names (an interpretation: radians)."""
    d = phase(sector)
    delta = PHASE_UNITS[config.get("family_phase_unit")](sp.Rational(d.numerator, d.denominator))
    return TABLE_LAWS[config.get("family_root_table")](delta)


def _numeric(T: sp.Matrix) -> NDArray[np.complex128]:
    return np.array(T.evalf().tolist(), dtype=complex)


def root_masses(sector: str) -> NDArray[np.float64]:
    """The eigenvalues of the sector's table (sqrt m, signed), ascending."""
    return np.sort(np.linalg.eigvalsh(_numeric(table(sector))))


def masses(sector: str) -> NDArray[np.float64]:
    """The squares, ascending, in units of the table's scale."""
    return np.sort(root_masses(sector) ** 2)


def koide_q_of_masses(m: Sequence[float]) -> float:
    return float(sum(m) / sum(math.sqrt(x) for x in m) ** 2)


def brannen(s: str) -> tuple[float, float, float]:
    """(A, r, delta) of the table's eigenvalues in quark_angle's form A (1 + r sqrt2 cos(delta + k turn/3))."""
    return QA.koide_parameters(list(root_masses(s)))


def _states(sector: str) -> tuple[NDArray, NDArray]:
    w, V = np.linalg.eigh(_numeric(table(sector)))
    order = np.argsort(w ** 2)
    return w[order], V[:, order]


def mass_state_shares(sector: str) -> NDArray[np.float64]:
    """|<family j | state k>|^2, row k the state (lightest first), column j the family."""
    _, V = _states(sector)
    return (np.abs(V) ** 2).T


def heaviest_mode(sector: str) -> int:
    """k of the cycle's mode v_k that is the heaviest state."""
    _, V = _states(sector)
    top = V[:, -1]
    overlaps = [abs(np.vdot(_numeric(mode(k)).ravel(), top)) for k in range(len(FAMILIES))]
    return int(np.argmax(overlaps))


# ---- a guide: what the measured triples ask of (|c|/d, delta) --------------------------------------------------------

def measured_demand(branch: str, scale: str = "quoted") -> tuple[float, float]:
    """(|c|/d, delta) of a measured triple (quark_angle.triple: |c|/d = r/sqrt2). A guide; no table reads it."""
    t = QA.triple(branch, scale)
    return t.r / math.sqrt(PAIR), t.delta


def lepton_ratios() -> tuple[float, float]:
    """m_mu/m_e and m_tau/m_mu of the table at the leptons' phase (the abstract's two ratios)."""
    e, mu, tau = masses("leptons")
    return float(mu / e), float(tau / mu)


def measured_lepton_ratios() -> tuple[float, float]:
    """m_mu/m_e and m_tau/m_mu of the measured charged leptons (data.pdg, PDG)."""
    e, mu, tau = (PM.mass(i).value for i in QA.TRIPLES["leptons"])
    return mu / e, tau / mu


def lepton_ratio_deviation() -> float:
    """The largest relative deviation of lepton_ratios() from measured_lepton_ratios()."""
    return max(abs(p / m - 1) for p, m in zip(lepton_ratios(), measured_lepton_ratios()))
