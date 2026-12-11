"""Shared exact E8 + 16-wire walk library for Batch 7 (the hinge).

Wraps tower/{e8,charges,sixteen,wires,stack}.py and sims/run1660/{lib1659,lib60}.py,
sims/run1803/lib03.py without modifying any existing repository file.

Put-ins carried by conventions here (documented in every note):
- E8 node order and Bourbaki Cartan matrix (`tower/e8.py`).
- Standard Model force/charge assignment (`tower/charges.py`, CRY-213) and copy labels
  `COPYLAB = {1:(1,0,0), 2:(1,1,0), 3:(1,1,1), 4:(-3,-2,-1)}` (`tower/sixteen.py`, run 1802).
- Choice of Chevalley/Frenkel-Kac cocycle sign for E8's structure constants N(alpha, beta).
"""
import sys
from fractions import Fraction as F
import numpy as np

ROOT_DIR = "<local-path>"
if ROOT_DIR not in sys.path:
    sys.path.insert(0, ROOT_DIR)

from tower import e8, charges, sixteen, wires, stack

# ------------------------------------------------------------------
# 1. Exact E8 lattice, Cartan vectors, and SM decomposition
# ------------------------------------------------------------------
ROOTS = e8.ROOTS                  # 240 roots, 8-tuples of ints
ROOT_INDEX = e8.INDEX             # dict root -> 0..239
ROOT_SET = e8.ROOTSET
CARTAN = [[F(x) for x in row] for row in e8.CARTAN]


def ip(u, v):
    """Exact Killing pairing <u, v> in simple-root coordinates."""
    return e8.pair(u, v)


def solve_cartan(g):
    """Solve C * w = g for Cartan vector w (in simple-coroot basis) matching linear form g."""
    n = 8
    A = [row[:] + [F(g[i])] for i, row in enumerate(CARTAN)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[p] = A[p], A[c]
        A[c] = [x / A[c][c] for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                A[r] = [a - A[r][c] * b for a, b in zip(A[r], A[c])]
    return tuple(A[i][n] for i in range(n))


def lin(*terms):
    out = (F(0),) * 8
    for c, v in terms:
        out = tuple(a + F(c) * b for a, b in zip(out, v))
    return out


def rank_exact(vs):
    M = [[F(x) for x in v] for v in vs]
    r = 0
    for c in range(8):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        M[r] = [x / M[r][c] for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                M[i] = [a - M[i][c] * b for a, b in zip(M[i], M[r])]
        r += 1
    return r


def inv_mat_exact(M):
    n = len(M)
    A = [[F(x) for x in M[i]] + [F(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[p] = A[p], A[c]
        A[c] = [x / A[c][c] for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                A[r] = [a - A[r][c] * b for a, b in zip(A[r], A[c])]
    return [row[n:] for row in A]


# Standard Model Cartan directions (CRY-213, CRY-298, run 1802)
N1, N2, N3 = e8.node(0), e8.node(1), e8.node(2)
Qv = solve_cartan(charges.FORMS["electric"][1])
Yv = solve_cartan(charges.FORMS["hyper_A"][1])
T3v = tuple(F(x, 2) for x in N2)
Zv = lin((1, T3v), (-ip(T3v, Qv) / ip(Qv, Qv), Qv))
# True SO(10) B-L across all 4 copies: v[5] - (2/3) v[3]
# (note: tower/charges.py's bl3 = 3 v[4] - 2 v[3] is for Four.lean at v[5]=0 only, not the 16s)
BLv = solve_cartan((0, 0, 0, F(-2, 3), 0, F(1), 0, 0))

# Colour plane Gram inverse
_col_g = [[ip(a, b) for b in (N1, N3)] for a in (N1, N3)]
_col_det = F(_col_g[0][0] * _col_g[1][1] - _col_g[0][1] * _col_g[1][0])
_col_inv = [
    [_col_g[1][1] / _col_det, -_col_g[0][1] / _col_det],
    [-_col_g[1][0] / _col_det, _col_g[0][0] / _col_det],
]

# Room roots and orthogonal complement basis
ROOM_ROOTS = [
    v for v in ROOTS
    if ip(v, N1) == 0 and ip(v, N3) == 0 and ip(v, N2) == 0 and ip(v, Yv) == 0
]
ROOM_BASIS = []
for _v in ROOM_ROOTS:
    if rank_exact(ROOM_BASIS + [_v]) > len(ROOM_BASIS):
        ROOM_BASIS.append(_v)
assert len(ROOM_BASIS) == 4
_room_g = [[ip(a, b) for b in ROOM_BASIS] for a in ROOM_BASIS]
_room_inv = inv_mat_exact(_room_g)


def colour_sq(v):
    a, b = ip(v, N1), ip(v, N3)
    return a * (_col_inv[0][0] * a + _col_inv[0][1] * b) + b * (_col_inv[1][0] * a + _col_inv[1][1] * b)


def room_sq(v):
    a = [ip(v, b) for b in ROOM_BASIS]
    return sum(a[i] * _room_inv[i][j] * a[j] for i in range(4) for j in range(4))


def wire_pairing_split(alpha, beta):
    """Exact split of <alpha, beta> into (photon, Z, colour, room) parts.
    Sum equals <alpha, beta> exactly for any Cartan/root vectors alpha, beta."""
    ph = F(ip(alpha, Qv) * ip(beta, Qv), ip(Qv, Qv))
    z = F(ip(alpha, Zv) * ip(beta, Zv), ip(Zv, Zv))
    a1, a3 = ip(alpha, N1), ip(alpha, N3)
    b1, b3 = ip(beta, N1), ip(beta, N3)
    col = (
        a1 * (_col_inv[0][0] * b1 + _col_inv[0][1] * b3)
        + a3 * (_col_inv[1][0] * b1 + _col_inv[1][1] * b3)
    )
    ra = [ip(alpha, b) for b in ROOM_BASIS]
    rb = [ip(beta, b) for b in ROOM_BASIS]
    rm = sum(ra[i] * _room_inv[i][j] * rb[j] for i in range(4) for j in range(4))
    assert ph + z + col + rm == ip(alpha, beta)
    return {"photon": ph, "Z": z, "colour": col, "room": rm, "total": ip(alpha, beta)}


# Orthonormal 8-wire Cartan basis (exact rational / algebraic combinations)
# 0: photon H_Q = Qv / |Q| (|Q|^2 = 4/3)
# 1: Z boson H_Z = Zv / |Z| (|Z|^2 = 5/16)
# 2,3: colour SU(3) orthonormal basis: c1 = N1 / sqrt(2), c2 = (N1 + 2 N3) / sqrt(6)
# 4..7: 4 orthonormal room wires via exact Gram-Schmidt on ROOM_BASIS (squared norms stored)
def _gram_schmidt_exact(vecs):
    orth = []
    norms_sq = []
    for v in vecs:
        w = tuple(F(x) for x in v)
        for u, n2 in zip(orth, norms_sq):
            c = ip(w, u) / n2
            w = tuple(wi - c * ui for wi, ui in zip(w, u))
        n2 = ip(w, w)
        assert n2 > 0
        orth.append(w)
        norms_sq.append(n2)
    return orth, norms_sq


CARTAN_ORTH_VECS, CARTAN_ORTH_NSQ = _gram_schmidt_exact(
    [Qv, Zv, N1, lin((1, N1), (2, N3))] + ROOM_BASIS
)
CARTAN_ORTH_NAMES = ["photon", "Z", "colour_1", "colour_2", "room_1", "room_2", "room_3", "room_4"]
CARTAN_ORTH_PART = ["photon", "Z", "colour", "colour", "room", "room", "room", "room"]


# ------------------------------------------------------------------
# 2. Copies, particle names, gauge/Higgs/room classification
# ------------------------------------------------------------------
COPYLAB = {1: (1, 0, 0), 2: (1, 1, 0), 3: (1, 1, 1), 4: (-3, -2, -1)}


def trip(v):
    return (v[5], v[6], v[7])


def copy_of(v):
    t = trip(v)
    for k, l in COPYLAB.items():
        if t == l:
            return k
        if t == tuple(-x for x in l):
            return -k
    return None


COPIES = {k: [v for v in ROOTS if copy_of(v) == k] for k in COPYLAB}
M_PLUS = [v for v in ROOTS if copy_of(v) in (1, 2, 3, 4)]
M_MINUS = [e8.neg(v) for v in M_PLUS]
M_PLUS_SET = set(M_PLUS)
M_MINUS_SET = set(M_MINUS)

CARRIER_BETWEEN_COPIES = {}
for _i in COPYLAB:
    for _j in COPYLAB:
        if _i != _j:
            _cand = [c for c in ROOTS if all(e8.add(v, c) in set(COPIES[_j]) for v in COPIES[_i])]
            assert len(_cand) == 1
            CARRIER_BETWEEN_COPIES[(_i, _j)] = _cand[0]

_NAME1 = {v: sixteen.name_of(sixteen.plus_set(v)) for v in COPIES[1]}


def shift_copy(v, i):
    return v if i == 1 else e8.add(v, CARRIER_BETWEEN_COPIES[(1, i)])


NAME_MAP = {}
for _v in COPIES[1]:
    for _i in COPYLAB:
        _w = shift_copy(_v, _i)
        NAME_MAP[_w] = (_NAME1[_v], _i)
        NAME_MAP[e8.neg(_w)] = ("-" + _NAME1[_v], -_i)


def classify_root(v):
    v = tuple(v)
    if v in NAME_MAP:
        nm, cp = NAME_MAP[v]
        return f"matter({nm}[{cp}])"
    col = (ip(v, N1), ip(v, N3))
    t2 = ip(v, N2)
    y = charges.hyper_A(v)
    if col == (0, 0) and t2 == 0 and y == 0:
        return "room_carrier"
    if col != (0, 0) and t2 == 0 and y == 0:
        return "gluon"
    if col == (0, 0) and abs(t2) == 2 and y == 0:
        return "W_boson"
    if col == (0, 0) and abs(t2) == 1 and abs(y) == F(1, 2):
        return "Higgs_10_6"
    if col != (0, 0) and abs(t2) == 1 and abs(y) == F(5, 6):
        return "leptoquark_3_2"
    return "other_triplet_or_10_6"


# Neutral colourless (10,6) roots (Higgs-shaped neutral roots)
HIGGS_NEUTRAL_ROOTS = [
    v for v in ROOTS
    if v not in NAME_MAP
    and ip(v, N1) == 0 and ip(v, N3) == 0
    and ip(v, Qv) == 0
    and abs(ip(v, N2)) == 1 and abs(charges.hyper_A(v)) == F(1, 2)
]
assert len(HIGGS_NEUTRAL_ROOTS) == 12


def copy_member(name, copy_idx, neg=False):
    """Return root for member `name` in {'e','e^c','nu','nu^c','u','u^c','d','d^c'} of copy 1..4.
    For quarks, returns a list of 3 colours; for leptons, the unique root."""
    hits = [v for v in COPIES[1] if _NAME1[v] == name]
    shifted = [shift_copy(v, copy_idx) for v in hits]
    if neg:
        shifted = [e8.neg(v) for v in shifted]
    return shifted[0] if len(shifted) == 1 else shifted


# ------------------------------------------------------------------
# 3. Exact Chevalley / Frenkel-Kac structure constants N(alpha, beta)
# ------------------------------------------------------------------
def _fk_B(a, b):
    """Z-bilinear asymmetry form B(a, b) mod 2 for simply-laced E8."""
    s = sum(a[i] * int(CARTAN[i][j]) * b[j] for i in range(8) for j in range(i))
    s += sum(a[i] * b[i] for i in range(8))
    return s & 1


def _is_pos(a):
    """Positive root in simple-root coordinates."""
    return sum(a) > 0


def _sign_flip(a):
    """Flip sign of E_alpha for negative roots so [E_alpha, E_-alpha] = +H_alpha."""
    return 1 if _is_pos(a) else -1


def cocycle_eps(a, b):
    """Pure bilinear cocycle (-1)^B(a,b), giving [E_a, E_-a] = -H_a."""
    return -1 if _fk_B(a, b) else 1


def bracket_N(a, b):
    """Exact Chevalley structure constant N(a, b) in {-1, 0, 1} for compact real form:
    - [E_a, E_b] = N(a, b) E_{a+b} when a + b is a root
    - [E_a, E_-a] = +H_a (for all roots a, since N(a, -a) is handled by H_a)
    - [H, E_a] = <a, H> E_a
    Here E_a = +E^FK_a (a > 0), E_a = -E^FK_a (a < 0), so E_a^dagger = E_{-a}
    with [E_a, E_{-a}] = +H_a!
    """
    s = e8.add(a, b)
    if s not in ROOT_SET:
        return 0
    return _sign_flip(a) * _sign_flip(b) * _sign_flip(s) * cocycle_eps(a, b)


# Precompute compact lookup for fast exact 248-dim adjoint action
# Basis 0..239: E_alpha (alpha = ROOTS[idx])
# Basis 240..247: simple coroots H_i = node(i) (or orthonormal wires via transform)
def ad_root_sparse(alpha):
    """Return list of (target_idx, coeff) for ad(E_alpha) on basis 0..247 (H_i = simple coroots).
    Wait: in simple-coroot basis {H_0..H_7}, H_alpha = sum_i alpha[i] H_i, and
    [E_alpha, H_i] = -<alpha, node(i)> E_alpha.
    """
    ia = ROOT_INDEX[alpha]
    ina = ROOT_INDEX[e8.neg(alpha)]
    # Mapping (col_idx -> list of (row_idx, val))
    edges = []
    # [E_alpha, E_beta]
    for ib, beta in enumerate(ROOTS):
        if ib == ina:
            # [E_alpha, E_{-alpha}] = +H_alpha = sum_i alpha[i] H_i
            for i in range(8):
                if alpha[i] != 0:
                    edges.append((240 + i, ib, alpha[i]))
        else:
            s = e8.add(alpha, beta)
            if s in ROOT_SET:
                edges.append((ROOT_INDEX[s], ib, bracket_N(alpha, beta)))
    # [E_alpha, H_i] = -<alpha, node(i)> E_alpha
    for i in range(8):
        c = -ip(alpha, e8.node(i))
        if c != 0:
            edges.append((ia, 240 + i, c))
    return edges


def ad_cartan_sparse(H_vec):
    """Return diagonal entries of ad(H_vec) on basis 0..247: [H_vec, E_beta] = <beta, H_vec> E_beta."""
    diag = [ip(beta, H_vec) for beta in ROOTS] + [F(0)] * 8
    return diag


def adjoint_matrix_248_orth(vec_roots_and_cartan):
    """Build exact 248x248 complex/float matrix of ad(X) in the ORTHONORMAL Cartan basis
    (240 roots + 8 orthonormal Cartan wires CARTAN_ORTH_VECS).
    `vec_roots_and_cartan`: dict {root: coeff} and optional 'cartan': 8-tuple in simple-root coords.
    Note: for an orthonormal Cartan basis W_k = CARTAN_ORTH_VECS[k] / sqrt(nsq_k),
    [E_a, E_{-a}] = H_a = sum_k (<a, W_k> / sqrt(nsq_k)) W_k_hat,
    and [W_k_hat, E_a] = (<a, W_k> / sqrt(nsq_k)) E_a.
    """
    M = np.zeros((248, 248), dtype=complex)
    orth_norms = [np.sqrt(float(n2)) for n2 in CARTAN_ORTH_NSQ]
    for alpha, coeff in vec_roots_and_cartan.items():
        if alpha == "cartan":
            continue
        if coeff == 0:
            continue
        ia = ROOT_INDEX[alpha]
        ina = ROOT_INDEX[e8.neg(alpha)]
        for ib, beta in enumerate(ROOTS):
            if ib == ina:
                for k, (wvec, nrm) in enumerate(zip(CARTAN_ORTH_VECS, orth_norms)):
                    c = float(ip(alpha, wvec)) / nrm
                    if abs(c) > 0:
                        M[240 + k, ib] += coeff * c
            else:
                s = e8.add(alpha, beta)
                if s in ROOT_SET:
                    M[ROOT_INDEX[s], ib] += coeff * bracket_N(alpha, beta)
        for k, (wvec, nrm) in enumerate(zip(CARTAN_ORTH_VECS, orth_norms)):
            c = -float(ip(alpha, wvec)) / nrm
            if abs(c) > 0:
                M[ia, 240 + k] += coeff * c
    if "cartan" in vec_roots_and_cartan:
        H = vec_roots_and_cartan["cartan"]
        for ib, beta in enumerate(ROOTS):
            M[ib, ib] += float(ip(beta, H))
    return M


# ------------------------------------------------------------------
# 4. Walk primitives (1D from run1660, 3D from run1803)
# ------------------------------------------------------------------
sys.path.insert(0, "<local-path>")
import lib1659
import lib60

S8 = lib1659.S8
Rev = lib1659.Rev
T1 = lib1659.T1
T2 = lib1659.T2
L_Q = lib1659.L
R_Q = lib1659.R
X16 = lib1659.swapW(T1)

sys.path.insert(0, "<local-path>")
import lib03


if __name__ == "__main__":
    print("lib_hinge loaded: ROOTS =", len(ROOTS), "M+ =", len(M_PLUS), "Higgs neutral =", len(HIGGS_NEUTRAL_ROOTS))
    print("|Q|^2 =", ip(Qv, Qv), "|Z|^2 =", ip(Zv, Zv), "|T3|^2 =", ip(T3v, T3v), "|Y|^2 =", ip(Yv, Yv))
    eL1 = copy_member("e", 1)
    print("e_L[1] =", eL1, "Q =", charges.electric(eL1), "2T3 =", ip(eL1, N2), "Y =", charges.hyper_A(eL1), "B-L =", ip(eL1, BLv))
    print("e_L[1] splits:", wire_pairing_split(eL1, eL1))
