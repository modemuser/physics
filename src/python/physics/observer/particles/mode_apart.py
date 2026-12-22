"""The mode apart and the eighth turn, read off E8 (run 2896).

The lifted cycle P that turns the three generations (lifted_wheel) has eigenspaces of dimension 134, 57, 57 on the
248: what it fixes is E7 x U(1), and 248 = (133 + 1) + 56 + 56 + 1 + 1. A generation triplet has one mode P keeps and
two it turns by omega and conj omega: the kept one lies in E7's 133, the two others in the 56s. That is the extended
Koide formula's one mode apart, two alike (ONE-629), for every family at once: E6 < E7 < E8.

The turns: for a root orbit o of P, K = sum over o of +-(E_k + E_-k), the signs P's, scaled to rates 0, 1, 2 on the
248; exp(theta K) is the reflection's lift at theta = pi/2 (a quarter turn) and has cos = 1/sqrt2 at pi/4 (an eighth).
K commutes with the leptons' Higgs, so a turn enters the mass once. Put in: nothing; the angle theta is open.
"""
from __future__ import annotations

import functools
import math
from collections import Counter
from fractions import Fraction

import numpy as np

from physics.math import counts

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
EIGHTH: float = math.tau / 8
TOL = 1e-8
SCAN = 7201  # number: angles tried in one full turn, a twentieth of a degree apart
FAMILIES = ("L", "e", "Q_down", "d", "Q_up", "u")


def _neg(r) -> tuple[int, ...]:
    return tuple(-int(x) for x in r)


@functools.lru_cache(maxsize=None)
def _cycle() -> tuple[np.ndarray, np.ndarray]:
    from physics.observer.particles import lifted_wheel as LW
    P = LW.cycle_lift()
    return P, np.linalg.inv(P)


def _omega(k: int) -> complex:
    import cmath

    from physics.math import alphabet
    return cmath.exp(alphabet.i() * math.tau * k / 3)


# --------------------------------------------------------------------------------------------- the generation modes

@functools.lru_cache(maxsize=None)
def _by_colour(name: str) -> dict:
    """colour -> the three generations' roots of that colour"""
    from physics.modem import kind as P
    from physics.observer.particles import lifted_wheel as LW
    g = LW.generation_roots(name)
    return {c: [next(r for r in rs if P.particle(r).colour == c) for rs in g]
            for c in sorted({P.particle(r).colour for r in g[0]})}


def _modes(roots) -> np.ndarray:
    """the cycle's own modes (eigenvalues 1, omega, conj omega) on three generation roots, as columns in the 248"""
    from physics.observer.particles import lifted_wheel as LW
    R = LW._restricted(list(roots))
    out = np.zeros((counts.DIMENSION, 3), dtype=complex)
    for k in range(3):
        v = np.linalg.svd(R - _omega(k) * np.eye(3))[2][-1].conj()
        for r, x in zip(roots, v):
            out[LW._idx(r), k] = x
    return out


# --------------------------------------------------------------------------------------------- the turns

def _turn(root) -> np.ndarray | None:
    """K of the root's orbit under the cycle, rates 0, 1, 2; None if the signs cancel it"""
    from physics.observer.particles import lifted_wheel as LW
    P, Pi = _cycle()
    M = LW._ad(root) + LW._ad(_neg(root))
    if LW.cycle(root) != tuple(root):
        M = M + P @ M @ Pi + Pi @ M @ P
    if np.allclose(M, 0) or not np.allclose(P @ M @ Pi, M):
        return None
    return M * 2 / np.abs(np.linalg.eigvals(M)).max()


def _orbits() -> list[tuple]:
    from physics.math import e8
    from physics.observer.particles import lifted_wheel as LW
    seen: set = set()
    out = []
    for r in e8.ROOTS:
        r = tuple(int(x) for x in r)
        if r not in seen:
            o = (r, LW.cycle(r), LW.cycle(LW.cycle(r)))
            seen |= set(o) | {_neg(x) for x in o}
            out.append(r)
    return out


@functools.lru_cache(maxsize=None)
def _coloured_turn() -> tuple[tuple, np.ndarray]:
    """(the field's colour, K): the down quarks' coloured field the cycle keeps (run 2890), its first colour"""
    from physics.modem import kind as P
    from physics.observer.particles import colour_cube as CC
    k = min(CC.coloured("down"), key=lambda r: P.particle(r).colour)
    K = _turn(k)
    assert K is not None
    return P.particle(k).colour, K


def rate_counts() -> dict[int, int]:
    """rate -> how many of the 248 the coloured turn moves at it"""
    ev = np.linalg.eigvals(_coloured_turn()[1])
    assert np.abs(ev.real).max() < 1e-6
    return dict(sorted(Counter(int(round(abs(x))) for x in ev.imag).items()))


def kept_by_the_cycle() -> bool:
    P, Pi = _cycle()
    K = _coloured_turn()[1]
    return bool(np.allclose(P @ K @ Pi, K))


def _rates(K: np.ndarray, V: np.ndarray) -> tuple[float, ...]:
    G = V.conj().T @ (-K @ K) @ V
    assert np.allclose(G, np.diag(np.diag(G)), atol=TOL)
    return tuple(round(math.sqrt(max(float(x), 0.0)), 9) + 0.0 for x in np.diag(G).real)


def rates(name: str, which: str) -> tuple[int, ...]:
    """the coloured turn's rate on the modes (kept, omega, conj omega) of a family: which = "own" (the colour the
    field takes away), "other" (the two other colours), "none" (no colour)"""
    field, K = _coloured_turn()
    own = tuple(-x for x in field)
    got = {_rates(K, _modes(rs)) for c, rs in _by_colour(name).items()
           if which == "none" or (c == own) == (which == "own")}
    (r,) = got
    return tuple(int(round(x)) for x in r)


def factor(name: str, which: str, theta: float) -> float:
    """f: the mode apart's amplitude over the two alike's after a turn by theta"""
    a, b, _ = rates(name, which)
    return math.cos(a * theta) / math.cos(b * theta)


# --------------------------------------------------------------------------------------------- E6 < E7 < E8

def cycle_eigenspaces() -> tuple[int, ...]:
    ev = np.linalg.eigvals(_cycle()[0])
    return tuple(int(np.sum(np.abs(ev - _omega(k)) < 1e-6)) for k in range(3))


def _null(M: np.ndarray) -> np.ndarray:
    if M.shape[0] > M.shape[1]:
        M = np.linalg.qr(M, mode="r")            # the same singular values and right vectors, no large left ones
    _, s, vh = np.linalg.svd(M)
    rank = int(np.sum(s > TOL * max(1.0, float(s[0]) if len(s) else 1.0)))
    return vh[rank:].conj().T


@functools.lru_cache(maxsize=None)
def _fixed() -> np.ndarray:
    """a basis (columns) of what the cycle fixes in the 248"""
    P, _ = _cycle()
    return _null(P - np.eye(len(P))).real


@functools.lru_cache(maxsize=None)
def _ads() -> np.ndarray:
    from physics.math.e8 import bracket as B
    return B.ad_matrices().astype(float)


@functools.lru_cache(maxsize=None)
def _fixed_ads() -> np.ndarray:
    """ad of each basis vector of the fixed algebra, on the 248"""
    return np.einsum("ka,kij->aij", _fixed(), _ads())


@functools.lru_cache(maxsize=None)
def _centre() -> np.ndarray:
    F, A = _fixed(), _fixed_ads()
    M = np.concatenate([a @ F for a in A])                  # x with [F_a, F x] = 0 for every a
    return F @ _null(M)


@functools.lru_cache(maxsize=None)
def _e7() -> np.ndarray:
    """a basis of the fixed algebra's part orthogonal (E8's Killing form) to its centre"""
    F, A, z = _fixed(), _fixed_ads(), _centre()
    Z = np.einsum("kc,kij->cij", z, _ads())
    return F @ _null(np.einsum("cij,aji->ca", Z, A))


def fixed_algebra() -> dict:
    """the dimensions of the centre and of the rest, and the rest's own Killing form over E8's (one ratio, else None):
    for a simply laced algebra it is its Coxeter number over 30"""
    E = _e7()
    A = np.einsum("ka,kij->aij", E, _ads())
    big = np.einsum("aij,bji->ab", A, A)
    inv = np.linalg.pinv(E)
    own = np.array([inv @ a @ E for a in A])
    small = np.einsum("aij,bji->ab", own, own)
    r = float(np.sum(small * big) / np.sum(big * big))
    one = np.allclose(small, r * big, atol=1e-6)
    return {"centre": _centre().shape[1], "rest": E.shape[1],
            "killing_ratio": Fraction(r).limit_denominator(counts.DAY) if one else None}


def layers(name: str) -> tuple[str, ...]:
    """where each mode of a family lies: "E7" (the 133) or "56" (moved by the centre at the lower of its two rates)"""
    z = _centre()[:, 0]
    Z = np.einsum("k,kij->ij", z, _ads())
    top = np.abs(np.linalg.eigvals(Z)).max()
    E = _e7()
    Q = np.linalg.qr(E)[0]
    out = []
    for k in range(3):
        kinds = set()
        for rs in _by_colour(name).values():
            v = _modes(rs)[:, k]
            if np.linalg.norm(v - Q @ (Q.T @ v)) < TOL:
                kinds.add("E7")
            elif abs(np.linalg.norm(Z @ v) - top / 2) < 1e-6:
                kinds.add("56")
            else:
                kinds.add("neither")
        out.append("/".join(sorted(kinds)))
    return tuple(out)


def kept_turns() -> dict[str, int]:
    """the turns on root orbits by what they do to the modes; "alike" and "apart" must hold for every family"""
    n: Counter = Counter({"alike": 0, "apart": 0, "apart and leaving L and e alone": 0})
    for r in _orbits():
        K = _turn(r)
        if K is None:
            continue
        got = {f: [_rates(K, _modes(rs)) for rs in _by_colour(f).values()] for f in FAMILIES}
        every = [x for xs in got.values() for x in xs]
        if all(abs(a - b) < 1e-6 and abs(b - c) < 1e-6 for a, b, c in every):
            n["alike"] += 1
        elif all(abs(a - b) > 1e-6 and abs(b - c) < 1e-6 for a, b, c in every):
            n["apart"] += 1
            n["apart and leaving L and e alone"] += all(max(x) < 1e-6 for f in ("L", "e") for x in got[f])
        else:
            n["mixed"] += 1
    return dict(n)


@functools.lru_cache(maxsize=None)
def lepton_stabiliser(families: tuple[str, ...], turns: bool) -> dict[str, int]:
    """the elements of the fixed algebra that annihilate the families in all three modes, and how many lie outside E6
    (E6: what commutes with the family SU(3) of the cycle's two roots). turns: their conjugates too, as a turn, which
    holds E_k and E_-k together, requires"""
    from physics.observer.particles import lifted_wheel as LW
    F, A = _fixed(), _fixed_ads()
    states = [_modes(rs) for f in families for rs in _by_colour(f).values()]
    if turns:
        states += [_modes([_neg(r) for r in rs]) for f in families for rs in _by_colour(f).values()]
    M = np.einsum("aij,jm->ima", A, np.concatenate(states, axis=1)).reshape(-1, F.shape[1])
    X = F @ _null(np.concatenate([M.real, M.imag]))
    fam = [LW._ad(s) for a in LW.cycle_roots() for s in (a, _neg(a))]
    moved = np.concatenate([m @ X for m in fam])
    return {"dimension": X.shape[1], "outside E6": int(np.linalg.matrix_rank(moved, tol=1e-6))}


# --------------------------------------------------------------------------------------------- the targets

def _serves(theta: float) -> bool:
    from physics.observer.particles import group_lift as GL
    lo, hi = GL.down_needs()["f2"]
    return (lo <= factor("Q_down", "other", theta) ** 2 <= hi
            and abs(factor("L", "none", theta) ** 2 - 1) < lepton_f2_error())


def lepton_f2_error() -> float:
    """how far f^2 may sit from 1 for the charged leptons: two sigma of the tau's mass over the muon's"""
    from physics.data import pdg
    t = pdg.mass("S035")
    return 2 * max(t.error_positive or 0, t.error_negative or 0) / t.value


@functools.lru_cache(maxsize=None)
def turns_that_serve_both() -> tuple[float, ...]:
    """the angles in one full turn at which the one field gives the down quarks' f^2 and leaves the leptons' at 1"""
    return tuple(float(t) for t in np.linspace(0, math.tau, SCAN) if _serves(float(t)))


def report() -> str:
    from physics.observer.particles import group_lift as GL
    lo, hi = GL.down_needs()["f2"]
    q, l = (factor(*x, EIGHTH) ** 2 for x in (("Q_down", "other"), ("L", "none")))
    return (f"one turn of the coloured field: the down quarks' f^2 = 1/cos^2 = {q:.3f} at an eighth turn (window "
            f"{lo:.3f}-{hi:.3f}), the leptons' f^2 = cos^2 = {l:.3f} where they need 1: the product is 1 at every angle")


def _leptons_under_the_downs_field() -> tuple[float, float]:
    import cmath

    from scipy.linalg import expm

    from physics.math import alphabet
    from physics.observer.particles import extended_koide as EK
    from physics.observer.particles import group_lift as GL
    from physics.observer.particles import lifted_wheel as LW
    hs, w = LW.higgs("leptons")
    A = sum(float(x) * LW._ad(h) for h, x in zip(hs, w))
    for k, x in GL._coloured_field("down"):
        A = A + x * LW._ad(k)
    U = expm(A)
    lefts, rights = LW._basis("leptons")
    B = np.array([[U[LW._idx(r), LW._idx(l)] for l in lefts] for r in rights])
    PL, PLi, amp = GL._wheel("leptons")
    c = amp * cmath.exp(alphabet.i() * EK.machine("leptons")[0])
    m = sorted(float(s) ** 2 for s in np.linalg.svd(B @ (np.eye(3) + c * PL + np.conj(c) * PLi), compute_uv=False))
    return m[1] / m[0], m[2] / m[1]


def lepton_miss_under_the_same_field() -> float:
    from physics.data import pdg
    me, mmu, mtau = (pdg.mass(x).value for x in ("S003", "S004", "S035"))
    a, b = _leptons_under_the_downs_field()
    return max(abs(a / (mmu / me) - 1), abs(b / (mtau / mmu) - 1))


def report_same_field() -> str:
    a, b = _leptons_under_the_downs_field()
    return (f"exp(ad Phi) with the down quarks' own coloured field on the leptons: ratios {a:.2f}, {b:.2f} against "
            f"206.77, 16.82: ONE-627's guard left this field off the leptons")
