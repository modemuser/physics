"""The generation wheel built in E8 with its signs (run 2887).

Every piece from E8's signed bracket (math.e8.bracket): the generation cycle P = s_(L1 - L2) s_(L2 - L3) (the
reflections in the differences of the generations' left doublets, ring roots) lifted into the algebra by Tits's

    n_a = exp(ad E_a) exp(ad E_-a) exp(ad E_a)        ([E_a, E_-a] = -H_a here, so (E_a, -E_-a, H_a) is an sl2 triple),

an automorphism carrying E_b to +- E_(s_a b); the sector's Higgs H (the electrons' and the down quarks' one doublet
root; for the up quarks the P-invariant vector in the span of the doublet roots they join their generations
through); and the mass matrix from the left generations to the right ones

    M = Y (1 + c P_L + conj(c) P_L^-1),   Y = ad H,   |c|^2 = 1/2,   arg c = the sector's switch side product,

the masses the squares of M's singular values (the two halves). When H is kept by P (up to sign) the signs of Y drop
out of the masses and one sign is left: sigma = P_lift^3 on the left generations (+1: Koide's phase; -1: the phase
moved by a sixth of a turn). Put in: nothing; one colour is read for the quarks (P keeps colour).
"""
from __future__ import annotations

import cmath
import math
from functools import lru_cache

import numpy as np

from physics.cache import tick_cache
from physics.math import alphabet

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()        # Tits's lift (Tits 1966) is mathematics, no law
CHARGE = {"L": -1, "e": -1, "Q_up": "2/3", "Q_down": "-1/3", "u": "2/3", "d": "-1/3"}
SECTORS = {"leptons": ("L", "e"), "down": ("Q_down", "d"), "up": ("Q_up", "u")}


def _root(r) -> tuple[int, ...]:
    return tuple(int(x) for x in r)


def _idx(r) -> int:
    from physics.math import e8
    return e8.INDEX[e8.Root(_root(r))]


@lru_cache(maxsize=None)
def _ad(r) -> np.ndarray:
    from physics.math.e8 import bracket as B
    return B.ad_matrices()[_idx(r)].astype(float)


def _exp_nilpotent(N: np.ndarray) -> np.ndarray:
    out, term = np.eye(N.shape[0]), np.eye(N.shape[0])
    for k in range(1, 8):
        term = term @ N / k
        if not term.any():
            break
        out = out + term
    return out


@lru_cache(maxsize=None)
def lift(a) -> np.ndarray:
    """Tits's lift of the reflection in the root a, as a matrix on the 248 basis vectors (columns)"""
    ea, fa = _exp_nilpotent(_ad(a)), _exp_nilpotent(_ad(tuple(-x for x in a)))
    return np.rint(ea @ fa @ ea)


def _reflect(v, a) -> tuple[int, ...]:
    from physics.math.e8 import inner
    return _root(np.array(v) - inner(v, a) * np.array(a))


def lift_is_automorphism(a, trials: int = 2) -> bool:
    from physics.math.e8 import bracket as B
    n = lift(a)
    rng = np.random.default_rng(0)
    for _ in range(trials):
        x, y = rng.integers(-2, 3, B.DIM), rng.integers(-2, 3, B.DIM)
        if not np.allclose(B.bracket(n @ x, n @ y), n @ B.bracket(x, y)):
            return False
    return True


def lift_carries_roots(a) -> bool:
    from physics.math import e8
    n = lift(a)
    for b in e8.ROOTS:
        col = n[:, _idx(b)]
        nz = np.nonzero(col)[0]
        if len(nz) != 1 or abs(col[nz[0]]) != 1 or nz[0] != _idx(_reflect(b, a)):
            return False
    return True


# ------------------------------------------------------------------------------------------------ the generations

@tick_cache()
def generation_roots(name: str) -> tuple:
    """one root per generation (generations in order), one colour for the quarks: the left's first colour, the right's
    the colour that joins it"""
    from physics.observer.dictionary import generations as G
    base = name.split("_")[0]
    out = []
    for g in G.places():
        out.append(sorted(_root(p.root) for p in G.member(base, CHARGE[name], g)))
    return tuple(tuple(x) for x in out)


@tick_cache()
def cycle_roots() -> tuple:
    (l1,), (l2,), (l3,) = generation_roots("L")
    return _root(np.array(l1) - l2), _root(np.array(l2) - l3)


@tick_cache()
def cycle_lift() -> np.ndarray:
    a, b = cycle_roots()
    return lift(a) @ lift(b)


def cycle(v) -> tuple[int, ...]:
    a, b = cycle_roots()
    return _reflect(_reflect(v, b), a)


def _gen_map(name: str) -> dict | None:
    """g -> g' with the cycle carrying generation g's roots onto generation g''s, else None"""
    gens = generation_roots(name)
    out = {}
    for i, rs in enumerate(gens):
        imgs = {cycle(r) for r in rs}
        js = [j for j, ss in enumerate(gens) if imgs <= set(ss)]
        if len(js) != 1:
            return None
        out[i] = js[0]
    return out


def cycle_carries_generations(name: str) -> bool:
    names = ("Q_up", "Q_down") if name == "Q" else (name,)
    ref = _gen_map("L")
    return ref is not None and all(_gen_map(n) == ref for n in names)


def _restricted(roots: list) -> np.ndarray:
    """the lifted cycle on span{E_r}: a signed permutation (columns)"""
    P = cycle_lift()
    idx = [_idx(r) for r in roots]
    return P[np.ix_(idx, idx)]


@tick_cache()
def _basis(sector: str) -> tuple[tuple, tuple]:
    """(left roots, right roots), one a generation in order; the quarks' right roots the colour that joins the left"""
    from physics.observer.dictionary import generations as G
    left_name, right_name = SECTORS[sector]
    lefts = [rs[0] for rs in generation_roots(left_name)]
    rights = []
    for g, rs in enumerate(generation_roots(right_name)):
        ok = [r for r in rs if any(G.joins(l, r) for l in lefts)]
        rights.append(ok[0])
    return tuple(lefts), tuple(rights)


def sigma() -> int:
    lefts, _ = _basis("leptons")
    P3 = np.linalg.matrix_power(_restricted(list(lefts)), 3)
    assert np.allclose(P3, P3[0, 0] * np.eye(3))
    return int(P3[0, 0])


# ------------------------------------------------------------------------------------------------ the Higgs

def higgs_roots(sector: str) -> list:
    """the doublet roots the sector's generations join through (right - left, joined pairs)"""
    from physics.math import e8
    lefts, rights = _basis(sector)
    roots = {e8.Root(r) for r in e8.ROOTS}
    out = []
    for l in lefts:
        for r in rights:
            h = _root(np.array(r) - l)
            if e8.Root(h) in roots and h not in out:
                out.append(h)
    return out


def higgs(sector: str) -> tuple[list, np.ndarray] | None:
    """(roots, weights): the P-invariant vector in the span of the sector's Higgs roots, None if there is none"""
    hs = higgs_roots(sector)
    if len(hs) == 1:
        return hs, np.array([1.0])
    if {cycle(h) for h in hs} != set(hs):
        return None
    R = _restricted(hs)
    vals, vecs = np.linalg.eig(R)
    one = [k for k, v in enumerate(vals) if abs(v - 1) < 1e-9]
    if len(one) != 1:
        return None
    w = np.real_if_close(vecs[:, one[0]])
    return hs, np.real(w / w[np.argmax(abs(w))])


def cycle_keeps_higgs() -> bool:
    (h,) = higgs_roots("leptons")
    return cycle(h) == h


def higgs_sign(sector: str) -> int | None:
    """the lifted cycle on the sector's Higgs vector: +1 kept, -1 turned over"""
    hw = higgs(sector)
    if hw is None:
        return None
    hs, w = hw
    v = np.zeros(len(hs))
    v[:] = w
    out = _restricted(hs) @ v
    return int(round(float(out @ v / (v @ v))))


def yukawa(sector: str) -> np.ndarray | None:
    """Y[j, i]: the coefficient of E_(right_j) in [H, E_(left_i)]"""
    from physics.math.e8 import bracket as B
    hw = higgs(sector)
    if hw is None:
        return None
    hs, w = hw
    lefts, rights = _basis(sector)
    H = np.zeros(B.DIM)
    for h, x in zip(hs, w):
        H[_idx(h)] = x
    Y = np.zeros((3, 3))
    for i, l in enumerate(lefts):
        e = np.zeros(B.DIM)
        e[_idx(l)] = 1
        out = B.bracket(H, e)
        for j, r in enumerate(rights):
            Y[j, i] = out[_idx(r)]
    return Y


def up_null_is_the_kept_mode() -> bool:
    """the up Yukawa has one null vector, and it is the lifted cycle's eigenvector of value 1 on the left generations"""
    Y = yukawa("up")
    _, s, vt = np.linalg.svd(Y)
    if not (s[-1] < 1e-9 < s[-2]):
        return False
    lefts, _ = _basis("up")
    PL = _restricted(list(lefts))
    null = vt[-1]
    return np.allclose(PL @ null, null)


def _c(sector: str) -> complex:
    from physics.observer.particles import compound_masses as CM
    from physics.observer.particles import up_construction as UC
    return math.sqrt(float(CM.amplitude_squared())) * cmath.exp(alphabet.i() * UC.phase(sector))


def mass_matrix(sector: str) -> np.ndarray | None:
    Y = yukawa(sector)
    if Y is None:
        return None
    lefts, _ = _basis(sector)
    PL = _restricted(list(lefts))
    c = _c(sector)
    return Y @ (np.eye(3) + c * PL + np.conj(c) * np.linalg.inv(PL))


def masses(sector: str) -> list[float] | None:
    M = mass_matrix(sector)
    return None if M is None else sorted(float(s) ** 2 for s in np.linalg.svd(M, compute_uv=False))


def ratios(ms) -> tuple[float, float]:
    return (ms[1] / ms[0] if ms[0] > 1e-12 else math.inf), ms[2] / ms[1]


def lepton_ratio_miss() -> float:
    from physics.data import pdg
    me, mmu, mtau = (pdg.mass(x).value for x in ("S003", "S004", "S035"))
    ms = masses("leptons")
    a, b = ratios(ms)
    return max(abs(a / (mmu / me) - 1), abs(b / (mtau / mmu) - 1))


def hits(sector: str) -> bool:
    from physics.observer.particles import phase_power as PP
    ms = masses(sector)
    if ms is None or ms[0] <= 1e-12:
        return False
    return all(lo <= x <= hi for x, (lo, hi) in zip(ratios(ms), PP.window(sector)))


def report(sector: str) -> str:
    ms = masses(sector)
    hw = higgs(sector)
    head = (f"sigma {sigma()}; {sector}: Higgs roots {len(higgs_roots(sector))}, "
            f"{'no P-invariant Higgs' if hw is None else 'Higgs kept with sign ' + str(higgs_sign(sector))}")
    if ms is None:
        return head
    Y = yukawa(sector)
    a, b = ratios(ms)
    tail = ""
    if sector != "leptons":
        from physics.observer.particles import phase_power as PP
        (a0, a1), (b0, b1) = PP.window(sector)
        tail = f"; measured {a0:.1f}-{a1:.1f}, {b0:.1f}-{b1:.1f}"
    return (f"{head}; Y's singular values {np.round(np.linalg.svd(Y, compute_uv=False), 4).tolist()}; masses "
            f"{np.round(ms, 6).tolist()}, ratios {a:.2f}, {b:.2f}{tail}")
