"""Kramers on the day's electron (run 2875).

The machine's time reversal: a mirror g of the fifteen (modem.stack.halves_mirror.keeping: g w = w^-1 g, the day vector
and u2 kept) lifted to E8's signs, sigma(E_a) = eta(a) E_(ga) with eta(a + b) = eta(a) eta(b) eps(ga, gb) eps(a, b)
(modem.screen.feynman.eps), simple roots +1; with complex conjugation K, T = sigma K and T^2 = diag(eta(a) eta(ga)).
Other lifts: eta (-1)^(a . y), squares chi_0(a) (-1)^((a + ga) . y), y in (Z/2)^8 (a in simple-root coordinates). The
electron's masses: the package's day D on the block e x L(-1) (observer.particles.masses, as in
observer.particles.forward_masses). Put in: nothing here.
"""
from __future__ import annotations

import itertools

import numpy as np

from collections.abc import Mapping
from physics.math import alphabet
from physics.cache import tick_cache
from physics.math import counts

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()

Root = tuple[int, ...]


@tick_cache()
def mirrors() -> tuple:
    from physics.modem.stack import halves_mirror as HM
    return HM.keeping()


@tick_cache()
def _image(i: int) -> Mapping:
    from physics.math.e8 import ROOTS
    from physics.modem.stack import halves_mirror as HM
    g = mirrors()[i]
    return {tuple(r): tuple(int(x) for x in HM.apply(g, r)) for r in ROOTS}


@tick_cache()
def _eta0(i: int) -> Mapping:
    from physics.math.e8 import ROOTS
    from physics.modem.screen.feynman import eps
    img = _image(i)
    roots = set(tuple(r) for r in ROOTS)
    eta: dict = {}
    simple = [tuple(1 if k == j else 0 for k in range(8)) for j in range(8)]
    for s in simple:
        eta[s] = 1
    frontier = list(simple)
    add = lambda a, b: tuple(x + y for x, y in zip(a, b))
    neg = lambda a: tuple(-x for x in a)
    while frontier:
        new = []
        for a in frontier:
            na = neg(a)
            if na not in eta:
                eta[na] = eta[a] * eps(a, na) * eps(img[a], img[na])
                new.append(na)
            for b in list(eta):
                c = add(a, b)
                if c in roots and c not in eta:
                    eta[c] = eta[a] * eta[b] * eps(img[a], img[b]) * eps(a, b)
                    new.append(c)
        frontier = new
    return eta


def lift_is_an_automorphism(i: int) -> bool:
    from physics.math.e8 import ROOTS
    from physics.modem.screen.feynman import eps
    eta, img = _eta0(i), _image(i)
    roots = set(tuple(r) for r in ROOTS)
    if len(eta) != counts.ROOT_COUNT:
        return False
    for a in eta:
        for b in eta:
            c = tuple(x + y for x, y in zip(a, b))
            if c in roots and eta[c] != eta[a] * eta[b] * eps(img[a], img[b]) * eps(a, b):
                return False
            if not any(c) and eta[b] != eta[a] * eps(a, b) * eps(img[a], img[b]):
                return False
    return True


def _eta(i: int, y) -> dict:
    return {a: e * (-1) ** (sum(x * z for x, z in zip(a, y)) % 2) for a, e in _eta0(i).items()}


def _sigma(i: int, y) -> np.ndarray:
    from physics.math.e8 import INDEX, ROOTS
    eta, img = _eta(i, y), _image(i)
    S = np.zeros((counts.ROOT_COUNT, counts.ROOT_COUNT))
    for a in ROOTS:
        S[INDEX[img[tuple(a)]], INDEX[a]] = eta[tuple(a)]
    return S


@tick_cache()
def _sides():
    from physics.math.e8 import INDEX
    from physics.observer.particles import forward_masses as FM
    e, L = FM._sides()
    return [INDEX[p.root] for p in e], [INDEX[p.root] for p in L]


@tick_cache()
def _block() -> np.ndarray:
    from physics.observer.particles import forward_masses as FM
    e, L = _sides()
    return FM._day(0)[np.ix_(e, L)]


def day_is_real() -> bool:
    return bool(np.allclose(_block().imag, 0, atol=1e-9))


def conjugation_pairs_the_modes() -> bool:
    """K carries mode k to -k (the tick is real) and keeps every mass: the masses of k and -k agree."""
    from physics.observer.particles import forward_masses as FM
    mm = FM.mass_of_mode(0)
    return all(sorted(mm.get(k, [])) == sorted(mm.get(-k, [])) for k in (1, 2))


def keeps_the_masses(i: int, y) -> bool:
    """sigma maps e to e and L(-1) to L(-1) and sigma D sigma^-1 = conj(D) = D on the block."""
    e, L = _sides()
    S = _sigma(i, y)
    Se, SL = S[np.ix_(e, e)], S[np.ix_(L, L)]
    if not (np.allclose(np.abs(Se).sum(0), 1) and np.allclose(np.abs(SL).sum(0), 1)):
        return False
    B = _block()
    return bool(np.allclose(Se @ B.conj() @ SL.T, B, atol=1e-9))


def square_on_the_electron(i: int, y) -> tuple[int, ...]:
    from physics.math.e8 import ROOTS
    e, L = _sides()
    eta, img = _eta(i, y), _image(i)
    return tuple(eta[tuple(ROOTS[j])] * eta[img[tuple(ROOTS[j])]] for j in e + L)


@tick_cache()
def survey() -> tuple:
    """(mirror, y, keeps the masses, T^2 on e, T^2 on L(-1)) for every mirror and lift."""
    e, _ = _sides()
    out = []
    for i in range(len(mirrors())):
        for y in itertools.product((0, 1), repeat=8):
            sq = square_on_the_electron(i, y)
            out.append((i, y, keeps_the_masses(i, y), sq[:len(e)], sq[len(e):]))
    return tuple(out)


def kramers_time_reversals() -> list:
    return [(i, y) for i, y, keep, se, sl in survey() if keep and set(se) == {-1} and set(sl) == {-1}]


@tick_cache()
def _e_modes():
    """The lifted tick's sixth power on the e roots and its eigenvectors with their ring modes."""
    from physics.modem.screen import feynman as F
    e, _ = _sides()
    S6 = np.linalg.matrix_power(F.tick().astype(float), 6)[np.ix_(e, e)]
    vals, vecs = np.linalg.eig(S6)
    ks = [int(round(np.angle(v) / (alphabet.turn() / 5))) for v in vals]
    return S6, vecs, ks


def maps_mode(i: int, y, antiunitary: bool) -> dict:
    """k -> the mode of sigma v (or sigma conj(v) for T = sigma K), on the e roots."""
    e, _ = _sides()
    S6, vecs, ks = _e_modes()
    Se = _sigma(i, y)[np.ix_(e, e)]
    out = {}
    for v, k in zip(vecs.T, ks):
        u = Se @ (v.conj() if antiunitary else v)
        lam = (u.conj() @ S6 @ u) / (u.conj() @ u)
        out[k] = int(round(np.angle(lam) / (alphabet.turn() / 5)))
    return out


def pairs_k_with_minus_k(t) -> bool:
    i, y = t
    return all(maps_mode(i, y, True)[k] == -k for k in maps_mode(i, y, True))


def keeping_lifts() -> list:
    return [(i, y) for i, y, keep, *_ in survey() if keep]


def keeping_lifts_square_to_plus_one() -> bool:
    return all(set(se) == {1} and set(sl) == {1} for _, _, keep, se, sl in survey() if keep)


def every_lift_keeps_the_five_e() -> bool:
    e, _ = _sides()
    return len(e) == 5 and all(np.allclose(np.abs(_sigma(i, (0,) * 8)[np.ix_(e, e)]).sum(0), 1)
                               for i in range(len(mirrors())))


def why_not() -> str:
    return ("no lift of a time-reversing mirror squares to -1 on the electron: every mirror keeps the five e states "
            "(an odd number), so a real signed permutation with square -1 there would need det^2 = -1; the 120 lifts "
            "that keep the day's masses all square to +1 on e and L(-1), survey " + str(dict(summary())) + "; the "
            "pairing of k with -k is the day's reality (K, K^2 = +1) and the unitary mirror lift, not a Kramers pair")


def summary() -> dict:
    from collections import Counter
    return Counter((keep, tuple(sorted(Counter(se).items())), tuple(sorted(Counter(sl).items())))
                   for _, _, keep, se, sl in survey())
