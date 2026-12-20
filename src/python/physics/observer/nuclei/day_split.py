"""The bottom of the nucleus (13 Dec, notes/NUCLEUS-BOTTOM.md): a root's day split into its charge part, its neutrino
part and the rest; how each part spreads between holons on the raster with twelve neighbours; the balance of holons.

One day convention: the thirty bits g_t = <w^t a, theta>, t = 0..29 (modem.readout.bits, CRY-1480); E and O the sums on
even and odd ticks. Then (CRY-1559) Y = -(E + O)/6, T3 = (E - O)/30, Q = -(2E + 3O)/15. (observer.nuclei.census._eo_bits begins
the day one tick later, so E and O are swapped there; `eo` here is the one convention.)

    eo(r)              (E, O)
    charge(r)          -(2E + 3O)/15
    parts(r)           (c, a): c = (2E + 3O)/sqrt(195) along the charge, a = (3E - 2O)/sqrt(195) along the neutrino's day
    pair_parts(r, s)   (c_r c_s, a_r a_s, rest) with rest = V_r . V_s - c_r c_s - a_r a_s
    spread(mu)         the raster's spread of a count that is taken in with share mu at each pixel it passes:
                       K_mu = 1 / (1 - (1 - mu) lambda), lambda = (cx cy + cy cz + cz cx)/3; mu = 0 is the free spread g,
                       fixed at the origin by Watson's integral for this raster (closed form below, mathematics)
    balance(...)       D = sum over pairs of holons x, y of [cc g + aa K_nu + rest K_rest](x - y), each kernel / its value at 0
    cross_terms(a, b)  the cross terms of two roots over E8's form, the modem's four parts and the day (run 2354)
    frequency_overlaps(roots)       the day's overlaps by frequency k of 30 (FFT of the thirty bits; run 2346)
    kernel_at_frequency(k)          the raster's spread carried by one turn per step e^{i q}, q = 2 pi k / 30, nothing put in
    balance_by_frequency(...)       D split by frequency: sum over k of OV_k x kernel_k
    best_roots_by_frequency(...)    least D over every choice of one root a pixel (exhaustive)
    lowest_by_sweeps(...)           least D by single-pixel sweeps (not proven lowest)
    round_sites(n)                  the n pixels nearest the origin
    holding_balance(...)            D of holons that are all mutual neighbours (run 2357), via `balance`
    best_holding(...)               least D over the roots a holding of singles / deuteron holons can take

Further put-ins for the frequency form: none; each frequency of the day is carried by its own turn per step (no mu).
Reached: runs 2346, 2354, 2357 (their printed numbers are the tests).

What is put in here: the raster with twelve neighbours; which kernel each part uses and its mu (arguments, no defaults
that carry physics: mu_nu = 1/2 was a floated idea of 8 Dec, not a premise). Nothing measured.
"""
from __future__ import annotations
from physics.math import alphabet
from physics.machine.tick import DAY  # a 30 is the day: thirty ticks

import itertools
import math
from fractions import Fraction
from typing import Sequence

import numpy as np

from physics.math import e8
from physics.cache import freeze
from physics.modem.readout import bits
from physics.modem import modulation as _modem
from physics.math.e8 import Root

Site = tuple[int, int, int]

def watson_fcc() -> float:
    """g(0) of the face-centred cubic raster, (1/pi^3) int_[0,pi]^3 d^3k / (1 - lambda) = 3 x Watson's integral
    W_fcc = 3 Gamma(1/3)^6 / (2^(14/3) pi^4) (Watson 1939; mathematics, checked numerically 13 Dec); pi the half turn."""
    return 9 * math.gamma(1 / 3) ** 6 / (2 ** (14 / 3) * alphabet.half_turn() ** 4)


def day(r: Root) -> tuple[int, ...]:
    return bits(r)


def eo(r: Root) -> tuple[int, int]:
    v = bits(r)
    return sum(v[0::2]), sum(v[1::2])


def charge(r: Root) -> Fraction:
    E, O = eo(r)
    return Fraction(-(2 * E + 3 * O), 15)


def parts(r: Root) -> tuple[float, float]:
    E, O = eo(r)
    s = math.sqrt(195)
    return (2 * E + 3 * O) / s, (3 * E - 2 * O) / s


def pair_parts(r: Root, s: Root) -> tuple[float, float, float]:
    cr, ar = parts(r)
    cs, as_ = parts(s)
    vv = sum(x * y for x, y in zip(bits(r), bits(s)))
    return cr * cs, ar * as_, vv - cr * cs - ar * as_


@alphabet.turn_cache(maxsize=16)
def _kernel_table(mu: float, L: int = 64) -> np.ndarray:
    """K(x)/K(0) on an L-periodic box (x, y, z mod L); mu = 0: the free spread, origin set by Watson's integral."""
    kk = alphabet.turn() * np.arange(L) / L
    c = np.cos(kk)
    cx, cy, cz = c[:, None, None], c[None, :, None], c[None, None, :]
    lam = (cx * cy + cy * cz + cz * cx) / 3
    if mu > 0:
        K = np.fft.ifftn(1.0 / (1.0 - (1.0 - mu) * lam)).real
        return freeze(K / K[0, 0, 0])
    d = 1 - lam
    sing = d < 1e-12
    inv = np.where(sing, 0.0, 1.0 / np.where(sing, 1.0, d))
    F = np.fft.ifftn(inv).real
    w = watson_fcc()
    g = w - (F[0, 0, 0] - F)
    return freeze(g / w)


def spread(mu: float, x: Site, L: int = 64) -> float:
    """K_mu(x)/K_mu(0) for a displacement x on the raster (x + y + z even)."""
    assert (x[0] + x[1] + x[2]) % 2 == 0
    t = _kernel_table(float(mu), L)
    return float(t[x[0] % L, x[1] % L, x[2] % L])


def balance(sites: Sequence[Site], roots: Sequence[Root], mu_charge: float = 0.0, mu_nu: float = 0.0,
            mu_rest: float = 0.0, L: int = 64) -> float:
    """D of holons at the given sites holding the given roots: each part spread by its own kernel (mu = 1 keeps a part
    inside its holon). The diagonal x = y gives each holon's own day length |V|^2."""
    D = 0.0
    for i, (x, r) in enumerate(zip(sites, roots)):
        for j, (y, s) in enumerate(zip(sites, roots)):
            cc, aa, rr = pair_parts(r, s)
            d = (x[0] - y[0], x[1] - y[1], x[2] - y[2])
            kc = spread(mu_charge, d, L) if mu_charge < 1 else float(i == j)
            ka = spread(mu_nu, d, L) if mu_nu < 1 else float(i == j)
            kr = spread(mu_rest, d, L) if mu_rest < 1 else float(i == j)
            D += cc * kc + aa * ka + rr * kr
    return D


# ---------------------------------------------------------------- cross terms of two roots (run 2354)

PARTS = (1, 2, 3, 5)     # the modem's four parts


def cross_terms(a: Root, b: Root) -> dict[str, Fraction]:
    """Cross terms of two roots: 'E8' = <a, b>; 'part d' = (|p_d(a) + p_d(b)|^2 - |p_d(a)|^2 - |p_d(b)|^2)/2 for each
    of the modem's parts d in (1, 2, 3, 5); 'day' = sum_t g_t(a) g_t(b). Exact."""
    fa, fb = tuple(Fraction(x) for x in a), tuple(Fraction(x) for x in b)
    out: dict[str, Fraction] = {"E8": Fraction(e8.inner(a, b))}
    for d in PARTS:
        pa, pb = _modem.piece(fa, d), _modem.piece(fb, d)
        out[f"part{d}"] = (_modem.norm(tuple(x + y for x, y in zip(pa, pb))) - _modem.norm(pa) - _modem.norm(pb)) / 2
    out["day"] = Fraction(sum(x * y for x, y in zip(bits(a), bits(b))))
    return out


# ---------------------------------------------------------------- the day by frequency (run 2346)

def frequency_overlaps(roots: Sequence[Root]) -> dict[int, np.ndarray]:
    """OV[k], k in 0..15 as folded (k ~ 30 - k): the day's overlap matrix carried by frequency k of 30,
    OV[k] = (1/30) sum_{q in {k, 30-k}} Re(F_q F_q^dagger), F the FFT of the thirty bits. Only frequencies present are
    returned; sum_k OV[k] = V V^T (the days' overlaps)."""
    V = np.array([bits(r) for r in roots], float)
    Fv = np.fft.fft(V, axis=1)
    ks = sorted({min(k, DAY - k) for k in range(DAY) if np.abs(Fv[:, k]).max() > 1e-9})
    return {k: sum(np.real(np.outer(Fv[:, q], Fv[:, q].conj())) for q in {k, (DAY - k) % DAY}) / DAY for k in ks}


@alphabet.turn_cache(maxsize=16)
def kernel_at_frequency(k: int, L: int = 144) -> np.ndarray:
    """K_k(x)/K_k(0) on an L-periodic box: the raster's spread (twelve neighbours) when a count is turned by
    e^{i q} per step, q = 2 pi k / 30: Re of the inverse transform of 1/(1 - e^{i q} lambda); k = 0 is the free spread."""
    full_turn = alphabet.turn()
    if k == 0:
        return _kernel_table(0.0, L)
    kk = full_turn * np.arange(L) / L
    c = np.cos(kk)
    lam = (c[:, None, None] * c[None, :, None] + c[None, :, None] * c[None, None, :]
           + c[None, None, :] * c[:, None, None]) / 3
    Kc = np.fft.ifftn(1 / (1 - alphabet.spiral(Fraction(k, DAY)) * lam)).real
    return freeze(Kc / Kc[0, 0, 0])


def balance_by_frequency(sites: Sequence[Site], idx: Sequence[int], overlaps: dict[int, np.ndarray],
                         L: int = 144) -> tuple[float, dict[int, float]]:
    """D = sum_k sum_{x,y} OV_k[s_x, s_y] K_k(x - y) for holons at `sites` holding the roots with row numbers `idx`
    in the overlaps; returns (D, D by frequency)."""
    o = np.array(sites)
    dif = np.abs(o[:, None, :] - o[None, :, :]) % L
    s = list(idx)
    by_k = {k: float((ov[np.ix_(s, s)] * kernel_at_frequency(k, L)[dif[..., 0], dif[..., 1], dif[..., 2]]).sum())
            for k, ov in overlaps.items()}
    return sum(by_k.values()), by_k


def best_roots_by_frequency(sites: Sequence[Site], overlaps: dict[int, np.ndarray], is_proton: Sequence[int],
                            n_protons: int, L: int = 144) -> tuple[float, dict[int, float], tuple[int, ...]]:
    """Least D over every choice of one root a pixel (with n_protons of them protons), exhaustive."""
    n_roots = len(is_proton)
    flag = np.array(is_proton)
    best = None
    for s in itertools.product(range(n_roots), repeat=len(sites)):
        if flag[list(s)].sum() != n_protons:
            continue
        t, by_k = balance_by_frequency(sites, s, overlaps, L)
        if best is None or t < best[0]:
            best = (t, by_k, s)
    assert best is not None
    return best


def round_sites(n: int, reach: int = 6) -> list[Site]:
    """The n raster pixels (x + y + z even) nearest the origin, ties by coordinates."""
    pts = [p for p in itertools.product(range(-reach, reach + 1), repeat=3) if sum(p) % 2 == 0]
    return sorted(pts, key=lambda p: (sum(x * x for x in p), p))[:n]


def lowest_by_sweeps(sites: Sequence[Site], overlaps: dict[int, np.ndarray], rng: np.random.Generator,
                     n_roots: int = 20, starts: int = 20, L: int = 144) -> tuple[float, np.ndarray]:
    """Least D by single-pixel sweeps from random starts (a local search; not proven lowest)."""
    o = np.array(sites)
    dif = np.abs(o[:, None, :] - o[None, :, :]) % L
    Km = {k: kernel_at_frequency(k, L)[dif[..., 0], dif[..., 1], dif[..., 2]] for k in overlaps}
    n = len(sites)
    best: tuple[float, np.ndarray] = (1e18, np.zeros(n, dtype=int))
    for _ in range(starts):
        s = rng.integers(n_roots, size=n)
        for _sweep in range(80):
            changed = False
            for x in rng.permutation(n):
                e = np.zeros(n_roots)
                for k, ov in overlaps.items():
                    w = Km[k][x].copy()
                    w[x] = 0
                    e += 2 * ov[:, s] @ w
                t = int(np.argmin(e))
                if e[t] < e[s[x]] - 1e-10:
                    s[x] = t
                    changed = True
            if not changed:
                break
        tot = sum(float((ov[np.ix_(s, s)] * Km[k]).sum()) for k, ov in overlaps.items())
        if tot < best[0]:
            best = (tot, s.copy())
    return best


# ---------------------------------------------------------------- holons holding singles or deuterons (run 2357)

# A holder is a pixel; up to four holders that are all neighbours of each other (a tetrahedron of the raster).
TETRAHEDRON: tuple[Site, ...] = ((0, 0, 0), (1, 1, 0), (1, 0, 1), (0, 1, 1))


def holding_balance(roots: Sequence[Root], mu_charge: float = 0.0, mu_nu: float = 0.0, mu_rest: float = 0.0) -> float:
    """D of holders that are mutual neighbours, each holding one root (`balance` on the tetrahedron)."""
    return balance(TETRAHEDRON[:len(roots)], roots, mu_charge, mu_nu, mu_rest)


def best_holding(holding: str, pools: dict[str, Sequence[Root]], mus: tuple[float, float, float]) -> tuple[float, tuple[int, ...]]:
    """Least D over the roots a holding can take: `holding` a string of kinds, e.g. 'ppnn' or 'dn', each kind a pool of
    roots (distinct roots within a kind); the holders are mutual neighbours. Returns (D, indices into the kinds' pools
    concatenated in the order of `pools`). Same D as `holding_balance`, with the pair matrices made once."""
    names = list(pools)
    allr = [r for k in names for r in pools[k]]
    offset = {k: sum(len(pools[j]) for j in names[:i]) for i, k in enumerate(names)}
    n = len(allr)
    cc = np.zeros((n, n))
    aa = np.zeros((n, n))
    rr = np.zeros((n, n))
    own = np.array([sum(x * x for x in day(r)) for r in allr], float)
    for i in range(n):
        for j in range(n):
            cc[i, j], aa[i, j], rr[i, j] = pair_parts(allr[i], allr[j])
    nn = (1, 1, 0)
    w = tuple(spread(m, nn) if m < 1 else 0.0 for m in mus)
    M = cc * w[0] + aa * w[1] + rr * w[2]
    best_D, arg = 1e9, ()
    for combo in itertools.product(*[range(offset[k], offset[k] + len(pools[k])) for k in holding]):
        if len(set(combo)) < len(combo):
            continue
        idx = list(combo)
        sub = M[np.ix_(idx, idx)]
        D = own[idx].sum() + sub.sum() - np.trace(sub)
        if D < best_D:
            best_D, arg = float(D), tuple(combo)
    return best_D, arg
