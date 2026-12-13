"""The bottom of the nucleus (13 Dec, notes/NUCLEUS-BOTTOM.md): a root's day split into its charge part, its neutrino
part and the rest; how each part spreads between holons on the raster with twelve neighbours; the balance of holons.

One day convention: the thirty bits g_t = <W^t a, theta>, t = 0..29 (machine.tick.bits, CRY-1480); E and O the sums on
even and odd ticks. Then (CRY-1559) Y = -(E + O)/6, T3 = (E - O)/30, Q = -(2E + 3O)/15. (light.nucleus._eo_bits begins
the day one tick later, so E and O are swapped there; `eo` here is the one convention.)

    eo(r)              (E, O)
    charge(r)          -(2E + 3O)/15
    parts(r)           (c, a): c = (2E + 3O)/sqrt(195) along the charge, a = (3E - 2O)/sqrt(195) along the neutrino's day
    pair_parts(r, s)   (c_r c_s, a_r a_s, rest) with rest = V_r . V_s - c_r c_s - a_r a_s
    spread(mu)         the raster's spread of a count that is taken in with share mu at each pixel it passes:
                       K_mu = 1 / (1 - (1 - mu) lambda), lambda = (cx cy + cy cz + cz cx)/3; mu = 0 is the free spread g,
                       fixed at the origin by Watson's integral for this raster (closed form below, mathematics)
    balance(...)       D = sum over pairs of holons x, y of [cc g + aa K_nu + rest K_rest](x - y), each kernel / its value at 0

What is put in here: the raster with twelve neighbours; which kernel each part uses and its mu (arguments, no defaults
that carry physics: mu_nu = 1/2 was a floated idea of 8 Dec, not a premise). Nothing measured.
"""
from __future__ import annotations

import math
from fractions import Fraction
from functools import lru_cache
from typing import Sequence

import numpy as np

from physics.machine.tick import bits

Root = tuple[int, ...]
Site = tuple[int, int, int]

# g(0) of the face-centred cubic raster, (1/pi^3) int_[0,pi]^3 d^3k / (1 - lambda) = 3 x Watson's integral
# W_fcc = 3 Gamma(1/3)^6 / (2^(14/3) pi^4) (Watson 1939; mathematics, checked numerically 13 Dec):
WATSON_FCC = 9 * math.gamma(1 / 3) ** 6 / (2 ** (14 / 3) * math.pi ** 4)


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


@lru_cache(maxsize=16)
def _kernel_table(mu: float, L: int = 64) -> np.ndarray:
    """K(x)/K(0) on an L-periodic box (x, y, z mod L); mu = 0: the free spread, origin set by Watson's integral."""
    kk = 2 * np.pi * np.arange(L) / L
    c = np.cos(kk)
    cx, cy, cz = c[:, None, None], c[None, :, None], c[None, None, :]
    lam = (cx * cy + cy * cz + cz * cx) / 3
    if mu > 0:
        K = np.fft.ifftn(1.0 / (1.0 - (1.0 - mu) * lam)).real
        return K / K[0, 0, 0]
    d = 1 - lam
    sing = d < 1e-12
    inv = np.where(sing, 0.0, 1.0 / np.where(sing, 1.0, d))
    F = np.fft.ifftn(inv).real
    g = WATSON_FCC - (F[0, 0, 0] - F)
    return g / WATSON_FCC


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
