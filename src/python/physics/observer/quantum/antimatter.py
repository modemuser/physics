"""Does antimatter fall? The walk's two branches dropped in the package's clock (run 2800). Chapter:
tests/observer/quantum/test_antimatter.py.

The massive walk has cos(omega) = cos(m) cos(phi) (observer.quantum.walk, CRY-623): at every momentum its phases come
in pairs +omega and -omega. The branch +omega is the particle, the branch -omega its antiparticle (the root's
opposite, dictionary.numbers.cp; run backward it is the particle run forward, ONE-204).

In a field the clock N = alpha/omega is the share of ticks a place gets (gravity; freeze): a walker's phase per tick
of the outside is N(x) times its phase per local tick. On one line of the net, with the walk's step U(k) of
quantum.walk.dirac1d_omega (cos omega = cos m cos k) and its generator H0 = i log U,

    H = sqrt(N) H0 sqrt(N),          psi(t) = exp(-i H t) psi(0)

(sqrt(N) on both sides keeps H Hermitian; to first order in the slope it is N H0). A packet at rest is put on one
branch (the positive or the negative part of H's spectrum) and let go. Its place follows

    x'' = -g N m / tan(m)            on both branches, g = dN/dx

since E = +-N omega(k) gives k' = -+g omega and x' = +-N d omega/dk, and the two signs multiply. The two branches'
falls agree to every digit computed: H and -H are carried into each other by a change of the walk's two rest states
that leaves every place's share untouched. A packet of finite width falls a little slower than this (its spread of
momenta, of order 1/(m width)^2). m/tan m = 1 - m^2/3
+ ... is the walk's own weight (gravity.walk_fall_speed_sq's factor); for any known particle m is tiny and x'' = -g N.
Nothing here reads a charge or a label: the fall is the same for a root and its opposite.

Floats (a wave on a line of places); the sizes are numerics, not physics.
"""
from __future__ import annotations

from functools import lru_cache
from typing import NamedTuple, Sequence

import numpy as np
from numpy.typing import NDArray

from physics.math import alphabet
from physics.observer.quantum import walk

I = alphabet.i()

BORROWED_LAWS: tuple[str, ...] = ("law_geodesic_metric",)

SITES = 512    # number: numerics, places on the line
WIDTH = 48.0    # number: numerics, the packet's width in places wide, so its spread of momenta is small beside m
SLOPE = 2.0e-4    # number: numerics, g = dN/dx a place weak, so the clock stays near 1 across the line
TICKS = 200    # number: numerics, how long the packet is followed
ELECTRON_SIZED = 0.05    # number: a stand-in, a small mass angle standing for a known particle's (theirs are far smaller still)


class Drop(NamedTuple):
    acceleration: float          # places a tick squared, fitted to the packet's mean place
    g: float                     # the clock's slope dN/dx
    clock: float                 # N where the packet is let go
    places: NDArray[np.float64]  # the mean place at each tick


def branch_phases(k: Sequence[float], m: float) -> tuple[list[float], list[float]]:
    """The massive walk's phases at momentum k that move with the mass, split by sign: (+omega's, -omega's)."""
    ph = [float(p) for p in walk.phases(walk.mass_tick(k, m))]
    edge = 1e-9
    plus = [p for p in ph if edge < p < alphabet.half_turn() - edge]
    minus = [p for p in ph if -alphabet.half_turn() + edge < p < -edge]
    return plus, minus


def shell_distance(k: Sequence[float], m: float) -> float:
    """How far the phases at mass angle -m (the conjugate) are from those at m: zero."""
    a = np.sort(walk.phases(walk.mass_tick(k, m)))
    b = np.sort(walk.phases(walk.mass_tick(k, -m)))
    return float(np.max(np.abs(a - b)))


def _generator(m: float, sites: int) -> NDArray[np.complex128]:
    """H0 = i log U on a ring of places: U(k) = [[cos m e^(-ik), -i sin m], [-i sin m, cos m e^(ik)]]."""
    ks = alphabet.turn() * np.fft.fftfreq(sites)
    h = np.zeros((sites, 2, 2), dtype=np.complex128)
    for n, k in enumerate(ks):
        u = np.array([[np.cos(m) * np.exp(-I * k), -I * np.sin(m)], [-I * np.sin(m), np.cos(m) * np.exp(I * k)]])
        w, v = np.linalg.eig(u)
        h[n] = (v * (I * np.log(w))) @ np.linalg.inv(v)
        h[n] = (h[n] + h[n].conj().T) / 2
    x = np.arange(sites)
    wave = np.exp(I * np.outer(x, ks))                                  # (place, k)
    out = np.zeros((2 * sites, 2 * sites), dtype=np.complex128)
    for a in range(2):
        for b in range(2):
            out[a::2, b::2] = (wave * h[:, a, b]) @ wave.conj().T / sites
    return out


@lru_cache(maxsize=None)
def drop(m: float, branch: int, slope: float = SLOPE, sites: int = SITES, ticks: int = TICKS, width: float = WIDTH) -> Drop:
    """A packet at rest on one branch (+1 the particle, -1 the antiparticle) let go where the clock is 1."""
    x = np.arange(sites)
    centre = sites // 2
    clock = 1.0 + slope * (x - centre)
    root = np.repeat(np.sqrt(clock), 2)
    ham = root[:, None] * _generator(m, sites) * root[None, :]
    ham = (ham + ham.conj().T) / 2
    e, v = np.linalg.eigh(ham)
    bell = np.exp(-((x - centre) ** 2) / (4 * width ** 2))
    keep = (e < 0) if branch < 0 else (e > 0)                            # one branch of H's spectrum
    best = None
    for sign in (+1.0, -1.0):                    # the walk's two rest states, (1, 1) and (1, -1): each branch has its own
        psi = np.zeros(2 * sites, dtype=np.complex128)
        psi[0::2], psi[1::2] = bell, sign * bell
        c = np.where(keep, v.conj().T @ psi, 0.0)
        if best is None or np.linalg.norm(c) > np.linalg.norm(best):
            best = c
    assert best is not None
    c = best / np.linalg.norm(best)
    places = np.empty(ticks + 1)
    for t in range(ticks + 1):
        p = v @ (np.exp(-I * e * t) * c)
        dens = np.abs(p[0::2]) ** 2 + np.abs(p[1::2]) ** 2
        places[t] = float(dens @ x) - centre
    ts = np.arange(ticks + 1, dtype=np.float64)
    a = 2 * float(np.polyfit(ts, places, 2)[0])
    return Drop(a, slope, 1.0, places)


def antimatter_over_matter(m: float) -> float:
    """The antiparticle's acceleration over the particle's, both towards the lower clock: ALPHA-g's a_gbar/g."""
    return drop(m, -1).acceleration / drop(m, +1).acceleration
