"""The modem's numbers: whole numbers of the structure times the modem's irrationals, and how surprising a hit is
(run 2378).

The machine counts (whole numbers) and shares (rationals); the modem adds roots, phi, e and pi (logarithms from the
Mercator, pi from full turns). An observed value that is not a fraction should read as

    (a / b) pi^i phi^j e^k sqrt2^l sqrt3^m,     a, b from INTEGERS, |i|, ..., |m| <= MAX_POWER.

The alphabet is declared here, before any target. A hit is worth as much as it is unlikely: `chance` moves the target
by random factors and counts how often an expression as small or smaller lands as close.
"""
from __future__ import annotations

import math
from dataclasses import dataclass
from itertools import product

import numpy as np

from physics import alphabet, counts

INTEGERS = tuple(range(1, 13)) + (16, 24, counts.DAY, 2 * counts.DAY, counts.YEAR, counts.ROOT_COUNT, counts.DIMENSION)
IRRATIONAL_NAMES = ("pi", "phi", "e", "sqrt2", "sqrt3")


def irrationals() -> tuple[tuple[str, float], ...]:
    """the alphabet's irrationals (name, value), pi the half turn read once, phi and e the alphabet's"""
    return tuple(zip(IRRATIONAL_NAMES, (alphabet.half_turn(), alphabet.phi(), alphabet.e(), math.sqrt(2), math.sqrt(3))))
MAX_POWER = 5


@dataclass(frozen=True)
class Expression:
    a: int
    b: int
    powers: tuple[int, ...]       # exponents of IRRATIONAL_NAMES in order
    value: float
    size: int

    def __str__(self) -> str:
        parts = [f"{self.a}" + (f"/{self.b}" if self.b != 1 else "")]
        parts += [f"{n}^{p}" if p != 1 else n for n, p in zip(IRRATIONAL_NAMES, self.powers) if p]
        return " ".join(parts)


def _size(a: int, b: int, powers: tuple[int, ...]) -> int:
    return sum(abs(p) for p in powers) + (a > 12) + (b > 12) + (b > 1)


@alphabet.turn_cache(maxsize=None)
def table(max_size: int = 8) -> tuple[np.ndarray, np.ndarray, tuple]:
    """(log values, sizes, keys) of every expression of size <= max_size, sorted by log value"""
    logs = [math.log(v) for _, v in irrationals()]
    vals, sizes, keys = [], [], []
    rng = range(-MAX_POWER, MAX_POWER + 1)
    for powers in product(rng, repeat=len(IRRATIONAL_NAMES)):
        ps = sum(abs(p) for p in powers)
        if ps > max_size:
            continue
        lp = sum(p * l for p, l in zip(powers, logs))
        for a in INTEGERS:
            for b in INTEGERS:
                if math.gcd(a, b) != 1:
                    continue
                s = _size(a, b, powers)
                if s > max_size:
                    continue
                vals.append(math.log(a / b) + lp); sizes.append(s); keys.append((a, b, powers))
    order = np.argsort(vals)
    return np.asarray(vals)[order], np.asarray(sizes)[order], tuple(keys[i] for i in order)


def hits(target: float, tolerance: float, max_size: int = 8) -> list[Expression]:
    """expressions within relative tolerance of target, smallest size first"""
    lv, sz, keys = table(max_size)
    t = math.log(target)
    lo, hi = np.searchsorted(lv, t - tolerance), np.searchsorted(lv, t + tolerance)
    out = [Expression(keys[i][0], keys[i][1], keys[i][2], math.exp(lv[i]), int(sz[i])) for i in range(lo, hi)]
    return sorted(out, key=lambda e: (e.size, abs(math.log(e.value / target))))


def chance(target: float, tolerance: float, size: int, trials: int = 20000, seed: int = 1, max_size: int = 8) -> float:
    """share of random targets target * e^t (t uniform in -1..1) that have a hit of size <= `size` within tolerance"""
    lv, sz, _ = table(max_size)
    keep = lv[sz <= size]
    rng = np.random.default_rng(seed)
    ts = math.log(target) + rng.uniform(-1, 1, trials)
    lo = np.searchsorted(keep, ts - tolerance)
    hi = np.searchsorted(keep, ts + tolerance)
    return float(np.mean(hi > lo))


# ---------------------------------------------------------------- the ball grammar (run 2379)

BALL_INTEGERS = INTEGERS + (720, 5040)
MAX_BALL_DIMENSION = 24


def ball_volume(d: int) -> float:
    """the unit d-ball: V_d = pi^(d/2) / Gamma(d/2 + 1); V_10 = pi^5/120; pi the half turn"""
    return alphabet.half_turn() ** (d / 2) / math.gamma(d / 2 + 1)


@alphabet.turn_cache(maxsize=None)
def ball_table() -> tuple[np.ndarray, np.ndarray, tuple]:
    """(log values, sizes, keys (a, b, d)) of (a/b) V_d, sorted; size = (a > 12) + (b > 12) + (b > 1)"""
    vals, sizes, keys = [], [], []
    for d in range(1, MAX_BALL_DIMENSION + 1):
        lv = math.log(ball_volume(d))
        for a in BALL_INTEGERS:
            for b in BALL_INTEGERS:
                if math.gcd(a, b) != 1:
                    continue
                vals.append(math.log(a / b) + lv); sizes.append((a > 12) + (b > 12) + (b > 1)); keys.append((a, b, d))
    order = np.argsort(vals)
    return np.asarray(vals)[order], np.asarray(sizes)[order], tuple(keys[i] for i in order)


def ball_hits(target: float, tolerance: float) -> list[tuple[int, int, int, float, int]]:
    """(a, b, d, value, size) with (a/b) V_d within relative tolerance, smallest size first"""
    lv, sz, keys = ball_table()
    t = math.log(target)
    lo, hi = np.searchsorted(lv, t - tolerance), np.searchsorted(lv, t + tolerance)
    out = [(*keys[i], math.exp(lv[i]), int(sz[i])) for i in range(lo, hi)]
    return sorted(out, key=lambda h: (h[4], abs(math.log(h[3] / target))))


def ball_chance(target: float, tolerance: float, size: int, trials: int = 20000, seed: int = 1) -> float:
    """share of random targets (target e^t, |t| <= 1) with a ball hit of size <= size within tolerance"""
    lv, sz, _ = ball_table()
    keep = lv[sz <= size]
    ts = math.log(target) + np.random.default_rng(seed).uniform(-1, 1, trials)
    return float(np.mean(np.searchsorted(keep, ts + tolerance) > np.searchsorted(keep, ts - tolerance)))


def proton_electron_ratio(places: int = 5) -> float:
    """m_p/m_e read on the ring of `places` places (5): (places + 1) pi^places = (places + 1)! V_{C(places, 2)}, the unit
    ball over the C(5, 2) = 10 slots where nucleons sit, times 6!. = 6 pi^5 = 1836.118. A count match (measured
    1836.15267, -1.9e-5; chance 1.7 per cent in the full alphabet, run 2378), not derived; the ball is the proton's
    alone (no other mass ratio is a ball, run 2379)."""
    return (places + 1) * alphabet.half_turn() ** places     # pi, the half turn
