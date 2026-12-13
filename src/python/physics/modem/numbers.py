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
from functools import lru_cache
from itertools import product

import numpy as np

INTEGERS = tuple(range(1, 13)) + (16, 24, 30, 60, 120, 240, 248)
IRRATIONALS = (("pi", math.pi), ("phi", (1 + math.sqrt(5)) / 2), ("e", math.e), ("sqrt2", math.sqrt(2)), ("sqrt3", math.sqrt(3)))
MAX_POWER = 5


@dataclass(frozen=True)
class Expression:
    a: int
    b: int
    powers: tuple[int, ...]       # exponents of IRRATIONALS in order
    value: float
    size: int

    def __str__(self) -> str:
        parts = [f"{self.a}" + (f"/{self.b}" if self.b != 1 else "")]
        parts += [f"{n}^{p}" if p != 1 else n for (n, _), p in zip(IRRATIONALS, self.powers) if p]
        return " ".join(parts)


def _size(a: int, b: int, powers: tuple[int, ...]) -> int:
    return sum(abs(p) for p in powers) + (a > 12) + (b > 12) + (b > 1)


@lru_cache(maxsize=None)
def table(max_size: int = 8) -> tuple[np.ndarray, np.ndarray, tuple]:
    """(log values, sizes, keys) of every expression of size <= max_size, sorted by log value"""
    logs = [math.log(v) for _, v in IRRATIONALS]
    vals, sizes, keys = [], [], []
    rng = range(-MAX_POWER, MAX_POWER + 1)
    for powers in product(rng, repeat=len(IRRATIONALS)):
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
