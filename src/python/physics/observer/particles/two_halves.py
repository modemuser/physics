"""Everything has two halves, and light's stand at distance nought however many frames apart (run 2959).

A whole has two halves because it is split in two; so has light. Whether something has mass is whether its halves stand
apart in E9's own form, in which a frame up, delta, has the length nought:

    light       x and x + m delta        |m delta|^2 = 0           for every m,
    electron    x and x - h + m delta    |h - m delta|^2 = 2       for every m.

So light's halves may be any number of frames apart on the stack and there is still nothing to take across. No mirror
moves them.

NOTHING ASKED. To move nothing at all would be the least. But then a body's halves would be told apart, by the
hypercharge, which the day leaves still; the first put-in forbids it. So a mirror acts, the one that moves the least
(least_moved.py). That every body has its other half is what a half is, no sentence beside the two.

UNDER THE EQUATION'S TWENTY MIRRORS photon and gluons are not moved, all 200 states of matter, the W and the Z are.

WITHOUT ANOTHER HALF is one thing only. In E9 a direction q on frame m meets nothing but itself on frame -m,

    [q_m, q_n] = m <q, q> c    for m + n = 0,    else nought.

For m > 0 these are light sent out and light taken in; on frame nought it is a charge at rest, and meets nothing.

WHAT DOES NOT FIT YET stands as targets in test_one_formula_ratios: the six coloured carriers of charge 4/3 are not
moved either and have a mass from the turn by the charge only, too little of it; and a neutrino, the lightest of matter,
stands farthest from where its own mirror takes it, at eight. How many frames light's halves are apart is not said, and
need not be: that is how far it goes.
"""
from __future__ import annotations

import functools

import numpy as np

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
Vec = tuple[int, ...]


def _lm():
    from physics.observer.particles import least_moved as LM
    return LM


@functools.lru_cache(maxsize=None)
def _acting() -> tuple[Vec, ...]:
    return _lm()._acting(_lm()._neutral()[0])


# ------------------------------------------------------------------------------------------------ how far apart

def _form() -> np.ndarray:
    """E9's, on the nine simple roots: by the roots of E8 they stand on, node nought at minus the highest"""
    from physics.math import e8
    nine = np.vstack([-np.array(e8.THETA, dtype=object), np.eye(len(e8.CARTAN), dtype=object)])
    return nine @ np.array(e8.CARTAN, dtype=object) @ nine.T


def _apart(x: Vec, frames: int) -> int:
    """the length squared of x + frames delta, delta the nine with their marks"""
    from physics.math import e8
    delta = np.array([1, *(int(a) for a in e8.THETA)], dtype=object)
    v = np.array([0, *(int(a) for a in x)], dtype=object) + int(frames) * delta
    return int(v @ _form() @ v)


def light_apart(frames: int) -> int:
    return _apart((0,) * (len(_form()) - 1), frames)


def electron_apart(frames: int) -> int:
    from physics.observer.particles import beside_the_mirror as BM
    left, right = BM._halves("leptons")
    (found,) = {_apart(tuple(np.array(x) - np.array(y)), frames) for x, y in zip(left, right)}
    return found


# ------------------------------------------------------------------------------------------------ what is moved

def _moved(r: Vec) -> set[int]:
    """how far, squared, the acting mirrors take a root"""
    return {2 * _lm()._ip(r, h) ** 2 for h in _acting()}


def moved_by(name: str) -> set[int]:
    return set().union(*(_moved(_lm()._oe()._vec(r)) for r in _lm()._tl()._named(name)))


def photon_and_gluons_still() -> int:
    """gluon roots, and directions at right angles to all acting mirrors: two of the gluons and the photon"""
    LM = _lm()
    gluons = [LM._oe()._vec(r) for r in LM._tl()._named("gluon")]
    still = len(LM._tl()._form()) - int(np.linalg.matrix_rank(np.array(_acting())))
    return still + sum(_moved(r) == {0} for r in gluons)


def _matter() -> tuple[Vec, ...]:
    """both hands"""
    left = _lm()._left()
    return (*left, *(tuple(-a for a in r) for r in left))


def matter() -> int:
    return len(set(_matter()))


def matter_moved() -> int:
    return sum(max(_moved(r)) > 0 for r in set(_matter()))


def farthest_moved() -> dict[str, int]:
    """neutrinos, all other matter, and the six carriers of charge 4/3"""
    from physics.observer.particles import all_mirrors as AM
    matter_, LM = set(_matter()), _lm()
    charge = {r: abs(AM._particle(r).charge) for r in LM._roots()}
    six = [r for r in LM._roots() if r not in matter_ and charge[r] > 1]
    return {"neutrinos": max(max(_moved(r)) for r in matter_ if charge[r] == 0),
            "other matter": max(max(_moved(r)) for r in matter_ if charge[r] != 0),
            f"{len(six)} carriers": max(max(_moved(r)) for r in six)}


def z_is_moved() -> bool:
    """the direction across colour, the ring and the charge"""
    LM = _lm()
    form, h = LM._tl()._form().astype(float), LM._neutral()[0]
    q = LM._across_colour(h)
    plane = np.array([LM._tl()._charge_vector("Y"), LM._tl()._charge_vector("T3")], dtype=float)
    a, b = plane @ form @ q
    z = b * plane[0] - a * plane[1]
    return bool(np.abs(np.array(_acting(), dtype=float) @ form @ z).max() > 1e-6)


def halves_differ_by_day(sector: str) -> bool:
    from physics.observer.particles import beside_the_mirror as BM
    kind = _lm()._kind_of()
    return all(kind[x] != kind[y] for x, y in zip(*BM._halves(sector)))


# ------------------------------------------------------------------------------------------------ sent out, taken in

def pairing(up_to: int = 3) -> dict[tuple[int, int], int]:
    """the bracket of each of E8's eight directions, a root long, with itself on the frames m and n: one number
    for all eight, and no state of E8 beside it"""
    from physics.math import e8
    from physics.math.e8 import bracket as B
    frames, out = range(-up_to, up_to + 1), {}
    for m in frames:
        for n in frames:
            found = set()
            for i in range(len(e8.ROOTS), len(e8.ROOTS) + len(e8.CARTAN)):
                state, _, met = B.affine_bracket(i, m, i, n)
                assert not np.any(state)
                found.add(int(met))
            (out[m, n],) = found
    return out
