"""What stands between two halves is shared evenly, and a step's sides are shared over the ticks (run 2956).

Two put-ins of the central equation needed many words: "before the mirror and again after it a step is done or not,
twice, with half the mirror", and "the generations' step turns by the area the state's matrix makes of the unit square".
Both are mostly the first put-in, that nothing is told apart which the machine does not tell apart.

THE HALVES. A mass is one matrix element between a body's left and right half (Dirac),

    m = <C right| M |C left>,

M the mirror there and back. C stands once on each half and not before and after the mirror: C is its own conjugate in
E8's form, so C M C between the halves says the same. A turn g between the halves is told apart by neither, so each has
an even share, g^(1/2) the one and g^(-1/2) the other, and the sense is not told, so each has both. Two turns stand
between the halves, the mirror S, a quarter turn, and the step G from generation to generation. With no way told apart

    C = (S^(1/2) + S^(-1/2) + G^(1/2) + G^(-1/2))/4.

So the half mirror is the mirror's even share; and what the equation called a step, x = e^(i delta) P, is half of the
step G = x^2, which is a step too, three steps being none, and turns by 2 delta.

THE TICKS. A step goes round two sides on the coil at right angles, and turns a state by the area (Weyl). A tick can
only make a side along its own direction, and the ticks share it by their size in E9's form, g^2/E. So the turn is

    delta = the chance of an even tick and then an odd one = alpha omega,
    2 delta = the chance that two ticks stand at a right angle, the whole step's turn,

whichever two directions the sides have.

WHAT IS LEFT of the two (ledger: least_moved): that each half takes one turn, and that the ticks share a side by their size.
"""
from __future__ import annotations

import math
from fractions import Fraction

import numpy as np

from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
TOL = 1e-9


def _st():
    from physics.observer.particles import still_turns as ST
    return ST


def _rb():
    from physics.observer.particles import row_of_brackets as RB
    return RB


def _form() -> np.ndarray:
    """E8's own form on the 248"""
    from physics.observer.particles import neutral_mass as NM
    return NM._forms()[1]


# ------------------------------------------------------------------------------------------------ the halves

@mass_cache()
def masses(sector: str) -> tuple[float, ...]:
    """at A = 1, sorted, from <C right| M |C left> over the turns that join the halves"""
    from physics.observer.particles import mirror_both_ways as MB
    (V, R), (_, d, joined) = _st()._modes(sector), _rb()._acting(sector)
    rows, acts, H = _rb().rows(d), MB._acts(d), _form()
    elements = [(rows[i] @ R).conj().T @ H @ (acts[i][0] @ (rows[i] @ V)) for i, _ in joined]
    return tuple(math.sqrt(max(x, 0.0)) for x in np.linalg.eigvalsh(sum(m.conj().T @ m for m in elements)))


def _share(delta: Fraction, way: int = 1) -> np.ndarray:
    """x, or x^-1: a step of the generations with the turn delta"""
    from physics.math import alphabet
    from physics.observer.particles import mode_apart as M
    from physics.observer.particles import shift_order as SO
    P = M._cycle()[0]
    turn = np.exp(alphabet.i() * way * float(delta) * SO._all_lengths() / 2)
    return (P if way > 0 else np.linalg.inv(P)) * turn[None, :]


def two_shares_are_the_whole(sector: str) -> bool:
    """x twice is the step the other way round the three, with twice the turn"""
    from physics.math import alphabet
    from physics.observer.particles import mode_apart as M
    from physics.observer.particles import shift_order as SO
    d, x = SO.step_angle(sector), _share(SO.step_angle(sector))
    whole = np.linalg.inv(M._cycle()[0]) * np.exp(alphabet.i() * 2 * float(d) * SO._all_lengths() / 2)[None, :]
    return bool(np.abs(x @ x - whole).max() < TOL)


def _mirror_shared(i: int, share: Fraction = Fraction(1, 2)) -> np.ndarray:
    """S^share + S^-share, S the i-th of the eight, a quarter turn"""
    from physics.math import alphabet
    from scipy.linalg import expm
    k = _st().turns()[i].k * float(alphabet.turn()) / 4 * float(share)      # number: a quarter turn
    return expm(k) + expm(-k)


def shares_off_c(sector: str) -> float:
    """the four even shares against the equation's C, on the left halves and where the joining turns take them; for
    two turns in
    one go both are shared, two ways alike"""
    from physics.observer.particles import two_in_one_go as TG
    X, d, joined = _rb()._acting(sector)
    rows, step, off = _rb().rows(d), _share(d) + _share(d, -1), []
    for i, landed in joined:
        if i < len(_st().turns()):
            mirror = _mirror_shared(i)
        else:
            a, b = TG._acts()[i - len(_st().turns())][0]
            mirror = _mirror_shared(a) @ _mirror_shared(b) / 2
        off += [np.abs(((mirror + step) / 4 - rows[i]) @ x).max() for x in (X, landed)]
    return float(max(off))


def halves_alike(share: Fraction) -> bool:
    """a share of the mirror on an electron's left half and the rest on its right one: is as much left of both?"""
    V, R = _st()._modes("leptons")
    (i,) = _rb().joining("leptons")
    left = np.linalg.norm(_mirror_shared(i, share) @ V)
    return bool(abs(left - np.linalg.norm(_mirror_shared(i, 1 - share) @ R)) < TOL)


# ------------------------------------------------------------------------------------------------ the ticks

def _sizes(sector: str) -> tuple[Fraction, ...]:
    """each tick's part of the body's size, g^2/E"""
    from physics.observer.particles import pairs_of_ticks as PT
    g = PT._bm()._ht().values(PT.bodies(sector)[0])
    return tuple(Fraction(int(x) ** 2, sum(int(y) ** 2 for y in g)) for x in g)


def even_then_odd(sector: str) -> Fraction:
    q = _sizes(sector)
    return sum(q[::2], Fraction(0)) * sum(q[1::2], Fraction(0))


def chance_of_a_right_angle(sector: str) -> Fraction:
    q = _sizes(sector)
    return sum((x * y for s, x in enumerate(q) for t, y in enumerate(q) if (s + t) % 2), Fraction(0))


def area_off_delta(sector: str, twelfths: int) -> float:
    """two sides at right angles, the first so many twelfths of a round on, each made by one tick along its own
    direction: the mean
    area over all pairs of ticks, against delta"""
    from physics.math import alphabet
    from physics.observer.particles import one_formula as F
    from physics.observer.particles import pairs_of_ticks as PT
    q = np.array([float(x) for x in _sizes(sector)])
    e, f = np.array(PT._bm()._ends_at(len(q)), dtype=float), float(alphabet.turn()) * twelfths / 12
    one, other = (e * (e @ side)[:, None] for side in (np.array([math.cos(f), math.sin(f)]),
                                                      np.array([-math.sin(f), math.cos(f)])))
    areas = np.outer(one[:, 0], other[:, 1]) - np.outer(one[:, 1], other[:, 0])
    return abs(float(q @ areas @ q) - float(F.phase(sector)))
