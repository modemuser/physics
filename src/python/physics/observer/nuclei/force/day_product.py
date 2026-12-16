"""The force between two nucleons: the product of their days, written in slots (runs 2361 to 2369).

The force between two nucleons is the product of their days (observer.nuclei.day_split.day), written in slots (exact, 190 pairs):

    day_product(a, b) = 6 shared(a, b) - 9/2 + 30 t3(a) t3(b)       shared = 2 same slot, 1 one place, 0 disjoint

and the w() seesaw (observer.nuclei.seesaws) completes its isospin part, t3 t3' -> t . t' (CRY-NEW-148): a proton and a neutron
trade places. Spin enters through the event of two: the sum channel (spin one) and the difference channel (spin zero),
with sign +1 and -1 (CRY-2006). So the pair's energy, in units of the neighbour weight w, is

    pair_energy(shared) = 2 (day_product as an isospin operator) x (spin exchange)      (the day product is a cost)

    channels(shared)  pulls in the two s-wave channels:  (S=1, T=0): 54 - 12 shared   (S=0, T=1): 6 + 12 shared
                      their mean is 30 for every slot relation (Wigner's SU(4) in the mean; exactly SU(4) on one slot)

Over a frame (run 2369): rendering_day_product(a, b, i) is the day product of the i-th renderings C4^i a, C4^i b, one
link of the frame; frame_day_product averages the four.

The sign of the w() exchange is the one that keeps isospin unitary (the seesaw's own loop sign eps(w, p) eps(-w, n) is
-1 on all ten slots; by hand, CRY-NEW-148). The strength w and the walk's scale are observer.nuclei.few_body's. The signs of what
two connected E8s exchange are observer.nuclei.force.exchange. Put in: nothing here.
"""
from __future__ import annotations
from physics.machine.tick import DAY  # a 30 is the day: thirty ticks

from fractions import Fraction

import numpy as np

from physics.observer.nuclei import day_split
from physics.observer.nuclei import slots
from physics.observer.nuclei.force import exchange as nucleon_force
from physics.observer.nuclei.seesaws import Root

def shared(a: Root, b: Root) -> int:
    return len(slots.slot(a) & slots.slot(b))

def t3(r: Root) -> Fraction:
    return Fraction(nucleon_force.kind(r)) / 2

def day_product(a: Root, b: Root) -> int:
    return sum(x * y for x, y in zip(day_split.day(a), day_split.day(b)))

def day_product_in_slots(a: Root, b: Root) -> Fraction:
    return 6 * shared(a, b) - Fraction(9, 2) + DAY * t3(a) * t3(b)

# ---------------------------------------------------------------- spin and isospin as operators

_T3 = np.diag([0.5, -0.5])                  # isospin: |proton>, |neutron>

_UP = np.array([[0.0, 1.0], [0.0, 0.0]])    # w() as a seesaw: neutron -> proton

_SPIN_EXCHANGE = np.array([[1.0, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]])  # +1 sum channel, -1 difference

def _isospin_dot() -> np.ndarray:
    """t . t' = t3 t3' + (t+ t-' + t- t+')/2: the w() seesaw trades a proton and a neutron"""
    return np.kron(_T3, _T3) + 0.5 * (np.kron(_UP, _UP.T) + np.kron(_UP.T, _UP))

def pair_energy(shared_places: int) -> np.ndarray:
    """on isospin x isospin x spin x spin (16 x 16), units of w"""
    day = (6 * shared_places - 4.5) * np.eye(4) + DAY * _isospin_dot()
    return 2 * np.kron(day, _SPIN_EXCHANGE)

def channels(shared_places: int) -> dict[tuple[int, int], float]:
    """pull (units of w) in the s-wave channels (S, T) = (1, 0), the deuteron's, and (0, 1)"""
    H = pair_energy(shared_places)
    symmetric = (np.eye(4) + _SPIN_EXCHANGE) / 2
    antisymmetric = (np.eye(4) - _SPIN_EXCHANGE) / 2
    out = {}
    for (S, T), Pi in (((1, 0), np.kron(antisymmetric, symmetric)), ((0, 1), np.kron(symmetric, antisymmetric))):
        out[(S, T)] = -float(np.trace(H @ Pi) / np.trace(Pi))
    return out

# ---------------------------------------------------------------- the force over a frame's four renderings (run 2369)

def rendering_day_product(a: Root, b: Root, i: int) -> int:
    """the day product of the i-th renderings C4^i a and C4^i b (math.e8.turns.generations): one link of the frame"""
    from physics.math.e8.turns import generations
    return day_product(generations(a)[i], generations(b)[i])

def frame_day_product(a: Root, b: Root) -> Fraction:
    """the day product averaged over the frame's four renderings (the four links, modem.stack.frame)"""
    return Fraction(sum(rendering_day_product(a, b, i) for i in range(4)), 4)
