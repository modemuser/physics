"""The seesaws: a nucleus's particles as E8's roots on the ten slots, each seesaw a root with its opposite (runs 2360 to 2366).

A seesaw is a root r and its opposite -r with their SU(2) (E_r, E_-r, H_r): what sits on one end, sits on the other end
with every charge reversed. The nucleus's seesaws, on the ten slots (pairs of the five places, observer.nuclei.slots):

    proton(k)      the proton root on slot k                   electron(k) = -proton(k)     (p + e = 0)
    neutron(k)     the neutron root on slot k                  neutrino(k) = -neutron(k)    (n + nu = 0)
    w()            the one root with neutron(k) = proton(k) + w() on every slot: isospin is one seesaw
    place(k, l)    proton(k) + neutron(l) on disjoint slots: a place, the e^c root;  right_electron = -place
    deuteron(k, l) the linked pair (proton(k), neutron(l)); its partner (neutron(k), proton(l)) sums to the same place

    tower(k, l)    the six seesaws a deuteron and w() make: they close into one SU(4) (A3), simple roots
                   proton(k) - w() - proton(l), highest root the place; nothing else (CRY-NEW-149)
    loop_sign()    the w() seesaw's own loop on each slot, eps(w, p) eps(-w, n): -1 on all ten (run 2364)

What the seesaws pull with is observer.nuclei.force.day_product; the spin-isospin state they take, observer.nuclei.spin_isospin.
Put in: nothing here.
"""
from __future__ import annotations

import itertools
from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache

import numpy as np

from physics.math import e8
from physics.math import kind as particles
from physics.cache import freeze
from physics.observer.nuclei import slots
from physics.math.e8 import Root


Slot = frozenset[int]

def opposite(r: Root) -> Root:
    """the other end of a root's seesaw, -r"""
    return -Root(r)


# ---------------------------------------------------------------- the particles on the slots

@lru_cache(maxsize=1)
def _on_slots() -> tuple[Mapping[Slot, Root], Mapping[Slot, Root]]:
    return freeze(({slots.slot(p): Root(p) for p in slots.protons()}, {slots.slot(n): Root(n) for n in slots.neutrons()}))

def all_slots() -> list[Slot]:
    return sorted(_on_slots()[0], key=sorted)

def proton(k: Slot) -> Root:
    return _on_slots()[0][k]

def neutron(k: Slot) -> Root:
    return _on_slots()[1][k]

def electron(k: Slot) -> Root:
    return -proton(k)

def neutrino(k: Slot) -> Root:
    return -neutron(k)

@lru_cache(maxsize=1)
def w() -> Root:
    steps = {neutron(k) - proton(k) for k in all_slots()}
    assert len(steps) == 1, "one w for every slot"
    return steps.pop()

def place(k: Slot, l: Slot) -> Root:
    assert not (k & l), "a place is made by a proton and a neutron on disjoint slots"
    return proton(k) + neutron(l)

def right_electron(k: Slot, l: Slot) -> Root:
    return -place(k, l)

def deuteron(k: Slot, l: Slot) -> tuple[Root, Root]:
    return proton(k), neutron(l)

def partner(k: Slot, l: Slot) -> tuple[Root, Root]:
    """the other deuteron on the same place: the w() seesaw trades the proton and the neutron"""
    return neutron(k), proton(l)

def deuterons() -> list[tuple[Slot, Slot]]:
    return [(k, l) for k, l in itertools.permutations(all_slots(), 2) if not (k & l)]

# ---------------------------------------------------------------- the tower: the seesaws close into SU(4)

@dataclass(frozen=True)
class Seesaw:
    name: str          # what sits on the up end
    up: Root

    @property
    def down(self) -> Root:
        return -self.up

def tower(k: Slot, l: Slot) -> list[Seesaw]:
    """the six seesaws of a deuteron on slots k, l and the w(): A3 = SU(4)"""
    return [Seesaw("proton k", proton(k)), Seesaw("neutron l", neutron(l)), Seesaw("place", place(k, l)),
            Seesaw("w", w()), Seesaw("neutron k", neutron(k)), Seesaw("proton l", proton(l))]

def closure(k: Slot, l: Slot) -> list[Root]:
    """every root in the span of the deuteron and w(): the roots the seesaws reach under the bracket"""
    B = np.array([proton(k), neutron(l), w()], float).T
    out = []
    for r in e8.ROOTS:
        c, *_ = np.linalg.lstsq(B, np.array(r, float), rcond=None)
        if np.allclose(B @ c, r):
            out.append(tuple(r))
    return out

# ---------------------------------------------------------------- reading a seesaw

def names(r: Root) -> tuple[str, Fraction]:
    """the package's own label of a root (particles, the one label set) and its charge"""
    from physics.observer import dictionary
    p = particles.particle(r)
    return dictionary.name(p), p.charge

def loop_sign() -> set[int]:
    """the w() seesaw's own loop on each slot, eps(w, proton) eps(-w, neutron): proton -> neutron -> proton (run 2364)"""
    from physics.modem.screen.feynman import eps
    return {eps(w(), proton(k)) * eps(-w(), neutron(k)) for k in all_slots()}


@lru_cache(maxsize=None)
def quark_triples(k: Slot, which: str = "p") -> tuple[tuple[Root, Root, Root], ...]:
    """The three quark roots (colour non-zero, gluons left out) that sum to the proton root on slot k (charges 2/3,
    2/3, -1/3; 90 of them: 66 Q d u, 18 Q Q Q, 6 X u u) or to the neutron root (2/3, -1/3, -1/3; 84: 66 Q d u,
    18 Q Q Q), each triple sorted (run 2411)."""
    from fractions import Fraction as F
    from physics.observer import dictionary as L
    from physics.observer import properties
    target, charges = {"p": (proton(k), (F(2, 3), F(2, 3), F(-1, 3))),
                       "n": (neutron(k), (F(2, 3), F(-1, 3), F(-1, 3)))}[which]
    col = [Root(x.root) for x in particles.all_particles() if L.name(x) != "gluon" and properties.hour_pair(tuple(x.root)) != (0, 0)]
    a_s, b_s, c_s = ([r for r in col if particles.particle(r).charge == q] for q in charges)
    found = {tuple(sorted((a, b, c))) for a in a_s for b in b_s for c in c_s
             if len({a, b, c}) == 3 and a + b + c == Root(target)}
    return tuple(sorted(found))
