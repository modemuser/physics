"""The electron's two halves (run 2856): the seesaw's electron and neutrino, the map between the machine's links and
the net's, and the charge the links read on a walker.

The seesaw (observer.nuclei.seesaws): on every pair of disjoint slots the right electron is the electron on one slot
plus the neutrino on the other, e_R(k, l) = e(k) + nu(l), charges -1 = -1 + 0; a left electron's three right partners
(modem.stack.both_hands.partners, ONE-580) are its slot's three disjoint slots.

The map. The machine's four links carry the form <c, d> = sum c_i d_i - (sum c)(sum d) (modem.stack.still_five.link_form),
on the unit links <n_i, n_j> = delta_ij - 1. The net's four forward links (observer.spacetime.net.FORWARD) have unit
directions d_i / sqrt 3 with d_i . d_j = 3 delta_ij - 1 (for i != j: -1); the null vectors a (1, d_i / sqrt 3) have the
spacetime product a^2 (-1 + d_i . d_j / 3), which is delta_ij - 1 exactly for a^2 = 3/4. Both are kept by all 24 orders
of the four links (the net's tetrahedral symmetry with its mirrors), so the map is forced up to that symmetry. The
net's time is N = n_1 + n_2 + n_3 + n_4; a link's backward direction is the forward one reflected through N:
-n_i + 2 <n_i, N> / <N, N> N = N/2 - n_i.

A walker with velocity v (light speed 1) is (1, v) = sum c_i a (1, d_i / sqrt 3), and with sum d_i = 0 and
sum d_i d_i^T / 3 = (4/3) 1 that is c_i = (1 + 3 v . d_i / sqrt 3) / (4 a); per unit link energy (the energy of one
link, <N, n_i> = -3) c_i = (1 + 3 v . d_i / sqrt 3) / 4, which is n_i at v = d_i / sqrt 3 and N/2 - n_i at
v = -d_i / sqrt 3. Its charge is read with the charge ray of ONE-574, Q = <(1, 1, 1, -1), c> / 3:
Q = -(1 + v . d_4 / sqrt 3) / 2.

Which net link is the machine's link four is the one freedom left (the identity order here); at rest no reading
depends on it. Put in: nothing here.
"""
from __future__ import annotations

import itertools
import math
from fractions import Fraction
from typing import Sequence

import sympy

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()

_MASS_ANGLE = 0.7            # a sample mass angle for the walk's doublets (as in observer.atoms.in_levels)


def _net_forward() -> tuple[tuple[int, int, int], ...]:
    from physics.observer.spacetime import net
    return net.FORWARD


FORWARD_UNIT: tuple[tuple, ...] = tuple(tuple(sympy.Integer(x) / sympy.sqrt(3) for x in d) for d in _net_forward())
UNIT_LINKS: tuple[tuple[int, ...], ...] = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))
TIME: tuple[int, ...] = (1, 1, 1, 1)


def _q(r) -> Fraction:
    from physics.observer import light
    return Fraction(light.light_charge(tuple(int(x) for x in r)))


def _t(r) -> tuple[int, ...]:
    return tuple(int(x) for x in r)


# ---- the seesaw's two halves -------------------------------------------------------------------------------------------

def right_electron_as_halves() -> dict:
    """(k, l) -> (e_R(k, l) == e(k) + nu(l), (Q(e_R), Q(e), Q(nu))) on every pair of disjoint slots"""
    from physics.observer.nuclei import seesaws as S
    out = {}
    for k in S.all_slots():
        for l in S.all_slots():
            if k & l:
                continue
            e, nu, er = S.electron(k), S.neutrino(l), S.right_electron(k, l)
            out[tuple(sorted(k)), tuple(sorted(l))] = (_t(er) == _t(e + nu), (_q(er), _q(e), _q(nu)))
    return out


def partners_are_disjoint_slots() -> bool:
    """every left electron of the seesaw is a left frame of both_hands, and its three right partners there are
    e_R(k, l) for the three slots l disjoint from its own slot k"""
    from physics.modem.stack import both_hands as BH
    from physics.observer.nuclei import seesaws as S
    left = {_t(r) for r in BH.left()}
    for k in S.all_slots():
        e = _t(S.electron(k))
        if e not in left:
            return False
        disjoint = [l for l in S.all_slots() if not (k & l)]
        if len(disjoint) != 3:
            return False
        if {_t(S.right_electron(k, l)) for l in disjoint} != {_t(r) for r in BH.partners(e)}:
            return False
    return True


# ---- the map between the links -----------------------------------------------------------------------------------------

def _net_product(i: int, j: int, a2: Fraction) -> Fraction:
    d = _net_forward()
    dot = sum(x * y for x, y in zip(d[i], d[j]))
    return a2 * (-1 + Fraction(dot, 3))


def link_gram_matches_net() -> Fraction | None:
    """a^2 with <n_i, n_j> = a^2 (-1 + d_i . d_j / 3) on all sixteen pairs, solved from one pair and checked on all"""
    from physics.modem.stack import still_five as F
    a2 = F.link_form(UNIT_LINKS[0], UNIT_LINKS[1]) / (-1 + Fraction(sum(x * y for x, y in zip(*_net_forward()[:2])), 3))
    ok = all(F.link_form(UNIT_LINKS[i], UNIT_LINKS[j]) == _net_product(i, j, a2) for i in range(4) for j in range(4))
    return a2 if ok else None


def orders_keeping_both() -> int:
    """how many of the 24 orders of the four links keep the link form and the net's products alike"""
    from physics.modem.stack import still_five as F
    d = _net_forward()
    count = 0
    for s in itertools.permutations(range(4)):
        form = all(F.link_form(UNIT_LINKS[s[i]], UNIT_LINKS[s[j]]) == F.link_form(UNIT_LINKS[i], UNIT_LINKS[j])
                   for i in range(4) for j in range(4))
        net = all(sum(x * y for x, y in zip(d[s[i]], d[s[j]])) == sum(x * y for x, y in zip(d[i], d[j]))
                  for i in range(4) for j in range(4))
        count += form and net
    return count


def backward(i: int) -> tuple[Fraction, ...]:
    """link i's backward direction: n_i reflected through the net's time N"""
    from physics.modem.stack import still_five as F
    n = UNIT_LINKS[i]
    s = 2 * F.link_form(n, TIME) / F.link_form(TIME, TIME)
    return tuple(-Fraction(x) + s * t for x, t in zip(n, TIME))


def lepton_landings() -> dict[str, tuple[int, ...]]:
    """the one landing (modem.stack.still_five.links_of) of every left electron and of every neutrino of the seesaw"""
    from physics.modem.stack import still_five as F
    from physics.observer.nuclei import seesaws as S
    out = {}
    for name, f in (("electron", S.electron), ("neutrino", S.neutrino)):
        (only,) = {tuple(int(x) for x in F.links_of(_t(f(k)))) for k in S.all_slots()}
        out[name] = only
    return out


# ---- the charge on a walker --------------------------------------------------------------------------------------------

def links_of_velocity(v: Sequence) -> tuple:
    """a walker with velocity v on the links, per unit link energy: c_i = (1 + 3 v . d_i / sqrt 3) / 4"""
    return tuple((1 + 3 * sum(sympy.sympify(x) * y for x, y in zip(v, d))) / 4 for d in FORWARD_UNIT)


def charge_of_velocity(v: Sequence) -> Fraction | float:
    """Q = <(1, 1, 1, -1), c> / 3 on the walker's links: a fraction when it is one, else a float"""
    from physics.modem.stack import still_five as F
    c = links_of_velocity(v)
    ray = F.NEUTRAL_LIGHT
    value = sympy.nsimplify(sympy.expand((sum(x * y for x, y in zip(ray, c)) - sum(ray) * sum(c)) / 3))
    if value.is_Rational:
        return Fraction(int(value.p), int(value.q))
    return float(value)


def _branch_phase(branch: str, k: Sequence[float], m: float = _MASS_ANGLE) -> float:
    from physics.observer.quantum import walk
    inner = walk.cos_omega(k) if branch == "omega" else math.cos(walk.theta_of(k))
    return math.acos(math.cos(m) * inner)


def group_velocity(branch: str, k: Sequence[float], h: float = 1e-6) -> tuple[float, float, float]:
    """the branch's velocity over light's (the massless branch's 1/2 a tick): 2 dOmega/dk"""
    out = []
    for a in range(3):
        kp = list(k); km = list(k)
        kp[a] += h; km[a] -= h
        out.append(2 * (_branch_phase(branch, kp) - _branch_phase(branch, km)) / (2 * h))
    return tuple(out)


def doublet_charge_near_rest(branch: str, size: float = 1e-3) -> float:
    """the charge the links read on the branch's doublet at small momentum (along the body diagonal (1, 1, -1)/sqrt 3,
    i.e. toward link four)"""
    k = tuple(size * x / math.sqrt(3) for x in _net_forward()[3])
    return float(charge_of_velocity(group_velocity(branch, k)))
