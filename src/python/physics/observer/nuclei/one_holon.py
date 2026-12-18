"""What one holon holds: nucleon sets and quarks that bracket into one root (run 2356).

Two roots a, b with <a, b> = -1 have a sum that is again a root, and the Lie bracket joins them. A set of roots
'nests' into one root when it can be bracketed one pair at a time (each step with product -1) down to a single
root; nests() counts the ways. Read from the roots; nothing is typed in.

    nests(items)                       the number of ways to bracket the roots into one root
    nucleon_sets(z, n)                 over all choices of z proton and n neutron roots: how many total a root, how
                                       many of those nest into one root, the least |total|^2
    quark_triples(root, charges)       coloured roots with the given charges that sum to a nucleon root, and how many
                                       of those triples nest (the nucleon as nested quarks)
    named_quark_triples(root, names)   the same with the roots taken by particle name (u, u, d)

Put in: that one holon holds what brackets into one root; the quark charges 2/3, -1/3 are read from the roots'
charges. The nucleon roots are those of observer.nuclei.force.exchange (slots.protons, slots.neutrons). Tests in
tests/test_nucleon_force.py.
"""
from __future__ import annotations

import collections
import itertools
from fractions import Fraction

from physics.math import e8
from physics.modem import kind as P
from physics.observer.nuclei.force import exchange as nf
from physics.math.e8 import Root
from physics.observer import dictionary



def _add(a: Root, b: Root) -> Root:
    return Root(a) + b


def nests(items: list[Root] | tuple[Root, ...]) -> int:
    """The number of ways to bracket the items one pair at a time into one root (each step needs <a, b> = -1)."""
    items = list(items)
    if len(items) == 1:
        return 1
    n = 0
    for i, j in itertools.combinations(range(len(items)), 2):
        if e8.inner(items[i], items[j]) == -1:
            rest = [x for k, x in enumerate(items) if k not in (i, j)] + [_add(items[i], items[j])]
            n += nests(rest)
    return n


def nucleon_sets(z: int, n: int) -> tuple[int, int, int, int]:
    """For every choice of z of the ten proton roots and n of the ten neutron roots (without repeats): (those that
    bracket into one root, those whose total is a root, the least |total|^2, the number of choices). Run 2356: only
    one nucleon (10 of 10 each) and one proton with one neutron (30 of 100) total a root, and every one of them nests;
    nothing larger does (the least |total|^2 is 4 for (2,0), (0,2), (1,2), 6 for (2,2), 12 for (3,3))."""
    roots = set(e8.ROOTS)
    one = tot = cnt = 0
    mn = 99
    for ps in itertools.combinations(nf.protons(), z):
        for ns in itertools.combinations(nf.neutrons(), n):
            s = tuple(sum(x) for x in zip(*(ps + ns)))
            mn = min(mn, e8.inner(s, s))
            cnt += 1
            if s in roots:
                tot += 1
                if nests(ps + ns) > 0:
                    one += 1
    return one, tot, mn, cnt


def _by_name() -> dict[str, list[Root]]:
    out: dict[str, list[Root]] = collections.defaultdict(list)
    for p in P.all_particles():
        out[dictionary.name(p)].append(tuple(p.root))
    return out


def named_quark_triples(root: Root, names: tuple[str, str, str]) -> tuple[int, int]:
    """(triples, nestable triples): choices of one root of each particle name that sum to `root`. Run 2356: for the
    proton (u, u, d) and the neutron (u, d, d) there are none: the named quark roots do not add to a nucleon root."""
    q = _by_name()
    trip = nest = 0
    for a in q[names[0]]:
        for b in q[names[1]]:
            for c in q[names[2]]:
                if _add(_add(a, b), c) == tuple(root):
                    trip += 1
                    nest += nests([a, b, c]) > 0
    return trip, nest


def _coloured_by_charge() -> dict[Fraction, list]:
    """The coloured particles (all but the colourless ones and the gluons) grouped by charge."""
    out: dict[Fraction, list] = collections.defaultdict(list)
    for p in P.all_particles():
        if p.colour not in (0, None, (0, 0), "0") and dictionary.name(p) != "gluon":
            out[Fraction(p.charge)].append(p)
    return out


def coloured_roots_by_charge() -> dict[Fraction, collections.Counter]:
    """The coloured roots by charge, then by name (run 2356 S2b)."""
    return {q: collections.Counter(dictionary.name(p) for p in ps) for q, ps in _coloured_by_charge().items()}


def quark_triples(root: Root, charges: tuple[Fraction, Fraction, Fraction]) -> tuple[int, int, dict]:
    """Coloured roots of the three given charges (each pool one charge; a repeated charge counts each set once) that
    sum to `root`: (triples, nestable triples, {(name, name, name, nestable): count}). Run 2356: the proton root is
    sum of 90 triples of charges 2/3, 2/3, -1/3, all nestable (u u X 6, u Q d 49, Q u d 17, Q Q Q 18); the neutron
    root of 84 (2/3, -1/3, -1/3: u Q d 40, u d Q 26, Q Q Q 18)."""
    by_q = _coloured_by_charge()
    a_pool, b_pool, c_pool = (by_q[q] for q in charges)
    found: collections.Counter = collections.Counter()
    tot = nest = 0
    for a in a_pool:
        for b in b_pool:
            if charges[0] == charges[1] and b.root <= a.root:
                continue
            ab = _add(a.root, b.root)
            for c in c_pool:
                if charges[1] == charges[2] and c.root <= b.root:
                    continue
                if _add(ab, c.root) == tuple(root):
                    ok = nests([a.root, b.root, c.root]) > 0
                    tot += 1
                    nest += ok
                    found[(dictionary.name(a), dictionary.name(b), dictionary.name(c), ok)] += 1
    return tot, nest, dict(found)
