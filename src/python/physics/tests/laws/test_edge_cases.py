"""Edge cases of the chronons as experiments: each test is an observed fact, asserted on the machine.

Where the observation is in a measured table in `registry/data`, the test reads it there; otherwise the docstring says
where it was measured. Relabelling a root in the machine breaks exactly the experiments that rest on that label.
"""
from __future__ import annotations

import csv
import os
import sys

import numpy as np

from physics.math import e8, kind as P
from physics.math.e8 import Root
from physics.modem.modulation import loop as Lp
from physics.machine import tick
from physics.modem.screen import chronons as chronons
from physics.modem.screen.places import Places
from physics.observer.nuclei import seesaws as S
from physics.data import iaea
from physics.observer import dictionary

SLOTS = S.all_slots()


def _ground_rows() -> list[dict[str, str]]:
    with open(os.path.join(iaea.DATA, "iaea_ground_states.csv")) as f:
        return list(csv.DictReader(f))


def _nuclides(A: int) -> set[tuple[int, int]]:
    out = set()
    for r in _ground_rows():
        try:
            Z, N = int(r["z"]), int(r["n"])
        except ValueError:
            continue
        if Z + N == A:
            out.add((Z, N))
    return out


def test_the_deuteron_is_the_only_two_nucleon_nucleus() -> None:
    """Observed (IAEA ground states): of the three two-nucleon systems only the deuteron exists; no diproton, no
    dineutron. Machine: p + n on disjoint slots is one root (the place e^c); p + p and n + n are a root on no slots."""
    assert _nuclides(2) == {(1, 1)}
    roots = set(Root(r) for r in e8.ROOTS)
    pn = [Root(S.proton(k)) + Root(S.neutron(l)) for k in SLOTS for l in SLOTS if not (k & l)]
    assert pn and all(v in roots and dictionary.name(P.particle(v)) == "e^c" for v in pn)
    for f in (S.proton, S.neutron):
        assert not any(Root(f(k)) + Root(f(l)) in roots for k in SLOTS for l in SLOTS)


def test_beta_decay_turns_a_neutron_into_a_proton_through_the_w() -> None:
    """Observed: n -> p + e + anti-nu, through the W (neutron half-life about 880 s, from memory, a guide). Machine:
    neutron(k) - proton(k) is the one W root w() on every slot, and n + e on one slot is that W."""
    w = Root(S.w())
    assert dictionary.name(P.particle(w)) == "W"
    for k in SLOTS:
        assert Root(S.neutron(k)) - Root(S.proton(k)) == w
        assert Root(S.neutron(k)) + Root(S.electron(k)) == w


def test_the_proton_is_stable() -> None:
    """Observed (IAEA ground states): H-1 is STABLE (measured lifetime above 1e34 years, from memory, a guide).
    Machine: the tick keeps every root's name, so no quark of a proton ever becomes a lepton (run 2411)."""
    h1 = [r for r in _ground_rows() if r["z"] == "1" and r["n"] == "0"]
    assert h1 and h1[0]["half_life"].strip() == "STABLE"
    w = tick.tick_matrix()
    assert all(dictionary.name(P.particle(Root(int(v) for v in w @ np.array(a, dtype=np.int64)))) == dictionary.name(P.particle(a))
               for a in e8.ROOTS)


def test_hydrogen_does_not_annihilate() -> None:
    """Observed: hydrogen is stable; its electron and proton never annihilate. Machine: no quark of any proton triple is
    the opposite of any electron (modem.screen.chronons, run 2411)."""
    from physics.tests.machine.test_chronon import triples
    assert all(q != -Root(S.electron(k)) for t in triples("p") for q in t for k in SLOTS)


def test_an_electron_and_a_positron_annihilate() -> None:
    """Observed: e+ e- -> light. Machine: the positron's root is the proton root (Lbar, charge +1), the electron its
    opposite; sent to one place they annihilate at their first meeting and nothing is left (modem.screen.chronons, E12's
    tick): at tick 1 in 4 of the 10 slots (3, 6, 8, 9, where the first bit is empty); in the others they part."""
    pos = Root(S.proton(SLOTS[0]))
    assert dictionary.name(P.particle(pos)) == "Lbar" and P.particle(pos).charge == 1
    assert dictionary.name(P.particle(-pos)) == "L" and P.particle(-pos).charge == -1
    met = []
    for i, k in enumerate(SLOTS):
        w = Places(chronons.Chronons())
        w.add([Root(S.proton(k))], tag="e+")
        w.add([-Root(S.proton(k))], tag="e-")
        w.step(Lp.DAY)
        if w.chronons.events:
            assert [e[:2] for e in w.chronons.events] == [(1, "annihilate")] and w.chronons.alive == []
            met.append(i)
    assert met == [3, 6, 8, 9]


def main() -> int:
    tests = [test_the_deuteron_is_the_only_two_nucleon_nucleus, test_beta_decay_turns_a_neutron_into_a_proton_through_the_w,
             test_the_proton_is_stable, test_hydrogen_does_not_annihilate, test_an_electron_and_a_positron_annihilate]
    for t in tests:
        t()
        print("ok", t.__name__)
    return 0


if __name__ == "__main__":
    sys.exit(main())
