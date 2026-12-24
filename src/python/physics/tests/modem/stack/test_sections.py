"""The map's four sections against what is seen on its own (run 2832; modem.stack.ring_five.section).

Two questions to an address: is it colourless (x_1 = x_2 = x_3), and has it a time part (c_1 + .. + c_5 not 0: a
hypercharge)? The target is established observation, without a number: charged leptons and neutrinos are seen as
single particles on their own, and so are the proton and the neutron; a quark or a gluon never; the W only as a
flash that does not travel; an X not at all.
"""
from __future__ import annotations

import sys
from collections import Counter

from physics.machine import tick
from physics.math import e8
from physics.modem import kind as P
from physics.modem.stack import ring_five as RF
from physics.modem.stack import still_five as S
from physics.observer.particles import hand_pairing as H
from physics.tests.targets import run_module

ROOTS = [tuple(int(x) for x in r) for r in e8.ROOTS]
LEPTONS = {(-2, 0, 2), (2, 0, 2), (-1, 0, 1), (1, 0, 1)}        # right-handed charged; the lepton doublets
GLUON, W_BOSON, RING, TWELVE = (0, 2, 0), (0, 0, 2), (0, 0, 0), (0, 1, 1)


def test_the_four_sections() -> None:
    """Colourless with a time part: 50. Colourless without: 22. Coloured with: 162. Coloured without: 6."""
    assert Counter(RF.section(r) for r in ROOTS) == {
        ("colourless", "time"): 50, ("colourless", "no time"): 22, ("coloured", "time"): 162, ("coloured", "no time"): 6}


def test_target_what_is_seen_on_its_own_is_colourless_with_a_time_part() -> None:
    """The 50 are exactly the leptons: 10 right-handed charged, 20 left-handed charged, 20 neutrinos. The coloured
    162 are the 150 quarks and the X-like twelve; the coloured six without a time part the gluons; the colourless 22
    without one the W's two and the twenty neutral ring roots. So of the single frames, those seen on their own are
    the section colourless with a time part, and nothing else is in it."""
    kinds = {s: Counter() for s in set(map(RF.section, ROOTS))}
    for r in ROOTS:
        kinds[RF.section(r)][P.particle(r).kind] += 1
    assert set(kinds[("colourless", "time")]) == LEPTONS
    assert kinds[("colourless", "no time")] == {W_BOSON: 2, RING: 20}
    assert kinds[("coloured", "no time")] == {GLUON: 6}
    assert kinds[("coloured", "time")][TWELVE] == 12 and sum(kinds[("coloured", "time")].values()) == 162


def test_target_the_proton_and_the_neutron_are_in_the_same_section() -> None:
    """Every proton triple and every neutron triple (three quarks, each coloured with a time part) adds to a vector
    that is colourless with a time part: corners adding to +-3, a root."""
    for label in ("proton", "neutron"):
        for v in H.nucleon_sums(label):
            assert RF.section(v) == ("colourless", "time")
            assert abs(sum(RF.address(v)[4:])) == 3 and e8.inner(v, v) == 2


def test_the_machine_keeps_the_section_and_a_bracket_adds_it_up() -> None:
    """The tick keeps both answers on every root. In a bracket the links and the corners add, so a bracket is
    colourless when its colour links balance and has no time part only when its corners add to nothing."""
    w = tick.tick_matrix()
    for r in ROOTS:
        assert RF.section(tuple(int(x) for x in S._apply(w, r))) == RF.section(r)
    for a, b in zip(ROOTS[::7], ROOTS[3::7]):
        both = tuple(x + y for x, y in zip(a, b))
        assert RF.address(both) == tuple(x + y for x, y in zip(RF.address(a), RF.address(b)))


def test_quark_pairs_land_in_both_columns() -> None:
    """Two of the 150 quark roots with balanced colour (1875 pairs, baryon count 0): 1200 have a time part, 675
    have none. The map by itself does not say which of them are the mesons."""
    quarks = [r for r in ROOTS if RF.section(r) == ("coloured", "time") and P.particle(r).kind != TWELVE]
    assert len(quarks) == 150
    found = Counter()
    for i, q in enumerate(quarks):
        for p in quarks[i + 1:]:
            s = RF.section(tuple(x + y for x, y in zip(q, p)))
            if s[0] == "colourless":
                found[s[1]] += 1
    assert found == {"time": 1200, "no time": 675}


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
