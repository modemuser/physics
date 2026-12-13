"""The universe: a machine, one modem, observers; only data and labels reach an observer (physics.universe, run 2413)."""
from __future__ import annotations

import inspect
import sys
from fractions import Fraction

import numpy as np

from physics import e8, particles as P
from physics.e8 import Root
from physics.machine import world
from physics.machine.loop import DAY, YEAR
from physics.modem import modem as M
from physics.nuclei import seesaws as S
from physics.observer import Observer
from physics.universe import Universe

SLOTS = S.all_slots()
QQQ = next(i for i, t in enumerate(S.quark_triples(SLOTS[0], "p")) if all(P.particle(q).name == "Q" for q in t))
HYDROGEN_SLOT = next(i for i, k in enumerate(SLOTS) if len(k & SLOTS[0]) == 1)


def _plain(x) -> bool:
    """data and labels only: whole numbers, fractions, floats, strings, booleans, None, and plain tuples, lists and
    dicts of them; never a Root, an array or an engine"""
    if x is None or type(x) in (int, float, str, bool, Fraction):
        return True
    if type(x) in (tuple, list):
        return all(_plain(v) for v in x)
    if type(x) is dict:
        return all(type(k) in (str, int) and _plain(v) for k, v in x.items())
    return False


def test_a_chronon_is_known_from_six_ticks_of_its_bits() -> None:
    """Demodulation: the rows theta^T G W^s C4^i have rank 3, 4, 5, 6, 7, 8 over the first 1..6 ticks, so six ticks
    of a chronon's bits fix its root; from a day of bits the modem recovers every one of the 240 roots exactly."""
    ranks = [int(np.linalg.matrix_rank(np.array([r for s in range(k) for r in M._rows(s)]))) for k in range(1, 7)]
    assert ranks == [3, 4, 5, 6, 7, 8]
    for r in e8.ROOTS:
        w = world.World()
        w.add([r])
        w.step(6)
        assert M.Modem(w).demodulate(0) == Root(r)


def test_only_data_and_labels_reach_the_observer() -> None:
    """Everything an observer's glimpse holds is plain data or a label, for a proton, an electron, a positron that
    annihilates with an electron, and a neutron."""
    u = Universe.new()
    u.prepare("proton", "p", choice=QQQ)
    u.prepare("electron", "e", slot=HYDROGEN_SLOT)
    u.prepare("positron", "e+", apart=3)
    u.prepare("electron", "e-", apart=3)
    u.prepare("neutron", "n", apart=7)
    u.run(DAY)
    g = u.observers[0].look(u.modem, 0, DAY)
    assert _plain(g)
    assert g["annihilations"] == ((0, "e+", "e-"),) or g["annihilations"] == ((0, "e-", "e+"),)


def test_the_observer_only_looks_at_the_screen() -> None:
    """The observer has eyes and no hands: it prepares nothing, and its look calls the modem's read and nothing else of
    the modem, the machine or the universe."""
    assert not hasattr(Observer, "prepare")
    src = inspect.getsource(Observer.look)
    assert "modem.read(" in src
    for forbidden in ("modem.machine", "modem.inside", "modem.send", "modem.demodulate", "Universe", "world"):
        assert forbidden not in src, forbidden


def test_a_glimpse_does_not_depend_on_when_it_is_taken() -> None:
    """The machine never waits and never streams: a window looked at after one year or after four reads the same."""
    a, b = Universe.new(), Universe.new()
    for u in (a, b):
        u.prepare("proton", "p", choice=QQQ)
        u.prepare("electron", "e", slot=HYDROGEN_SLOT)
    a.run(YEAR)
    b.run(4 * YEAR)
    ga, gb = a.observers[0].look(a.modem, 3 * DAY, DAY), b.observers[0].look(b.modem, 3 * DAY, DAY)
    ga.pop("now"), gb.pop("now")
    assert ga == gb


def test_hydrogen_on_the_screen() -> None:
    """What the observer sees of hydrogen (a Q Q Q proton, its electron on a slot sharing one index): the labels Q Q Q
    and L; each body's place on the four links grows by the same four whole numbers every day, the proton's and the
    electron's in different directions: on the screen too the electron leaves (run 2411)."""
    u = Universe.new()
    u.prepare("proton", "p", choice=QQQ)
    u.prepare("electron", "e", slot=HYDROGEN_SLOT)
    u.run(3 * DAY)
    lab = u.observers[0]
    days = [lab.look(u.modem, d * DAY, DAY)["bodies"] for d in range(3)]
    assert days[0]["p"]["labels"] == ("Q", "Q", "Q") and days[0]["e"]["labels"] == ("L",)
    for tag in ("p", "e"):
        step = days[0][tag]["place"]
        assert all(days[d][tag]["place"] == tuple((d + 1) * v for v in step) for d in range(3))
    assert days[0]["p"]["place"] != days[0]["e"]["place"]


def test_the_universe_lists_its_put_ins() -> None:
    """A universe says what it was built with: the crossing rule, the one meeting and how the modem places a body. The
    machine's own numbers are shown, not set."""
    assert Universe.new().put_ins() == ("modem_placement", "world_crossing", "world_meeting")
    assert Universe.numbers()["day"] == 30 and Universe.numbers()["roots"] == 240


def main() -> int:
    for t in (test_a_chronon_is_known_from_six_ticks_of_its_bits, test_only_data_and_labels_reach_the_observer,
              test_the_observer_only_looks_at_the_screen, test_a_glimpse_does_not_depend_on_when_it_is_taken,
              test_hydrogen_on_the_screen, test_the_universe_lists_its_put_ins):
        t()
        print("ok", t.__name__)
    return 0


if __name__ == "__main__":
    sys.exit(main())
