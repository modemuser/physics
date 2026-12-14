"""The sides of the modem in the code (physics.sides, run 2426): experiments that keep the split clean."""
from __future__ import annotations

import sys

from physics import sides


def test_every_core_package_has_its_side() -> None:
    assert [sides.side(m) for m in ("physics.e8.en", "physics.machine.world", "physics.particles", "physics.modem.modem",
                                    "physics.stack.frame", "physics.spacetime", "physics.observer", "physics.universe",
                                    "physics.particles.masses", "physics.nuclei.seesaws", "physics.config", "physics.bus")] == [
        "math", "machine", "machine", "modem", "modem", "space-time", "observer", "universe", "application",
        "application", "settings", "bus"]
    assert not sides.reads(sides.modules()["physics.bus"]), "the bus reads nothing"


def test_no_side_reads_the_wrong_way_beyond_its_listed_debts() -> None:
    """Every wrong-way read is a listed debt, and every listed debt is still there (a paid one is struck off)."""
    found = sides.wrong_way()
    assert found <= set(sides.DEBTS), sorted(found - set(sides.DEBTS))
    assert set(sides.DEBTS) <= found, sorted(set(sides.DEBTS) - found)


def test_the_observer_space_time_and_universe_owe_nothing() -> None:
    """The sides hydrogen runs on: the observer and space-time read no machine, the universe no application."""
    assert not any(sides.side(m) in ("observer", "space-time", "universe") for m, _ in sides.wrong_way())


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k)
    return 0


if __name__ == "__main__":
    sys.exit(main())
