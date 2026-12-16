"""The sides of the modem in the code (physics.sides, run 2426): experiments that keep the split clean."""
from __future__ import annotations

import os
import sys

from physics import sides
from physics.tests.targets import expected_failure, run_module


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


FOUR = ("math", "machine", "modem", "observer")
SHARED = {"__init__.py", "config.py", "bus.py", "cache.py", "sides.py", "data", "tests", "__pycache__"}


def _outside_the_four() -> list[str]:
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    return sorted(f for f in os.listdir(root) if f not in SHARED and f not in FOUR
                  and (f.endswith(".py") or os.path.isdir(os.path.join(root, f))))


@expected_failure(lambda: f"{len(_outside_the_four())} entries at the package's root outside math, machine, modem and "
                  "observer: " + ", ".join(_outside_the_four()))
def test_the_package_root_is_split_four_ways() -> None:
    """Tom, 16 Dec: "at the root of the package, we should have it split 3 ways: machine, modem, and observer ... and
    maybe math." The sides of physics.sides become folders: physics/math (E8 and the counts), physics/machine (E8
    ticking), physics/modem (E9: translation), physics/observer (spacetime at E12, the dictionary, everything named and
    measured); only what every side shares stays at the root (config, the bus, the cache, the sides' own map, the
    data and the tests)."""
    assert not _outside_the_four()


def _meetings_in_the_machine() -> list[str]:
    import ast
    root = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "machine")
    found = []
    for f in sorted(os.listdir(root)):
        if not f.endswith(".py"):
            continue
        tree = ast.parse(open(os.path.join(root, f)).read())
        for n in ast.walk(tree):
            if isinstance(n, (ast.FunctionDef, ast.ClassDef)) and "meet" in n.name.lower():
                found.append(f"machine/{f}:{n.name}")
            elif isinstance(n, ast.ImportFrom) and any("meet" in a.name.lower() for a in n.names):
                found.append(f"machine/{f}: imports " + ", ".join(a.name for a in n.names if "meet" in a.name.lower()))
    return found


@expected_failure(lambda: f"{len(_meetings_in_the_machine())} meetings defined or imported in the machine: "
                  + "; ".join(_meetings_in_the_machine()))
def test_the_machine_only_ticks() -> None:
    """Tom, 16 Dec: the machine only ticks, and every meeting is the modem's ("It is a strong statement, but we should
    take it very seriously and put it in code and to the test"). The bracket [E_a, E_b] is math; finding two chronons
    at one place is the modem's (places are the modem's); the event is the observer's. So no module of physics/machine
    defines a meeting or reads one: the machine is the tick, the chronons and the holons."""
    assert not _meetings_in_the_machine()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
