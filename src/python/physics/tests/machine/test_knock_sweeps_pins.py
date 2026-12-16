"""The pins into the two knock sweeps (level 1, every train): three fixed modules of test_knock_sweeps.KNOCK_MODULES,
run with the sweeps' own harness and held to the sweeps' own claims; the whole sweeps (25 modules) are level 2.

The pins are one module each from the machine, the modem and the observer, each a few seconds cold, chosen so that
together they carry every claim of the whole (from the last full table, 16 Dec, and sims/run2731/sweep.txt):

    machine.test_stateless             red with the raster's or the chronons' meeting knocked out; changed by the found rule
    modem.modulation.test_one_arrow    red under every knock-out; changed by the found rule
    observer.nuclei.test_nucleus_views wholly green under every knock-out; unchanged by the found rule

They are fixed, never drawn at random, so a pass means the same every time and the pass cache stays honest. Each module
runs in its own subprocess with the disk cache off, as in the whole; the three modules run two at a time.
"""
from __future__ import annotations

PINS_OF = "test_knock_sweeps"  # the whole sweeps: these pins' claims are theirs, counted there once

import importlib
import sys
from concurrent.futures import ThreadPoolExecutor

from physics.tests.machine import test_found_meetings as FM
from physics.tests.machine import test_light_lead as LL
from physics.tests.machine.test_knock_sweeps import KNOCK_MODULES
from physics.tests.targets import run_module

PINS: tuple[str, ...] = ("machine.test_stateless", "modem.modulation.test_one_arrow", "observer.nuclei.test_nucleus_views")


def _by_module(fn, merge):                                      # type: ignore[no-untyped-def]
    with ThreadPoolExecutor(max_workers=2) as pool:
        return merge(list(pool.map(fn, PINS)))


def test_every_knock_module_imports_and_the_pins_are_among_them() -> None:
    """Each entry of KNOCK_MODULES is a test module that imports (until 16 Dec 'test_universe', not the module's path
    observer.test_universe, failed to import under every knock-out alike, and the table skipped it without a word); the
    pins are three of them, one from the machine, one from the modem, one from the observer."""
    assert len(set(KNOCK_MODULES)) == len(KNOCK_MODULES) == 25
    for m in KNOCK_MODULES:
        mod = importlib.import_module("physics.tests." + m)
        assert any(k.startswith("test_") for k in vars(mod)), m
    assert set(PINS) <= set(KNOCK_MODULES) and [p.split(".")[0] for p in PINS] == ["machine", "modem", "observer"]


def test_pins_knock_out_table() -> None:
    """The knock-out table on the pins (test_light_lead.knock_out_table, each module unpatched and under each of the four
    knock-outs): knocking out all three meetings turns some test red, and each knock-out leaves some module wholly green
    (test_light_lead.check_knock_out_table, the whole table's claims)."""
    def merge(parts):                                           # type: ignore[no-untyped-def]
        return {w: {m: r for p in parts for m, r in p[w].items()} for w in parts[0]}
    table = _by_module(lambda m: LL.knock_out_table(modules=(m,)), merge)
    LL.check_knock_out_table(table)
    assert table['all']['modem.modulation.test_one_arrow'] and not any(table[w]['observer.nuclei.test_nucleus_views']
                                                                        for w in table)


def test_pins_sweep_both_ways() -> None:
    """The sweep both ways on the pins (test_found_meetings.sweep, each module under the put-in modes and the found rule):
    the switch changes some test's mark and leaves some module unchanged (test_found_meetings.check_sweep, the whole
    sweep's claims)."""
    table = _by_module(lambda m: FM.sweep((m,)), lambda parts: {m: r for p in parts for m, r in p.items()})
    FM.check_sweep(table)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
