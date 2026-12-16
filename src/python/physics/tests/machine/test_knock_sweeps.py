"""The two sweeps over every module that reads a meeting (level 2: before a merge to main or publishing).

Each sweep runs every module of KNOCK_MODULES in its own subprocess with the disk cache off, so nothing computed under
one setting is read back under another:

  1. the knock-out table (run 2728, test_light_lead.knock_out_table): each module unpatched and with each meeting
     removed, the raster's, the chronons', the modem's and all three; the table claims that knocking out all three turns
     some test red (the meetings are load-bearing) and that each knock-out leaves some module wholly green;
  2. the sweep both ways (run 2731, test_found_meetings.sweep): each module under the put-in meeting modes and under
     the found rule (PHYSICS_SET="meeting_rules=found"); it claims that the switch changes some test's mark (the found
     rule is read) and leaves some module unchanged (sims/run2731/sweep.txt keeps the table).

Together 25 modules run seven times each, cold: about 15 minutes for the table and 8 for the sweep. On every train the
pins stand in for them (test_knock_sweeps_pins: the same harness and the same claims on three fixed modules, one
machine, one modem, one observer), and every entry of KNOCK_MODULES is checked to import there.

Run:  PYTHONPATH=src/python python -m physics.tests.machine.test_knock_sweeps
"""
from __future__ import annotations

TIME_LIMIT = 3600  # number: seconds; the two sweeps run 25 modules seven times each, cold (about 23 minutes), slow, not hung
LEVEL = 2  # every meeting-reading module under each knock-out and both rules (about 23 minutes): before a merge to main or publishing; the pins are test_knock_sweeps_pins.py, level 1

import sys

from physics.tests.targets import run_module

WHY_LEVEL_TWO = ("the two sweeps run each of the 25 modules that read a meeting seven times in a fresh subprocess with "
                 "the disk cache off (a baseline, four knock-outs, the put-in modes and the found rule): about 23 "
                 "minutes on one core; a train runs their pins (test_knock_sweeps_pins), the whole at level 2")

KNOCK_MODULES: tuple[str, ...] = (
    "observer.atoms.test_binding", "collision.test_raster_guards", "laws.test_edge_cases", "machine.test_arrow",
    "machine.test_conservation", "machine.test_cpt", "machine.test_cpt_sweep", "machine.test_hidden_choices",
    "modem.modulation.test_loop", "modem.screen.test_meetings", "modem.modulation.test_one_arrow", "modem.screen.test_raster", "modem.screen.test_reflect",
    "machine.test_stateless", "machine.test_chronon", "modem.stack.test_e12_tick", "modem.test_light", "modem.screen.test_places",
    "modem.test_recoil", "modem.test_seesaw", "observer.spacetime.test_gravity", "observer.test_universe", "observer.matter.thermo.test_temperature",
    "observer.nuclei.test_nucleus_views", "modem.screen.test_photon",
)


def test_knock_out_table() -> None:
    """Every module that builds a raster, a chronons or the modem's places, run with each knock-out (about 15 minutes).
    The table is printed; the claims are test_light_lead.check_knock_out_table's."""
    from physics.tests.machine import test_light_lead as LL
    table = LL.knock_out_table(modules=KNOCK_MODULES)
    for w, mods in table.items():
        print(w, {m: r for m, r in mods.items() if r}, flush=True)
    LL.check_knock_out_table(table)


def test_sweep_both_ways() -> None:
    """Every module that reads a meeting, run with the put-in modes and with the found rule (about 8 minutes). The table
    is printed (sims/run2731/sweep.txt keeps it); the claims are test_found_meetings.check_sweep's."""
    from physics.tests.machine import test_found_meetings as FM
    FM.check_sweep(FM.sweep(KNOCK_MODULES))


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
