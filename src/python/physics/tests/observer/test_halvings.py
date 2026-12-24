"""Every measured ratio the package aims at, as a number of halvings (run 2808).

A halving count is -log2 of a pure number: how many times one is halved to reach it. The table reads its numbers
from the data modules only (CODATA, PDG, Planck) and sets them beside the machine's own counts.
"""
from __future__ import annotations

import sys

from physics.observer import halvings as HV
from physics.tests.targets import run_module


def test_the_table_reads_every_number_from_a_data_module() -> None:
    rows = HV.table()
    assert len(rows) >= 24
    assert all(r.source.split(":")[0] in ("codata", "pdg", "planck") for r in rows)
    assert len({r.name for r in rows}) == len(rows)
    assert all(r.halvings == HV.halvings(r.value) for r in rows)


def test_gravity_is_the_frame_and_the_hinge_and_the_proton_is_half_of_it() -> None:
    """alpha_G of the proton is 2^-127 = 2^-(120 + 7) and the proton's mass 2^-63.5 Planck masses, as the package's
    ansatz has it (ONE-331, ONE-516): the two rows of the table that are the machine's counts"""
    row = {r.name: r for r in HV.table()}
    assert abs(row["alpha_G of the proton"].halvings - (HV.COUNTS["frame"] + HV.COUNTS["hinge"])) < 0.01
    assert abs(row["proton mass / Planck mass"].halvings - (HV.COUNTS["frame"] + HV.COUNTS["hinge"]) / 2) < 0.005


def test_how_many_rows_sit_on_half_steps_and_how_many_would_by_chance() -> None:
    """a row sits on a half step when its halvings are within `near` of a whole or half number; by chance a share
    4 near of rows would"""
    near = HV.NEAR
    rows = HV.table()
    on = HV.on_half_steps(rows, near)
    assert HV.share_by_chance(near) == 4 * near
    assert {"alpha_G of the proton", "proton mass / Planck mass"} <= {r.name for r in on}
    assert len(on) == len([r for r in rows if abs(2 * r.halvings - round(2 * r.halvings)) <= 2 * near])


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
