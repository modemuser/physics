"""The pins into NIST's atomic levels (level 1, every train): a few fixed points of the whole table that
test_nist_levels.py sweeps at level 2 (H to Kr, before publishing). The pins are hydrogen (one electron), oxygen (an open
p shell) and iron (an open d shell), each atom and its singly charged ion; they are fixed, never drawn at random, so a
pass means the same every time and the pass cache stays honest.

Each pin is a target with its measured value and its source: NIST Atomic Spectra Database ver. 5.12 (Kramida,
Ralchenko, Reader and NIST ASD Team 2024, DOI 10.18434/T4W30F; physics.data.nist, registry/data/nist_levels_*.csv and
nist_ionization_energies.csv, each file's source URL and query date in nist_sources.csv). The checks and the tolerance
(1 per cent) are the whole table's; a pin not reached is an expected failure with the whole table's reason, word for
word (test_nist_levels.WHY_*), and the pins it misses.
tolerance: 0.01 (1 per cent) across all pins inherits test_nist_levels.TOL (single-configuration HF+MP2 and one-body spin-orbit target band rather than NIST experimental error v.s).
"""
from __future__ import annotations

PINS_OF = "test_nist_levels"  # the whole table: these pins' targets are its own, counted there once

import os
import sys

from physics.data import nist
from physics.tests.observer.atoms.test_nist_levels import (WHY_EXCITED, WHY_INTERVAL, WHY_IONIZATION, WHY_RATIO,
                                                           _misses, excited_rows, ground_rows, interval_rows,
                                                           ionization_rows, ratio_rows)
from physics.tests.targets import expected_failure, run_module

PINS = (1, 8, 26)                       # H, O, Fe: fixed
PIN_SPECTRA = ("H I", "O I", "O II", "Fe I", "Fe II")


def test_the_pins_tables_are_in_physics_data_with_their_source() -> None:
    """Fact: NIST's level tables of H I, O I, O II, Fe I and Fe II are in physics.data, each with its ground level at 0,
    an ionization limit above it, and its source URL (NIST ASD's energy1.pl), query date and citation (ver. 5.12)."""
    src = nist.sources()
    for sp in PIN_SPECTRA:
        assert sp in nist.spectra_z36(), sp
        f = "nist_levels_" + sp.replace(" ", "_") + ".csv"
        assert os.path.exists(os.path.join(nist.DATA, f)), sp
        assert nist.table(sp)[0][3].x == 0.0 and nist.limit(sp).x > 0, sp
        row = src[f]
        assert row["Source URL"].startswith("https://physics.nist.gov/cgi-bin/ASD/energy1.pl"), sp
        assert row["Query date"][:4] == "2026" and "Kramida" in row["Citation"] and "5.12" in row["Citation"], sp


def test_guard_one_open_subshell_gives_spin_orbits_levels() -> None:
    """Guard: for one open subshell the levels of a configuration (observer.atoms.levels) are observer.atoms.spin_orbit's (the repulsion
    and zeta l.s on the subshell's modes): carbon's 2p2, nitrogen's 2p3, oxygen's 2p4, each level's term, J and energy
    above the lowest to 1e-9 E_h. (A d subshell on the sixteens' modes is 16^5 states, observer.atoms.spin_orbit's way; here the
    modes' sign is taken on the determinants alone.)"""
    from physics.observer.atoms import levels, many_electron, spin_orbit
    for z, o, k in ((6, "2p", 2), (7, "2p", 3), (8, "2p", 4)):
        cfg = dict(levels.built(z))
        l = "spdfg".index(o[-1])
        theirs = spin_orbit.levels(l, k, many_electron.slater_integrals(z, o), spin_orbit.zeta(z, o, cfg))
        ours = levels.configuration_levels(z, levels.freeze_config(cfg))
        assert [(t, j) for t, j, _ in ours] == [(t, levels.j_text(j)) for t, j, _ in theirs], (z, ours[:4], theirs[:4])
        for (_, _, a), (_, _, b) in zip(ours, theirs):
            assert abs((a - ours[0][2]) - (b - theirs[0][2])) < 1e-9


def test_the_pins_ground_levels_are_nists() -> None:
    """Target (NIST ASD, ground levels): H I 2S1/2, O I 3P2, Fe I 5D4 (3d6 4s2), O II 4S3/2, Fe II 6D9/2 (3d6 4s):
    term 2S+1 L and J from the package."""
    rows = ground_rows(0, PINS) + ground_rows(1, PINS)
    assert [r[0] for r in rows] == list(PIN_SPECTRA[:1]) + ["O I", "Fe I", "O II", "Fe II"], [r[0] for r in rows]
    assert all(r[-1] for r in rows), _misses(rows, lambda r: f"{r[0]} {r[1]} vs {r[2]}")


@expected_failure(lambda: WHY_IONIZATION + _misses(ionization_rows(PINS), lambda r: f"{r[0]} {r[1]} vs {r[2]:.4f}"))
def test_the_pins_first_ionization_is_nists_to_1_per_cent() -> None:
    """Target (NIST ASD, ionization energies): H I 13.598434599702 eV, O I 13.618055 eV, Fe I 7.9024681 eV, each to 1
    per cent.
    tolerance: inherits test_nist_levels.TOL = 0.01 (HF+MP2 target band vs NIST v.s)."""
    rows = ionization_rows(PINS)
    assert all(r[-1] for r in rows), _misses(rows, lambda r: f"{r[0]} {r[1]} vs {r[2]:.4f}")


def test_guard_the_pins_reached_today_stay_reached() -> None:
    """Guard: the pins the package reaches today keep it: hydrogen's and oxygen's first ionization energies (13.598434599702
    and 13.618055 eV) and hydrogen's 2p 2P1/2 at 82258.9191133 cm^-1, each to 1 per cent.
    tolerance: inherits test_nist_levels.TOL = 0.01 (HF+MP2 target band vs NIST v.s)."""
    ion = {r[0]: r for r in ionization_rows((1, 8))}
    assert ion["H I"][-1] and ion["O I"][-1], (ion["H I"], ion["O I"])
    ex = {(r[0], r[1]): r for r in excited_rows((1,))}
    assert ex[("H I", 2)][-1], ex[("H I", 2)]


@expected_failure(lambda: WHY_EXCITED + _misses(excited_rows(PINS), lambda r: f"{r[0]} {r[1]}: {r[2]} vs {r[3][:3]}"))
def test_the_pins_first_level_of_each_multiplicity_is_nists_to_1_per_cent() -> None:
    """Target (NIST ASD): the lowest level of each multiplicity outside the ground term, its term and its energy to 1 per
    cent: H I 2P1/2 82258.9191133; O I 1D2 15867.862, 3S1 76794.978, 5S2 73768.2; Fe I 1G4 24574.655, 3F4 11976.239,
    5F5 6928.268, 7D5 19350.891 cm^-1.
    tolerance: inherits test_nist_levels.TOL = 0.01 (HF+MP2 target band vs NIST v.s)."""
    rows = excited_rows(PINS)
    assert all(r[-1] for r in rows), _misses(rows, lambda r: f"{r[0]} {r[1]}: {r[2]} vs {r[3][:3]}")


@expected_failure(lambda: WHY_INTERVAL + _misses(interval_rows(PINS), lambda r: f"{r[0]} {r[1]} vs {r[2]:.4g}"))
def test_the_pins_ground_multiplets_first_interval_is_nists_to_1_per_cent() -> None:
    """Target (NIST ASD): the first fine-structure interval of the ground term, O I 158.265 and Fe I 415.933 cm^-1, to 1
    per cent (hydrogen's ground term has one level).
    tolerance: inherits test_nist_levels.TOL = 0.01 (one-body spin-orbit target band vs NIST lv[1].s)."""
    rows = interval_rows(PINS)
    assert all(r[-1] for r in rows), _misses(rows, lambda r: f"{r[0]} {r[1]} vs {r[2]:.4g}")


@expected_failure(lambda: WHY_RATIO + _misses(ratio_rows(PINS), lambda r: f"{r[0]} {r[1]} vs {r[2]:.4g}"))
def test_the_pins_landes_interval_ratio_is_nists_to_1_per_cent() -> None:
    """Target (NIST ASD): the ground term's (E_2 - E_1)/(E_1 - E_0), O I 0.4342 and Fe I 0.6926, to 1 per cent.
    tolerance: inherits test_nist_levels.TOL = 0.01 (one-body spin-orbit target band vs NIST propagated error)."""
    rows = ratio_rows(PINS)
    assert all(r[-1] for r in rows), _misses(rows, lambda r: f"{r[0]} {r[1]} vs {r[2]:.4g}")


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
