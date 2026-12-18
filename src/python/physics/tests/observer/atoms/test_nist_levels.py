"""Run 2746: the NIST atomic levels of every atom and singly charged ion, Z = 1 to 36, as targets (record CRY-NEW-541).

The targets come first, each a test that states it (NIST Atomic Spectra Database ver. 5.12: Kramida, Ralchenko, Reader
and NIST ASD Team 2024, DOI 10.18434/T4W30F; physics.data.nist, registry/data/nist_levels_*.csv and
nist_ionization_energies.csv, each file's source URL and query date in nist_sources.csv):

  1. the neutral atom's ground level, term 2S+1 L and J, H to Kr;
  2. the singly charged ion's ground level, term and J, He+ to Kr+;
  3. for each multiplicity NIST gives below the limit in LS coupling, the lowest level of that multiplicity outside the
     ground term: its term and its energy above the ground level, to 1 per cent;
  4. the ground multiplet's first fine-structure interval (the second level of the ground term above the ground level),
     to 1 per cent;
  5. Lande's interval ratio of the ground multiplet, (E_2 - E_1)/(E_1 - E_0) of its three lowest levels, to 1 per cent;
  6. the first ionization energy, to 1 per cent.
A sweep is one test with the whole list; it turns green when every atom of the list reaches NIST. Beside each sweep a
guard pins the atoms the package reaches today (rule 5): they must keep reaching it.

The package's answers: physics.observer.atoms.levels (the levels of a configuration: the repulsion of its open subshells and each
electron's spin-orbit coupling diagonalized together on the modes, over the configurations one electron away from the
ground), physics.observer.atoms.many_electron.first_ionization.
"""
from __future__ import annotations

TIME_LIMIT = 7200  # number: seconds; the sweep of every atom H to Kr is slow, not hung (the pass cache keeps it once green)
LEVEL = 2  # every NIST table H to Kr whole (7.5 min for 3 of its tests): before publishing; the pins (H, O, Fe) are test_nist_pins.py, level 1

import os
import sys
from collections.abc import Callable, Iterable, Mapping

from physics.observer import si
from physics.data import nist
from physics.tests.targets import expected_failure, run_module

Z = range(1, 37)
# tolerance: 1 per cent target band (against NIST ASD uncertainties v.s, which are 1e-8 to 1e-4 cm^-1 / eV)
# for the package's single-configuration HF+MP2 and one-body spin-orbit model (before CI, core polarization,
# two-body Breit-Pauli, or QED Lamb shifts).
TOL = 0.01
CM_HARTREE = si.convert(1, "cm^-1", "E_h")    # one cm^-1 in E_h


def _sym(z: int) -> str:
    return nist.ionization_energies(0)[z][0]


def _try(f: Callable[[], object]) -> object:
    """The package's value, or the reason it gives none (an atom it cannot build yet)."""
    try:
        return f()
    except Exception as e:                    # noqa: BLE001 - a sweep counts an atom the package cannot build as a miss
        return f"none ({type(e).__name__}: {str(e)[:60]})"


# The reasons of the sweeps' expected failures, one text each, shared with the pins (test_nist_pins.py).
WHY_IONS = ("the ion's ground is the lowest level over observer.atoms.valence's configuration less its outermost "
    "electron and the configurations one electron away; the field of one configuration puts 3d^(n-1) 4s "
    "below 3d^n for V+, Co+ and Ni+ (NIST: 3d4 5D0, 3d8 3F4, 3d9 2D5/2), the 3d's correlation left out; ")
WHY_EXCITED = ("one configuration a level, frozen Hartree-Fock orbitals, no correlation: excitation energies "
    "of 5 to 40 per cent off and the 3d metals' configurations in the wrong order (Ni's 3d9 4s 3D at "
    "11476 against 205 cm^-1); terms right in 66 of 77; ")
WHY_INTERVAL = ("one-body spin-orbit zeta l.s only (the two-body Breit-Pauli terms are observer.atoms.breit's, for "
    "helium and carbon; not here), no core polarization: 2p and 3d intervals 20 to 50 per cent high, the "
    "4p ones 6 to 15 per cent low; ")
WHY_RATIO = ("the one-body spin-orbit term keeps the ratio near Lande's J_2/J_1 (intermediate coupling "
    "moves it 1 to 2 per cent); the measured ratios depart by the two-body terms (spin-spin, "
    "spin-other-orbit) and the mixing with other terms' configurations; ")
WHY_IONIZATION = ("beyond Li the exact-exchange field with second-order correlation (observer.atoms.field.correlation) on "
    "observer.atoms.valence's configuration: second order overshoots for the 3d metals and p^1 (Al +37, Ni +43 per "
    "cent); ")


# ------------------------------------------------------------------------------------------------ the rows of each sweep

def ground_rows(charge: int = 0, zs: Iterable[int] = Z) -> list[tuple[str, object, tuple[str, str], bool]]:
    """(spectrum, the package's (term, J), NIST's (term, J), same) for every atom (charge 0) or singly charged ion."""
    from physics.observer.atoms import levels
    out = []
    for z in zs:
        if z <= charge:
            continue
        sp = nist.spectrum(z, charge)
        _, t, j = nist.ground(sp)
        ours = _try(lambda: levels.ground_level(z, charge))
        out.append((sp, ours, (t, j), ours == (t, j)))
    return out


def excited_rows(zs: Iterable[int] = Z) -> list[tuple[str, int, object, tuple[str, str, float, float], bool]]:
    """(spectrum, 2S+1, the package's (term, J, cm^-1), NIST's (term, J, cm^-1, error), term and energy to TOL)."""
    from physics.observer.atoms import levels
    out = []
    for z in zs:
        sp = nist.spectrum(z)
        theirs = nist.first_excited_by_multiplicity(sp)
        ours = _try(lambda: levels.first_excited_by_multiplicity(z))
        for mult, (_, t, j, v) in theirs.items():
            mine = ours.get(mult) if isinstance(ours, Mapping) else ours
            ok = isinstance(mine, tuple) and mine[0] == t and abs(mine[2] / v.x - 1) < TOL
            out.append((sp, mult, mine, (t, j, v.x, v.s), ok))
    return out


def interval_rows(zs: Iterable[int] = Z) -> list[tuple[str, object, float, float, bool]]:
    """(spectrum, the package's first interval cm^-1, NIST's, its error, to TOL) for every ground term with two levels or more."""
    from physics.observer.atoms import levels
    out = []
    for z in zs:
        sp = nist.spectrum(z)
        lv = list(nist.ground_multiplet(sp).values())
        if len(lv) < 2:
            continue
        measured = lv[1].x - lv[0].x
        ours = _try(lambda: levels.ground_intervals(z)[0])
        ok = isinstance(ours, float) and abs(ours / measured - 1) < TOL
        out.append((sp, ours, measured, lv[1].s, ok))
    return out


def ratio_rows(zs: Iterable[int] = Z) -> list[tuple[str, object, float, bool]]:
    """(spectrum, the package's interval ratio, NIST's, to TOL) for every ground term with three levels or more."""
    from physics.observer.atoms import levels
    out = []
    for z in zs:
        sp = nist.spectrum(z)
        lv = list(nist.ground_multiplet(sp).values())
        if len(lv) < 3:
            continue
        measured = (lv[2].x - lv[1].x) / (lv[1].x - lv[0].x)
        ours = _try(lambda: levels.ground_intervals(z)[1] / levels.ground_intervals(z)[0])
        ok = isinstance(ours, float) and abs(ours / measured - 1) < TOL
        out.append((sp, ours, measured, ok))
    return out


def ionization_rows(zs: Iterable[int] = Z) -> list[tuple[str, object, float, float, bool]]:
    """(spectrum, the package's first ionization eV, NIST's, its error, to TOL)."""
    from physics.observer.atoms import levels
    out = []
    for z in zs:
        v = nist.ionization_energies(0)[z][1]
        ours = _try(lambda: levels.first_ionization(z))
        ok = isinstance(ours, float) and abs(ours / v.x - 1) < TOL
        out.append((nist.spectrum(z), ours, v.x, v.s, ok))
    return out


def _misses(rows: list[tuple], show: Callable[[tuple], str]) -> str:
    bad = [show(r) for r in rows if not r[-1]]
    return f"{len(rows) - len(bad)} of {len(rows)} reached; missed: " + "; ".join(bad)


# ------------------------------------------------------------------------------------------------ the data

def test_every_nist_table_z1_to_36_is_in_physics_data_with_its_source() -> None:
    """Fact: NIST's level table of every neutral atom and singly charged ion H to Kr (71 spectra) is in physics.data,
    has a ground level at 0 and an ionization limit above it, and nist_sources.csv gives its source URL (NIST ASD's
    energy1.pl), its query date and NIST's citation (Kramida, Ralchenko, Reader and NIST ASD Team, ver. 5.12)."""
    src = nist.sources()
    assert len(nist.spectra_z36()) == 71
    for sp in nist.spectra_z36():
        f = "nist_levels_" + sp.replace(" ", "_") + ".csv"
        assert os.path.exists(os.path.join(nist.DATA, f)), sp
        assert nist.table(sp)[0][3].x == 0.0 and nist.limit(sp).x > 0, sp
        row = src[f]
        assert row["Source URL"].startswith("https://physics.nist.gov/cgi-bin/ASD/energy1.pl"), sp
        assert row["Query date"][:4] == "2026" and "Kramida" in row["Citation"] and "5.12" in row["Citation"], sp


# ------------------------------------------------------------------------------------------------ the structure

# The guard that one open subshell gives observer.atoms.spin_orbit's levels is in test_nist_pins.py (level 1).


# ------------------------------------------------------------------------------------------------ reached today (guards)

# The rows each sweep reaches today (run 2746): they must keep reaching it (rule 5). A row that newly reaches its target
# is added here; the sweep's mark goes when every row is in.
REACHED_IONS = ("He II", "Li II", "Be II", "B II", "C II", "N II", "O II", "F II", "Ne II", "Na II", "Mg II", "Al II",
                "Si II", "P II", "S II", "Cl II", "Ar II", "K II", "Ca II", "Sc II", "Ti II", "Cr II", "Mn II", "Fe II",
                "Cu II", "Zn II", "Ga II", "Ge II", "As II", "Se II", "Br II", "Kr II")
REACHED_EXCITED = (("H I", 2), ("Li I", 2))
REACHED_INTERVALS = ("Cl I",)
REACHED_IONIZATION = ("H I", "He I", "Li I", "O I", "Na I", "K I", "Se I")


def _zs(spectra: Iterable[str]) -> tuple[int, ...]:
    """Atomic numbers (in order, deduplicated) for the given spectrum names ('H I', 'Cl I', ...)."""
    by_sym = {sym: z for z, (sym, _) in nist.ionization_energies(0).items()}
    return tuple(dict.fromkeys(by_sym[sp.split()[0]] for sp in spectra))


def test_guard_the_ions_ground_levels_reached_today_stay_reached() -> None:
    """Guard: the 32 ions whose ground level (term and J) the package gives as NIST's keep it."""
    rows = {r[0]: r for r in ground_rows(1)}
    assert all(rows[sp][-1] for sp in REACHED_IONS), [rows[sp] for sp in REACHED_IONS if not rows[sp][-1]]


def test_guard_the_excited_levels_reached_today_stay_reached() -> None:
    """Guard: hydrogen's 2p and lithium's 2p, the first excited doublets the package gives to 1 per cent, keep it.
    tolerance: TOL = 0.01 (1 per cent) guards the single-configuration HF+MP2 model accuracy rather than NIST's v.s (~1e-4 cm^-1)."""
    rows = {(r[0], r[1]): r for r in excited_rows(_zs(sp for sp, _ in REACHED_EXCITED))}
    assert all(rows[k][-1] for k in REACHED_EXCITED), [rows[k] for k in REACHED_EXCITED]


def test_guard_the_intervals_reached_today_stay_reached() -> None:
    """Guard: chlorine's ground doublet interval, which the package gives to 1 per cent, keeps it.
    tolerance: TOL = 0.01 (1 per cent) guards the one-body spin-orbit model accuracy rather than NIST's lv[1].s."""
    rows = {r[0]: r for r in interval_rows(_zs(REACHED_INTERVALS))}
    assert all(rows[sp][-1] for sp in REACHED_INTERVALS), [rows[sp] for sp in REACHED_INTERVALS]


def test_guard_the_ionizations_reached_today_stay_reached() -> None:
    """Guard: the seven first ionization energies the package gives to 1 per cent keep it.
    tolerance: TOL = 0.01 (1 per cent) guards the HF+MP2 model accuracy rather than NIST's v.s (~1e-11 to 1e-4 eV)."""
    rows = {r[0]: r for r in ionization_rows(_zs(REACHED_IONIZATION))}
    assert all(rows[sp][-1] for sp in REACHED_IONIZATION), [rows[sp] for sp in REACHED_IONIZATION if not rows[sp][-1]]


# ------------------------------------------------------------------------------------------------ 1, 2: ground levels

def test_every_ground_level_h_to_kr_is_nists() -> None:
    """Target (NIST ASD, each neutral atom's ground level): the term 2S+1 L and the J of the ground level of every atom
    H to Kr come from the package: the lowest level over observer.atoms.valence's configuration and the configurations one
    electron away (Cr's 3d5 4s 7S3 and Cu's 3d10 4s 2S1/2 chosen by the package's own energies)."""
    rows = ground_rows(0)
    assert all(r[-1] for r in rows), _misses(rows, lambda r: f"{r[0]} {r[1]} vs {r[2]}")


@expected_failure(lambda: WHY_IONS + _misses(ground_rows(1), lambda r: f"{r[0]} {r[1]} vs {r[2]}"))
def test_every_ions_ground_level_he_to_kr_is_nists() -> None:
    """Target (NIST ASD, each singly charged ion's ground level): the term and J of the ground level of every ion
    He+ to Kr+ come from the package."""
    rows = ground_rows(1)
    assert all(r[-1] for r in rows), _misses(rows, lambda r: f"{r[0]} {r[1]} vs {r[2]}")


# ------------------------------------------------------------------------------------------------ 3: excited levels

@expected_failure(lambda: WHY_EXCITED + _misses(excited_rows(), lambda r: f"{r[0]} {r[1]}: {r[2]} vs {r[3][:3]}"))
def test_the_first_level_of_each_multiplicity_is_nists_to_1_per_cent() -> None:
    """Target (NIST ASD, H I to Kr I): for each multiplicity NIST gives below the limit in LS coupling, the lowest level
    of that multiplicity outside the ground term (C I: 1D2 at 10192.657, 3P0 of 2p3s at 60333.448, 5S2 at 33735.121
    cm^-1): the package's lowest level of that multiplicity has NIST's term and its energy to 1 per cent.
    tolerance: TOL = 0.01 (1 per cent) is the single-configuration HF+MP2 target band (omits CI/QED; NIST v.s is 1e-8 to 1e-2 cm^-1)."""
    rows = excited_rows()
    assert all(r[-1] for r in rows), _misses(rows, lambda r: f"{r[0]} {r[1]}: {r[2]} vs {r[3][:3]}")


# ------------------------------------------------------------------------------------------------ 4, 5: fine structure

@expected_failure(lambda: WHY_INTERVAL + _misses(interval_rows(), lambda r: f"{r[0]} {r[1]} vs {r[2]:.4g}"))
def test_the_ground_multiplets_first_interval_is_nists_to_1_per_cent() -> None:
    """Target (NIST ASD, H I to Kr I): the first fine-structure interval of the ground term, its second level above the
    ground level (C I 16.4167, O I 158.265, Fe I 415.933 cm^-1), to 1 per cent, for every ground term with two levels.
    tolerance: TOL = 0.01 (1 per cent) is the one-body spin-orbit target band (omits two-body Breit-Pauli and core polarization; NIST lv[1].s is 1e-4 to 1e-2 cm^-1)."""
    rows = interval_rows()
    assert all(r[-1] for r in rows), _misses(rows, lambda r: f"{r[0]} {r[1]} vs {r[2]:.4g}")


@expected_failure(lambda: WHY_RATIO + _misses(ratio_rows(), lambda r: f"{r[0]} {r[1]} vs {r[2]:.4g}"))
def test_landes_interval_ratio_of_the_ground_multiplet_is_nists_to_1_per_cent() -> None:
    """Target (NIST ASD, H I to Kr I): the ratio of the ground term's second interval to its first, (E_2 - E_1)/(E_1 -
    E_0) (Lande's rule gives J_2/J_1; C I measures 1.645, O I 0.432, Fe I 0.693), to 1 per cent, for every ground term
    with three levels or more.
    tolerance: TOL = 0.01 (1 per cent) is the one-body spin-orbit target band (omits two-body Breit-Pauli and term mixing; NIST propagated errors are < 1e-4)."""
    rows = ratio_rows()
    assert all(r[-1] for r in rows), _misses(rows, lambda r: f"{r[0]} {r[1]} vs {r[2]:.4g}")


# ------------------------------------------------------------------------------------------------ 6: ionization

@expected_failure(lambda: WHY_IONIZATION + _misses(ionization_rows(), lambda r: f"{r[0]} {r[1]} vs {r[2]:.4f}"))
def test_the_first_ionization_energy_h_to_kr_is_nists_to_1_per_cent() -> None:
    """Target (NIST ASD, ionization energies): the first ionization energy of every atom H to Kr, to 1 per cent.
    tolerance: TOL = 0.01 (1 per cent) is the nonrelativistic HF+MP2 target band (omits multi-reference CI and QED; NIST v.s is 1e-11 to 1e-4 eV)."""
    rows = ionization_rows()
    assert all(r[-1] for r in rows), _misses(rows, lambda r: f"{r[0]} {r[1]} vs {r[2]:.4f}")


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
