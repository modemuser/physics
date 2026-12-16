"""What an atom shows close up: its charge reaching out, and its open modes (run 2333).

The screen shows a thing's summed charges, the far view (run 2332): a neutral atom arrives as nothing. Close up two
things the sum throws away are there:

  places   hydrogen's charge inside radius r, Q(r) = 1 - sum_{|x| < r} |psi_1s(x)|^2 (the Born rule, observer.quantum.born):
           1 at the centre, nothing a few radii out (enclosed_charge).
  modes    every place of an atom (an orbital) carries the sixteen's two modes (observer.quantum.fermions); a place with one of
           them filled is open, S^2 = 3/4; empty or full it is closed, S^2 = 0. Filling Z electrons level by level,
           open modes of one level taking the same spin (Hund's first rule, read from the exchange sign of
           manybody's CRY-NEW-30), the spin of the atom is read off the modes (spin_squared), and its 2S + 1 is the
           multiplicity NIST gives for the ground level (nist_multiplicity).

Put in: Hund's first rule as that reading. The order the levels fill is built by the atom's screened field
(fill_order, observer.atoms.field.screened; run 2336), no longer a typed list. Tests in
tests/test_valence.py.
"""
from __future__ import annotations

import csv
import os
import re
from collections.abc import Mapping
from fractions import Fraction
from typing import Any

import numpy as np

from physics.cache import disk_cache, freeze
from physics.observer.quantum import fermions

def fill_order() -> tuple[tuple[str, int], ...]:
    """(level, number of places) in the order the levels fill: built by the atom's own screened field, the order Z
    crosses each subshell's threshold (observer.atoms.field.screened, run 2336); no list is typed in."""
    from physics.observer.atoms.field import screened
    return screened.fill_order()


def enclosed_charge(radii_in_a: tuple[float, ...]) -> tuple[tuple[float, ...], float]:
    """Hydrogen on the net (observer.atoms.on_the_net.net_atom_states): the charge inside rho a for each rho, with a the state's own
    size, <r> = (3/2) a. Returns (Q at each rho, a in net sites)."""
    from physics.observer.atoms import on_the_net
    st = on_the_net.net_atom_states()
    c, n_side, o, psi = st["coords"], int(st["L"]), int(st["origin_idx"]), st["psi_1s"]
    d = (c - c[o] + n_side // 2) % n_side - n_side // 2
    r = np.sqrt((d.astype(float) ** 2).sum(1))
    w = np.asarray(psi, dtype=float) ** 2
    a = float(np.sum(r * w)) / 1.5
    return tuple(1.0 - float(np.sum(w[r < rho * a])) for rho in radii_in_a), a


def occupation(z: int) -> list[tuple[str, int, int]]:
    """(level, places, electrons) for the Z electrons of a neutral atom, filled in the order the screened field builds (fill_order)."""
    out: list[tuple[str, int, int]] = []
    left = z
    for level, places in fill_order():
        if left <= 0:
            break
        k = min(left, 2 * places)
        out.append((level, places, k))
        left -= k
    assert left == 0, "past the levels built"
    return out


@disk_cache(maxsize=16)
def level_spin_squared(places: int, electrons: int) -> Fraction:
    """S^2 of one level of `places` places holding `electrons`, open modes the same spin (Hund), read off the modes:
    up modes of each place first, then down modes, created on the net's vacuum; S^2 = S_x^2 + S_y^2 + S_z^2."""
    if electrons in (0, 2 * places):
        return Fraction(0)
    c = fermions.net_modes(places)
    state = fermions.net_vacuum(places).astype(np.complex128)
    order = [(x, fermions.UP) for x in range(places)] + [(x, fermions.DOWN) for x in range(places)]
    for x, s in order[:electrons]:
        state = c[x][s].conj().T @ state
    state = state / np.linalg.norm(state)
    sx, sy, sz = fermions.net_spin(places)
    s2 = sum(float(np.vdot(state, op @ (op @ state)).real) for op in (sx, sy, sz))
    return Fraction(s2).limit_denominator(16)


def hund_spin_squared(places: int, electrons: int) -> Fraction:
    """S^2 of a level of `places` places holding `electrons`, by the rule proven by induction (run 2337):
    S = (1/2) min(k, 2n - k). Up to half filling the all-up state is the top of its multiplet (S+ gives zero on it);
    past half filling the holes carry the spin. Checked against the modes (level_spin_squared) for n = 1, 3, 5."""
    s = Fraction(min(electrons, 2 * places - electrons), 2)
    return s * (s + 1)


def spin_squared(z: int) -> Fraction:
    """S^2 of the atom: the open levels' spins add (closed levels give 0); with one open level, as in every atom
    filled here, it is that level's, by the rule (hund_spin_squared)."""
    open_levels = [(p, k) for _, p, k in occupation(z) if 0 < k < 2 * p]
    assert len(open_levels) <= 1
    return hund_spin_squared(*open_levels[0]) if open_levels else Fraction(0)


def multiplicity(z: int) -> int:
    """2S + 1 from S^2 = S (S + 1)."""
    s2 = float(spin_squared(z))
    s = (-1 + (1 + 4 * s2) ** 0.5) / 2
    return int(round(2 * s + 1))


def nist_multiplicity(z: int) -> int:
    """2S + 1 of the neutral atom's ground level, as NIST lists it (registry/data/nist_ionization_energies.csv)."""
    from physics.data import nist as atom
    with open(os.path.join(atom.DATA, "nist_ionization_energies.csv"), encoding="utf-8") as fh:
        for r in csv.DictReader(fh):
            if r["At. num"] == str(z) and r["Ion Charge"].strip() in ("0", ""):
                m = re.match(r"(\d+)", r["Ground Level"])
                if not m:
                    raise ValueError(f"Z = {z}: ground level {r['Ground Level']!r} has no LS multiplicity")
                return int(m.group(1))
    raise KeyError(z)


# -- The outliers, set beside the screened field's thresholds (run 2338; a lead) -----------------------------------

@disk_cache(maxsize=1)
def _ground_shells() -> Mapping[str, tuple[int, str]]:
    from physics.data import nist as atom
    out: dict[str, tuple[int, str]] = {}
    with open(os.path.join(atom.DATA, "nist_ionization_energies.csv"), encoding="utf-8") as fh:
        for r in csv.DictReader(fh):
            if r["At. num"].isdigit() and r["Ion Charge"].strip() in ("0", ""):
                out[r["Sp. Name"].split()[0]] = (int(r["At. num"]), r["Ground Shells (a)"].strip())
    return freeze(out)


def measured_configuration(z: int) -> dict[str, int]:
    """The neutral atom's measured ground configuration as NIST lists it ('[Ar].3d5.4s'), cores expanded."""
    table = _ground_shells()
    by_z = {v[0]: (k, v[1]) for k, v in table.items()}
    out: dict[str, int] = {}
    for part in by_z[z][1].split("."):
        core = re.fullmatch(r"\[(\w+)\]", part)
        if core:
            out.update(measured_configuration(table[core.group(1)][0]))
            continue
        m = re.fullmatch(r"(\d+[spdfg])(\d*)", part)
        assert m, (z, part)
        out[m.group(1)] = int(m.group(2) or 1)
    return out


def built_configuration(z: int) -> dict[str, int]:
    return {o: k for o, _, k in occupation(z)}


def outliers(z_range: range = range(1, 104)) -> list[dict[str, Any]]:
    """Atoms whose measured configuration differs from the built one, each with the level being filled (the built
    order's last), that level's threshold Z_c (observer.atoms.field.screened) and whether the atom lies below it (early) or not."""
    from physics.observer.atoms.field import screened
    zc = {f"{n}{screened.LETTERS[l]}": z for z, n, l in screened.thresholds()}
    out = []
    for z in z_range:
        built, measured = built_configuration(z), measured_configuration(z)
        if {k: v for k, v in built.items() if v} == {k: v for k, v in measured.items() if v}:
            continue
        level = occupation(z)[-1][0]
        out.append({"z": z, "level": level, "z_c": zc[level], "early": z < zc[level],
                    "moved": {o: measured.get(o, 0) - built.get(o, 0) for o in set(built) | set(measured)
                              if measured.get(o, 0) != built.get(o, 0)}})
    return out


# -- The outliers' own move and its two configurations (runs 2339 to 2344) ------------------------------------------

# Put-in: the subshell an outlier of a row gives up and the one it takes (the s electron to the d shell, the f to the d),
# named by the level being filled. A guide for where to look, read off the outliers above, not forced.
LEVEL_MOVES: dict[str, tuple[str, str]] = {
    "3d": ("4s", "3d"), "4d": ("5s", "4d"), "5d": ("6s", "5d"), "4f": ("4f", "5d"), "5f": ("5f", "6d")}

# The atoms of the outlier rows run 2339 set side by side: each outlier of the 3d, 4d, 5d, 4f and 5f rows (a subset of
# outliers()) with the atoms of the same rows that stay in the built order.
OUTLIER_STUDY: tuple[int, ...] = (23, 24, 25, 28, 29, 41, 42, 43, 46, 47, 57, 58, 63, 64, 65, 74, 78, 79, 90, 92, 96, 97)


def outlier_move(z: int) -> tuple[str, str, int, bool]:
    """(from, to, electrons moved, measured moves?) for an atom of the outlier rows: the move of its row's level
    (LEVEL_MOVES), by the number of electrons the measured configuration moves (one where it does not move)."""
    level = occupation(z)[-1][0]
    src, dst = LEVEL_MOVES[level]
    found = outliers(range(z, z + 1))
    if found:
        return src, dst, abs(found[0]["moved"][src]), True
    return src, dst, 1, False


def configs(z: int) -> tuple[dict[str, int], dict[str, int]]:
    """The built configuration of atom z and the same with its row's move made (outlier_move), empty subshells dropped."""
    built = built_configuration(z)
    src, dst, k, _ = outlier_move(z)
    moved = dict(built)
    moved[src] -= k
    moved[dst] = moved.get(dst, 0) + k
    return {o: v for o, v in built.items() if v}, {o: v for o, v in moved.items() if v}
