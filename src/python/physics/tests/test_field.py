"""Run 2338: the energy engine (physics.matter.field) and the outlier pattern (physics.matter.valence.outliers)."""
from __future__ import annotations

import sys

from physics.matter import field as F
from physics.matter import valence as V


def test_the_engine_on_hydrogen_and_helium() -> None:
    """Hydrogen -0.457 Ha (local exchange leaves one electron's own field: the 9 per cent this approximation is known
    for); helium -2.7236 Ha; helium's 1s2s singlet above its triplet (sum rule), splitting 1.10 eV (measured 0.796)."""
    assert abs(F.solve(1, {"1s": (1, 0)})["E"] + 0.4571) < 2e-4
    he = F.solve(2, {"1s": (1, 1)})["E"]
    assert abs(he + 2.7236) < 2e-4
    trip = F.solve(2, {"1s": (1, 0), "2s": (1, 0)})["E"]
    mixed = F.solve(2, {"1s": (1, 0), "2s": (0, 1)})["E"]
    split = (2 * mixed - trip - trip) * F.HARTREE_EV
    assert 1.0 < split < 1.2


def test_the_outliers_early_in_a_row_lie_below_the_threshold() -> None:
    """Run 2338's lead: the atoms that leave the built order early in a row all lie below the Z_c of the level being
    filled; the 5d row, which starts above its Z_c, has none; the late ones (Cu, Ru to Ag, Pt, Au, Lr) lie above."""
    out = V.outliers()
    early = [o["z"] for o in out if o["early"]]
    assert early == [24, 41, 42, 57, 58, 64, 89, 90, 91, 92, 93, 96]
    assert [o["z"] for o in out if not o["early"]] == [29, 44, 45, 46, 47, 78, 79, 103]
    assert not any(o["early"] and o["level"] == "5d" for o in out)


def main() -> int:
    for t in (test_the_outliers_early_in_a_row_lie_below_the_threshold, test_the_engine_on_hydrogen_and_helium):
        t()
        print(f"ok {t.__name__}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
