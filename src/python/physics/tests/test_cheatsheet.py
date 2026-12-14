"""The cheat sheet's cells hold (run 2452): every check runs, every test it cites exists, every function it names is
there."""
from __future__ import annotations

import importlib
import pathlib
import sys

from physics import cheatsheet as C

HERE = pathlib.Path(__file__).parent


def test_every_cell_is_checked_or_points_at_a_test_or_a_function() -> None:
    cols = {c[0] for c in C.COLUMNS}
    for concept, row in C.ROWS.items():
        assert set(row) == cols, concept
        for cell in row.values():
            if cell is None:
                continue
            tex, src = cell
            if src.startswith(C.S):
                assert src[len(C.S):] in C.CHECKS
            elif src.startswith(C.T):
                path, fn = src[len(C.T):].split("::")
                assert f"def {fn}(" in (HERE / path).read_text(), src
            else:
                mod, name = src[len(C.F):].rsplit(".", 1)
                assert hasattr(importlib.import_module("physics." + mod), name), src


def test_the_checks_hold() -> None:
    assert len(C.run_checks()) == 15


def test_hypercharge_is_the_steady_wave_and_weak_isospin_the_wave_of_two() -> None:
    """Holds for all 240 roots: f = sum_day g_t = -6 Y, s2 = sum_day (-1)^t g_t = -30 T3; so p = -f s2/15 = -12 Y T3."""
    C.charge_waves()
    C.momentum_cross_term()


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
