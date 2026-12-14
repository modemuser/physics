"""The cheat sheet points only at the suite (run 2452): every test it cites exists, every function it names is there;
the sheet itself holds no physics."""
from __future__ import annotations

import importlib
import pathlib
import sys

from physics import cheatsheet as C

HERE = pathlib.Path(__file__).parent


def test_every_cell_points_at_a_test_or_a_function() -> None:
    cols = {c[0] for c in C.COLUMNS}
    for concept, row in list(C.ROWS.items()) + list(C.THINGS.items()):
        assert set(row) == cols, concept
        for cell in row.values():
            if cell is None:
                continue
            tex, src = cell
            if src.startswith(C.T):
                path, fn = src[len(C.T):].split("::")
                assert f"def {fn}(" in (HERE / path).read_text(), src
            else:
                mod, name = src[len(C.F):].rsplit(".", 1)
                assert hasattr(importlib.import_module("physics." + mod), name), src


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
