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
    series_cols = {c[0] for c in C.SERIES_COLUMNS}
    sheets = ([(k, r, cols) for k, r in list(C.ROWS.items()) + list(C.THINGS.items())]
              + [(k, {c: v for c, v in r.items() if c != "ties"}, cols) for k, r in C.CONSTANTS.items()]
              + [(f"E{n}", r, series_cols) for n, r in C.SERIES.items()])
    for concept, row, want in sheets:
        assert set(row) == want, concept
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


def test_the_concepts_come_in_groups_with_conjugates_in_line() -> None:
    """The concept rows are drawn in groups (ROW_GROUPS), each row once, in the dict's order: light; where and when
    (time, distance, velocity); how much (energy, momentum, mass), so that time and energy, distance and momentum stand
    at the same place in their groups (the conjugate pairs); what couples; counting ways (entropy, temperature)."""
    from physics import cheatsheet as C
    flat = [r for _, rows in C.ROW_GROUPS for r in rows]
    assert flat == list(C.ROWS) and len(set(flat)) == len(flat)
    g = dict(C.ROW_GROUPS)
    assert g["where and when"][:2] == ("time", "distance") and g["how much"][:2] == ("energy", "momentum")
    assert flat[0] == "light"


def test_every_constant_ties_concept_rows_and_stands_in_a_group() -> None:
    """The third sheet (run 2520): each constant's "ties" are keys of ROWS, every constant stands in one group, once, in
    the dict's order, and the sheet is the third page."""
    for name, row in C.CONSTANTS.items():
        assert row["ties"] and all(t in C.ROWS for t in row["ties"]), name
    flat = [r for _, rows in C.CONSTANT_GROUPS for r in rows]
    assert flat == list(C.CONSTANTS) and len(set(flat)) == len(flat)
    assert [g for g, _ in C.CONSTANT_GROUPS] == ["the rates", "the couplings", "the mass ratios"]
    assert C.render().count(r"\newpage") == 3 and "the constants" in C.render()


def test_the_series_is_the_first_page_with_e0_to_e16_in_four_bands() -> None:
    """The overview (run 2521): rows E0..E16, each in one band, in order (below the holon E0..E7, the holon E8, the modem
    E9..E12, above E13..E16); the page comes first; a storey's name is its label in physics.labels.STOREYS."""
    from physics import labels
    flat = [n for _, ns in C.SERIES_GROUPS for n in ns]
    assert flat == list(C.SERIES) == list(range(17))
    assert [g for g, _ in C.SERIES_GROUPS] == ["below the holon", "the holon", "the modem", "above"]
    tex = C.render()
    assert tex.index("the E series") < tex.index("the cheat sheet}") < tex.index("the constants}")
    for n, row in C.SERIES.items():
        assert (row["name"][0] if row["name"] else None) == labels.STOREYS.get(n), n


def test_the_series_lists_the_constants_held_at_each_storey() -> None:
    """A storey's "constants" cell names exactly the rows of CONSTANTS that have a value in the layers sitting at that
    storey (STOREY_LAYERS: the holon at E8, the waves and the projection at E9, the screen and the lens at E12)."""
    for n, row in C.SERIES.items():
        layers = C.STOREY_LAYERS.get(n, ())
        held = {k for k, r in C.CONSTANTS.items() if any(r[c] is not None and r[c][0] != C.NA for c in layers)}
        if not held:
            assert row["constants"] is None, n
            continue
        text = row["constants"][0]
        assert {k for k in C.CONSTANTS if k in text} == held, (n, held)
    for n, layers in C.STOREY_LAYERS.items():
        assert all(c in {x[0] for x in C.COLUMNS} for c in layers)


def test_no_cell_is_written_twice() -> None:
    """A row written with the same layer twice keeps only the last (Python's dict literal), so a merge that takes both
    sides can grey a filled cell without a sound (14 Dec: distance x holons). Parse the source: no dict repeats a key."""
    import ast
    import inspect
    from physics import cheatsheet as C
    for node in ast.walk(ast.parse(inspect.getsource(C))):
        if isinstance(node, ast.Dict):
            keys = [k.value for k in node.keys if isinstance(k, ast.Constant)]
            assert len(keys) == len(set(keys)), (node.lineno, sorted(k for k in set(keys) if keys.count(k) > 1))


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
