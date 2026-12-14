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
              + [(f"E{n}", r, series_cols) for n, r in C.SERIES.items()]
              + [(f"units E{n}", r, set(C.UNITS_QUANTITIES)) for n, r in C.UNITS.items()])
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
    assert C.render().count(r"\newpage") == 4 and "the constants" in C.render()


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


def test_the_storeys_give_every_concept_row_a_cell() -> None:
    """14 Dec: the constants column of the series page is split up: the storeys give one cell for every concept
    row of the first sheet (time, distance, velocity, energy, ...) and one row for every storey E0 to E16; E0 starts
    every column with 1. The series page keeps no constants column."""
    flat = [q for _, qs in C.ROW_GROUPS for q in qs]
    assert list(C.UNITS_QUANTITIES) == flat
    assert list(C.UNITS) == list(range(17))
    assert all(set(row) == set(flat) for row in C.UNITS.values())
    assert all(C.UNITS[0][q][0] == "$1$" for q in flat)
    assert "constants" not in {c[0] for c in C.SERIES_COLUMNS}


def test_the_big_sheet_is_minimal() -> None:
    """14 Dec: the big sheet puts the concept rows and the constants against the storeys E0..E16 once, left to right;
    the layers stand inside their storey (the holon's two at E8, the waves and the projection at E9, the screen and the
    lens at E12); the four views of standard physics stand apart after E16, with room for the known laws. Every cell is
    two things: the mathematics, and the constants (the values the storey holds). No source, no prose."""
    tex = C.render_big()
    assert r"\src" not in tex and "test:" not in tex and "fn:" not in tex
    storeys = [n for _, n, _ in C.BIG_COLUMNS if n is not None]
    assert storeys == sorted(storeys) and set(storeys) == set(range(17))          # E0 to E16 once, left to right
    assert {k: n for k, n, _ in C.BIG_COLUMNS if k in {c[0] for c in C.COLUMNS}} == {
        "holon": 8, "holons": 8, "waves": 9, "projection": 9, "screen": 12, "lens": 12,
        "einstein": None, "quantum": None, "statistical": None, "newton": None}
    assert [n for _, n, _ in C.BIG_COLUMNS][-4:] == [None] * 4                       # the views last, apart
    assert C.split_cell(r"$u=\pm1$: $1-u^2=0$ ($N\psi^2$ owed)") == (r"$1-u^2=0$, $N\psi^2$", r"$u=\pm1$")
    assert C.split_cell(r"$\tfrac{3}{30}$: the hour (put in)") == ("", r"$\tfrac{3}{30}$$^\dagger$")
    assert C.split_cell(r"$E=E_e+E_o$: $6,12,14,15,19,20,30$") == (r"$E=E_e+E_o$", r"$6,12,14,15,19,20,30$")
    assert C.split_cell("one link a step") == ("one link a step", "")
    assert [g for g, _ in C.BIG_GROUPS[:3]] == ["the alphabet", "the shares", "the laws with the ticks"]
    assert len(C.ALPHABET) == 4                                                          # aleph, gimel, daleth, beth
    rows = [r for _, rs in C.BIG_GROUPS for r in rs]
    shown = {(k, p) for r in rows for k, n, _ in C.BIG_COLUMNS for c in [C.big_cell(r, k, n)] if c for p in c[1].split(", ")}
    assert C.POP <= shown, C.POP - shown                                                 # every bold constant is on the sheet
    assert r"\boldmath" in tex
    assert C.split_cell(r"clocks $5$, $\varphi=2\cos\frac\pi5$; $|W|=120$") == ("", r"$5$, $\varphi=2\cos\frac\pi5$, $|W|=120$")


def test_the_big_sheets_own_cells_point_at_tests() -> None:
    """The big sheet's own rows (alphabet, shares, laws with the ticks, the storeys' units) and the cells delivered in
    sheets/cells/*.tsv point at a test or a function that exists; a delivered cell names a real row and column and
    fills only a cell that was open (it never overwrites)."""
    rows = {r for _, rs in C.BIG_GROUPS for r in rs}
    keys = {k: n for k, n, _ in C.BIG_COLUMNS}
    cells = [c for r in C.BIG_ROWS.values() for c in r.values()] + list(C.EXTRA.values())
    for tex, src in cells:
        if src.startswith(C.T):
            path, fn = src[len(C.T):].split("::")
            assert f"def {fn}(" in (HERE / path).read_text(), src
        else:
            mod, name = src[len(C.F):].rsplit(".", 1)
            assert hasattr(importlib.import_module("physics." + mod), name), src
    for row, col in C.EXTRA:
        assert row in rows and col in keys, (row, col)
        assert C.big_cell(row, col, keys[col], extra=False) is None, (row, col)


def _resolves(src: str) -> bool:
    """a pointer names a test that is defined in its file, or a function that its module has"""
    if src.startswith(C.T):
        path, fn = src[len(C.T):].split("::")
        return f"def {fn}(" in (HERE / path).read_text()
    mod, name = src[len(C.F):].rsplit(".", 1)
    return hasattr(importlib.import_module("physics." + mod), name)


def test_the_cube_has_eight_corners_whose_laws_point_at_tests() -> None:
    """14 Dec: the cube of physics. c is the unit, not an axis; the axes are hbar, G and k_B, so the corners are the
    eight sets of them ("c" alone: none switched on), each in CUBE and CUBE_CORNERS once. Every law of a corner points
    at a test or a function that exists; an open law is None (grey), and none is marked as cannot-be (no test says
    one cannot). Each diagonal joins two corners that differ in the constants it names, carries its pure number, and
    its cell points at a test. The page stands second, after the E series and before the concepts."""
    from itertools import combinations
    want = {frozenset(s) for n in range(4) for s in combinations(C.CUBE_AXES, n)}
    sets = {k: frozenset(k.split()) - {"c"} for k in C.CUBE}
    assert set(sets.values()) == want and len(C.CUBE) == 8
    assert list(C.CUBE) == list(C.CUBE_CORNERS) and set(C._CUBE_BOX) == set(C.CUBE)
    for corner, laws in C.CUBE.items():
        assert laws, corner
        for name, cell in laws.items():
            if cell is None:
                assert "no test" in name, (corner, name)              # an open law says so in its own words
                continue
            assert cell[0] != C.NA, (corner, name)
            assert _resolves(cell[1]), (corner, name, cell[1])
    for label, (a, b, num, cell) in C.CUBE_DIAGONALS.items():
        assert a in C.CUBE and b in C.CUBE and num, label
        named = {x for x, sym in (("hbar", r"\hbar"), ("G", "G"), ("k_B", "k_B")) if sym in label}
        assert set(sets[a] ^ sets[b]) == named, label
        assert _resolves(cell[1]), (label, cell[1])
    tex = C.render()
    assert tex.index("the E series") < tex.index("the cube of physics") < tex.index("the cheat sheet}")


def test_the_views_stand_along_the_cubes_edges() -> None:
    """The view columns follow the cube: relativistic (the corner c = 1) with Newton, its slow reading, beside it,
    then the edges hbar (quantum) and k_B (statistical); the big sheet's views in the same order."""
    assert [c[0] for c in C.COLUMNS[-4:]] == ["einstein", "newton", "quantum", "statistical"]
    assert C.VIEWS == ("einstein", "newton", "quantum", "statistical")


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


def test_each_number_stands_where_a_storey_first_builds_it() -> None:
    """The number rows of the big sheet (run 2556): each has one birth cell, at the storey that first builds it (phi E4,
    sqrt2 and sqrt3 E5, pi, ln 2, e the projection), "cannot be" before it, nothing typed after but the own clocks."""
    births = {}
    for name, cells in C.NUMBERS.items():
        keys = [k for k, _, _ in C.BIG_COLUMNS]
        filled = [k for k in keys if k in cells and cells[k][0] != C.NA]
        births[name] = filled[0]
        assert all(cells.get(k, (None,))[0] == C.NA for k in keys[:keys.index(filled[0])]), name
    assert births == {r"$\varphi$": "E4", r"$\sqrt2$": "E5", r"$\sqrt3$": "E5", r"$\pi$": "projection",
                      r"$\ln2$": "projection", r"$e$": "projection"}


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
