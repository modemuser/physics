"""The cheat sheet points only at the suite (run 2452): every test it cites exists, every function it names is there;
the sheet itself holds no physics."""
from __future__ import annotations

import importlib
from fractions import Fraction
import pathlib
import re
import sys

from physics.observer.sheets import cheatsheet as C

HERE = pathlib.Path(__file__).parents[2]


def test_every_cell_points_at_a_test_or_a_function() -> None:
    cols = {c[0] for c in C.COLUMNS}
    series_cols = {c[0] for c in C.SERIES_COLUMNS}
    sheets = ([(k, r, cols) for k, r in list(C.ROWS.items()) + list(C.THINGS.items())]
              + [(k, {c: v for c, v in r.items() if c != "ties"}, cols) for k, r in C.CONSTANTS.items()]
              + [(f"E{n}", r, series_cols) for n, r in C.SERIES.items()]
              + [(f"units E{n}", r, set(C.UNITS_QUANTITIES)) for n, r in C.UNITS.items()]
              + [(f"three sides {k}", r, {c[0] for c in C.THREE_SIDES_COLUMNS}) for k, r in C.THREE_SIDES.items()])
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


def test_the_series_says_crystal_quasicrystal_fluid() -> None:
    """16 Dec: "a crystal in E8, a quasi-crystal in E9, and some kind of fluid thing in observer space ... it can go
    into the table". A column "seen as": E8 a crystal (the tick an integer symmetry of order 30 of its lattice, allowed
    in eight dimensions), E9 a quasicrystal (the screen's fifth of a turn, which no lattice in a plane has; Elser and
    Sloane), E12 a fluid (the far view isotropic, Hermann); each cell points at run 2727's test."""
    assert "seen as" in {c[0] for c in C.SERIES_COLUMNS}
    want = {8: ("crystal", "test_the_tick_is_a_symmetry_of_e8s_crystal_allowed_in_eight_dimensions"),
            9: ("quasicrystal", "test_e8_on_its_golden_half_is_elser_and_sloanes_quasicrystal"),
            12: ("fluid", "test_the_screens_far_view_is_isotropic_for_tensors_of_rank_two_and_four")}
    for n, (word, test) in want.items():
        tex, src = C.SERIES[n]["seen as"]
        assert word in tex and src.endswith("machine/test_bracket.py::" + test), (n, tex, src)


def test_the_concepts_come_in_groups_with_conjugates_in_line() -> None:
    """The concept rows are drawn in groups (ROW_GROUPS), each row once, in the dict's order: light; where and when
    (time, distance, velocity); how much (energy, momentum, mass), so that time and energy, distance and momentum stand
    at the same place in their groups (the conjugate pairs); what couples; counting ways (entropy, temperature)."""
    from physics.observer.sheets import cheatsheet as C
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
    assert C.render().count(r"\newpage") == 5 and "the constants" in C.render()


def test_the_series_is_the_first_page_with_e0_to_e16_in_four_bands() -> None:
    """The overview (run 2521): rows E0..E16, each in one band, in order (below the holon E0..E7, the holon E8, the modem
    E9..E12, above E13..E16); the page comes first; a storey's name is its label in physics.observer.dictionary.STOREYS."""
    from physics.observer import dictionary
    flat = [n for _, ns in C.SERIES_GROUPS for n in ns]
    assert flat == list(C.SERIES) == list(range(17))
    assert [g for g, _ in C.SERIES_GROUPS] == ["below the holon", "the holon", "the modem", "above"]
    tex = C.render()
    assert tex.index("the E series") < tex.index("the cheat sheet}") < tex.index("the constants}")
    for n, row in C.SERIES.items():
        assert (row["name"][0] if row["name"] else None) == dictionary.STOREYS.get(n), n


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
    assert C.pops() <= shown, C.pops() - shown                                           # every bold constant is on the sheet
    assert r"\boldmath" in tex
    assert C.split_cell(r"clocks $5$, $\phi=2\cos\frac\pi5$; $|W|=120$") == ("", r"$5$, $\phi=2\cos\frac\pi5$, $|W|=120$")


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
    from physics.observer.sheets import cheatsheet as C
    for node in ast.walk(ast.parse(inspect.getsource(C))):
        if isinstance(node, ast.Dict):
            keys = [k.value for k in node.keys if isinstance(k, ast.Constant)]
            assert len(keys) == len(set(keys)), (node.lineno, sorted(k for k in set(keys) if keys.count(k) > 1))


def test_each_number_stands_where_a_storey_first_builds_it() -> None:
    """The number rows of the big sheet (run 2556): each has one birth cell, at the storey that first builds it, each
    storey alone (phi E4, sqrt2 E5, sqrt3 E6, pi, ln 2, e the projection; first_numbers.birth), "cannot be" before it,
    nothing typed after but the own clocks."""
    births = {}
    for name, cells in C.NUMBERS.items():
        keys = [k for k, _, _ in C.BIG_COLUMNS]
        filled = [k for k in keys if k in cells and cells[k][0] != C.NA]
        births[name] = filled[0]
        assert all(cells.get(k, (None,))[0] == C.NA for k in keys[:keys.index(filled[0])]), name
    assert births == {r"$\varphi$": "E4", r"$\sqrt2$": "E5", r"$\sqrt3$": "E6", r"$\pi$": "projection",
                      r"$\ln2$": "projection", r"$e$": "projection"}


# ---- the cell audit of 15 Dec (the cell audit of the site batch of 15 Dec): one test per kind ----------

def _all_cells():
    """every filled cell of every sheet: (where, latex, pointer); open (None) and cannot-be (NA) cells left out"""
    tables = (("concepts", C.ROWS), ("things", C.THINGS), ("constants", C.CONSTANTS), ("big", C.BIG_ROWS),
              ("series", C.SERIES), ("units", C.UNITS), ("three sides", C.THREE_SIDES))
    for name, tab in tables:
        for row, cells in tab.items():
            for col, x in cells.items():
                if col != "ties" and x is not None and x[0] != C.NA:
                    yield (name, row, col), C.fill(x[0]), x[1]
    for (row, col), x in C.EXTRA.items():
        if x[0] != C.NA:
            yield ("delivered", row, col), C.fill(x[0]), x[1]
    for corner, laws in C.CUBE.items():
        for name, x in laws.items():
            if x is not None:
                yield ("cube", corner, name), C.fill(x[0]), x[1]
    for label, (_, _, _, x) in C.CUBE_DIAGONALS.items():
        yield ("diagonal", label, ""), C.fill(x[0]), x[1]


def _raw(row: str, col: str) -> tuple[str, str] | None:
    """the (latex, pointer) the big sheet draws at (row, col) before it is split: the sheet's own cell first (as
    big_cell reads it), a delivered one (sheets/cells) only where the own one is open"""
    n = {k: m for k, m, _ in C.BIG_COLUMNS}[col]
    if row in C.BIG_ROWS:
        own = C.BIG_ROWS[row].get(col)
    elif n == 0:
        own = ("$1$", C.ONE)
    elif col.startswith("E") and col[1:].isdigit():
        own = C.UNITS[n].get(row) if row in C.UNITS_QUANTITIES else None
    else:
        own = (C.ROWS.get(row) or C.CONSTANTS.get(row) or {}).get(col)
    x = own if own is not None else C.EXTRA.get((row, col))
    return (C.fill(x[0]), x[1]) if x is not None else None             # as drawn: the pointers filled


_LEPTONS = r"$m_\mu/m_e$, $m_\tau/m_\mu$"
_VB_ = "laws/test_views_of_the_basics.py::"
# disagree (10 lines): each audited cell, the test it must cite and what its formula must (and must not) say
AUDIT_DISAGREE: dict[tuple[str, str], tuple[str, tuple[str, ...], tuple[str, ...]]] = {
    (r"energy $E_k$", "einstein"): ("modem/test_light.py::test_e_equals_m_c_squared_opposites_radiate_two_lights_back_to_back",
                                    (r"E=mc^2",), ()),
    ("temperature", "einstein"): ("laws/test_laws.py::test_CRY_111_tolmans_law", ("Tolman",), (r"8\pi M",)),
    (_LEPTONS, "newton"): (_VB_ + "test_mass_ratio_in_newton_is_the_inverse_ratio_of_recoil_speeds",
                           (r"m_\mu/m_e=|v_e/v_\mu|", r"m_\tau/m_\mu=|v_\mu/v_\tau|"), (r"v_p",)),
    (_LEPTONS, "einstein"): (_VB_ + "test_mass_ratio_in_einstein_is_the_ratio_of_rest_energies",
                             (r"E_\mu/E_e=m_\mu/m_e", r"E_\tau/E_\mu=m_\tau/m_\mu"), ()),
    (_LEPTONS, "statistical"): (_VB_ + "test_mass_ratio_in_statistical_is_the_squared_ratio_of_thermal_wavelengths",
                                (r"m_\mu/m_e=(\lambda_e/\lambda_\mu)^2", r"m_\tau/m_\mu=(\lambda_\mu/\lambda_\tau)^2"), ()),
    (r"$\sin^2\theta_W$", "E5"): ("observer/sheets/test_storeys_below.py::test_e1_to_e7_tick_laws_and_couplings",
                                  (r"\mathrm{Tr}\,T_3^2", r"\frac{9}{40}"), (r"\frac29",)),
    (r"mass $4\sigma_e\sigma_o$", "E5"): ("observer/sheets/test_storeys_below.py::test_e1_to_e7_shares_born_and_empty_storeys",
                                          (r"4\sigma_e\sigma_o", r"\frac89"), (r"\alpha\omega",)),
    ("temperature", "waves"): ("observer/matter/thermo/test_temperature.py::test_CRY_NEW_260_temperature_in_the_holon_and_waves",
                               (r"1/T=\ln\frac{15E-fs_2}{15E+fs_2}",), (r"$\times$",)),
    ("mass", "holon"): ("modem/test_families_seesaw.py::test_the_families_split_by_the_golden_ratio", (r"\phi",), ()),
    (r"$\hbar$", "einstein"): ("modem/translation/test_action.py::test_one_hbar_for_energy_and_momentum", (r"b^2=a^2",), ()),
}
# what split_cell must not tear out of these cells' words: lone symbols that are no law and no constant
AUDIT_LONE = {("mass", "holon"): {"$d$", "$L$", "$e$", r"$\phi$"}, (r"$\hbar$", "einstein"): {r"$\hbar$", "$E$", "$p$"},
              ("temperature", "waves"): {r"$\times$"}}


def test_audit_disagree_each_cell_cites_the_test_of_its_own_law() -> None:
    """A cell cites the test that checks its own law, and says all of what that test checks (the lepton ratios' second
    halves; E5's weak mixing 9/40 is a trace, not the shares' 2/9); split_cell tears no lone symbol or operator out of
    a cell's words. Every split piece of every big-sheet cell is a formula or a value, never a bare operator."""
    for (row, col), (test, must, must_not) in AUDIT_DISAGREE.items():
        cell = _raw(row, col)
        assert cell is not None, (row, col)
        tex, src = cell
        assert src == C.T + test, (row, col, src)
        assert all(m in tex for m in must), (row, col, [m for m in must if m not in tex])
        assert not any(m in tex for m in must_not), (row, col, [m for m in must_not if m in tex])
    keys = {k: n for k, n, _ in C.BIG_COLUMNS}
    for (row, col), lone in AUDIT_LONE.items():
        maths, vals = C.big_cell(row, col, keys[col])
        pieces = set(maths.split(", ")) | set(vals.replace(r"$^\dagger$", "").split(", "))
        assert not pieces & lone, (row, col, pieces & lone)
    rows = [r for _, rs in C.BIG_GROUPS for r in rs]
    for row in rows:
        for col, n, _ in C.BIG_COLUMNS:
            c = C.big_cell(row, col, n)
            for piece in (c[0].split(", ") + c[1].split(", ")) if c else ():
                assert piece.strip("$^\\dagger") not in {r"\times", r"\cdot", r"\pm", "="}, (row, col, piece)


def test_audit_wrong_storey_a_law_stands_where_it_is_built_and_is_not_repeated() -> None:
    """A law stands at the storey that first builds it; a later storey where nothing changes stays open or shows what
    changes. No row repeats a cell verbatim in the next filled column (E0's one excepted). 2^-127 is the coupling at
    u = -1/4, the projection's: not at the holon (u = 0: 2^-120/120) nor between holons; the CODATA comparison stands
    where the measurement is met. The universe's put-in stands once between holons, its Planck comparison at the lens.
    Above E9 each storey says its own k links and its own horizon, not the generic law."""
    rows = [r for _, rs in C.BIG_GROUPS for r in rs]
    for row in rows:
        prev = None
        for col, n, _ in C.BIG_COLUMNS:
            c = C.big_cell(row, col, n)
            if not c or c[0] == "---" or n == 0:
                continue
            assert prev is None or c != prev[1], (row, prev[0], col, c)
            prev = (col, c)
    for row, col in ((r"gravity $\alpha_G$", "holon"), (r"gravity $\alpha_G$", "holons"), ("gravity", "holons"),
                     (r"$G$", "holon"), (r"$G$", "holons")):
        cell = _raw(row, col)
        assert cell is None or ("127" not in cell[0] and "CODATA" not in cell[0]), (row, col, cell)
    assert C.fill(C.ALPHA_G_REST) in _raw(r"gravity $\alpha_G$", "holon")[0]          # 2^-beth/beth at rest
    assert "CODATA" in _raw(r"$G$", "lens")[0]
    universe = r"universe $N\alpha_G^2$"
    for col in ("waves", "projection", "screen", "einstein"):
        assert _raw(universe, col) is None, (universe, col)
    assert "Planck" in _raw(universe, "lens")[0]
    for row, col in ((r"charge $\alpha_{em}$", "screen"), (r"$\alpha$", "screen"), (r"weak, strong $\alpha_W$, $\alpha_s$", "screen"),
                     (r"$\alpha_s$", "screen"), (r"$\sin^2\theta_W$", "screen"), (r"weak, strong $\alpha_W$, $\alpha_s$", "holons")):
        assert _raw(row, col) is None, (row, col)
    assert r"|W(E_4)|" in _raw(r"charge $\alpha_{em}$", "E4")[0]
    for n in (10, 11, 13, 14, 15, 16):
        k = n - 8
        assert rf"\lambda_{{{n}}}" in _raw("entropy", f"E{n}")[0] or rf"\Omega_{{{n - 10}}}" in _raw("entropy", f"E{n}")[0], n
        assert "h(y)" not in _raw("entropy", f"E{n}")[0], n
        mom = _raw("momentum", f"E{n}")[0]
        assert (rf"\sum_{{j=0}}^{{{k - 1}}}" in mom) or (k == 2 and r"(c_0-c_1)^2" in mom), (n, mom)


def test_audit_textbook_vs_model_the_model_law_where_the_package_has_it() -> None:
    """Where the package computes its own law, the cell shows it, and the textbook law stays in the views: Hawking's
    T_H comes from the crowd's count (observer.spacetime.evaporation), not put in; S = A/4 from that T_H and the first law;
    Einstein's equation from delta Q = T dS on local horizons (observer.spacetime.jacobson); the leptons' table is the
    package's circulant (observer.particles.koide_table), not Brannen's cosine."""
    want = {("gravity", "statistical"): ("observer/spacetime/test_evaporation.py::test_hawking_temperature_from_the_crowds_count", r"T_H"),
            ("area", "statistical"): ("observer/spacetime/test_evaporation.py::test_page_curve_over_the_evaporation", r"S=A/4"),
            ("gravity", "einstein"): ("observer/spacetime/test_jacobson.py::test_einstein_from_horizons", r"8\pi G\,T_{ab}"),
            (_LEPTONS, "waves"): ("observer/particles/test_koide_table.py::test_the_circulant_law", r"P^{-1}")}
    for (row, col), (test, text) in want.items():
        tex, src = _raw(row, col)
        assert src == C.T + test and text in tex, (row, col, tex, src)
        assert "put in" not in tex and r"\cos(\delta" not in tex, (row, col, tex)
    assert "put in" not in C.CUBE["hbar G k_B"]["Bekenstein-Hawking"][0]


_DECIMAL = re.compile(r"\d\.\d")
_MEASURED = ("CODATA", "PDG", "NIST", "IAEA", "Planck", "measured")


def test_audit_number_or_fit_no_number_stands_without_its_law() -> None:
    """Rule 10: a number is the output of a tested law, where a storey first builds it or where it meets a measurement.
    A decimal stands only as `symbol = value` or beside the measurement it is compared with (CODATA, PDG, NIST, IAEA,
    Planck); a count stands with the law that counts it (C(8,4) = 70); a put-in is marked as one."""
    rows = [r for _, rs in C.BIG_GROUPS for r in rs]
    for row in rows:
        for col, n, _ in C.BIG_COLUMNS:
            c = C.big_cell(row, col, n)
            raw = _raw(row, col)
            for piece in (c[1].split(", ") if c else ()):
                body = piece.replace(r"$^\dagger$", "").strip("$")
                if _DECIMAL.search(body) and "=" not in body:
                    assert any(w in raw[0] for w in _MEASURED), (row, col, piece)
    assert r"\binom84=70" in _raw(r"$\beth$ year $\delta$", "E16")[0]
    assert "=" in _raw(r"$\beth$ year $\delta$", "lens")[0]
    assert "put in" in _raw("charge", "lens")[0]
    assert "put in" in _raw(r"weak, strong $\alpha_W$, $\alpha_s$", "holon")[0]
    assert not _DECIMAL.search(_raw(r"$m_p/m_e$", "lens")[0])


_COLLISIONS = (                                         # (pattern, what it would mean): each a symbol taken twice
    (r"\\rho", "rho is the holon's: r the radius, a Hurwitz-Radon count HR(k), a density operator w"),
    (r"\\varphi", "phi is the golden ratio, the rapidity eta"),
    (r"\|p\|/T|T\^2=", "T is the temperature: the time component of a link vector is p_0"),
    (r"(?<![A-Za-z])u=\\sqrt|2mu\^2|(?<![A-Za-z])u=3\\sqrt", "u is the speed: the raster's spacing is Delta x"),
    (r"m=c\(1-u\^2\)", "c is light's: the carrier's lift is m_0"),
    (r"N\\alpha_G|N\^2\\,2|\$N\$ protons|\$N\$ holons|N\\ln240|N\^2\$|N\^\*|N=M/m_p", "N is the clock: a count of protons or holons is n_p, n"),
    (r"hinge|membrane|field masses", "rule 13: old-map words; the modem at u = -1/4, carriers"),
)


def test_audit_terms_and_symbols_the_procedure_fixes_do_not_collide() -> None:
    """Rule 13 and the fixed symbols: rho only for the holon (the day's letter), r the radius, phi the golden ratio and
    eta the rapidity, alpha and omega the shares (the fine-structure constant is alpha_em: a bare alpha in a formula
    without omega is the share's name taken twice), T the temperature, u the speed, c light's, N the clock; no old-map
    word. Row labels as drawn on the big sheet obey the same (rho only in the day's row)."""
    import re as _re
    shares = set(C.ALPHABET) | set(C.SHARES)
    for where, tex, _ in _all_cells():
        for pat, why in _COLLISIONS:
            assert not _re.search(pat, tex), (where, why, tex)
        if where[0] in ("big", "delivered") and where[1] in shares:
            continue
        for block in _re.findall(r"\$[^$]+\$", tex):
            assert not (_re.search(r"\\alpha(?![_A-Za-z])", block) and r"\omega" not in block), (where, block)
    for _, rs in C.BIG_GROUPS:
        for row in rs:
            label = C.BIG_LABEL.get(row, row)
            assert r"\varphi" not in label, label
            assert r"\rho" not in label or r"\daleth" in label, label
            assert not _re.search(r"N\\alpha_G", label), label


def test_audit_misleading_picture_drawn_as_written_is_true() -> None:
    """A cell drawn as written shows nothing false: light's mass is the carrier's lift m_0 (not light's c); the screen's
    shell is the steps' max|x_i| = r (6r^2 + 2 places), the falloff in the distance |x|; the proton's lens cell states a
    negative audit, not a ratio of 2.5; the holon's gravity says its source M is owed."""
    assert r"m_0(1-u^2)" in _raw("light", "lens")[0]
    assert r"m=c(1-u^2)" not in (_raw(r"$c$", "lens") or ("",))[0]
    screen = _raw("area", "screen")[0]
    assert r"\max_i|x_i|=r" in screen and r"1/|x|" in screen
    assert "owed" in _raw("gravity", "holon")[0]
    assert "none" in _raw(r"$m_p/m_e$", "lens")[0]


AUDIT_MISSING = {                       # (row, column): what the package computes there (a part of the test's path)
    (r"$\gimel$ hour $\mu,\xi$", "waves"): "observer/particles/test_rolling_triangle.py::",
    (_LEPTONS, "holons"): "observer/particles/test_koide_table.py::test_three_events_of_two",
    (_LEPTONS, "holon"): "observer/particles/test_koide_table.py::test_the_centre_and_arm_table",
    ("gravity", "einstein"): "observer/spacetime/test_jacobson.py::",
    ("gravity", "statistical"): "observer/spacetime/test_evaporation.py::",
    ("information", "statistical"): "observer/spacetime/test_evaporation.py::test_page_curve",
    ("gravity", "quantum"): "observer/quantum/test_gravity_entangles.py::",
}


def test_audit_missing_cell_every_computed_cell_is_filled() -> None:
    """The cells the package computes are filled, each pointing at its test: the rolling triangle (run 2608), the
    leptons' table from three events of two and from E8's triangle (run 2609), Einstein's equation from local
    horizons (run 2605), Hawking's temperature and Page's curve (run 2606), gravity entangling two bodies; light
    cannot be below E8 (white, not grey)."""
    for (row, col), test in AUDIT_MISSING.items():
        cell = _raw(row, col)
        assert cell is not None and test in cell[1], (row, col, cell)
        assert _resolves(cell[1]), (row, col, cell[1])
    for n in range(1, 8):
        assert C.big_cell("light", f"E{n}", n) == ("---", ""), n


# ---- the condensed sheets for the papers' appendix (paper/OUTLINE.md, "The sheets") ------------------------

def test_the_condensed_sheet_has_e0_e1_to_e7_merged_e8_e9_e12_and_the_views() -> None:
    """Sheet 1 condensed: the big sheet's rows against E0, E1 to E7 merged, E8, E9, E12 and the four views. A merged
    column shows a row's first birth only: the first of its members, in order, that holds a value (E1 up to E7; at a
    storey with two layers the anchor first: holon, projection, screen); "cannot be" where every member cannot be;
    open where none has a cell. Every condensed cell is a big-sheet cell, taken whole."""
    assert [k for k, _, _ in C.CONDENSED_COLUMNS] == ["E0", "E1-E7", "E8", "E9", "E12", *C.VIEWS]
    members = {k: m for k, _, m in C.CONDENSED_COLUMNS}
    assert members["E1-E7"] == tuple(f"E{n}" for n in range(1, 8))
    assert members["E8"] == ("holon", "holons") and members["E9"] == ("projection", "waves")
    assert members["E12"] == ("screen", "lens")
    n_of = {k: n for k, n, _ in C.BIG_COLUMNS}
    rows = [r for _, rs in C.BIG_GROUPS for r in rs]
    for r in rows:
        for key, ms in members.items():
            cells = [(m, C.big_cell(r, m, n_of[m])) for m in ms]
            values = [(m, c) for m, c in cells if c is not None and c != ("---", "")]
            got, src = C.condensed_cell(r, key), C.condensed_source(r, key)
            if values:
                assert (src, got) == values[0], (r, key)
            elif any(c is not None for _, c in cells):
                assert got == ("---", "") and src is None, (r, key)
            else:
                assert got is None and src is None, (r, key)
    assert C.condensed_source(r"$\varphi$", "E1-E7") == "E4"
    assert C.condensed_source(r"$\sqrt3$", "E1-E7") == "E6"                 # born at E6, its own clock (each storey alone)


def test_the_condensed_sheet_heads_its_columns_with_the_series() -> None:
    """Above the rows, the series: det and signature (the form), the roots, the clocks (the Coxeter element), from
    SERIES; a merged column shows its first and its last storey, a view none."""
    assert [f for f, _ in C.CONDENSED_SERIES] == ["form", "roots", "Coxeter"]
    assert C.condensed_series("E1-E7") == (1, 7) and C.condensed_series("E8") == (8,)
    assert C.condensed_series("E0") == (0,) and C.condensed_series("E12") == (12,)
    assert all(C.condensed_series(v) == () for v in C.VIEWS)


def test_the_star_table_is_five_rows_by_four_columns_of_the_concept_sheet() -> None:
    """Sheet 2, the four columns: energy, momentum, mass, velocity and inertia against the holon, the modem's
    projection, Einstein and Newton. The star holds no cell of its own: every cell is a cell of the concept sheet
    (ROWS), the inertia row the ones that point at the inertia test; open where the concept sheet has none."""
    assert list(C.STAR) == ["energy", "momentum", "mass", "velocity", "inertia"]
    assert [k for k, _ in C.STAR_COLUMNS] == ["holon", "projection", "einstein", "newton"]
    every = [c for r in C.ROWS.values() for c in r.values() if c is not None]
    for q, row in C.STAR.items():
        assert list(row) == [k for k, _ in C.STAR_COLUMNS], q
        for k, cell in row.items():
            assert cell is None or cell in every, (q, k)
            if q != "inertia":
                assert cell == C.ROWS[q][k], (q, k)
    inertia = [c for c in C.STAR["inertia"].values() if c is not None]
    assert inertia and all(c[1].endswith("test_inertia_a_push_changes_the_lighter_ones_velocity_more") for c in inertia)


def test_the_condensed_sheets_are_two_a3_pages() -> None:
    """render_condensed: an A3 landscape document of two pages, sheet 1 condensed fitted to one page, then the star
    table; no source printed (the cells point at their tests in the code, as on the big sheet)."""
    tex = C.render_condensed()
    assert r"a3paper,landscape" in tex and tex.count(r"\newpage") == 1
    assert r"\src" not in tex and "test:" not in tex and "fn:" not in tex
    assert tex.index("subjects by storeys") < tex.index("the four columns")
    for q in C.STAR:
        assert q in tex


# ---- rule 10 on the sheets: no sheet types a number (15 Dec, the sheets' numbers plan, step 1) ----------------------
# A number on a sheet is the output of a tested law: the cell names the function (\fn{module.name(args):form}) and
# the renderer calls it when the sheet is built. The census (tools/numwatch.py sheets) renders the sheets and runs the
# tests they cite (minutes); this guard is its fast static path: every string of the sheet modules (not docstrings)
# and every LaTeX cell of sheets/cells/*.tsv, with the pointers taken out, is cut into numbers by the census's own
# tokenizer; a number that stands as a value (not inside a formula) beyond test_numbers' allow-list is typed. Numbers
# typed as code (int and float literals) are test_numbers' ratchet. The count per source may only fall.

ROOT = HERE.resolve().parents[3]
SHEET_MODULES = ("observer/sheets/cheatsheet.py", "observer/sheets/machine_sheet.py", "observer/sheets/views_sheet.py", "observer/sheets/rotation_sheet.py")
SHEET_BASELINE = HERE / "sheet_numbers_baseline.json"
_NUMWATCH: list = []


def _numwatch():
    """tools/numwatch.py, loaded once: its tokenizer and allow-list are the census's"""
    if not _NUMWATCH:
        import importlib.util
        spec = importlib.util.spec_from_file_location("numwatch", str(ROOT / "tools" / "numwatch.py"))
        assert spec is not None and spec.loader is not None
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        _NUMWATCH.append(mod)
    return _NUMWATCH[0]


def typed_in(tex: str) -> list[str]:
    """the numbers a piece of sheet LaTeX types: values beyond the allow-list, with the pointers taken out"""
    nw = _numwatch()
    bare = C.FN_POINTER.sub(" ", tex)
    return [t["text"] for t in nw.tokens(bare) if t["role"] == "value" and not nw.allowed(t["value"])]


def typed_on_sheets() -> dict[str, list[tuple[int, str, str]]]:
    """source -> [(line, number, row)]: every number typed in a sheet module's strings or a delivered cell"""
    import ast
    out: dict[str, list[tuple[int, str, str]]] = {}
    for name in SHEET_MODULES:
        tree = ast.parse((HERE.parent / name).read_text(encoding="utf-8"))
        docs = {id(b[0].value) for n in ast.walk(tree) for b in [getattr(n, "body", None)]
                if isinstance(b, list) and b and isinstance(b[0], ast.Expr) and isinstance(b[0].value, ast.Constant)}
        hits: list[tuple[int, str, str]] = []

        def visit(node: ast.AST, row: str) -> None:
            if isinstance(node, ast.Dict):
                for k, v in zip(node.keys, node.values):
                    if k is not None:
                        visit(k, row)
                    visit(v, k.value if isinstance(k, ast.Constant) and isinstance(k.value, str) else row)
                return
            if isinstance(node, ast.Constant) and isinstance(node.value, str) and id(node) not in docs:
                hits.extend((node.lineno, t, row) for t in typed_in(node.value))
            for child in ast.iter_child_nodes(node):
                visit(child, row)

        visit(tree, "")
        out[name] = hits
    for f in sorted((ROOT / "sheets" / "cells").glob("*.tsv")):
        hits = []
        for k, line in enumerate(f.read_text(encoding="utf-8").splitlines(), 1):
            parts = line.split("\t")
            if len(parts) >= 4 and not line.startswith(("#", "row\t")):
                hits.extend((k, t, f"{parts[0]} @ {parts[1]}") for t in typed_in(parts[2]))
        out[f"cells/{f.name}"] = hits
    return out


def _sheet_baseline() -> dict[str, int]:
    import json
    return json.loads(SHEET_BASELINE.read_text(encoding="utf-8"))["sources"] if SHEET_BASELINE.exists() else {}


def lower_sheet_baseline() -> int:
    """Write the lower counts; refuse to raise any. With no baseline yet, write the first one."""
    import json
    now = {k: len(v) for k, v in typed_on_sheets().items()}
    base = _sheet_baseline()
    grew = sorted(k for k, n in now.items() if n > base.get(k, 0))
    if base and grew:
        print("refused: the baseline only falls; these grew:", ", ".join(grew))
        return 1
    body = {"rule": "firm rule 10 on the sheets: numbers typed in a sheet's strings or cells, per source; may only fall "
                    "(tests/observer/sheets/test_cheatsheet.py::test_no_sheet_types_a_number)",
            "total": sum(now.values()), "sources": dict(sorted(now.items()))}
    SHEET_BASELINE.write_text(json.dumps(body, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"sheet numbers baseline: {sum(base.values()) if base else '-'} -> {sum(now.values())}")
    return 0


def test_a_pointer_in_a_cell_is_filled_from_its_function() -> None:
    """A cell's pointer \\fn{module.name(args):form} is the package's output, written when the sheet is built: a whole
    number in braces, a fraction as \\frac (or \\tfrac), a float by its format, a list joined by commas; a constant of
    the package (no call) the same. Every pointer of every cell resolves, and no rendered sheet keeps one."""
    from physics.math import counts
    from physics.math.e8 import series as S
    assert C.fill(r"$|W|=\fn{math.e8.series.group_order(4)}$") == rf"$|W|={{{S.group_order(4)}}}$"
    assert C.fill(r"$\beth=\fn{math.counts.YEAR}$") == rf"$\beth={{{counts.YEAR}}}$"
    assert C.fill(r"$\lambda=\fn{math.e8.series.stretch_exact(16):.5f}$") == rf"$\lambda={{{S.stretch_exact(16):.5f}}}$"
    assert C.number_tex(Fraction(-1, 4)) == r"-\frac{1}{4}" and C.number_tex(Fraction(1, 4), "tfrac") == r"\tfrac{1}{4}"
    assert C.number_tex([Fraction(1, 5), 1]) == r"\frac{1}{5},{1}"
    assert "no pointer here" == C.fill("no pointer here")
    # an argument may name a constant of the package; the forms inv (1/v), pow2 (2^-k), sqrt (k sqrt r of an integer
    # square), math (each value in its own formula, joined by commas, for a pointer that stands in text)
    from physics.modem.modulation import tick_laws
    from physics.observer.matter.thermo.modem_information import HINGE_U
    a = tick_laws.fine_structure(HINGE_U)
    assert C.fill(r"$1/\alpha=\fn{modem.modulation.tick_laws.fine_structure(observer.matter.thermo.modem_information.HINGE_U):inv}$") == \
        rf"$1/\alpha={{{1 / a}}}$"
    assert C.number_tex(Fraction(1, 2 ** 127), "pow2") == "2^{-127}" and C.number_tex(200, "sqrt") == r"{10}\sqrt{2}"
    assert C.number_tex(36, "sqrt") == "{6}" and C.number_tex([2, 3], "math") == "${2}$, ${3}$"
    for _, tex, _ in _all_cells():
        assert r"\fn{" not in C.fill(tex), tex
    for render in (C.render, C.render_big, C.render_condensed):
        assert r"\fn{" not in render()


def test_no_sheet_types_a_number() -> None:
    """Rule 10 on the sheets (the ratchet): no source of a sheet gains a typed number, a new source has none, and a
    fall is written into the baseline (python -m physics.tests.observer.sheets.test_cheatsheet --lower). The pointer form is read as
    a pointer, not a number: '$|W|=120$' types 120, '$|W|=\\fn{math.e8.series.group_order(4)}$' types nothing, and a number
    inside a formula ('$15b_2$') is the formula's."""
    assert typed_in(r"$|W|=120$") == ["120"] and typed_in(r"$|W|=\fn{math.e8.series.group_order(4)}$") == []
    assert typed_in(r"$E=b_1+15b_2$") == [] and typed_in(r"$\frac{19}{30}$") == [r"\frac{19}{30}"]
    now = typed_on_sheets()
    base = _sheet_baseline()
    grew = {k: v for k, v in now.items() if len(v) > base.get(k, 0)}
    assert not grew, "numbers typed on a sheet (make each the output of its function, \\fn{...}):\n" + "\n".join(
        f"  {k}: {len(v)} > {base.get(k, 0)}: " + "; ".join(f"{ln} [{row[:40]}] {t}" for ln, t, row in v)
        for k, v in grew.items())
    fell = {k: (n, len(now.get(k, ()))) for k, n in base.items() if len(now.get(k, ())) < n}
    assert not fell, f"fewer typed numbers than the baseline (good): lower it with " \
                     f"'python -m physics.tests.observer.sheets.test_cheatsheet --lower': {fell}"


def main() -> int:
    if "--lower" in sys.argv[1:]:
        return lower_sheet_baseline()
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
