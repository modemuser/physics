"""The views sheet: Okun's cube of theories with heat, a tesseract of 16 corners, every axis in the modem's u (runs 2560,
2564)."""
from __future__ import annotations

import math
import re
import shutil
import subprocess
import tempfile
from fractions import Fraction
from itertools import product
from pathlib import Path

from physics.math import cube
from physics.observer.sheets import rotation_sheet
from physics.observer.sheets import unskew
from physics.observer.sheets import views_sheet as V
from physics.modem import projection
from physics.observer.spacetime import kinematics as K


def test_u_is_the_modems_projection_and_sends_zero_one_infinity_to_minus_one_nought_one() -> None:
    """u = (x - 1)/(x + 1) = tanh(phi), x = e^(2 phi): the points 0, 1, oo at -1, 0, +1, as kinematics.u_of_x; a finite
    x comes back from the modem's phi = artanh u as e^(2 phi)."""
    assert [V.u_of_x(x) for x in (0, 1, math.inf)] == [-1, 0, 1]
    assert [V.u_of_x(x) for x in (0, 1, math.inf)] == [int(K.u_of_x(x)) for x in (0, 1, K.sp.oo)]
    for x in (Fraction(1, 3), Fraction(2), Fraction(7, 5)):
        assert math.isclose(math.exp(2 * projection.phi_of_u(float(V.u_of_x(x)))), float(x))


def test_the_axes_are_one_over_c_hbar_g_k_b_and_the_one_over_c_axis_runs_galilei_poincare_carroll() -> None:
    """Every axis is a constant X that drops out at x = 0: 1/c (x = 1/c^2), hbar, G, k_B. On 1/c the kinematical
    algebras stand at Galilei (1/c = 0), Poincare (the unit), Carroll (c -> 0, the cut-away end)."""
    assert V.AXES == ("1/c", "hbar", "G", "k_B")
    assert V.OUTER == ("1/c", "hbar") and V.INNER == ("G", "k_B")
    assert V.c_axis_names() == {-1: "Galilei", 0: "Poincare", 1: "Carroll"}


def test_sixteen_corners_a_tesseract_the_machine_at_the_top_and_the_shape_of_the_rotation_corners() -> None:
    """{-1, 0}^4: 2^4 = 16 corners, the machine (every constant 1) one of them; shifted by 1/2 they are (+-1/2)^4, the
    16 corners of the rotation sheet's tesseract."""
    cs = V.corners()
    assert len(cs) == 16 and {c.u for c in cs} == set(product((-1, 0), repeat=4))
    centre = V.corner_at((0, 0, 0, 0))
    assert centre.x == (1, 1, 1, 1) and centre.machine
    assert [c for c in cs if c.machine] == [centre]
    half = {p.v for p in rotation_sheet.points() if p.kind in ("even", "odd")}
    assert {tuple(Fraction(a) + Fraction(1, 2) for a in c.u) for c in cs} == half


def test_the_mirror_is_one_line_and_the_cut_away_half_holds_no_law() -> None:
    """x -> 1/x is u -> -u; it carries the 16 corners onto {0, +1}^4, which meets the sheet only at the machine. No law
    of cube.LAWS has an entry u > 0, so cutting x -> oo away loses no law. On 1/c the mirror carries Galilei to Carroll
    (kinematics.DUALITY). The note says what the cut-away half is, from kinematics.LIMITS, and is one entry on the page."""
    for x in (0, Fraction(1, 5), 1, Fraction(9, 2), math.inf):
        inv = math.inf if x == 0 else 0 if x == math.inf else 1 / x
        assert V.u_of_x(inv) == -V.u_of_x(x)
    us = {c.u for c in V.corners()}
    assert us & {V.mirror(u) for u in us} == {(0, 0, 0, 0)}
    assert all(a <= 0 for n in cube.LAWS for a in V.law_u(n))
    axis = V.c_axis_names()
    assert all(axis[-u] == K.DUALITY[axis[u]] for u in (-1, 0, 1))
    cut = V.cut_away()
    assert set(cut) == set(V.AXES) and cut["1/c"].startswith("Carroll")
    assert cut["hbar"] == "open" and cut["k_B"] == "open" and cut["G"].startswith("ultra-local")
    note = V.mirror_note()
    assert "Carroll" in note and "ultra-local" in note and r"u\mapsto -u" in note
    assert V.render().count(note) == 1


def test_every_corner_law_is_placed_once_at_its_cube_corner() -> None:
    """On hbar, G, k_B a law carried stands at x = 1 (u = 0), one not carried at x = 0 (u = -1): cube.corner. On 1/c
    the law stands at 1/c = 1 when its form carries c, at 1/c = 0 (Galilei) when it does not."""
    placed = [law for c in V.corners() for law in c.laws]
    corner_laws = [n for n in cube.LAWS if cube.is_corner_law(n)]
    assert sorted(placed) == sorted(corner_laws)
    for c in V.corners():
        for law in c.laws:
            assert c.u[1:] == tuple(s - 1 for s in cube.corner(law)), law
            assert c.u[0] == (-1 if law in V.NO_C else 0), law
    assert V.NO_C <= set(cube.LAWS)


def test_every_law_has_its_textbook_form_and_the_form_carries_exactly_the_constants_of_its_place() -> None:
    """FORM_TEX writes each law of cube.LAWS as the textbook does; the constants that appear in it are c unless NO_C,
    and hbar, G, k_B as cube.LAWS's groups carry them."""
    assert set(V.FORM_TEX) == set(cube.LAWS)
    for n in cube.LAWS:
        carried = {a for a, u in zip(V.AXES, V.law_u(n)) if u != -1}
        assert V.constants_in(V.FORM_TEX[n]) == carried, (n, V.constants_in(V.FORM_TEX[n]), carried)


def test_every_in_between_law_is_placed_off_the_corners_on_one_edge() -> None:
    """u_i = |p_i| / max |p| - 1 (p primitive): on a corner law this is cube.corner, on the four in-between laws a point
    with one entry strictly between -1 and 0, on the edge between two corners that differ on that axis."""
    ib = V.in_between()
    assert {b.law for b in ib} == {n for n in cube.LAWS if not cube.is_corner_law(n)}
    corner_us = {c.u for c in V.corners()}
    for b in ib:
        off = [i for i, a in enumerate(b.u) if a not in (-1, 0, 1)]
        assert len(off) == 1 and b.u not in corner_us
        i = off[0]
        assert V.AXES[i] == b.axis and -1 < b.u[i] < 0
        assert b.ends[0] in corner_us and b.ends[1] in corner_us
    got = {b.law: b.u for b in ib}
    q = Fraction
    assert got == {"Stefan-Boltzmann": (0, q(-1, 4), -1, 0), "Hawking luminosity": (0, q(-1, 2), 0, -1),
                   "Hawking lifetime": (0, q(-1, 2), 0, -1), "thermal wavelength": (-1, 0, -1, q(-1, 2))}
    for n in cube.LAWS:
        if cube.is_corner_law(n):
            assert V.law_u(n)[1:] == tuple(s - 1 for s in cube.corner(n))
    # Stefan-Boltzmann runs up from relativistic statistical mechanics, the thermal wavelength up to quantum
    # statistical mechanics: both end on cells that the literature fills and cube.LAWS does not
    ends = {b.law: b.ends for b in ib}
    assert ends["Stefan-Boltzmann"][0] in V.LITERATURE and ends["thermal wavelength"][1] in V.LITERATURE


def test_every_cell_is_filled_by_laws_or_a_named_theory_and_the_empty_ones_by_the_literature() -> None:
    """Every one of the 16 cells carries a name: put by laws of cube.LAWS, by a kinematical algebra, or (where no law of
    cube.LAWS stands) by the literature. The literature names only cells without a law; Okun's eight names stand on
    the eight cells with k_B -> 0."""
    for c in V.corners():
        assert c.names or c.u in V.LITERATURE, c.u
    for u in V.LITERATURE:
        assert V.corner_at(u).laws == (), u
    algebra_only = {V.theory_places()[n] for n in ("Galilei mechanics", "special relativity")}
    assert {c.u for c in V.corners() if not c.laws} == set(V.LITERATURE) | algebra_only
    assert set(V.OKUN) == {c.u for c in V.corners() if c.u[3] == -1}
    assert sum(bool(c.laws) for c in V.corners()) == 10
    # the literature's law in a cell, and the law of a cell named by its algebra, carry exactly that cell's constants
    for u, lit in V.LITERATURE.items():
        assert V.constants_in(lit.form) == {a for a, v in zip(V.AXES, u) if v == 0}, lit.name
    for n, form in V.ALGEBRA_FORM.items():
        assert V.constants_in(form) == {a for a, v in zip(V.AXES, V.theory_places()[n]) if v == 0}, n


def test_newton_einstein_schroedinger_boltzmann_against_the_big_sheets_view_columns() -> None:
    """Newton and Einstein stand where unskew.column_place puts the Newtonian and the relativistic columns; Dirac at the
    quantum column. Schroedinger and the Boltzmann factor differ on 1/c alone: their forms carry no c, so they stand at
    1/c = 0, while column_place puts the quantum and the statistical columns at c = 1. The statistical column's cell
    (c = 1, k_B) is relativistic statistical mechanics, which holds no law of cube.LAWS. The page says so."""
    col = V.column_cells()
    assert set(col) == set(unskew.VIEW_LAWS)
    assert V.law_u("Newton") == col["newton"]
    assert V.law_u("Einstein") == col["einstein"]
    assert V.law_u("Dirac") == col["quantum"]
    for law, key in (("Schroedinger", "quantum"), ("Boltzmann factor", "statistical")):
        mine, theirs = V.law_u(law), col[key]
        assert [i for i in range(4) if mine[i] != theirs[i]] == [0] and (mine[0], theirs[0]) == (-1, 0), law
    assert V.corner_at(col["statistical"]).laws == () and col["statistical"] in V.LITERATURE
    assert "Schr" in V.columns_note() and V.render().count(V.columns_note()) == 1


def test_named_theories_stand_where_their_laws_or_algebras_put_them() -> None:
    """Every name is put by laws of cube.LAWS (all at one corner) or by a kinematical algebra on the 1/c axis."""
    places = V.theory_places()
    assert places["Newton's gravity"] == (-1, -1, 0, -1)
    assert places["general relativity"] == (0, -1, 0, -1)
    assert places["special relativity"] == (0, -1, -1, -1)
    assert places["Galilei mechanics"] == (-1, -1, -1, -1)
    assert places["quantum mechanics"] == (-1, 0, -1, -1)
    assert places["Dirac"] == (0, 0, -1, -1)
    assert places["statistical mechanics"] == (-1, -1, -1, 0)
    assert places["black-hole thermodynamics"] == (0, 0, 0, 0)          # Hawking at the machine
    for name, (kind, what) in V.THEORIES.items():
        assert kind in ("laws", "algebra")
        if kind == "laws":
            assert all(V.law_u(law) == places[name] for law in what), name
        else:
            assert what in K.ELEVEN
    for c in V.corners():
        assert set(c.names) == {n for n, p in places.items() if p == c.u}


def test_the_outer_pair_is_one_over_c_and_hbar() -> None:
    """The outer 2x2 is the pair whose blocks hold the most named theories at their inner origin (the other two
    constants at 0): 1/c and hbar, with Galilei, special relativity, quantum mechanics, Dirac and quantum
    electrodynamics, the four mechanics at the foot of their blocks."""
    scores = V.outer_pair_scores()
    assert max(scores, key=scores.get) == V.OUTER == ("1/c", "hbar")
    assert scores[("1/c", "hbar")] == 5 and sorted(scores.values())[-2] == 4


def test_the_render_compiles_to_one_page() -> str | None:
    """render() includes the machine statement and every law in FORM_TEX; compiles to one page when tectonic and
    pdfinfo are installed, else returns 'skip' (full PDF build lives in tools/views_sheet.py)."""
    tex = V.render()
    assert r"the machine: $c = \hbar = G = k_B = 1$" in tex
    for n in cube.LAWS:
        assert V.FORM_TEX[n] in tex, n
    if shutil.which("tectonic") is None:
        return "skip"
    with tempfile.TemporaryDirectory() as d:
        Path(d, "views.tex").write_text(tex)
        subprocess.run(["tectonic", "-X", "compile", "views.tex"], cwd=d, check=True, capture_output=True)
        assert Path(d, "views.pdf").stat().st_size > 0
        if not shutil.which("pdfinfo"):
            return "skip"
        info = subprocess.run(["pdfinfo", "views.pdf"], cwd=d, check=True, capture_output=True, text=True).stdout
        assert re.search(r"^Pages:\s+1$", info, re.M), info
    return None


def main() -> int:
    for name, fn in list(globals().items()):
        if name.startswith("test_") and callable(fn):
            mark = "skip" if fn() == "skip" else "ok"
            print(mark, name, flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
