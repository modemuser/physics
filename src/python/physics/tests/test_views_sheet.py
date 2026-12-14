"""The views sheet: the cube of physics unwrapped onto one page, every axis in the modem's u (run 2560)."""
from __future__ import annotations

import math
import re
import shutil
import subprocess
import tempfile
from fractions import Fraction
from pathlib import Path

from physics import cube
from physics import unskew
from physics import views_sheet as V
from physics.modem import projection
from physics.spacetime import kinematics as K


def test_u_is_the_modems_projection_and_sends_zero_one_infinity_to_minus_one_nought_one() -> None:
    """u = (x - 1)/(x + 1) = tanh(phi), x = e^(2 phi): the points 0, 1, oo at -1, 0, +1, as kinematics.u_of_x; a finite
    x comes back from the modem's phi = artanh u as e^(2 phi)."""
    assert [V.u_of_x(x) for x in (0, 1, math.inf)] == [-1, 0, 1]
    assert [V.u_of_x(x) for x in (0, 1, math.inf)] == [int(K.u_of_x(x)) for x in (0, 1, K.sp.oo)]
    for x in (Fraction(1, 3), Fraction(2), Fraction(7, 5)):
        assert math.isclose(math.exp(2 * projection.phi_of_u(float(V.u_of_x(x)))), float(x))


def test_eighty_one_corners_and_the_centre_is_the_machine_with_every_constant_one() -> None:
    cs = V.corners()
    assert len(cs) == 81 and len({c.u for c in cs}) == 81
    centre = V.corner_at((0, 0, 0, 0))
    assert centre.x == (1, 1, 1, 1) and centre.machine
    assert [c for c in cs if c.machine] == [centre]


def test_the_mirror_x_to_one_over_x_is_u_to_minus_u() -> None:
    """x -> 1/x is u -> -u for every x (0 and oo exchanged); the 81 corners are closed under it; on the c axis it carries
    each kinematical algebra to its dual (Carroll <-> Galilei, Poincare fixed)."""
    for x in (0, Fraction(1, 5), 1, Fraction(9, 2), math.inf):
        inv = math.inf if x == 0 else 0 if x == math.inf else 1 / x
        assert V.u_of_x(inv) == -V.u_of_x(x)
    us = {c.u for c in V.corners()}
    assert {tuple(-a for a in u) for u in us} == us
    axis = V.c_axis_names()
    assert all(axis[-u] == K.DUALITY[axis[u]] for u in (-1, 0, 1))


def test_every_corner_law_is_placed_once_at_its_cube_corner() -> None:
    """On hbar, G, k_B a law carried stands at x = 1 (u = 0), one not carried at x = 0 (u = -1): cube.corner. On c the
    law stands at c = 1 when its form carries c, at c -> oo (Galilei) when it does not."""
    placed = [law for c in V.corners() for law in c.laws]
    corner_laws = [n for n in cube.LAWS if cube.is_corner_law(n)]
    assert sorted(placed) == sorted(corner_laws)
    for c in V.corners():
        for law in c.laws:
            assert c.u[1:] == tuple(s - 1 for s in cube.corner(law)), law
            assert c.u[0] == (1 if law in V.NO_C else 0), law
    assert V.NO_C <= set(cube.LAWS)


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
                   "Hawking lifetime": (0, q(-1, 2), 0, -1), "thermal wavelength": (1, 0, -1, q(-1, 2))}
    for n in cube.LAWS:
        if cube.is_corner_law(n):
            assert V.law_u(n)[1:] == tuple(s - 1 for s in cube.corner(n))


def test_newton_einstein_schroedinger_boltzmann_against_the_big_sheets_view_columns() -> None:
    """Newton and Einstein stand where unskew.column_place puts the Newtonian and the relativistic columns. Schroedinger
    and the Boltzmann factor differ on c alone: their forms carry no c, so they stand at Galilei (u_c = +1), while
    column_place puts the quantum and the statistical columns at c = 1. Dirac stands at the quantum column; the
    statistical column's corner (c = 1, k_B) holds no law of cube.LAWS."""
    def col(key: str) -> tuple:
        p = unskew.column_place(key).corner
        return tuple(V.u_of_x(p[a]) for a in V.AXES)
    assert V.law_u("Newton") == col("newton")
    assert V.law_u("Einstein") == col("einstein")
    assert V.law_u("Dirac") == col("quantum")
    for law, key in (("Schroedinger", "quantum"), ("Boltzmann factor", "statistical")):
        mine, theirs = V.law_u(law), col(key)
        assert [i for i in range(4) if mine[i] != theirs[i]] == [0] and (mine[0], theirs[0]) == (1, 0), law
    assert V.corner_at(col("statistical")).laws == ()


def test_named_theories_stand_where_their_laws_or_algebras_put_them() -> None:
    """Every name is put by laws of cube.LAWS (all at one corner) or by a kinematical algebra on the c axis."""
    places = V.theory_places()
    assert places["Newton's gravity"] == (1, -1, 0, -1)
    assert places["general relativity"] == (0, -1, 0, -1)
    assert places["special relativity"] == (0, -1, -1, -1)
    assert places["Galilei mechanics"] == (1, -1, -1, -1)
    assert places["Carroll"] == (-1, -1, -1, -1)
    assert places["quantum mechanics"] == (1, 0, -1, -1)
    assert places["Dirac"] == (0, 0, -1, -1)
    assert places["statistical mechanics"] == (1, -1, -1, 0)
    assert places["black-hole thermodynamics"] == (0, 0, 0, 0)          # Hawking at the machine
    for name, (kind, what) in V.THEORIES.items():
        assert kind in ("laws", "algebra")
        if kind == "laws":
            assert all(V.law_u(law) == places[name] for law in what), name
        else:
            assert what in K.ELEVEN
    for c in V.corners():
        assert set(c.names) == {n for n, p in places.items() if p == c.u}


def test_the_outer_pair_is_c_and_hbar() -> None:
    """The outer 3x3 is the pair whose blocks hold the most named theories at their inner origin (the other two
    constants at 0): c and hbar, with Galilei, special relativity, quantum mechanics, Dirac and quantum
    electrodynamics, and Carroll, each at the foot of its block."""
    scores = V.outer_pair_scores()
    assert max(scores, key=scores.get) == V.OUTER == ("c", "hbar")
    assert scores[("c", "hbar")] == 6 and sorted(scores.values())[-2] == 5


def test_the_render_compiles_to_one_page() -> None:
    tex = V.render()
    assert r"the machine: $c = \hbar = G = k_B = 1$" in tex
    if shutil.which("tectonic") is None:
        print("  tectonic not found: compile skipped")
        return
    with tempfile.TemporaryDirectory() as d:
        Path(d, "views.tex").write_text(tex)
        subprocess.run(["tectonic", "-X", "compile", "views.tex"], cwd=d, check=True, capture_output=True)
        assert Path(d, "views.pdf").stat().st_size > 0
        if shutil.which("pdfinfo"):
            info = subprocess.run(["pdfinfo", "views.pdf"], cwd=d, check=True, capture_output=True, text=True).stdout
            assert re.search(r"^Pages:\s+1$", info, re.M), info


def main() -> int:
    for name, fn in list(globals().items()):
        if name.startswith("test_") and callable(fn):
            fn()
            print("ok", name, flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
