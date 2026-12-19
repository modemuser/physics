"""The three sides (16 Dec): the machine, the modem and the observer, with a strict separation.

The machine is E8: it runs on the algebra alone and names nothing. The modem is E9: it translates. The observer stands
at E10 to E12 (spacetime at E12) and names what it sees; between them stands the dictionary (physics.observer.dictionary). The table
(physics.observer.sheets.cheatsheet.THREE_SIDES, the sheet "the three sides"; the book's section of the same name) puts the three side
by side in five groups: what the storey is, how the tick moves, numbers and counting, how it is arranged, what lives
there and how it reads. Every cell points at the test that holds it:
    T  a test holds it (most are tests of earlier runs: the cell points at them, they are not repeated here);
    P  a published result, reached (the source named in cheatsheet.THREE_SIDES_PUBLISHED);
    R  a reading not yet tested: its pointer is an expected failure that states the target.
This module holds the tests no earlier run wrote (the T cells that had none, and the R cells' targets), and the guards
that keep the sheet and the papers' tables in step with them.
"""
from __future__ import annotations

import ast
import pathlib
import re
from fractions import Fraction

import sympy as sp

from physics.observer.sheets import cheatsheet as C
from physics.tests.targets import expected_failure, run_module

HERE = pathlib.Path(__file__).resolve().parent
PAPER = HERE.parents[3] / "paper"
GROUPS = ["what the storey is", "how the tick moves", "numbers and counting", "how it is arranged",
          "what lives there and how it reads"]


# ------------------------------------------------------------------------------------------------- the table
def test_the_table_has_three_sides_in_five_groups() -> None:
    """Three columns, machine | modem | observer; the rows in five groups in this order (the owner's order of 16 Dec:
    what the storey is, how the tick moves, numbers and counting, how it is arranged, what lives there and how it
    reads), each row once, every row with a cell at every side."""
    assert [c[0] for c in C.THREE_SIDES_COLUMNS] == ["machine", "modem", "observer"]
    assert [g for g, _ in C.THREE_SIDES_GROUPS] == GROUPS
    flat = [r for _, rows in C.THREE_SIDES_GROUPS for r in rows]
    assert flat == list(C.THREE_SIDES) and len(set(flat)) == len(flat)
    g = dict(C.THREE_SIDES_GROUPS)
    assert g["what the storey is"][:3] == ("storey", "determinant", "form")
    assert g["how the tick moves"][0] == "tick" and g["what lives there and how it reads"][0] == "lives there"
    for row, cells in C.THREE_SIDES.items():
        assert set(cells) == {"machine", "modem", "observer"} and all(cells.values()), row


def _defs(path: pathlib.Path) -> dict[str, ast.FunctionDef]:
    return {n.name: n for n in ast.walk(ast.parse(path.read_text())) if isinstance(n, ast.FunctionDef)}


def test_every_cell_points_at_the_test_that_holds_it() -> None:
    """Every cell names a test of the suite (or a function of the package); a cell read as R points at an expected
    failure (which states its target), a cell read as T or P at a test that is not one; P cells name their source; a
    cell that cannot be (n/a) points at the test that says why."""
    for row, cells in C.THREE_SIDES.items():
        for side, (tex, src) in cells.items():
            assert src.startswith((C.T, C.F)), (row, side, src)
            st = C.three_sides_standing(row, side)
            if src.startswith(C.F):
                mod, name = src[len(C.F):].rsplit(".", 1)
                import importlib
                assert hasattr(importlib.import_module("physics." + mod), name), src
                assert st == "T", (row, side)
                continue
            path, fn = src[len(C.T):].split("::")
            node = _defs(HERE / path).get(fn)
            assert node is not None, (row, side, src)
            xfail = any("expected_failure" in ast.unparse(d) for d in node.decorator_list)
            assert (st == "R") == xfail, (row, side, st)
            if (row, side) in C.THREE_SIDES_PUBLISHED:
                assert st == "P" and C.THREE_SIDES_PUBLISHED[row, side], (row, side)
            if tex == C.NA:
                assert st == "T", (row, side)


def test_the_readings_not_yet_tested_are_the_targets_of_this_table() -> None:
    """The R cells, each an expected failure stating its target: the hyperbolic algebra's root multiplicities, the
    stack's growth as the arrow, the observer's continuum (the full Lorentz group), its measure (hyperbolic volume),
    the machine and the modem naming nothing, the fluids' closure, and the modem reading no measured table."""
    r = {(row, side) for row in C.THREE_SIDES for side in C.THREE_SIDES[row] if C.three_sides_standing(row, side) == "R"}
    assert r >= {("algebra", "observer"), ("arrow", "modem"), ("discrete or continuous", "observer"),
                 ("measure", "observer"), ("names", "machine"), ("names", "modem"), ("laws", "observer"),
                 ("data", "modem")}, sorted(r)


def _table_rows(tex: str) -> list[str]:
    """the row labels of the three-sides table in a paper: the first cell of each line between the markers"""
    m = re.search(r"%\s*three sides table\s*\n(.*?)%\s*end of the three sides table", tex, re.S)
    assert m, "no three sides table"
    rows = []
    for line in m.group(1).split("\n"):
        line = line.strip()
        if "&" in line and not line.startswith(("%", r"\multicolumn", r"\textbf", r"\toprule")):
            rows.append(line.split("&")[0].strip())
    return rows


def _paper(*names: str) -> str:
    return "\n".join((PAPER / n).read_text() for n in names if (PAPER / n).exists())


def test_the_book_and_the_article_carry_the_whole_table_in_its_order() -> None:
    """The book's section "The three sides" and the article carry the table whole: its rows, in the sheet's order,
    each row's label as the sheet's."""
    want = list(C.THREE_SIDES)
    for name in ("book/three-sides.tex", "article/1-e8-to-spacetime.tex"):
        assert _table_rows(_paper(name)) == want, name


def test_the_letter_and_the_note_carry_each_groups_first_rows() -> None:
    """The letter and the note carry the table condensed: the first row of each group, in order, and nothing out of
    order (a row they carry is a row of the sheet)."""
    first = [rows[0] for _, rows in C.THREE_SIDES_GROUPS]
    order = list(C.THREE_SIDES)
    for name in ("letter/1-e8-to-spacetime.tex", "note.tex"):
        rows = _table_rows(_paper(name))
        assert all(r in rows for r in first), (name, rows)
        assert rows == sorted(rows, key=order.index), name


# ---------------------------------------------------------------------------------- A. what the storey is
def test_the_three_sides_are_e8_e9_and_e10_to_e12() -> None:
    """The machine is E8 (the holon: positive definite, the machine's side of physics.sides), the modem E9 (the stack:
    degenerate, the modem's side), the observer E10 to E12 (Lorentzian), with spacetime at E12."""
    from physics.observer import dictionary
    from physics import sides
    from physics.math.e8 import series as S
    assert S.kind_of_form(8) == "positive" and S.kind_of_form(9) == "degenerate"
    assert all(S.kind_of_form(n) == "Lorentzian" for n in (10, 11, 12))
    assert dictionary.STOREYS[8] == "the holon" and "modem" in dictionary.STOREYS[9] and dictionary.STOREYS[12] == "space-time"
    assert [sides.side(m) for m in ("physics.machine", "physics.modem", "physics.observer")] == [
        "machine", "modem", "observer"]


def test_the_form_makes_a_sphere_a_flat_space_and_a_hyperbolic_space() -> None:
    """The geometry each form carries (Coxeter 1934; Kac 1990, ch. 5): E8's positive form puts its roots on one sphere
    (all of norm 2, finitely many); E9's form has the null root delta in its radical and is positive on the rest, so
    its level sets are flat Euclidean spaces (the affine space E9's group acts on); from E10 the form is (n - 1, 1), and
    the vectors of norm -1 make the hyperboloid model of hyperbolic space (a vector of negative norm exists)."""
    from physics.math import e8
    from physics.math.e8 import en, series as S
    assert {S.norm(8, tuple(r)) for r in e8.ROOTS} == {2}
    C9 = sp.Matrix(en.cartan(9))
    assert C9 * sp.Matrix(S.delta(9)) == sp.zeros(9, 1) and S.inertia(9) == (8, 0, 1)
    assert sp.Matrix(en.cartan(8)).is_positive_definite
    for n in (10, 11, 12):
        assert S.inertia(n) == (n - 1, 1, 0)
        v = tuple(2 * x for x in S.delta(n))
        v = tuple(x + (1 if i == 9 else 0) for i, x in enumerate(v))
        assert S.norm(n, v) < 0


def _reflection(Cm: sp.Matrix, b: sp.Matrix) -> sp.Matrix:
    """the reflection in a real root b (simple-root coordinates, norm 2): v -> v - <v, b> b"""
    return sp.eye(Cm.rows) - b * (b.T * Cm)


def test_the_symmetry_group_is_finite_then_affine() -> None:
    """E8's Weyl group is finite, of order 696729600 (Coxeter 1934); from E9 it is infinite. At E9 it is the affine
    group W(E8) x| Q(E8) (Kac 1990, Prop. 6.5): for every root alpha of E8 the product of the reflections in
    delta - alpha and in alpha is the translation t_alpha, v -> v - <v, alpha> delta, along the null root, and the
    translations add as the roots do, t_alpha t_beta = t_(alpha + beta): E8's lattice of translations."""
    from physics.math import e8
    from physics.math.e8 import en, series as S
    assert S.group_order(8) == 696729600 and S.group_order(9) is None
    Cm = sp.Matrix(en.cartan(9))
    d = sp.Matrix(S.delta(9))
    roots = [sp.Matrix(list(r) + [0]) for r in e8.ROOTS]

    def t(a: sp.Matrix) -> sp.Matrix:
        return _reflection(Cm, d - a) * _reflection(Cm, a)

    for a in roots:
        assert t(a) == sp.eye(9) - d * (a.T * Cm)
    for a, b in zip(roots, roots[1:]):
        assert t(a) * t(b) == sp.eye(9) - d * ((a + b).T * Cm)


def test_the_modems_tick_is_a_jordan_block_along_delta() -> None:
    """E9's Coxeter element, the tick (on E8 it is (x - 1)(x + 1) Phi_3 Phi_5, not E8's Coxeter element), is not
    diagonalisable: its polynomial (x - 1)^2 Phi_2 Phi_3 Phi_5 is also its
    minimal polynomial, a Jordan block of size 2 at the eigenvalue 1. A day of it, C^30, is the identity plus a
    nilpotent shear whose image is the null root: C^(30k) = 1 + k (C^30 - 1), every vector moved along delta, linearly
    in k. The machine's turn closes, the modem's grows by a straight line (polynomially), the observer's by a factor."""
    from physics.math.e8 import series as S
    x = sp.Symbol("x")
    Cx = S.coxeter_exact(9)
    p = sp.Poly((x + 1) * (x ** 2 + x + 1) * (x ** 4 + x ** 3 + x ** 2 + x + 1), x)

    def at(poly: sp.Poly) -> sp.Matrix:
        out = sp.zeros(9, 9)
        for (k,), c in poly.terms():
            out += c * Cx ** k
        return out

    one = sp.eye(9)
    pc = at(p)
    assert (Cx - one) * pc != sp.zeros(9, 9)
    assert (Cx - one) ** 2 * pc == sp.zeros(9, 9)
    from physics.math.counts import DAY as day                                                # the tick's order on E8
    N = Cx ** day - one
    assert N != sp.zeros(9, 9) and N * N == sp.zeros(9, 9)
    d = sp.Matrix(S.delta(9))
    assert all(sp.Matrix.hstack(N[:, j], d).rank() == 1 for j in range(9))            # every column a multiple of delta
    assert Cx ** (3 * day) == one + 3 * N


def test_the_modems_counts_lie_dense_on_one_line() -> None:
    """The modem reads two whole counts as one number on a line, u = (Q - E)/(Q + E) = omega - alpha in [-1, 1]: a day
    of B ticks gives B + 1 points, evenly spaced by 2/B, so the counts are discrete and their line is one; every
    fraction of (-1, 1) is reached by some counts, and the line's angle theta = arcsin u is not a fraction (light's
    pi/2): discrete counts on one continuous line."""
    from physics.math import alphabet
    from physics.modem import projection as P
    for B in (30, 120):
        us = sorted({P.from_counts(E, B - E).u for E in range(B + 1)})
        assert len(us) == B + 1 and {b - a for a, b in zip(us, us[1:])} == {Fraction(2, B)}
    for u in (Fraction(1, 3), Fraction(-5, 7), Fraction(18, 19)):
        a, w = alphabet.alpha_omega_from_u(u)
        B = (a.denominator * w.denominator)
        assert P.from_counts(int(a * B), int(w * B)).u == u
    assert P.theta_exact(Fraction(1)) == alphabet.turn_exact() / 4 and not (alphabet.turn_exact() / 4).is_rational


def test_at_the_modems_flat_place_light_runs_at_one() -> None:
    """Light's two halves, +-u2, are one orbit of the tick of period 2 (the tick sends each to the other): frequency
    1/2 a tick. At the modem's flat place alpha = omega = 1/2 the step is u = 0, the clock N = alpha/omega = 1, the
    ruler psi^2 = (2 omega)^2 = 1, so light's local speed N/psi^2 there is 1."""
    from physics.math import alphabet
    from physics.modem.screen import raster as E
    assert E.TICK_PERM[E.U2POS] == E.U2NEG and E.TICK_PERM[E.U2NEG] == E.U2POS
    half = Fraction(1, 2)
    u = alphabet.u_from_shares(half, half)
    assert u == 0 and alphabet.clock(u) == 1 and alphabet.ruler(u) == 1
    assert alphabet.clock(u) / alphabet.ruler(u) == 1


def test_the_machine_reads_no_projection() -> None:
    """The machine has no projection: no module on the machine's side (physics.sides) reads the modem's projection
    (physics.modem.projection), directly or through the modem's package."""
    from physics import sides
    bad = [m for m, p in sides.modules().items() if sides.side(m) == "machine"
           and any(r == "physics.modem.projection" or r == "physics.modem" for r in sides.reads(p))]
    assert not bad, bad


# ------------------------------------------------------------------------------ the targets not yet reached
@expected_failure("the package computes no root multiplicity of a hyperbolic algebra: physics.math.e8.series has the real "
                  "roots and Kac's fundamental set, not the multiplicities of E10's imaginary roots")
def test_target_e10s_root_multiplicities_at_level_one_are_the_partitions_in_eight_colours() -> None:
    """Kac, Moody and Wakimoto 1988 (Kac 1990, ch. 13): the imaginary roots of E10 at level one have multiplicity
    p_8(1 - alpha^2/2), the partitions in eight colours (the coefficients of 1/eta^8): 8 for norm 0, 44 for norm -2,
    192 for norm -4."""
    from physics.math.e8 import series as S
    mult = getattr(S, "root_multiplicity")
    d = S.delta(10)
    assert mult(10, d) == 8
    v = tuple(2 * x for x in d)
    v = tuple(x + (1 if i == 9 else 0) for i, x in enumerate(v))
    assert mult(10, v) == 44
    w = tuple(3 * x + (1 if i == 9 else 0) for i, x in enumerate(d))
    assert mult(10, w) == 192


@expected_failure("the package ties no arrow to the stack: the level n of a frame a + n delta is counted (the tick "
                  "shifts it, CRY-053), but nothing reads its growth as the observer's arrow (physics.modem.stack has no arrow)")
def test_target_the_stacks_growth_is_the_observers_arrow() -> None:
    """The modem's arrow (the owner's reading, 16 Dec): the stack only grows along delta, and its growth is the
    arrow the observer reads: the second law's count, which rises from the start both ways on the raster (CRY-NEW-515),
    is the level the stack has reached."""
    from physics.modem import stack
    arrow = getattr(stack, "arrow_of_levels")
    assert arrow(30) > arrow(0)


@expected_failure("the package counts no orbit in hyperbolic space: E10's chamber has finite volume (CRY-NEW-526), "
                  "but no function measures the observer's volume")
def test_target_the_observers_measure_is_hyperbolic_volume() -> None:
    """The observer's measure is the volume of hyperbolic space (n - 1 dimensions at E_n): a ball of radius r holds
    a volume growing as exp((n - 2) r), so the count of E10's chambers within r of one grows as exp(8 r)."""
    from physics.math.e8 import series as S
    count = getattr(S, "chambers_within")
    import math
    assert abs(math.log(count(10, 6.0) / count(10, 5.0)) - 8) < 0.5


def _reads_a_measured_table(side: str) -> list[str]:
    from physics import sides
    return sorted(m for m, p in sides.modules().items() if sides.side(m) == side
                  and any(r.startswith("physics.data") for r in sides.reads(p)))


@expected_failure(lambda: "the machine and the modem still read measured tables: "
                  + ", ".join(_reads_a_measured_table("machine") + _reads_a_measured_table("modem")))
def test_target_only_the_observer_reads_a_measured_table() -> None:
    """The strict separation for data: the machine's numbers are exact and the modem translates; only the observer
    compares with the measured tables (physics.data: CODATA, PDG, IAEA, NIST, Planck). No module on the machine's or
    the modem's side reads a data module."""
    assert not _reads_a_measured_table("machine") and not _reads_a_measured_table("modem")


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
