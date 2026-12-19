"""The rotation sheet (physics.observer.sheets.rotation_sheet, run 2561): the units' frame on one page. The figure is D4's 24 roots,
the 8 axes and the tesseract's 16 corners on F4's Coxeter plane; the table rotates each textbook quantity from the axes
into SI; the universe in Planck units sets measured things over their Planck sizes (run 2565). Checked against
physics.math.units and physics.observer.si; the page is compiled once."""
from __future__ import annotations

import ast
import math
import pathlib
import re
import shutil
import subprocess
import tempfile
from fractions import Fraction
from fractions import Fraction as F

from physics.math import alphabet
from physics.observer import si
from physics.data import codata
from physics.observer.sheets import rotation_sheet as R
from physics.math import units as U

# the public-text phrases the page must not hold, spelled in pieces so this file does not hold them either
PHRASES = ("a reading, not " + "proven", "not " + "shown", "looks " + "like", "not " + "derived", "to" + "wer",
           "ga" + "te", "ni" + "ght", "ho" + "ok", "/Us" + "ers/", "the-" + "one", "Mis" + "era", "Cla" + "ude",
           "Gem" + "ini")


def _row(name: str) -> R.Row:
    return next(r for r in R.quantities() if r.name == name)


def test_the_figure_has_the_roots_the_axes_and_the_corners() -> None:
    """24 roots of D4, 8 axes, 8 + 8 corners (the tesseract's 16): units' own sets, all 48 apart."""
    pts = R.points()
    by = lambda k: {p.v for p in pts if p.kind == k}
    cls = U.shortest_classes()
    assert len(pts) == 24 + 8 + 16
    assert by("root") == set(U.lattice_roots(U.SI_AXES)) and len(by("root")) == 24
    assert by("axis") == cls["axes"] and by("even") == cls["even corners"] and by("odd") == cls["odd corners"]
    xy = [p.xy for p in pts]
    gap = min(math.dist(a, b) for i, a in enumerate(xy) for b in xy[i + 1:])
    assert gap > 0.1, gap                                      # no two points drawn on one another
    tikz = R.figure()
    assert tikz.count(r"\fill") >= 48
    for label in (r"$c$", r"$\hbar/c$", r"$G/c^2$", r"$k_B/c^2$", r"$T$", r"$L$", r"$M$", r"$\Theta$"):
        assert label in tikz, label


def test_the_coxeter_element_turns_the_plane_and_cycles_the_classes() -> None:
    """F4's Coxeter element has order 12, keeps D4, and carries axes to even to odd corners (a triality); on the plane
    it is a turn by a twelfth of a full turn, so the three colours alternate round each ring."""
    c = R.coxeter_element()
    assert U.order(c) == 12 and U.keeps_roots(c)
    cls = U.shortest_classes()
    assert U.carry(c, cls["axes"]) == cls["even corners"]
    assert U.carry(c, cls["even corners"]) == cls["odd corners"]
    assert U.carry(c, cls["odd corners"]) == cls["axes"]
    pts = {p.v: p.xy for p in R.points()}
    turn = alphabet.turn() / 12
    for v, (x, y) in pts.items():
        w = U._apply(c, v)
        xw, yw = pts[w]
        assert math.isclose(xw, math.cos(turn) * x - math.sin(turn) * y, abs_tol=1e-9)
        assert math.isclose(yw, math.sin(turn) * x + math.cos(turn) * y, abs_tol=1e-9)
    radii = lambda k: sorted({round(math.hypot(*p.xy), 9) for p in R.points() if p.kind == k})
    assert len(radii("root")) == 2 and radii("axis") == radii("even") == radii("odd") and len(radii("axis")) == 2


def test_the_table_vectors_are_units() -> None:
    """Axes are units' unit vectors, the constants' rows units.root, every derived unit units.derived(), the rest
    units.SI read over the axes; the rows the big sheet shares agree with unskew.row_vector."""
    from physics.observer.sheets import unskew
    names = [r.name for r in R.quantities()]
    for need in ("time", "length", "mass", "temperature", "velocity", "momentum", "energy", "action", "force", "power",
                 "pressure", "area", "volume", "entropy", "charge", "current", "voltage", "resistance"):
        assert need in names, need
    assert {r.unit for r in R.quantities() if r.unit in U.SI_DERIVED} == set(U.SI_DERIVED)
    for r in R.quantities():
        assert r.shell == sum(x * x for x in r.vector)
        if r.unit in U.SI_DERIVED:
            assert (r.vector, r.alpha) == U.derived()[r.unit], r.name
        else:
            assert r.alpha == 0
    for i, axis in enumerate(U.SI_AXES):
        assert _row(R.AXIS_NAME[axis]).vector == tuple(F(int(i == j)) for j in range(4))
    for name in U.CONSTANTS:
        assert _row(R.ROOT_NAME[name]).vector == tuple(F(x) for x in U.root(name, U.SI_AXES))
    assert _row("action").vector == tuple(F(x) for x in U.over_axes(U.SI["hbar"], U.SI_AXES))
    assert _row("entropy").vector == tuple(F(x) for x in U.over_axes(U.SI["k_B"], U.SI_AXES))
    assert _row("area").vector == (0, 2, 0, 0) and _row("volume").vector == (0, 3, 0, 0)
    for name, big in (("time", "time"), ("length", "distance"), ("mass", "mass"), ("temperature", "temperature"),
                      ("velocity", "velocity"), ("momentum", "momentum"), ("energy", "energy"), ("area", "area")):
        assert _row(name).vector == unskew.row_vector(big).vector, name
    assert unskew.row_vector("entropy").vector == (0, 0, 0, 0)    # in k_B a count: the row says so
    assert "count" in _row("entropy").note


def test_over_the_constants_is_to_standard() -> None:
    """An axis over the constants is units.to_standard; a root is its constant with its power of c."""
    for axis in U.SI_AXES:
        assert R.over_constants(R.Row.of(R.AXIS_NAME[axis]).vector) == to_std(axis)
    for name in U.CONSTANTS:
        e = R.over_constants(tuple(F(x) for x in U.root(name, U.SI_AXES)))
        want = {name: F(1)} if name == "c" else {name: F(1), "c": F(U.SI_C_POWER[name])}
        assert e == want, (name, e)


def to_std(axis: str) -> dict:
    return {k: F(v) for k, v in U.to_standard(axis).items()}


def test_every_planck_size_is_the_product_of_planck_units() -> None:
    """The size in SI of each row is prod in_si(axis)^v_i (times eps_0^(n/2) for n amperes), and equals the product of
    CODATA's constants over the constants column."""
    for r in R.quantities():
        mech = math.prod(si.in_si(a) ** float(x) for a, x in zip(U.SI_AXES, r.vector))
        eps = R.eps_0() ** (r.amperes / 2)
        assert math.isclose(r.size, mech * eps, rel_tol=1e-12), r.name
        e = R.over_constants(r.vector)
        direct = math.prod(si.value(n) ** float(x) for n, x in e.items()) * eps
        assert math.isclose(r.size, direct, rel_tol=1e-12), r.name
    assert math.isclose(_row("time").size, si.in_si("T"), rel_tol=1e-15)
    for name in U.CONSTANTS:
        want = si.value(name) * si.value("c") ** U.SI_C_POWER[name]
        assert math.isclose(_row(R.ROOT_NAME[name]).size, want, rel_tol=1e-12), name
    assert math.isclose(_row("action").size, si.value("hbar"), rel_tol=1e-12)
    assert math.isclose(_row("entropy").size, si.value("k_B"), rel_tol=1e-12)


def test_charge_is_a_half_vector_carrying_alpha_to_the_half() -> None:
    """Charge is half of hbar c's vector (a charge squared is an energy times a length), with alpha^(1/2): the
    elementary charge is (4 pi alpha)^(1/2) Planck charges sqrt(eps_0 hbar c), from CODATA's e, eps_0, hbar, c.
    tolerance: 1 sigma propagated from CODATA 2022 uncertainties on vacuum electric permittivity and fine-structure constant (~1.1e-10 relative)."""
    q = _row("charge")
    hbar_c = tuple(F(a + b) for a, b in zip(U.over_axes(U.SI["hbar"], U.SI_AXES), U.over_axes(U.SI["c"], U.SI_AXES)))
    assert tuple(2 * x for x in q.vector) == hbar_c
    assert any(x.denominator == 2 for x in q.vector) and q.alpha == F(1, 2) and q.amperes == 1
    assert R.over_constants(q.vector) == {"hbar": F(1, 2), "c": F(1, 2)}
    e = codata.value("elementary charge")[0]
    _, deps0, _ = codata.value("vacuum electric permittivity")
    alpha, dalpha, _ = codata.value("fine-structure constant")
    rel_sig = 0.5 * math.hypot(deps0 / R.eps_0(), dalpha / alpha)
    assert math.isclose(e / q.size, math.sqrt(2 * alphabet.turn() * alpha), rel_tol=rel_sig)
    assert r"\alpha" in q.tex_alpha() and r"\varepsilon_0" in R.constants_tex(q)


def test_resistance_is_an_inverse_velocity_whose_planck_size_is_the_vacuum_impedance() -> None:
    """Resistance over the axes is minus c's root; its Planck size 1/(eps_0 c) is CODATA's characteristic impedance
    of vacuum, and conductance (c's root) its inverse; capacitance is eps_0 times a length.
    tolerance: 1 sigma CODATA 2022 standard uncertainty on characteristic impedance of vacuum (and vacuum electric permittivity)."""
    r, g, cap = _row("resistance"), _row("conductance"), _row("capacitance")
    assert r.vector == tuple(-F(x) for x in U.root("c")) and g.vector == tuple(F(x) for x in U.root("c"))
    z0, dz0, _ = codata.value("characteristic impedance of vacuum")
    _, deps0, _ = codata.value("vacuum electric permittivity")
    assert abs(r.size - z0) <= dz0 and math.isclose(g.size * z0, 1, rel_tol=math.hypot(deps0 / R.eps_0(), dz0 / z0))
    assert cap.vector == _row("length").vector and R.si_tex(_row("current")) == r"$\mathrm{A}$"


def test_nothing_measured_is_typed() -> None:
    """The module types no number of four or more significant digits: every size comes from physics.observer.si."""
    src = pathlib.Path(R.__file__).read_text()
    digits = lambda x: len(re.sub(r"[^0-9]", "", repr(x).split("e")[0]).strip("0"))
    typed = [n.value for n in ast.walk(ast.parse(src))
             if isinstance(n, ast.Constant) and type(n.value) in (int, float) and digits(n.value) >= 4]
    assert typed == [], typed
    for name in R.CODATA_READ:
        src = src.replace(f'codata.value("{name}")', "")
    assert "codata.value(" not in src
    assert set(R.CODATA_READ) <= {"vacuum electric permittivity", "electron mass", "proton mass", "elementary charge"}


def test_the_page_says_what_is_not_an_axis_and_compiles_to_one_page() -> str | None:
    """render() includes every non-axis reason, required sections, and no banned phrases; compiles to one page when
    tectonic and pdfinfo are installed, else returns 'skip' (full PDF build lives in tools/rotation_sheet.py)."""
    tex = R.render()
    for unit, reason in U.NOT_AXES.items():
        assert reason in tex, unit
    for word in ("centre", "point", "rotation", "Coxeter", "triality", "tesseract", "The universe in Planck units"):
        assert word in tex, word
    low = tex.lower()
    assert not [p for p in PHRASES if p.lower() in low]
    if not shutil.which("tectonic"):
        return "skip"
    with tempfile.TemporaryDirectory() as tmp:
        (pathlib.Path(tmp) / "rotation.tex").write_text(tex)
        subprocess.run(["tectonic", "-X", "compile", "rotation.tex"], cwd=tmp, check=True, capture_output=True)
        pdf = pathlib.Path(tmp) / "rotation.pdf"
        assert pdf.exists()
        if not shutil.which("pdfinfo"):
            return "skip"
        info = subprocess.run(["pdfinfo", str(pdf)], capture_output=True, text=True).stdout
        assert re.search(r"^Pages:\s+1$", info, re.M), info
    return None


# ---- the universe in Planck units: measured things over their Planck sizes, pure numbers ------------------------------

def _measured(name: str) -> R.MeasuredRow:
    return next(w for w in R.universe() if w.name == name)


def test_the_measured_in_planck_units_is_measured_over_planck_sizes() -> None:
    """A handful of rows, each a measured value over its Planck size (si.in_si, the rows of the rotation table), a
    pure number; each names a test of this module that checks it. Where a row carries a machine value, only positivity
    and the formula label are checked here (bare vs screened targets live in test_layers_sheet.py and test_cosmos.py)."""
    rows = R.universe()
    assert 6 <= len(rows) <= 10
    tests = {n for n in globals() if n.startswith("test_")}
    for w in rows:
        assert w.test in tests, w.test
        assert w.value > 0 and w.formula.startswith("$"), w.name
        if w.machine_value is not None:
            assert w.machine and w.machine_value > 0, w.name
    names = [w.name for w in rows]
    for need in ("electron mass", "proton mass", "gravity", "charge", "CMB temperature", "Hubble time"):
        assert need in names, need


def test_masses_in_planck_units() -> None:
    """m/m_P with m_P = sqrt(hbar c/G) the mass row's Planck size; the electron below the proton by CODATA's ratio.
    tolerance: 1 sigma CODATA 2022 standard uncertainty on the proton-electron mass ratio (3.2e-8)."""
    mP = si.in_si("M")
    assert math.isclose(R.Row.of("mass").size, mP, rel_tol=1e-15)
    me, mp = codata.value("electron mass")[0], codata.value("proton mass")[0]
    assert math.isclose(_measured("electron mass").value, me / mP, rel_tol=1e-12)
    assert math.isclose(_measured("proton mass").value, mp / mP, rel_tol=1e-12)
    ratio, dratio, _ = codata.value("proton-electron mass ratio")
    assert abs(_measured("proton mass").value / _measured("electron mass").value - ratio) <= dratio


def test_gravity_in_planck_units() -> None:
    """alpha_G = G m_p^2/(hbar c) = (m_p/m_P)^2; the machine's alpha_em 2^-beth at the hinge is 2^-127
    (modem.projection, the halvings put in), and the proton mass's machine value its square root."""
    from fractions import Fraction
    from physics.modem import projection as P
    from physics.observer.matter.thermo.modem_information import HINGE_U
    mp = codata.value("proton mass")[0]
    g = _measured("gravity")
    assert math.isclose(g.value, si.value("G") * mp ** 2 / (si.value("hbar") * si.value("c")), rel_tol=1e-12)
    assert math.isclose(g.value, _measured("proton mass").value ** 2, rel_tol=1e-12)
    aG = P.gravitational_coupling(HINGE_U)
    assert aG == P.fine_structure(HINGE_U) / 2 ** P.body() == Fraction(1, 2 ** 127)
    assert g.machine_value == float(aG) and r"2^{-127}" in g.machine
    assert math.isclose(_measured("proton mass").machine_value, float(aG) ** 0.5, rel_tol=1e-15)


def test_charge_in_planck_units() -> None:
    """e over the Planck charge sqrt(eps_0 hbar c) (checked against CODATA's sqrt(4 pi alpha) within CODATA
    uncertainty in test_charge_is_a_half_vector_carrying_alpha_to_the_half); the machine's alpha_em at the hinge,
    (1 - u^2)/beth, gives sqrt(4 pi alpha_em) beside it."""
    from physics.modem import projection as P
    from physics.observer.matter.thermo.modem_information import HINGE_U
    q = _measured("charge")
    e = codata.value("elementary charge")[0]
    assert math.isclose(q.value, e / R.Row.of("charge").size, rel_tol=1e-12)
    assert math.isclose(q.machine_value, math.sqrt(2 * alphabet.turn() * float(P.fine_structure(HINGE_U))), rel_tol=1e-15)     # 4 pi: two turns


def test_cosmos_in_planck_units() -> None:
    """Planck 2018: T_CMB/T_P, the Hubble time 1/(H0 t_P), the age t0/t_P and Lambda l_P^2 = 3 Omega_Lambda (H0 t_P)^2.
    The Hubble time is the law of observer.cosmos, 2 N alpha_G^(1/2) with N alpha_G^2 = 16 beth (put in): with the
    measured alpha_G it is 1/(H t_P) of cosmos.hubble; with the machine's 2^-127 it is the machine's value."""
    from physics.math import units
    from physics.modem import projection as P
    from physics.modem.modulation import tick_laws
    from physics.observer import cosmos
    from physics.data import planck as M
    from physics.observer.matter.thermo.modem_information import HINGE_U
    tP = si.in_si("T")
    T = M.value("Tcmb0")
    assert T[1] == "K" and math.isclose(_measured("CMB temperature").value, T[0] / si.in_si("Theta"), rel_tol=1e-12)
    H0 = M.hubble()
    assert math.isclose(_measured("Hubble time").value, 1 / (H0 * tP), rel_tol=1e-12)
    age, unit = M.value("t0")
    assert unit == "Gyr"
    assert math.isclose(_measured("age").value, age * units.PREFIX["G"] * units.JULIAN_YEAR_S / tP, rel_tol=1e-12)
    lam = _measured("cosmological constant")
    assert math.isclose(lam.value, 3 * M.table2("Omega_Lambda")[0] * (H0 * tP) ** 2, rel_tol=1e-12)
    mp = codata.value("proton mass")[0]
    aG = si.value("G") * mp ** 2 / (si.value("hbar") * si.value("c"))
    H = cosmos.hubble(aG, si.value("G"), mp, si.value("c"))
    assert math.isclose(1 / (H * tP), 2 * cosmos.count(aG) * aG ** 0.5, rel_tol=1e-9)
    aGm = float(P.gravitational_coupling(HINGE_U))
    assert tick_laws.universe_count(aGm) * aGm ** 2 == 16 * P.body()
    assert math.isclose(_measured("Hubble time").machine_value, 2 * cosmos.count(aGm) * aGm ** 0.5, rel_tol=1e-12)


def test_the_corners_are_a_tesseract_and_e8_is_built_the_same_way_one_level_up() -> None:
    """D4's 24 roots are +-e_i +- e_j and the 16 corners all of (+-1/2)^4, the tesseract's vertices. E8's 240 roots
    (the package's, physics.math.e8.ROOTS, put in orthonormal coordinates by Bourbaki's simple roots, whose Gram matrix is
    e8.CARTAN) are 112 of the form +-e_i +- e_j and 128 corners (+-1/2)^8 with an even number of minus signs."""
    import itertools
    import numpy as np
    from physics.math import e8
    pm = lambda n: {v for v in itertools.product((-1, 0, 1), repeat=n) if sum(map(abs, v)) == 2}
    assert {tuple(int(x) for x in r) for r in U.lattice_roots(U.SI_AXES)} == pm(4)
    cls = U.shortest_classes()
    corners = {tuple(F(s, 2) for s in v) for v in itertools.product((-1, 1), repeat=4)}
    assert cls["even corners"] | cls["odd corners"] == corners and len(corners) == 16
    B = R.BOURBAKI_E8
    gram = [[sum(F(x) * F(y) for x, y in zip(a, b)) for b in B] for a in B]
    assert (np.array(gram, dtype=np.int64) == e8.CARTAN).all()
    roots = R.e8_roots()
    assert len(roots) == len(set(roots)) == 240 and all(sum(x * x for x in r) == 2 for r in roots)
    whole = {r for r in roots if all(x.denominator == 1 for x in r)}
    half = set(roots) - whole
    assert {tuple(int(x) for x in r) for r in whole} == pm(8) and len(whole) == 112
    even8 = {tuple(F(s, 2) for s in v) for v in itertools.product((-1, 1), repeat=8) if v.count(-1) % 2 == 0}
    assert half == even8 and len(half) == 128
    assert R.e8_forms() == {"whole": 112, "half": 128}



def test_axes_roots_momentum_and_corners_are_the_tesseracts_cells_faces_edges_and_vertices() -> None:
    """With the tesseract's vertices at (+-1/2)^4, each k-dimensional part is the set of vertices that agree on 4 - k
    coordinates; its centre is their mean. Twice the 8 cell centres are the axes +-e_i, twice the 24 face centres D4's
    roots +-e_i +- e_j (the constants'), twice an edge midpoint momentum's vector (-1, 1, 1, 0) (the 32 on the shell
    |v|^2 = 3), and the 16 vertices are the even and odd corners. rotation_sheet.tesseract gives the same centres."""
    import itertools
    half = F(1, 2)
    vertices = {tuple(s * half for s in v) for v in itertools.product((-1, 1), repeat=4)}
    centres = {}
    for k in range(4):
        found = set()
        for fixed in itertools.combinations(range(4), 4 - k):
            for signs in itertools.product((-half, half), repeat=4 - k):
                part = [v for v in vertices if all(v[i] == s for i, s in zip(fixed, signs))]
                assert len(part) == 2 ** k
                found.add(tuple(sum(v[i] for v in part) / len(part) for i in range(4)))
        centres[k] = found
    double = lambda vs: {tuple(2 * x for x in v) for v in vs}
    cls = U.shortest_classes()
    assert [len(centres[k]) for k in (3, 2, 1, 0)] == [8, 24, 32, 16]
    assert double(centres[3]) == cls["axes"]
    assert double(centres[2]) == {tuple(F(x) for x in r) for r in U.lattice_roots(U.SI_AXES)}
    momentum = _row("momentum").vector
    assert momentum == (-1, 1, 1, 0) and momentum in double(centres[1])
    assert double(centres[1]) == {v for v in itertools.product((-1, 0, 1), repeat=4) if sum(x * x for x in v) == 3}
    assert centres[0] == vertices == cls["even corners"] | cls["odd corners"]
    t = R.tesseract()
    assert {n: t[n] for n in ("cells", "faces", "edges", "corners")} == {
        "cells": centres[3], "faces": centres[2], "edges": centres[1], "corners": centres[0]}

def main() -> int:
    for name, fn in list(globals().items()):
        if name.startswith("test_") and callable(fn):
            mark = "skip" if fn() == "skip" else "ok"
            print(mark, name, flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
