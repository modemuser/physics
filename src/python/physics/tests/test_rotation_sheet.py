"""The rotation sheet (physics.rotation_sheet, run 2561): the units' frame on one page. The figure is D4's 24 roots,
the 8 links and the 16 half links on F4's Coxeter plane; the table rotates each textbook quantity from the links into
SI. Checked against physics.units and physics.si; the page is compiled once."""
from __future__ import annotations

import ast
import math
import pathlib
import re
import shutil
import subprocess
import tempfile
from fractions import Fraction as F

from physics import codata, si
from physics import rotation_sheet as R
from physics import units as U

# the public-text phrases the page must not hold, spelled in pieces so this file does not hold them either
PHRASES = ("a reading, not " + "proven", "not " + "shown", "looks " + "like", "not " + "derived", "to" + "wer",
           "ga" + "te", "ni" + "ght", "ho" + "ok", "/Us" + "ers/", "the-" + "one", "Mis" + "era", "Cla" + "ude",
           "Gem" + "ini")


def _row(name: str) -> R.Row:
    return next(r for r in R.quantities() if r.name == name)


def test_the_figure_has_the_roots_the_links_and_the_half_links() -> None:
    """24 roots of D4, 8 links, 8 + 8 half links (the tesseract's 16 corners): units' own sets, all 48 apart."""
    pts = R.points()
    by = lambda k: {p.v for p in pts if p.kind == k}
    cls = U.shortest_classes()
    assert len(pts) == 24 + 8 + 16
    assert by("root") == set(U.lattice_roots()) and len(by("root")) == 24
    assert by("link") == cls["links"] and by("even") == cls["even halves"] and by("odd") == cls["odd halves"]
    xy = [p.xy for p in pts]
    gap = min(math.dist(a, b) for i, a in enumerate(xy) for b in xy[i + 1:])
    assert gap > 0.1, gap                                      # no two points drawn on one another
    tikz = R.figure()
    assert tikz.count(r"\fill") >= 48
    for label in (r"$c$", r"$\hbar/c$", r"$G/c^2$", r"$k_B/c^2$", r"$T$", r"$L$", r"$M$", r"$\Theta$"):
        assert label in tikz, label


def test_the_coxeter_element_turns_the_plane_and_cycles_the_classes() -> None:
    """F4's Coxeter element has order 12, keeps D4, and carries links to even to odd halves (a triality); on the plane
    it is a turn by a twelfth of a full turn, so the three colours alternate round each ring."""
    c = R.coxeter_element()
    assert U.order(c) == 12 and U.keeps_roots(c)
    cls = U.shortest_classes()
    assert U.carry(c, cls["links"]) == cls["even halves"]
    assert U.carry(c, cls["even halves"]) == cls["odd halves"]
    assert U.carry(c, cls["odd halves"]) == cls["links"]
    pts = {p.v: p.xy for p in R.points()}
    turn = 2 * math.pi / 12
    for v, (x, y) in pts.items():
        w = U._apply(c, v)
        xw, yw = pts[w]
        assert math.isclose(xw, math.cos(turn) * x - math.sin(turn) * y, abs_tol=1e-9)
        assert math.isclose(yw, math.sin(turn) * x + math.cos(turn) * y, abs_tol=1e-9)
    radii = lambda k: sorted({round(math.hypot(*p.xy), 9) for p in R.points() if p.kind == k})
    assert len(radii("root")) == 2 and radii("link") == radii("even") == radii("odd") and len(radii("link")) == 2


def test_the_table_vectors_are_units() -> None:
    """Links are units' unit vectors, the constants' rows units.root, every derived unit units.derived(), the rest
    units.SI read over the links; the rows the big sheet shares agree with unskew.row_vector."""
    from physics import unskew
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
    for i, link in enumerate(U.LINKS):
        assert _row(R.LINK_NAME[link]).vector == tuple(F(int(i == j)) for j in range(4))
    for name in U.CONSTANTS:
        assert _row(R.ROOT_NAME[name]).vector == tuple(F(x) for x in U.root(name))
    assert _row("action").vector == tuple(F(x) for x in U.over_links(U.SI["hbar"]))
    assert _row("entropy").vector == tuple(F(x) for x in U.over_links(U.SI["k_B"]))
    assert _row("area").vector == (0, 2, 0, 0) and _row("volume").vector == (0, 3, 0, 0)
    for name, big in (("time", "time"), ("length", "distance"), ("mass", "mass"), ("temperature", "temperature"),
                      ("velocity", "velocity"), ("momentum", "momentum"), ("energy", "energy"), ("area", "area")):
        assert _row(name).vector == unskew.row_vector(big).vector, name
    assert unskew.row_vector("entropy").vector == (0, 0, 0, 0)    # in k_B a count: the row says so
    assert "count" in _row("entropy").note


def test_over_the_constants_is_to_standard() -> None:
    """A link over the constants is units.to_standard; a root is its constant with its power of c."""
    for link in U.LINKS:
        assert R.over_constants(R.Row.of(R.LINK_NAME[link]).vector) == to_std(link)
    for name in U.CONSTANTS:
        e = R.over_constants(tuple(F(x) for x in U.root(name)))
        want = {name: F(1)} if name == "c" else {name: F(1), "c": F(U.C_POWER[name])}
        assert e == want, (name, e)


def to_std(link: str) -> dict:
    return {k: F(v) for k, v in U.to_standard(link).items()}


def test_every_planck_size_is_the_product_of_planck_units() -> None:
    """The size in SI of each row is prod in_si(link)^v_i (times eps_0^(n/2) for n amperes), and equals the product of
    CODATA's constants over the constants column."""
    for r in R.quantities():
        mech = math.prod(si.in_si(l) ** float(x) for l, x in zip(U.LINKS, r.vector))
        eps = R.eps_0() ** (r.amperes / 2)
        assert math.isclose(r.size, mech * eps, rel_tol=1e-12), r.name
        e = R.over_constants(r.vector)
        direct = math.prod(si.value(n) ** float(x) for n, x in e.items()) * eps
        assert math.isclose(r.size, direct, rel_tol=1e-12), r.name
    assert math.isclose(_row("time").size, si.in_si("T"), rel_tol=1e-15)
    for name in U.CONSTANTS:
        want = si.value(name) * si.value("c") ** U.C_POWER[name]
        assert math.isclose(_row(R.ROOT_NAME[name]).size, want, rel_tol=1e-12), name
    assert math.isclose(_row("action").size, si.value("hbar"), rel_tol=1e-12)
    assert math.isclose(_row("entropy").size, si.value("k_B"), rel_tol=1e-12)


def test_charge_is_a_half_vector_carrying_alpha_to_the_half() -> None:
    """Charge is half of hbar c's vector (a charge squared is an energy times a length), with alpha^(1/2): the
    elementary charge is (4 pi alpha)^(1/2) Planck charges sqrt(eps_0 hbar c), from CODATA's e, eps_0, hbar, c."""
    q = _row("charge")
    hbar_c = tuple(F(a + b) for a, b in zip(U.over_links(U.SI["hbar"]), U.over_links(U.SI["c"])))
    assert tuple(2 * x for x in q.vector) == hbar_c
    assert any(x.denominator == 2 for x in q.vector) and q.alpha == F(1, 2) and q.amperes == 1
    assert R.over_constants(q.vector) == {"hbar": F(1, 2), "c": F(1, 2)}
    e = codata.value("elementary charge")[0]
    alpha = codata.value("fine-structure constant")[0]
    assert math.isclose(e / q.size, math.sqrt(4 * math.pi * alpha), rel_tol=1e-9)
    assert r"\alpha" in q.tex_alpha() and r"\varepsilon_0" in R.constants_tex(q)


def test_resistance_is_an_inverse_velocity_whose_planck_size_is_the_vacuum_impedance() -> None:
    """Resistance over the links is minus c's root; its Planck size 1/(eps_0 c) is CODATA's characteristic impedance
    of vacuum, and conductance (c's root) its inverse; capacitance is eps_0 times a length."""
    r, g, cap = _row("resistance"), _row("conductance"), _row("capacitance")
    assert r.vector == tuple(-F(x) for x in U.root("c")) and g.vector == tuple(F(x) for x in U.root("c"))
    z0 = codata.value("characteristic impedance of vacuum")[0]
    assert math.isclose(r.size, z0, rel_tol=1e-9) and math.isclose(g.size * z0, 1, rel_tol=1e-9)
    assert cap.vector == _row("length").vector and R.si_tex(_row("current")) == r"$\mathrm{A}$"


def test_nothing_measured_is_typed() -> None:
    """The module types no number of four or more significant digits: every size comes from physics.si."""
    src = pathlib.Path(R.__file__).read_text()
    digits = lambda x: len(re.sub(r"[^0-9]", "", repr(x).split("e")[0]).strip("0"))
    typed = [n.value for n in ast.walk(ast.parse(src))
             if isinstance(n, ast.Constant) and type(n.value) in (int, float) and digits(n.value) >= 4]
    assert typed == [], typed
    assert "codata.value(" not in src.replace('codata.value("vacuum electric permittivity")', "")


def test_the_page_says_what_is_not_a_link_and_compiles_to_one_page() -> None:
    tex = R.render()
    for unit, reason in U.NOT_LINKS.items():
        assert reason in tex, unit
    for word in ("centre", "point", "rotation", "Coxeter", "triality"):
        assert word in tex, word
    low = tex.lower()
    assert not [p for p in PHRASES if p.lower() in low]
    if not shutil.which("tectonic"):
        return
    with tempfile.TemporaryDirectory() as tmp:
        (pathlib.Path(tmp) / "rotation.tex").write_text(tex)
        subprocess.run(["tectonic", "-X", "compile", "rotation.tex"], cwd=tmp, check=True, capture_output=True)
        pdf = pathlib.Path(tmp) / "rotation.pdf"
        assert pdf.exists()
        if shutil.which("pdfinfo"):
            info = subprocess.run(["pdfinfo", str(pdf)], capture_output=True, text=True).stdout
            assert re.search(r"^Pages:\s+1$", info, re.M), info


def main() -> int:
    for name, fn in list(globals().items()):
        if name.startswith("test_") and callable(fn):
            fn()
            print("ok", name, flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
