"""The machine sheet (run 2559): the storeys E0..E16 as columns, what each first builds as rows, no units anywhere.

With c = hbar = G = k_B = 1 every quantity is a pure number; the machine sits at the centre of the cube of views,
where every rate is 1. Each thing stands once, in the column of the storey that first builds it from whole numbers
(the Cartan entries 2, -1, 0) and reflections, the storeys below counting as parts. A number in blue (\\born) is
shown for the first time; where it comes back higher up it is black (\\again)."""
from __future__ import annotations

import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction

import sympy as sp

from physics import machine_sheet as M
from physics.e8 import first_numbers as F
from physics.e8 import series as S

HERE = pathlib.Path(__file__).parent


def test_the_columns_are_the_storeys_and_the_groups_in_order() -> None:
    """Columns E0..E16; five row groups in order (the storey, the numbers born, the counts, the shares and couplings,
    the laws in counts); at most one entry for a row at a storey."""
    assert M.STOREYS == tuple(range(17))
    assert M.GROUPS == ("the storey", "the numbers born", "the counts", "the shares and couplings", "the laws in counts")
    es = M.entries()
    assert all(e[0] in M.STOREYS and e[1] in M.GROUPS for e in es)
    cells = [(e[0], e[1], e[2]) for e in es]
    assert len(cells) == len(set(cells))
    assert [g for g in M.GROUPS if any(e[1] == g for e in es)] == list(M.GROUPS)


def test_every_entry_has_a_test_pointer() -> None:
    """Every entry points at a test of the suite (test:path::function), in the big sheet's style; what has only a
    function behind it is left off and listed (machine_sheet.NO_TEST)."""
    for storey, group, label, tex, src in M.entries():
        assert src.startswith("test:"), (storey, label, src)
        path, fn = src[len("test:"):].split("::")
        assert f"def {fn}(" in (HERE / path).read_text(), src
    for storey, label, tex, src in M.NO_TEST:
        assert not src.startswith("test:"), (storey, label)


def test_the_births_follow_first_numbers() -> None:
    """birth() reads the storey where a number is first built from physics.e8.first_numbers: 0 and 1 at E0, the other
    whole numbers at E1, 1/2 and sqrt-3 at E3, phi and sqrt5 at E4, i, sqrt2, sqrt3, sqrt6, sqrt15 at E5, a cubic of
    the clock 18 at E7, pi, ln 2 and e at the projection E9, the stretch lambda_n at E_n."""
    want = {"0": 0, "1": 0, "-1": 1, "120": 1, r"\frac12": 3, r"\sqrt{-3}": 3, r"\varphi": 4, r"\sqrt5": 4,
            "i": 5, r"\sqrt2": 5, r"\sqrt3": 5, r"\sqrt6": 5, r"\sqrt{15}": 5, r"2\cos\frac\pi9": 7,
            r"\frac\pi2": 9, r"\ln2": 9, "e": 9, r"\lambda_{12}": 12}
    assert {t: M.birth(t) for t in want} == want
    named = {"1/2": r"\frac12", "sqrt-3": r"\sqrt{-3}", "phi": r"\varphi", "sqrt5": r"\sqrt5", "i": "i",
             "sqrt2": r"\sqrt2", "sqrt3": r"\sqrt3", "sqrt6": r"\sqrt6", "sqrt15": r"\sqrt{15}", "pi": r"\frac\pi2",
             "ln2": r"\ln2", "e": "e"}
    assert {k: f"E{M.birth(t)}" for k, t in named.items()} == {k: F.NUMBERS[k][0] for k in named}
    assert M.birth(r"\frac12") == S.first_fraction()


def test_no_entry_stands_before_its_birth_storey() -> None:
    """Every marked number stands at or above the storey where it is first built (checked with first_numbers: the
    conductor of each square root against the clocks' lcm L(n), the fraction at the first fraction, the
    transcendentals at the projection)."""
    trans = int(F.NUMBERS["pi"][0][1:])
    for storey, group, label, tex, src in M.entries():
        for role, t in M.marked(tex):
            v = M.value(t)
            b = M.birth(t)
            assert b <= storey, (storey, label, t, b)
            if M.transcendental(v):
                assert storey >= trans, (storey, t)
            elif v.is_Rational and not v.is_Integer:
                assert storey >= S.first_fraction(), (storey, t)
            elif v.is_Integer:
                assert storey >= (0 if v in (0, 1) else 1), (storey, t)
            elif re.fullmatch(r"\\lambda_\{(\d+)\}", t):
                assert storey >= 10, (storey, t)
            else:
                assert F.clock_lcm(storey) % M.conductor(v) == 0, (storey, t)


def test_no_number_appears_twice() -> None:
    """Each number is shown new (blue, \\born) once on the whole sheet; where it comes back it is black (\\again) and
    stands at or above the storey that showed it first. Nothing is drawn at two storeys as new."""
    born: dict = {}
    for storey, group, label, tex, src in M.entries():
        for role, t in M.marked(tex):
            if role == "born":
                k = M.key(t)
                assert k not in born, (t, storey, born.get(k))
                born[k] = (storey, label)
    for storey, group, label, tex, src in M.entries():
        for role, t in M.marked(tex):
            if role == "again":
                k = M.key(t)
                assert k in born, (t, storey, label)
                assert born[k][0] <= storey, (t, storey, born[k])


def test_no_unit_symbol_appears() -> None:
    """No unit anywhere: no MeV, GeV, eV, kg, and no m, s, K, J set as a unit (upright, or after a number)."""
    for storey, group, label, tex, src in M.entries():
        for text in (tex, label):
            assert not M.has_unit(text), (storey, label, text)
    assert not M.has_unit(M.render())
    assert M.has_unit(r"$938\,\mathrm{MeV}$") and M.has_unit(r"$3\,\mathrm{m}$") and M.has_unit("2 kg")
    assert M.has_unit(r"$5\,s$") and not M.has_unit(r"$E_\gimel=3E_\daleth$") and not M.has_unit(r"$m^2=4E_eE_o$")


def test_the_storey_row_is_the_series() -> None:
    """The first group types nothing it does not check: det, roots, |W|, the Coxeter number and the stretch are
    physics.e8.series's (det_exact, storey_roots, group_order, coxeter_order, stretch_exact)."""
    from physics import e8
    first = {(e[0], e[2]): [M.value(t) for _, t in M.marked(e[3])] for e in M.entries() if e[1] == "the storey"}
    for n in range(17):
        assert first[n, "form"][0] == S.det_exact(n), n
    for n in range(9):
        assert first[n, r"roots, $|W|$"][:2] == [len(e8.storey_roots(n)), S.group_order(n)], n
    for n in range(3, 9):
        assert first[n, "clocks"][0] == S.coxeter_order(n), n
    for n in range(10, 17):
        tex = next(e[3] for e in M.entries() if e[0] == n and e[2] == "clocks")
        assert f"{S.stretch_exact(n):.5f}" in tex, n


def test_the_holon_shares_on_the_sheet_are_its_roots_values() -> None:
    """The holon's rows at E8 hold exactly the values over its 240 roots (sides E_e, E_o of a day): the shares
    alpha = E_o/B, omega = E_e/B, the ruler psi = 2 omega, the clock N = E_o/E_e, alpha omega, u = p/E, E, p."""
    from physics import e8
    from physics.machine import reflect
    sides = {tuple(reflect.sides(a)) for a in e8.ROOTS}
    want = {
        "sides $E,p$": {e + o for e, o in sides} | {e - o for e, o in sides},
        "speed $u$": {Fraction(e - o, e + o) for e, o in sides},
        "clock $N$": {Fraction(o, e) for e, o in sides},
        r"shares $\alpha,\omega$": {Fraction(o, e + o) for e, o in sides} | {Fraction(e, e + o) for e, o in sides},
        r"ruler $\psi$": {2 * Fraction(e, e + o) for e, o in sides},
        r"$\alpha\omega$": {Fraction(o * e, (e + o) ** 2) for e, o in sides},
    }
    for label, values in want.items():
        tex = next(e[3] for e in M.entries() if e[0] == 8 and e[2] == label)
        shown = M.values_with_signs(tex)
        assert shown == {sp.Rational(v.numerator, v.denominator) for v in values}, (label, shown)


def test_the_footer_lists_what_the_audit_leaves_off() -> None:
    """The numbers the audit of the big sheet finds with no anchor in their storey stay off the sheet; the footer
    counts them by row, and with them the numbers no storey up to E16 builds."""
    from physics import unskew
    a = unskew.audit()
    off = M.left_off()
    assert sum(n for _, n, _ in off["no anchor"]) == len(a.no_anchor)
    assert sum(n for _, n, _ in off["built by no storey"]) == sum(1 for x in a.out_of_order if x.birth is None)
    shown = {M.key(t) for e in M.entries() for _, t in M.marked(e[3])}
    for x in a.out_of_order:
        if x.birth is None:
            assert M.key(x.text) not in shown, x
    assert "no anchor" in M.render()


def test_the_render_compiles_on_one_page() -> None:
    """render() is a standalone LaTeX document; tectonic compiles it to one A3 landscape page."""
    tex = M.render()
    assert r"\documentclass" in tex and "a3paper" in tex and "landscape" in tex
    if shutil.which("tectonic") is None:
        return
    with tempfile.TemporaryDirectory() as d:
        p = pathlib.Path(d) / "machine.tex"
        p.write_text(tex)
        r = subprocess.run(["tectonic", "-X", "compile", "--keep-logs", "machine.tex"], cwd=d, capture_output=True,
                           text=True)
        assert r.returncode == 0, r.stderr[-2000:]
        assert (pathlib.Path(d) / "machine.pdf").exists()
        assert "(1 page," in (pathlib.Path(d) / "machine.log").read_text()


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
