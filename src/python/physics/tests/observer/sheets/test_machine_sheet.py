"""The machine sheet (run 2563, after run 2559): the concepts in the order they are built, each at its birth storey as a
formula, against the storeys; no units anywhere.

With c = hbar = G = k_B = 1 every quantity is a pure number; the machine sits at the centre of the cube of views,
where every rate is 1. The core is E0..E9 (one page), the extended storeys E10..E16 a second page. Only three storeys
carry a name: the chronon (E1), the holon (E8), the modem (E9). A row is a concept (the one; the pair and its shares;
the turn; the clocks; ...), standing first at the storey that builds it; a storey above shows only what changes there.
A number (\\val, blue) appears only as the output of a tested law, once on the whole sheet, at or above the storey
where first_numbers says it is built; no lists of values."""
from __future__ import annotations

import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

from physics.observer.sheets import machine_sheet as M
from physics.math.e8 import first_numbers as F
from physics.math.e8 import series as S
from physics.math import counts

HERE = pathlib.Path(__file__).parents[2]
OBSOLETE = ("latch", "triangle", "the hub", "the four", "sixteen", "families", "the web", "screen", "the One")


def test_the_core_and_the_extended_storeys() -> None:
    """Columns: the core E0..E9, the extended storeys E10..E16 (like the periodic table's extended rows); at most one
    entry for a concept at a storey; every concept has an entry."""
    assert M.CORE == tuple(range(10)) and M.EXTENDED == tuple(range(10, 17))
    assert M.STOREYS == M.CORE + M.EXTENDED
    es = M.entries()
    names = [c for c, _ in M.CONCEPTS]
    assert all(e[0] in M.STOREYS and e[1] in names for e in es)
    cells = [(e[0], e[1]) for e in es]
    assert len(cells) == len(set(cells))
    assert {e[1] for e in es} == set(names)


def test_only_the_chronon_the_holon_and_the_modem_are_named() -> None:
    """The storey names used for exploring are retired: E1 the chronon, E8 the holon, E9 the modem; every other storey
    is plain E_n, and no retired name stands anywhere on the sheet.
    Pure numerics (10.8 s cold): renders the full machine sheet including the CPT mirror sweep table."""
    assert M.NAMES == {1: "chronon", 8: "holon", 9: "the modem"}
    tex = M.render()
    for word in OBSOLETE:
        assert word not in tex, word


def test_each_concept_stands_first_at_its_birth_storey() -> None:
    """Rows are concepts in the order they are built: births do not decrease down the sheet, and each concept's first
    entry is at its birth storey. The births are read from the storeys: the one at E0 (det = |W| = 1, no root); the
    pair, its shares and what they make (u, N, psi, mass), the turn, the clocks and the roots at E1, the first storey
    with a root; phi where first_numbers builds it (E4); the hour and the year where |W| first is the year (E4, A4); the
    day where the clock first is the day (E8), and with it what the holon counts; space-time where the form first has a
    time (E10)."""
    from physics.machine import tick
    from physics.math import counts
    births = [b for _, b in M.CONCEPTS]
    assert births == sorted(births)
    for c, b in M.CONCEPTS:
        assert min(e[0] for e in M.entries() if e[1] == c) == b, c
    birth = dict(M.CONCEPTS)
    first_root = next(n for n in range(17) if S.positive_real_roots(n, 40) > 0)
    assert birth["the one"] == 0 and S.det_exact(0) == S.group_order(0) == 1 and S.positive_real_roots(0, 40) == 0
    for c in (M.PAIR_ROW, "the turn", "the clocks", "the roots and the form", M.U_ROW, M.N_ROW, M.PSI_ROW, "mass"):
        assert birth[c] == first_root == 1, c
    assert f"E{birth[M.PHI_ROW]}" == F.NUMBERS["phi"][0]
    year = next(n for n in range(9) if S.group_order(n) == counts.YEAR)
    assert birth["the hour and the year"] == year == 4 and S.positive_real_roots(year, 40) == counts.HOUR
    day = next(n for n in range(17) if S.coxeter_order(n) == tick.DAY)
    assert birth["the day"] == day == 8
    for c in ("the bits", "charge", "couplings", "two holons", "gravity"):
        assert birth[c] == day, c
    assert birth["space-time"] == next(n for n in range(1, 17) if S.inertia(n)[1] == 1) == 10


def test_every_entry_has_a_test_pointer() -> None:
    """Every entry points at one or more tests of the suite (test:path::function); what has only a function behind it
    is left off and listed (machine_sheet.NO_TEST)."""
    for storey, concept, tex, srcs in M.entries():
        assert srcs, (storey, concept)
        for src in srcs:
            assert src.startswith("test:"), (storey, concept, src)
            path, fn = src[len("test:"):].split("::")
            assert f"def {fn}(" in (HERE / path).read_text(), src
    for storey, label, tex, src in M.NO_TEST:
        assert not src.startswith("test:"), (storey, label)


def test_the_births_follow_first_numbers() -> None:
    """birth() reads the storey where a number is born from physics.math.e8.first_numbers, each storey alone: 0 and 1 at E0,
    the other whole numbers at E1, 1/2 and sqrt-3 at E3, phi and sqrt5 at E4, i and sqrt2 at E5, sqrt3 at E6, a cubic of
    the clock 18 at E7, pi, ln 2 and e at the projection E9, the stretch lambda_n at E_n; sqrt6 at E6 and sqrt15 at E8,
    each from its storey's diagram."""
    want = {"0": 0, "1": 0, "-1": 1, "120": 1, r"\frac12": 3, r"\sqrt{-3}": 3, r"\varphi": 4, r"\sqrt5": 4,
            "i": 5, r"\sqrt2": 5, r"\sqrt3": 6, r"\sqrt6": 6, r"\sqrt{15}": 8, r"2\cos\frac\pi9": 7,
            r"\frac\pi2": 9, r"\ln2": 9, "e": 9, r"\lambda_{12}": 12}
    assert {t: M.birth(t) for t in want} == want
    named = {"1/2": r"\frac12", "sqrt-3": r"\sqrt{-3}", "phi": r"\varphi", "sqrt5": r"\sqrt5", "i": "i",
             "sqrt2": r"\sqrt2", "sqrt3": r"\sqrt3", "sqrt6": r"\sqrt6", "sqrt15": r"\sqrt{15}", "pi": r"\frac\pi2",
             "ln2": r"\ln2", "e": "e"}
    assert {k: f"E{M.birth(t)}" for k, t in named.items()} == {k: F.NUMBERS[k][0] for k in named}
    assert M.birth(r"\frac12") == S.first_fraction()


def test_no_value_stands_before_its_birth_storey() -> None:
    """Every number shown stands at or above the storey where it is born (first_numbers: the conductor of each square
    root against the storey's own clocks and diagram, each storey alone, the fraction at the first fraction, the transcendentals at
    the projection); every number shown has a birth storey."""
    trans = int(F.NUMBERS["pi"][0][1:])
    for storey, concept, tex, srcs in M.entries():
        for t in M.values(tex):
            v = M.value(t)
            b = M.birth(t)
            assert b is not None and b <= storey, (storey, concept, t)
            if re.fullmatch(r"\\lambda_\{(\d+)\}", t):
                assert storey >= 10, (storey, t)
            elif M.transcendental(v):
                assert storey >= trans, (storey, t)
            elif v.is_Rational and not v.is_Integer:
                assert storey >= S.first_fraction(), (storey, t)
            elif v.is_Integer:
                assert storey >= (0 if v in (0, 1) else 1), (storey, t)
            else:
                assert F.clock_lcm(storey) % M.conductor(v) == 0, (storey, t)


def test_a_number_is_the_output_of_a_law_and_appears_once() -> None:
    """A number appears only as the output of a tested law (its entry is a formula: it holds '='), at most two in an
    entry, and each number once on the whole sheet."""
    seen: dict = {}
    for storey, concept, tex, srcs in M.entries():
        vals = M.values(tex)
        assert len(vals) <= 2, (storey, concept, vals)
        if vals:
            assert "=" in tex, (storey, concept)
        for t in vals:
            k = M.key(t)
            assert k not in seen, (t, storey, seen.get(k))
            seen[k] = (storey, concept)


def test_no_lists_of_values() -> None:
    """Rule 10: no lists of numbers. No entry holds three or more numbers separated by commas; outside a formula (a
    piece of mathematics with a relation: =, |, <, >, an arrow) an entry holds at most two numerals; the old block of
    the numbers born is gone, and the sheet has far fewer entries than run 2559's 99."""
    for storey, concept, tex, srcs in M.entries():
        assert not M.value_list(tex), (storey, concept, tex)
        assert M.loose_numerals(tex) <= 2, (storey, concept, tex)
    assert M.value_list(r"$E=6,12,14$") and M.value_list(r"$\frac12,\frac25,\frac35$")
    assert not M.value_list(r"$(3,1)$") and M.loose_numerals(r"$\Phi_2\Phi_3\Phi_5$") == 3
    assert M.loose_numerals(r"$\det(x-w)=\Phi_2\Phi_3\Phi_5$") == 0
    assert "numbers born" not in M.render()
    assert len(M.entries()) <= 60


def test_no_unit_symbol_appears() -> None:
    """No unit anywhere: no MeV, GeV, eV, kg, and no m, s, K, J set as a unit (upright, or after a number)."""
    for storey, concept, tex, srcs in M.entries():
        for text in (tex, concept):
            assert not M.has_unit(text), (storey, concept, text)
    assert not M.has_unit(M.render())
    assert M.has_unit(r"$938\,\mathrm{MeV}$") and M.has_unit(r"$3\,\mathrm{m}$") and M.has_unit("2 kg")
    assert M.has_unit(r"$5\,s$") and not M.has_unit(r"$E_\gimel=3E_\daleth$") and not M.has_unit(r"$m^2=4E_eE_o$")


def test_the_storeys_values_are_the_series() -> None:
    """The numbers the storeys give are physics.math.e8.series's and the tick's: E8's 240 roots, the day as E8's Coxeter
    order, the hour and the year at A4, the norm -2 at E10, and the stretch lambda_n of every extended storey."""
    from physics.math import e8
    from physics.machine import tick
    at = {(e[0], e[1]): [M.value(t) for t in M.values(e[2])] for e in M.entries()}
    assert at[8, "the roots and the form"] == [len(e8.storey_roots(8))]
    assert at[8, "the day"] == [S.coxeter_order(8)] == [tick.DAY]
    assert at[4, "the hour and the year"] == [S.positive_real_roots(4, 40), S.group_order(4)] == [counts.HOUR, counts.YEAR]
    assert at[10, "the roots and the form"] == [-2]
    for n in M.EXTENDED:
        tex = next(e[2] for e in M.entries() if e[0] == n and e[1] == "the clocks")
        assert rf"\lambda_{{{n}}}" in tex and f"{S.stretch_exact(n):.5f}" in tex, n


def test_the_footer_says_what_stays_off() -> None:
    """The numbers the audit of the big sheet finds with no anchor stay off; the footer counts them, with the numbers no
    storey up to E16 builds (none of them shown) and the entries with only a function behind them."""
    from physics.observer.sheets import unskew
    a = unskew.audit()
    off = M.left_off()
    assert sum(n for _, n, _ in off["no anchor"]) == len(a.no_anchor)
    assert sum(n for _, n, _ in off["built by no storey"]) == sum(1 for x in a.out_of_order if x.birth is None)
    shown = {M.key(t) for e in M.entries() for t in M.values(e[2])}
    for x in a.out_of_order:
        if x.birth is None:
            assert M.key(x.text) not in shown, x
    tex = M.render()
    assert "no anchor" in tex and all(lab in tex for _, lab, _, _ in M.NO_TEST)


def test_the_render_is_two_parts_one_page_each() -> str | None:
    """render() is a standalone LaTeX document: the core (E0..E9) on one A3 landscape page, the extended storeys
    (E10..E16) on a second; compiles to two pages when tectonic is installed, else returns 'skip' (full PDF build
    lives in tools/machine_sheet.py)."""
    tex = M.render()
    assert r"\documentclass" in tex and "a3paper" in tex and "landscape" in tex
    core, extended = tex.split(r"\clearpage")
    assert core.count(r"\begin{tabular}") == extended.count(r"\begin{tabular}") == 1
    assert all(rf"$\boldsymbol{{E_{{{n}}}}}$" in core for n in M.CORE)
    assert not any(rf"$\boldsymbol{{E_{{{n}}}}}$" in core for n in M.EXTENDED)
    assert all(rf"$\boldsymbol{{E_{{{n}}}}}$" in extended for n in M.EXTENDED)
    if shutil.which("tectonic") is None:
        return "skip"
    with tempfile.TemporaryDirectory() as d:
        p = pathlib.Path(d) / "machine.tex"
        p.write_text(tex)
        r = subprocess.run(["tectonic", "-X", "compile", "--keep-logs", "machine.tex"], cwd=d, capture_output=True,
                           text=True)
        assert r.returncode == 0, r.stderr[-2000:]
        assert "(2 pages," in (pathlib.Path(d) / "machine.log").read_text()
    return None


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_") and callable(t):
            mark = "skip" if t() == "skip" else "ok"
            print(mark, k, flush=True)
    return 0


def test_the_sheets_reader_reads_every_form_it_accepts() -> None:
    """A fact about the sheet's own reader: each LaTeX form it accepts (a braced group, a braced and a bare power,
    spaces, \\cos, i) reads to its exact value, and the conductor of a rational is 1, of a quadratic its
    discriminant's (sqrt 5 in Q(zeta_5), i sqrt 3 in Q(zeta_3)), of a number with i a multiple of 4."""
    import sympy as sp
    assert sp.simplify(M.value(r"{1+2}^{2}") - 9) == 0
    assert sp.simplify(M.value(r"2^\frac{1}{2}") - sp.sqrt(2)) == 0
    assert sp.simplify(M.value(r"\cos{\pi} + 1")) == 0
    assert sp.simplify(M.value(r"i i") + 1) == 0
    assert M.conductor(sp.Rational(1, 3)) == 1
    assert M.conductor(sp.sqrt(5)) == 5
    assert M.conductor(sp.I * sp.sqrt(3)) == 3
    assert M.conductor(sp.sqrt(2) + sp.sqrt(3) + sp.I) % 4 == 0


if __name__ == "__main__":
    sys.exit(main())
