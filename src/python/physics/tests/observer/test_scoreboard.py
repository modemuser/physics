"""The scoreboard (physics.observer.scoreboard, 15 Dec): every entry of the five measured data sets, CODATA 2022, the PDG, NIST,
the IAEA and Planck 2018, each in one class: within error, close, missed, input or not yet.

The TARGETS come first (test-driven physics): each data set is reached whole, every entry from the package within its
measured error. Not reached today, each stays an expected failure whose reason gives today's counts (read from the
board itself, so the reason is never stale). The other tests are facts about the board: it covers each data set
whole, its measured values are the data modules', a hit or a miss names the test that holds it and the call that
reproduces it, an input is a put-in or a value the package reads and is never counted as a hit, and the counts add up.

Run: cd src/python && PYTHONPATH=. python -m physics.tests.observer.test_scoreboard
"""
from __future__ import annotations

import ast
import collections
import functools
import importlib
import math
import os
import sys

from physics import config
from physics.data import codata
from physics.data import nist as AM
from physics.data import iaea as NM
from physics.data import pdg as PM
from physics.data import planck as SM
from physics.tests.targets import expected_failure, run_module

DATASETS = ("CODATA", "PDG", "NIST", "IAEA", "Planck")
HITS_AND_MISSES = ("within error", "close", "missed")


def _board():
    from physics.observer import scoreboard
    return scoreboard


def _today(dataset: str) -> str:
    """today's counts of one data set, for an expected failure's reason"""
    try:
        s = _board().dataset_summary(dataset)
    except ImportError:
        return f"{dataset}: no scoreboard yet"
    order = ("within error", "close", "missed", "input", "not yet")
    return f"{dataset} today: " + ", ".join(f"{s[k]} {k}" for k in order) + f" of {s['total']}"


def _symmetric(plus: float | None, minus: float | None) -> float | None:
    es = [e for e in (plus, minus) if e is not None]
    return sum(es) / len(es) if es else None


def module_keys() -> dict[str, set[tuple]]:
    """every entry of each data set, keyed as the board keys it, read from the data modules alone"""
    with_value = [r["pdgid"] for r in PM.summaries() if r["value"] not in ("", "None")]
    return {
        "CODATA": {("constant", q) for q in codata.table()},
        "PDG": {("summary", i) for i in with_value} | {("review", r["name"]) for r in PM.review_rows()},
        "NIST": {("ionization", z) for z in AM.ionization_energies(0)}
                | {("H I", r["config"], r["J"]) for r in AM.nist_levels("H I")},
        "IAEA": {("binding", z, n) for z, n in NM.bindings()} | {("J-pi", z, n) for z, n in NM.ground_spins()},
        "Planck": {("parameter", p) for p in SM.table2_parameters()},
    }


@functools.lru_cache(maxsize=1)
def _hi_levels_by_key() -> dict[tuple[str, str], object]:
    return {(r["config"], r["J"]): r["level"] for r in AM.nist_levels("H I")}


def from_the_data_module(key: tuple) -> tuple[float | None, float | None, str]:
    """(value, uncertainty, text) of one entry, read from its data module; None where the module gives none"""
    kind = key[0]
    if kind == "constant":
        v, u, _ = codata.value(key[1])
        return v, u, ""
    if kind in ("summary", "review"):
        m = PM.value(key[1]) if kind == "summary" else PM.review(key[1])
        return m.value, _symmetric(m.error_positive, m.error_negative), m.text
    if kind == "ionization":
        v = AM.ionization_energies(0)[key[1]][1]
        return v.x, None if math.isnan(v.s) else v.s, ""
    if kind == "H I":
        v = _hi_levels_by_key()[key[1:]]
        return v.x, None if math.isnan(v.s) else v.s, ""
    if kind == "binding":
        b, u = NM.bindings()[key[1:]]
        return b, u, ""
    if kind == "J-pi":
        return None, None, NM.ground_spins()[key[1:]][0]
    if kind == "parameter":
        v, up, lo = SM.table2(key[1])
        return v, _symmetric(up, lo), ""
    raise KeyError(key)


# ---------------------------------------------------------------------------------------------------- the targets

@expected_failure(lambda: _today("CODATA"))
def test_target_every_codata_constant_comes_from_the_package_within_its_error() -> None:
    """Target (CODATA 2022): every recommended constant comes from the package within its standard uncertainty."""
    s = _board().dataset_summary("CODATA")
    assert s["within error"] == s["total"], s


@expected_failure(lambda: _today("PDG"))
def test_target_every_pdg_value_comes_from_the_package_within_its_error() -> None:
    """Target (PDG summary tables and the 2024 Review): every mass and every other summary value comes from the
    package within its error (above a lower limit, where the PDG gives one)."""
    s = _board().dataset_summary("PDG")
    assert s["within error"] == s["total"], s


@expected_failure(lambda: _today("NIST"))
def test_target_every_nist_ionization_energy_and_hydrogen_level_comes_from_the_package() -> None:
    """Target (NIST ASD): every element's first ionization energy and every level of hydrogen come from the package
    within NIST's uncertainty."""
    s = _board().dataset_summary("NIST")
    assert s["within error"] == s["total"], s


@expected_failure(lambda: _today("IAEA"))
def test_target_every_iaea_binding_and_ground_spin_parity_comes_from_the_package() -> None:
    """Target (IAEA ground states): every measured binding and every ground state's spin and parity come from the
    package within the evaluation's uncertainty."""
    s = _board().dataset_summary("IAEA")
    assert s["within error"] == s["total"], s


@expected_failure(lambda: _today("Planck"))
def test_target_every_planck_parameter_comes_from_the_package_within_its_error() -> None:
    """Target (Planck 2018 VI, Table 2): every cosmological parameter comes from the package within its 68 per cent
    limits."""
    s = _board().dataset_summary("Planck")
    assert s["within error"] == s["total"], s


# ---------------------------------------------------------------------------------------------------- the board

def test_each_data_set_is_covered_whole() -> None:
    """The board's rows of each data set are the data set's entries, each once: the totals are the data modules' own
    counts (the PDG's summary rows that carry a value, and the Review's rows)."""
    rows = _board().table()
    keys = module_keys()
    for ds in DATASETS:
        mine = [r.key for r in rows if r.dataset == ds]
        assert len(mine) == len(set(mine)), ds
        assert set(mine) == keys[ds], (ds, sorted(set(mine) ^ keys[ds])[:5])
        assert len(mine) == len(keys[ds]), ds
    assert {r.dataset for r in rows} == set(DATASETS)


def test_each_measured_value_is_the_data_modules() -> None:
    """Every row's measured value, uncertainty and text are read from its data module; the board's source types no
    number beyond small counts and powers of ten."""
    for r in _board().table():
        v, u, text = from_the_data_module(r.key)
        assert r.measured == v or (v is not None and math.isnan(v) and math.isnan(r.measured)), (r.key, r.measured, v)
        assert r.uncertainty == u, (r.key, r.uncertainty, u)
        assert r.text == text, (r.key, r.text, text)
    src = open(_board().__file__).read()
    floats = [n.value for n in ast.walk(ast.parse(src)) if isinstance(n, ast.Constant) and type(n.value) is float]
    assert floats == [], floats


def test_each_compared_row_names_a_test_that_exists_and_its_call_reproduces_it() -> None:
    """A row of a compared class (HITS_AND_MISSES) names the test that compares it (module::function under physics.tests)
    and the package function it calls; calling it again gives the row's value.
    Pure numerics (22.2 s cold): cold build of all five scoreboard datasets (CODATA, PDG, NIST, IAEA, Planck) and AST/call replay (down from 33.8 s)."""
    board = _board()
    seen: dict[str, object] = {}
    for r in board.table():
        if r.klass not in HITS_AND_MISSES:
            assert r.test is None or r.klass != "input", r.key
            continue
        assert r.test and "::" in r.test and r.function, r.key
        mod, fn = r.test.split("::")
        if mod not in seen:
            seen[mod] = importlib.import_module(mod)
        assert callable(getattr(seen[mod], fn)), r.test
        again = board.recall(r)
        assert again == r.ours or math.isclose(again, r.ours, rel_tol=1e-12), (r.key, again, r.ours)
        assert r.ours is not None and r.relative is not None or r.measured == 0, r.key


def test_inputs_are_the_put_ins_and_the_values_the_package_reads_never_hits() -> None:
    """Every measured real config puts in is an input row of the entry it reads (the cluster chart's two fitted
    terms excepted: they are fitted to the whole IAEA table, not read from one entry); every input names where the
    package takes it (a config setting or a module attribute) and carries no value of ours, no deviation and no test;
    every CODATA constant the package reads by name is an input or compared."""
    board = _board()
    rows = {r.key: r for r in board.table()}
    reads = {"alpha_em": [("constant", "fine-structure constant"), ("constant", "inverse fine-structure constant")],
             "mass_ratio_mp_me": [("constant", "proton-electron mass ratio")],
             "helium4_binding": [("binding", 2, 2)], "deuteron_binding": [("binding", 1, 1)]}
    read_from = {"alpha_em": 1 / codata.value("inverse fine-structure constant")[0],      # what config reads
                 "mass_ratio_mp_me": codata.value("proton-electron mass ratio")[0],
                 "helium4_binding": NM.ground_states()[(2, 2)],                         # at the table's rounding
                 "deuteron_binding": NM.binding(1, 1)}
    assert set(config.measured_reals()) == set(reads) | {"chart_pair", "chart_count"}
    for name, keys in reads.items():
        assert float(config.get(name)) == read_from[name], name
        for k in keys:
            r = rows[k]
            assert r.klass == "input" and r.where == name, (name, k, r.klass, r.where)
    a = rows[("constant", "fine-structure constant")]
    assert abs(a.measured - read_from["alpha_em"]) <= a.uncertainty                  # the two printed CODATA rows
    assert abs(rows[("binding", 2, 2)].measured - read_from["helium4_binding"]) <= 4 * 1e-3 / 2     # half a keV a nucleon
    for r in rows.values():
        if r.klass != "input":
            continue
        assert r.ours is None and r.sigma is None and r.relative is None and r.test is None, r.key
        assert r.where and r.why, r.key
        if r.where in config.SETTINGS:
            assert config.setting(r.where).kind in ("put in", "given", "borrowed"), r.key
        else:
            mod, attr = r.where.split(":")
            assert hasattr(importlib.import_module(mod), attr), r.where
    for q in codata_reads():
        assert rows[("constant", q)].klass in ("input",) + HITS_AND_MISSES, q


def codata_reads() -> set[str]:
    """CODATA quantities the package reads by name: codata.value("...") and config's _codata("...") with a literal
    (the tests and the board itself left out)"""
    root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    names = set(codata.table())
    out: set[str] = set()
    for d, _, files in os.walk(root):
        if os.sep + "tests" in d:
            continue
        for f in files:
            if not f.endswith(".py") or f == "observer/scoreboard.py":
                continue
            for n in ast.walk(ast.parse(open(os.path.join(d, f)).read())):
                if isinstance(n, ast.Call) and n.args and isinstance(n.args[0], ast.Constant):
                    fn = n.func.attr if isinstance(n.func, ast.Attribute) else getattr(n.func, "id", "")
                    if fn in ("value", "_codata") and n.args[0].value in names:
                        out.add(n.args[0].value)
    return out


def test_the_summary_adds_to_the_totals() -> None:
    """Per data set the counts per class add to the total, and they are the table's own counts."""
    board = _board()
    s = board.summary()
    rows = board.table()
    assert set(s) == set(DATASETS)
    for ds in DATASETS:
        counted = collections.Counter(r.klass for r in rows if r.dataset == ds)
        assert {k: s[ds][k] for k in board.CLASSES} == {k: counted.get(k, 0) for k in board.CLASSES}, ds
        assert sum(s[ds][k] for k in board.CLASSES) == s[ds]["total"] == len(module_keys()[ds]), ds


def test_the_classes_and_the_close_setting() -> None:
    """The five classes as the board defines them, on numbers of our own: within one standard uncertainty; outside
    it but within the relative bound config calls scoreboard_close (an interpretation, priced); further off; an exact
    value met to the float's rounding. The bound is read from config, never typed in the board."""
    board = _board()
    s = config.setting("scoreboard_close")
    assert s.kind == "interpretation" and "scoreboard_close" in config.PRICES
    close = float(config.get("scoreboard_close"))
    assert board.classify(1.5, 1.0, 1.0) == ("within error", 0.5, 0.5)
    k, sig, rel = board.classify(1 + close / 2, 1.0, close / 10)
    assert k == "close" and math.isclose(sig, 5) and math.isclose(rel, close / 2)
    assert board.classify(1 + 2 * close, 1.0, close / 10)[0] == "missed"
    assert board.classify(2.0, 2.0, 0.0)[0] == "within error" and board.classify(2.0, 2.0, 0.0)[1] is None
    assert board.classify(2 * (1 + close / 2), 2.0, None)[0] == "close"
    with config.override(scoreboard_close=close / 10):
        assert board.classify(1 + close / 2, 1.0, close / 10)[0] == "missed"


# ---------------------------------------------------------------------------------------------------- how close
# Facts about the board's deviations (15 Dec), not targets: the target, every entry within its measured error, stays
# the expected failure of its data set above. These say how close the package comes where it is not within error, by
# the board's own rows, so the papers tie their sentences to deviation_summary.

def test_the_chart_gives_iaeas_bindings_to_a_median_deviation_under_a_fifth_of_a_per_cent() -> None:
    """The cluster chart (observer.nuclei.chart.binding: two fitted numbers, helium-4 and the deuteron measured) against every
    IAEA binding it is compared with: a median relative deviation under 0.2 per cent; over nine in ten within 1 per
    cent and over two in five within 0.1 per cent (today 0.13 per cent; 2387 and 1059 of 2539). The summary is the
    rows' own: their count and their median."""
    board = _board()
    s = board.deviation_summary("IAEA", (board.CHART_LAW,))
    rows = [r for r in board.table() if r.dataset == "IAEA" and r.function == board.CHART_LAW]
    assert s["count"] == len(rows) == len(NM.ground_states()) - 1                      # helium-4 is the unit, an input
    rel = sorted(abs(r.relative) for r in rows)
    assert math.isclose(s["median"], (rel[(len(rel) - 1) // 2] + rel[len(rel) // 2]) / 2)
    assert s["unit"] == "MeV" and s["rms"] > 0
    assert s["median"] < 2e-3, s
    wide, narrow = s["within"]
    assert s["bands_percent"] == (1, 0.1)
    assert wide == sum(x <= 1e-2 for x in rel) and narrow == sum(x <= 1e-3 for x in rel)
    assert wide > 0.9 * s["count"] and narrow > 0.4 * s["count"], s


def test_the_lens_gives_nists_hydrogen_levels_to_parts_in_a_million() -> None:
    """Dirac's levels through the lens (modem.projection.lens.level_speed and seen_binding; alpha put in, the reduced mass from
    the PDG) against every hydrogen level NIST lists that the lens names, the ionization limit with them: every one
    within 10^-5, the median under 3 parts in a million (today 2.5e-6 on 66, the largest 3.3e-6; the rms, 0.27 cm^-1,
    is the ground's Lamb shift, no term of the lens; observer.atoms.lamb adds it at leading order)."""
    board = _board()
    s = board.deviation_summary("NIST", board.HYDROGEN_LAWS, kinds=("H I",))
    rows = [r for r in board.table() if r.dataset == "NIST" and r.key[0] == "H I" and r.function in board.HYDROGEN_LAWS]
    assert s["count"] == len(rows) and s["unit"] == "cm^-1"
    assert s["median"] < 3e-6 and s["largest"] < 1e-5, s
    assert s["within"][1] == s["count"]


def test_the_scoreboards_hydrogen_levels_keep_their_digits_to_a_hertz() -> None:
    """Run 2709. All 66 NIST H I levels (65 bound levels above the ground as the lens's mu (sech y_1 - sech y_n) plus the
    ionization energy mu (1 - sech y_1)) agree with the same law evaluated to 50 digits (mpmath) at the same speeds u
    to better than 1 Hz; read as mu (sech y_n - sech y_1) they lost 10 to 19 kHz (run 2708)."""
    import re
    from fractions import Fraction
    import mpmath
    from physics import config
    from physics.observer import si
    from physics.data import codata
    from physics.modem.projection import lens
    board = _board()
    hz_ev = codata.value("Planck constant in eV/Hz")[0]
    hz_cm = hz_ev * si.convert(1, "eV", "cm^-1")
    mu, alpha = board._hydrogen_mu_ev(), float(config.get("alpha_em"))
    levels = []
    for r in AM.nist_levels("H I"):
        c, J, v = r["config"], r["J"], r["level"]
        m = re.fullmatch(r"(\d+)[spdfghik]", c)
        if c != "1s" and m and J and not math.isnan(v.x):
            levels.append((int(m.group(1)), float(Fraction(J))))
    assert len(levels) == 65
    with mpmath.workdps(50):
        e = lambda n, j: mpmath.mpf(mu) * mpmath.sqrt(1 - mpmath.mpf(lens.level_speed(n, j, alpha)) ** 2)
        assert abs(float(board._hydrogen_ionization_ev() - (mu - e(1, 0.5)))) < hz_ev
        for n, j in sorted(set(levels)):
            exact = (e(n, j) - e(1, 0.5)) * mpmath.mpf(si.convert(1, "eV", "cm^-1"))
            assert abs(float(board._hydrogen_level_cm(n, j) - exact)) < hz_cm, (n, j, float(
                board._hydrogen_level_cm(n, j) - exact) / hz_cm)


def test_the_lamb_shift_brings_nists_hydrogen_levels_to_parts_in_ten_billion() -> None:
    """Runs 2703, 2704. Beside the lens: the lens with what it leaves out (observer.atoms.lamb.level_shift; HYDROGEN_QED_LAWS):
    the two-body recoil, the Lamb shift of every level with the reduced mass as CODATA carries it, its next order on
    s levels, two loops, alpha (Z alpha)^6, the muon's pairs, Salpeter's recoil and the radiative recoil, the proton's
    size; the scale alpha^2 m_e/2 from alpha and m_e (config hydrogen_scale). Against the same 66 rows the rms falls
    from the ground's Lamb shift (0.27 cm^-1) to 1.3e-5 cm^-1, the median from 2.5e-6 to 1.28e-11 (the largest
    4.9e-10, 5d), and 33 of 66 come within NIST's error (run 2703: 27; run 2704: 31, before the levels kept their
    digits, run 2709); the target, every row, stays in test_binding.
    Pure numerics (47.9 s cold): QED Lamb-shift and Bethe-logarithm evaluations across 66 NIST H I levels."""
    board = _board()
    s = board.deviation_summary("NIST", board.HYDROGEN_QED_LAWS, kinds=("H I",))
    lens = board.deviation_summary("NIST", board.HYDROGEN_LAWS, kinds=("H I",))
    assert s["count"] == lens["count"] == 66 and s["unit"] == "cm^-1"
    assert s["rms"] < 2e-5 < 0.2 < lens["rms"], (s, lens)
    assert s["median"] < 3e-11 and s["largest"] < 6e-10, s
    rows = [r for r in board.nist_hydrogen_rows(with_lamb=True) if r.sigma is not None]
    assert sum(abs(r.sigma) <= 1 for r in rows) >= 33


def test_dataset_summary_matches_full_summary() -> None:
    """Guard: dataset_summary(ds) computes one data set's class counts from _rows(ds) alone and agrees exactly with
    summary()[ds] for every data set."""
    board = _board()
    full = board.summary()
    for ds in DATASETS:
        assert board.dataset_summary(ds) == full[ds], ds


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
