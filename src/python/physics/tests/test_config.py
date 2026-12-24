"""Tests for physics.config ledger (given, put in, interpretation, borrowed, found) and module enforcement.

Run directly: .venv/bin/python -m physics.tests.test_config
"""
from __future__ import annotations

import ast
import importlib
from pathlib import Path
import subprocess
import sys

from physics import config

SLOW: list[str] = []


def test_config_ledger_kinds_and_cli() -> None:
    """All 6 ledger kinds validate, found_by resolves to real test functions, and --ledger CLI works."""
    counts = config.counts_by_kind()
    assert set(counts.keys()) == {"given", "put in", "interpretation", "numerics", "borrowed", "found", "ansatz"}
    assert sum(counts.values()) == len(config.SETTINGS)
    assert counts["numerics"] >= 5
    assert counts["borrowed"] + counts["found"] >= 10  # a law moves from borrowed to found; none is dropped
    assert counts["found"] >= 2

    for s in config.borrowed_laws():
        assert s.kind == "borrowed"
        assert len(s.to_find.strip()) > 10, s.name
        assert len(s.used_by) >= 1, s.name

    for s in config.found_laws():
        assert s.kind == "found"
        assert "." in s.found_by, s.found_by
        mod_short, fn_name = s.found_by.rsplit(".", 1)
        mod = importlib.import_module(f"physics.tests.{mod_short}")
        fn = getattr(mod, fn_name)
        assert callable(fn)

    proc = subprocess.run(
        [sys.executable, "-m", "physics.config", "--ledger"],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stderr
    assert "Counts by kind:" in proc.stdout
    assert "Borrowed laws" in proc.stdout
    assert "to_find :" in proc.stdout
    assert "Found laws" in proc.stdout


def test_every_module_using_borrowed_law_lists_it() -> None:
    """Every physics module referencing or using a borrowed/found law declares matching BORROWED_LAWS."""
    pkg_dir = Path(config.__file__).resolve().parent
    law_entries = [s for s in config.SETTINGS.values() if s.kind in ("borrowed", "found")]

    expected_by_mod: dict[str, set[str]] = {}
    for s in law_entries:
        for ref in s.used_by:
            mod_name = ref.rsplit(".", 1)[0]      # the module's path under physics, e.g. data.nist
            expected_by_mod.setdefault(mod_name, set()).add(s.name)

    py_files = sorted(p for p in pkg_dir.rglob("*.py") if "tests" not in p.parts)
    for p in py_files:
        rel = p.relative_to(pkg_dir).with_suffix("")
        mod_name = ".".join(rel.parts[:-1] if rel.name == "__init__" else rel.parts)
        if not mod_name:
            continue
        mod = importlib.import_module(f"physics.{mod_name}")
        declared = getattr(mod, "BORROWED_LAWS", None)
        expected = expected_by_mod.get(mod_name, set())
        if expected:
            assert declared is not None, f"physics.{mod_name} uses {sorted(expected)} but has no BORROWED_LAWS"
            assert set(declared) == expected, (
                f"physics.{mod_name}.BORROWED_LAWS={set(declared)} != expected {expected}"
            )
        elif declared is not None:
            assert len(declared) == 0, f"physics.{mod_name} declares {declared} not listed in config"

        # Source/AST audit: concrete calls/definitions of borrowed physics must be declared
        src = p.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(p))
        names_in_ast = {
            node.id for node in ast.walk(tree) if isinstance(node, ast.Name)
        } | {
            node.attr for node in ast.walk(tree) if isinstance(node, ast.Attribute)
        } | {
            node.name for node in ast.walk(tree) if isinstance(node, ast.FunctionDef)
        }
        decl_set = set(declared or ())

        required_rules: list[tuple[str, str]] = [
            ("eigsh", "law_the_thread"),
            ("maxent_from_mean", "law_maxent_boltzmann"),
            ("electric_potential", "law_electric_charges"),
            ("fk_propagate_exact", "law_the_thread"),
            ("sorkin_I3", "law_born_rule"),
            ("light_bending", "law_geodesic_metric"),
            ("landauer_heat", "law_landauer_heat"),
        ]
        for sym, law_name in required_rules:
            if sym in names_in_ast and mod_name != "config":
                assert law_name in decl_set, (
                    f"physics.{mod_name} references {sym!r} but omits {law_name!r} from BORROWED_LAWS"
                )



def test_every_modules_put_ins_are_plain_sentences() -> None:
    """24 Dec: a module that says what it puts in (PUT_IN) says it as a tuple of sentences, nothing twice"""
    pkg = Path(config.__file__).resolve().parent
    seen = 0
    for p in sorted(pkg.rglob("*.py")):
        if "tests" in p.parts or "PUT_IN" not in p.read_text(encoding="utf-8"):
            continue
        mod = importlib.import_module("physics." + ".".join(p.relative_to(pkg).with_suffix("").parts))
        said = getattr(mod, "PUT_IN", None)
        if said is None:
            continue
        seen += 1
        assert isinstance(said, tuple) and all(isinstance(x, str) and x.strip() for x in said), mod.__name__
        assert len(set(said)) == len(said), mod.__name__
    assert seen > 100


def test_every_put_in_has_its_price() -> None:
    """13 Dec: every put-in or given number carries a class (whole, rational, algebraic, modem, measured, switch); its
    value matches the closed form claimed; every measured real names its machine number and the record of the modem's
    gap; the machine's modules receive no modem or measured number. The count of measured reals is the score."""
    import math
    from fractions import Fraction
    CHART = ("helium4_binding", "deuteron_binding", "chart_pair", "chart_count")   # the borrowed cluster chart: no machine number yet
    numeric = [s for s in config.DEFAULTS.values() if s.kind in ("put in", "given")]
    for s in numeric:
        assert s.name in config.PRICES, f"{s.name} has no price"
    for name, c in config.PRICES.items():
        s = config.DEFAULTS[name]
        assert c.number in config.NUMBER_CLASSES, name
        if c.number in ("whole", "rational"):
            ok = isinstance(c.exact, (int, Fraction, tuple)) and (s.value == c.exact if not isinstance(c.exact, Fraction)
                                                                  else abs(float(s.value) - float(c.exact)) == 0)
            assert ok, f"{name}: {s.value!r} is not the {c.number} {c.exact!r}"
            if isinstance(c.exact, tuple):
                assert all(isinstance(v, int) for v in c.exact), name
        if c.number in ("algebraic", "modem"):
            assert math.isclose(s.value, c.exact, rel_tol=1e-15), f"{name}: {s.value} is not {c.form}"
        if c.number == "measured":
            assert c.record, f"{name}: a measured real must name its record"
            assert c.machine is not None or name in CHART, f"{name}: a measured real must name its machine number"
        if c.number in ("modem", "measured"):
            assert not any(u == m or u.startswith(m + ".") for u in s.used_by for m in config.MACHINE_MODULES), f"{name} reaches the machine"
    assert config.measured_reals() == ["alpha_em", "helium4_binding", "deuteron_binding", "chart_pair", "chart_count",
                                       "mass_ratio_mp_me"]


SWEEP_16_DEC = {     # the sweep of the put-ins (16 Dec): each Setting's true kind
    "given": ("alpha_em", "mass_ratio_mp_me", "helium4_binding", "deuteron_binding", "hydrogen_scale"),
    "borrowed": ("lamb_form_factor_slope", "lamb_anomalous_moment", "lamb_next_order", "lamb_two_loop_kallen_sabry",
                 "lamb_two_loop_slope", "lamb_two_loop_moment", "white_dwarf_helium_layer",
                 "white_dwarf_hydrogen_layer", "spinning_exterior"),
    "numerics": ("a_B", "g", "electric_coupling", "fk_alpha", "shell_drop", "phase_window_radius_sq",
                 "cut_and_project_window", "cut_and_project_radius", "boltzmann_day_period", "jaynes_1s_target",
                 "place_order"),
    "interpretation": ("ring_place_set_aside",),
    "put in": ("mass_angle", "reflection_order", "strong_per_day", "nucleon_spin_split", "chart_pair", "chart_count",
               "chart_closures", "chart_layer", "chart_inner", "chart_inner_range", "chart_odd", "chart_left_out",
               "chart_push", "chart_bit_positions", "chronons_meeting", "meeting_rules", "meeting_by_demodulation", "meeting_weights", "place_merge", "link_order", "joins_keep",
               "modem_placement", "lens_plane", "net_potential", "coulomb_attraction", "echo_surface_links"),
}


def test_the_sweep_gives_each_put_in_its_kind() -> None:
    """16 Dec: the 54 put-ins swept, each given its true kind (the ansätze are test_ansatze's): measured values read
    from physics.data are given; a published coefficient or form (Bethe's and Kallen and Sabry's brackets, the
    Montreal models' layers, Kerr's exterior) is borrowed, with what would find it; a resolution of the net, a
    window, a threshold of a reading, or an order that gives the same amplitudes is numerics; which ring place the
    families leave out (every one gives the same counts) is an interpretation. The rest stay put-ins: the two fitted
    numbers of the chart say so. Every value is kept and every number keeps its price."""
    for kind, names in SWEEP_16_DEC.items():
        for name in names:
            assert config.setting(name).kind == kind, (name, config.setting(name).kind, kind)
            assert name in config.PRICES, name
    for name in SWEEP_16_DEC["borrowed"]:
        assert len(config.setting(name).to_find) > 10, name
    for name in ("chart_pair", "chart_count"):
        assert "fitted" in config.setting(name).meaning, name


TYPED_ALLOWED: dict[str, str] = {}    # "path value": why a literal near a CODATA value is the model's own number


def test_put_ins_and_constants_live_in_config() -> None:
    """14 Dec: every put-in number sits in config, where the user can see and turn it; a module flagged PUT IN reads
    config; no measured constant is typed into the package or its tests (CODATA's values come from physics.data.codata).
    A literal of seven or more significant digits is caught within 1e-8 of any CODATA value at any decimal prefix
    (eV, keV, MeV, GeV; m^-1 and cm^-1; m and fm), so CODATA's rows in eV, MeV and m^-1 also catch their values in
    the other prefixes (the Hartree's 219474.63 cm^-1 is its 2.19474631e7 m^-1). A model's number that falls near a
    constant goes on TYPED_ALLOWED with its reason. The measured transitions of physics.data.codata_transitions
    (CODATA 2022's Table XI) are scanned the same way."""
    import ast, math, os, re
    from physics.data import codata
    for name in ("strong_per_day",):
        assert config.setting(name).kind == "put in" and name in config.PRICES, name
    for name in ("gravity_halvings", "weak_per_day", "universe_combinations"):   # ansätze since 16 Dec, still in config with a price
        assert config.setting(name).kind == "ansatz" and name in config.PRICES, name
    root = os.path.dirname(os.path.abspath(config.__file__))
    files = [os.path.join(d, f) for d, _, fs in os.walk(root) if "/tests" not in d for f in fs if f.endswith(".py")]
    flagged = [f for f in files if "PUT IN" in open(f).read() and f != config.__file__
               and "config.get(" not in open(f).read()]
    assert flagged == [], [os.path.relpath(f, root) for f in flagged]
    from physics.data import codata_transitions        # the measured transitions (run 2708): typed copies caught too
    known = {abs(v) for v in [codata.value(q)[0] for q in codata.table()] + [t.value for t in codata_transitions.rows()]
             if v and len(re.sub(r"[^0-9]", "", f"{v:.12g}").strip("0")) >= 7}
    digits = lambda x: len(re.sub(r"[^0-9]", "", repr(x).split("e")[0]).strip("0"))
    near = lambda x: any(abs(x / (k * 10.0 ** round(math.log10(x / k))) - 1) < 1e-8 for k in known)
    typed = []
    for f in [os.path.join(d, f) for d, _, fs in os.walk(root) for f in fs if f.endswith(".py")]:
        for n in ast.walk(ast.parse(open(f).read())):
            if isinstance(n, ast.Constant) and type(n.value) in (int, float) and n.value and digits(n.value) >= 7:
                if near(abs(n.value)) and f"{os.path.relpath(f, root)} {n.value!r}" not in TYPED_ALLOWED:
                    typed.append(f"{os.path.relpath(f, root)}:{n.lineno} {n.value!r}")
    assert typed == [], typed


def test_every_setting_is_read() -> None:
    """15 Dec: a Setting that nothing reads is a number nobody watches. Every Setting's name (or an alias of it) is
    read somewhere in the package outside config.py: as a string (config.get("name"), config.setting("name"), a
    BORROWED_LAWS entry) or as a keyword (config.override(name=...))."""
    import ast, os
    root = os.path.dirname(os.path.abspath(config.__file__))
    seen: set[str] = set()
    for d, _, fs in os.walk(root):
        for f in fs:
            p = os.path.join(d, f)
            if not f.endswith(".py") or p == os.path.abspath(config.__file__):
                continue
            for n in ast.walk(ast.parse(open(p).read())):
                if isinstance(n, ast.Constant) and isinstance(n.value, str):
                    seen.add(n.value)
                elif isinstance(n, ast.keyword) and n.arg:
                    seen.add(n.arg)
    names = {a: c for a, c in config._ALIASES.items()}
    read = {names.get(n, n) for n in seen}
    unread = sorted(n for n in config.DEFAULTS if n not in read)
    assert unread == [], f"Settings nothing reads: {unread}"


def test_an_override_gives_back_what_was_there() -> None:
    """18 Dec: an override of a fraction of the turn (g, mass_angle, ...) put back a plain float, the value read at the
    turn of the moment. From then on the ledger differed from DEFAULTS for the rest of the process: the disk cache
    stood aside (physics.cache computes afresh off the defaults), and a later override of the turn no longer moved
    the setting. The override gives back the value itself; snapshot, changed_since and restore say and undo a change."""
    from physics import cache
    was = config.snapshot()
    try:
        config.reset()
        assert cache._is_default_state() and config.changed_since(config.snapshot()) == []
        of_turn = [k for k, d in config.DEFAULTS.items() if isinstance(d.value, config.OfTurn)]
        assert "g" in of_turn and "mass_angle" in of_turn, of_turn
        for k in of_turn:
            with config.override(**{k: 1.01 * float(config.get(k))}):
                assert config.changed_since(config.snapshot()) == []
                assert not cache._is_default_state()
            assert type(config.setting(k).value) is config.OfTurn, (k, type(config.setting(k).value))
            assert cache._is_default_state(), k
            with config.override(turn=1):                       # the setting still moves with the turn
                assert abs(config.get(k) - float(config.DEFAULTS[k].value.part)) < 1e-15, k
        before = config.snapshot()
        config.set("g", 0.5)
        config.set("meeting_weights", "wave")
        assert config.changed_since(before) == ["g", "meeting_weights"]
        config.restore(before)
        assert config.changed_since(before) == [] and cache._is_default_state()
    finally:
        config.restore(was)


if __name__ == "__main__":
    for name in sorted(n for n in globals() if n.startswith("test_")):
        globals()[name]()
        print(f"ok  {name}")
