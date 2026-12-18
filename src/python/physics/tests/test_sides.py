"""The sides of the modem in the code (physics.sides, run 2426): experiments that keep the split clean."""
from __future__ import annotations

import os
import sys

from physics import config, sides
from physics.tests.targets import expected_failure, run_module


def test_every_core_package_has_its_side() -> None:
    assert [sides.side(m) for m in ("physics.math.e8.en", "physics.machine.chronon", "physics.math.kind", "physics.modem.modem",
                                    "physics.modem.stack.frame", "physics.observer.spacetime", "physics.observer", "physics.observer.universe",
                                    "physics.observer.particles.masses", "physics.observer.nuclei.seesaws", "physics.config", "physics.bus")] == [
        "math", "machine", "math", "modem", "modem", "space-time", "observer", "universe", "application",
        "application", "settings", "bus"]
    assert not sides.reads(sides.modules()["physics.bus"]), "the bus reads nothing"


def test_no_side_reads_the_wrong_way_beyond_its_listed_debts() -> None:
    """Every wrong-way read is a listed debt, and every listed debt is still there (a paid one is struck off)."""
    found = sides.wrong_way()
    assert found <= set(sides.DEBTS), sorted(found - set(sides.DEBTS))
    assert set(sides.DEBTS) <= found, sorted(set(sides.DEBTS) - found)


def test_the_observer_space_time_and_universe_owe_nothing() -> None:
    """The sides hydrogen runs on: the observer and space-time read no machine, the universe no application."""
    assert not any(sides.side(m) in ("observer", "space-time", "universe") for m, _ in sides.wrong_way())


FOUR = ("math", "machine", "modem", "observer")
SHARED = {"__init__.py", "config.py", "bus.py", "cache.py", "frozen.py", "sides.py", "data", "tests", "__pycache__"}


def _outside_the_four() -> list[str]:
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    return sorted(f for f in os.listdir(root) if f not in SHARED and f not in FOUR
                  and (f.endswith(".py") or os.path.isdir(os.path.join(root, f))))


def test_the_package_root_is_split_four_ways() -> None:
    """The owner, 16 Dec: "at the root of the package, we should have it split 3 ways: machine, modem, and observer ... and
    maybe math." The sides of physics.sides become folders: physics/math (E8 and the counts), physics/machine (E8
    ticking), physics/modem (E9: translation), physics/observer/__init__ (spacetime at E12, the dictionary, everything named and
    measured); only what every side shares stays at the root (config, the bus, the cache, the frozen values, the sides' own map, the
    data and the tests)."""
    assert not _outside_the_four()


def _meetings_in_the_machine() -> list[str]:
    import ast
    root = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "machine")
    found = []
    for f in sorted(os.listdir(root)):
        if not f.endswith(".py"):
            continue
        tree = ast.parse(open(os.path.join(root, f)).read())
        for n in ast.walk(tree):
            if isinstance(n, (ast.FunctionDef, ast.ClassDef)) and "meet" in n.name.lower():
                found.append(f"machine/{f}:{n.name}")
            elif isinstance(n, ast.ImportFrom) and any("meet" in a.name.lower() for a in n.names):
                found.append(f"machine/{f}: imports " + ", ".join(a.name for a in n.names if "meet" in a.name.lower()))
    return found


def test_the_machine_only_ticks() -> None:
    """The owner, 16 Dec: the machine only ticks, and every meeting is the modem's ("It is a strong statement, but we should
    take it very seriously and put it in code and to the test"). The bracket [E_a, E_b] is math; finding two chronons
    at one place is the modem's (places are the modem's); the event is the observer's. So no module of physics/machine
    defines a meeting or reads one: the machine is the tick, the chronons and the holons. Reached in run 2743: the raster,
    the chronons and the screen only tick (advance, retreat); their meetings are modem.screen.raster_meetings, modem.screen.chronon_meetings
    and modem.screen.quasicrystal_meetings, the light of a meeting modem.screen.meeting_rule and modem.screen.meeting, the bracket's meetings
    modem.screen.meetings."""
    assert not _meetings_in_the_machine()


def _hinge_words() -> list[str]:
    """files of the package and the papers that still say 'hinge', a working word from before the modem had its parts"""
    import re
    pkg = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    repo = os.path.dirname(os.path.dirname(os.path.dirname(pkg)))
    found = []
    for top, exts in ((pkg, (".py",)), (os.path.join(repo, "paper"), (".tex",))):
        for d, _, fs in os.walk(top):
            if "__pycache__" in d:
                continue
            for f in fs:
                path = os.path.join(d, f)
                if f.endswith(exts) and os.path.abspath(path) != os.path.abspath(__file__):
                    n = len(re.findall(r"hinge", open(path, encoding="utf-8").read(), re.I)) + ("hinge" in f)
                    if n:
                        found.append(f"{os.path.relpath(path, repo)}:{n}")
    return sorted(found)


@expected_failure(lambda: f"'hinge' in {len(_hinge_words())} files: " + ", ".join(_hinge_words()[:12]) + " ...")
def test_no_working_word_hinge() -> None:
    """The owner, 16 Dec: "What is the hinge? ... this was one of the words we used for parts of the modem before we knew the
    modem and its parts. So why does it creep back in? It's not a physics term." In the package the hinge is one point of
    the projection, u = -1/4 (omega = 3/8, alpha = 5/8), where the couplings are read before they run: the matching point
    of the modem. Target: the package and the papers say it in the modem's words and standard ones, never 'hinge'."""
    assert not _hinge_words()


def test_the_reading_point_is_priced_or_derived() -> None:
    """The point u = -1/4 on the projection carries alpha_em = 1/128, alpha_W = 1/30, alpha_s = 1/10, sin^2 = 15/64 and
    alpha_G = 2^-127 x 1/128. Rule 4: a put-in lives in config with its price. Target: it is read from config (or from a
    tested law), and no module defines it as a bare Fraction(-1, 4). Reached in run 2753: u = 2 omega - 1 with omega the
    full-symmetry weak angle 3/8 computed on E8's roots (modem.projection.reading_point); the identification is config
    "reading_share" (a put-in, priced); tests/modem/projection/test_reading_point.py guards every copy."""
    from physics.observer.matter.thermo import modem_information as MI
    from physics.modem.projection import reading_point as R
    import inspect
    src = inspect.getsource(MI)
    assert "HINGE_U = Fraction(-1, 4)" not in src
    assert R.reading_point() == 2 * R.unified_weak_angle() - 1 and config.setting("reading_share").kind in ("put in", "ansatz")


_TRIVIAL = {"Fraction(0)", "Fraction(1)", "Fraction(-1)", "Fraction(0, 1)", "Fraction(1, 1)", "Fraction(-1, 1)"}


def _fractions_typed_off_the_machine() -> list[str]:
    """every Fraction built from literals (other than 0 and 1) in a module that is not math, machine or modem"""
    import ast
    found = []
    for m, path in sorted(sides.modules().items()):
        if sides.side(m) in ("math", "machine", "modem", "bus") or m == "physics.config":
            continue
        for n in ast.walk(ast.parse(open(path, encoding="utf-8").read())):
            if (isinstance(n, ast.Call) and getattr(n.func, "id", getattr(n.func, "attr", None)) == "Fraction"
                    and n.args and all(isinstance(a, (ast.Constant, ast.UnaryOp)) for a in n.args)
                    and ast.unparse(n) not in _TRIVIAL):
                found.append(f"{m}:{n.lineno}:{ast.unparse(n)}")
    return found


@expected_failure(lambda: f"{len(_fractions_typed_off_the_machine())} fractions typed off the machine side: "
                  + "; ".join(_fractions_typed_off_the_machine()[:10]) + " ...")
def test_fractions_are_born_on_the_machine_side() -> None:
    """The owner, 16 Dec: "Fraction are machine side. Thermo is observer side. This should have been a red flag." Exact numbers
    are born in math, the machine and the modem; the observer, space-time, the dictionary and the applications read
    them, by name, from there (or from config, with a price). A Fraction typed on their side is a put-in hiding, as
    u = -1/4 hid in thermo. Target: none is left (0 and 1 aside)."""
    assert not _fractions_typed_off_the_machine()


def _names_temperature(side: str) -> list[str]:
    import re
    root = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), side)
    pat = re.compile(r"k_B|kelvin|\bkT\b|Boltzmann constant")
    found = []
    for d, _, files in os.walk(root):
        for f in files:
            if f.endswith(".py"):
                path = os.path.join(d, f)
                found += [f"{os.path.relpath(path, root)}:{i}" for i, line in enumerate(open(path), 1) if pat.search(line)]
    return found


def test_the_machine_counts_bits_and_names_no_temperature() -> None:
    """Target (run 2769, 16 Dec: "our machine is a bit machine"): the machine and the modem count bits and need
    no k_B, no kelvin, no k T anywhere; k_B is the observer's, where temperature is named (eps = k_B T ln 2), and the
    Settings that carry it (k_B, Landauer's heat) are used by the observer alone."""
    assert not _names_temperature("machine") and not _names_temperature("modem"), \
        _names_temperature("machine") + _names_temperature("modem")
    for name in ("k_B", "law_landauer_heat"):
        assert all(u.startswith("observer.") for u in config.setting(name).used_by), config.setting(name).used_by


# ---------------------------------------------------------------------------- math reads nothing of physics (18 Dec)

_CONFIG_READS = ("get", "setting", "set", "override", "number_class", "reset")


def _settings_read(path: str) -> set[str]:
    """The config settings a source file reads by name (config.get, config.setting, config.override(name=...), ...);
    '?' for a read whose name is not written as a literal (config.DEFAULTS[...], config.get(x))."""
    import ast
    out: set[str] = set()
    for n in ast.walk(ast.parse(open(path, encoding="utf-8").read())):
        if isinstance(n, ast.Attribute) and isinstance(n.value, ast.Name) and n.value.id == "config":
            if n.attr in ("DEFAULTS", "SETTINGS"):
                out.add("?")
        if not (isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute) and isinstance(n.func.value, ast.Name)
                and n.func.value.id == "config" and n.func.attr in _CONFIG_READS):
            continue
        if n.func.attr == "override":
            out |= {k.arg if k.arg else "?" for k in n.keywords}
        elif n.args:
            a = n.args[0]
            out.add(a.value if isinstance(a, ast.Constant) and isinstance(a.value, str) else "?")
    return out


def _not_given(names: set[str]) -> list[str]:
    return sorted(s for s in names if s == "?" or s not in config.DEFAULTS or config.setting(s).kind != "given")


def _math_reads_not_given() -> list[str]:
    """every math module's read of a setting that is not given"""
    return [f"{m}: {s}" for m, path in sorted(sides.modules().items()) if sides.side(m) == "math"
            for s in _not_given(_settings_read(path))]


def _ledger_math_users() -> list[str]:
    """every ledger entry (config's used_by) naming a math user of a setting that is not given"""
    return [f"{s.name} ({s.kind}): {u}" for s in config.SETTINGS.values() if s.kind != "given"
            for u in s.used_by if u == "math" or u.startswith("math.")]


def _math_test_modules() -> dict[str, str]:
    root = os.path.join(os.path.dirname(os.path.abspath(__file__)), "math")
    out = {}
    for d, dns, fs in os.walk(root):
        dns[:] = [x for x in dns if x != "__pycache__"]
        for f in fs:
            if f.endswith(".py") and f != "__init__.py":
                rel = os.path.relpath(os.path.join(d, f), root)[:-3].replace(os.sep, ".")
                out[f"physics.tests.math.{rel}"] = os.path.join(d, f)
    return out


def _math_tests_off_math() -> list[str]:
    """every test module under tests/math that imports another side (machine, modem, observer, space-time, the
    dictionary, the data, an application) or reads a setting that is not given"""
    found = []
    for m, path in sorted(_math_test_modules().items()):
        for r in sorted(sides.reads(path)):
            if r.startswith("physics.tests."):
                ok = r == "physics.tests.targets" or r.startswith("physics.tests.math")
            else:
                ok = sides.side(r) in ("math", "settings", "bus")
            if not ok:
                found.append(f"{m.removeprefix('physics.tests.')}: imports {r}")
        found += [f"{m.removeprefix('physics.tests.')}: reads {s}" for s in _not_given(_settings_read(path))]
    return found


def test_math_reads_no_other_side() -> None:
    """Target (the owner, 17 Dec: "we can remove all our code from there at some point and just be based on pure math";
    18 Dec, on run 2785: "How does math know about particles? Yeah, some physics does sit in the math package"): the
    math side (physics.math: E8, its lattice and series, the bracket, the counts, a root's kind) reads nothing of
    physics but math. No module of physics/math imports the machine, the modem, space-time, the observer or the
    dictionary, and no debt in sides.DEBTS leaves physics.math."""
    out = sorted(d for d in set(sides.DEBTS) | sides.wrong_way() if sides.side(d[0]) == "math")
    assert not out, out


def test_math_reads_only_given_settings() -> None:
    """Target: a math module reads no setting but a given one (rule 4, physics.sides: math "reads nothing of physics
    but math"; a given is an exchange rate such as the full turn, read by alphabet.turn). Every put-in, interpretation,
    numerics, borrowed law or ansatz is read on the machine's, the modem's or the observer's side. Reached 18 Dec: the
    ring place set aside is passed to math.kind.invariants.lepton by its callers (modem.coincidence,
    modem.interaction), the Goldstone count with its alpha(0) budget is observer.particles.goldstones."""
    out = _math_reads_not_given()
    assert not out, out


@expected_failure(lambda: "the ledger still names math users: " + "; ".join(_ledger_math_users()) + ". The cube "
                  "(math.cube) holds the textbooks' law forms with hbar, G, k_B and the kelvin, a borrowed setting, "
                  "and math.tree, modem.twos and modem.modulation.mass_scale read it: moving it to the observer, "
                  "where k_B is named, makes the modem read an application, so it waits for a decision on where the "
                  "cube of constants stands (or for the law forms derived)")
def test_the_ledger_names_no_math_user_of_a_setting() -> None:
    """Target (18 Dec, "some physics does sit in the math package"): the ledger (config's used_by) names no user on
    the math side of a setting that is not given: no put-in, interpretation, numerics, borrowed law or ansatz is used
    by physics/math, so the math side is pure mathematics, removable in the end as the machine's code is."""
    out = _ledger_math_users()
    assert not out, out


def test_math_tests_test_math_only() -> None:
    """Target (run 2785, the ledger fuzzed: changing the tick's settings, reflection_order and tick_element, or the
    modem's, weak_per_day, reading_share and mass_angle, turned 102 tests under tests/math red): a test of the math
    side tests math. No test module under physics/tests/math imports the machine, the modem, the observer (with
    space-time and the dictionary) or the data, or reads a setting that is not given; a test that checks the tick, a
    day sum or a name stands under tests/machine, tests/modem or tests/observer."""
    out = _math_tests_off_math()
    assert not out, out


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
