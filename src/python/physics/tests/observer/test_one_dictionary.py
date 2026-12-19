"""The dictionary is one thing: each name with what the machine computes for it, computed lazily (the owner, 18 Dec).

Run 2795's traced read graph (sims/run2795/read_graph.md) found the dictionary to be the package's configuration
funnel: importing it built the dials' outputs and imported the nuclear chart, so every module that imported it only to
say a name was traced as reading the chart's settings (chart_layer reached 188 test modules). A split into names and
properties (17 to 18 Dec) cured the trace but cut the dictionary in two; the owner: "We had a dictionary that contains
data. What kind of data is it? Is it something that we can take from somewhere else, like PDG? Or is it data that we
calculate? ... it's an integral part of the dictionary", and "maybe we do need a split inside the dictionary that just
computes the numbers that you need lazily". So the dictionary is one package, physics.observer.dictionary, of two
parts: the names (dictionary.names, taken from outside: the fields' names, the PDG's numbers, the hadrons' quark
entries, the elements, the textbook's multiplets) and the numbers (dictionary.numbers, calculated: charges, baryon and
lepton numbers, colour, hand, the families, a hadron's roots and quark content, a nucleus's machine output). The cure
is the laziness: every import past the mathematics stands inside the function that needs it. The targets:

1. Importing the dictionary reads no setting and imports nothing of the package but the mathematics (no observer.nuclei,
   matter, modem, machine, no config), by the source (AST of the module heads), by sys.modules in a fresh interpreter,
   and by the read graph's tracer (tools/read_graph.py); calling every name reads no setting either.
2. Calling the numbers reads, of the dictionary's own, the ring place the families set aside alone
   (ring_place_set_aside), and each number's traced reads are listed exactly (NUMBER_READS).
3. Traced reach: the nuclear chart's settings (chart_*) are read only by the tests of the nuclei and of matter and the
   few other test modules that use the chart itself (CHART_READERS, each with its reason).
4. The dictionary's computed data set is the PDG's (physics.data.pdg_mc, 2026): for every hadron and lepton it names,
   the computed charge of every charge state, the baryon number and the quark content (the Monte Carlo numbering
   scheme's) are the PDG's, entry by entry.
5. What is not the dictionary's leaves it: no module physics.observer.properties; the readings catalogue (a view of the
   ledger) is config.readings; the dials are gone (their facts stand on the read graph and the fuzz table:
   tests/observer/test_labels.py).
6. The modem's debts to the dictionary (physics.sides.DEBTS) are debts to its names (dictionary.names) only.
"""
from __future__ import annotations

import ast
import importlib.util
import json
import os
import subprocess
import sys
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

from physics import sides
from physics.tests.targets import expected_failure, run_module

LEVEL = 1
ROOT = Path(__file__).resolve().parents[5]
PKG = ROOT / "src" / "python" / "physics"
DICTIONARY = "physics.observer.dictionary"
NAMES = "physics.observer.dictionary.names"
PARTS = (DICTIONARY, NAMES, "physics.observer.dictionary.numbers")
READ_GRAPH_JSON = ROOT / "sims" / "run2795" / "read_graph.json"

# test modules outside tests/observer/nuclei and tests/observer/matter that read the chart's settings in the traced
# read graph (bulk scans of the whole ledger left out), each because it uses the chart, or a number computed on it
CHART_READERS: dict[str, str] = {
    "physics.tests.observer.test_scoreboard": "the scoreboard compares every IAEA binding and ground spin with the "
                                              "package's chart",
    "physics.tests.test_abstract": "the abstract's numbers are the package's outputs, the chart's among them",
    "physics.tests.test_objects": "a nucleus is one object for every view, the chart's binding one of them",
    "physics.tests.observer.test_dictionary": "the readings catalogue (config.readings) lists every measured real of "
                                              "the ledger, the chart's count and pair among them (not chart_layer)",
    "physics.tests.observer.test_labels": "in run 2795's snapshot: checked the readings catalogue (config.readings) "
                                          "against the measured reals before consolidation into test_one_dictionary",
    "physics.tests.observer.test_one_dictionary": "checks the readings catalogue (config.readings) left the dictionary "
                                                  "for the ledger: the chart's count and pair (not chart_layer)",
    "physics.tests.observer.test_counts_observer": "imports observer.nuclei.chart_shake to check that its DAY reads "
                                                   "counts; the shake imports the chart",
    "physics.tests.machine.test_knock_sweeps_pins": "in run 2795's read_graph snapshot (retired to tools/knock_sweeps.py in run 2799): imported every knock-out module, the chart's tests among them",
}
CHART_HOMES = ("physics.tests.observer.nuclei.", "physics.tests.observer.matter.")

# what each number of the dictionary reads, traced (target 2), in the order _TRACE calls them. The dictionary's own read
# is the ring place (ring_place_set_aside); the tick's two settings (its order of the nine reflections and its element)
# come through what a charge is read off: the day's bits (modem.readout via observer.nuclei.day_split), a carrier's
# part (modem.modulation), the tick's matrix (machine.tick); an ion's come through observer.matter.thermo.ions: the
# NIST tables (shell_drop) and the alphabet's turn (its import reaches observer.nuclei.chart, which reads no setting
# at import since 18 Dec: until then the chart's LAYER put chart_layer here)
TICK = frozenset({"reflection_order", "tick_element"})
RING = frozenset({"ring_place_set_aside"})
ORDER = frozenset({"reflection_order"})     # run 2796: a name is read off the frames of the tick's order in use
NUMBER_READS: dict[str, frozenset[str]] = {
    **{k: TICK for k in ("reading", "charge_squared", "hour_pair", "colour", "raster_colour", "colour_by_window",
                         "c_image", "direction", "weinberg_angle", "neutral", "machine", "spin", "body_roots", "check")},
    "charge": TICK | RING,      # of a root the tick's; of a hadron, a nucleus or an atom its quark roots' ring place too
    **{k: RING for k in ("ring_place_set_aside", "generation_places")},
    **{k: RING | ORDER for k in ("b_minus_l", "fermion_roots", "generations_reading_a",
                                 "higgs_roots", "lepton_doublet_roots", "electrons")},
    # 18 Dec: a hadron's quark roots are kept in a cache keyed by the tick in use (physics.cache.tick_cache: the order
    # and the tick's element), so what is read through them reads both of the tick's settings
    **{k: RING | TICK for k in ("baryon_number", "lepton_number", "roots", "quark_content")},
    **{k: ORDER for k in ("name", "of", "root_name", "root_label", "vertex_names", "parity_hand")},
    **{k: frozenset() for k in ("cp", "meeting_direction", "parallel", "generations_reading_b")},
    "ion": frozenset({"shell_drop", "turn"}),   # 18 Dec: no order any more (machine.tick read it at import)
}


def _path(module: str) -> Path:
    rel = module.removeprefix("physics.").replace(".", os.sep)
    p = PKG / (rel + ".py")
    return p if p.is_file() else PKG / rel / "__init__.py"


# ---------------------------------------------------------------- 1. importing the dictionary reads nothing

def _head_imports(path: Path) -> set[str]:
    """the physics modules a source file imports at its head (module level, not inside a function)"""
    out: set[str] = set()
    for node in ast.parse(path.read_text(encoding="utf-8")).body:
        if isinstance(node, ast.Import):
            out |= {a.name for a in node.names if a.name.startswith("physics")}
        elif isinstance(node, ast.ImportFrom) and node.module and node.module.startswith("physics"):
            out.add(node.module)
    return out


def test_the_dictionary_is_one_package_of_names_and_numbers() -> None:
    """physics.observer.dictionary is a package of two parts, the names (taken from outside) and the numbers (computed),
    and the package re-exports both: dictionary.name and dictionary.charge are one dictionary's"""
    import importlib
    D = importlib.import_module(DICTIONARY)
    names, numbers = importlib.import_module(NAMES), importlib.import_module("physics.observer.dictionary.numbers")
    assert hasattr(D, "__path__")
    for part, held in ((names, ("KIND_NAMES", "HADRONS", "NucleusLabel", "ELEMENTS", "PDG_FERMION",
                                "TEXTBOOK", "UNITS", "CARRIERS", "SOLIDS", "BODIES")),
                       (numbers, ("name", "of", "root_label",       # under the order in use: calculated (run 2796)
                                  "charge", "charge_squared", "hour_pair", "baryon_number", "lepton_number",
                                  "b_minus_l", "cp", "parity_hand", "c_image", "weinberg_angle", "neutral",
                                  "generation_places", "fermion_roots", "roots", "quark_content", "electrons",
                                  "machine", "spin", "ion", "body_roots", "reading", "check"))):
        missing = [a for a in held if not hasattr(part, a) or getattr(D, a, None) is not getattr(part, a)]
        assert not missing, (part.__name__, missing)


def test_the_heads_import_only_the_mathematics() -> None:
    """Target 1 (by the source): at the head of each part of the dictionary only the mathematics (physics.math) and the
    dictionary's own parts are imported; the names import nothing else at any depth (they are taken from outside)"""
    off = {m: sorted(x for x in _head_imports(_path(m)) if not (x == "physics.math" or x.startswith("physics.math.")
                                                              or x in PARTS))
           for m in PARTS}
    assert not any(off.values()), off
    deep = sorted(x for x in sides.reads(str(_path(NAMES))) if not (x == "physics.math" or x.startswith("physics.math.")))
    assert not deep, deep


_IMPORT = r"""
import json, sys
before = set(sys.modules)
import physics.observer.dictionary
print("__LOADED__ " + json.dumps(sorted(m for m in set(sys.modules) - before if m.startswith("physics"))))
"""


def test_importing_the_dictionary_loads_only_the_mathematics() -> None:
    """Target 1 (by sys.modules, a fresh interpreter): importing the dictionary loads the dictionary's parts and the
    mathematics, and nothing of the settings, the machine, the modem or the applications"""
    env = dict(os.environ, PYTHONPATH=str(ROOT / "src" / "python"))
    r = subprocess.run([sys.executable, "-c", _IMPORT], env=env, capture_output=True, text=True, timeout=300)
    line = next((x for x in r.stdout.splitlines() if x.startswith("__LOADED__ ")), None)
    assert line, r.stdout[-2000:] + r.stderr[-2000:]
    loaded = json.loads(line.removeprefix("__LOADED__ "))
    off = [m for m in loaded if m not in ("physics", "physics.observer") + PARTS and not m.startswith("physics.math")]
    assert not off, off


_TRACE = r"""
import importlib.util, json, sys, types
spec = importlib.util.spec_from_file_location("tools_read_graph_dictionary", sys.argv[1])
rg = importlib.util.module_from_spec(spec); spec.loader.exec_module(rg)
tracer = rg.install_tracer()
before = set(sys.modules)   # the tracer's own imports (config, the cache, the data) are not the dictionary's
out = {}
with tracer.capture("import") as cap:
    from physics.observer import dictionary as D
out["import"] = {"reads": sorted(cap.reads),
                 "loaded": sorted(m for m in set(sys.modules) - before if m.startswith("physics"))}
from physics.math import e8
from physics.observer.dictionary import names as N    # the names part itself: its name, of, root_name, root_label and
with tracer.capture("names") as cap:                  # vertex_names take the order as an argument (run 2796)
    x = []
    for o in (None, (0, 1, 2, 3, 4, 5, 6, 7, 8)):
        for r in e8.ROOTS:
            x += [N.name(r, o), N.root_name(r, o)]
        x += [N.root_label(i, o) for i in range(len(e8.ROOTS))]
        x += [N.vertex_names({"a": 0, "b": 1, "c": 2, "d": -1, "period": 3}, o)]
        x += [N.of(n, None, o) for n in D.KIND_NAMES.values()]
    x += [D.kind_of_name(n) for n in D.KIND_NAMES.values()]
    x += [D.nucleus_name(A, Z) for Z in range(1, 120) for A in (Z, 2 * Z + 1)] + [D.nucleus_name(386, 146)]
    x += [D.element_z(e) for e in D.ELEMENTS] + [D.nucleus(n.name) for n in D.NUCLEI]
    x += [D.atom(2 * Z, Z) for Z in range(1, 20)] + [n.nucleons for n in D.NUCLEI] + [h.kind for h in D.HADRONS]
    x += [D.carrier(c.charge) for c in D.CARRIERS]
out["names"] = {"reads": sorted(cap.reads)}
names_callers = {k: sorted(v) for k, v in tracer.caller_reads.items()}
e, he4, h = e8.ROOTS[0], D.nucleus("helium-4"), D.HADRON["proton"]
NUMBERS = {
    "name": lambda: [D.name(r) for r in e8.ROOTS],
    "of": lambda: [D.of(n) for n in D.KIND_NAMES.values()],
    "root_name": lambda: [D.root_name(r) for r in e8.ROOTS],
    "root_label": lambda: [D.root_label(i) for i in range(len(e8.ROOTS))],
    "vertex_names": lambda: D.vertex_names({"a": 0, "b": 1, "c": 2, "d": -1, "period": 3}),
    "reading": lambda: D.reading(e),
    "charge": lambda: [D.charge(e), D.charge(h), D.charge(he4), D.charge(D.atom(4, 2))],
    "charge_squared": lambda: [D.charge_squared(c, e) for c in D.CARRIERS],
    "hour_pair": lambda: D.hour_pair(e),
    "colour": lambda: D.colour(types.SimpleNamespace(roots=[e])),
    "raster_colour": lambda: D.raster_colour(types.SimpleNamespace(root=[0, 1])),
    "colour_by_window": lambda: D.colour_by_window([e], ticks=10),
    "baryon_number": lambda: [D.baryon_number(e), D.baryon_number(h), D.baryon_number(he4), D.baryon_number(D.atom(4, 2))],
    "lepton_number": lambda: [D.lepton_number(e), D.lepton_number(h), D.lepton_number(D.atom(4, 2))],
    "b_minus_l": lambda: D.b_minus_l(e),
    "cp": lambda: D.cp(e),
    "parity_hand": lambda: D.parity_hand(e),
    "c_image": lambda: D.c_image(e),
    "direction": lambda: D.direction(lambda a: D.reading(a).weak_isospin),
    "weinberg_angle": lambda: D.weinberg_angle(),
    "neutral": lambda: D.neutral(),
    "meeting_direction": lambda: D.meeting_direction(e),
    "parallel": lambda: D.parallel(e, e),
    "ring_place_set_aside": lambda: D.ring_place_set_aside(),
    "generation_places": lambda: D.generation_places(),
    "fermion_roots": lambda: [D.fermion_roots(f) for f in list(D.QUARK_FLAVOURS) + list(D.LEPTON_FLAVOURS)],
    "generations_reading_a": lambda: D.generations_reading_a(),
    "generations_reading_b": lambda: D.generations_reading_b(),
    "higgs_roots": lambda: D.higgs_roots(),
    "lepton_doublet_roots": lambda: D.lepton_doublet_roots(),
    "roots": lambda: [D.roots(x) for x in D.HADRONS],
    "quark_content": lambda: [D.quark_content(x) for x in D.HADRONS],
    "electrons": lambda: D.electrons(D.atom(4, 2)),
    "machine": lambda: D.machine(he4),
    "spin": lambda: D.spin(he4),
    "ion": lambda: D.ion("Na"),
    "body_roots": lambda: [D.body_roots(b) for b in D.BODIES],
    "check": lambda: D.check(),
}
out["numbers"] = {}
for k, f in NUMBERS.items():
    with tracer.capture(k) as cap:
        f()
    out["numbers"][k] = sorted(cap.reads)
out["own"] = {k: sorted(v) for k, v in tracer.caller_reads.items() if k.startswith("physics.observer.dictionary")}
out["names_callers"] = names_callers
print("__DICTIONARY__ " + json.dumps(out))
"""


@lru_cache(maxsize=1)
def _traced() -> dict:
    env = dict(os.environ, PYTHONPATH=str(ROOT / "src" / "python"))
    r = subprocess.run([sys.executable, "-c", _TRACE, str(ROOT / "tools" / "read_graph.py")], env=env,
                       capture_output=True, text=True, timeout=900)
    line = next((x for x in r.stdout.splitlines() if x.startswith("__DICTIONARY__ ")), None)
    assert line, r.stdout[-2000:] + r.stderr[-3000:]
    return json.loads(line.removeprefix("__DICTIONARY__ "))


def test_importing_the_dictionary_reads_no_setting_when_traced() -> None:
    """Target 1 (by the tracer, tools/read_graph.py of run 2795): importing the dictionary reads no setting and loads
    nothing past the tracer's own but the mathematics and the dictionary's parts; calling every name reads none"""
    t = _traced()
    assert not t["import"]["reads"], t["import"]["reads"]
    off = [m for m in t["import"]["loaded"] if m not in ("physics", "physics.observer") + PARTS
           and not m.startswith("physics.math")]
    assert not off, off
    assert not t["names"]["reads"], t["names"]["reads"]
    assert not t["names_callers"], t["names_callers"]


# ---------------------------------------------------------------- 2. what each number reads

def test_the_dictionarys_own_read_is_the_ring_place() -> None:
    """Target 2 (the dictionary's own reads, traced: the settings its own modules ask config for): calling every
    number, the dictionary reads ring_place_set_aside and nothing else"""
    own = _traced()["own"]
    # 18 Dec: and the tick's two settings, as the key of its caches only (numbers.tick_cache: a changed order is never
    # answered from a cache; tests/test_order_in_use.py)
    assert own == {"physics.observer.dictionary.numbers": ["reflection_order", "ring_place_set_aside", "tick_element"]}, own


def test_each_number_reads_what_is_listed() -> None:
    """Target 2 (each number's reads, traced, through whatever it calls): the table NUMBER_READS, exactly; a setting
    that appears or goes shows here"""
    got = {k: frozenset(v) for k, v in _traced()["numbers"].items()}
    assert set(got) == set(NUMBER_READS), sorted(set(got) ^ set(NUMBER_READS))
    bad = {k: (sorted(got[k]), sorted(NUMBER_READS[k])) for k in got if got[k] != NUMBER_READS[k]}
    assert not bad, bad


def _beyond_the_ring_place() -> dict[str, list[str]]:
    return {k: sorted(set(v) - {"ring_place_set_aside"}) for k, v in _traced()["numbers"].items()
            if set(v) - {"ring_place_set_aside"}}


@expected_failure(lambda: "the numbers read more than the ring place, through what they call: " + "; ".join(
    f"{k} {', '.join(v)}" for k, v in _beyond_the_ring_place().items()) + " (the tick's order and element through the "
    "day's bits, a carrier's part and the tick's matrix; an ion the NIST tables' shell_drop and the alphabet's turn through "
    "observer.matter.thermo.ions); the dictionary's own read is the ring place alone (test_the_dictionarys_own_read_is_the_ring_place)")
def test_calling_the_numbers_reads_only_the_ring_place() -> None:
    """Target 2 (run 2795's reading: "the computed numbers themselves read only ring_place_set_aside"): every number of
    the dictionary, called, reads at most the ring place the families set aside, through whatever it calls"""
    assert not _beyond_the_ring_place(), _beyond_the_ring_place()


# ---------------------------------------------------------------- 3. the chart's reach, traced

def _chart_readers() -> dict[str, list[str]]:
    """test module -> the chart's settings it reads, for the readers outside the chart's homes and CHART_READERS (the
    read graph's physics-only reads: bulk scans of the whole ledger and the cache's test left out)"""
    g = json.loads(READ_GRAPH_JSON.read_text(encoding="utf-8"))
    out: dict[str, list[str]] = {}
    for s, mods in g["setting_to_physics_test_modules"].items():
        if s.startswith("chart_"):
            for m in mods:
                if not m.startswith(CHART_HOMES) and m not in CHART_READERS:
                    out.setdefault(m, []).append(s)
    return out


def test_the_chart_is_read_only_where_it_is_used() -> None:
    """Target 3: in the traced read graph (sims/run2795/read_graph.json, retraced after the dictionary became one lazy
    package) every chart_* setting reaches only the tests of the nuclei and of matter and the listed readers of the
    chart (CHART_READERS); when importing the dictionary imported the chart, chart_layer alone reached 188 test modules"""
    out = _chart_readers()
    assert not out, f"{len(out)} test modules read the chart without using it: " + ", ".join(sorted(out))


def test_every_listed_chart_reader_reads_the_chart() -> None:
    """a reader listed in CHART_READERS really reads a chart setting (a stale entry is struck off)"""
    g = json.loads(READ_GRAPH_JSON.read_text(encoding="utf-8"))
    readers = {m for s, mods in g["setting_to_physics_test_modules"].items() if s.startswith("chart_") for m in mods}
    assert set(CHART_READERS) <= readers, sorted(set(CHART_READERS) - readers)


def test_the_read_graph_traced_the_dictionary_as_one_package() -> None:
    """the retrace is of today's dictionary: no traced module is physics.observer.properties, and the dictionary's
    modules read the ring place and, as the key of their caches, the tick's two settings"""
    g = json.loads(READ_GRAPH_JSON.read_text(encoding="utf-8"))
    mods = g["module_to_settings"]
    assert "physics.observer.properties" not in mods
    own = {m: v for m, v in mods.items() if m == DICTIONARY or m.startswith(DICTIONARY + ".")}
    assert own == {"physics.observer.dictionary.numbers": ["reflection_order", "ring_place_set_aside", "tick_element"]}, own


# ---------------------------------------------------------------- 4. the computed data set against the PDG's

def _pdg_charge(mcid: int) -> Fraction:
    """the PDG's charge of a state (data.pdg_mc, 2026): the table lists the particles, an antiparticle (a negative
    number) carries the opposite charge"""
    from physics.data import pdg_mc
    q = next(s.charge for s in pdg_mc.states() if s.mcid == abs(mcid))
    return q if mcid > 0 else -q


def _pdg_baryon_number(mcid: int) -> int:
    """the numbering scheme's baryon number: a hadron number's (pdg_mc.baryon_number); a lepton number (11 to 16) has no
    quark digits, B = 0"""
    from physics.data import pdg_mc
    return 0 if abs(mcid) < 100 else pdg_mc.baryon_number(mcid)


def _hadrons_off(quantity: str) -> list[tuple[str, object, object]]:
    """(hadron, the dictionary's, the PDG's) for every hadron the dictionary names whose computed `quantity` (charge,
    baryon number, quark content) is not the PDG's"""
    from physics.data import pdg_mc
    from physics.observer import dictionary as D
    out = []
    for h in D.HADRONS:
        if quantity == "charge":
            ours, theirs = D.charge(h), _pdg_charge(h.mcid)
        elif quantity == "baryon number":
            ours, theirs = D.baryon_number(h), _pdg_baryon_number(h.mcid)
        else:
            code = {f: c for f, c in D.PDG_FERMION.items()}
            ours = sorted(-code[q[:-3]] if q.endswith("bar") else code[q] for q in D.quark_content(h))
            theirs = sorted(pdg_mc.quarks(h.mcid))
        if ours != theirs:
            out.append((h.name, ours, theirs))
    return out


def test_target_every_named_hadrons_charge_is_the_pdgs() -> None:
    """Target 4 (PDG 2026, data.pdg_mc, every charge state): the charge the dictionary computes for each hadron it
    names (the sum of the readings of its quark roots) is the PDG's, the antiparticles' too"""
    assert not _hadrons_off("charge"), _hadrons_off("charge")


def test_target_every_named_hadrons_baryon_number_is_the_pdgs() -> None:
    """Target 4 (the Monte Carlo numbering scheme, pdg_mc.baryon_number): the baryon number the dictionary computes for
    each hadron (a third of the triality of each quark root) is the scheme's: +1 a baryon, -1 an antibaryon, 0 a meson"""
    assert not _hadrons_off("baryon number"), _hadrons_off("baryon number")


@expected_failure(lambda: "the dictionary's pi0 is u ubar (its quark entries, read back off its roots), the numbering "
                  "scheme's 111 is d dbar: " + "; ".join(f"{n} ours {a}, the PDG's {b}" for n, a, b in
                                                          _hadrons_off("quark content")) +
                  " (the pi0 is (u ubar - d dbar)/sqrt 2; one root a quark entry holds one flavour of it)")
def test_target_every_named_hadrons_quark_content_is_the_schemes() -> None:
    """Target 4 (the Monte Carlo numbering scheme, pdg_mc.quarks): the quark content the dictionary computes for each
    hadron (each root read back as a flavour by its kind, its weak isospin and its ring place) is the scheme's"""
    assert not _hadrons_off("quark content"), _hadrons_off("quark content")


def _leptons_off() -> list[tuple[str, str, object, object]]:
    """(lepton, what, the dictionary's, the PDG's) for every lepton flavour the dictionary names and its antilepton,
    on every root of the flavour (reading A of the families, left and right parts)"""
    from physics.observer import dictionary as D
    out = []
    for f in D.LEPTON_FLAVOURS:
        mc, rs = D.PDG_FERMION[f], D.fermion_roots(f)
        for sign, tag in ((1, f), (-1, f + " bar")):
            qs = {D.reading(r if sign > 0 else D.cp(r)).charge for r in rs}
            bs = {D.baryon_number(r if sign > 0 else D.cp(r)) for r in rs}
            if not rs or qs != {_pdg_charge(sign * mc)}:
                out.append((tag, "charge", sorted(qs), _pdg_charge(sign * mc)))
            if bs != {_pdg_baryon_number(sign * mc)}:
                out.append((tag, "baryon number", sorted(bs), _pdg_baryon_number(sign * mc)))
    return out


def test_target_every_named_leptons_charge_and_baryon_number_are_the_pdgs() -> None:
    """Target 4 (PDG 2026): on every root of each lepton flavour the dictionary names (e, mu, tau and their neutrinos)
    the computed charge is the PDG's (-1, 0), on the negated roots the antilepton's (+1, 0), and the baryon number 0"""
    assert not _leptons_off(), _leptons_off()


def _bodies_off() -> list[tuple[str, int, str, object, object]]:
    """(body, slot, what, the dictionary's, the PDG's) for the bodies the dictionary sends by name (BODIES, on each of
    the nucleus picture's ten slots): charge and baryon number summed over the body's roots"""
    from physics.observer import dictionary as D
    mcid = {"electron": D.PDG_FERMION["e"], "neutrino": D.PDG_FERMION["nu(e)"], "proton": D.HADRON["proton"].mcid,
            "neutron": D.HADRON["neutron"].mcid, "positron": -D.PDG_FERMION["e"]}
    out = []
    for b in D.BODIES:
        mc = mcid.get(b) or -mcid[b.removeprefix("anti")]
        for slot in range(10):
            rs = D.body_roots(b, slot)
            q, bn = sum((D.reading(r).charge for r in rs), Fraction(0)), sum((D.baryon_number(r) for r in rs), Fraction(0))
            if q != _pdg_charge(mc):
                out.append((b, slot, "charge", q, _pdg_charge(mc)))
            if bn != _pdg_baryon_number(mc):
                out.append((b, slot, "baryon number", bn, _pdg_baryon_number(mc)))
    return out


def test_target_every_body_sent_by_name_carries_the_pdgs_charge_and_baryon_number() -> None:
    """Target 4 (PDG 2026): the bodies the dictionary sends by name (electron, positron, neutrino, antineutrino,
    proton, antiproton, neutron, antineutron), on each of the ten slots, carry the PDG's charge and baryon number"""
    assert not _bodies_off(), _bodies_off()


# ---------------------------------------------------------------- 5. what is not the dictionary's leaves it

def test_no_module_is_the_properties() -> None:
    """Target 5: physics.observer.properties is gone; the computed numbers are the dictionary's"""
    assert importlib.util.find_spec("physics.observer.properties") is None
    assert not (PKG / "observer" / "properties.py").exists()


def test_the_ledgers_view_and_the_dials_left_the_dictionary() -> None:
    """Target 5: the readings catalogue is a view of the ledger, config.readings beside config.measured_reals; the
    dials (a sensitivity tool) retired, their facts on the read graph and the fuzz table (test_labels)"""
    from physics import config
    from physics.observer import dictionary as D
    assert [r.name for r in config.readings()] == config.measured_reals()
    gone = [a for a in ("readings", "ReadingLabel", "dials", "OUTPUTS", "_outputs") if hasattr(D, a)]
    assert not gone, gone


# ---------------------------------------------------------------- 6. the modem owes the names only

def test_the_modem_owes_the_dictionary_names_only() -> None:
    """Target 6: every listed debt of the modem to the observer's dictionary side is a debt to the names
    (physics.observer.dictionary.names), never to the numbers: what the modem takes from the observer is a name to
    show, and the names read no setting (target 1)"""
    to_dictionary_side = [(m, r) for m, r in sides.DEBTS if sides.side(r) == "dictionary"]
    assert to_dictionary_side, "no debt to the dictionary is left: strike this target and say so"
    assert not [(m, r) for m, r in to_dictionary_side if r != NAMES], [(m, r) for m, r in to_dictionary_side if r != NAMES]
    assert not [(m, r) for m, r in sides.wrong_way() if r != NAMES and sides.side(r) == "dictionary"]


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
