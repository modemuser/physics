"""Names carry no settings (the owner, 18 Dec: "the split between names and properties is a good one").

Run 2795's traced read graph (sims/run2795/read_graph.md) found the dictionary to be the package's configuration
funnel: one module both named things (a root or a nucleus to a particle's name, which needs no setting) and computed
properties (the readings catalogue, a nucleus's machine output, the dials over the nuclear chart), so every module
that imported it only to say a name was counted as reading the nuclear chart's settings (chart_layer reached 188 test
modules, 2304 tests). The targets:

1. The names, physics.observer.dictionary, import only the mathematics (physics.math) and read no setting, by the
   source (AST) and by the read graph's own tracer (tools/read_graph.py), calling every name it holds.
2. The properties (whatever reads a setting or computes through the machine, the modem or the applications) live in
   physics.observer.properties, and the names hold none of them.
3. Traced reach: after the split the nuclear chart's settings (chart_*) are read only by the tests of the nuclei and
   of matter, and by the few other test modules that use the chart itself (CHART_READERS, each with its reason).
4. The modem's debts to the dictionary (physics.sides.DEBTS) are debts to the names only: no modem module reads the
   properties, so each remaining debt is a name the modem shows, never a setting it reads through the observer.
"""
from __future__ import annotations

import ast
import json
import os
import subprocess
import sys
from pathlib import Path

from physics import sides
from physics.tests.targets import run_module

LEVEL = 1
ROOT = Path(__file__).resolve().parents[5]
PKG = ROOT / "src" / "python" / "physics"
NAMES = "physics.observer.dictionary"
PROPERTIES = "physics.observer.properties"
READ_GRAPH_JSON = ROOT / "sims" / "run2795" / "read_graph.json"

# what moved to the properties on 18 Dec: none of it may stand in the names again
MOVED = ("reading", "Reading", "readings", "ReadingLabel", "hour_pair", "colour", "colour_by_window", "raster_colour",
         "ring_place_set_aside", "generation_places", "fermion_roots", "generations_reading_a", "generations_reading_b",
         "higgs_roots", "lepton_doublet_roots", "FIELD_SETS", "baryon_number", "b_minus_l", "lepton_number", "cp",
         "parity_hand", "c_image", "direction", "weinberg_angle", "neutral", "meeting_direction", "parallel",
         "body_roots", "ion", "IonLabel", "check", "dials", "OUTPUTS")

# test modules outside tests/observer/nuclei and tests/observer/matter that read the chart's settings in the traced
# read graph (bulk scans of the whole ledger left out, as tests/observer/test_labels, whose properties.dials moves
# every setting and watches the chart's carbon-12), each because it uses the chart, or a property computed on it, itself
CHART_READERS: dict[str, str] = {
    "physics.tests.observer.test_scoreboard": "the scoreboard compares every IAEA binding and ground spin with the "
                                              "package's chart",
    "physics.tests.test_abstract": "the abstract's numbers are the package's outputs, the chart's among them",
    "physics.tests.test_objects": "a nucleus is one object for every view, the chart's binding one of them",
    "physics.tests.observer.test_dictionary": "the readings catalogue (properties.readings) lists every measured real "
                                              "of the ledger, the chart's count and pair among them (not chart_layer)",
    "physics.tests.observer.test_counts_observer": "imports observer.nuclei.chart_shake to check that its DAY reads "
                                                   "counts; the shake imports the chart",
    "physics.tests.machine.test_knock_sweeps_pins": "imports every knock-out module, the chart's tests among them",
}
CHART_HOMES = ("physics.tests.observer.nuclei.", "physics.tests.observer.matter.")


def _imports(path: Path) -> set[str]:
    """every physics module a source file imports, at any depth"""
    return sides.reads(str(path))


def test_the_names_import_only_the_mathematics() -> None:
    """Target 1 (by the source): physics.observer.dictionary imports physics.math and nothing else of the package
    (no physics.config, no observer.nuclei, observer.matter, the modem, the machine or the properties), and no name in
    it is config"""
    path = PKG / "observer" / "dictionary.py"
    off = sorted(m for m in _imports(path) if not (m == "physics.math" or m.startswith("physics.math.")))
    assert not off, off
    tree = ast.parse(path.read_text(encoding="utf-8"))
    assert not [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Name) and n.id == "config"]


_TRACE = r"""
import importlib.util, json, sys
spec = importlib.util.spec_from_file_location("tools_read_graph_names", sys.argv[1])
rg = importlib.util.module_from_spec(spec); spec.loader.exec_module(rg)
tracer = rg.install_tracer()
before = set(sys.modules)   # the tracer's own imports (config, the cache, the data) are not the names'
with tracer.capture("names") as cap:
    from physics.observer import dictionary as D
    from physics.math import e8
    out = []
    for r in e8.ROOTS:
        out += [D.name(r), D.root_name(r)]
    out += [D.root_label(i) for i in range(len(e8.ROOTS))]
    out += [D.vertex_names({"a": 0, "b": 1, "c": 2, "d": -1, "period": 3})]
    out += [D.of(n) for n in D.KIND_NAMES.values()] + [D.kind_of_name(n) for n in D.KIND_NAMES.values()]
    out += [D.nucleus_name(A, Z) for Z in range(1, 120) for A in (Z, 2 * Z + 1)] + [D.nucleus_name(386, 146)]
    out += [D.element_z(e) for e in D.ELEMENTS] + [D.nucleus(n.name) for n in D.NUCLEI]
    out += [D.atom(2 * Z, Z) for Z in range(1, 20)] + [n.nucleons for n in D.NUCLEI] + [h.kind for h in D.HADRONS]
    out += [D.carrier(c.charge) for c in D.CARRIERS]
loaded = sorted(m for m in set(sys.modules) - before if m.startswith("physics"))
print("__NAMES__ " + json.dumps({"reads": sorted(cap.reads), "callers": {k: sorted(v) for k, v in tracer.caller_reads.items()},
                                 "loaded": loaded}))
"""


def _traced() -> dict:
    env = dict(os.environ, PYTHONPATH=str(ROOT / "src" / "python"))
    r = subprocess.run([sys.executable, "-c", _TRACE, str(ROOT / "tools" / "read_graph.py")], env=env,
                       capture_output=True, text=True, timeout=600)
    line = next((x for x in r.stdout.splitlines() if x.startswith("__NAMES__ ")), None)
    assert line, r.stdout[-2000:] + r.stderr[-2000:]
    return json.loads(line.removeprefix("__NAMES__ "))


def test_the_names_read_no_setting_when_traced() -> None:
    """Target 1 (by the tracer): importing the names and calling every name they hold, under the read graph's tracer
    (tools/read_graph.py, run 2795), reads no setting, and loads nothing of the package past what the tracer loads
    itself but the mathematics, the observer's folder and the names themselves"""
    t = _traced()
    assert not t["reads"], t["reads"]
    assert not t["callers"], t["callers"]
    off = [m for m in t["loaded"] if m not in ("physics", "physics.observer", NAMES) and not m.startswith("physics.math")]
    assert not off, off


def test_the_properties_live_apart() -> None:
    """Target 2: every property the dictionary held until 18 Dec stands in physics.observer.properties and none in the
    names"""
    import importlib
    names = importlib.import_module(NAMES)
    props = importlib.import_module(PROPERTIES)
    assert not [a for a in MOVED if hasattr(names, a)], [a for a in MOVED if hasattr(names, a)]
    assert not [a for a in MOVED if not hasattr(props, a)], [a for a in MOVED if not hasattr(props, a)]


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
    """Target 3: in the traced read graph (sims/run2795/read_graph.json, retraced after the split) every chart_*
    setting reaches only the tests of the nuclei and of matter and the listed readers of the chart (CHART_READERS);
    before the split chart_layer alone reached 188 test modules, through the dictionary's import of the chart"""
    out = _chart_readers()
    assert not out, f"{len(out)} test modules read the chart without using it: " + ", ".join(sorted(out))


def test_every_listed_chart_reader_reads_the_chart() -> None:
    """a reader listed in CHART_READERS really reads a chart setting (a stale entry is struck off)"""
    g = json.loads(READ_GRAPH_JSON.read_text(encoding="utf-8"))
    readers = {m for s, mods in g["setting_to_physics_test_modules"].items() if s.startswith("chart_") for m in mods}
    assert set(CHART_READERS) <= readers, sorted(set(CHART_READERS) - readers)


def test_the_modem_owes_the_dictionary_names_only() -> None:
    """Target 4: every listed debt of the modem to the observer's dictionary side is a debt to the names
    (physics.observer.dictionary), never to the properties: what the modem takes from the observer is a name to show,
    and the names read no setting (target 1)"""
    to_dictionary_side = [(m, r) for m, r in sides.DEBTS if sides.side(r) == "dictionary"]
    assert to_dictionary_side, "no debt to the dictionary is left: strike this target and say so"
    assert not [(m, r) for m, r in to_dictionary_side if r != NAMES], [(m, r) for m, r in to_dictionary_side if r != NAMES]
    assert not [(m, r) for m, r in sides.wrong_way() if r == PROPERTIES]


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
