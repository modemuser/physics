"""Which side of the modem each module stands on, and which sides it may read (run 2426; by folder since run 2751).

The package's root is split four ways, and a module's side is its top folder:
    math         physics.math       E8, its lattice and series, the bracket, the counts, the durations, a root's kind;
                                    reads nothing of physics but math
    machine      physics.machine    what ticks (no names: run 2736)
    modem        physics.modem      what stands at E9 between the counted and the measured: modulation, demodulation,
                                    projection, the screen, the stack, the translation
    observer     physics.observer   the observer itself (the folder's own module) sees the modem's screen only; inside
                                    its folder space-time, the universe and the dictionary keep their own sides:
    space-time   physics.observer.spacetime   the complement at E12; takes the tick through the modem
    universe     physics.observer.universe    holds the machine, the modem and the observers
    dictionary   physics.observer.dictionary  the observer's names on the machine's roots with what the machine
                                    computes for each (run 2736; one package since 18 Dec): its names (taken from
                                    outside) read the mathematics alone; its numbers (calculated) read every side,
                                    lazily, when called; the observer and the universe may read it, the machine and
                                    the modem never (the modem's debts are to the names only)
    application  the rest of physics.observer  physics computed on top of the sides (atoms, nuclei, light, quantum,
                                    matter, molecules, particles, the sheets): may read any side; no side reads it

config is everyone's (the settings and their prices), and so is the bus (physics.bus: the frames that cross between
the sides; it reads nothing) with the cache and the frozen values (physics.frozen). A side may read the sides in
ALLOWED; an application may read anything. What still reads the wrong way is listed in DEBTS, each with what it
reads and why it is still there: the test (tests/test_sides.py) fails on a new wrong-way read and on a debt already
paid but still listed.
"""
from __future__ import annotations

import ast
import os

SIDES: dict[str, str] = {
    # a module's side is its top folder (run 2751); in the observer's folder space-time, the universe and the
    # dictionary keep their own, the observer is the folder's own module, everything else is application
    "physics.math": "math",
    "physics.machine": "machine",
    "physics.modem": "modem",
    "physics.observer": "observer",
    "physics.observer.dictionary": "dictionary",              # the package: its names and its numbers (18 Dec)
    "physics.observer.spacetime": "space-time",
    "physics.observer.universe": "universe",
    "physics.config": "settings",
    "physics.bus": "bus",
    "physics.cache": "bus",
    "physics.frozen": "bus",                                  # freeze and FrozenDict: reads nothing
    "physics.data.pdg": "machine",
    "physics.data.planck": "space-time",
    "physics.data.gwtc": "space-time",
    "physics.data.gpb": "space-time",
    "physics.observer.cosmos": "space-time",                 # moved out of its side's folder, its side kept
}

ALLOWED: dict[str, set[str]] = {
    "bus": set(),
    "math": {"math"},
    "machine": {"math", "machine"},
    "modem": {"math", "machine", "modem", "space-time"},
    "space-time": {"math", "space-time", "modem"},
    "observer": {"math", "space-time", "modem", "observer", "dictionary"},
    "universe": {"math", "machine", "modem", "space-time", "observer", "dictionary"},
}

DEBTS: dict[tuple[str, str], str] = {
    # paid 18 Dec (math reads nothing of physics): Root.bits (a root's day is modem.readout.bits), Root.name,
    # Particle.name and math.kind.of (the names are observer.dictionary.name and .of), the icosians' tick and screen
    # (math.e8.icosian takes the Coxeter element's order; the tick's is machine.tick.applied()). The modem's reads of
    # a root's name were hidden behind Particle.name until then; they stand here in the open. Each is a debt to the
    # dictionary's names only (physics.observer.dictionary.names reads no setting and imports only the mathematics;
    # no modem module reads the dictionary's numbers): a name the modem shows or keys a table by, never a setting it
    # reads through the observer:
    ("physics.modem.modem", "physics.observer.dictionary.names"): "Modem.name: a chronon's root shown by its name",
    ("physics.modem.modulation.lepton_power", "physics.observer.dictionary.names"): "a row of the lepton power table keyed "
                                                                              "by the two roots' names",
    ("physics.modem.modulation.two_ticks", "physics.observer.dictionary.names"): "the two ticks' counts and orbit rows keyed "
                                                                           "by name",
    ("physics.modem.screen.chain", "physics.observer.dictionary.names"): "a chain's path read as names",
    ("physics.modem.screen.raster", "physics.observer.dictionary.names"): "the raster's roots of a name (dictionary.of)",
    ("physics.modem.translation.family_wheel", "physics.observer.dictionary.names"): "a family triangle named by its kind",
    ("physics.modem.translation.trinification", "physics.observer.dictionary.names"): "trinification's pieces listed by name",
    ("physics.modem.translation.walk_spin", "physics.observer.dictionary.names"): "theta's doublets counted by name",
    ("physics.modem.translation.x_spin", "physics.observer.dictionary.names"): "the X spin's planes and halves keyed by name",
}

_HERE = os.path.dirname(os.path.abspath(__file__))


def side(module: str) -> str:
    """The side of a module: its longest prefix in SIDES; 'application' if none."""
    best = ""
    for p in SIDES:
        if (module == p or module.startswith(p + ".")) and len(p) > len(best):
            best = p
    if best == "physics.observer" and module != best:
        return "application"           # the observer's folder: everything named and measured, built on every side
    return SIDES[best] if best else "application"


def modules() -> dict[str, str]:
    """module name -> source path, for every module of the package except the tests."""
    out = {}
    for dp, dns, fs in os.walk(_HERE):
        dns[:] = [d for d in dns if d not in ("tests", "__pycache__")]
        for f in fs:
            if f.endswith(".py"):
                rel = os.path.relpath(os.path.join(dp, f), os.path.dirname(_HERE))[:-3].replace(os.sep, ".")
                out[rel[:-len(".__init__")] if rel.endswith(".__init__") else rel] = os.path.join(dp, f)
    return out


def reads(path: str) -> set[str]:
    """The physics modules a source file imports (at any depth: inside functions too)."""
    out = set()
    for node in ast.walk(ast.parse(open(path).read())):
        if isinstance(node, ast.Import):
            out |= {a.name for a in node.names if a.name.startswith("physics")}
        elif isinstance(node, ast.ImportFrom) and node.module and node.module.startswith("physics"):
            for a in node.names:
                full = f"{node.module}.{a.name}"
                out.add(full if full.replace(".", os.sep) in _submodule_paths() else node.module)
    return out


def _submodule_paths() -> set[str]:
    return {m.replace(".", os.sep) for m in modules()}


def wrong_way() -> set[tuple[str, str]]:
    """(module, what it reads) for every read a side may not make (applications and settings unchecked)."""
    out = set()
    for m, path in modules().items():
        s = side(m)
        if s not in ALLOWED:
            continue
        for r in reads(path):
            t = side(r)
            if t not in ("settings", "bus") and t not in ALLOWED[s]:
                out.add((m, r))
    return out
