"""Which side of the modem each module stands on, and which sides it may read (run 2426).

    math         physics.e8, physics.counts,         the diagrams, roots and lattices; the counts computed from them;
                 physics.alphabet                    the durations and the shares; reads nothing of physics but math
    machine      physics.machine, physics.particles  E8 ticking, and its roots' kinds (no names: run 2736)
    modem        physics.modem, physics.stack        what stands at E9 between the counted and the measured
    space-time   physics.spacetime                   the complement at E12; takes the tick through the modem
    observer     physics.observer                    sees the modem's screen only
    universe     physics.universe                    holds the machine, the modem and the observers
    dictionary   physics.dictionary                      the observer's names on the machine's roots, in layers (run 2736):
                                                     reads every side; the observer and the universe may read it,
                                                     the machine and the modem never
    application  everything else                     physics computed on top of the sides (atoms, nuclei, light,
                                                     quantum, thermo, molecules, pipeline, labels, blanks,
                                                     particles.masses): may read any side; no side reads it

config is everyone's (the settings and their prices), and so is the bus (physics.bus: the frames that cross between
the sides; it reads nothing). A side may read the sides in ALLOWED; an application may read
anything. What still reads the wrong way is listed in DEBTS, each with what it reads and why it is still there: the
test (tests/test_sides.py) fails on a new wrong-way read and on a debt already paid but still listed.
"""
from __future__ import annotations

import ast
import os

SIDES: dict[str, str] = {
    "physics.e8": "math",
    "physics.alphabet": "math",
    "physics.counts": "math",                        # the counts of the structure, computed from E8's objects
    "physics.units": "math",                         # the four axes, the constants as roots, exact definitions                       # the four durations and the shares: whole numbers and fractions
    "physics.machine": "machine",
    "physics.particles": "machine",
    "physics.dictionary": "dictionary",                  # the names, in layers (run 2736)
    "physics.particles.copies": "application",       # reading B, the copies' frame: the observer's (run 2406)
    "physics.particles.hadrons": "application",      # hadrons from named quarks: the dictionary's layer 2 reads it
    "physics.particles.kinematics": "application",   # the PDG's quark and electron set beside the roots
    "physics.particles.vertices": "application",     # the corners set beside the Standard Model's rows by name
    "physics.particles.masses": "application",       # masses are read through the modem (modem.modulation)
    "physics.particles.pdg_views": "application",     # the PDG comparisons read the modem, the families' phase and the nucleons
    "physics.particles.quark_angle": "application",   # Koide angles of the measured triples, run to one scale through the modem
    "physics.particles.composites": "application",    # hadrons as sets of roots: parts and fused sides
    "physics.particles.hand_pairing": "application",  # the Dirac table's joined pairs fused: the lepton angle 2/9
    "physics.particles.quark_colour": "application",  # the quark angle under the running and colour factors
    "physics.particles.r_series": "application",      # the R ratio's QCD series and the running at three loops (run 2717)
    "physics.particles.mixing": "application",        # the Dirac tables diagonalised: CKM and PMNS from the package
    "physics.particles.family_ladder": "application",  # per-family invariants of place and hand; the mass law on them (run 2604)
    "physics.modem.why_sides": "modem",               # why the families' phase reads the sides: the carriers' beat (CRY-NEW-433)
    "physics.modem.lepton_power": "modem",            # the side sum as charges, colour and the norm: the leptons' third
    "physics.modem.rolling_triangle": "application",  # the rolling of colour and ring; reads the families' table (mixing, family_ladder) (run 2608)
    "physics.particles.koide_table": "application",   # the families' circulant with a diagonal: Koide's table (run 2609)
    "physics.particles.neutrino_table": "application",  # Koide's table at the neutrinos' own pairs (ring|L0): the splitting ratio
    "physics.scoreboard": "application",   # the five data sets against the package: reads every side
    "physics.particles.colour_table": "application",  # Koide's table on family x colour, and the clock of two (run 2610)
    "physics.particles.phase_pairs": "application",  # the families' phase rule read in the ticks and in the sides (CRY-NEW-433)
    "physics.particles.angle_guesses": "application", # guesses for the quark angles from the sides, with their chance
    "physics.particles.pmns_guesses": "application",  # neutrino mixing patterns from the structure's turns, with their chance
    "physics.particles.mass_law_guesses": "application",  # one mass law and the Higgs guessed from the sides, with their chance
    "physics.particles.mixing_broken": "application",  # what breaks the even ticks and the ring's mirror: the odd ticks, carriers, thirds, three corners
    "physics.particles.pmns_turn": "application",     # the PMNS guess as a construction: TBM's lepton half forced, the 1/30 turn put in
    "physics.particles.pmns_tick": "application",     # the 1/30 as a tick of the day: no; the cycle basis gives theta23 = pi/4, delta = +-pi/2
    "physics.particles.anomalous_moment": "application",  # g = 2 at no corners; the one-loop moment from the photon's roots
    "physics.thermo.surface_bits": "application",         # area, surface bits vs A/4, quantum reduced entropy, c and k_B across layers
    "physics.quantum.singlet": "application",        # the singlet's -a.b: the event of two at a meeting, read by the Hopf square (run 2220)
    "physics.quantum.real_vs_complex": "application",  # Renou's real-vs-complex network: 6 sqrt2 with one i for all walkers (CRY-854, CRY-857)
    "physics.light.fock": "application",              # hydrogen on Fock's sphere: the projection, n^2 and E_1/n^2 (runs 2195, 2197, 2238)
    "physics.modem": "modem",
    "physics.stack": "modem",                        # E9's stack of frames is the modem's level
    "physics.spacetime": "space-time",
    "physics.observer": "observer",
    "physics.universe": "universe",
    "physics.config": "settings",
    "physics.bus": "bus",
    "physics.cache": "bus",
    # The data modules (15 Dec) keep the sides of the packages they moved out of (pdg from particles; planck, gwtc and
    # gpb from spacetime), so the reads of them stay as they were; codata, nist, iaea are application, as before.
    "physics.data.pdg": "machine",
    "physics.data.planck": "space-time",
    "physics.data.gwtc": "space-time",
    "physics.data.gpb": "space-time",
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
    ("physics.e8", "physics.particles"): "Root.particle, .name, .charge: a root reads its own label",
    ("physics.e8", "physics.machine.tick"): "Root.bits: a root reads its own day",
    ("physics.e8.icosian", "physics.machine.tick"): "clocks_of_five compares the tick with the hub-less turn",
    ("physics.e8.icosian", "physics.modem.screen"): "phi_matrix uses the screen's projection P5_plus",
    ("physics.machine.holons", "physics.modem.screen"): "the holon net projects onto the screen's window",
    ("physics.particles", "physics.dictionary"): "Particle.name and particles.of: the application modules read a root's name "
                                             "off the machine's Particle; the names are the dictionary's (run 2736)",
}

_HERE = os.path.dirname(os.path.abspath(__file__))


def side(module: str) -> str:
    """The side of a module: its longest prefix in SIDES; 'application' if none."""
    best = ""
    for p in SIDES:
        if (module == p or module.startswith(p + ".")) and len(p) > len(best):
            best = p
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
