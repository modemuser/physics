#!/usr/bin/env python3
"""Run 2751: write the DRAFT mapping table (the owner's shape of 16 Dec, the coordinator's refinement) from a checkout.

    python draft_table.py <checkout> > four_ways.table

One line per module of the package (tests included): `old -> new`, then `# note`. A line `old -> old` stays.
The table is data for move_four_ways.py; any line may be edited by hand before the move.
"""
from __future__ import annotations

import os
import re
import sys

ROOT = sys.argv[1] if len(sys.argv) > 1 else "."
PKG = os.path.join(ROOT, "src/python/physics")


def modules(base: str, prefix: str, skip_tests: bool) -> list[str]:
    out = []
    for dp, dns, fs in os.walk(base):
        dns[:] = sorted(d for d in dns if d != "__pycache__" and not (skip_tests and dp == base and d == "tests"))
        for f in sorted(fs):
            if f.endswith(".py"):
                rel = os.path.relpath(os.path.join(dp, f), base)[:-3].replace(os.sep, ".")
                rel = rel[: -len(".__init__")] if rel.endswith(".__init__") else ("" if rel == "__init__" else rel)
                out.append(prefix + ("." + rel if rel else ""))
    return out


# --- the package, module by module (explicit; a module not named here stays where it is) ------------------------
ROOT_FILES = {
    # math: E8 and what is counted from it
    "alphabet": "math.alphabet", "counts": "math.counts", "units": "math.units", "cube": "math.cube",
    "depth": "math.depth", "markov": "math.markov",
    "storeys": "observer.sheets.storeys",            # the owner: math; it reads machine, modem, dictionary and names fields:
                                                     # the storeys sheet's back end until it is split (run 2743)
    # observer
    "observer": "observer",                          # observer.py becomes observer/__init__.py: the package is the observer
    "universe": "observer.universe", "dictionary": "observer.dictionary", "pipeline": "observer.pipeline",
    "scoreboard": "observer.scoreboard", "si": "observer.si", "blanks": "observer.blanks",
    "cheatsheet": "observer.sheets.cheatsheet", "machine_sheet": "observer.sheets.machine_sheet",
    "rotation_sheet": "observer.sheets.rotation_sheet", "views_sheet": "observer.sheets.views_sheet",
    "unskew": "observer.sheets.unskew",
}
MACHINE = {
    "machine": "machine", "machine.tick": "machine.tick",
    "machine.world": "machine.chronon",              # renamed: the machine side of world.py is the chronon (split: run 2743)
    "machine.holons": "modem.screen.holon_net",      # many holons on the screen: the holon net (renamed)
    "machine.plate": "modem.stack.plate",            # the hop on the four null links: the links' stacks are the modem's
    "machine.signs": "modem.stack.signs",            # the plate's sign per root, beside its one user
    "machine.meetings": "modem.screen.meetings",     # every meeting is the modem's
    "machine.photon": "modem.screen.photon",         # light and bodies by how often chronons meet: meetings
    "machine.reflect": "modem.screen.reflect",       # light reflected off a body: a meeting
    "machine.root_reading": "modem.demodulation.root_reading",   # a root's day read back as counts and drift
    "machine.two_ticks": "modem.modulation.two_ticks",           # the three clocks: the carriers' two forms
    "machine.loop": "modem.modulation.loop",          # the step and the readers' windows (proposal: fold the step into tick)
    "machine.trinification": "modem.translation.trinification",  # families, the weak angle: toward the names
    "machine.condensate": "modem.translation.condensate",        # the vacuum, a selected direction: masses read
}
PARTICLES_CORE = {
    "particles": "math.kind",                        # a root's kind: SU(5) x SU(5) weights (no names)
    "particles.invariants": "math.kind.invariants",  # what cannot happen to kinds (reads only the kinds)
    "particles.chain": "modem.screen.chain",         # chains of meetings
    "particles.feynman": "modem.screen.feynman",     # signed histories: meetings at corners
    "particles.goldstones": "math.kind.goldstones",  # counted on E8's roots: reads only the math
}
MODEM = {
    "modem": "modem", "modem.modem": "modem.modem",
    # modulation: bits to waves
    "modem.modulation": "modem.modulation", "modem.tick_sides": "modem.modulation.tick_sides",
    "modem.tick_laws": "modem.modulation.tick_laws", "modem.windows": "modem.modulation.windows",
    "modem.why_sides": "modem.modulation.why_sides", "modem.lepton_power": "modem.modulation.lepton_power",
    # demodulation: waves to bits, the readings back
    "modem.durations": "modem.demodulation.durations", "modem.two_pairs": "modem.demodulation.two_pairs",
    "modem.numbers": "modem.demodulation.numbers",
    # projection
    "modem.projection": "modem.projection", "modem.lens": "modem.projection.lens",
    "modem.screen_turns": "modem.projection.screen_turns",
    # the screen: the holographic quasicrystal, the holon net, the meetings
    "modem.screen": "modem.screen", "modem.layers": "modem.screen.layers", "modem.tick_screen": "modem.screen.tick_screen",
    "modem.places": "modem.screen.places", "modem.fluid": "modem.screen.fluid",
    "modem.meeting_fluid": "modem.screen.meeting_fluid",
    "modem.screen_depth": "modem.screen.screen_depth",   # run 2747: one screen seen by depth
    # run 2743's splits (uncommitted when this was drafted): every meeting is the screen's; the reading point the
    # projection's (run 2753)
    "modem.meetings": "modem.screen.meetings", "modem.meeting": "modem.screen.meeting",
    "modem.holon_meetings": "modem.screen.holon_meetings", "modem.world_meetings": "modem.screen.world_meetings",
    "modem.meeting_plate": "modem.screen.meeting_plate", "modem.meeting_rule": "modem.screen.meeting_rule",
    "modem.reading_point": "modem.projection.reading_point",
    # the stack of frames at E9
    "stack": "modem.stack", "stack.frame": "modem.stack.frame", "stack.bodies": "modem.stack.bodies",
    "modem.e12_tick": "modem.stack.e12_tick", "modem.links": "modem.stack.links", "modem.march": "modem.stack.march",
    # translation: the bridge to the dictionary
    "modem.translation": "modem.translation", "modem.momentum": "modem.translation.momentum",
    "modem.action": "modem.translation.action", "modem.angular_momentum": "modem.translation.angular_momentum",
    "modem.walk_spin": "modem.translation.walk_spin", "modem.x_spin": "modem.translation.x_spin",
    "modem.unification": "modem.translation.unification", "modem.screening": "modem.translation.screening",
    "modem.families_from_the_side": "modem.translation.families_from_the_side",
    "modem.family_wheel": "modem.translation.family_wheel",
    # an application today: the observer's
    "modem.rolling_triangle": "observer.particles.rolling_triangle",
}
# whole packages: every module keeps its place inside
PACKAGES = {"e8": "math.e8", "spacetime": "observer.spacetime", "atoms": "observer.atoms", "nuclei": "observer.nuclei",
            "light": "observer.light", "quantum": "observer.quantum", "molecules": "observer.molecules",
            "thermo": "observer.matter.thermo"}
SINGLE = {"spacetime.cosmos": "observer.cosmos",      # cosmos.py becomes observer/cosmos/__init__.py
          "nuclei.star": "observer.matter.star", "nuclei.crust": "observer.matter.crust",
          "nuclei.white_dwarf": "observer.matter.white_dwarf"}     # stars are matter (the owner, 16 Dec)


def package_map(old: str) -> str | None:
    rel = old[len("physics."):] if old != "physics" else ""
    for table in (SINGLE, ROOT_FILES, MACHINE, PARTICLES_CORE, MODEM):
        if rel in table:
            return "physics." + table[rel]
    for p, q in PACKAGES.items():
        if rel == p or rel.startswith(p + "."):
            return "physics." + q + rel[len(p):]
    if rel.startswith("particles."):
        return "physics.observer.particles." + rel[len("particles."):]     # the application modules
    return None


# --- the tests mirror the package -------------------------------------------------------------------------------
TEST_STAY = {"test_paper", "test_procedure", "test_sides", "test_config", "test_cache", "test_numbers", "test_targets",
             "test_touched", "test_one_text", "test_abstract", "test_introductions", "test_site_status", "test_marks",
             "test_numwatch", "test_paper_sheets", "test_three_sides", "test_objects", "test_codata",
             "test_hypercube_page", "test_screen_figure"}
TEST_BY_HAND = {"test_turn": "physics.math.alphabet", "test_labels": "physics.observer.dictionary",
                "test_textbook_labels": "physics.observer.dictionary", "test_storeys_below": "physics.observer.sheets.storeys",
                "test_layers_sheet": "physics.observer.sheets.cheatsheet", "test_dictionary": "physics.observer.dictionary",
                "test_particles": "physics.math.kind", "test_measured": "physics.observer.particles.pdg_views",
                "test_higgs": "physics.observer.particles.masses",
                # runs 2744, 2748: the condensed ring's siblings of test_condensate, beside it
                "test_ring_heavy": "physics.modem.translation.condensate",
                "test_ring_scale": "physics.modem.translation.condensate",
                "test_meetings": "physics.modem.screen.meetings"}   # also after run 2743 moves meetings.py
FALLBACK = {"e8": "math/e8", "particles": "observer/particles", "spacetime": "observer/spacetime",
            "atoms": "observer/atoms", "nuclei": "observer/nuclei", "light": "observer/light",
            "quantum": "observer/quantum", "molecules": "observer/molecules", "thermo": "observer/matter/thermo"}


def new_dir_of(new_module: str, is_package: bool) -> str:
    parts = new_module.split(".")[1:]
    return "/".join(parts if is_package else parts[:-1])


def imported(path: str) -> list[str]:
    src = open(path).read()
    out = re.findall(r"^\s*from (physics(?:\.\w+)+) import", src, re.M)
    for m, names in re.findall(r"^\s*from (physics(?:\.\w+)*) import ([\w, ]+)$", src, re.M):
        out += [f"{m}.{n.split(' as ')[0].strip()}" for n in names.split(",")]
    return out


def main() -> int:
    pkg = modules(PKG, "physics", skip_tests=True)
    mp = {m: (package_map(m) or m) for m in pkg}
    new_set = set(mp.values())
    is_pkg_new = {n: any(o.startswith(n + ".") for o in new_set) for n in new_set}
    print("# Run 2751: the package's root split four ways. DRAFT mapping (the owner's shape of 16 Dec), not decided.")
    print("# One line a module: old dotted name -> new dotted name. A line old -> old stays. Edit, then run")
    print("#   python move_four_ways.py --table <this file> [--dry-run]     (from the checkout's root)")
    print("# A new name with modules under it is a package: its module becomes that folder's __init__.py.")
    print()
    print("# == the package ==")
    for m in sorted(pkg):
        print(f"{m} -> {mp[m]}")
    tests = modules(os.path.join(PKG, "tests"), "physics.tests", skip_tests=False)
    print()
    print("# == the tests, mirroring the package ==")
    tmap: dict[str, str] = {}
    for t in sorted(tests):
        rel = t[len("physics.tests"):].lstrip(".")
        parts = rel.split(".") if rel else []
        leaf = parts[-1] if parts else ""
        folder = parts[0] if len(parts) == 2 else ""
        new = t
        if leaf.startswith("test_") and leaf not in TEST_STAY and folder not in ("collision", "established", "laws"):
            target = TEST_BY_HAND.get(leaf)
            if target is None:
                x = leaf[len("test_"):]
                cand = f"physics.{folder}.{x}" if folder else f"physics.{x}"
                if cand in mp:
                    target = mp[cand]
            if target is not None:
                d = new_dir_of(target, is_pkg_new.get(target, False))
            else:
                # by imports: the folder most of its imports of its own old package went to
                path = os.path.join(PKG, "tests", *parts) + ".py"
                votes: dict[str, int] = {}
                for imp in imported(path):
                    best = max((o for o in mp if imp == o or imp.startswith(o + ".")), key=len, default=None)
                    if best and folder and best.startswith(f"physics.{folder}"):
                        n = mp[best]
                        dd = new_dir_of(n, is_pkg_new.get(n, False))
                        votes[dd] = votes.get(dd, 0) + 1
                d = max(sorted(votes), key=lambda k: votes[k]) if votes else FALLBACK.get(folder, folder)
            d = "/".join(d.split("/")[:3])          # the tests at most three folders deep, as the package
            new = "physics.tests" + ("." + d.replace("/", ".") if d else "") + "." + leaf
        tmap[t] = new
    # a test folder whose modules all leave goes with them (to where most of them went): its __init__ is not left behind
    for t in sorted(tests):
        kids = [k for k in tests if k.rsplit(".", 1)[0] == t]
        if kids and t != "physics.tests" and all(tmap[k] != k for k in kids):
            dests = [tmap[k].rsplit(".", 1)[0] for k in kids]
            best = max(sorted(set(dests)), key=dests.count)
            if best not in tmap.values() and best != t:
                tmap[t] = best
    for t in sorted(tests):
        print(f"{t} -> {tmap[t]}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
