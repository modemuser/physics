"""Run every experiment of the core: the paper's numbers (test_paper), the established results (test_established) and the named laws
(test_laws).  One line per test with a mark and its id, then the counts.

    .venv/bin/python -m physics.tests.run_all            # about 15 seconds
    CORE_SLOW=1 .venv/bin/python -m physics.tests.run_all  # also the tests a module lists in its SLOW

Marks: ok, FAIL (the package and the registry disagree, or a port is wrong: nothing is adjusted to make a test pass), skip
(a test that returned 'skip', or a slow test without CORE_SLOW=1). UNTICKED: a test of an established result passes while
the registry still marks it hollow; the run fails until the box is ticked. CI runs this (the job 'experiments').
"""
from __future__ import annotations

import os
import re
import sys
import time
import traceback
from collections import Counter
from types import ModuleType
from typing import Callable, cast

from . import registry, test_coupling, test_atom, test_born, test_boltzmann, test_config, test_established, test_feynman_kac, test_fermions, test_exchange, test_hydrogen, test_information, test_laws, test_light, test_light_kernel, test_light_nucleus, test_manybody, test_masses, test_nucleon_force, test_nucleus, test_plate, test_modem, test_observer, test_particles, test_paper, test_pipeline, test_screen, test_spin, test_thread, test_field, test_higgs, test_icosian, test_molecule, test_outliers, test_twobody, test_valence, test_vertices, test_slots, test_day_split, test_seesaws, test_few_body, test_sweep, test_labels, test_dictionary, test_loop, test_water, test_objects, test_textbook_labels


def _id(name: str) -> str:
    m = re.match(r"test_CRY_NEW_(\d+)", name)
    if m:
        return f"CRY-NEW-{m.group(1)}"
    m = re.match(r"test_(H|CRY)_(\d+)", name)
    if m:
        return f"{m.group(1)}-{m.group(2)}"
    m = re.search(r"_(CRY|BOT|COS)_(\d+)", name)
    return f"{m.group(1)}-{m.group(2)}" if m else "paper"


def run_module(mod: ModuleType, label: str, results: list[tuple[str, str, str]]) -> None:
    slow: set[str] = set(getattr(mod, "SLOW", []))
    items: list[tuple[str, Callable[[], object]]] = [
        (n, cast(Callable[[], object], f))
        for n, f in vars(mod).items()
        if n.startswith("test_") and callable(f)
    ]
    for name, fn in sorted(items):
        t0 = time.time()
        if name in slow and os.environ.get("CORE_SLOW") != "1":
            mark, msg = "skip", "slow (CORE_SLOW=1)"
        else:
            try:
                r = fn()
                mark, msg = ("skip", "returned skip") if r == "skip" else ("ok", "")
            except Exception as e:      # noqa: BLE001
                mark, msg = "FAIL", f"{type(e).__name__}: {e}"
                if os.environ.get("CORE_TRACE"):
                    traceback.print_exc()
        dt = time.time() - t0
        results.append((label, name, mark))
        print(f"{mark:4s}  {_id(name):9s} {name}  ({dt:.1f}s) {msg}")


def main() -> int:
    t0 = time.time()
    results: list[tuple[str, str, str]] = []
    run_module(test_paper, "paper", results)
    run_module(test_established, "established", results)
    run_module(test_laws, "laws", results)
    run_module(test_screen, "screen", results)
    run_module(test_light, "light", results)
    run_module(test_vertices, "vertices", results)
    run_module(test_modem, "modem", results)
    run_module(test_observer, "observer", results)
    run_module(test_particles, "particles", results)
    run_module(test_masses, "masses", results)
    run_module(test_light_kernel, "light_kernel", results)
    run_module(test_coupling, "coupling", results)
    run_module(test_exchange, "exchange", results)
    run_module(test_light_nucleus, "light_nucleus", results)
    run_module(test_information, "information", results)
    run_module(test_pipeline, "pipeline", results)
    run_module(test_hydrogen, "hydrogen", results)
    run_module(test_boltzmann, "boltzmann", results)
    run_module(test_feynman_kac, "feynman_kac", results)
    run_module(test_fermions, "fermions", results)
    run_module(test_twobody, "twobody", results)
    run_module(test_born, "born", results)
    run_module(test_nucleon_force, "nucleon_force", results)
    run_module(test_nucleus, "nucleus", results)
    run_module(test_plate, "plate", results)
    run_module(test_valence, "valence", results)
    run_module(test_molecule, "molecule", results)
    run_module(test_water, "water", results)
    run_module(test_field, "field", results)
    run_module(test_outliers, "outliers", results)
    run_module(test_icosian, "icosian", results)
    run_module(test_higgs, "higgs", results)
    run_module(test_slots, "slots", results)
    run_module(test_day_split, "day_split", results)
    run_module(test_seesaws, "seesaws", results)
    run_module(test_objects, "objects", results)
    run_module(test_textbook_labels, "textbook labels", results)
    run_module(test_labels, "labels", results)
    run_module(test_dictionary, "dictionary", results)
    run_module(test_loop, "loop", results)
    run_module(test_few_body, "few_body", results)
    run_module(test_sweep, "sweep", results)
    run_module(test_config, "config", results)
    run_module(test_atom, "atom", results)
    run_module(test_thread, "thread", results)
    run_module(test_manybody, "manybody", results)
    run_module(test_spin, "spin", results)

    dia = registry.established()
    state = {str(d["id"]): str(d["state"]) for d in dia}
    tested_d = {_id(n) for l, n, _m in results if l == "established"}
    passed_d = {_id(n) for l, n, m in results if l == "established" and m == "ok"}
    laws = registry.named_laws()
    whole = [r for r in laws if r["status"] == "proven" and r.get("whole")]
    part = [r for r in laws if r["status"] == "proven" and not r.get("whole")]
    tested_l = {_id(n) for l, n, _m in results if l == "laws"}
    passed_l = {_id(n) for l, n, m in results if l == "laws" and m == "ok"}

    c = Counter(state.values())
    print()
    print("established results         in registry   tested   passed")
    for st in ("filled", "part", "different", "not_evaded"):
        ids = [i for i, s in state.items() if s == st]
        print(f"  {st:24s} {len(ids):6d} {len([i for i in ids if i in tested_d]):9d} {len([i for i in ids if i in passed_d]):8d}")
    print(f"  {'other states (not tested)':24s} {sum(v for k, v in c.items() if k not in ('filled', 'part', 'different', 'not_evaded')):6d} {0:9d} {0:8d}")
    print(f"  {'all':24s} {len(dia):6d} {len(tested_d):9d} {len(passed_d):8d}")
    print("laws                        in registry   tested   passed")
    print(f"  {'whole':24s} {len(whole):6d} {len([r for r in whole if str(r['id']) in tested_l]):9d} {len([r for r in whole if str(r['id']) in passed_l]):8d}")
    print(f"  {'part':24s} {len(part):6d} {len([r for r in part if str(r['id']) in tested_l]):9d} {len([r for r in part if str(r['id']) in passed_l]):8d}")
    # The box follows the test: a passing test for an established result still marked hollow means the registry has
    # not been ticked (registry/established.json: set its state and records). CI runs this, so the box cannot lag.
    untick = sorted(i for i in passed_d if state.get(i) == "hollow")
    for i in untick:
        print(f"UNTICKED {i}: its test passes but registry/established.json still says hollow")
    cnt = Counter(m for _, _, m in results)
    print(f"\npassed {cnt['ok']}, failed {cnt['FAIL']}, skipped {cnt['skip']}, unticked {len(untick)}   ({time.time() - t0:.1f} s)")
    return 1 if cnt["FAIL"] or untick else 0


if __name__ == "__main__":
    sys.exit(main())
