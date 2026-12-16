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

from . import registry, test_alphabet, test_cache, test_counts, test_numwatch, test_turn, test_targets, test_cube, test_depth, test_hypercube_page, test_si, test_views_sheet, test_rotation_sheet, test_machine_sheet, test_scoreboard, test_numbers, test_markov, test_cheatsheet, test_config, test_labels, test_layers_sheet, test_objects, test_observer, test_paper, test_abstract, test_one_text, test_paper_sheets, test_pipeline, test_screen_figure, test_sides, test_site_status, test_storeys_below, test_textbook_labels, test_touched, test_universe, test_unskew, test_introductions, test_procedure
from . import test_layout_names
from .collision import test_collision_labels, test_collision_targets, test_plate_guards
from .established import test_est_atomic_nuclear, test_est_cosmology, test_est_electromagnetism, test_est_gauge, test_est_generations, test_est_gravitation, test_est_matter, test_est_particles, test_est_quantum, test_est_spacetime, test_est_thermodynamics
from .atoms import (test_alpha_from_the_hinge, test_atom, test_binding, test_coulomb_from_the_net, test_element_views, test_feynman_kac, test_field, test_hydrogen, test_manybody, test_outliers, test_recoil as test_atoms_recoil,
                    test_valence)
from .e8 import test_first_numbers, test_icosian, test_series_overview
from .laws import test_edge_cases, test_established, test_laws, test_views_of_the_basics
from .light import test_coupling, test_fock, test_kernel, test_light as test_light_light, test_views as test_light_views
from .machine import test_conservation, test_loop, test_plate, test_reflect, test_two_coxeter_elements, test_two_ticks, test_trinification, test_world
from .modem import test_spin_law_on_the_roots, test_why_sides, test_lepton_power, test_families_from_the_side, test_family_wheel, test_rolling_triangle, test_unification, test_e12_tick, test_families_seesaw, test_forces, test_views, test_four_frame_window, test_light, test_modem, test_momentum, test_momentum_lens, test_recoil, test_seesaw, test_places, test_screen, test_action, test_angular_momentum, test_walk_spin, test_x_spin, test_two_pairs
from .molecules import test_hydrogen as test_hydrogen_molecule, test_molecule_views, test_water, test_water_views
from .nuclei import test_census, test_chart, test_chart_shake, test_established_nuclei, test_rotor, test_deformation, test_day_split, test_few_body, test_force, test_nucleon_views, test_nucleus_views, test_period_product, test_seesaws, test_slots, test_sweep
from . import test_codata
from .particles import test_goldstones, test_colour_table, test_neutrino_table, test_phase_pairs, test_family_ladder, test_koide_table, test_higgs, test_kinematics as test_particle_kinematics, test_masses, test_measured, test_particles, test_pdg_views, test_quark_angle, test_composites, test_hand_pairing, test_quark_colour, test_mixing, test_angle_guesses, test_pmns_guesses, test_mass_law_guesses, test_mixing_broken, test_pmns_turn, test_pmns_tick, test_anomalous_moment, test_vertices
from .quantum import test_born, test_exchange, test_fermions, test_gravity_entangles, test_real_vs_complex, test_singlet, test_spin, test_thread
from .spacetime import test_cosmology, test_evaporation, test_jacobson, test_cosmos, test_modem_links, test_durations, test_gravity, test_higher, test_horizons, test_kinematics, test_stretch, test_ways, test_two_bodies
from .thermo import test_boltzmann, test_entropy, test_modem_information, test_information, test_kinematics_stat, test_surface_bits, test_temperature
from .thermo import test_superconductivity
from .thermo import test_ions_and_phonons
from .spacetime import test_dark_energy
from .spacetime import test_freeze_out, test_first_cascade

from .atoms import test_transitions
from .e8 import test_phase_reach
from .machine import test_arrow, test_bracket, test_cpt, test_cpt_sweep, test_hidden_choices, test_light_lead, test_meetings, test_one_arrow, test_photon, test_stateless
from .machine import test_screen_layers
from .machine import test_found_meetings
from .machine import test_condensate
from .machine import test_ring_heavy
from .machine import test_cpt_findings
from .machine import test_ring_scale
from .modem import test_fluid
from .modem import test_meeting_fluid
from .modem import test_meeting
from .spacetime import test_walkers_fluid
from .e8 import test_bulk_boundary
from .e8 import test_honeycomb_in_e10
from .atoms import test_many_electron
from .atoms import test_spin_orbit
from .atoms import test_nist_levels
from .atoms import test_breit
from .modem import test_tick_screen
from .modem import test_tick_sides
from .modem import test_screen_depth
from .modem import test_screen_algebra
from .modem import test_reading_point
from . import test_dictionary as test_the_dictionary
from . import test_marks
from . import test_three_sides
from .nuclei import test_crust, test_end_of_table, test_star
from .nuclei import test_white_dwarf
from .nuclei import test_white_dwarf_cooling
from .spacetime import test_echoes, test_freeze, test_kerr_newman, test_spinning
from .thermo import test_moving
from .spacetime import test_relativity_bounds, test_cosmology_bounds
from .quantum import test_foundation_bounds
from .particles import test_particle_bounds
from .nuclei import test_bbn_targets
from .modem import test_screening_targets
from .laws import test_established_reached
# the run order: the textbook view first (its labels are read by main), then the package's ladder, folder by folder
MODULES: tuple[tuple[str, ModuleType], ...] = (
    ("paper", test_paper), ("cheat sheet", test_cheatsheet), ("paper sheets", test_paper_sheets), ("site status", test_site_status), ("established", test_established), ("established/atomic_nuclear", test_est_atomic_nuclear), ("established/cosmology", test_est_cosmology), ("established/electromagnetism", test_est_electromagnetism), ("established/gauge", test_est_gauge), ("established/generations", test_est_generations), ("established/gravitation", test_est_gravitation), ("established/matter", test_est_matter), ("established/particles", test_est_particles), ("established/quantum", test_est_quantum), ("established/spacetime", test_est_spacetime), ("established/thermodynamics", test_est_thermodynamics), ("laws", test_laws), ("edge cases", test_edge_cases), ("views of the basics", test_views_of_the_basics),
    ("scoreboard", test_scoreboard),
    ("config", test_config), ("cache", test_cache), ("alphabet", test_alphabet), ("counts", test_counts), ("turn", test_turn), ("targets", test_targets), ("abstract", test_abstract), ("one text", test_one_text), ("introductions", test_introductions), ("procedure", test_procedure), ("touched", test_touched), ("labels", test_labels), ("textbook labels", test_textbook_labels), ("objects", test_objects),
    ("e8/icosian", test_icosian), ("e8/series overview", test_series_overview), ("e8/first numbers", test_first_numbers), ("storeys below", test_storeys_below), ("layers sheet", test_layers_sheet),
    ("machine/plate", test_plate), ("machine/loop", test_loop), ("machine/world", test_world), ("machine/reflect", test_reflect), ("machine/conservation", test_conservation), ("machine/two coxeter elements", test_two_coxeter_elements), ("machine/two ticks", test_two_ticks), ("machine/trinification", test_trinification), ("universe", test_universe),
    ("collision/plate guards", test_plate_guards), ("collision/labels", test_collision_labels), ("collision/targets", test_collision_targets),
    ("modem", test_modem), ("modem/why sides", test_why_sides), ("modem/lepton power", test_lepton_power), ("modem/screen", test_screen), ("modem/four-frame window", test_four_frame_window), ("modem/places", test_places), ("modem/e12 tick", test_e12_tick), ("modem/light", test_light), ("modem/momentum", test_momentum), ("modem/momentum lens", test_momentum_lens), ("modem/recoil", test_recoil), ("modem/seesaw", test_seesaw), ("modem/families seesaw", test_families_seesaw), ("modem/views", test_views), ("modem/forces", test_forces), ("screen figure", test_screen_figure), ("pipeline", test_pipeline), ("observer", test_observer), ("sides", test_sides), ("modem/action", test_action), ("modem/angular momentum", test_angular_momentum), ("modem/walk spin", test_walk_spin), ("modem/x spin", test_x_spin), ("modem/two pairs", test_two_pairs),
    ("layout names", test_layout_names),
    ("spacetime/cosmology", test_cosmology), ("spacetime/cosmos", test_cosmos), ("spacetime/modem links", test_modem_links), ("spacetime/durations", test_durations), ("spacetime/gravity", test_gravity), ("spacetime/higher", test_higher), ("spacetime/kinematics", test_kinematics), ("spacetime/stretch", test_stretch), ("spacetime/ways", test_ways), ("spacetime/two bodies", test_two_bodies),
    ("particles", test_particles), ("particles/kinematics", test_particle_kinematics), ("particles/masses", test_masses), ("particles/vertices", test_vertices),
    ("particles/higgs", test_higgs), ("particles/goldstones", test_goldstones), ("particles/phase pairs", test_phase_pairs), ("particles/family ladder", test_family_ladder), ("particles/koide table", test_koide_table), ("particles/neutrino table", test_neutrino_table), ("particles/colour table", test_colour_table), ("particles/pdg data", test_measured), ("particles/pdg views", test_pdg_views), ("particles/quark angle", test_quark_angle), ("particles/composites", test_composites), ("particles/hand pairing", test_hand_pairing), ("particles/quark colour", test_quark_colour), ("particles/mixing", test_mixing), ("particles/angle guesses", test_angle_guesses), ("particles/pmns guesses", test_pmns_guesses), ("particles/mass law guesses", test_mass_law_guesses), ("particles/mixing broken", test_mixing_broken), ("particles/pmns turn", test_pmns_turn), ("particles/pmns tick", test_pmns_tick), ("particles/anomalous moment", test_anomalous_moment), ("codata", test_codata),
    ("quantum/born", test_born), ("quantum/spin", test_spin), ("quantum/gravity_entangles", test_gravity_entangles), ("spacetime/horizons", test_horizons), ("spacetime/evaporation", test_evaporation), ("spacetime/jacobson", test_jacobson), ("quantum/exchange", test_exchange),
    ("quantum/fermions", test_fermions), ("quantum/thread", test_thread), ("quantum/singlet", test_singlet), ("quantum/real vs complex", test_real_vs_complex),
    ("light", test_light_light), ("light/kernel", test_kernel), ("light/fock", test_fock), ("light/coupling", test_coupling), ("light/views", test_light_views),
    ("nuclei/seesaws", test_seesaws), ("nuclei/nucleon views", test_nucleon_views), ("nuclei/nucleus views", test_nucleus_views), ("nuclei/slots", test_slots), ("nuclei/day_split", test_day_split),
    ("nuclei/force", test_force), ("nuclei/census", test_census), ("nuclei/few_body", test_few_body),
    ("nuclei/sweep", test_sweep), ("nuclei/chart", test_chart), ("nuclei/chart shake", test_chart_shake), ("nuclei/established", test_established_nuclei), ("nuclei/rotor", test_rotor), ("nuclei/deformation", test_deformation), ("nuclei/period product", test_period_product),
    ("atoms", test_atom), ("atoms/binding", test_binding), ("atoms/hydrogen", test_hydrogen), ("atoms/recoil", test_atoms_recoil),
    ("atoms/valence", test_valence), ("atoms/element views", test_element_views), ("atoms/outliers", test_outliers), ("atoms/feynman_kac", test_feynman_kac),
    ("atoms/manybody", test_manybody), ("atoms/field", test_field), ("atoms/coulomb from the net", test_coulomb_from_the_net), ("atoms/alpha from the hinge", test_alpha_from_the_hinge), ("modem/spin law on the roots", test_spin_law_on_the_roots), ("modem/families from the side", test_families_from_the_side), ("modem/family wheel", test_family_wheel), ("modem/rolling triangle", test_rolling_triangle), ("cube", test_cube), ("depth", test_depth), ("si", test_si), ("hypercube page", test_hypercube_page), ("views sheet", test_views_sheet), ("rotation sheet", test_rotation_sheet), ("machine sheet", test_machine_sheet), ("numbers", test_numbers), ("numwatch", test_numwatch), ("markov", test_markov), ("modem/unification", test_unification), ("unskew", test_unskew),
    ("molecules/hydrogen", test_hydrogen_molecule), ("molecules/molecule views", test_molecule_views), ("molecules/water", test_water), ("molecules/water views", test_water_views),
    ("thermo/boltzmann", test_boltzmann), ("thermo/information", test_information), ("thermo/kinematics", test_kinematics_stat), ("thermo/temperature", test_temperature), ("thermo/entropy", test_entropy), ("thermo/modem_information", test_modem_information), ("thermo/surface_bits", test_surface_bits), ("thermo/superconductivity", test_superconductivity),
    ("atoms/transitions", test_transitions), ("e8/phase reach", test_phase_reach), ("machine/arrow", test_arrow), ("machine/bracket", test_bracket), ("machine/cpt", test_cpt), ("machine/cpt sweep", test_cpt_sweep), ("machine/hidden choices", test_hidden_choices), ("machine/meetings", test_meetings), ("machine/one arrow", test_one_arrow), ("machine/photon", test_photon), ("machine/light lead", test_light_lead), ("machine/stateless", test_stateless), ("nuclei/crust", test_crust), ("nuclei/end of table", test_end_of_table), ("nuclei/star", test_star), ("spacetime/echoes", test_echoes), ("spacetime/freeze", test_freeze), ("spacetime/kerr newman", test_kerr_newman), ("spacetime/spinning", test_spinning), ("thermo/moving", test_moving),
    ("nuclei/white dwarf", test_white_dwarf),
    ("nuclei/white dwarf cooling", test_white_dwarf_cooling),
    ("machine/screen layers", test_screen_layers),
    ("machine/found meetings", test_found_meetings),
    ("machine/condensate", test_condensate),
    ("machine/ring_heavy", test_ring_heavy),
    ("machine/cpt findings", test_cpt_findings),
    ("machine/ring_scale", test_ring_scale),
    ("modem/fluid", test_fluid),
    ("modem/meeting fluid", test_meeting_fluid),
    ("modem/meeting", test_meeting),
    ("spacetime/walkers fluid", test_walkers_fluid),
    ("thermo/ions and phonons", test_ions_and_phonons), ("spacetime/dark energy", test_dark_energy),
    ("spacetime/freeze-out", test_freeze_out), ("spacetime/first cascade", test_first_cascade),
    ("e8/bulk boundary", test_bulk_boundary),
    ("e8/honeycomb in e10", test_honeycomb_in_e10),
    ("atoms/many electron", test_many_electron),
    ("atoms/spin orbit", test_spin_orbit),
    ("atoms/nist levels", test_nist_levels),
    ("atoms/breit", test_breit),
    ("modem/tick screen", test_tick_screen),
    ("modem/tick sides", test_tick_sides),
    ("modem/screen depth", test_screen_depth),
    ("modem/screen in the algebra", test_screen_algebra),
    ("modem/reading point", test_reading_point),
    ("the dictionary", test_the_dictionary),
    ("marks", test_marks),
    ("three sides", test_three_sides),
    ("spacetime/relativity bounds", test_relativity_bounds), ("spacetime/cosmology bounds", test_cosmology_bounds),
    ("quantum/foundation bounds", test_foundation_bounds), ("particles/particle bounds", test_particle_bounds),
    ("nuclei/bbn targets", test_bbn_targets), ("modem/screening targets", test_screening_targets),
    ("laws/established reached", test_established_reached),
)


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
    for label, mod in MODULES:
        run_module(mod, label, results)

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
