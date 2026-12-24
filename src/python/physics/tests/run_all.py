"""Run every experiment of the core: the paper's numbers (test_paper), the established results (test_established) and the named laws
(test_laws).  One `start` line before each test, one line per test with a mark and its id, then the counts.

    .venv/bin/python -m physics.tests.run_all              # level 1: the laws, the guards and the pins
    .venv/bin/python -m physics.tests.run_all --level 2    # also the level-2 modules (every measured table whole, the sweeps)
    CORE_SLOW=1 .venv/bin/python -m physics.tests.run_all  # also the tests a module lists in its SLOW
    .venv/bin/python -m physics.tests.run_all --from 197 --first 60   # a slice of MODULES: 60 modules from index 197
    .venv/bin/python -m physics.tests.run_all --limit 900  # another default time limit a test, in seconds

Marks: ok, FAIL (the package and the registry disagree, or a port is wrong: nothing is adjusted to make a test pass), skip
(a test that returned 'skip', or a slow test without CORE_SLOW=1). UNTICKED: a test of an established result passes while
the registry still marks it hollow; the run fails until the box is ticked. CI runs this (the job 'experiments').

The run says by itself where it stalls, and stops (18 Dec: a full run sat silent at one core for eight hours, its log
1,500 lines behind in Python's buffer):
  - every line is flushed, and `start <label> <test>` is printed before a test starts, so a log read at any moment ends
    with the test that is running;
  - a test has a time limit: its module's own `TIME_LIMIT` (seconds, the constant tools/commit.py reads) if it states
    one, else DEFAULT_LIMIT. Past it, every thread's Python stack is written to the log (faulthandler), then
    `STALL <label> <test> after <s> s`, and the run and the children it started are killed (exit by SIGKILL, not 0).
    A small watchdog process does it from outside (WATCHDOG): a thread or a Python signal handler inside never runs
    while a C loop holds the interpreter's lock;
  - levels as tools/levels.py and tools/commit.py read them: a module stating `LEVEL = 2` is run only with --level 2;
    without it, the last line lists every module left out;
  - a test that leaves a setting changed is a FAIL naming the setting, and the ledger is put back before the next test
    (off the defaults physics.cache computes everything afresh, so one setting left changed slows every test after it).
"""
from __future__ import annotations

import argparse
import faulthandler
import os
import re
import signal
import subprocess
import sys
import time
import traceback
from collections import Counter
from types import ModuleType
import functools
import importlib
from pathlib import Path
from typing import TYPE_CHECKING, Any, Callable, Iterable, Sequence, cast

from physics import config
from . import registry

if TYPE_CHECKING:
    MODULES: tuple[tuple[str, ModuleType], ...]


def _not_listed(listed: Iterable[ModuleType]) -> tuple[tuple[str, ModuleType], ...]:
    """every other tests/**/test_*.py, in the order of its path: a new test file is in the suite without an entry below"""
    here = Path(__file__).resolve().parent
    have = {m.__name__ for m in listed}
    out = []
    for p in sorted(here.rglob("test_*.py")):
        rel = p.relative_to(here).with_suffix("")
        name = ".".join((__package__ or "physics.tests", *rel.parts))
        if name not in have:
            out.append(("/".join((*rel.parts[:-1], rel.name.removeprefix("test_"))), importlib.import_module(name)))
    return tuple(out)


@functools.lru_cache(maxsize=1)
def _load_modules() -> tuple[tuple[str, ModuleType], ...]:
    from . import (test_ansatze, test_cache, test_order_in_use, test_order_sweep, test_numwatch, test_targets, test_run_all, test_hypercube_page, test_numbers, test_config,
                   test_objects, test_paper, test_abstract, test_one_text, test_paper_sheets, test_screen_figure,
                   test_sides, test_site_status, test_touched, test_introductions, test_procedure,
                   test_commit_tool, test_ledger_fuzz, test_ledger_fuzz_pins, test_se_read_graph,
                   test_se_mutation, test_se_coupling, test_se_dsm, test_se_impact, test_se_temporal, test_se_covering_array, test_se_rescue_relations)
    from .math import test_universe_count, test_alphabet, test_counts, test_turn, test_cube, test_depth, test_markov
    from .math import test_tick_and_bit, test_tree
    from .observer import (test_si, test_scoreboard, test_labels, test_observer, test_pipeline, test_textbook_labels,
                           test_universe)
    from .observer.sheets import (test_views_sheet, test_rotation_sheet, test_machine_sheet, test_cheatsheet,
                                  test_layers_sheet, test_storeys_below, test_unskew)
    from . import test_layout_names
    from .collision import test_collision_labels, test_collision_targets, test_raster_guards as test_raster_guards
    from .established import test_est_atomic_nuclear, test_est_cosmology, test_est_electromagnetism, test_est_gauge, test_est_generations, test_est_gravitation, test_est_matter, test_est_particles, test_est_quantum, test_est_spacetime, test_est_thermodynamics
    from .observer.atoms import (test_alpha_from_the_hinge, test_atom, test_binding, test_coulomb_from_the_net,
                                 test_element_views, test_feynman_kac, test_hydrogen, test_outliers,
                                 test_recoil as test_atoms_recoil, test_valence)
    from .observer.atoms.field import test_field
    from .observer.atoms.walkers import test_manybody
    from .math.e8 import test_first_numbers, test_series_overview
    from .laws import test_edge_cases, test_established, test_laws, test_views_of_the_basics
    from .observer.light import (test_coupling, test_fock, test_kernel, test_light as test_light_light,
                                 test_views as test_light_views)
    from .machine import test_conservation, test_two_coxeter_elements, test_published_relatives, test_chronon as test_chronons, test_labels as test_machine_labels
    from .modem.modulation import test_loop, test_two_ticks
    from .modem.screen import test_raster as test_raster, test_reflect
    from .modem.translation import test_trinification
    from .modem import (test_spin_law_on_the_roots, test_families_seesaw, test_forces, test_views,
                        test_four_frame_window, test_light, test_modem, test_momentum_lens, test_recoil, test_seesaw)
    from .modem.modulation import test_why_sides, test_lepton_power
    from .modem.translation import (test_families_from_the_side, test_family_wheel, test_unification, test_momentum,
                                    test_action, test_angular_momentum, test_walk_spin, test_x_spin)
    from .observer.particles import test_rolling_triangle
    from .modem.stack import test_bit_readings, test_boosts, test_e12_tick, test_order_tick, test_size_two
    from .modem import test_twos
    from .modem.screen import test_places, test_screen, test_feynman
    from .modem.demodulation import test_two_pairs
    from .modem.demodulation import test_meeting_by_demodulation
    from .modem.demodulation import test_meeting_weights
    from .modem.demodulation import test_meeting_headings
    from .modem import test_body
    from .modem import test_interaction
    from .modem import test_coincidence
    from .modem import test_cold_start
    from .observer.molecules import (test_hydrogen as test_hydrogen_molecule, test_molecule_views, test_water,
                                     test_water_views)
    from .observer.nuclei import (test_census, test_chart, test_chart_shake, test_established_nuclei, test_rotor,
                                  test_deformation, test_day_split, test_few_body, test_nucleon_views,
                                  test_nucleus_views, test_period_product, test_seesaws, test_slots, test_sweep)
    from .observer.nuclei.force import test_force
    from . import test_codata
    from .math.kind import test_particles
    from .observer.particles import test_goldstones
    from .observer.particles import (test_colour_table, test_neutrino_table, test_phase_pairs, test_family_ladder,
                                     test_koide_table, test_higgs, test_kinematics as test_particle_kinematics,
                                     test_masses, test_measured, test_pdg_views, test_neutron_proton_step, test_quark_angle, test_composites, test_neutral_partner,
                                     test_hand_pairing, test_quark_colour, test_mixing, test_angle_guesses,
                                     test_pmns_guesses, test_mass_law_guesses, test_mixing_broken, test_pmns_turn,
                                     test_pmns_tick, test_anomalous_moment, test_vertices)
    from .observer.quantum import (test_born, test_exchange, test_fermions, test_gravity_entangles, test_real_vs_complex,
                                   test_singlet, test_spin, test_thread)
    from .observer.spacetime import (test_cosmology, test_evaporation, test_jacobson, test_modem_links, test_durations,
                                     test_gravity, test_higher, test_horizons, test_kinematics, test_stretch, test_ways,
                                     test_two_bodies)
    from .observer import test_cosmos
    from .observer.matter.thermo import (test_boltzmann, test_entropy, test_modem_information, test_information,
                                         test_kinematics_stat, test_surface_bits, test_temperature)
    from .observer.matter.thermo import test_superconductivity
    from .observer.matter.thermo import test_ions_and_phonons
    from .observer.spacetime import test_dark_energy
    from .observer.spacetime import test_freeze_out, test_first_cascade, test_pair_freeze_out, test_reheating

    from .observer.atoms import test_transitions
    from .machine import (test_arrow, test_bracket, test_cpt, test_cpt_sweep, test_hidden_choices, test_light_lead,
                          test_stateless)
    from .modem.screen import test_meetings, test_photon
    from .modem.modulation import test_one_arrow
    from .machine import test_screen_layers
    from .machine import test_found_meetings
    from .modem.translation import test_condensate
    from .modem.translation import test_ring_heavy
    from .machine import test_cpt_findings
    from .modem.translation import test_ring_scale
    from .modem.screen import test_fluid
    from .modem.screen import test_meeting_fluid
    from .modem.screen import test_meeting
    from .observer.spacetime import test_walkers_fluid
    from .math.e8 import test_bulk_boundary
    from .math.e8 import test_orders
    from .math.e8 import test_honeycomb_in_e10
    from .observer.atoms import test_many_electron
    from .observer.atoms import test_correlated
    from .observer.atoms import test_spin_orbit
    from .observer.atoms import test_nist_levels, test_nist_pins
    from .observer.atoms import test_breit
    from .modem.screen import test_tick_screen
    from .modem.modulation import test_tick_sides
    from .modem.modulation import test_mass_scale
    from .modem.modulation import test_one_seesaw
    from .modem.screen import test_screen_depth
    from .modem.screen import test_screen_algebra
    from .modem.projection import test_reading_point
    from .observer import test_dictionary as test_the_dictionary
    from .observer import test_one_dictionary
    from . import test_marks
    from . import test_three_sides
    from .observer.matter import test_crust, test_star
    from .observer.nuclei import test_end_of_table
    from .observer.nuclei import test_decays
    from .observer.matter import test_white_dwarf
    from .observer.matter import test_white_dwarf_cooling
    from .observer.quantum import test_antimatter
    from .observer.spacetime import test_echoes, test_freeze, test_kerr_newman, test_spinning
    from .observer.matter.thermo import test_moving
    from .observer.spacetime import test_relativity_bounds, test_cosmology_bounds
    from .observer.quantum import test_foundation_bounds
    from .observer.particles import test_particle_bounds
    from .machine import test_alphabet_machine
    from .modem import test_alphabet_modem
    from .observer import test_alphabet_observer
    from .machine import test_counts_machine
    from .modem import test_counts_modem
    from .observer import test_counts_observer
    from .modem import test_tick_and_bit_modem
    from .observer import test_tick_and_bit_observer
    from .modem import test_tree_modem
    from .machine import test_turn_machine
    from .modem import test_turn_modem
    from .observer import test_turn_observer
    from .machine import test_universe_count_machine
    from .observer import test_universe_count_observer
    from .machine import test_bulk_boundary_machine
    from .modem import test_bulk_boundary_modem
    from .observer import test_bulk_boundary_observer
    from .modem import test_first_numbers_modem
    from .observer import test_first_numbers_observer
    from .modem import test_honeycomb_in_e10_modem
    from .machine import test_icosian_machine
    from .modem import test_icosian_modem
    from .machine import test_orders_machine
    from .modem import test_orders_modem
    from .observer import test_orders_observer
    from .modem import test_phase_reach_modem
    from .observer import test_phase_reach_observer
    from .machine import test_series_overview_machine
    from .modem import test_series_overview_modem
    from .observer import test_series_overview_observer
    from .modem import test_particles_modem
    from .observer.particles import test_particles_observer
    from .observer.nuclei import test_bbn_targets
    from .modem.projection import test_screening_targets
    from .laws import test_established_reached
    # the run order: the textbook view first (its labels are read by main), then the package's ladder, folder by folder
    listed: tuple[tuple[str, ModuleType], ...] = (
        ("paper", test_paper), ("cheat sheet", test_cheatsheet), ("paper sheets", test_paper_sheets), ("site status", test_site_status), ("established", test_established), ("established/atomic_nuclear", test_est_atomic_nuclear), ("established/cosmology", test_est_cosmology), ("established/electromagnetism", test_est_electromagnetism), ("established/gauge", test_est_gauge), ("established/generations", test_est_generations), ("established/gravitation", test_est_gravitation), ("established/matter", test_est_matter), ("established/particles", test_est_particles), ("established/quantum", test_est_quantum), ("established/spacetime", test_est_spacetime), ("established/thermodynamics", test_est_thermodynamics), ("laws", test_laws), ("edge cases", test_edge_cases), ("views of the basics", test_views_of_the_basics),
        ("scoreboard", test_scoreboard),
        ("config", test_config), ("universe count", test_universe_count), ("machine/universe count", test_universe_count_machine), ("observer/universe count", test_universe_count_observer), ("ansatze", test_ansatze), ("cache", test_cache), ("order in use", test_order_in_use), ("order sweep", test_order_sweep), ("alphabet", test_alphabet), ("machine/alphabet", test_alphabet_machine), ("modem/alphabet", test_alphabet_modem), ("observer/alphabet", test_alphabet_observer), ("counts", test_counts), ("machine/counts", test_counts_machine), ("modem/counts", test_counts_modem), ("observer/counts", test_counts_observer), ("turn", test_turn), ("machine/turn", test_turn_machine), ("modem/turn", test_turn_modem), ("observer/turn", test_turn_observer), ("targets", test_targets), ("abstract", test_abstract), ("one text", test_one_text), ("introductions", test_introductions), ("procedure", test_procedure), ("commit tool", test_commit_tool), ("touched", test_touched), ("labels", test_labels), ("textbook labels", test_textbook_labels), ("objects", test_objects),
        ("machine/icosian", test_icosian_machine), ("modem/icosian", test_icosian_modem), ("e8/series overview", test_series_overview), ("machine/series overview", test_series_overview_machine), ("modem/series overview", test_series_overview_modem), ("observer/series overview", test_series_overview_observer), ("e8/first numbers", test_first_numbers), ("modem/first numbers", test_first_numbers_modem), ("observer/first numbers", test_first_numbers_observer), ("storeys below", test_storeys_below), ("layers sheet", test_layers_sheet),
        ("modem/screen/raster", test_raster), ("modem/modulation/loop", test_loop), ("machine/chronon", test_chronons), ("machine/labels", test_machine_labels), ("modem/screen/reflect", test_reflect), ("machine/conservation", test_conservation), ("machine/two coxeter elements", test_two_coxeter_elements), ("machine/published relatives", test_published_relatives), ("machine/two ticks", test_two_ticks), ("modem/translation/trinification", test_trinification), ("universe", test_universe),
        ("collision/raster guards", test_raster_guards), ("collision/labels", test_collision_labels), ("collision/targets", test_collision_targets),
        ("modem", test_modem), ("modem/why sides", test_why_sides), ("modem/lepton power", test_lepton_power), ("modem/screen/__init__", test_screen), ("modem/four-frame window", test_four_frame_window), ("modem/screen/places", test_places), ("modem/screen/feynman", test_feynman), ("modem/e12 tick", test_e12_tick), ("modem/stack/size two", test_size_two), ("modem/stack/order tick", test_order_tick), ("math/e8/orders", test_orders), ("machine/orders", test_orders_machine), ("modem/orders", test_orders_modem), ("observer/orders", test_orders_observer), ("modem/stack/bit readings", test_bit_readings), ("modem/light", test_light), ("modem/translation/momentum", test_momentum), ("modem/momentum lens", test_momentum_lens), ("modem/recoil", test_recoil), ("modem/seesaw", test_seesaw), ("modem/families seesaw", test_families_seesaw), ("modem/views", test_views), ("modem/forces", test_forces), ("screen figure", test_screen_figure), ("pipeline", test_pipeline), ("observer", test_observer), ("sides", test_sides), ("modem/translation/action", test_action), ("modem/angular momentum", test_angular_momentum), ("modem/walk spin", test_walk_spin), ("modem/x spin", test_x_spin), ("modem/two pairs", test_two_pairs), ("modem/meeting by demodulation", test_meeting_by_demodulation), ("modem/meeting weights", test_meeting_weights), ("modem/meeting headings", test_meeting_headings), ("modem/body", test_body), ("modem/interaction", test_interaction), ("modem/stack/boosts", test_boosts), ("modem/twos", test_twos), ("modem/coincidence", test_coincidence), ("modem/cold start", test_cold_start),
        ("layout names", test_layout_names),
        ("observer/spacetime/cosmology", test_cosmology), ("observer/spacetime/cosmos", test_cosmos), ("spacetime/modem links", test_modem_links), ("observer/spacetime/durations", test_durations), ("observer/spacetime/gravity", test_gravity), ("observer/spacetime/higher", test_higher), ("observer/spacetime/kinematics", test_kinematics), ("observer/spacetime/stretch", test_stretch), ("observer/spacetime/ways", test_ways), ("spacetime/two bodies", test_two_bodies),
        ("particles", test_particles), ("modem/particles", test_particles_modem), ("observer/particles/particles", test_particles_observer), ("observer/particles/kinematics", test_particle_kinematics), ("observer/particles/masses", test_masses), ("observer/particles/vertices", test_vertices),
        ("observer/particles/higgs", test_higgs), ("observer/particles/goldstones", test_goldstones), ("particles/phase pairs", test_phase_pairs), ("particles/family ladder", test_family_ladder), ("particles/koide table", test_koide_table), ("particles/neutrino table", test_neutrino_table), ("particles/colour table", test_colour_table), ("particles/pdg data", test_measured), ("particles/pdg views", test_pdg_views), ("particles/neutron proton step", test_neutron_proton_step), ("particles/quark angle", test_quark_angle), ("observer/particles/composites", test_composites), ("observer/particles/neutral partner", test_neutral_partner), ("particles/hand pairing", test_hand_pairing), ("particles/quark colour", test_quark_colour), ("observer/particles/mixing", test_mixing), ("particles/angle guesses", test_angle_guesses), ("particles/pmns guesses", test_pmns_guesses), ("particles/mass law guesses", test_mass_law_guesses), ("particles/mixing broken", test_mixing_broken), ("particles/pmns turn", test_pmns_turn), ("particles/pmns tick", test_pmns_tick), ("particles/anomalous moment", test_anomalous_moment), ("codata", test_codata),
        ("observer/quantum/born", test_born), ("observer/quantum/spin", test_spin), ("observer/quantum/gravity_entangles", test_gravity_entangles), ("observer/spacetime/horizons", test_horizons), ("observer/spacetime/evaporation", test_evaporation), ("observer/spacetime/jacobson", test_jacobson), ("observer/quantum/exchange", test_exchange),
        ("observer/quantum/fermions", test_fermions), ("observer/quantum/thread", test_thread), ("observer/quantum/singlet", test_singlet), ("quantum/real vs complex", test_real_vs_complex),
        ("light", test_light_light), ("observer/light/kernel", test_kernel), ("observer/light/fock", test_fock), ("observer/light/coupling", test_coupling), ("observer/light/views", test_light_views),
        ("observer/nuclei/seesaws", test_seesaws), ("nuclei/nucleon views", test_nucleon_views), ("nuclei/nucleus views", test_nucleus_views), ("observer/nuclei/slots", test_slots), ("observer/nuclei/day_split", test_day_split),
        ("observer/nuclei/force", test_force), ("observer/nuclei/census", test_census), ("observer/nuclei/few_body", test_few_body),
        ("observer/nuclei/sweep", test_sweep), ("observer/nuclei/chart", test_chart), ("nuclei/chart shake", test_chart_shake), ("observer/nuclei/established", test_established_nuclei), ("observer/nuclei/rotor", test_rotor), ("observer/nuclei/deformation", test_deformation), ("nuclei/period product", test_period_product),
        ("atoms", test_atom), ("observer/atoms/binding", test_binding), ("observer/atoms/hydrogen", test_hydrogen), ("observer/atoms/recoil", test_atoms_recoil),
        ("observer/atoms/valence", test_valence), ("atoms/element views", test_element_views), ("observer/atoms/outliers", test_outliers), ("observer/atoms/feynman_kac", test_feynman_kac),
        ("observer/atoms/manybody", test_manybody), ("observer/atoms/field", test_field), ("atoms/coulomb from the net", test_coulomb_from_the_net), ("atoms/alpha from the hinge", test_alpha_from_the_hinge), ("modem/spin law on the roots", test_spin_law_on_the_roots), ("modem/families from the side", test_families_from_the_side), ("modem/family wheel", test_family_wheel), ("modem/rolling triangle", test_rolling_triangle), ("cube", test_cube), ("tick and bit", test_tick_and_bit), ("modem/tick and bit", test_tick_and_bit_modem), ("observer/tick and bit", test_tick_and_bit_observer), ("tree", test_tree), ("modem/tree", test_tree_modem), ("modem/mass scale", test_mass_scale), ("modem/one seesaw", test_one_seesaw), ("depth", test_depth), ("si", test_si), ("hypercube page", test_hypercube_page), ("views sheet", test_views_sheet), ("rotation sheet", test_rotation_sheet), ("machine sheet", test_machine_sheet), ("numbers", test_numbers), ("numwatch", test_numwatch), ("markov", test_markov), ("modem/translation/unification", test_unification), ("unskew", test_unskew),
        ("observer/molecules/hydrogen", test_hydrogen_molecule), ("molecules/molecule views", test_molecule_views), ("observer/molecules/water", test_water), ("molecules/water views", test_water_views),
        ("observer/matter/thermo/boltzmann", test_boltzmann), ("observer/matter/thermo/information", test_information), ("observer/matter/thermo/kinematics", test_kinematics_stat), ("observer/matter/thermo/temperature", test_temperature), ("observer/matter/thermo/entropy", test_entropy), ("observer/matter/thermo/modem_information", test_modem_information), ("observer/matter/thermo/surface_bits", test_surface_bits), ("observer/matter/thermo/superconductivity", test_superconductivity),
        ("observer/atoms/transitions", test_transitions), ("modem/phase reach", test_phase_reach_modem), ("observer/phase reach", test_phase_reach_observer), ("machine/arrow", test_arrow), ("machine/bracket", test_bracket), ("machine/cpt", test_cpt), ("machine/cpt sweep", test_cpt_sweep), ("machine/hidden choices", test_hidden_choices), ("machine/meetings", test_meetings), ("machine/one arrow", test_one_arrow), ("modem/screen/photon", test_photon), ("machine/light lead", test_light_lead), ("machine/stateless", test_stateless), ("observer/nuclei/crust", test_crust), ("nuclei/end of table", test_end_of_table), ("observer/nuclei/decays", test_decays), ("observer/nuclei/star", test_star), ("observer/spacetime/echoes", test_echoes), ("observer/quantum/antimatter", test_antimatter), ("observer/spacetime/freeze", test_freeze), ("spacetime/kerr newman", test_kerr_newman), ("observer/spacetime/spinning", test_spinning), ("observer/matter/thermo/moving", test_moving),
        ("nuclei/white dwarf", test_white_dwarf),
        ("nuclei/white dwarf cooling", test_white_dwarf_cooling),
        ("machine/screen layers", test_screen_layers),
        ("machine/found meetings", test_found_meetings),
        ("modem/translation/condensate", test_condensate),
        ("machine/ring_heavy", test_ring_heavy),
        ("machine/cpt findings", test_cpt_findings),
        ("machine/ring_scale", test_ring_scale),
        ("modem/screen/fluid", test_fluid),
        ("modem/meeting fluid", test_meeting_fluid),
        ("modem/screen/meeting", test_meeting),
        ("spacetime/walkers fluid", test_walkers_fluid),
        ("thermo/ions and phonons", test_ions_and_phonons), ("spacetime/dark energy", test_dark_energy),
        ("spacetime/freeze-out", test_freeze_out), ("spacetime/pair freeze-out", test_pair_freeze_out), ("spacetime/first cascade", test_first_cascade), ("spacetime/reheating", test_reheating),
        ("e8/bulk boundary", test_bulk_boundary), ("machine/bulk boundary", test_bulk_boundary_machine), ("modem/bulk boundary", test_bulk_boundary_modem), ("observer/bulk boundary", test_bulk_boundary_observer),
        ("e8/honeycomb in e10", test_honeycomb_in_e10), ("modem/honeycomb in e10", test_honeycomb_in_e10_modem),
        ("atoms/many electron", test_many_electron),
        ("observer/atoms/correlated", test_correlated),
        ("atoms/spin orbit", test_spin_orbit),
        ("atoms/nist levels", test_nist_levels),
        ("atoms/nist pins", test_nist_pins),
        ("observer/atoms/breit", test_breit),
        ("modem/tick screen", test_tick_screen),
        ("modem/tick sides", test_tick_sides),
        ("modem/screen depth", test_screen_depth),
        ("modem/screen in the algebra", test_screen_algebra),
        ("modem/reading point", test_reading_point),
        ("the dictionary", test_the_dictionary),
        ("the dictionary: one package, computed lazily", test_one_dictionary),
        ("marks", test_marks),
        ("three sides", test_three_sides),
        ("spacetime/relativity bounds", test_relativity_bounds), ("spacetime/cosmology bounds", test_cosmology_bounds),
        ("quantum/foundation bounds", test_foundation_bounds), ("particles/particle bounds", test_particle_bounds),
        ("nuclei/bbn targets", test_bbn_targets), ("modem/screening targets", test_screening_targets),
        ("laws/established reached", test_established_reached),
        ("ledger fuzz", test_ledger_fuzz), ("ledger fuzz pins", test_ledger_fuzz_pins),
        ("se read graph", test_se_read_graph),
        ("se mutation", test_se_mutation),
        ("se coupling", test_se_coupling),
        ("se dsm", test_se_dsm),
        ("se impact", test_se_impact),
        ("se temporal", test_se_temporal),
        ("se covering array", test_se_covering_array),
        ("se rescue relations", test_se_rescue_relations),
        ("run all", test_run_all),
    )
    return listed + _not_listed(m for _, m in listed)


def __getattr__(name: str) -> Any:
    if name == "MODULES":
        return _load_modules()
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def _id(name: str) -> str:
    m = re.match(r"test_(H|CRY|ONE)_(\d+)", name)
    if m:
        return f"{m.group(1)}-{m.group(2)}"
    m = re.search(r"_(CRY|BOT|COS)_(\d+)", name)
    return f"{m.group(1)}-{m.group(2)}" if m else "paper"


DEFAULT_LIMIT = 600   # seconds a test: the slowest ordinary test of the full run of 17 Dec took 56 s (about two minutes under load); five times that
LEVELS = (1, 2)       # tools/commit.py's LEVELS

# The watchdog, a process of its own. It reads `start <limit> <label>\t<test>` and `end` lines from the run; when a test is
# past its limit it has the run write its stacks (SIGUSR1, faulthandler's C handler), writes the STALL line to the same
# output, and kills the run's other children and the run. It ends when the run closes the pipe.
WATCHDOG = r"""
import os, select, signal, subprocess, sys, time
run, me, buf, cur = int(sys.argv[1]), os.getpid(), b"", None
while True:
    wait = None if cur is None else max(0.0, cur[0] - time.monotonic())
    if select.select([0], [], [], wait)[0]:
        chunk = os.read(0, 65536)
        if not chunk:
            sys.exit(0)
        buf += chunk
        *lines, buf = buf.split(b"\n")
        for line in lines:
            word, _, rest = line.decode().partition(" ")
            if word == "start":
                limit, _, name = rest.partition(" ")
                cur = (time.monotonic() + float(limit), float(limit), name.replace("\t", " "))
            else:
                cur = None
        continue
    try:
        os.kill(run, signal.SIGUSR1)
        time.sleep(0.5)
    except ProcessLookupError:
        sys.exit(0)
    os.write(1, f"STALL {cur[2]} after {cur[1]:g} s\n".encode())
    kids = subprocess.run(["pgrep", "-P", str(run)], capture_output=True, text=True).stdout.split()
    for pid in [int(k) for k in kids if int(k) != me] + [run]:
        try:
            os.killpg(pid, signal.SIGKILL) if pid != run and os.getpgid(pid) == pid else os.kill(pid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            pass
    sys.exit(0)
"""


class Watch:
    """The run's watchdog: `started(limit, label, test)` before a test, `ended()` after it. Without one (run_module called
    from elsewhere) nothing is watched."""

    def __init__(self) -> None:
        sys.stdout.flush()
        faulthandler.register(signal.SIGUSR1, file=sys.stdout, all_threads=True)
        self.proc = subprocess.Popen([sys.executable, "-c", WATCHDOG, str(os.getpid())], stdin=subprocess.PIPE)

    def _say(self, line: str) -> None:
        assert self.proc.stdin is not None
        try:
            self.proc.stdin.write((line + "\n").encode())
            self.proc.stdin.flush()
        except (BrokenPipeError, ValueError):
            pass

    def started(self, limit: float, label: str, test: str) -> None:
        self._say(f"start {limit:g} {label}\t{test}")

    def ended(self) -> None:
        self._say("end")

    def close(self) -> None:
        assert self.proc.stdin is not None
        try:
            self.proc.stdin.close()
        except BrokenPipeError:
            pass
        self.proc.wait(timeout=10)
        faulthandler.unregister(signal.SIGUSR1)


def module_level(mod: ModuleType) -> int:
    """A module's level, as tools/commit.py's module_level reads it: its own `LEVEL = 2` at the top level, else 1."""
    v = getattr(mod, "LEVEL", 1)
    return int(v) if isinstance(v, int) and not isinstance(v, bool) and v in LEVELS else 1


def time_limit(mod: ModuleType, default: float = DEFAULT_LIMIT) -> float:
    """The time limit of each test of a module: its own `TIME_LIMIT` (seconds, tools/commit.py's constant), else the
    default."""
    v = getattr(mod, "TIME_LIMIT", None)
    return float(v) if isinstance(v, (int, float)) and not isinstance(v, bool) else float(default)


def run_module(mod: ModuleType, label: str, results: list[tuple[str, str, str]], watch: Watch | None = None,
               default_limit: float = DEFAULT_LIMIT) -> None:
    slow: set[str] = set(getattr(mod, "SLOW", []))
    limit = time_limit(mod, default_limit)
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
            print(f"start {label} {name}", flush=True)
            if watch is not None:
                watch.started(limit, label, name)
            before = config.snapshot()
            try:
                r = fn()
                mark, msg = ("skip", "returned skip") if r == "skip" else ("ok", "")
            except Exception as e:      # noqa: BLE001
                mark, msg = "FAIL", f"{type(e).__name__}: {e}"
                if os.environ.get("CORE_TRACE"):
                    traceback.print_exc()
            finally:
                if watch is not None:
                    watch.ended()
            left = config.changed_since(before)
            if left:        # a setting not put back: off the defaults the disk cache stands aside for every later test
                config.restore(before)
                mark, msg = "FAIL", (msg + "; " if mark == "FAIL" else "") + "left the ledger changed: " + ", ".join(left)
        dt = time.time() - t0
        results.append((label, name, mark))
        print(f"{mark:4s}  {_id(name):9s} {name}  ({dt:.1f}s) {msg}", flush=True)


def main(argv: Sequence[str] | None = None, modules: Sequence[tuple[str, ModuleType]] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Run every experiment of the core; say where it stalls, and stop.")
    ap.add_argument("--level", type=int, choices=LEVELS, default=1, help="run every module of level <= N (default 1)")
    ap.add_argument("--limit", type=float, default=DEFAULT_LIMIT,
                    help=f"seconds a test may take where its module states no TIME_LIMIT (default {DEFAULT_LIMIT})")
    ap.add_argument("--from", dest="start", type=int, default=0, help="start at this index of MODULES (default 0)")
    ap.add_argument("--first", type=int, default=None, help="run this many modules only")
    a = ap.parse_args(argv)
    if modules is None:
        modules = _load_modules()
    modules = modules[a.start:][:a.first]
    t0 = time.time()
    results: list[tuple[str, str, str]] = []
    left_out: list[str] = []
    reconfigure = getattr(sys.stdout, "reconfigure", None)
    if reconfigure is not None:
        reconfigure(line_buffering=True)        # a test's own prints reach the log as they are made
    watch = Watch()
    try:
        for label, mod in modules:
            if module_level(mod) > a.level:
                left_out.append(label)
                continue
            run_module(mod, label, results, watch, a.limit)
    finally:
        watch.close()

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
    if left_out:
        print(f"level 2 not run ({len(left_out)}): " + ", ".join(left_out) + "   (ask with --level 2)", flush=True)
    return 1 if cnt["FAIL"] or untick else 0


if __name__ == "__main__":
    sys.exit(main())
