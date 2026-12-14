# Run 2426: the split cleaned: sides in the code, one world, the four-frame results on E12's tick

**Searched first.** CRY-NEW-208, 213 (the open points: the four-frame results on E12's tick; the import rule not
enforced), CRY-NEW-204, 205 (the old world's ladder), tests/spacetime/test_stretch.py (the one import guard there was).

**Done.**
1. observer.py reads no machine: the root readings (read_root, Body, body_of, drift_as_hypercharge, tick_order_in_En,
   copy_walk_variance) moved to machine/root_reading.py; the march into E_n (embed, body_vector, march, day_turns) to
   modem/march.py. Body.observer() removed (observer.from_counts(E, Q) does it). Guard: test_observer.
2. One world. machine/walk_in_e8.py and its put-in world_crossing removed (one put-in fewer). The ladder rerun on E12's
   tick (tests/machine/test_world.py), numbers new:
   - runs back exactly; running back = the other hand forward (unchanged);
   - CPT holds on E12's tick with the links mirrored (0 <-> 1, 2 <-> 3): a run back for a day visits what -W a_end
     visits forward with the reflections reversed, all 240 roots. Slip on the way: first tried -W^-1 a_end (the old
     world's form) and plain link order; both fail; the bit at tick t reads W root_t, hence W.
   - a chronon and its opposite placed to meet at tick 7: all 240 annihilate once, 106 at tick 7, 132 earlier;
   - p pbar triples sent to one place, a year: 7719 none, 362 one pair, 19 two, never whole (old world: 90 whole);
   - a QQQ proton does NOT hold on E12's tick: its quarks part into two places, (-16, 14, -16, 14) y and
     (14, -16, 14, -16) y; the electron goes (18, -12, 18, -12) y. On the old world the proton held.
   - antiproton one step away: never meets (200 of 200).
   - e+ e- at one place: annihilate at tick 1 in slots 3, 6, 8, 9 (tests/laws/test_edge_cases.py).
   - the four-frame tests compute the window's bits from W, C4, theta directly.
3. The four-frame results on E12's tick (the open point of CRY-NEW-213): none carries. C4 turns a four by the screen's
   L in 294 of 3600 (root, four); time does not come from the C4-fixed four alone; no beat. Every one of the fifteen
   fours of a period shows exactly 126 roots at time 0 (test_universe).
4. Sides in the code (physics/sides.py): math (e8), machine (machine, particles), modem (modem, stack), space-time,
   observer, universe; applications (atoms, nuclei, light, quantum, thermo, molecules, pipeline, labels, blanks,
   particles.masses) may read anything, no side reads them. Paid on the way: E_n's Cartan matrix and Coxeter element
   moved to e8/en.py (space-time re-exports); the machine's loop no longer reads labels (colour readers moved to
   labels.py). Six debts listed (tests/test_sides.py fails on a new one or on a paid one still listed):
   e8 Root.particle/name/charge and Root.bits; e8.icosian (tick, screen); machine.holons (screen); modem.modem
   (nuclei.seesaws, naming nucleons by slot).

**Limits.** The applications are not split: run 2423 showed they mix machine and observer durations; marking that
needs each reading's durations, not imports. The six debts.
