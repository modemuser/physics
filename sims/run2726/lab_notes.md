# Run 2726: the machine's state moved onto the chronons

Test-driven physics: the targets are the three expected failures of run 2723 in
src/python/physics/tests/machine/test_stateless.py (Markov: the next state a function of the present state alone;
the state carried by the chronons, the machine only reflecting it). Seen red first, then the package changed until
they pass, then their marks removed. No scripts here; the tests are the run.

The owner, 16 Dec: "is our machine now fully functional and stateless?"

## Searched first

The coordinator's search (brief, two sets of words): `stateless machine state` (498 records hold half; none on
statelessness beyond CRY-NEW-516) and `unstep reverse world` (CRY-1826, the machine's order fixed and cause never
reversed; CRY-1047; CRY-1837: none on the world's undo). The record this run builds on: CRY-NEW-516 (run 2723), which
found three pieces of machine state (off_t, FullHop.past, World.events) and proposed the fixes. Read whole:
machine/plate.py (Plate.step/unstep/_meeting/_unfuse/_count, reverse, BothWaysPlate._fuse_both, FullHop),
machine/world.py, tests/machine/test_stateless.py, and the tests that read the three fields (test_plate:
off_t.max() and f.past; collision/test_plate_guards: p.mate[p.off_t == p.t]; test_world, test_conservation,
test_universe, modem tests, test_cpt_sweep: World.events as a log).

What is new relative to CRY-NEW-516: the fixes are made in the package; the three targets are reached or not.

## The changes planned

1. Plate 'fuse': the chronon carries `age`, the ticks since its fusion (held chronons only; +1 a step, -1 a step
   back, woken when it is 0 at the start of a step back; read only where `on` is False, so no mark for 'not fused'
   can collide with anything). `off_t` stays as a read-only property for the observer, t - age where held and -1
   where shown, never read by the step. reverse() carries the age to -age (as it carried off_t to -off_t).
2. FullHop.unstep from the state: j = (t - 1) mod 4, S = sum_(k != j) x_k, p = <a', theta> - S,
   a = L^-1 (a' - p theta), x_j = x'_j - p, with L^-1 the exact integer inverse of the eight reflections.
   `past` kept as the observer's track only: appended by step, popped by unstep when present, never read by unstep.
3. World: a chronon carries `undo`, a stack of (its age at the meeting, the partner's id, its root before). unstep
   pops, from every chronon (dead ones too), the entries of its present age (t - born) and restores the root and
   life. `events` stays the observer's log, trimmed by unstep to the present tick, never read by it.

## Predictions (by hand, before the change)

1. test_target_fusion_runs_from_the_chronons_alone: PASSES (both directions from t mod 60, and the plate stepped 2
   and run back 4 reaches t = -2 without the ValueError). The fresh plate copies `age` as it is: no shift needed.
2. test_target_the_full_hop_runs_back_from_its_state: PASSES, exactly (integers).
3. test_target_the_world_runs_back_from_its_chronons: PASSES.
4. The other two expected failures (the day as the clock; Noether's energy for every rule) STAY expected failures:
   nothing here touches the clock or the rules.
5. Every other test of the touched modules keeps its count: test_plate 27 ok (the full hop's 280 back still
   returns to x = 0 with an empty track; off_t.max() still reads 1 and -1), collision/test_plate_guards 12 ok
   (mate[off_t == t] reads the same), test_world 10, test_cpt 13 + 5 xfail, test_cpt_sweep 39 + 6 xfail (its World
   rows unchanged: the meeting rule is the same map on the pair; no FullHop row in the sweep), the rest unchanged.
6. A new behaviour: the full hop now runs back past t = 0 (before, unstep stopped silently when the past ran out),
   and a fusing plate runs back past t = 0.

## Seen red

The three target bodies, run bare (marks bypassed) against the package before the change and the updated tests:
fusion AssertionError, full hop AssertionError, world AttributeError (no undo on the chronon) and, with the old test,
AssertionError. After the change all three pass; their marks are removed (a target reached loses its mark).

## Results

src/python/physics/tests/machine/test_stateless.py: 15 ok, 2 expected failures (was 9 ok, 5 expected failures).
Reached: fusion runs from the chronons alone (both ways, clock t mod 60); the full hop runs back from its state (13
ticks, exact integers, from a fresh hop with no past); the world runs back over a fusion from its chronons (the fused
pair split again). Still expected failures, unchanged: the day as the clock (the plate reads j = t mod 4); Noether's
energy kept by every rule (kept by the hop and turning only).

New tests: test_the_cut_holds_fusions_made_before_it (the fusion target tests held fusions, of several ages);
test_a_fusing_plate_runs_back_past_its_first_tick (the crash of run 2723: stepped 2, run back 4, now reaches t = -2
with every fusion woken, to where the start run back 2 lies); test_the_full_hop_runs_back_past_its_first_tick (found
here: unstep popped at most len(past) ticks and stopped silently at t = 0; now it runs back 110 ticks to t = -13 and
forward again to the same chronons); test_the_full_hops_past_and_the_worlds_events_never_feed_back (past and events
cleared: the same run back; off_t reads t - age where held).

The state left in the machine, by class:

| field | where | class |
|---|---|---|
| origin, c, root, hid, on, age, mate, under_mate, under_own | Plate | carried by the chronon (age replaces off_t) |
| top, below | BothWaysPlate | carried by the chronon |
| a, x | FullHop | carried by the chronon |
| root, tag, id, born, died, undo | world.Chronon | carried by the chronon (born, died as ages against t; undo new) |
| S | Mirror | carried by the pixels |
| t | Plate, Mirror, FullHop, World | the clock: the plate's rules read t mod 4 (the link) and t mod 30 (the day), so t mod 60; the world reads t only against born |
| L, layout, meet; meeting, order | Plate; World | the stage and the law |
| met, log, hist, nmeet, track, _sgn, axes, fused, split, off_t | Plate, BothWaysPlate | the observer's (off_t now a read-only reading t - age, -1 where shown) |
| past | FullHop | the observer's track: appended by step, dropped by unstep, never read |
| events, Chronon.log | World | the observer's log: written by a meeting, trimmed by unstep, never read to undo |
| twin | Mirror | the observer's |

No machine state is left beyond the clock. The clock (open question, unchanged): the plate still reads t mod 60, the
lcm of the four links and the day; the day alone cannot lay the bits evenly on four links (run 2723), so the clock
stays t mod 60 until the owner decides between it, the year (t mod 120, modem.links' default order), or a day-read
link order with unequal shares.

Before and after, module by module (ok / expected failures; no FAIL before or after):

| module | before | after |
|---|---|---|
| machine/test_stateless | 9 / 5 | 15 / 2 |
| machine/test_hidden_choices | 11 / 1 | 11 / 1 (LOOP_INV declared 'fixed'; FAILED until declared: the guard caught the new table) |
| machine/test_plate | 27 / 0 | 27 / 0 |
| machine/test_world | 10 / 0 | 10 / 0 |
| machine/test_cpt | 13 / 5 | 13 / 5 |
| machine/test_cpt_sweep | 39 / 6 | 39 / 6; the world and places rows' cells identical (compared cell by cell); no FullHop row |
| machine/test_arrow | 10 / 3 | 10 / 3 |
| machine/test_one_arrow | 11 / 4 | 11 / 4 |
| machine/test_meetings | 16 / 6 | 16 / 6 |
| machine/test_photon | 12 / 4 | 12 / 4 |
| collision/test_plate_guards | 12 / 0 | 12 / 0 |
| machine/test_conservation | 7 / 0 | 7 / 0 |
| machine/test_reflect | 5 / 0 | 5 / 0 |
| machine/test_loop | 11 / 0 | 11 / 0 |
| test_sides, test_cache, test_config, test_targets, test_numbers, test_procedure | 3, 4, 5, 10, 6, 16 ok | the same |
| tools/check_forbidden | exit 0 | exit 0 |
| also run (they read World.events or run the world back): atoms/test_binding, laws/test_edge_cases, modem/test_light, test_modem, test_places, test_recoil, test_seesaw, test_universe | 28/2, 5/0, 8/0, 29/0, 12/0, 7/0, 16/1, 16/0 | the same |

Predictions: 1, 2, 3, 4 HELD. 5 HELD except test_hidden_choices, which failed once on the new table LOOP_INV (not
predicted; declared, now passes). 6 HELD for running back past t = 0; what was not foreseen: a fusing plate run back
past its start and forward again does not retrace, because the start holds pairs on one pixel that a step would fuse
(it is not a state the step makes); unstep after step is the identity, step after unstep only on states the step makes.

## Slips

- Run 2723's full-hop target compared g.t == f.t between a hop on t and one on t mod 60; corrected to compare the
  clocks (by_clock) as the other targets do. With the old package it is still red (the fresh hop has no past).
- My first crash test asked the fusing plate run back past 0 to retrace forward; it does not (above). Rewritten to the
  crash's own case: back past 0 without error, every fusion woken, at the place of the start run back.
- My first batch of before/after runs wrote to a relative folder and ran nothing; rerun with absolute paths.

## Limits

The same gases and seeds as run 2723 (32 x 32, cut at 97, 13 ticks); the world on one fusing pair. Pyright strict was
not run (no pyright in this environment). No Lean.
