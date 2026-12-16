# Run 2731: the found meetings wired into the plate, the world and the modem; every target swept both ways

Test-driven physics: the targets are the chapter, src/python/physics/tests/machine/test_found_meetings.py (each with
its source), written first and seen red; then the physics in the package: a switch `meeting_rules` in config, the
found rule in machine.plate, machine.world and modem.places, the plate's names read from physics.labels, the ledger's
retirements in machine.photon. Queue L (rewire and sweep), L2 (one set of labels), L3 (light meets measured tables).

## Searched first

The coordinator (brief): `meeting plate light rewire` and `labels light W photon`, both registries: CRY-NEW-524 (the
meetings from E9's bracket, run 2727), CRY-NEW-523 (one rule for light and bodies, run 2728), CRY-NEW-520 (+-u2 is the
W, not the photon), CRY-NEW-518 (meetings from the holon, run 2724), CRY-NEW-517 (hidden choices), CRY-NEW-516 (the
machine holds no state), CRY-NEW-515 and CRY-NEW-513 (one arrow), CRY-2093, CRY-1631, CRY-1705, CRY-1697, CRY-1007;
in the private tree CRY-1824, CRY-1832, CRY-1833, CRY-1835, CRY-2056.
Mine: `registry.py find found meeting switch plate world modem`: CRY-NEW-515, CRY-NEW-523, CRY-NEW-518, CRY-NEW-516,
CRY-NEW-213 (the universe on E12's tick: a meeting the only way back), CRY-NEW-208, CRY-NEW-521, CRY-NEW-520,
CRY-NEW-514 (the CPT sweep over every rule of motion), CRY-NEW-509. `seen.py ledger light retired put-in`: nothing on
retiring the ledger of light (CRY-1394, CRY-409, CRY-188 match on words only).
Read whole: run 2728's and run 2727's notes, machine/photon.py, machine/plate.py (modes, hidden root, KIND, reverse),
machine/world.py, modem/places.py (the merge), tests/machine/test_light_lead.py (the knock-out harness and its 25
modules), config's world_meeting, link_order, modem_placement.

What is new relative to them: run 2728 built the found meeting (photon.meet) as a map of states and knocked the
put-in meetings out; run 2727 set the plate's rules against the bracket. Neither ran the engines with the found rule in
place of the put-in modes. New here: the switch, the found rule inside the plate, the world and the modem, the sweep of
every meeting-reading test both ways, one set of root names, the light ledger's retirements, and the found light set
against the measured hydrogen tables.

## The found rule, as wired

    two alone at one place, both bare roots, b = -a:     (a, -a) -> (w^t e u2 hiding a0, w^t (-e) u2 hiding -a0),
                                                           a0 = w^-t a, e = sign(a0) (machine.signs, the plate's own)
    two lights, shown opposite, hidden opposite, the first's move e = sign(its hidden):   back to (w^t a0, -w^t a0)
    anything else:                                         passes (a meeting is only read)

On the plate the meeting sits before the hop (as 'light' did), so the lights part at once; a chronon with nothing
hidden carries its own tick-0 root in `hid` (so the chronons still carry all state). In the world a chronon gains
`pol` (the polarisation, tick-0 frame, None when bare); the event is 'light' or 'pair'; nothing ends. In the modem
places that land on one point no longer merge: the meeting is read (handed to the world) and each place goes on by
its own bits.

## Predictions (written before any code of the rule and before any run)

1. The found rule on a gas is rare: an opposite pair alone on a pixel (as the 'light' mode's 2 meetings on 600 in 60
   ticks); on 3000 chronons a handful of meetings.
2. Dirac on the plate: green (the light's move +-u2 under t mod 4 is null, run 2728). Breit-Wheeler by a step back:
   green; lights meeting head on round a 64 plate: green (as test_plate's 'light' line).
3. CPT on the plate under the found rule: red, by the sign (sign(c0 a) != sign(a) on 148 roots).
4. The world: Dirac's two lights, nothing ended, undone exactly: green. The lights at light's speed on the modem's
   places: red (the modem's link order moves every lone root, +-u2 too, along time only).
5. The sweep: more red than green. Everything that reads fusion (the hidden partners, the wakes, binding, the merge is
   fusion), turning, passing (CP and the arrow on meetings), the world's reflect and recoil (the seesaw), the modem's
   merge, goes red: about the knock-out's 43, less the few that read only annihilation. Reached: as in the knock-out,
   about the 7 targets missed because of the put-in meetings (CPT of the world's and places' annihilation and fusion,
   radiation not depending on order, Noether, the counts symmetric). So the switch stays off by default.
6. Labels: one guard test asserts the naming 'light' (test_photon's guard) and test_plate's annihilation row reads the
   name; the rest reads roots. KIND from labels: those two change names, nothing else moves.
7. The ledger: with the switch off by default no config Setting is retired; the entries the found rule makes unneeded
   when on: 'plate meet', 'plate hidden root', 'world radiate', 'modem merge', world_meeting; and outright (L2, run
   2728): "KIND 'light'" and 'light speed'. The count of config put-ins goes up by one (the switch) while it is off.
8. Light meets the tables: all red. The found light has one energy, m_e c^2 = 511 keV; hydrogen's intervals are
   1e-6 to 13.6 eV; a light meeting a body passes, so no absorption.

The coordinator's correction (during the run, item 2): the machine side may not read the labels (test_sides went red
on plate -> labels). So the plate carries no names at all: KIND is gone from machine.plate; plate.vertices gives root
indices (a, b, c, d, the period of c); the observer names them (labels.root_label, labels.vertex_names); the guard
checks that no machine module names a root beyond three listed debts and that every name lives in labels.py.

## Results (computed, exact; tests/machine/test_found_meetings.py: 10 ok, 7 expected failures, about 15 s, plus the slow sweep)

Red first: every test failed (no Setting `meeting_rules`, no labels.root_name, no photon.RETIRED, no
photon.light_energies_kev; the table targets on an AttributeError). Then the package: config `meeting_rules` ('put in'
default, 'found'); Plate._mode and Plate._found_meeting (before the hop, an involution, state in `hid`);
World._meet_found (Chronon.pol, events 'light' and 'pair', each undone from the chronons' stacks); Places.step reads a
meeting under 'found' and merges nothing; labels.root_name, root_label, vertex_names; plate.KIND removed;
photon.light_energies_kev and photon.RETIRED.

### 1. The switch, and the targets on the engines (with meeting_rules = 'found')

    (a, -a) at one pixel, both bare  ->  (w^t e u2 | a0, w^t (-e) u2 | -a0),   e = sgn(a0),  a0 = w^-t a
    two lights, shown opposite, hidden opposite, move of the first = sgn(its hidden)  ->  (w^t a0, -w^t a0)

- The plate's found meeting is photon.meet on every one of the 120 opposite pairs at ticks 0, 1, 7 (guard): GREEN.
- Dirac 1930 on the plate: e and e+ alone on a pixel go at their first tick to two lights, |sigma| = 2, moves opposite,
  T = 0 over four ticks with space moved, each 511 keV in the forced form (<a, a> = 2 = one electron, PDG m_e):
  REACHED (green).
- Breit-Wheeler on the plate: a line of 13 pairs on a 64 x 64 plate goes to 26 lights; they come round and meet head on
  and give the pairs back; unstep to t = 0 gives the start exactly: REACHED (green).
- Charge kept on a gas of 3000 on 32 x 32 for 60 ticks (46 found meetings, 76 chronons lights at the end), every tick;
  run back exactly: green. On the gas of 600 on 24 x 24 every mode gives the same under the switch: 9 meetings in 60
  ticks (the 'light' mode put in: 2), lights shown 5 -> 15.
- CPT on the plate (plate.reverse, either sign of c0): the pair alone runs back; the gas of 3000 does not (10 chronons,
  5 of the 16 meetings of 24 ticks, differ for each sign): c0 keeps u2 but flips the sign on those polarisations,
  -c0 keeps the sign but negates u2. EXPECTED FAILURE (as run 2728 found for photon.meet).
- The world with the modem's places: e and e+ brought to one point meet at tick 3; nothing ends, both go on as the
  lights (+-u2 in the tick-0 frame, polarisations the pair's roots), charge 0, unstep exact: green. But the lights do
  not part: on the modem's link order (0 1 2 3 1 0 3 2) a lone u2 moves (-1, 1, -1, 1) a period, T = 0 but 4 units of
  space in 60 ticks (on 't mod 4': (-15, 15, -15, 15), 60 units); the two lights meet 8 ticks later and make the pair
  back; events at ticks 3, 11, 12, 20, 21, 29, 30, 38, 39: light and pair alternating. On 't mod 4' they part at once
  (one event). The gas of 200 aimed pairs over a year: 52 'light' and 52 'pair' events; a year forward and back gives
  the start exactly (guard, green). Target "the world's lights move at light's speed": EXPECTED FAILURE.

### 2. The sweep (sims/run2731/sweep.txt; 25 modules, each test run on its own both ways, disk cache off)

Under the put-in default every module is as before (green or expected failures). Under 'found':

| cause | red |
|---|---|
| A: the found rule has no fusion and no merge (the hidden partners and wakes, binding, hydrogen fusing, the merge is fusion, bonds and blocks, a gas of annihilations and fusions) | 30 |
| C: no reflect, recoil or radiate (the world's elastic and recoiling meetings, the modem's headings for light, the seesaw, Einstein's box) | 11 |
| D: no turning and no passing (the turning gas's reversal, turned meetings on an empty plate, the log, baryon number broken by True and the passes) | 5 |
| E: a light's root changes in mid-life, and the modem's reading of six ticks of bits as one lattice vector fails (the wall only adds; the universe's marks) | 3 |
| B: nothing ends (an electron and a positron no longer leave the world) | 2 |
| F: the found meeting reads the plate's sign (e = sgn a) on roots with sigma != 0: the sign table becomes visible (test_hidden_choices) | 2 |
| G: the found meeting is not kept by Theta (the fusing gas and the boundary-passing gas run under it in test_arrow's CPT) | 2 |
| total red | 55 |

Reached under 'found' (expected failures whose target holds): test_cpt_sweep's "radiation does not depend on the
order of adding" and test_one_arrow's "the counts are symmetric about the start", 2. Unchanged: test_loop,
test_e12_tick, test_gravity, test_temperature, test_nucleus_views, test_photon (6 of 25).

More red than green: the switch stays OFF by default; no mark is removed (the two reached are reached only under the
switch, and both only because a put-in meeting is gone, as in run 2728's knock-out). tools/targets_watch.py both ways:
put in, 245 targets, ok 245, REACHED 0, ERROR 0 (196 s, 4 workers, disk cache off). Found (each module in its own
process, the tool's own _run_module, 6 at a time): REACHED exactly the two above, ERROR 0, every other target still
failing as marked; three modules that read no plate, world or modem meeting (e8.test_phase_reach, nuclei.test_crust,
particles.test_mixing_broken) passed the 300 s limit under load: phase_reach run again alone, all ok; crust and
mixing_broken passed 900 s alone too (machine load 15 from other agents' runs) and are not seen under 'found'
(neither imports the plate, the world, the places or the universe, so the switch cannot reach them).
The tool's first run under 'found' was stopped after 22 minutes with no output (it prints only at the end).

### 3. One set of labels (queue L2, with the correction)

The plate named +-u2 'light' (KIND) while the labels name u2 the W. Now: no machine module carries a name table; the
plate's vertex rows carry roots; labels.root_label(i) gives 'W' for +-u2 and the other names with their places as KIND
did. Four tests read KIND or the 'light' naming and now read labels (test_meetings x2 assertions, test_photon, test_plate:
the same roots asserted, the name from labels or the roots themselves); test_hidden_choices no longer declares KIND
among the plate's tables. Machine modules that still read a root's name, listed as debts in the guard: reflect (the
'reflect' meeting keeps particles by name), trinification, two_ticks.

### 4. The ledger of light (queue L3's item 3)

Retired (photon.RETIRED; gone from the LEDGER, 18 -> 16): "KIND 'light'" (the plate carries no names) and 'light speed'
(light's speed found by the one rule, null_movers, and the found lights move null on the plate). With the switch off,
none of the config entries is retired: world_meeting, 'plate meet', 'plate hidden root', 'world radiate' and 'modem
merge' would be made unneeded only with the found rule on, which breaks 55 tests. The config's count of put-ins goes UP
by one (meeting_rules, a switch).

### 5. Light meets the measured tables (queue L3)

What the found light gives: every light the found rule makes, from every opposite pair at every phase, carries one
energy, the forced form's 2 = one root = m_e c^2 = 510.99895 keV (PDG S003): green, a fact. Against the tables, all
EXPECTED FAILURES: Bohr's h nu = E_2 - E_1 for CODATA 2022's hydrogen intervals (A6, 1S-2S, h nu = 10.2 eV, is the
first missed), NIST's Lyman alpha (10.2 eV), the Lamb shift (CODATA A29, 4.4e-6 eV; and no meeting of an electron with
its own light, so Bethe's bracket stays borrowed, lamb_form_factor_slope), the 21 cm line (Fermi from CODATA's
constants, 5.9e-6 eV), and absorption (a light meeting a proton's quark on a pixel passes: photon.meet acts on two
roots or two lights only).

## Predictions against the results

1. Rare meetings: HELD (9 on 600 in 60 ticks; 46 on 3000).
2. Dirac and Breit-Wheeler on the plate: HELD.
3. CPT on the plate red: HELD for the gas; the pair alone runs back (not predicted).
4. The world: Dirac green HELD; lights at light's speed red HELD, but the reason predicted ("along time only") FAILED:
   the lone u2 moves null on the modem's order but at 4/60 of the plate's speed, and the two lights fall back into the
   pair every 8 or 9 ticks (not predicted).
5. More red than green, switch off: HELD. The count FAILED: 55 red, not about 43; 2 reached, not about 7.
6. Labels: two tests named 'light': FAILED in count (four assertions in four tests read the naming or KIND, and one test
   declares KIND among the plate's tables); with the correction KIND is gone altogether.
7. The ledger: HELD (two retired, none from config, put-ins +1).
8. The tables all red: HELD.

## Slips

1. The guard on the plate's found meeting first compared the hidden roots (tick-0 frame) with photon's polarisations
   (the tick's frame): a frame slip in the test, corrected by carrying the hidden root to the tick before comparing.
2. The first sweep ran the modules' own mains, which stop at their first failure (test_world, test_universe, the modem's
   tests, test_conservation, test_reflect, test_edge_cases): 50 tests had no mark under 'found'. Every module was then
   run test by test both ways; the table above is from those runs.
3. The plate first read its names from physics.labels with a debt in physics.sides; the coordinator corrected it (the
   machine may not read labels); KIND removed. The labels guard in its final form was written after that change and
   passed at once; its first form (KIND agrees with labels) was seen red.
4. The CPT mark's first reason named only c0's sign flip; computed, -c0 keeps the sign and negates u2: both named.
5. The sweep's first runs of a few modules started before the last edits of the labels (KIND); those modules were run
   again on the final code (put in: all green; found: as in the table).
7. tools/targets_watch.py under 'found' sat 22 minutes with no line (it prints at the end, and two workers ran on);
   it was stopped and each module run alone with a 300 s limit instead; three modules (none reads a plate meeting)
   passed the limit under the load of other agents' runs and were run again alone.
6. test_universe's put-in list gained meeting_rules (a new put-in of the universe's parts): the test now lists it.

## Limits

The found rule is one rule for opposite pairs only; the bracket's other one-step terms (pass, fuse as (a + b, H),
exchange) were not wired: which term a meeting takes is a choice the bracket does not make (run 2727). The CPT
counts are for one gas and one seed. The world's light and pair alternating was seen for one electron root and on the
gas of 200 pairs; not swept over roots. No Lean.
