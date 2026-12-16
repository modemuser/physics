# Run 2728: the light lead, what makes photons

Test-driven physics: the targets are the chapter, src/python/physics/tests/machine/test_light_lead.py (textbook laws,
each with its source), seen red first (the module failed to import machine.photon before the package code existed),
then the physics in the package, machine/photon.py (new; the one rule, the readings, the ledger). No Setting added or
read; plate.py, world.py, meetings.py and config.py not edited. No scripts here; the tests are the run.

The owner, 16 Dec: "We should remove the put-ins for the screen and see what happens. Will it just break? Do we need to
put in one thing? ... take this light lead very seriously ... what needs to happen to turn the red things green?" Then,
in the run (rule 22b): readings ("polarization riding on the W", "energy as frequency") go into the code and are tested
against the textbooks; E = h nu is a law we are given. And on two halves far apart: "This is the simplest rule. It
covers both light and bodies. And it's a definition we already have": (c) is the primary reading, one rule for light
and bodies, from BOT-092 and MAT-077.

## Searched first

The coordinator (brief): `photon light polarisation` (CRY-596, CRY-650, CRY-659, CRY-1697, CRY-1930) and `put in meeting
knock out` (BOD-012, BOT-126, BOT-133, ...). Mine, twice with other words: `registry.py find light body meeting frequency
mass`: CRY-721, CRY-723, CRY-1185 (mass as a rate of meetings, on the walk: all-or-nothing swaps, a day depends on the
count of swaps), CRY-1806, BOT-092 and BOD-012 (the words, adopted), BOD-010 (settled reading: mass is how often a body
bounces, theta = (pi/2)/n); `seen.py chronons meet rarely lighter`: the same plus CRY-617; `registry.py find null movers
drift period knock`: CRY-1812 (the plate's hop, period 60), CRY-1832, CRY-1834 (the roots that do not drift), CRY-1835.
Read whole: BOT-092, MAT-077, run 2725's notes, machine/meetings.py, machine/plate.py (meeting modes, hidden root,
KIND), machine/world.py, modem/places.py, config's Settings that name light.

What is new relative to them: BOD-010 and CRY-1185 read mass as a meeting rate on the walk; here the rule is read on
the plate's own free hop for every pair of roots (2037 pairs keep meeting, at ten frequencies), +-u2 come out as the only
roots that travel without ticking (the naming KIND 'light' is not needed for light's speed), and the light of a met
pair is the W pair travelling apart carrying the Cartan direction (run 2725's zero weight, now at light's speed). New
altogether: the knock-out table, the ledger, the forced energy form (Killing, and the clock weights that balance every
pair against its lights).

## Predictions (made before computing; written here after the computation: slip 1)

1. The only quadratic form on the Cartan kept by W(E8) is the Killing form (the reflection representation is
   irreducible): one line. The clock weights k_d with E(a) = E(u2) for every root are all equal; then 6 k1 + 4 k5 = 10 k2
   holds on the electron, and every pair balances its two lights.
2. Reading (a) needs a sign per pair (which light rides on +u2); no target reads it.
3. Unitarity on amplitudes stays rank 36 (the light's state a tensor of polarisation and move does not add rank).
4. Planck's lights of every energy stay red: the tick has five frequencies (0, 1/2, 1/3, 1/5, 2/5), the lights all 1/2.
5. Two halves of a W pair sent from one pixel fly apart: the separation grows, so an energy read as its inverse is not
   kept in flight.
6. Knocking out the meetings: the tests that assert that a meeting does something go red; nothing that is about the free
   hop does. (Not predicted: that some expected failures would be reached.)
7. Not predicted beforehand: whether the hadrons' quark roots keep meeting under the free hop.

Against the results: 1 HELD; 2 FAILED in part (the sign is read by CPT through Theta); 3, 4, 5, 6 HELD.

## Results (computed, exact; tests/machine/test_light_lead.py: 18 ok, 7 expected failures, about 7 s, plus one slow test)

### 1. The ledger of light (machine.photon.LEDGER; a guard test checks every Setting and module it names)

| name | where, kind | value | what it does | read by | serves |
|---|---|---|---|---|---|
| world_meeting | config, put in | 'annihilate' | the world's meeting: opposites leave; or fuse, reflect, recoil (opposites radiate) | machine.world, universe | pair annihilation; light reflected |
| link_order | config, put in | forward then mirror | which null link a tick's bit is laid on | modem.places, modem.modem | light's straight null path |
| modem_placement | config, put in | 'theta' | where the modem places a body | modem.modem | where a light starts |
| alpha_em | config, put in | 1/137.036 (CODATA) | light's coupling to charge | light.coupling, atoms.hydrogen, atoms.transitions, scoreboard | the strength |
| alpha_reading | config, interpretation | modem at M_Z | the hinge's 1/128 read as alpha(M_Z) | modem.screening | the running to 1/137 |
| fk_alpha | config, put in | 1/4 | the walkers' coupling | atoms.walkers | Coulomb from exchanged light |
| law_electric_charges | config, found | V = alpha q1 q2 G | like repel, unlike attract (rank-1 exchange) | light.exchange | Coulomb's sign |
| photon_screen | config, interpretation | one null link | the photon read as one null link of E12 | thermo.information | the photon's phases |
| one_i | config, put in | True | one i for all walkers | quantum.singlet | reading (b): the turn of the one i |
| lamb_form_factor_slope | config, put in | 11/24 | the electron meeting its own light | atoms.lamb | the Lamb shift |
| law_baryon_to_photon | config, borrowed | eta_B formula | photons per baryon from Omega_b h^2 | spacetime.cosmos | the black body's photons |
| plate meet | plate, put in | False, True, 'light', 'fuse', 'pass' | the plate's meeting (set by the caller) | machine.plate | annihilation, binding |
| plate hidden root | plate, hidden choice | -sign(a) u2 | under 'light' the light each matter chronon hides | machine.plate, machine.signs | e e+ -> 2 lights (one pair of 120) |
| KIND 'light' | labels, interpretation | +-u2 | the plate names the W +-u2 'light' | machine.plate | |sigma| = 2 |
| light speed | plate, interpretation | half a pixel a tick | light's speed as the move of +-u2 | machine.plate | massless light |
| world radiate | world, put in | meeting 'reflect' or 'recoil' | opposites go on as two lights, headings from the modem | machine.world, modem.places | e e+ -> 2 gamma |
| modem merge | modem, put in | places at one point merge | every meeting is handed in by a merge | modem.places | every meeting |
| light package | light, borrowed | fock, coupling, kernel, exchange, views | light as a root with its opposite, [E_a, E_-a] = H_a; Fock, kernel, exchange, alpha guides | light.* | Coulomb, hydrogen, alpha |

### 2. The knock-out ("will it just break?")

How: tests/machine/test_light_lead.py, `knocked_out(what)` (in this process) and `knock_out(what)` (a subprocess:
`python -m physics.tests.machine.test_light_lead --knock <what> <module>`), patching the classes, files untouched:
'plate' = Plate._meeting, Plate._unfuse, BothWaysPlate._meeting do nothing (chronons pass through each other); 'world' =
World._meet_two meets nothing; 'modem' = Places.step merges no two places (source rewritten in memory: `if len(ps) < 2`
-> `if True`); 'all' = the three. Disk cache off. 25 modules that build a plate, a world or the modem's places (359 tests,
all green or expected failures unpatched):

| knocked out | tests red | expected failures reached | modules unchanged |
|---|---|---|---|
| plate | 32 (8 modules) | 2 | 17 of 25 |
| world | 9 (5 modules) | 3 | 20 of 25 |
| modem | 7 (6 modules) | 3 | 19 of 25 |
| all | 43 (12 modules) | 7 | 13 of 25 |

What goes red is what reads a meeting: the fusion's hidden partners and wakes (collision/test_plate_guards, 6), the plate's
annihilation to light and its log (test_plate, 6), CP and the reversal on meetings (test_cpt, 4; test_arrow, 5), the sign
table's visibility (test_hidden_choices, 5), 'the hidden root carries the annihilation' and 'the merge is fusion'
(test_meetings), the world's run back from its chronons (test_stateless), the wall only adds (test_one_arrow), the
recoil keeping energy (test_seesaw), a fusion sending no light (test_binding); test_conservation stops at its first test
(it asserts that annihilations and fusions happened). Reached with the meetings removed: CPT on the world's and the
places' annihilation and fusion (test_cpt_sweep, 4), radiation not depending on the order of adding, Noether's energy kept
by every rule (test_stateless), the counts symmetric about the start (test_one_arrow): these targets are missed BECAUSE of
the meetings put in; with nothing meeting they hold vacuously. The free hop, the field, the clocks, the labels, the
gravity, the universe's glimpses and the light of run 2725 stay green. The plate itself (a gas of 600 on 24 x 24, 60
ticks): with its meeting 'light' 2 meetings and lights 5 -> 9; 'fuse' 82 fusions, 82 hidden, lights 5 -> 10; 'pass' 767;
True 3113; 'fuse_both' 211, 27 hidden; 'pass_both' 720; knocked out every mode: met 0, hidden 0, lights 5 -> 5 (the
dots-only hop). So it does not "just break": the machine runs, nothing is ever made or unmade, and light is only what
started as +-u2.

### 3. The one rule (c), with (a), (b), (d) riding on it (machine.photon)

The rule (BOT-092, MAT-077), read on the plate's free hop with nothing acted at a meeting:

    x_i(t + 1) = x_i(t) + g(w^t a_i) n_(t mod 4),   meet at t <=> x_i(t) = x_j(t),
    body:  D60(a_i) = D60(a_j) (one drift a period): they keep meeting, nu = meetings a tick, m c^2 = h nu
    light: the drifts differ, they never meet again, and each half travels without ticking (T = 0 a period): nu = 0.

- Of the 240 roots only +-u2 travel without ticking (T = sum of the link moves = 0 over a period, space moved); 26 roots
  do not move at all over a period; the rest tick. Light's speed comes from the hop alone; the naming KIND 'light' is
  not needed for it.
- 2037 of the 28,680 root pairs keep meeting, at ten frequencies nu in {1/60, 1/30, 1/20, 1/15, 1/12, 1/10, 2/15, 3/20,
  1/6, 1/5} a tick: bodies of ten rest energies h nu, lighter when they meet more rarely. TARGET (one rule gives light and
  bodies of more than one mass): GREEN.
- An electron and a positron sent from one place part in time (drift +-(3, 3, 3, 3)): 'apart', each ticking.
- (a) on the rule: the meeting (a, -a) -> (L(a, e), L(-a, -e)), e = sign(a) in the tick's frame, L(H, e) = polarisation H
  riding on e u2. Its halves are the W pair travelling apart: by the rule a light, nu = 0, rest energy nought. TARGETS
  GREEN: massless because the halves meet nothing (all 120 pairs); null at light's speed (T = 0, |sigma| = 2, E/|p| one
  number); neutral and C L1 = L2 (C = -1); Dirac 1930: every electron pair at every phase gives two lights back to back
  (moves opposite) at |sigma| = 2, each with the electron's energy in the forced form, 510.99895 keV against PDG m_e c^2
  (S003); Breit and Wheeler: the two lights meet back to the pair (an involution on every state); the sums kept (weight
  0, polarisation 0, move 0); the same at every phase (the move kept in the tick-0 frame).
- (d) forced form: invariant quadratic forms on the Cartan under the nine reflections: dimension 1 (Killing, <v, v>);
  the clock weights with E(a) = E(u2) for every root: one line, k_1 = k_2 = k_3 = k_5. Electron 2, light 2 (the package's
  turns weights (1, 15, 10, 6) give 6 and 30); 6 k1 + 4 k5 = 10 k2 holds at k = 1.
- (b) frequencies: the tick's eigenvalues e^(2 pi i nu) on the Cartan: nu = 0 (dim 1), 1/2 (u2's line), 1/3 (2), 1/5 and
  2/5 (2 each). u2: {1/2: 2}; the electron: {0: 6/5, 1/5: 2/5, 2/5: 2/5}, mean 3/25 a tick. A light's frequency is 1/2 a
  tick, its energy 2: E = h nu with one h (h = 4 in these units) for every light: GREEN, but only because every light is
  the same light.
- Planck, lights of every energy: RED (one frequency 1/2, one energy 2).
- Two polarisations transverse to the motion: RED. Transverse (<H_a, u2> = sigma(a) = 0) for the 63 pairs at rest on the
  plate, the electron's among them; the 56 pairs with sigma +-1 carry a part along the move; the transverse polarisations
  of lights moving one way span 7 directions (u2-perp), all 8 with the others; the five electron lights span 5.
- Unitarity on amplitudes: RED, rank 36 of 240 (the tensor with the move adds nothing: u2 is fixed).
- CPT: C holds on every pair; Theta (c0, c0 u2 = u2) does not: sign(c0 a) != sign(a) on 148 of the 240 roots, and no odd
  sign is kept by c0, which negates 8 roots (e0 among them). RED.
- The sign: flipping every sign exchanges the two lights' moves, nothing else; no other target reads it.
- (c) the two halves of a W pair from one pixel: |2 Delta x|^2 / 4 = 0, 3, 8, 11, 16, 27, 40, ... (grows as t^2); energy as
  the inverse separation is not kept in flight: RED (Einstein 1905).
- de Broglie 1924 on the hadrons: RED. The package's quark roots (particles.composites) of p, n, Lambda, Sigma+, Xi0,
  pi, K, omega, phi part under the free hop (nu = 0); only Delta++ and Omega- keep meeting, both at nu = 1/4, against
  m(Omega-)/m(Delta++) = 1.36.

### 4. What turns red green, and its price

Recommended: the one rule (c) with (a) riding on it and (d) as its energy form. It greens, with no Setting: massless light
from halves that meet nothing; light's speed from the hop alone (KIND 'light' no longer needed for it); bodies of ten rest
frequencies from the same rule; neutral, C-odd lights; e e+ -> 2 gamma at 511 keV each, back to back, for every electron
root at every phase; Breit-Wheeler back. Hidden choice it uses: the sign e (which light rides on +u2), the plate's own
(machine.signs, run 2722), read by no target except CPT through Theta. Price if it must be a Setting: one sign table
(120 bits), the same one the plate's hidden root already carries: nothing new. What stays red, each an expected failure
stating its target: Planck's every energy (one light frequency), two transverse polarisations (7, and longitudinal parts
for sigma +-1 pairs), unitarity (rank 36), CPT by Theta (the sign), the proton as a body (its quark roots part), the
hadrons' de Broglie frequencies, free light's energy under reading (c)'s inverse separation. Do we need to put in one
thing? Not for the greens. For the reds the first candidate is not a number but a structure: lights of more than one
frequency need a light to be more than +-u2 (the halves' separation, or a pair of lights), and the proton needs its
chronons to keep one drift.

## Slips

1. The predictions were made before computing but written into these notes after the computation.
2. Red was first seen as an import failure (machine.photon missing), not test by test.
3. The first CPT reason named only the 8 roots c0 negates; computed, the plate's sign fails Theta on 148 of 240 roots;
   the reason was corrected.
4. The first knock-out harness counted an expected failure whose target is reached (TargetReached) as red; the marks now
   tell 'reached' from 'FAIL'.
5. test_cache caught a cached function annotated with a mutable return type (dict); now Mapping.
6. Run 2727 was claimed by another agent while this run was named 2727; renamed 2728.

## Limits

The rule reads meetings on the four links from one start; a body started at different places, or chronons whose drifts
agree only over several periods, were not tried. The frequencies are floats rounded to fractions (checked to 1e-9). The
light's energy in keV takes the electron as m_e c^2 (the forced form gives every root 2: the unit). The slow test
(test_knock_out_table) was run as its parts (the same knock_out in subprocesses, scratchpad harness, and run_knocked on
test_cpt), not end to end. No Lean.
