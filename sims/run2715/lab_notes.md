# Run 2715: the tests a proton collision will need (item A of the queue, parked)

Test-driven physics: this run writes TESTS only, no new physics. The proton collision waits until how holons connect
is settled; its targets stand now, and the code it will rest on is pinned now.

## Searched first

The brief's search (coordinator, 15 Dec), two sets of words:

- `registry.py find confinement colour whole turn` (501 records hold half): MAT-110 (the triple helix, colour as three
  strands), MAT-111 (confinement as bookkeeping: open), BOT-297 (colour never ticking), CRY-004.
- `seen.py confinement colour whole turn`: HL-75, HL-78, the hub-less turn's dictionary.
- `registry.py find pair annihilation fuse plate` (89 records): CRY-1817 (E8's addition as a rule of Life on the plate),
  CRY-1821 (annihilation of a resting pair to light without a hidden root: open), CRY-1824, CRY-1832.
- `seen.py pair annihilation fuse plate`: the plate's question marks, first round (runs 2145 to 2148).

The package, read before writing (what is new is relative to these):

- tests/machine/test_plate.py guards the plate engine: paths (run 2139), unstep, period sixty, the drift, ring counts,
  jump, the field, meeting as reflection, reversible meetings, the log, passing the bit, annihilation to light and back,
  an electron and a late positron fusing and splitting again (back at t = 0 only), hydrogen fusing at the first tick
  or leaving (run 2415).
- tests/machine/test_conservation.py guards machine.world (not the plate): the total root through annihilations and
  fusions, the total place, charge and colour at every meeting by name, the count of chronons in the world's ledger,
  B - L linear, baryon and lepton number kept by the meetings allowed.
- tests/particles/test_particles.py and tests/laws/test_established.py (H_115, H_116): hadrons built one quark per
  colour, the decuplet's and octet's charges and strangeness, the Delta's four charges, hydrogen neutral.
- tests/nuclei/test_seesaws.py: the seesaws' labels, one w, SU(4).

New here: the plate's fuse and wake guarded at every tick (the count with the hidden ones, the visible root sum, a
mid-run wake, the closed vertex, the visible colour), the colour clock read on every named hadron and on every set
of roots, the hadrons' charges and baryon numbers against the PDG's own table, the e+e- R ratio and the
Gross-Llewellyn Smith integral as label tests, and the collision's unreached targets.

## Predictions (written before the tests ran)

Computed beforehand in a scratch script (the R windows): that computation guided the predictions below; it is said.

1. Guards: all pass today (the engine was written to keep them). Side prediction: physics.labels.plate_colour, which
   sums every chronon including the hidden ones, is NOT kept through a fusion (the hidden partner is counted twice);
   the visible colour is.
2. Labels: the charges and baryon numbers of the lightest u, d, s hadrons from the package's quark content equal the
   PDG's: pass. R counts three colours (the nearest whole N_c) in all three windows: pass. The GLS integral counts three
   valence quarks: pass.
3. R within the measured error, R = N_c sum Q^2 (1 + alpha_s/pi), the package's alpha_s (1/10 at M_Z, one loop):
   between charm and bottom passes; below charm fails (about 2.6 standard errors: the package's alpha_s is small at
   2 GeV); above bottom fails (about 1.5).
4. Targets not reached: every one an expected failure (the quarkonium levels, the string tension, the lightest wake,
   the charged multiplicity, the GLS values): the package has no potential, no waking by energy, no structure function.

## What was written

- `src/python/physics/tests/collision/` (a folder, not two files in machine/ and particles/: the collision is one
  subject that reads the plate, the labels and four data sources, and its test list is its chapter):
  `test_plate_guards.py` (guards; one target), `test_collision_labels.py` (label targets), `test_collision_targets.py`
  (targets not reached); registered in `run_all.py`.
- One sum over labels in the package: `particles.hadrons.r_ratio(*flavours)` = N_c sum Q^2, the colours counted.
- Data, one module a source: `data.pdg_r_ratio` (registry/data/pdg_r_ratio.csv by fetch_r_ratio.py: the PDG's R
  compilation, rpp2022-hadronicrpp_page1001.dat, 1400 points), `data.pdg_mc` (registry/data/pdg_mass_width_2026.txt by
  fetch_pdg_mc.py, byte for byte), `data.bgs2005` (string tension, two charmonium fits, read from arXiv:hep-ph/0505002v2),
  `data.ccfr1998` (the GLS integral, Table III of arXiv:hep-ex/9808015v1). DOIs checked at api.crossref.org.
  The four added to test_targets' DATA_MODULES, so the guard against misses written as passes reads them.

## Results

Guards (test_plate_guards, 9 ok, one slow; 1 expected failure):
- the count with the hidden, both ways in a gas of 1500 on 32 x 32 (60 ticks, 261 hidden at the end): held;
- the visible root sum in the tick-0 frame: held forward in the gas, both ways for single fusions;
- a + b + (-c) = 0 for every fused pair, c a W, gluon or ring root; p + e = n + nu = 0: held;
- the seesaws' pairs never fuse (p, e and n, nu product -2; the deuteron's place an e^c root, PURE 0): held;
- a hidden chronon keeps its place; a single fusion wakes whole at any tick (37, 21, 8, 1, 0): held;
- colour: hour pair zero iff colour weight a multiple of (1,1,1), whole iff no third left, on 240 roots and 28 680
  pairs; 520 baryons and mesons and 1740 seesaw quark triples singlets; check_confined refuses every first-family set
  of one to three quarks with a third left; the visible colour of a fusing gas kept: held.
- labels.plate_colour (every chronon, current frame) is not kept under fusion: as predicted.

Labels (test_collision_labels, 5 ok, 2 expected failures):
- N_c sum Q^2 = 2, 10/3, 11/3: ok.
- R from charm to bottom (psi(4415) to Upsilon(1S)): +0.036 +- 0.065 from the package, within error: ok.
- R below charm (below the J/psi, 24 inclusive points, KEDR and BES): +0.147 +- 0.056 (+2.6): expected failure.
- R above bottom (Upsilon(11020) to 16.3 GeV, 11 points, 7 experiments): +0.121 +- 0.081 (+1.5): expected failure.
- R counts three colours in all three windows; GLS counts three quarks in all six bins; the 76 u, d, s charge states
  of the PDG's table have the PDG's charge and baryon number: ok.

Targets (test_collision_targets, 6 expected failures): charmonium levels, bottomonium levels, string tension
(quarkonium absent), lightest wake a pion, charged multiplicity at M_W and M_Z (collision absent), GLS values
(structure absent). Dropped: jets as whole hadrons, Bjorken scaling of F2 (no clean published number).

## Slips and failed predictions

- FAILED prediction: "all guards pass today". The wake after a second fusion does not: plate._meeting overwrites
  hid[i1] when a chronon that already holds a fusion fuses again, so its first hidden root is lost. In the gas, 26
  second fusions in 60 ticks; stepping back the visible root sum and colour change from tick 50, and at 0, 39 roots and
  40 places differ. The count, the root sum, the vertex and the colour were then written for what holds (the gas
  forward, single fusions both ways) and the rest stated as a target, test_target_every_fusion_on_the_plate_wakes_whole,
  an expected failure. Also seen on the way: a hidden chronon's mate can itself be hidden later (a chain), so "every
  hidden one's mate is visible" holds only at the tick of the fusion.
- The PDG's R file prints KEDR's systematics in absolute units in its per-cent column (0.16 at 1841 MeV, KEDR's Table
  13: 0.158): data.pdg_r_ratio.errors reads them as KEDR prints them; said in the module.
- The window above bottom ends at s = (alpha_s/pi) M_Z^2 (16.3 GeV with the package's alpha_s), to keep the Z out
  without computing it; PETRA's precise points at 34 GeV are outside (taken to 36 GeV the residual is +0.140 +- 0.047,
  +3.0: computed in scratch, not a test).
- First runs of the hadron count said 77 where the table gives 76: the docstring was corrected to 76 before any pass.

## Limits

- One standard error is strict: a right law fails it about a third of the time. The R windows' errors hold each
  experiment's systematic in full and treat experiments as independent.
- alpha_s is the package's (1/10 at M_Z, a put-in, read where config says): the measured alpha_s would move both
  failing windows towards the data.
- The targets' interfaces (quarkonium.levels, string_tension, collision.lightest_wake, charged_multiplicity,
  structure.gls) are a proposal for the work, named in the module's docstring.
