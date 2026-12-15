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

## The fix (16 Dec): every fusion on the plate wakes whole

Searched first (the coordinator's brief, two sets of words): `registry.py find plate fuse hidden` (CRY-1821, CRY-1829,
CRY-1835, CRY-2045, CRY-2049 among 11) and `registry.py find unstep reversible plate` (CRY-1811, CRY-1812, CRY-1815,
CRY-1816 among 14), with `seen.py` on both; the defect itself is this run's failed prediction above (CRY-NEW-509).
New here relative to those: the plate's fuse rule made reversible through any number of fusions of one chronon.

Seen red first: `test_target_every_fusion_on_the_plate_wakes_whole` xfail (26 second fusions in 60 ticks; the visible
root sum changes from tick 50 back; at 0, 39 roots and 40 places differ).

### The cause, read in `Plate._meeting` and `Plate._unfuse`

At a fusion at tick t the holder i1 (which shows a + b) gets `hid[i1] = a` and the partner i2 gets `hid[i2] = b`,
`on[i2] = False`, `off_t[i2] = t`, `mate[i2] = i1`; the wake at t (stepping back) sets root[i1] = w^t hid[i1],
root[i2] = w^t hid[i2]. `hid` holds one root a chronon, but a chronon can hold several fusions not yet woken:
- as holder twice: i1 fuses at t1 (hiding j1), then at t2 > t1 again (hiding j2): `hid[i1]` is written anew at t2, so
  the wake at t1 gives i1 its root of t2, not of t1;
- as holder, then hidden: i1 holds j1 from t1 and is itself hidden at t2 by another holder k: `hid[i1]` is written with
  its own root at t2, and the root it had before t1 is lost the same way.
The partner's slot is safe: a hidden chronon meets nothing, so it is hidden at most once until it wakes, and each
fusion has exactly one hidden partner, unique to it while it lasts.

The annihilation branch ('light') writes `hid` too, but as a swap: (root, hid) -> (w hid, root at tick 0), a bijection
undone by the same meeting stepping back; nothing is overwritten that is not kept, so it needs no change.

### Predictions (before the change)

1. The fix: a stack of hidden roots a chronon, threaded through the hidden partners. At a fusion the partner j (unique
   to the fusion) keeps what `hid[i1]` and `hid[i2]` were before it (two new arrays, `under_mate[j]`, `under_own[j]`);
   the wake at t sets the roots from `hid` as now, then pops: hid[mate] = under_mate[j], hid[j] = under_own[j]. Wakes
   go in reverse order of fusions, so each wake finds on top what its own fusion pushed. Vectorised as now: at one
   tick every chronon is in at most one pair, so no index repeats.
2. Forward nothing changes: `hid`, `on`, `off_t`, `mate` and the roots are written as before, the new arrays are only
   read going back. So every forward result stands: the count with the hidden, the visible root sum, the closed
   vertex a + b - c = 0 (it reads hid at the tick of the fusion), the visible colour, labels.plate_colour's miss.
3. Back through single fusions nothing changes (the pop restores a value no later wake reads).
4. The target turns green; its mark goes. Every other test of the list keeps its result: no other test steps a
   fusing plate back through a second fusion (test_plate's electrons and late positrons each fuse once;
   machine.world has its own meetings and does not use Plate's fuse). Speed: the same within noise.
5. With the wake also resetting `mate[j] = -1` the whole state (roots, places, hid, on, off_t, mate) is the start's
   after 60 forward and 60 back.

### What was written

- `machine/plate.py`: two arrays, `under_mate` and `under_own` (set up with `hid` when the fuse rule first meets). At a
  fusion, before `hid` is written: `under_mate[i2], under_own[i2] = hid[i1], hid[i2]`. In `_unfuse`, after the roots
  are set from `hid` as before: `hid[i], hid[j] = under_mate[j], under_own[j]`, and `mate[j] = -1` with `off_t[j] = -1`.
  Three lines in the engine, vectorised; the forward step is unchanged but for one extra write a fusion.
- `tests/collision/test_plate_guards.py`: the target's expected-failure mark removed (and `_wake_today`, its reason);
  docstrings that said "not today" now say it holds; a new guard,
  `test_the_fusing_gas_forward_and_back_is_the_start_exactly`: two gases of 1500 on 32 x 32 (seeds 3 and 5), 60 ticks
  forward (second fusions > 0) and 60 back; going back at every tick the hidden are exactly those with a fusion tick
  set and not after now; at 0 the roots, places, `hid` (as the rule set it up, the roots of tick 1 before any fusion),
  `on`, `off_t` and `mate` are the start's. 0.1 s.

### Results

- Before (same commands, the tree as found): test_plate_guards 10 ok and 1 xfail (the target); the guard did not exist.
- After: test_plate_guards 12 ok, no xfail. Checked in scratch that both the target and the new guard FAIL with the
  old wake (no pop) put back by a monkeypatch: the guard catches the defect.
- Every other test of the list kept its result exactly (ok/FAIL/xfail lines diffed before and after): machine/test_plate
  27 ok, test_loop 11 ok, test_conservation 7 ok, nuclei/test_seesaws 10 ok, spacetime/test_durations 6 ok,
  test_universe 16 ok, test_sides 3 ok, test_targets 10 ok, test_numbers 6 ok; test_procedure 14 ok and 1 FAIL both
  before and after (`test_a_run_folder_holds_no_script_without_its_reason`: run2714's probe.py, not touched here).
  machine.world does not use the plate's fuse (it only reads plate.PURE), so test_conservation and test_universe do
  not step this code.
- Speed: test_plate's benchmark, 2,000,000 chronons on 1024 x 1024, a tick 13 ms before, 12 ms after (noise).
- Predictions 1 to 5: all HELD.

### Slips

- The first draft of the guard compared `hid` after a re-step; replaced by the plain statement (hid at 0 equals the
  roots at tick 1 before any fusion, which is what the rule's set-up writes) before any run of it.
- `under_mate` and `under_own` keep stale values for a chronon that is visible; they are read only while it is hidden,
  so the guard does not compare them.
