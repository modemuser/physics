# Run 2750: what the CPT debugger found: radiation's headings, the merge that never splits, the one-way rules

Test-driven physics: the targets come first as tests (tests/machine/test_cpt_findings.py and the target of run 2720 in
tests/machine/test_cpt_sweep.py), seen red, then the physics in the package (modem/places.py, machine/world.py, a
priced Setting in config.py).

## Searched first

The coordinator's search (brief: `CPT radiation headings`, `merge places reversible`, in both registries) and mine
(`registry.py find split merge time reversal`, `find reversible fusion annihilation`, `seen.py order of adding
headings`):

- CRY-NEW-514 (run 2720, the sweep): five CPT breaks; (4) radiation's headings read the order of adding
  (Places._headings_after: e_j to the place added first, P e_j to the other), the one CP break of the sweep; (3) the
  modem's merge never splits; (1, 2) annihilation and fusion one-way; (5) passing in theta on the holon net.
- CRY-NEW-513 (run 2719): on the plate the reversal forces fusion that also splits ('fuse_both': a fused chronon alone
  on the pixel of the partner it last fused with splits back) and passing in the boundary root v0 = theta + w^-1 theta;
  no meeting built from W(E8) breaks CP.
- CRY-NEW-518 (run 2724, machine.meetings): the modem's merge is fusion's map Pi(a, b) = (a + b, nothing): one
  mechanism (bits are linear), not injective, no reversal.
- CRY-NEW-527 (run 2731): the found meeting behind config.meeting_rules ('found': nothing ends, no places merge,
  lights meeting give the pair back).
- Runs 2446, 2448 (radiation: e_j and P e_j, back to back; test_light's E = m c^2 radiates 126 pairs added at one
  point, every one with bit 0 at the first tick).

New here relative to CRY-NEW-514 and CRY-NEW-513: the fixes on E12's tick with the modem's places (2719 did the plate
only): radiation's headings from the roots, a merge that splits, and the price of what stays one-way.

## Tested, and predicted (written before any code)

1. Radiation's headings from the pair's own roots. The bit just used cannot decide (the 126 pairs of test_light meet
   with bit 0). The root does: of a, -a exactly one is positive in the one positive system the tick fixes (the hop
   reads theta, the highest root of exactly one of the two systems; machine.signs). The world, which reads roots,
   lists the positive one first in the 'radiate' event; the modem gives e_j to the first, P e_j to the other.
   Predicted: test_target_radiation_does_not_depend_on_the_order_of_adding GREEN, and on all 240 opposite pairs added
   at one point both orders give one run.
2. CP of radiation. By hand: the charge move of a light is g d with g C-odd and the place P-odd, so CP keeps a free
   light with its heading kept. The CP image of a radiating pair (a at A, -a at B) is (-a at -A, a at -B): the same
   two roots, the same bits, the same arrival steps, at the mirrored point: the two members with their roles swapped.
   So any rule local in the pair that gives the two lights distinct headings breaks CP; only one heading for both
   would keep it (and then the two lights' energy moves add to a null vector, not to the pair at rest). Predicted:
   CP stays broken for 'places: reflect' (a theorem by hand, pinned by a test), now by the roots, not by the order.
3. T of radiation: two opposite lights meeting re-radiate (headings re-dealt); nothing gives the pair back under the
   put-in meetings. Predicted: CPT of 'places: reflect' stays an expected failure (the inverse is the found meeting's).
4. The merge that splits (Setting `place_merge`, 'splits'). Forced by the reversal, symmetric in the two (no order of
   adding): two places alone at one point merge into one place that moves by the summed bit, each keeping its own
   track out of sight (as the plate's hidden partner); the merged place splits back into the two when it is alone at
   its point and both tracks are there with it (each member's own move since the merge back to zero). The step is
   then an involution at the boundary (merge <-> split) carried to itself by Theta. Predicted: CPT HELD on a gas of
   non-opposite pairs that meet ('places: merge splits' row pattern --+++++ as free places), unstep exact; under the
   default 'for ever' CPT broken (expected failure, the price).
   Predicted share of merged pairs that split within a year (120 ticks): about 0.3 (a guess).
5. Fusion: with places the world's fusion and the modem's merge are one map (CRY-NEW-518); the merge that splits is
   the reversible fusion on E12's tick: a merged fusable pair (<a, b> = -1, a + b of one wave) moves step for step as
   the world's fused chronon a + b until it splits. Predicted HELD (bits linear).
6. Annihilation: its reversible version is the found meeting (run 2731). CPT of world + places under
   meeting_rules = 'found' on opposite pairs that meet: predicted BROKEN (the 'pair back' condition reads the move just
   made, the boundary issue of 2719), uncertain.
7. Passing in theta on the holon net (machine.holons): outside this run's files; not touched.

## Results

Seen red first (tests/machine/test_cpt_findings.py before any package change): the order test failed on the first
root, (-2, -3, -4, -6, -5, -4, -3, -2) = -theta; every merge test failed for want of config `place_merge`; run 2720's
target test_target_radiation_does_not_depend_on_the_order_of_adding stood as an expected failure.

Green after (tests/machine/test_cpt_findings.py: 11 ok, 2 expected failures):

1. Radiation's headings from the roots (machine.world: the 'radiate' event lists first the root positive now,
   ht(a) = <a, rho> > 0; modem.places: e_j to that one's place, P e_j to the other). On every one of the 240 roots added
   at one point with its opposite, both orders give one run for 24 ticks (headings, points, energy moves); 144 of the
   240 radiate within those ticks (126 at the first tick, as test_light). Run 2720's target
   test_target_radiation_does_not_depend_on_the_order_of_adding raised TargetReached: its mark is removed. HELD.
2. CP of radiation (theorem by hand, checked): up to the meeting CP carries the run to the run; at each meeting point
   both worlds hold one opposite pair, CP maps the place of a to the place of -a: a rule local in the pair that deals
   two distinct headings cannot keep CP. Measured on the meeting gas (three opposite pairs, two free chronons, 16
   ticks): C 1.0, P 1.0, CP 0.75 (the 6 radiating places of 8), the same with the gas added in reverse order (it was
   CP 0.5 by the order of adding). HELD. The row 'places: reflect' of the sweep stays "-------".
3. CPT of radiation: 0.75, an expected failure (opposite lights that meet re-radiate; nothing gives the pair back
   under the put-in meetings). HELD.
4. The merge that splits (config place_merge = 'splits'). On a gas of three non-opposite pairs that first meet at
   tick 7 (one splits at tick 8, one at tick 11, one holds past 16): C 1.0, P 1.0, CP 0, T 0, CPT 0, with the
   reversal among the four of the free places (+-c0, +-c0 w^15 with the place's sign, run 2720): the CPT target is
   reached. Under 'for ever' (the default): T and CPT 1.0 (every place: the three merged places never part), an
   expected failure stating the price. Unstep exact through merges and splits. HELD.
   Share: of the 443 sampled non-opposite pairs (764 sampled, 321 met before tick 7) first meeting at tick 7, 175 split
   at tick 8 (both bits 0 on tick 7: merged and parted in one tick, as the plate's hydrogen under 'fuse_both'), 4 at
   tick 11, 264 hold past tick 16: 179/443 = 0.40 within nine ticks. Predicted about 0.3 within a year: FAILED in
   kind (most split at once, the rest hold).
5. Fusion as the merge: for every fusable pair in the sample (<a, b> = -1, a + b of one wave) the merged place moves
   tick for tick as one chronon a + b added at the merge point (bits are linear). HELD.
6. The found meeting's CPT on the places: NOT TESTED (dropped): its state holds a polarisation in the tick-0 frame,
   which this run's snapshot and rebuild do not carry, so a red would have said nothing of the rule.

Equations. The charge move: c_j <- c_j + sum_i g_i, g_i = <w alpha_i, theta>; a light c <- c + g d. CP: (alpha, c, d)
-> (-alpha, -c, d) keeps both. The reversal: step^n X step^n = X with X = (alpha -> c alpha, c_(sigma j) -> s c_j,
t -> 0), sigma = (2, 3, 0, 1). The merge that splits: a merged place m at X with tracks G_p, G_q, X - x0 = (G_p - x0) +
(G_q - x0); split iff m alone at X and G_p = G_q = X (then x0 = X); merge iff exactly two places at one point. M^2 = 1
at the boundary, and Theta0 M Theta0 = M since the condition reads points only (mapped alike).

## Slips

1. The gas builder first tested "not met before tick 7" as equal displacements from tick 0 (_move(a, 0, t) ==
   _move(b, 0, t)); the right condition is equal displacements to tick 7 (_move(a, t, 7) == _move(b, t, 7)); 321 of 764
   sampled pairs meet earlier. Found when the fusion test failed on pairs that never merged at tick 7.
2. The first gas reused one root (-theta) in all three pairs; made distinct.
3. The pins (C, P, CP of radiation; the shares) were written as placeholders and filled from the computed values.
4. The T search first ran all 120 inverters x signs; cut to the four reversals of the free places (a reversal of the
   rule with meetings must reverse the free motion between them), so the expected failures fail fast.

## Limits

Samples: one gas of three merging pairs for the merge's CPT, the meeting gas of run 2720 for radiation, 443 pairs for
the share. Not done: an absorption (two back-to-back opposite lights back into the pair) as radiation's inverse. By
hand: Theta carries the link just used at a boundary to the mirror of the link about to be used, so a heading dealt
from one link of the boundary is not carried to itself, and for the order 0 1 2 3 1 0 3 2 no equivariant choice of one
link of the boundary exists (the unordered pair {1, 3} is fixed by sigma, which swaps 1 and 3); and pairs that linger
(bit 0) would flicker between bodies and lights, against test_light's year of light. Passing in theta on the holon
net (machine.holons) is outside this run's files: not touched, its expected failure stands. The world's annihilation
and fusion stay put-ins priced by world_meeting (their CPT failures: run 2720). No Lean.

Package: machine.world._positive and the radiate event's order; modem.places: Place.held, split_at, spans; join, the
merge that splits, the heading rule; config place_merge (put in, a switch). Settings read: place_merge, world_meeting,
link_order (the default), meeting_rules (the default).
