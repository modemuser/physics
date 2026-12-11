# Run 1251: QUA-089 as a rule on links (a pair's mark is settled where the two records meet)

Lean: `TopDown/Quantum/RecordsMeet.lean`. This folder holds the notes and one small check on a net
that is not a lattice.

## Searched first

`registry.py find`: "records meet" (QUA-089, QUA-077, WAL-141), "mark settled meeting", "far
setting Bell", "carry rule gather", "Bell" (QUA-028, QUA-076, QUA-088, QUA-089, QUA-070), "light
cone" (EIN-097 only), "speed of light", "graph distance" (nothing), "one link a tick" (BOT-089,
BOT-002, BOT-038, BOT-100, QUA-037, BOT-071, ...). `seen.py`: "records meet" (the working rules, MAP.md,
PREMISES.md, BOXES.md, lab_notes.md: all the 26 Nov adoption), "mark settled meeting", "far
setting Bell", "carry rule gather", "light cone signal", "no signalling", "distance links"
(nothing for these). Read: QUA-089, QUA-088, WAL-141, WAL-134, QUA-035, QUA-028, QUA-077,
QUA-029, WAL-122, QUA-037, QUA-032, BOT-091, BOT-100, BOT-038, BOT-089, QUA-076; Lean
`TopDown/Quantum/GatherAndBell`, `TopDown/Horizon/OnesAndZeros` (`carry`, `counter`, `carryStep`,
`carry_within_one`), `TopDown/Horizon/HorizonShows` (`shows_is_sum`), `TopDown/Region/RegionIsMembrane`
(`tick_local`), `TopDown/Region/RegionSettles` (`tick`), `TopDown/Charge/LightStreams` (`Net`),
`TopDown/Rule/RecordSendsWave`.

What is there: no Lean statement of "one link a tick" as a bound on how soon a change at one
place can be seen at another (a cone), on any net. `tick_local` says one tick of the scattering
rule uses only what arrived at the place; nothing iterates it. `GatherAndBell` has "the far
setting has had time to arrive" only in the wording of its class. QUA-037 shows "as read" breaks
one link a tick, given that a reading settles a place.

## Tested and predicted (written before the Lean was checked and before the run)

1. A cone on any net (directed links, any content held at a place, any sequence of local steps,
   the far setting entering at the far place at any tick): what a place holds at tick t does
   not change with the far setting unless the far place is within t links. Predict: proven,
   short induction. Same on links, with the model's own scattering tick as an instance.
2. The meeting: a mark at the meeting place that changes with both settings needs t at least
   the links from each reading place to it; with every link having a reverse, t at least half
   the links between the two reading places. Predict: proven.
3. The bound is reached: the plainest rule that keeps what it holds and adds what arrives makes
   the meeting place hold both settings exactly when both are within t links. Predict: proven,
   and the rule only adds (P4).
4. Candidates for a record before it is whole. Predict: the three tests do not pick one; they
   rule out every record that is the same for both of a place's settings (the share ½, a carry
   counter fed ½, a place's own marks fed ½): from those the meeting place gets Bell's sum at
   most 2. Every record that tells the place's two settings apart passes (the setting with its
   tick, an amount whose phase carries the setting, a counter fed a setting-dependent amount
   from which the setting can be read back). That goes back to us.
5. Means: ones at the meeting within one of the running sum of cos²(b − a), the mean of a chance
   cos²(b − a); also with settings changed pair by pair (total only, not per setting).
6. Run (one round): an irregular net of 40 places (each place 2 to 5 links, both ways, built
   from a fixed list of links, no lattice). Two reading places A, B and a meeting place M.
   (a) the keep-and-add rule: the first tick at which M's holding changes with b equals the
   number of links from B to M (breadth-first count). Predict: equal at every M, for both A and B.
   (b) the model's scattering tick (q = the number of links at the place; amounts real): the
   first tick at which the amount on a link arriving at a place v changes with a change on
   B's links. Predict: never earlier than the links from B allow (theorem); equal to it at most
   places, later at a few where the amounts happen to cancel.

## Results

Lean (`TopDown/Quantum/RecordsMeet.lean`, `lake env lean` exits 0, no warnings after replacing one
deprecated lemma name; no sorry, no axiom): all of 1 to 5 proven as predicted. The theorems, the
exact class each holds for, and what is reused are in the file's header.

Run (`run.py`, `results.json`), one round, exact fractions, 40 places, 142 oriented links, 3 or 4
links a place, A = 0, B = 39, 5 links apart:
* (a) keep-and-add: the first tick at which a place holds A's entry, and B's, equals the
  breadth-first count of links at all 40 places. HELD. The earliest tick at which some place
  holds both is 3 (places 4, 5, 34, 35), against half of 5 = 2.5: the half-way bound
  (`meeting_half_way`) is met to the next whole tick.
* (b) scattering tick with q the number of links at each place (3 or 4: a link-local step, so
  covered by `far_change_unseen_links`, not by the one-q `tick_far_unseen`), a change of 1/3 on
  the links arriving at B: no link changed earlier than the theorem allows (0 of 142). HELD. Against the theorem's bound (the link's END place), 74
  links changed on time and 68 later. Read against the link's START place (d(B, start) + 1),
  138 of 142 change exactly on time and 4 change two ticks late (the links leaving places 15 and
  29, where the change arriving cancels in the scattering sum at first). So "later at a few where
  the amounts cancel" HELD once read against the start place; as first compared (end place) it
  FAILED, because the link form of the theorem is two ticks loose for links pointing back toward
  B (64 of the 68 change exactly two ticks after the end-place bound, the 4 that cancel four
  ticks after). Not chased further.

Candidates for a record before it is whole (the three tests: one link a tick, the grid results,
the means):
* one link a tick: passes for every candidate. The cone theorems hold for any content a place
  holds, so this test cannot tell candidates apart.
* the grid results: before the meeting every candidate passes (`reading_place_blind`, any
  content). At the meeting, a record that is the same for both of its place's settings gives at
  most 2 (`blind_record_at_most_two`): the share ½ (`share_record_at_most_two`), the remainder of a
  carry counter fed ½, a place's own carry marks fed ½ all FAIL. A record that tells the settings
  apart (the setting with its tick, an amount whose phase is turned by the setting, a counter fed
  a setting-dependent amount if the setting can be read back from it) lets the meeting run the pair
  counter: PASSES (`setting_record_above_two`, reused).
* the means: pass for every record that passes the grid test (`meeting_ones_close`,
  `meeting_ones_fixed`).
So the tests force, for two settings a side and four runs at fixed settings, that something
reaching the meeting place differs with each place's setting: the plain fact that marks made at
one place can change with a setting only through what reaches it. The one case shown to pass is
QUA-088's counter with both settings in hand, kept from pair to pair at one place; one fresh
counter a pair gives -2. Several candidates are left: back to us.

## Slips

* (b) was first compared with the theorem's end-place bound, read as "68 links late", and only
  then against the start place in the same run (one more section, same numbers, no new round).
  The looseness was then misread as one tick; it is two (second read).
* One deprecated lemma name (`Set.mem_setOf_eq`) in the first check; renamed.

## Limits

* `keepAdd` copies entries; it keeps no count. A record that is an amount and is MOVED to the
  meeting leaves its place (a taking back there, said from that place's side); one that is COPIED
  breaks the kept count. Which, is not said; it is part of "what a record is", ours.
* Where the meeting place is, and that the two records are brought together at all, is not made
  by anything here. Records that never meet give no whole mark.
* Three or more records: the cone applies to each reading place; no Bell sum for three.
* The carry rule at the meeting and the grid's cells are put in as before (WAL-134, QUA-076).
* No comparison with measurements.
