# Run 1302: the piano and the zigzag, redone (MAT-089, 090, 091, 093, 094, 095, 096, 097)

Redo of the tower's sandbox findings of the rung "the tower: the hub, the box and the sixteen".
Code: `run.py` (numpy, plain Python, exact fractions where said). Results: `results.json`.

## Searched first

`registry.py find piano chord`, `find zigzag flip`, `find weak gate three inputs`; `seen.py piano sixteen`,
`seen.py tetrahedron latch`, `seen.py diameters opposite swap`. Found: the eight records above; run 1269
(TopDown/Floor/HubAndBox, BoxRefocus; BOT-224 to BOT-232) has already redone MAT-094, 095, 097 for the mixers
Hall, sqiswap and HSd (256 chords exact; 6 to 12 slots; the 240 split; the kernel of the ring's links
twice). Not redone there and so done here: other ring wirings and other pairings of the slots (MAT-094,
095), the tetrahedron and the latch placing (MAT-096; runs 875-879), the weak flip as a three-input gate and
the four operations (MAT-093; 886-889), the bit loop and the share of flips (MAT-091; 894-895), the
single NOR hub reading a memory (MAT-089; 790), the reversible hub's tables (MAT-090; 819, 826).
Map's mass law: BOD-005 (a body bounces once every n ticks), BOD-015 (a phase on what bounces is a mass:
cos E = cos(D/2) cos nu0), MAT-108 (mass as how often the zigzag flips a latch), TopDown/Dynamics/Body/MassLaw.
Old code read first (notes/tower-code/runs/run845, 873-879, 886-889, 891, 894, 895, 790, 819, 826): each
matches its index line (845, 873, 874, 875, 877, 879, 886-889, 891, 894, 895, 790, 819, 826). Run 876,
878, 919 not rerun (876/878 are larger variants of the tetrahedron; 919 is in 1269 as HSd).
No tower code for 887's source beyond the printed lines (it is exact arithmetic, redone with fractions).

## Tested

A. MAT-094: all 256 chords of the tower's box (what "render" means in the code), the 16 charges, then ONE
   thing varied: (i) the wiring of the ring (all 15 circulant graphs on 8 slots, the cube, two squares,
   path, star, 300 random graphs, seed 1302), (ii) the pairing of the slots (all 105 perfect matchings) in
   the pair-swap mixer.
B. MAT-095: all 105 matchings and the tower's seven patterns, which keep which charge.
C. MAT-096: ring against tetrahedron of keys: colour symmetry exact or not; latch placing on all eight slots.
D. MAT-093: the weak flip as a bijection; all 40320 permutations of three wires; the four operations
   (runs 886, 888, 889); the exact 3/8 sum (887).
E. MAT-091 and 097: the bit loop (894, 895) done as an exact share of flips a day against the latch angle.
F. MAT-089 and 090: the NOR hub and its memory (790) exhaustively; the hub's generation table (819); the
   heat of the merging row (826).

## Predicted before (saved before the first real run)

1. (A) 256 chords: 16 renders of 16 chords each for the Hall box (reproduces 1269), the render a function of
   the four key bits. Charges: the sixteen charges of one generation with antiparticles, in the pairs of
   MAT-076's complement table, from the weights put in.
2. (A) Sixteen is NOT forced by the ring: most other ring wirings give 1, 256 or other numbers, because the
   refocus at round 3 needs the links twice to vanish on key-bit-equal chords (1269's criterion). Sixteen
   needs the pairing of slots to be the kernel of the wiring twice; if the matching is put in in the mixer
   (pair-swap), 2^4 = 16 for every one of the 105 matchings (up to flipping a pair in the outputs).
3. (B) Every matching keeps its four pair counts exactly (by hand: a swap inside a pair keeps the sum); the
   tower's weights give a kept charge only where each pair has equal weights: 15 of the 105 matchings (the
   two weak slots paired together and the six colour slots paired among themselves: 15 matchings).
4. (D) Among all 40320 permutations of three wires, the only non-identity ones keeping the charge with
   weights (front, back, W) = (2, -1, 3)/3 are the tower's weak flip (1,0,0)<->(0,1,1): the third wire is
   forced by conservation; with two wires there is none.
5. (D) The four operations are not found (sum, difference, product, ratio against box mass: weak or
   unordered correlations), as in the tower.
6. (C) The tetrahedron is exactly symmetric under any swap of colours; the ring is not (square: two plus
   one). Without the latch all eight outputs have equal mass measure (about 60% sure: they may differ by
   slot role even without a latch).
7. (E) The flip share of a day is an exact algebraic function of the latch angle; at the tower's eighth
   turn it is near one half (not exactly: the tower said 'about half the days'). The neutrino: none.
   The zigzag is the map's bounce with the bit put in: flip share grows with the latch angle, and is 0 at
   angle 0. I do not expect the share to equal the map's mass law cos E = cos(D/2) cos nu0 in form.
8. (F) A NOR hub reading a memory of k states: its readout separates at most two classes, a subset and
   its rest (3 against 1 for one reader); exact.
9. (F) 819: same-gate rows give exactly diagonal tables; different gates generic angles; hub size changes
   the angles (put in); the tribimaximal numbers 35.26, 45 and 0 do not come out exactly.


## Results

Files: `results.json` (all parts merged), `results_<A1,A2,B,C,D,E,E2,F1,G,H,I>.json`, code `run.py`
(`python run.py A B C D E E2 F G H I`). Floats everywhere except the Lean file and the fractions in D.
Lean (one new file, compiled alone with `lake env lean -DautoImplicit=false`, no sorry, no axiom, no
`lake build`): `TopDown/Matter/PianoSixteen.lean` (not yet registered in Physics.lean or premises.py: the
brief forbids me to touch those).

### A. MAT-094, the piano (computed)

- What "render" means in the old code (run 845): the exact table of the 256 output odds, rounded to three
  decimals, of the state after three rounds (round = layer, press the chord (flip the slots), layer, latch),
  started on the empty box. Two chords render alike when the rounded tables are equal. With six decimals
  the same 16 (checked). The latch there is the eighth turn plus a flip on slot 6 (T.X).
- All 256 chords, Hall box (H on every slot), ring of eight: exactly 16 renders of 16 chords each;
  each render has four outputs; the render is a function of the four key bits (slot k XOR slot k+4) and
  of nothing else (checked); the class of the empty chord is the 16 chords with slot k = slot k+4 and
  is a linear subspace. Reproduces run 845 and run 1269.
- The 16 with charges (weights put in: weak slots 2, 6 weight 1; the six colour slots weight -1/3; a
  particle is the chord with its key bits on the front slots 0, 1, 2, 3): charges -1, 0, 0, 1,
  and three each of -2/3, -1/3, 1/3, 2/3. Complementing all four keys flips the sign of the charge for
  every one of the 16 (checked; the proven statement is TopDown/Matter/ComplementCharge). So the charge table
  is the weights, not the box.
- ONE thing varied, the ring's wiring (Hall mixer; all 15 non-empty circulant graphs on 8 slots, the empty graph,
  cube, two squares, path, star, K8, and 300 random graphs, seed 1302, a setting). Renders at round 3:
  16 for 4 of the 15 non-empty circulants (the 8-ring itself, its multiplier-3 copy, and the two with
  links at distance 1 and 2, and 2 and 3), 1 for most others; for the 300 random graphs: 1 (115), 2 (137),
  4 (43), 8 (4), 16 (1). In every 16 case the class of the empty chord is exactly slot k = slot k+4. At round 6 other wirings
  (distance 4 alone, 1+3+4, the cube) give 16, and others 24, 8, 12, 32: not examined further (limit).
  So sixteen is not a feature of "eight slots": it needs a wiring whose links taken twice vanish on the
  chords with slot k = slot k+4 (1269's criterion) and then the pairing is the opposite slots.
- ONE thing varied, the pairing in a count-keeping mixer (the half swap inside each pair; ring links fixed; quarter-turn phase
  latch on slot 6; chord pressed every round): ALL 105 perfect matchings of the eight slots give exactly 16 renders ONLY when a render is read up to flipping a pair in the output (second reader: each of the 16 classes is one value of the four pair parities, which the mixer conserves by construction, so this 16 is built in by the mixer and the reading)
  once a render is read up to flipping a pair in the output (R2 = 16 for 105 of 105); read strictly the counts
  are 81 (9 matchings), 102 (36), 108 (48), 144 (12). So 2^4 = 16 comes from four pairs with two classes each
  (a pair empty or full read alike, or one), whichever pairs. With the eighth-turn latch of the first box the same
  mixer gives other counts (119 renders for the diameters): the counts depend on the latch, which is put in.

### B. MAT-095, only opposite swaps (computed, plus by hand)

- All 105 matchings: the layer commutes with each of the four pair counts exactly (numerically 0.0); by hand:
  a half swap inside a pair keeps that pair's sum and the phases are diagonal.
- With the tower's weights (put in) the layer keeps the charge for exactly 15 of the 105 matchings: the
  weak slots 2 and 6 paired together and the six colour slots paired among themselves ((6-1)!! = 15). The
  diameters are one of the 15. So "charge exact" needs the pairing to respect the weights: the box does not
  choose the weights, the weights choose the pairs.
- Run 874's seven patterns reproduced (charge drift of the 16 particles over 6 beats): diameters 1e-15, run
  873's triangle plus diameters 1e-15; neighbours 1.28, two apart 1.15, three apart 1.21, neighbours + diameters
  1.26, two apart + diameters 1.05 (all more than one unit: the tower's words hold). All seven give 16
  distinct renders of the 16 particle chords at beats 3 and 6: distinctness does not tell the patterns apart.

### C. MAT-096, the tetrahedron and the latch (computed)

- Colour symmetry: the box with links among the four front slots and among the four back slots (all pairs),
  swap mixer on the diameters, is exactly symmetric under all six permutations of the colour keys (commutator
  0.0, also with the latch on the lepton slot); the ring box is not (commutators 1.0 and 1.41).
- Mass measure of the old code (the angle of a particle's eigenphases as a fraction of a half turn, weighted
  by the particle's overlaps; a number I read as "how much of a half turn a tick turns it", a guide): without a latch
  all eight single-slot particles come out EXACTLY equal (0.5) in the ring box AND in the tetrahedron: it holds for
  every wiring, because one particle sees no links (a reading of the code; checked in both). A latch of an eighth turn
  on a lepton slot changes only that lepton (0.7227) and its diameter partner (0.5273); the quarks stay at 0.5 exactly, colour spread 0.
  A latch on a quark slot changes the quark of that slot (0.7227) and its partner (0.5273) and so splits the colours (spread 0.22): the
  colour symmetry then breaks. So "a particle gains weight only where the latch touches it" holds, and "placing the latch is choosing"
  holds; the tetrahedron adds colour symmetry for several-particle chords, not this.
- The old order-against-measurement test of run 877 is not redone (it compares with measured masses).

### D. MAT-093, the weak flip (proven in Lean; computed; by hand)

- Lean `TopDown/Matter/PianoSixteen`: with charge weights (2, -1, 3)/3 on (front, back, W) exactly one pair of different
  states of the three wires has the same charge, (1,0,0) and (0,1,1); a charge keeping bijection of the eight states of the three wires is
  the identity or the weak flip; on two wires none exists. Checked by counting all 40320 permutations: 2 conserving
  (identity and the flip). With the weights (front 1, back 0, W 1) there are 96, with all weights 1 there are 36, with (2,-1,2) there are 4:
  the uniqueness comes from the tower's weights with front = back + W, which are put in.
- The flip is a bijection, its own inverse, keeps front + back count and the charge (checked).
- Run 886 reproduced: every move keeps the total count N; the W moves do not keep Q or the front-back difference.
  Run 887 by exact fractions: sum T3^2 / sum Q^2 is 3/4 for the left-handed eight and 3/8 with the right-handed
  partners (arithmetic of the weights put in; no bridge).
- Runs 888, 889 (ten slots, W+ and W-, flip3 gates): front/back shares, difference, product, box mass for u, d, e, nu, proton, neutron,
  hydrogen: Spearman against the box mass: difference -0.61, product +0.50, sum -0.39 on seven chords. Not ordered; at seven points
  neither is significant. "Four operations not found" reproduced as "not found in this test", an open lead, not excluded.

### E. MAT-091 and 097, the zigzag (computed; the 2x2 core proven)

- Nine slots (the eight and a W+ slot), HS on each diameter's (front on, back off, W off) / (front off, back on, W on) block
  (run 894/895's gate), tetrahedron phases, a day of three beats. Without a latch every single particle returns to itself with
  probability 1 (Uf^3 is a phase on every single-slot state: 21/24 of a turn on the up slots, 18/24 on the down slots).
- The share of u that comes out as d + W+, latch phase theta on the three down colour slots in the MIDDLE of the day:
  sin^2(theta/2) = (1 - cos theta)/2 EXACTLY (Fourier coefficients: a0 = 1/2, cos coefficient -1/2, the rest below 1e-16),
  0.1464 at an eighth turn, 0.5 at a quarter turn, 1 at a half turn; with the latch in the first or last beat of the day the share is 0.
  Proven for the 2x2 core in Lean (`flip_share`, `flip_share_quarter`). The neutrino: 0 exactly (the latch is not on its flipped state e), d and e: 0 (their
  diameter slot is already full: one-way). Charge Q (with the W+ weight 1) is kept exactly by the whole day (checked).
- Second reader: the tower's "about half the days" is occupancy over a chain of days (run 895 draws 30 days), which tends to 1/2 at every nonzero latch angle (mean over 30 days about 0.46 at the eighth turn); the per-day flip chance is sin^2(theta/2), 14.6% at the eighth turn, 1/2 at the quarter turn. Run 1300 (WAL-156) has the same numbers.
  (The tower's run 895 listed both; I do not know which one its "about half" was: slip in my reading, see Slips.)
- The day's length and the latch's place: days of 3 or 6 beats give 0 at the edges and the sin^2 inside; days of 1, 2, 4, 5 beats give
  1/2 or 0.8536 or 0.1464 at various places (table in `results_E2.json`).
- MAT-097: with W+ only (9 slots) every one of the 8 single-particle states refocuses after three beats (Uf^3 a phase); with W+ and W- both (10 slots)
  none of the 8 does (0 of 8): the tower's "with W+ and W- both the moves overlap and the order-3 step is gone" reproduces. (Two-particle chords: 10 of 28 and 16 of 28, mixed.)

### F. MAT-089 and 090, the hub (computed)

- Run 790 done exhaustively (all 256 starts, not 20000 random): a NOR hub that reads the clock and the memory nodes. For the mutual four (each
  node NOR of the other three) the four one-hot memories are held; reading one node splits them 1 against 3
  (hub stream 000111 for three of them, 000000 for one); for every one of the 15 non-empty subsets of readers the four memories fall into
  at most TWO classes (a subset and its rest; 14 subsets give two classes, all four readers give one). With the two latches: the same one bit.
  (A one-bit output of a NOR cannot separate more than two classes: by hand; here counted.)
- Run 819, generation ring 3 times a hub ring H, a gate acting at a hub spot, one lap, then the mixing angles between the up and down rows
  (as the old code): same-type phase gates give exactly diagonal tables for H = 4, 5, 7 (the laps commute); phase 2 pi g/H gives angles
  (34.68, 34.68, 18.59) at H = 5 with spots 0, 1, (22.24, 22.24, 32.64) with spots 0, 2; at H = 7 (37.6, 37.6, 19.02), (23.51, 23.51, 35.23); at H = 4 (20.1, 20.1, 14.12), (15.0, 15.0, 19.47).
  Swap gates give degenerate laps (no angle defined). Reference values from plain mathematics: tribimaximal 35.26, 45, 0. None of mine is that.
- Run 826 (heat of the merging row, seed 131, 120 starts a row, 600 for the neutrino): vacuum 6.0 bits a tick, charged rows 0.0 own crossing for all nine,
  neutrino 2.54 bits a tick (the tower: 2.5 to 2.7). The count is the entropy of what each gate reads minus the entropy of what it writes, on the hub's cycle.
  Runs 822-824 (mass ladders) and 827, 813-816 not redone.

## Slips

- First A2 used the eighth-turn latch and got 34, not 16: the sizes table of run 1269 for sqiswap uses a quarter-turn latch (latch 6 of 24).
  Redone with the quarter turn; the eighth-turn counts are kept as a variation.
- First order flags in C compared 0.5 with 0.5 by noise (1e-15) and printed an "order"; dropped, since the order is a comparison with
  measured masses anyway.
- My prediction 7 was wrong in part: the flip chance a day at the eighth turn is 0.146, not near half; exactly one half comes at the quarter turn. (Second reader: the share of days spent flipped tends to 1/2 at any nonzero angle, so the tower's 'about half the days' is not contradicted.)
- Prediction 6 (no latch, all eight equal "about 60% sure") held, but for the wrong reason in the sense that it does not depend on the tetrahedron.
- Run 876, 878, 919 not rerun (919 as HSd is in run 1269; 876 and 878 are variants of the tetrahedron: not read).

## Limits

- Floats: the old code's rounding at three decimals; checked at six for the 16 renders only. The counts at other wirings are at three decimals.
- Wirings: only the Hall mixer and the circulant, cube, path, star, K8, two squares and 300 random graphs (seed 1302); the round-6 counts for wirings with
  16 at round 6 are not analysed. Matchings: all 105, one ring, two latches (quarter, eighth) not all angles.
- The 2x2 core of the zigzag is proven; that the nine-slot day IS that core is computed (Fourier fit to 1e-16) not proven.
- Charges, weights, which key is weak, the latch angle are put in. Nothing connects a latch phase to a bit or to ones and zeros.
- 887 is a ratio of sums of squares of the weights put in.

## What it is and is not

It is a count and a check of what the box does when one thing is changed: in the Hall box the sixteen is the four diameter parities (2^4); in a count-keeping mixer any pairing gives 16 only under a reading that keeps the four pair parities, which is built in, and in the
Hall box it survives only some wirings; charge is kept exactly for pairings that respect the weights (15 of 105) and for no other; the weak flip is the one charge keeping move on three
wires once the weights are given; the zigzag's flip share is sin^2 of half the latch phase, a two-path interference, in a day of three beats with the latch in the middle. It is not a derivation of the
weights, the pairing, the latch angle or the particle names, and not a bridge from ones and zeros to the angle.
