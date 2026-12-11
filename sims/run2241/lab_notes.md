# Run 2241: can the fourth sixteen escape the Higgs exclusion? (challenge C-01)

## Searched first
`registry.py find`: fourth generation; fourth family; mirror sixteen; vector-like; row of seven.
`seen.py`: fourth generation Higgs (0); vector-like fourth (0); mirror generation (4: night-28 notes, spine.tex,
run 2183); fourth sixteen mass (0). Read the SPINE-INDEX blocks "One generation", "Three and a fourth",
"Generations on a ring", "The fourth and the Z".

Found and used (what this run builds on):
- CRY-809, CRY-1540 (Lean): the turn of three P = s7 s8 cycles copies 1, 2, 3 and fixes copy 4 root by root.
- CRY-838 (Lean): one walker for each chronon pair {e, -e} gives the chiral set M+ = four sixteens; for e1, e2 in M+,
  e1 + e2 is a root only as a (10,6) Higgs-shaped root, on different copies.
- CRY-832, CRY-633: the only 16-bar in the 248 is the set of opposite roots; the opposite root is the walker's
  antiparticle (2 Dec).
- CRY-853 (Lean): neutral Higgs-shaped roots are tau_j + tau_k; up-type of copy j joins copy k through the root on
  {j,k}, down-type through minus the root on the complementary pair.
- CRY-250 (Lean): each member of the fourth's mirror is a sum of one member of each of the three, 60 ways.
- CRY-1153 (Lean): the turn of four C4 keeps every old label on all 240 roots and cycles the four copies.
- CRY-1567, run 1937: the element gN carries reading A's labels onto reading B's on all 240 roots; places 1..4 are
  copies 1..4, place X none; in A, the ten at X and the five-bars on the six pairs inside {1,2,3,4} are matter-type
  too (B calls them SO(10) gauge roots and Higgs-shaped / other triplets).
- CRY-1622, CRY-1627, CRY-1704 (computed, A): one Higgs-type root on {4, X} joins the tens at 1, 2, 3 to five-bars
  and gives the up type a mass only on places 4 and X.
- CRY-1157 (computed): eight SM-singlet roots "pair the 55 with minus 55" (a root sum a + (-b) + c = 0).
- CRY-1576, CRY-1674, CRY-1695: the fourth's neutrino couples to the Z exactly as the three's.
- CRY-229: a fourth must be heavy / hard to see.
New here (nothing on file states it): whether any member of the fourth has a partner of conjugate charges that is
NOT the opposite root; whether a Higgs-shaped amount can be placed so that the fourth is untouched; whether the
tick, the day or the turns treat the fourth's COUPLINGS differently; the two readings side by side on this.

## What is tested and why
C-01: a chiral fourth generation whose masses come from the Higgs is excluded at 5.3 sigma (Eberhardt et al. 2012).
Three exits: (i) vector-like: a partner of conjugate charges inside the 248 that is an independent field;
(ii) not coupled to the Higgs-shaped roots; (iii) not a generation (a rule in the tick, the day, the turns, the
row of seven that sets the fourth's sixteen apart as something other than chiral matter).

Computations (exact integers / Fractions, src/python/physics/ only; reading B = old labels unless said; reading A through gN):
T1. Within the chosen matter (B: M+, 64 roots; A: the 100 matter-type roots of kinds Q, u^c, d^c, L, e^c),
    all pairs whose SM weights (colour pairings, T3, Y) add to zero: candidate SM-invariant masses.
T2. For each root of the fourth, every root of the 240 with the opposite SM weight, sorted by what it is
    (opposite of a matter root; gauge; Higgs-shaped; other).
T3. Every neutral Higgs-shaped root (12; six chronon pairs): which copies' members it joins (e1 + e2 = +-h, e1, e2 in
    M+), up type or down type. Same in A for the ten neutral L-type roots on the ten pairs of places.
T4. The 4x4 mass tables from amounts v_jk on the six pairs: is there any amount that gives copies 1-3 up AND down
    masses and leaves copy 4 with none?
T5. Symmetries: C4 keeps all labels and cycles copies (so a rule built from labels and root sums alone treats
    the fourth as the third); P fixes copy 4; the tick W: do its orbits on M+ mix copy 4 with the three? day sums.
T6. Exit candidates the structure offers, stated with what they need: both hands on the P-fixed labels; the fourth
    as the three together (CRY-250).

## Predictions (written before running)
P1. T1: in B only nu^c pairs (weight zero) pass; no charged pair. In A none at all (A-matter has no singlet).
P2. T2: for Q, u^c, e^c of the fourth (the ten-part) the conjugate-weight roots are only opposites of matter roots
    (B: -copies; plus some SO(10) gauge roots in B, which A calls opposites of the ten at X). For d^c and L (the
    five-bar part) also Higgs-shaped (10,6) roots / other triplets appear. So the ten-part has NO independent
    partner: exit (i) closed for the quarks that matter for gg -> H.
P3. T3: every one of the six neutral Higgs-shaped pairs joins a member of copy 4 (up type if the pair holds 4,
    down type and charged lepton if not); likewise every pair touches all four copies. In A every one of the ten
    neutral L-type roots joins the ten at place 4 (as up or down type).
P4. T4: no amount on the six pairs gives the three both up and down masses while leaving the fourth massless:
    exit (ii) closed.
P5. T5: C4 keeps all labels (re-check of CRY-1153); P fixes copy 4; the tick's orbits on M+ mix copy 4 with the
    three (W does not keep copies); the day sums of the fourth are one end of a ladder, like the others in kind.
P6. Verdict expected: C-01 stands, narrowed to one exit that needs a new rule (a put-in), not found in the
    structure. A forced "no" for exits (i) and (ii).

## Second round (written after run.py's results, before run2.py)
run.py closed exits (i) and (ii) (see Results). Looking for exit (iii), the turn of three's fixed set: it is 72 roots,
SO(10)'s 40 and the fourth copy with its opposites (run.py T5). The roots orthogonal to alpha_7, alpha_8 are E6's
72 roots, so E8 > E6 x SU(3) with the SU(3) on nodes 7, 8 (the family turn's own A2): 248 = (78,1)+(1,8)+(27,3)+(27b,3b).
On file: CRY-403 (computed) and CRY-436 (Lean, Physics/Physics, top-down) have this branching with "copy 4 in (78,1)";
CRY-562 flags that CRY-436's copy 4 is a different copy from CRY-216's fourth (a convention mismatch); CRY-1181,
CRY-1217 (reading A, E7's turn) and CRY-1418 find 81 = 3 x 27 roots with net three generations. NOT on file: the
fourth of CRY-216/CRY-809 (the one P fixes) inside E6's adjoint, used against C-01, with the masses of the extras.

Rule R (a candidate, a put-in if adopted): roots the family turn P fixes are carriers (with SO(10)'s); matter is what
P moves outside its own A2, one walker per chronon pair: the (27,3), 81 roots.
Predictions for run2.py:
Q1. The 72 P-fixed roots are closed (a root system, E6); copies 1-3 (48) lie in one SU(3) class with 30 + 3 more
    roots: (27,3) = (16,3)+(10,3)+(1,3); the 30 are Higgs-shaped / other triplets, the 3 are SM-neutral carriers
    between copy 4 and copies 1-3 (CRY-216's carriers into the fourth).
Q2. The SM chiral index of (27,3) is exactly 3 for Q, u^c, d^c, L, e^c; the six anomaly sums vanish.
Q3. Inside (27,3) the SM-invariant charged pairs are the 10s' (D, Dbar) and (Lh, Lhbar) pairs, and each such pair is
    joined (e1 + e2 + c = 0) by a root c that is SM-neutral, an SO(10) singlet: one of the three (1,3) roots, never a
    Higgs-shaped one. So the extras get Higgs-independent (vector-like) masses: they decouple from gg -> H.
Q4. Every Higgs-shaped root that gives the three generations their masses lies in the (27,3) or its opposite; the
    fourth copy, as E6 carriers, has no Yukawa join (it is not matter).
Q5. In reading A (through gN) R's matter is the places 1, 2, 3 with the cross pairs; the fourth's place and X carry
    the E6 carriers. (Guess; to be printed.)

## Results (run.py -> out.txt, results.json; run2.py -> out2.txt, results2.json; run3.py -> out3.txt, results3.json)
All exact (integers, Fractions, sympy rank), src/python/physics/ only, under a second; reading B unless said; reading A through gN.

Exit (i), vector-like, inside the 248:
- T1 B: inside M+ (one walker per chronon pair) the only pairs whose SM weights cancel are nu^c with nu^c (6 pairs).
  No charged member of any copy has a partner of conjugate charges inside the matter. (P1 held.)
- T1 A: inside A's 100 matter-type roots, no pair at all. (P1 held.)
- T2 B: roots of the 240 with weight exactly opposite to a member of the fourth: for Q (u, d), u^c, e^c only the
  opposites of matter roots (copies -1..-4) and SO(10)'s own gauge roots (3, 3, 3, 1); for d^c and L (e, nu) also the
  (10,6) roots (18 triplets; 6 Higgs-shaped each). For nu^c, 12 room carriers and nu^c of other copies.
- T2 A: every conjugate-weight root of every member of the fourth is the opposite of an A matter root. (P2 held.)
  So the ten-part of the fourth (t', b'_L, t'^c, tau'^c) has no independent partner anywhere in E8 in either reading.
Exit (ii), uncoupled from the Higgs-shaped roots:
- T3 B: each of the six neutral Higgs-shaped chronon pairs joins up type and neutrino on its own pair of copies and
  down type and charged lepton on the complementary pair (CRY-841, CRY-853 reproduced); every one touches all four
  copies. T4: up table M^u_jk = v_jk, down = lepton table M^d_jk = v_(complement of jk), zero diagonal; the amounts
  touching copy 4 are all six. Copy 4 untouched forces every amount to zero. (P3, P4 held.)
- Every root sum e1 + e2 (e1 in copy 4, e2 in M+) that is a root is a (10,6) root: SU(2) doublets (charge 0, +-1) or
  colour triplets (charge +-1/3); none is SM-neutral.
- T3 A: each of the ten Higgs-type roots joins the ten at the fourth's place: as down type when its pair avoids
  that place, as up type when it holds it. (P3 held in A.)
Symmetries (T5): C4 keeps colour, T3, Y on 240 of 240 and cycles the copies (CRY-1153); P fixes copy 4 root by root;
P's fixed roots are 72: copy 4, its opposites, and SO(10)'s 40. The tick keeps M+ on 35 of 64 roots; its orbits mix
copy 4 with the others (one 5-orbit holds only copy-4 roots, one only copy-1 roots); day sums by copy are the ladder
F, F-1, F-2, F-3 (copy 1: -3..6, copy 4: -6..3). Nothing in the tick or the day separates the fourth's couplings.

Exit (iii), second round (run2.py, run3.py):
- Q1: P's fixed roots are exactly those orthogonal to alpha_7, alpha_8, closed under addition: E6's 72 roots =
  SO(10)'s 40 + copy 4 (16) + its opposites (16). The 162 others (besides P's own A2, 6 roots) split 81 + 81
  by the family weight (p7, p8); the class holding copy 1 holds copies 1, 2, 3 (48), 12 Higgs-shaped, 18 triplets
  and 3 room carriers: (27,3) = (16,3) + (10,3) + (1,3). The three singlets are the carriers from copy 4 to copies 1-3
  (opposites of CRY-216's carriers into the fourth). (Q1 held, with that correction of direction.)
- run3: under reflections in the 78 roots of E6 x SU(3)_P the 162 fall into exactly two orbits, (27,3) and its
  opposite: one walker per chronon pair, closed under those reflections, gives (27,3) or (27b,3b): the analogue of
  CRY-838 for this algebra.
- Q2: on (27,3): SM index n(R) - n(Rbar) = 3 for Q, u^c, d^c, L, e^c; all six anomaly sums 0. (Q2 held.)
- Q3: SM-invariant pairs inside (27,3): (d^c, dbar) 54, (L, Lbar) 36, singlets 15; the joined ones are joined only
  by SM-neutral roots inside (27,3) (the three nu^c and the three carriers). Q3b: with amounts on those six, the
  dbar x d^c table (9 x 18) has rank 9 and Lbar x L (6 x 12) rank 6: every extra pairs off, leaving exactly
  9 d^c and 6 L roots chiral = three generations. The three carriers alone, or the three nu^c alone, suffice.
  (Q3 held.)
- Q4: the generation pairs inside (27,3) are joined only through roots of (27,3) itself: the Higgs-shaped and
  triplet roots of the (10,3). Copy-4 roots meet (27,3) only as gauge vertices (copy4 + 27 -> 27).
- Q5 (reading A): P's fixed set is the ten at the fourth's place and at X with opposites, the five-bar on {4, X}
  with opposite, the two movers 4<->X, and the 20 gauge roots; (27,3) is the tens at the three places, five-bars on
  the six cross pairs {j,4}, {j,X}, the OPPOSITES of the five-bars inside {1,2,3}, and the six movers 4, X -> j.
  (Q5 guess failed in part: the dbar, Lbar inside the three were not guessed.)

## Slips
- run2's first version failed on a None in a printed key (fixed, no change to numbers).
- The sorted list of "carrier" marks in Q3 printed out of order against the roots; re-read by hand: the room
  carriers are the '-' ones, the nu^c are 'no'.

## Limits
- Mass tables are incidence tables (which amount joins which pair); the bracket's signs are not used. The no-go of
  exit (ii) needs only incidence. Masses, mixings, sizes: not computed here (CRY-1629, CRY-1751 have signed tables).
- gg -> H counting is textbook (memory): with every mass of the fourth's charged members from doublet amounts, in the
  alignment limit h couples as M/v and each heavy chiral quark adds a full unit to the gg -> h amplitude.
- Rule R is a reading: the forces are the commutant of E8's own family turn (E6) and not of the stack's turn of
  four (SO(10)). It is not forced here. Costs: 32 E6 carriers with the charges of a sixteen (must be heavy);
  three vector-like D quarks and three vector-like lepton doublets (new particles, heavy if the SM-neutral amounts
  are large); the electroweak amount must sit on a (10,3) root, which R makes a matter label (the same double role
  as reading A's "one slot", CRY-1627).
- Not Lean.
