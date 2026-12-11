# Run 1490: which turns the place's rounds and the body's moves generate, against the tower's storeys (28 Nov 2026)

One round. A count of exact whole-number matrices; no chance, no measurement.

## Searched first
- `registry.py find storey E2 pair quaternions`: MAT-047 (parked: Level 0 U(1) size 1, E1 SU(2) size 3, E2 size 6, a pair of
  unit quaternions), MAT-071 (open: why 1, 3, 6), MAT-046 (storey root counts proven as counts of E8), MAT-100 and MAT-102
  (the tower's own caution: E1's SU(2) sits inside colour, the SU(2) that arrives at E2 is the weak one, both hands only from E5),
  BOT-154/209/212 (storeys as loops of NOR gates), BOT-103, BOD-044, BOT-393 to BOT-396 (rounds as turns), BOT-333 to BOT-338.
- `registry.py find Dirac algebra Clifford` and `seen.py "two SU(2)" hands Lorentz` (no line): BOT-393, WAL-162, WAL-166.
- Already on disk: run 1048 (18 Nov) counted the turns the body's steps make up: move 6, with mass 10, with dwell 15,
  with the phase 16, all seven 28; it noted "the move makes up two SU(2)s, one per handed half". So part B below is a
  redo of run 1048 with the kinds named, not a new finding.
- notes/adoptions-audit-second-read.json: algebras (not turns) of the walk's units: i, j, k, l give 16 (2x2 quaternion
  matrices), with il 32 (4x4 complex), all seven 64; the rounds' L1, L2, L3 are diag(i,-i), diag(j,-j) and the swap.

## Tested
A. The place's rounds as turns (TopDown/Rule/RoundsAsTurns: L_a e_v = (-1)^(v_1+..+v_a) e_(v xor a), the anticommuting class,
   which is put in, BOT-396). Close L_1..L_n under commutators for n = 1..5 (2^n links; n = 4, 5 are not places of the map:
   put in, to see the ladder). Size, rank, roots (size less rank), how many simple pieces.
   The same for the commuting class at n = 3 (J on each factor).
B. The body's own generators as 8x8 real matrices (DwellFlip.mvE at i, j, k; rotE the mass flip; GE the dwell flip;
   times i from the right, the wave's phase): Lie closure and the algebra they span, step by step.
C. Whether the mass flip, used as a relabelling (X -> F X F^-1), exchanges the two threes of the move.
D. Root subsystems: is there an A2 x A1 (the tower's E3) among the roots of A3 (the body's 15), of D4 (all turns of eight
   links), of B2 (the body's 10), of A4 (E4)?

## Predicted before (saved before the first run)
- A: sizes 1, 3, 6, 10, 15 for one to five anticommuting rounds (the turns of n + 1 directions); the tower's storeys are
  1, 3, 6, 11, 24. So the two ladders agree for one, two and three rounds and part at the fourth. Roots 0, 2, 4, 8, 12.
  The 6 is two threes that commute (a pair of SU(2)).
  So on the map: four links (two rounds) carry E1's size, eight links (three rounds) carry E2's.
  THE BRIEF'S CANDIDATE ("a third round is E2 -> E3, roots 4 -> 8") I EXPECT TO FAIL as posed: the third round is
  E1 -> E2 (roots 2 -> 4). A fourth unit gives 8 roots, the count of E3, but of the kind B2 (rank 2, size 10), not
  A2 x A1 (rank 3, size 11).
- A, commuting class: sizes 1, 2, 3, no roots.
- B: 6, 10, 15, 16 as in run 1048; kinds: a pair of SU(2); the turns of five directions (= 2x2 quaternion matrices that
  keep sizes); the turns of four complex amounts with determinant one; the same with the phase. Algebras 8, 16, 32
  (the audit's 16 and 32; 8 for the move alone is my prediction).
- C: yes, exactly.
- D: none in A3, none in D4, none in B2; some in A4.

## Results (all computed; exact whole-number matrices, ranks by sympy; `results.json`, `out.txt`)
A. Anticommuting rounds, n = 1..5 (2, 4, 8, 16, 32 links): sizes 1, 3, 6, 10, 15; ranks 1, 1, 2, 2 (n = 5 not ranked);
   roots 0, 2, 4, 8 (n = 5: 12 by the textbook count of the turns of six directions, not computed). HELD.
   The 6 of three rounds is two threes that commute: P_a = L_a + L_b L_c and Q_a = L_a - L_b L_c, [P_1, P_2] = 4 P_3,
   [Q_1, Q_2] = -4 Q_3, every P with every Q commutes (also in Lean, Tower/StoreyTwoIsThePair). HELD.
   Commuting class: sizes 1, 2, 3, no roots. HELD.
   So the place's rounds give the sizes 1, 3, 6 (MAT-071's three numbers) and then 10, where the tower has 11.
   The brief's candidate "a third round is E2 -> E3 (roots 4 -> 8)" FAILS as posed, as predicted: the third round takes
   roots 2 -> 4. A fourth unit (sixteen links, not a place of the map) gives 8 roots but in one piece of rank 2 (B2,
   size 10), where the tower's E3 is two pieces of rank 3 (A2 x A1, size 11). A match of the count 8 and of nothing else;
   not closed, not a derivation. Tried: this one ladder. Not tried: other sign classes of BOT-396 at four rounds.
B. The body: move 6 (rank 2, two pieces, algebra 8); move and mass 10 (rank 2, one piece, algebra 16); with the dwell
   15 (rank 3, one piece, algebra 32); with the phase 16 (centre 1, algebra 32). HELD (run 1048's 6, 10, 15, 16; the
   audit's 16 and 32; the 8 for the move alone as predicted).
   The move's six are exactly "each chi turned on its own": i on the first chi alone = (move i + move j . move k)/2,
   on the second alone = (move j . move k - move i)/2 (also in Lean).
C. The mass flip carries "q on the first chi" to "q on the second" and back, exactly; the dwell flip does the same;
   the flip is not in the span of the six; the phase commutes with all six. HELD.
D. A2 x A1 (the tower's E3 as a root shape): none among the roots of A3 (the body's 15), none in D4 (all turns of
   eight links), none in B2 (the body's 10); 240 ordered bases in A4, 1920 in D5. HELD.
   By hand (textbook): SU(3) x SU(2) with both acting needs five complex amounts at least (3 + 2); the body has four.

## Failed predictions
None in this run. (Run 1048's own failed prediction, 3 for the move alone, is in its notes.)

## Slips
- I wrote and ran part A's ladder to n = 5 and part D as my own candidates for "what E3 might be on the map" before the
  coordinator passed on our correction (28 Nov): the tower already says what E3 is (colour completed beside the weak
  SU(2); slab = the remaining gluons; memory: the mutual triangle), so candidates of my own are not wanted. The counts
  stand as counts; they are kept in the write-up only as "what the map's own algebra reaches and where it parts from
  the tower", not as a proposal for E3. A second run planned on E3 in the place's E8 coordinates was dropped unrun.
- lie_data ranks only up to n = 4 in part A (the n = 5 commutant was skipped for time): said above.
- A stray `assert ... or True` in run.py checks nothing; the quaternion matrices are checked by the results instead
  (first_alone_from_moves and the flip's exchange would fail with a wrong table).

## Limits
- The anticommuting class of the rounds is put in (BOT-396); nothing here says a place's thirds carry those NOTs.
- Sixteen and thirty-two links are not places of the map.
- Sizes and ranks name a kind of group by textbook; no group is built from gates.
- The "generic element" for the rank uses a fixed seed (7): a choice of settings, not chance in the model.

## What it is and is not
It is: an exact count of which turns the map's own generators make up. The body's move makes two threes, one for each
chi; the mass flip exchanges them and is outside them; the place's signed rounds make 1, 3, 6.
It is not: a tie to the tower's E2. The tower's own text places E2's two SU(2) as the weak one (node 2) and a
"proto-colour" one (node 1), "so it is not the right hand", and puts the two hands at E5 and on an E8 bit (runs 599,
696; MAT-100). The map's two threes are the two chi of a body. Same kind of group, different names; nothing decided.
