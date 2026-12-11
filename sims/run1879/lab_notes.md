# Run 1879: the ring of nine at E12 and the phase 2/9

## Searched first
`registry.py find` / `seen.py` for "ring of nine", "two ninths", "clock of nine", "phase 2/9", "family step share" (4 Dec).
Found: no record holds "ring of nine" or "clock of nine" by those words (CRY-1169, CRY-1170 hold the nine as "the arm's long ring, five and four";
sims/run1414 notes "one ring of nine, not three times three" for P6 classes). Records holding the phase 2/9: MAT-112, CRY-694, CRY-709, CRY-843,
CRY-960, CRY-997, CRY-1007; "two ninths" in run1291, run1388 notes. Read in full: notes/two-ninths-dossier.md, spine/lepton-masses.md,
CRY-657, 658, 674, 706, 1106, 1112, 1169, 1170 (CRY-1025 part 4, CRY-868 for the family cycle's link counterpart).

## Already tried for 2/9 (not repeated here)
- Standard angles at speed 1/3, wraps, a 2/9 per tick taken as given (BOT-125, 171, 276, 277).
- Product as a body's own phase (run 1260), as stream spread (Lean), NOR heat peak at 2/3 (BOT-325), E8-shaped NOR nets.
- Dossier section 2: 21 places where 2/9 is exact as a number: the family step's shares 2/3 and 1/3 of <theta,theta> (CRY-708, Lean), the helix's squared
  radius, counts n_a n_b/T^2, rest-frame speed of a third, Coxeter angles k/9 of a turn (A_8, BOT-275: "nothing prefers k=2": turns, not radians).
- Dossier section 3: 37 attempts: E8's own coupling (CRY-648: delta = pi/2), Cartan/Weyl phases (CRY-654), complex time (CRY-657: 2 pi/30 fails),
  proper time as flux (CRY-658: gauge), the helix (CRY-674, CRY-679), areas/holonomies/fluxes (CRY-706: 67 quantities), loops of three rungs (CRY-694: zero),
  boosts (CRY-784), thirds per tick (2/27, fails: CRY-658, 670, 703), 'per family step = per tick' put in (CRY-674 R3).
- Lindemann-Weierstrass no-go (CRY-784): any exact 2/9 is an action (rate x count), not an eigenphase/arctan/log of algebraic data.
- CRY-1106: ring shares of the turn's bit: gluon rings of three at (1/3, 2/3); CRY-1112: no rational reading of a ring of three is balanced (Lean),
  2/9 not a lattice angle; CRY-1169/1170: the ring of nine = five E8 objects + four displaced; H_12 order 18; E13 ten.
- NOT tried before (this run): the ring of nine as a ring on which a phase is accumulated; every-third sublattice; Schur complement of a hop round nine
  onto three generations; the nine-ring operator 1 + (hop + hop^-1)/sqrt2.

## Tested
1. The nine objects eps_1..9 at E12, Gram, H_12 and H_12^2 as a 9-cycle, its cube: the rings of three inside; E8/link makeup; relation to E7's clock of three and
   the family cycle's link counterpart; H_12^6 on E8's roots and on the links.
2. Roots of E12 (E8 part a root or 0, link part a combination of the four null links with coefficients in {-1,0,1}) on rings of nine under H_12^2: the sequences
   g_k = <K^k r, v> for v = theta, gamma, alpha_4, n_j, N, the fixed vector of H_12, differences of links; shares (alpha, omega) = (empty, carrying).
3. A phase from the nine: effective 3x3 circulant on generations at every third object of a nine-ring with hop phase phi (Schur complement, exact numerics);
   arg u against phi; natural phi; hop carrying the bits; the 'count as an angle' rule made exact on the ring.
4. The balance: 1 + (e^{ic} T + e^{-ic} T^{-1})/sqrt2 on nine: eigenvalues, triples, Q.
5. E13's ring of ten and E10's ring of seven, the same readings.

## Predictions (written before the first run)
Coordinator's: (a) rings of nine include readings with shares (1/3, 2/3); (b) the ninth roots do not give 2/9 radian by any projection;
(c) 'one tick's advance alpha omega at (1/3, 2/3)' gives exactly 2/9 per tick, the only route, a rule put in; (d) the operator on nine does not reproduce Koide's three values.
Mine: (e) the three rings of three inside the nine each mix E8 and link objects (none is three E8 objects) and none is E7's triple of places;
(f) the operator on nine gives, for every triple k, k+3, k+6, exactly Koide's form with delta = c + 2 pi j/9, so Q = 2/3 for all three triples
    by the identity, and (d) will miss in its second half: the form is reproduced, only the value of delta is not supplied;
(g) the effective hop phase on the every-third sublattice is 3 phi at leading order (three hops), so delta = 2/9 needs phi = 2/27 = (alpha omega)/3, not a ninth-root angle;
(h) with the rule 'alpha omega per tick', a family step on the nine spans three ticks: delta = 2/3 per step (flux 2 per turn of nine), outside the positivity window:
    the nine gives 2/3, not 2/9, unless a family step is one tick;
(i) no natural phi from {2 pi/9, pi/9, 2 pi/30, pi/30} gives an effective phase near 2/9.

## Results (run.py, out.txt, results.json; exact integers for the lattice, numpy for spectra)
1. The nine at E12: Gram of eps_1..9 is delta_ab - 1/9; H_12 (order 18) acts on the nine as the shift eps_a -> eps_(a-1) (a 9-cycle), H_12^2 as the 9-cycle
   eps_1, eps_8, eps_6, eps_4, eps_2, eps_9, eps_7, eps_5, eps_3 (order 9 on all of E12). eps_(5+k) = (eps_5 - theta) - n_k exactly; the four links have Gram
   <n_j,n_k> = -1 (j != k), 0 (j = k), N = sum n_j of norm -12, all orthogonal to E8. The rings of three (orbits of H_12^6) are the residue classes of the index a mod 3:
   {1,4,7} = E8,E8,link; {8,2,5} = link,E8,E8; {6,9,3} = link,link,E8: each mixes E8 and link objects, none is three E8 objects (prediction e holds).
   H_12^6 acts on the nine as a +3 shift in index (inside each residue class) and keeps 40 of E8's 240 roots in E8 (H_12^2: 72); on the links it is NOT a permutation of the n_j
   (n_1 goes to an E8 part plus (1,1,1,1) of the links): it is not the 3-cycle of links of CRY-1025 part 4 / CRY-868; that counterpart was not found as a power of H_12.
   E7's clock of three (g W_7^4 g^-1, g the conjugator g W g^-1 = H_8) acts on the five arm objects as the 3-cycle (eps_1 eps_3 eps_2), fixing eps_4, eps_5; the family cycle F = s_7 s_8
   acts as the 3-cycle on eps_3, eps_4, eps_5. Both triples are three CONSECUTIVE eps, hence one in each ring of three: a transversal of the nine's rings, not a ring.
   So 'three generations = a ring of three in the nine' is not E7's triple of places and not the family cycle's triple; the places are the consecutive objects of E8's arm.
2. Roots of E12 (E8 part a root or 0, link coefficients in {-1,0,1}; 4116 candidates, 2770 rings of nine, 6 of three, 2 fixed): shares (alpha, omega) = (empty, carrying)
   occurring, all closing vectors together: (0,1), (1/9,8/9), (2/9,7/9), (1/3,2/3), (4/9,5/9), (5/9,4/9), (2/3,1/3), (7/9,2/9), (8/9,1/9), (1,0). Shares (1/3,2/3) occur
   for every closing vector tried except the fixed vector (theta 64, gamma 242, alpha_4 1012, n_1 30, n_2 16, N 12, n_1-n_2 818); (2/3,1/3) for theta 2, gamma 44, alpha_4 154, n_j 12, n_1-n_2 202.
   alpha omega = 2/9 occurs ONLY at (1/3,2/3) and (2/3,1/3) (652 + 3058 ring readings); the other products are 8/81, 14/81, 20/81 (and 0). Along n_1 a ring has pairings such as
   (0,0,-1,1,1,0,-1,-1,1): three empty, six bits, signed sum 0 (the pattern of CRY-1106, now on a ring of nine). Of the eight orbits of the 72 roots eps_a - eps_b, four give (1/3,2/3)
   along gamma and four along n_1; theta gives (2/3,1/3) twice, (2/9,7/9) twice. The fixed vector of H_12 pairs to zero with almost every root (it is orthogonal: norm -18 time-like). On the rings of three
   (K^3 orbits, 8310): shares (1/3,2/3) 19194, (2/3,1/3) 8528, (0,1) 62146, (1,0) 1542.
3. The Schur complement of a nine-ring hop (uniform phase phi per step, t = 1) onto sites {0,3,6}: H_eff is exactly circulant and arg b = 3 phi EXACTLY (to 1e-15), at every E outside the
   band (E inside the band: pi + 3 phi, the sign of the amplitude); |b| does not depend on phi. Reason (by hand): the six eliminated sites form three separate segments {1,2}, {4,5}, {7,8},
   each joining two neighbouring generations by ONE path of three hops. So no pole structure and no winding paths. delta_eff = 2/9 needs phi = 2/27 = alpha omega/3 exactly. Natural phi (put in each time):
   2 pi/9 -> delta = 2 pi/3 = 0 mod 2 pi/3 (degenerate pair, ratios 1, 67.9); pi/9 (= 2 pi/18) -> pi/3 (degenerate pair); 2 pi/30 -> 0.628 (ratios 15.5, 3.5); pi/30 (the tick of CRY-850) -> 0.314, outside the
   positivity window (ratios 192, 11.0); only 2/27 gives 206.770 and 16.818. When the hop carries the tick's bit as a phase phi0 per bit-carrying tick: unsigned bits at shares (1/3,2/3) give a flux
   6 phi0 round the nine, delta = 2 phi0 per family step (2/9 at phi0 = 1/9); all nine ticks carrying: delta = 3 phi0; the signed (1,0,-1) pattern (g = +-1 as on n_1) gives flux exactly 0.
   The rule alpha omega per tick (BOT-126) at (1/3,2/3): 2/9 per tick, 2/3 per three ticks, 2 per turn of nine ticks. The statement that gives delta = 2/9 per family step is
   'one family step is one tick' (CRY-674's R3): on the nine a family step is three hops, so 'alpha omega per hop' gives 2/3 (sigma = 2.111, -0.313, 1.202; ratios 14.7, 3.1; Q with |sigma| 0.456; outside the window).
   With three hops per tick (each hop a third of a tick, BOT-339's three thirds) the nine is three ticks round and the same rule gives 2/9 per family step: the same put-in, now localised: the nine is
   walked at three hops a tick. Physically: the phase between neighbouring generations is one tick's advance of the observer's angle, equivalently a third of that for each hop of the ring of nine.
4. The balanced operator on nine, 1 + (e^{ic} T + e^{-ic} T^-1)/sqrt2: eigenvalues sigma_k = 1 + sqrt2 cos(2 pi k/9 + c), k = 0..8; c = 2/9: 2.37944, 1.85636, 0.93258, 0.04035, -0.40285, -0.18964, 0.58021, 1.54649, 2.25706.
   The modes k, k+3, k+6 are exactly Koide's form with delta_k = c + 2 pi k/9 (k = 0,1,2): Q = 2/3 for all three triples (signed sum, identity). Triple k = 0,3,6 at c = 2/9 is the lepton triple
   exactly (2.37944, 0.04035, 0.58021; 206.7703, 16.8180). Triples k = 1,4,7 (delta 0.9203) and k = 2,5,8 (delta 1.6185) have a negative sigma, outside the window (ratios 14.7, 1.44 and 24.2, 5.86).
   Three distinct generation momenta (k mod 3 = 0,1,2, e.g. k = 0,1,2) give Q = 0.3735. So the nine contains Koide's form three times and the value of c is still free: the nine supplies
   the balance sqrt2 and the structure (balanced triples) but not 2/9; the ninth roots shift delta by multiples of 2 pi/9 = 0.698, a different number.
5. E13's ring of ten (K = H_13^3): 9767 rings; shares (1/10,9/10) most common, (1/2,1/2) 4124, (3/10,7/10) 9594; no (1/3,2/3) (10 is not divisible by 3); alpha omega 9/100, 4/25, 21/100, 6/25, 1/4: never 2/9.
   E10's ring of seven (K = H_10^6): 486 rings; alpha omega 6/49, 10/49, 12/49, never 2/9. The sublattice of every second object of ten (five places, K^2 rings of five: shares in fifths) gives arg b = 2 phi exactly;
   three generations do not sit evenly in ten or seven. The balanced operator on ten or seven has no triple spaced by 2 pi/3 (Q of three adjacent modes 0.36, 0.44). A ring of nine, 3 | 9, is the only one in E10..E13 on which a ring of three sits evenly and shares (1/3,2/3) occur.

## Predictions scored
- (a) held. (b) held. (c) held in the sense stated (2/9 per tick, only route, put in), refined: on the nine it is 2/9 per family step only if a family step is one tick (three hops a tick).
- (d) partly failed, as I flagged in (f): the nine-operator at c = 2/9 contains the three lepton values exactly (k = 0,3,6), because those modes are 2 pi/3 apart; what it does not supply is c.
- (e) held. (f) held. (g) held, and sharper: exact, not leading order (my reason, segments decouple, was wrong: I predicted loops round the ring would contribute; they do not). (h) held. (i) held.
- Not predicted: the E7 triple and the family cycle's triple are both consecutive eps (transversals of the rings); H_12^6 is not the link 3-cycle; signed-bit pattern gives zero flux.

## Slips
- First run crashed on 480 roots (the reflection orbit of the simple roots already contains the negatives) and on an unsupported `end=` argument: both fixed, nothing else changed.
- The share tables count readings of ring orbits within a restricted root set (E8 part a root or 0, link coefficients in {-1,0,1}), not all roots of E12; counts are not frequencies of anything.

## Limits
- Roots restricted as said; closing vectors are the ones listed (alpha_n = n_1 - n_2 gave the same table: equal vectors up to the tail). A reading is 'empty' iff the pairing is 0; signs and sizes of pairings beyond +-2 ignored for shares.
- The hop on the nine is put in (nearest neighbour, phase per step, t = 1); nothing in the lattice yet supplies a hop, a phase per hop or the amplitude 1/sqrt2 on the nine. H_12 is a Weyl element, so its action on the nine is a shift; the hop phases are not read from E12.
- Which E is the generations' energy is not fixed (outside the band the result is E-independent). The effective model drops the other six objects by a Schur complement: a reading, not a derivation.
- 'Three hops a tick' is read from BOT-339 and CRY-674 (a family step is a tick); not derived; no link between H_12's shift and the tick of E8.
- Not Lean; no hostile read. Not tested: irrational placements of the generations on the nine, rings of nine mixing roots with larger link coefficients, H_12^2 versus the arm Coxeter element alone on non-eps roots.
