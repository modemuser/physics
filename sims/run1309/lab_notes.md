# Run 1309: handed matter, the rest of the gray circles (MAT-108 count, MAT-109, MAT-110, MAT-111)

Redo of the tower's sandbox findings, group "the tower: handed matter and composites". Own code, numpy and scipy.

## Searched first

- `registry.py find` Wilson doubling; triple helix colour; singlet entropy colour; pion Goldstone; confinement colourless;
  Bell triangle inequality; sawtooth hidden; Hamming distance. `seen.py` Wilson; Goldstone; SU(2)xSU(2); cube roots; log2 3; trit; confinement.
  Found: MAT-106 to MAT-109 and MAT-119 to MAT-124 (run 1282, Mixed/Particles/HandedSlab, HandedSlabCount, SlabGauge), MAT-121/MAT-132 (the doubler
  question and its sweep), MAT-034 (three chi), MAT-070, BOT-259 (Hamming distance in the holon), BOT-116 (finite start: a mean is a fraction).
  Nothing on a Bell triangle inequality by that name (hostile read: QUA-088 and QUA-091 hold the same family, Bell's sum at most 2 for marks made at each place on their own; MAT-123 already has |theta|/pi against sin^2(theta/2) per neighbour), nothing on Goldstone counts, nothing on the entropy of a colour singlet's cuts.
- Already redone (cite, not redone): MAT-106 by MAT-119/MAT-120 (proven); MAT-107 by MAT-122 (proven, with corrected ranges);
  MAT-108's algebra by MAT-123 (d = mean of difference shares, 0 and 1/2 at the two points, a count of whole bits agrees only at quarter turns),
  and runs 603, 604 in outline by MAT-124 (composing the walk adds closings; 604's mixer not reproduced). NOT redone: whether any LOCAL COUNT
  of ones and zeros has a Wilson-like momentum dependence (MAT-108's mechanism question); MAT-109 (6 - 3 = 3); MAT-110; MAT-111 (nothing was run in the tower).
- Old code read: notes/tower-code/runs/run602.py (the algebra and bound() test, by hand), run082.py (three fermion slots), run096.py (S3 of the sedenions),
  run618.py (clock fuzz with measured H0: pointer only). No code for 603 and 604 (index: medium, not written); their notebook entries
  (a private notebook lines 3484, 3485) are the only text. Placing check: run 595 is the hierarchy hunt (one-loop running with a
  measured coupling), run 618 is the age bound and clock fuzz (a pion-mass hint with measured values); NEITHER computes "pions as ripples of the lock".
  The 6 - 3 = 3 count in MAT-109 is textbook, from no run.

## What the old code computed (plain words)

- 602: a hand-written formula d(k) = (1 - cx cy cz)/2 evaluated at its eight listed points; then bound(m0, W) with W = 2 r d, r = 1. Nothing is counted in the machine.
- 603 (notebook only): eigenvalues of products of Weyl steps on 48^3, closings at quasi-energy 0 and pi. A product of hops, not a count. Negative.
- 604 (notebook only): a conjugated-shift mixer V(k) between hands. A product of hops. Negative.
  So my prediction that 603/604 built the term by hand as a function of momentum is wrong for these two: 602 wrote the term by hand; 603 and 604 tried a local product of hops and found nothing.
- 82: charge as filled slots / 3 and slot-mixing u(3) from three fermion modes. 96: an S3 of automorphisms of the sixteen-component algebra, order-3 elements rotate a plane by 120 degrees.
- 618: Compton wavelength of the clock fuzz with measured H0 and cosmological share: a pointer record only, not rerun.

Put in by the old runs: the body-centred net and its eight hops (NET_NEIGHBOURS), the coefficient r = 1 (WILSON_COEFF), the slab rule, three strands (STRANDS = 3), SU(3) colour, the singlet, the strong force's lock (a vev), measured H0 and shares (618).

## Tested

A (MAT-108). Is there ANY local count of ones and zeros with a Wilson-like dependence on momentum (zero at 0, largest at the doublers, quadratic at small k)?
 A1 four counts for a neighbour pair with phase step theta, averaged over the starts (the phase) and over the eight hops: (i) amplitude share sin^2(theta/2) (reference, MAT-123's d);
   (ii) disagreement of whole bits (square wave, half on); (iii) the same with one third ones; (iv) the heat, in bits, of a NOR fed by the two neighbouring bits (WAL-142: the mark is the gate's heat).
   Values at 0, (pi/2)^3, (pi,0,0), and the exponent a in f ~ |k|^a near 0. Also the cubic net's corners.
 A2 the literal count: bits on the body-centred sites of a periodic box of side 48, 24 phases, 8 neighbours, against the formulas.
 A3 the particle's law near k = 0 with m_eff = m + c f(k) (c set so that f(doubler) = 1/2): E^2 = k^2 + m_eff^2.
 A4 a theorem and a linear programme: a stationary pattern of whole bits has Hamming disagreement obeying D(2a) <= 2 D(a) (by hand: b(x) vs b(x+2a) differ only if one of the two steps differs, and stationarity gives each the share D(a)).
   The share sin^2 breaks it for every theta < pi/2. All 4096 patterns on a ring of 12 and all mixtures of them (a linear programme): can any reach D(a) = sin^2(pi a/12) for a = 1..6? The triangle target |theta|/pi as a control.
B (MAT-109). The count 6 - 3 = 3: the six generators (a left and a right imaginary quaternion unit) act on a quaternion by a x - x b; rank at a unit vev, a general vev, zero. SU(n) x SU(n) for n = 2, 3, 4 as variation.
C (MAT-110). Cube roots; three unit phasors summing to zero by a scan; the reduced entropy of one strand and of two in the antisymmetric singlet; 9 - 1 = 8; whole bits per trit (exact integers); runs 82 and 96 reread.
D (MAT-111). Entropy of every cut of a baryon plus a pair made in a colour singlet; the recoupling overlap with a baryon plus a meson of the other pairing; the number of singlets in 3x3x3x3x3bar (Haar mean).

## Predicted before (saved before the first real run)

Lead's: old 603/604 built the term by hand as a function of momentum (put in); no local gate count gives it; MAT-110 and MAT-111 are readings with exact small counts behind them.
Mine:
- P1 (corrects the lead's): 602 wrote the formula by hand; 603 and 604 are tries at a local product of hops, both negative; no count was in any of them.
- P2: every whole-bit count gives 0 at k = 0 and 1/2 at (pi/2)^3 (all quarter turns), but is LINEAR in |k| at small k (a = 1), not quadratic: |theta|/pi. The heat of a NOR is 0 at k = 0, about 1.19 bits at the doubler (the bits are independent there), and is not a power law at small k (a < 1 locally, theta log(1/theta)). Only the amplitude share has a = 2.
- P3: so a count of whole bits as the Wilson term spoils the particle's own law at small momentum (a deviation that falls linearly in kappa, not as kappa^2), while sin^2 does not.
- P4: the Hamming triangle forbids sin^2 at two distances; the LP will not reach zero (best deviation clearly above 0) and reaches zero for |theta|/pi. This is the Bell/CHSH structure (hidden-phase counts give the triangle wave, the amplitude gives the cosine); a lead, not a claim about Bell on the map.
- P5: 6 - 3 = 3 holds as an orbit dimension (S^3), the same for any nonzero vev; n^2 - 1 for SU(n) x SU(n). The lock itself (a nonzero vev) is put in; nothing in the machine makes it.
- P6: log2 3 for one strand and also for two strands (not 2 log2 3); 8 = 9 - 1; whole bits per trit tends to log2 3 and never equals it; three unit phasors summing to zero are 120 degrees apart (forced by the sum, not by anyone).
- P7: the recoupling overlap is 1/3 (probability 1/9 that both pieces come out colourless), so "every piece comes out colourless" is not what the colour algebra gives by itself; 3 singlets in 3^4 x 3bar.
- P8: runs 82 and 96 reread: charges 0 x1, 1/3 x3, 2/3 x3, 1 x1; dims 9 and 8; the six maps are automorphisms and close as S3.

## Results

All numbers are in results.json (run.py, one round). "By hand" is marked. Nothing here is in Lean.

**A. MAT-108: is there a local count with a Wilson shape?** (computed, with one proof by hand)
- Rereading 602: d = 0, 1/2, 1, 1/2 at 0, (pi/2)^3, (pi,0,0), (-pi/2)^3 (exact); its bound test says the doubler (W = 1) binds for no m0 (m0 = 0.1, 0.5, 0.9, 1.5) and the particle always (agrees with MAT-122/123).
- Counts per neighbour pair, averaged over starts (phase) and the eight hops:

  | count | at 0 | at (pi/2)^3 | at (pi,0,0) | exponent a in f ~ k^a near 0 |
  |---|---|---|---|---|
  | amplitude share sin^2(theta/2) | 0 | 1/2 | 1 | 2.00 |
  | whole bits, half on | 0 | 1/2 | 1 | 1.00 |
  | whole bits, one third on | 0 | 1/2 | 2/3 | 1.00 |
  | heat of a NOR of the two bits (bits) | 0 | 1.1887 | 1 | 0.86 (theta log 1/theta) |

  On the cubic net (six hops) the corners give 1/3, 2/3, 1 for both whole bits and the share: the counts agree wherever every phase step is 0 or pi.
- Predicted and held: every count is 0 at the particle and equal to the share's value at the quarter-turn doubler (whole bits: exactly 1/2; the heat reaches its largest value, 1.19 bits, there: at a quarter turn per hop the two bits of a pair are independent). They differ in between: whole bits are LINEAR at small momentum (a = 1), the share quadratic (a = 2).
- The literal count in a box of side 48 (24 phases, 8 neighbours) equals |theta|/pi to rounding at all eight momenta tried (0.1667 against the share 0.0670 at one step of pi/6; 0.4792 against 0.4685 at a generic one).
- The particle's law: with m_eff = m + c f(k), c set so the doubler's value is 1/2 (an extra put-in for the heat and the duty-1/3 counts), m = 0.1, relative change of E at k = 0.01, 0.02, 0.05, 0.1: share 2.5e-4, 9.6e-4, 5.0e-3, 1.3e-2 (falls as k^2); whole bits 3.2e-2, 6.1e-2, 0.13, 0.17 (a cross term 2 m c |k|, linear); heat 0.13 to 0.49. That the term enters as a mass shift is a toy form put in, not the walk (limit).
- By hand, a theorem (Hamming triangle): in any stationary pattern of whole bits the disagreement D(a) = P(b(x) != b(x+a)) obeys D(2a) <= 2 D(a). The share sin^2 (theta/2) breaks it for every theta < pi/2 (scan: 10000 of 20001 grid points break it, the largest at 1.5707; the |theta|/pi count: none). All 4096 patterns on a ring of 12 and every mixture of them (linear programme): the best reachable is a maximum deviation of 0.0997 from D(a) = sin^2(pi a/12), a = 1..6, and exactly 0 for the triangle target. So the exact Wilson shape is not a disagreement share of two whole bits in any stationary ensemble when it is asked at two distances (counts over three or more bits not covered); this is the textbook Wigner / d'Espagnat form of Bell's inequality (the disagreement share of bits held on one space is a distance; sin^2(theta/2) breaks it); the map has the same family as QUA-088 and QUA-091. Along a pattern the three bits exist at once, so no hidden-variable assumption is needed. Scope (hostile read): it binds disagreement counts of two bits of patterns that are one function of the phase; counts over three or more bits, entropies, and patterns chosen freely per momentum are not covered. Not shown: that the mean over the eight hops alone cannot be reached (the hop mean does not ask for 2a, and 1282 found the hop means agree at some generic momenta, for instance wherever one coordinate is a quarter turn); a lead.
- Failed prediction: mine on 603 and 604 and the lead's: neither built a term by hand; 602 did, and 603 and 604 were negative tries at a local product of hops (no counts anywhere in them).

**B. MAT-109.** (computed, count by hand textbook) The six generators of a left and a right imaginary quaternion unit act on a quaternion by a x - x b. At a unit vev the orbit has dimension 3 (stabiliser 3: a = b), at a general nonzero vev 3, at zero 0 (no lock, no ripples). SU(n) x SU(n) on matrices about the identity: 3, 8, 15 for n = 2, 3, 4 (n^2 - 1). So 6 - 3 = 3 is the dimension of the orbit, a three-sphere. The lock itself (a nonzero vev) is put in; the strong force is not on the map. The cheapest swing as the pion is a reading. Runs 595 and 618 are not about this (595: running of a coupling with a measured input; 618: a clock's fuzz with measured H0, a pion-scale hint): pointer only, not rerun.

**C. MAT-110.** (computed; the first by hand) Cube roots of one sum to 3e-16. Three unit phasors summing to zero: the scan of 12,960,000 pairs on a 0.1 degree grid finds exactly (120, 240) and (240, 120) degrees: the sum forces 120 degrees (an equilateral triangle, by hand). The antisymmetric singlet: reduced entropy of one strand log2 3 = 1.58496 AND of two strands log2 3 (not twice). 3 x 3bar = 9, traceless hermitian dimension 8. Whole bits for n trits: least b with 2^b >= 3^n: 2, 4, 5, 8, 16, 32, 64, 159, 634 for n = 1, 2, 3, 5, 10, 20, 40, 100, 400: bits per trit 2, 2, 1.67, 1.6, 1.6, 1.6, 1.6, 1.59, 1.585; log2 3 is not a fraction (2^a = 3^b has no solution), so it is only a limit of whole counts. Run 82 reread: slots fermion modes, charges 0 x1, 1/3 x3, 2/3 x3, 1 x1, symmetry dimension 9 (8 without the count), commutes with charge. Run 96 reread: the six given maps are automorphisms (to 1e-12), orders 1, 3, 3, 2, 2, 2, closed as S3, the order-3 ones turn a plane by cos = -1/2 (120 degrees); the search with 40 starts, seed 0 finds 5 distinct solutions (the identity, two of order 3, two of order 2; the sixth, a product, is not found by the search, as in the tower).

**D. MAT-111.** (computed) Baryon (strands 0, 1, 2) plus a pair (3, 4) made as a colour singlet. Cuts: one strand of the baryon log2 3; two strands of the baryon log2 3 (not 2 log2 3); the pair alone, or the baryon alone, 0; a baryon strand with the antiquark of the pair 2 log2 3. So the entropy of a cut is one log2 3 for each singlet cluster it splits, not one per strand. Recoupling to the other pairing (baryon of strands 0, 1, 3 with a meson of strand 2 and the antiquark): overlap 1/3, so the chance that both pieces come out colourless is 1/9; the other 8/9 is two coloured pieces (8 x 8). The number of singlets in 3x3x3x3x3bar: 3.002 (Haar mean, 2e5 draws, seed 1; exact 3).
  The claim "pulling makes a new pair and every piece comes out colourless" is therefore not what the colour algebra gives by itself in this model; it is a rule about which end states are allowed. A model of pulling is put in (the pair is made in a singlet, the pieces are by position).

## Slips

- My (and the lead's) prediction on 603 and 604 was wrong (above). I first read 618 as the pion run because the record says so; the code and notebook show it is not (placing checked).
- A LP of 4096 patterns on one ring size (12) only; the claim is for that ring and for every stationary ensemble by the hand proof.

## Limits

- The term entering the walk as a mass shift is a toy; no unitary local walk with a Wilson-like term was built (old 603/604 and MAT-124 found none; I built none). A Wilson-shaped term at amplitude level IS a local operator ((1 - mean of the eight shifts)/2); what is not shown is a unitary walk with a hand-mixing one (604's argument, by hand, not tested).
- Counts for a square wave of one wave vector; other bit patterns (not plane waves) not tried except in the ring LP.
- B, C, D use SU(2), SU(3), the singlet and a vev as put in; STRANDS = 3 is the registered variable; the lock is not on the map.
- No comparison with measurements; run 618's measured-input arithmetic not rerun.

## What it is and is not

It is: the old gray circles' exact counts redone, plus one finding new on the map in this use (no disagreement count of whole bits of a one-phase pattern supplies a Wilson shape; the textbook Hamming triangle against the amplitude's cosine). It is not: a derivation of the Wilson term or of the lock or of colour from gates; no gate was used except the NOR heat count of a stationary pattern; nothing proven in Lean.
