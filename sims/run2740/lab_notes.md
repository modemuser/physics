# Run 2740: the two sides of the tick, E8's Coxeter element and E9's (bits and waves)

Test-driven physics: the targets first as tests (src/python/physics/tests/modem/test_tick_sides.py), seen red, then the
physics in the package (physics.modem.tick_sides; it reads e8, the tick, the modem's modulation and run 2737's and
run 2729's screens). No scripts here; the tests are the run. Record CRY-NEW-536.

The question (the coordinator's brief, after run 2737): could E8's Coxeter element be the other side of the tick, both
true, the screen already past the modem's bits-to-waves part? The reading to test: c' = s_theta w (eight reflections,
Phi_30, one turn of order 30) is the machine's side, the bits; w = s_0 s_1 ... s_8 (E9's Coxeter element, on E8
(x - 1)(x + 1) Phi_3 Phi_5) is the modem's side, the same thirty ticks as a steady part and carriers of period 2, 3, 5,
the waves; the modem's modulation is the passage from c' to w.

## Searched first

The coordinator's search (`registry.py find` and `seen.py`, this repository and the private tree, with `Coxeter element
tick nine reflections` and `modulation carriers steady bits waves`). Found: CRY-NEW-416 (run 2597,
tests/machine/test_two_coxeter_elements.py): w = s_theta c', w's angles and rings, w the three clocks side by side and
c' their tensor product (conjugate in GL_8(Z) to w_2 (x) w_3 (x) w_5), the Chinese remainder split, and the modem's
Ramanujan projectors reading w on d = 1, 2, 3, 5 and c' on d = 30 alone; CRY-NEW-533 (run 2737, modem.tick_screen):
c''s screen P_1; CRY-NEW-525 (run 2729, modem.layers): the layered screen on w's five-fold plane; CRY-1556, CRY-1829,
CRY-1854 (a root's thirty bits are a steady part and three carriers); CRY-1757 (no steady part above E9); HL-17 and
run 2718 (plate.inverters, the sixty inverters of the tick, CPT on the plate).
New here, relative to those: the carriers of the 30-bit WORD (a Ramanujan filter on the bits, the signal side) equal
the readings of w's eigenspace projections; the words' Fourier spectra on both sides (c''s on E8's exponents, w's on
the carriers) and the demodulation from any eight ticks on both sides; the reading "the modulation is the passage" as a
test; the two screens as single Fourier bins of the two words; the product of the carriers (radio mixing) against the
bits; the affine node's finite part on E9's own lattice; the reversal of both sides by the bipartite involutions.

## Tested, and why (the targets, each a test)

Sources checked at Crossref: Humphreys, Reflection Groups and Coxeter Groups (CUP 1990), doi
10.1017/CBO9780511623646; Kostant 1959, Amer. J. Math. 81, 973, doi 10.2307/2372999; Steinberg 1959, Trans. Amer.
Math. Soc. 91, 493-504, doi 10.1090/S0002-9947-1959-0106428-2. Carter 1972, Compositio Math. 25, 1-59 (no DOI at
Crossref). Ramanujan 1918, Trans. Cambridge Philos. Soc. 22, 259-276 (no DOI).

1. Humphreys sec. 4.2-4.3: the affine Weyl group is translations by the coroot lattice times W; its extra generator
   is s_0 = t(theta-check) s_theta, so s_0's finite part is s_theta; with w = s_theta c' (the tick is E8's Coxeter
   element with E9's node), both of order 30. Tested on the affine space and on E9's own root lattice (the affine
   Cartan matrix, delta = alpha_0 + theta), where E9's Coxeter element keeps delta and has finite part w.
2. Kostant 1959, Steinberg 1959, Humphreys 3.16-3.19: a Coxeter element of E8 has order h = 30, eigenvalues zeta^m for
   the exponents 1, 7, 11, 13, 17, 19, 23, 29, and every orbit on the roots has h elements: 240/30 = 8 orbits.
3. Carter 1972: an element of class A4 + A2 + A1 has characteristic polynomial (x - 1)(x + 1) Phi_3 Phi_5; w's
   eigenspaces have dimensions 1, 1, 2, 4; its orbits on the roots (stated).
4. The modem's modulation of a root's thirty bits g_t = <w^t a, theta> (Ramanujan 1918: c_d(t) the sum of the
   primitive d-th roots to the t; the filter (1/30) sum_s c_d(s) g_(t+s)) equals the reading through theta of the
   modem's projection onto w's eigenspace d (modulation.piece): steady = the still line, d = 2 the -1 line, d = 3
   Phi_3's plane, d = 5 Phi_5's four directions, on all 240 roots, exactly.
5. The bits side: c''s word has Fourier transform on the frequencies k with gcd(k, 30) = 1 only (E8's exponents) and
   period 30 on every root (one orbit, read once a tick); the waves side: w's word sits on 0, 15, 10, 20, 6, 12, 18, 24
   (the carriers) and its period is the root's ring under w; demodulation (waves -> bits -> root) inverts both exactly
   from any eight consecutive ticks.
6. The reading as a target: the modem's modulation carries each root's bits under c' to its waves under w.
7. Mixing (modulation in the radio sense, the product of carriers): the product p_2 p_3 p_5 of a root's three carriers
   is a root's word under c'.
8. The two screens: run 2737's screen point of a root is one Fourier bin (k = 1) of its c' word; run 2729's layered
   screen point is one bin of its w word (k = 6 or 12). Target: s_theta carries c''s screen plane onto w's five-fold
   plane (one is the other's demodulation through E9's node).
9. CPT (Steinberg 1959; Humphreys 3.17-3.19, the bipartite Coxeter element c = A B, A and B involutions): each side is
   carried to its inverse by an involution of the Weyl group, J g J = g^-1; for w that involution is one of the
   plate's sixty inverters (run 2718's reversal).

## Predictions (written before the tests were run; the exploration below came first and is said)

An exploration before the tests (a scratch script, one round) gave: w's rings on the roots 1 x 2, 2 x 3, 6 x 5,
2 x 6, 4 x 10, 6 x 15, 2 x 30 (23 rings; run 2597 had the lengths); the c' word's spectrum the eight primitive
frequencies on all 240 roots; the w words' spectra in eight patterns; and for the 60 roots that light all three
carriers, the product p_2 p_3 p_5 lies in the c' words' span with coefficients of denominator 30 and norm 2/30. So the
predictions for 3, 5 and 7 are not blind.

1. Green: w = s_theta c', s_0 = t(theta) s_theta, finite part s_theta; both orders 30.
2. Green (textbook).
3. Green: dimensions 1, 1, 2, 4; the rings as above.
4. Green: the filter of the word is the projection read through theta (a linear identity: the filter commutes with the
   reading); the d = 6, 10, 15, 30 filters give nought.
5. Green on both sides; demodulation green (rank 8 over any eight ticks: the rows theta^T G g^t, g cyclic on E8 for c',
   for w the modem's statement).
6. EXPECTED FAILURE: the two spectra share no frequency (c' on the units mod 30, w on 0 and the divisor classes 2, 3,
   5), so any map that commutes with the tick (a filter, which the modem's carriers are) takes the bits side to
   nought; the modem's four carriers of a c' word are all nought.
7. EXPECTED FAILURE: the product is (1/30) times the word of a lattice vector of norm 60 (from the exploration's norm
   2/30), never a multiple of a root's word (that would need 2 lambda^2 = 2/30 with lambda rational).
8. Bins: green for both (a one-dimensional complex eigenspace and theta not orthogonal to it); I guess k = 6 for the
   layered plane (zeta_5 itself). s_theta: EXPECTED FAILURE (run 2737: E8's shadow on P_1 has rank 8, on the layered
   plane rank 4; s_theta is in W(E8) and keeps E8, so it cannot carry one plane to the other).
9. Green: J_c' and J_w involutions, J g J = g^-1; J_w among the sixty.

## Results

Red first (the tests written, the module absent): 11 FAIL, 2 xfail (the two marked targets whose bodies fail on the
missing module; the third marked target FAILed in its reason, which reads the module). Then physics.modem.tick_sides;
now 11 ok, 3 expected failures (all 240 roots everywhere; about 4 s).

1. Green. w = s_theta c' (matrices); s_0(x) = x - (<x, theta> - 1) theta = s_theta(x) + theta on the affine space, an
   involution keeping the wall <x, theta> = 1; on E9's root lattice (9 x 9 affine Cartan matrix, det 0, kernel
   delta = alpha_0 + theta) s_0 and E9's Coxeter element keep delta and their finite parts are s_theta and w. Orders
   30 and 30.
2. Green. c': Phi_30, exponents 1, 7, 11, 13, 17, 19, 23, 29, eight rings of 30.
3. Green. w: (x - 1)(x + 1) Phi_3 Phi_5; eigenspaces 1, 1, 2, 4; rings 1 x 2, 2 x 3, 6 x 5, 2 x 6, 4 x 10, 6 x 15,
   2 x 30 (23).
4. Green, exactly in fractions on all 240 roots:
       (1/30) sum_s c_d(s) g_(t+s) = <w^t P_d a, theta>,   d = 1, 2, 3, 5,     sum_d = g_t,
   and the filters of d = 6, 10, 15, 30 give nought. The modem's modulation of the word IS w's eigenspace projection
   read through theta: the waves side is w's spectral decomposition.
5. Green. Bits side: every c' word has period 30 and spectrum exactly {1, 7, 11, 13, 17, 19, 23, 29}, all eight lit
   on every root. Waves side: spectra in {0, 15, 10, 20, 6, 12, 18, 24}, each carrier lit whole or dark, period = ring
   length under w = lcm of the lit carriers = modulation.period; the patterns over 240 roots: all four 60;
   1 + 3 + 5: 90; 1 + 2 + 5: 40; 1 + 2 + 3: 12; 1 + 5: 10; 5 alone: 20; 3 alone: 6; 2 alone: 2. Demodulation: the
   rows theta^T G g^t have rank 8 over each of the 30 windows of eight ticks, for c' and for w; every root comes back
   exactly from windows starting at 0, 7, 22.
   The Chinese remainder theorem: c''s frequencies = {15 + b + c : b in {10, 20}, c in {6, 12, 18, 24}} (the clocks
   multiplied), w's = {0} and their union (side by side); disjoint; with the fourteen of 6, 10, 15 they make 30.
   Every c' word turns sign after fifteen ticks (c'^15 = -1).
6. EXPECTED FAILURE, as predicted: the modem's four carriers of every c' word are nought (tested as a fact), so the
   modulation of the bits side is nought, not the waves side. No map that commutes with the tick can do it (disjoint
   spectra). The passage is s_theta at every tick, w^t = (s_theta c')^t: time-dependent, not a filter.
7. The product p_2 p_3 p_5 lies on the bits side for every root (green): nought on the 180 roots that leave a carrier
   dark; on the 60 that light all three it is (1/30) h(v), v in E8 with |v|^2 = 60. Target "mixing gives a root's
   bits": EXPECTED FAILURE, as predicted (lambda^2 = 1/30 has no rational lambda).
8. Green, and the guess k = 6 held: bin k = 1 of every c' word is lambda pi_1(a) (run 2737's screen point, one
   complex lambda for all 240 roots); bin k = 6 of every w word is run 2729's layered screen point up to one
   similarity, and bin 12 is not (the other plane of the clock of five). The two screens are the two words already
   demodulated at one frequency each: the tick screen at the day's first frequency of the bits side, the layered
   screen at the clock of five's first frequency of the waves side. Target "s_theta carries P_1 onto the layered
   plane": EXPECTED FAILURE, as predicted; principal angles 50.9763 and 84.7739 degrees.
9. Green. The bipartite involutions J (E8's tree) and J_w (E9's tree, s_0 read as s_theta), carried to the tick's
   order by source moves: J^2 = 1, J c' J = c'^-1, J_w w J_w = w^-1, and J_w is one of the plate's sixty inverters
   (run 2718). c'^15 = -1 (every root to its opposite: the half day of the bits side is C), w^15 negates two roots.

What this says of the reading. Both elements are true at once: they are the same three clocks, multiplied (c', the
bits: one turn of thirty, every root a full ring, no steady part) and side by side (w, the waves: a steady part and
three carriers). The modem's modulation is exactly the waves side's spectral decomposition, and it reads nothing of
the bits side; what carries one side to the other is E9's node, once a tick, not a filter. Radio mixing of the waves
goes back to the bits side's frequencies but not to a root's word. The question's "in the screen we are already after the
modem's bits-to-waves part" has an exact form: each screen is one Fourier bin of one side's word.

## Slips

- The first draft of test 1 had a placeholder assertion (`... or True`) and the affine-wall comment named omega_8 for
  alpha_8; both removed before the first run.
- The first version computed the filters and the exact solves through sympy per root (14 s); rewritten with whole-number
  circulants and a cached adjugate per window (about 4 s); nothing in the results changed.

## Limits

- The two screens are compared as planes and point maps (a similarity on all 240 roots), not as model sets with their
  windows.
- The reversal is tested as a group statement and against the plate's sixty; the hop's condition (test_cpt's
  +-c0) is not asked of J_w.
- The tensor-product relation c' ~ w_2 (x) w_3 (x) w_5 is run 2597's (CRY-NEW-416) and not redone; here it is seen on
  the words' frequencies only.
