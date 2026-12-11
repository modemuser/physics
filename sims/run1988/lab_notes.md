# Run 1988: one mass through the modem? (inside: the walk's angle; outside: the frame; in the modem: the amount)

Files: `predictions.md` (closed before any computation), `run.py`, `out.txt`, `draft_record.json`. Exact: integers, Fractions, sympy;
digits only where a miss is quoted, for the step's unitarity check (floats) and for the spectra over sign choices. Kinds by the
tick's own labels unless a line says older labels; the frame is `physics.frame` (the turn of four, standard order). The bracket's sign,
Tits' lift, the tables and the sectors are run 1968's code, executed unchanged from its file (read only). Run time 150 s.
No record written, nothing committed, no Lean. 7 Dec.

## Searched first
`registry.py find modem mass angle` (299 hits; relevant CRY-1312 to 1314, CRY-1583/1584, CRY-1509), `registry.py find mixing angle
counts share`, `seen.py mass modem lambda`, `seen.py rapidity counts own time`. By id: CRY-088, 623, 726 (the walk's shell), CRY-1509,
1586, 1652, 1690 (classes, drift and ripple), CRY-1611, 1735, 1736, 1738, 1744 (frames), CRY-1626, 1632, 1704, 1742 (amounts), CRY-1692.
Runs 1933, 1964 (m = pi/4 put in), 1968, 1979, 1983 (code and notes). Not found on file: sin^2 m = Q/30; any comparison of the four-day
counts with the frame; equal amounts on the ten joining roots. `ls sims/run1988`: free.

## Tested
1 m := lambda, sin^2 m = Q/30, by class and kind; the coin with two angles; mass triples by kinds. 2 the body's four-day counts
against T, |s|, m_f, eta on all 240. 3 the modem's identities between m, eta, lambda (squared, so rational). 4 the frame as a point of
the walk's shell (128 assignments; own time per tick). 5 equal amounts v on the ten joining roots, w on the twenty movers: whole
sectors without mirrors, three generations with two mirrors, all relative signs. 6 dependence on the generation.

## Results
STRUCTURE = what the mathematics gives; READING = an identification.

1. INSIDE = MODEM (a READING; self-consistent as far as it goes).
 - sin^2 m = Q/30: (0,30) pi/2 (2 W); (10,20) 2/3 (6 gluons); (14,16) 8/15 (Q, Qbar); (15,15) 1/2, m = pi/4 (40 lepton-doublet roots
   and the 12 X); (16,14) 7/15 (d^c); (18,12) 2/5 (u^c and the 20 movers); (24,6) 1/5 (e^c). The walk: cos w = sqrt(E/30) cos phi_k,
   rest energy m, band [m, pi - m], and the slow-motion inertia tan m = sqrt(Q/E) = e^phi = N^(-1/2) (STRUCTURE once m = lambda:
   the modem's tan lambda = e^phi).
 - (a) m = pi/4 is the lepton DOUBLET's (and the X's, and the joining root's) value; runs 1933/1964 put m = pi/4 in. e^c has 1/5.
 - (b) STRUCTURE: only Q gives a unit coin. alpha + (mean square bit) = 11/10 on the 60 quark doublets; so sin^2 m = 8/15, not 19/30.
 - (c) STRUCTURE: a root and its opposite have equal m (all 240). A coin with two angles is unitary only for m_L = m_R
   (coin^T coin - 1 = sin(m_L - m_R) off the diagonal; the 16 x 16 step misses by 0.24 at the lepton's two classes). Left and right are
   in different classes, so the pair's one m is NOT given by the reading. What the classes give for a pair: down, Q (14,16) with d^c
   (16,14): complementary, omega_a + omega_b = 1, lambda_a + lambda_b = pi/2, N_a N_b = 1 (heights add to nought, as the joining
   root's phi = 0), mean share 1/2 -> pi/4. Lepton (15,15),(24,6): N_a N_b = 4, mean 7/20. Up (14,16),(18,12): N_a N_b = 21/16, mean
   7/15. So 'the pair's m is the joining root's lambda = pi/4' holds through the heights for the down type only.
2. OUTSIDE = THE MAP ON THE FOUR DAYS: FAILS.
 - STRUCTURE: T = P - M + 2(P2 - M2), Q_4 = P + M + P2 + M2 (ticks with bit +1, -1, +2, -2). |f| = Q on one day only on the class
   (24,6) (10 roots: the only days whose bits have one sign); |T| = Q_4 on 4 of 240 roots (e^c, ebar at the tick's places 2, 3: frame
   (6,6,6,6), at rest, m_f^2 = 432). On matter (older labels): |T| = 18, 14, 10, 6, 2 have Q_4 = 48, 56, 57, 57, 58 or 66: neither is
   a function of the other; tanh^2 eta and m_f^2 are not functions of Q_4 (240 and 128).
 - STRUCTURE (CRY-1652 summed over four days): Q_4 = (T^2 - m_f^2)/30 + R_4 - 3 n_2 with (T^2 - m_f^2)/30 = (T^2/4 + |s|^2)/30 the
   drift and R_4 the ripple: on matter the drift is 1/5 to 43/15 ticks of 48 to 66. The frame sees the part of the counts that the
   map throws almost entirely away.
 - tanh eta = 2 sqrt5/(sqrt3 |T|) is irrational on every time-like matter root; u, u_4 are rational: no equality possible.
   Squared: tanh^2 eta = |u| = 1/15 on the 16 roots with |T| = 10 and |f| = 1 or 2 (20/300 = 2/30): a match of numbers on one rung of
   the ladder only (5/27, 5/147, 5/243 are not multiples of 1/30); no mechanism tried. Otherwise only 0 = 0 (8 roots at rest in (15,15)).
3. THE THREE TIED: FAIL. With lambda := m, phi := eta the modem's identities (-cos 2m = tanh eta; tan m = e^eta; N = e^(-2 eta);
   cos = 1/cosh; with 2 eta; with 2 theta; day or four days) hold on no time-like root except the 8 where both sides are 0.
   Misses by kind in out.txt, e.g. e (older, |T| = 18): u = -3/5 or 0, u_4 = -1/5, tanh eta = sqrt15/27 = 0.143.
4. THE SHELL: FAILS. 128 assignments (w = unit x T or (sqrt3/2)T, k_a = unit x q_a, q = (0, 2, 4) permuted and signed, units
   2 pi/30 .. 2 pi/240, m from the day or four days, both branches): none exact on any root; best worst-miss 0.32. With sin w = own
   time per tick (|T|/30, |T|/120, (sqrt3/2)|T|/30, |T|/Q_4, |f|/Q) the needed Phi is not one number (6 to 20 values) and is negative:
   own time per tick lies BELOW the walk's rest energy sin m. With cos w := m_f/E it would need cos phi = 1.11 to 1.41. Shared form
   only: frame 1/cosh eta = m_f/E (one factor); walk cos w = cos m cos phi (two).
5. THE AMOUNT AS AN AMPLITUDE: a definite table only up to SIGNS, and no hierarchy.
 - The ten joining roots are all (15,15), the twenty movers all (18,12): sin: v = 1/sqrt2, w = sqrt(2/5); tan = e^phi: v = 1,
   w = sqrt(2/3). In the three-generation tables only v enters: the ratios are pure numbers.
 - No mirrors, joining roots only, standard sign: up (tan 72, tan 72, tan 36, tan 36, 0) v (mass^2 = 5 +- 2 sqrt5), down = lepton
   the same and sqrt10; rank 4 of 5. Over all 512 relative signs of the ten equal amounts there are exactly TWO spectra: that one
   (192) and (sqrt7, sqrt7, sqrt3, sqrt3, 0) (320). With the movers at w (digits in out.txt): up 4.58, 3.80, 0.79, 0.105, 0 (sin),
   4.40, 3.66, 0.77, 0.18, 0 (tan); down = lepton seven different masses, largest/smallest 85 (sin) or 46 (tan), one zero; the sign
   convention changes these polynomials too.
 - Two mirrors 1~2, 3~4, all ten = v, standard sign: up (3, 1, 0), down = lepton roots of x^3 - 10x^2 + 22x - 4 (2.63, 1.71, 0.45).
   Mirrors 1~4, 2~3: up (sqrt3 + 1, sqrt3 - 1, 0), down = lepton (sqrt5, sqrt3, 0). Over the 512 signs: 10 different spectra each.
   Equal amounts are not kept by a mirror (it fixes 4 joining root vectors and carries 6 to others, 3 with sign -1).
   With v on the joining pair and the two mirror pairs only (CRY-1704's classes): A up (1,1,0), down (1,1,sqrt2); B up (3/2,1/2,0),
   down (sqrt2,3/2,1/2); C up (1,(sqrt3+1)/2,(sqrt3-1)/2), down = lepton (1,1,sqrt(5/2)).
6. GENERATIONS. In the tick's labels the class (so m) is the same at every place for every kind, but the frame is not: e^c has
   |T| = 18 at places 1, 4, 24 (at rest) at 2, 3 and 16 at X. In the older labels T and Q_4 do not depend on the copy, but the day's
   class does (e: (24,6), (15,15), (18,12), (15,15) on copies 1..4: the four days ARE the four copies). So each of the two is blind to
   its own generations and not to the other's.

## Predictions that FAILED
- P5: 'r = s' for the up type without mirrors (guessed without confidence): it is tan 72, tan 36 or sqrt7, sqrt3.
- P2: '|T| = Q_4 never': right on matter (older labels), but it holds on 4 roots of the 240. I also had not expected tanh^2 eta = |u|
  on the |T| = 10 rung.
- P6: I wrote that T does not differ between generations; true for the older copies only; in the tick's labels it does.
All else held (P1 with the down-type closure seen by hand beforehand; P3; P4; P5's class A, B, C numbers and the sign dependence).

## Slips
- First run: sympy's root finder failed on repeated roots; replaced by eigenvalues of the table (mpmath, 40 digits) and by factor.
- run 1968's preamble prints two lines to the screen when executed; not in out.txt.

## Limits
- One order of the tick, one turn of four. The walk's angle per kind is a READING; no derivation that a tick with a bit flips the hand.
- 5: one colour; 'equal amounts' fixes sizes, not signs or phases (only signs tried); movers not tried with mirrors; kept sectors by
  hand as in run 1966/1968. 4: a finite list of assignments, not a proof that none exists.
- No comparison with measured values was made.

## New relative to
CRY-1583/1584 and CRY-1509 (the modem's map and the classes): the map's lambda read as the walk's angle, with the coin's unitarity
and the complementary classes of the down type. CRY-1611, 1735, 1744 (frames): the frame against the four-day counts (the drift
identity; the negative). CRY-1704, 1742, 1626 (amounts free): the spectra at equal amounts and their dependence on signs.
