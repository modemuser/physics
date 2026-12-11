# Run 1995: class C read leg by leg (7 Dec 2026)

**Question.** Class C (CRY-1704, CRY-1742) builds its mass tables from the joining root alone, so the charged lepton and
the down quark have the same polynomial (x - A^2)(x - B^2)(x - (A^2 + B^2 + v^2/2)) (CRY-1751). CRY-1755: the two can
differ only in how a + b = -h is split into legs. What is the smallest change that lets the operator see v(a) and v(b)
apart, with nothing put in beyond the frames on file, and what does it give? Files: `predictions.md` (closed before
running), `run.py`, `out.txt`, `results.json`, `draft_record.json`. 26 s.

## Searched first
`registry.py find` 'leg weight mass table', 'lepton down split own time' (0 records each); `seen.py` 'weighted bracket
leg frame', 'class C single leg' (0 lines each). Read CRY-1736, 1739, 1742, 1750, 1751, 1755, 1756 and the notes of runs
1987, 1992, 1993; code of runs 1968 and 1979 (the preamble of 1968 is executed from its source). Not on file: any mass
table whose entry reads a single leg. NEW relative to CRY-1751 (relations of the tables as they stand) and CRY-1755 (where
lepton and down differ, no table): the tables with the leg read, their relations for all amounts, the tests.

## 1. Class C as it is (STRUCTURE, exact)
Entry (a, b) = eps(a, b) sgm(h) phi(h), h = -(a + b), then the projection on the mirrors' kept sectors. It reads the ROOT
h (its amount) and the sign of the bracket; it reads no frame at all, neither v(h) nor a leg. Every non-zero entry of the
3 x 4 down-type table reads one or two root pairs (printed in `out.txt`), e.g. frame pairs {1,4}, {2,3}, J = {1,X}:
(1~4) x (1X~4X): e1 + L4X and e4 + L1X, h on 23; (1~4) x 23: e4 + L23, h on 1X; (2~3) x (2X~3X): h on 14; X x 14: h on 23;
X x 23: h on 14.

**The enumeration (38 variants; none chosen by fit).** The smallest change that is not a new amount is to multiply the
entry (a, b) by one number on file read on a leg. Quantities: own time T; m^2 = T^2 - sum f^2; the drift (sum f^2)/30
(CRY-1750); the modem's angle of the leg, sin^2 m = Q/30 (CRY-1750), as sin^2 m, sin m, cos m, tan m: 7 quantities, each on
the left-handed leg, the right-handed leg, the ten (row) or the five-bar (column): 28. Two legs apart: T_L T_R, T_L - T_R
(the split itself, since T_L + T_R = -T_h is fixed), m2_L m2_R, m2_L - m2_R, <v_L, v_R> (E12's form), drift_L drift_R,
sin2m_L sin2m_R, sin2m_L - sin2m_R, sin m_L sin m_R, tan m_L tan m_R: 10. NOT enumerated: an added term (needs a new
amount); other functions of the same quantities (the leg values are in `out.txt`); weights on kept sectors instead of
roots; a colour trace of M M^+ instead of a colour-summed leg.

## 2. For every value of the amounts (STRUCTURE, exact unless [digits])

**The general form [P].** In all 38 x 5 cases the zero pattern of the tables is kept (prediction P2's doubt did not
materialise: where an entry reads two root pairs they come with the same sign, so the factor is the mean of two
weights). A variant is therefore FIVE numbers per kind for the down type and FOUR for the up type:

D = [[0, b x1, v x2/sqrt2, 0], [0, 0, 0, a x3], [b x4, 0, a x5, 0]], with y = a^2, z = b^2, u = v^2/2:

  m1^2 = y x3^2;   m2^2 + m3^2 = z (x1^2 + x4^2) + u x2^2 + y x5^2;   m2^2 m3^2 = z (z x1^2 x4^2 + y x1^2 x5^2 + u x2^2 x4^2)

U = [[a x1, 0, v x2/sqrt2], [0, b x3, 0], [v x4/sqrt2, 0, 0]]:  m1 = b x3;  m2^2 + m3^2 = a^2 x1^2 + v^2 (x2^2 + x4^2)/2;  m2 m3 = v^2 x2 x4/2.

Lepton = down for all amounts iff the five squares agree; lepton = c x down iff the five ratios are all c. Otherwise
three relations tie the six masses (y = m1^2/w3^2; z from w4^4 z^2 - (w4^2 S + y w5^2 (w1^2 - w4^2)) z + P = 0; u from the
sum), with y, z, u >= 0.

**Tick's labels (class C proper; five placements: frame pairs {1,4}, {2,3} with J = 1X, 4X, 2X, 3X; run 1968's pairs
{1,2}, {3,4} with J = 1X).**
- Lepton = down is broken by ALL 38 variants in all 5 placements (0 of 190 equal).
- **The modem's angle does it only by one common factor.** The counts are one class per kind: Q = 6 (e^c), 15 (L),
  16 (Q), 14 (d^c), 12 (u^c), the same for the three colours. So all 14 angle variants give lepton = c x down exactly,
  colour-blind: sin^2 m: c = 15/16 (left), 3/7 (right), 3/8 (ten), 15/14 (five-bar); tan m_L tan m_R: **c = 1/2** (the down
  type's classes are complementary, tan m_Q tan m_dc = 1, CRY-1750; the lepton's give 1 x 1/2); sin2m_L sin2m_R: 45/112;
  sin m_L sin m_R: 0.634. The ratios within a kind stay equal for the two kinds.
- **The frame does it generation by generation.** T, m^2, the drift, <v_L, v_R> and their products depend on the place,
  so the five numbers differ and the lepton is not a multiple of the down quark (0 of 5 placements for each of the 24
  frame variants). Formula for the left-leg own time (CRY-1755 with the colour sum): entry by entry
  T(L on S) = T_mean(Q at k) + 40/3 + g_S - g_k, g = (2, -4, -4, 2, 4) (checked on the printed legs, e.g. L on 23: 4 =
  2/3 + 40/3 - 8 - 2); e.g. J = 1X, T(left): x^2 lepton (324, 16, 144, 256, 16), down (4/9, 4/9, 256/9, 64/9, 64/9).
- **Direction.** For the frame variants the lepton is moved UP against the down quark: lepton/down mass by mass at
  three sets of amounts lies in [1.5, 27] (T left), [1.3, 27] (T right), [1.67, 27] (the split), [3.6, 129] (m^2 left),
  [1.6, 4900] (<v_L, v_R>), ...; only the five-bar weights reach below 1 (T five-bar: 0.41 to 27). Reason: the lepton's
  legs have large own time (e^c: -18, -24, -16; L: 4 to 18) while the colour mean of a quark's legs nearly cancels
  (Q: 2/3, -16/3, 8/3; d^c: -2/3 to -44/3). Measured, the lepton is lighter (tau/b, e/d).
- **The colour sum enters.** Read colour by colour, every frame variant gives a quark a mass that depends on its colour
  ([digits], 24 of 24 variants, all placements; own times by colour e.g. Q at 1: 0, 0, 2). A colourless table needs the
  colour sum of the leg; that is what was used (the weight on the mean frame of the three colours). The angle variants
  need no sum in these labels.
- A mass that is 0 for all amounts: only m2_L - m2_R and <v_L, v_R>, in 2 of 5 placements each (an up-type factor
  vanishes).
- Up type: the form above; alone it has no relation.

**Older labels (raw copies 1..4; the bracket table of the four copies, six amounts on the six joining roots; no mirrors,
so no class C there).** Base [P]: the lepton and down polynomials agree for all six amounts, each colour.
- Own time has no generation term: T(e) = 18, T(e^c) = -14; T(d) = T(d^c) = (-6, 2, 10) by colour, colour mean 2. So
  every T, m^2 and drift variant is ONE number per kind: **lepton = c x down** with
  c = T_e/T_d = (2 + 16)/2 = 9 (left), |2 - 16|/2 = 7 (right), 63 (T_L T_R), 119 and 71 (m^2), 43/3 and 9 (drift),
  129, 8449. The 16 is CRY-1755's colour-free split, 16 + 8 (p1 + p3) colour by colour (weights 2, 10, -6).
- **The split itself kills the down term**: T_L - T_R = 32 for the lepton, (0, 16, -16) by colour for the quark, colour
  sum 0: with the colour-summed split the down table vanishes (also m2_L - m2_R: 96 against 0).
- <v_L, v_R> = (m_L^2 + m_R^2 - m_h^2)/2 is the one frame variant with a generation term: 188, 186 (lepton), -4, -6
  (down, colour sum; 44, 42 for the other two colours) for m_h^2 = 4, 8: lepton/down = 35 to 39, not one factor.
- The counts are NOT one class per kind here (Q of e by copy: 6, 15, 12, 15), so the angle variants are not a common
  factor in these labels (lepton/down 0.45 to 1.2 mass by mass; 0.9 to 4.3 for the difference of the angles).
- The four-copy table is antisymmetric up to signs: masses in two equal pairs, and any three copies have a mass 0 for
  all amounts, for every variant but sin2m_L - sin2m_R (a weight symmetric in the pair, or on rows or columns only,
  keeps det = 0; that one variant found no amounts for d, s, b or lost an amount).
- Colour by colour the down masses differ in every variant.

## 3. The test against the measured masses (a GUIDE, not a result; nothing fitted to pass)
Values from `sims/run1926/pdg/` as run 1987 (errors as the files hold them; quark schemes and scales as the files hold
them, not one scale; no running in the repo). Method: the three amounts from d, s, b (colour-sum weights; exact solve,
36 starts, all solutions), then the predicted e, mu, tau; PASS needs each within 2 and both ratios within the kind
within 1.3 (fixed beforehand).
- **All 38 variants FAIL in all 5 placements (0 of 190).**
- The 14 angle variants: lepton = c x down, so the within-kind ratios are off by 10.5 and 2.68, as CRY-1751 (100 of
  the 190 lines). E.g. tan m_L tan m_R (c = 1/2): e, mu, tau predicted/measured = 4.6, 0.44, 1.18.
- The 24 frame variants: the lepton comes out too heavy, typically by 5 to 200; e.g. T(left), J = 1X: 20.7, 5.3, 14.1.
- Nearest misses (post hoc, 2 of 190 cases, so of no weight): the split T_L - T_R on run 1968's pairs, J = 1X: the two
  ratios within the kind are right to 1.10 and 1.01 while all three lepton masses are 21.5, 23.7, 23.6 times too heavy;
  the drift on the left leg, frame pairs, J = 2X or 3X: ratios 1.30, 1.28, masses 19.2, 14.8, 19.0 times too heavy.
- Tied amounts (u, c, t -> d, s, b): 0 of 190 pass.
- Older labels: every one-number variant fails on the within-kind ratios (10.5, 0.373); m_e/m_d, m_mu/m_s, m_tau/m_b =
  0.109, 1.14, 0.424 are not one factor; the table itself has equal pairs or a zero.

## Predictions: held and failed
- P1 held. P2 held (pattern kept in 190 of 190; the doubt about 1~4 was unfounded).
- P3 held for T, m^2, drift (numbers 18, -14, (10, 2, -6) right); <v_L, v_R>: 188, 186 right, 44, 42 right, -4, -6 right.
- P4 held in part: lepton = down breaks for every variant, but NOT 'not by a common factor': the 14 angle variants are a
  common factor. The guess that no variant passes held.
- P5 held for the frame variants; for the angle variants in the tick's labels no colour sum is needed (not predicted).
- P6 held for the tick's labels and FAILED for the older labels (the counts depend on the copy there).
- P7 held weakly (two variants, two placements, an up-type mass).
- P8 held.
- Not predicted: the colour-summed split is 0 for the down quark in the older labels; tan m_L tan m_R gives exactly 1/2.

## Slips
- First pass stopped at once: `KQ`, `KU` (kept sectors) are defined after the cut of run 1968's preamble; added, rerun.
- The older-label three-copy test printed copies from 0 in the lines where a mass is 0.

## Limits
- A weight multiplies an entry by the quantity itself; another function of it gives other numbers (the form 'five
  numbers per kind' and the per-kind constancy of the angle hold for any function).
- The colour sum is taken on the leg (mean frame, mean share), not as a trace over colours of M M^+.
- Kept sectors, mirrors and J are run 1968's and 1979's choices by hand; 5 of the 60 class-C placements.
- The amounts are solved numerically (all solutions found in 36 starts; not proven complete); flags [digits] at three
  sets of amounts. Not Lean. The comparison is in floats.
- That an entry is multiplied by a frame quantity is itself a READING: nothing on file derives it.

## What is new relative to which record
CRY-1742 / CRY-1704 (class C): the entry-by-entry reading and the five-number form. CRY-1751: lepton = down was an
identity of every bracket table; here every single-leg weight breaks it, the modem's angle by one factor per kind, the
frame generation by generation, and none passes. CRY-1755: its split is put into a table: in the older labels it is one
number per kind (c = 9, 7), and its colour sum is 0 for the down quark; in the tick's labels it is the place term
40/3 + g_S - g_k. CRY-1750: the down type's complementary classes show as tan m_L tan m_R = 1 against 1/2 for the lepton.

## Next (one computation)
The frame moves the lepton up because a quark's colour-summed legs nearly cancel. The one thing not tried that uses no new
number: the colour trace, sum over colours of M_c M_c^+ (each colour weighted by its own leg), instead of the
colour-summed leg; in the older labels this replaces T_d = 2 by the root mean square of (10, 2, -6), sqrt(140/3) = 6.83.
