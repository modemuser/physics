# Run 2576: the pairing of a family's two hands, fixed on the leptons, applied unchanged to the quarks

Exploring (a guess is a guide and is said to be one). Code: `physics.particles.hand_pairing`, test
`physics/tests/particles/test_hand_pairing.py`.

## Searched first

`registry.py find Koide pairing hands` (0 records), `find Yukawa root sum` (0), `find Koide lepton angle` (0), `find
electron two hands` (0), `find family pairing ring place` (0), `find two hands fused` (0); `find Koide` (96),
`find Yukawa` (52), `find leptoquark` (33); `seen.py Koide hands pairing`, `seen.py Yukawa root sum`. What stands and
is not repeated:

- CRY-NEW-384 (run 2570): u is fixed by the kind of root (Q 1/19, L 1/5, X 1/3, singlets and gauge 0); the leptons'
  delta = 2/9 is X's alpha omega; the doublet's own u (6/25) and the summed-sides mediant (1/7) miss; no holon
  candidate gives a quark triple's delta; the measured triples and the one-loop running to one scale.
- CRY-NEW-387 (run 2575): the sides are quadratic forms; summed sides are free parts, the sides of the summed vector
  are the parts fused; an electron's two hands fused, e_L (charge -1 root of L) + e_R (the root e), sit at |u| = 1/3 on
  the 30 pairs on different ring places and 3/5 on the 20 sharing a place; L + e^c gives 1/5 or 1/9. Open: which
  pairing is a family's own.
- CRY-NEW-42, CRY-NEW-69 (runs 2282, 2313): the lifted day's Dirac block e|L(-1) on the standing doublet; the first
  order entries are 0 whenever the singlet's place is in the doublet's pair.
- CRY-NEW-388 (run 2573): the families' spin 1/2 is the hypercharge chronon f = -6Y on the links.
- CRY-664, CRY-1214 (Lean): three events of two round a triangle give 1 + sqrt2 cos(2 pi k/3 + c), Q = 2/3 for every
  phase. CRY-1171: on the ring of nine the phase between generations is three hops; 2/9 needs one tick a step.
  CRY-1257 (guide, after the fact): shares (1/3, 2/3) give Q = 2/3 and delta = 2/9 if r^2 = omega/(2 alpha) in this
  package's convention (r sqrt2 = sqrt(omega/alpha)) and delta = alpha omega.

New here: (1) a pairing rule taken from the package's own mass table, not chosen by hand; (2) the same rule on the
up and down quarks, written before the quark side was computed; (3) the count and the chance.

## The lepton side (computed during the search, leptons only; no quark pair was computed before the rule below was
## written into these notes and into the test)

For every pair (a, b), a the charge -1 root of L, b a root of e (50 pairs):

| <a, b> | share a ring place | \|u\| of a + b | b - a | count | entry of the lifted day's block e\|L(-1) |
|---|---|---|---|---|---|
| 1 | no | 1/3 | a root: neutral L (the standing doublet H_d) | 30 | +-15 (16 of +15, 14 of -15) |
| 0 | yes | 3/5 | not a root | 20 | 0 |

So the package's own Dirac mass (masses.mass_tables "e|L", the day of the standing corners, feynman: a line a meets a
standing root h with <a, h> = -1 and becomes a + h) joins exactly the 30 pairs whose difference is a standing root,
and every one of them fuses to |u| = 1/3.

## The rule (fixed here, on the leptons, before the quark side)

1. Which pair. A sector's mass pair is (a, b), a the doublet's root of the sector's charge and b the singlet root of
   the package's mass table (e|L(-1), u|Q(2/3), d|Q(-1/3)), whenever the lifted day's Dirac block joins them (a
   non-zero entry): the Yukawa vertex as a root sum, b = a + h with h a standing root. No family convention enters:
   the rule takes every joined pair, whatever the ring places.
2. The angle. The pair is fused into one vector (CRY-NEW-387's whole rule) and read by its sides: u = (E_e - E_o)/
   (E_e + E_o) of a + b, and Koide's delta = alpha omega = (1 - u^2)/4: one tick of the observer's angle (the multiple
   1 of run 2570's three; a hop, 2/27, and the ring of nine, 2/3, miss the leptons). If the joined pairs of a sector
   carry more than one |u|, each value is a candidate and is counted.
3. The amplitude, two laws carried (the leptons cannot tell them apart; both counted):
   A, the triangle: r = 1 for every sector (three events of two round the triangle of families, CRY-664, CRY-1214);
   B, the shares: r^2 = omega/(2 alpha) with the fused pair's shares omega = (1 + |u|)/2, alpha = (1 - |u|)/2.
   On the leptons both give r = 1 (Q = 2/3): B at |u| = 1/3 is (2/3)/(2/3).
4. The scale. The rule fuses two roots on one tick: one relation among three masses at one scale, so the quark side is
   compared first at one scale (the package's one-loop running; above the top the running is flavour-blind, so the
   ratios do not depend on which common scale) and, beside it, at the quoted scales.

Rules tried on the leptons before this one (from runs 2570, 2575 and here): the doublet alone (6/25), the summed
sides (1/7), all L + e pairs (two values: ambiguous), the shared-place pairs (the family's own in the convention C1:
3/5, 4/25), the mass term's L + e^c (1/5 or 1/9), and the hop and ring-of-nine multiples (2/27, 2/3): seven, all miss
2/9. The rule above is the eighth; it is the only one that joins pairs the package's mass table itself joins.

## Predictions for the quark side (written before any quark pair was computed)

Q1. The joined pairs are exactly the pairs with <a, b> = 1 (b - a a standing root) in every sector: up 60 of 225 (same
    colour, different places), down 90 of 450 (same colour, the doublet's place not in the singlet's pair).
Q2. Each quark sector carries ONE |u| on its joined pairs (as the leptons do). Guess: small, in {1/19, 1/9, 1/5},
    so delta between 6/25 and 1/4.
Q3. Against the measured triples at one scale (up delta about 0.061, down about 0.105): a miss by a factor about 4
    (up) and 2.3 (down), thousands of PDG errors and far outside the scheme spread (quoted minus one scale).
Q4. r: law A gives 1, a miss (measured about 1.27 and 1.10); law B gives r below 1 at small |u|, a worse miss.
Q5. The masses the form then gives (ratios to the heaviest): lepton-like, m_2/m_3 near 0.06; measured up m_c/m_t near
    0.005: a miss of an order of magnitude.
Q6. Chance of a delta hit for one fixed prediction within twice the scheme spread: a few per cent a sector.

Order kept: the lepton census above was computed in the search; the rule, the predictions Q1 to Q6 and the lepton
tests (seen red: ImportError, then green) were written before any quark pair was computed. The quark prediction tests
(Q1, Q2) were then added together with a test of a not yet written verdict function (red: AttributeError); Q1 and Q2
themselves passed on their first run.

## Results (computed, `physics.particles.hand_pairing`; every value below is asserted in the test)

### The lepton rule (computed exactly)

The day's Dirac block e|L(-1) is non-zero (entries +-15) on exactly the 30 vertex pairs b = a + h, h a standing
neutral L root (H_d); the 20 pairs sharing a ring place have no root between them and a zero entry. Fused,

$$ \mathrm{sides}(e_L + e_R) = (9, 18),\quad E = 27,\ D = -9,\quad |u| = \tfrac13,\quad
   \delta = \alpha\omega = \frac{1 - u^2}{4} = \frac29,\quad r^2_{\rm triangle} = 1,\quad
   r^2_{\rm shares} = \frac{\omega}{2\alpha} = \frac{2/3}{2\cdot 1/3} = 1 . $$

Against the pole masses: delta = 0.2222246(60), r = 0.999997(7), both within one error of (2/9, 1); the form at
(2/9, 1) gives m_e/m_tau and m_mu/m_tau within a part in ten thousand. Of the eight rules tried on the leptons only
the day's joined pairs give 2/9 (`lepton_rules_tried`).

Why the rule is the structure's own: the pair is not chosen; it is the set of entries the package's own mass table has
(the corner rule of particles.feynman, the standing doublet of particles.masses, the lifted tick's amplitudes). The
corner can join a to b only if b - a is a standing root, <a, b> = 1, and for the leptons that excludes every pair on
one ring place. So the question of run 2575 (which pairing is a family's own) has this answer: in the convention C1
(a family's L and e^c on a shared place) the day's Dirac mass never joins one family's two hands; it joins a left hand
on the pair {a, b} to a right hand on a third place c, and the masses are ring modes over all 30 such pairs
(CRY-NEW-42). Every one of them fuses to |u| = 1/3, so every mode carries delta = 2/9: no convention enters.

### The same rule on the quarks (computed exactly; compared at both scales)

| sector | joined pairs | fused sides | E, D, f | \|u\| | delta = alpha omega | r^2 (triangle; shares) |
|---|---|---|---|---|---|---|
| leptons, e\|L(-1) | 30 of 50 | (9, 18) | 27, -9, 9 | 1/3 | 2/9 = 0.2222 | 1; 1 |
| up, u\|Q(2/3) | 60 of 225 | (21, 26) | 47, -5, -5 | 5/47 | 546/2209 = 0.2472 | 1; 13/21 |
| down, d\|Q(-1/3) | 90 of 450 | (25, 26) | 51, -1, 1 | 1/51 | 650/2601 = 0.2499 | 1; 13/25 |

(f = -6(Y_L + Y_R), the pair's hypercharge chronon; every entry of the three blocks is +-15 where non-zero.)

Against the measured triples (quark_angle, computed from the PDG table, not typed):

| triple | scale | delta measured | rule / measured | off, in scheme spreads | r measured | m_2/m_3 rule (triangle) / measured |
|---|---|---|---|---|---|---|
| (u, c, t) | one scale | 0.06095(15) | 4.06 | +13.7 | 1.27065(29) | 0.0671 / 0.00502 |
| (u, c, t) | quoted | 0.07451(16) | 3.32 | +12.7 | 1.24356(31) | 0.0671 / 0.00738 |
| (-u, c, t) | one scale | 0.06612(15) | 3.74 | +12.5 | 1.28221(29) | |
| (d, s, b) | one scale | 0.10481(58) | 2.38 | +30.3 | 1.10409(89) | 0.0679 / 0.0205 |
| (d, s, b) | quoted | 0.10959(61) | 2.28 | +29.3 | 1.09341(91) | 0.0679 / 0.0222 |
| (-d, s, b) | one scale | 0.15923(58) | 1.57 | +13.1 | 1.21797(96) | |

The lightest to the heaviest: rule 3.9e-5 (up), 2.5e-5 (down) against 9.0e-6 (m_u/m_t) and 1.0e-3 (m_d/m_b) at one
scale. Law B's amplitudes r = 0.787 (up), 0.721 (down) miss further (1666 and 431 errors at one scale against law A's
932 and 117).

Which scale: the rule fuses two roots on one tick, one relation among three masses at one scale; above the top the
package's one-loop running is flavour-blind, so the one-scale ratios do not depend on which common scale. The miss is
far larger than the scheme spread at both scales, so the choice does not decide anything here.

### Is there a factor the structure fixes that changes the angle? (computed after the quark side; guides, counted)

- The chronon: on every joined pair of all three sectors the fused pair's momentum is minus its hypercharge chronon,
  D(a + b) = -f(a + b), so |u| = |f|/E: 9/27, 5/47, 1/51. The chronon is the numerator of the angle; it fixes u and
  is no free factor to change it.
- Colour, the three colours' pairs summed on the same places: |u| = 15/61 (up), 3/73 (down); a pair fused with one
  gluon: 5/27, 5/67, 5/107 (up), 1/31, 1/71, 1/111 (down). Every delta stays above 2/9.
- The bound: over every non-zero sum of two roots (28 800) the largest |u| is 3/5, so delta = alpha omega of any fused
  pair is at least 4/25 = 0.16. The all-positive quark triples need |u| = sqrt(1 - 4 delta) = 0.84 to 0.87 (up) and
  0.75 to 0.76 (down): no pairing of two hands under delta = alpha omega reaches them, whatever the rule picks.
- One hop instead of one tick for the quarks (delta = alpha omega/3; a colour factor of one hop a colour, which the
  structure does not fix): 0.0824 (up), 0.0833 (down). Up: inside the scheme spread at the quoted scales (0.58 and 0.12
  spreads, both branches), 1.6 and 1.1 spreads off at one scale; down: 4.5 to 11.9 spreads off. This is run 2570's
  old 2/27 lead (CRY-1112) with the up pair's 5/47 in place of 1/3, and it falls at the rule's scale as that did.
- Beside the count, not counted: 4/25 (the floor, |u| = 3/5) lies between the (-d, s, b) triple's 0.1662 (quoted)
  and 0.1592 (one scale); no Q + d pair sits at 3/5 (the down census: 1/51, 1/31, 1/39, 1/19), so no rule gives it.

## The count and the chance

- On the leptons, before the quarks: 8 pairing rules (7 from runs 2570, 2575 and the census, all missing 2/9; the
  day's joined pairs, the one hit), and 2 amplitude laws (both r = 1, not told apart by the leptons).
- Carried unchanged to the quarks: 1 delta rule and 2 amplitude laws; 8 delta entries (2 sectors x 2 branches x 2
  scales) and 16 r entries. Hit = within the larger of 2 PDG errors and the scheme spread. Hits: 0 of 8 for delta,
  0 of 16 for r. Hits chance gives: 0.15 (delta), 0.39 (r, both laws). The misses are factors of 2.4 to 4.1 in delta,
  13 to 30 scheme spreads.
- After the quarks (guides): colour sum (2 values), one gluon (6 values), all above 2/9, no hit; the hop variant, 8
  entries, 2 hits (the two up branches at the quoted scales, where the window is the scheme spread itself), 0 at one
  scale; chance summed over its 8 entries 0.15.

## Predictions against results

Q1. Held exactly: up 60 of 225, down 90 of 450, the joined pairs are the vertex pairs (and the entries are +-15 in all
    three sectors, not predicted).
Q2. One |u| a sector: held. The guessed values failed: 5/47 and 1/51, not in {1/19, 1/9, 1/5}.
Q3. Held: factors 4.06 (up) and 2.38 (down) at one scale, against the predicted 4 and 2.3.
Q4. Held: law A r = 1, law B r = 0.787 and 0.721, both misses, B worse.
Q5. Held in part: m_2/m_3 = 0.067 against 0.005 (up, 13 times) as predicted; for the down triple 3.3 times, and its
    lightest is 40 times too light (not predicted).
Q6. Held: 0.9 to 2.8 per cent a delta entry.

## What the values say

- The leptons' 2/9 is the structure's own: the package's Dirac mass joins exactly the pairs whose fused vector sits at
  X's |u| = 1/3, and the pair's sides are (9, 18) = 9 (1, 2): the shares a third and two thirds, alpha omega = 2/9.
  X's own sides (10, 5) have the same ratio; the fused pair's momentum is its hypercharge chronon.
- The same rule gives the quarks nearly balanced pairs (5/47, 1/51), delta near a quarter, and misses both quark
  triples by factors 2.4 and 4.1. The structure's colour factors (three colours summed, a gluon fused) keep delta near
  a quarter; the chronon is the numerator already. And no pairing of two roots at all can give the quarks' small
  angles under delta = alpha omega (the floor 4/25 from the largest |u| of a root sum, 3/5).
- So for the quarks either Koide's angle is not one tick of the fused pair's alpha omega, or the quark masses at hand
  (MS-bar, one-loop running) are not the masses the form speaks of. The hop variant brings the up triple to the quoted
  scales and loses it at one scale, the pattern of run 2570's 2/27.

## Slips

- The red test of the quark verdict first asserted a key "fixed before the quarks", a flag with no content; replaced
  by the tests of the verdict's values.
- Q2 guessed the quark |u| among the roots' own values; the fused pairs are not roots and have their own energies.
- The lepton ratio test was written at a part in ten thousand before computing; it holds (the delta of the pole
  masses is 2.4e-6 above 2/9, which moves m_e by about 1e-4 relative).

## Limits

- One amplitude law cannot be told from the other on the leptons; the quarks reject both.
- Quark masses: the package's PDG table, one-loop running with the package's alpha_s at the Z mass (run 2570's choice
  of anchor); two-loop running and thresholds would move the one-scale numbers, by far less than the misses.
- Lepton masses are pole masses; their running is not in the package (it moves the ratios by far less than the
  lepton errors matter here).
- The colour factors tried are two (summed colours, one gluon) and the hop multiple; colour in the form of the triangle
  (three colours as three events of two) is not tried.

## Tests

`PYTHONPATH=. python -m physics.tests.particles.test_hand_pairing`: 14 ok (6 s). test_numbers: ok (no bare number in
the new module). test_config: ok. test_sides: fails on the three reads of `physics.particles.hand_pairing`
(composites, masses, quark_angle) until it is registered.

## For the coordinator

- Register `"physics.particles.hand_pairing": "application"` in `physics/sides.py` (it reads particles.composites,
  particles.masses and particles.quark_angle).
- No put-in: no config Setting is read or needed. ENTRY_TOL is a numerics tolerance; the window (2 errors or the
  scheme spread) is the comparison's, as in run 2570.
