# Run 1080: several directions beside the dwell flip, by going through the combinations (2026-11-19/20)



The step kept: move, half mass flip, dwell flip (sign = parity of the site), half mass flip. The set gone
through: extra turns at a site, each
- about one of the 15 turns of the body's four numbers (tau, sigma, tau sigma),
- in one of four places in the step: after the move; between the first half mass flip and the dwell; between
  the dwell and the second half; after the second half,
- with one of four signs: the parity of the site, minus it, the same at every site (+ or -).
That is 240 single turns, 28,680 pairs (both orders where two share a place), and triples after that.
Angles 0.2, 0.13, 0.31 so that nothing is equal by accident; mass angle 0.3, dwell 0.25.
Asked of each: (a) both spin states alike at three random momenta up to 1 (to 1e-9); (b) for those, the change
of the ruler by direction at long waves, its three principal values. "Several directions" means three
different principal values (two equal is one direction plus a part alike in all).

Known before: of single turns between the halves only tau_y sigma.b passes (a) with a ruler by direction;
nested halves of it are one direction.
Prediction S1: singles: nothing new (one direction or alike in all).
Prediction S2: pairs: none passes (a) with three different principal values. Reason by hand: the proof needs
the dwell's turn to take each half of the step into its inverse; the turns it can do that to are
tau_y (a + sigma.b) and tau_z (c + sigma.d), and the tau_z ones do not commute with the mass flip.
I am least sure about tau_z sigma.d in mirror order round the dwell, and about a turn before the move paired
with one after the second half.

First pass (scan1080.py as first written) was wrong and is not a result: it called single turns "several
directions" that only move the momentum at which the energy is least (E(+p) differs from E(-p): tau_y sigma_x
whole in one place, tau_z sigma_x unsigned). And with unequal angles it could not hold two equal halves in
mirror order. Mended: the ruler by direction is taken at the momentum of least energy, the shift of that
momentum is reported, and a second turn may have the same angle as the first.
Second pass, also not yet a result: taken at the momentum of least energy the ruler shows the lattice's own
unevenness away from zero momentum (the term s s s of the move), so a turn that only moves that momentum
looks like a ruler by direction. Single turns that do this: tau_y sigma_n whole in one place with the sign of
the parity (least energy unchanged, moved by 0.054 at angle 0.2), tau_z sigma_n unsigned (0.209). A uniform
shift of the momentum is a relabelling; run 1043 met the same for the directions (0,j), (0,k).
Third pass: ask also that E(p) = E(-p) (no shift), then the ruler at zero momentum is clean.
Third pass was wrong too (the lattice's law is not even in p: s s s). Fourth: no slope of E at zero momentum along the three axes.
(The fourth pass's test was not in the file at first, a failed text replacement; the output above it is void.)

## Results of the scan (fourth pass; `scan1080.py`, `out_scan*.txt`, `res_scan*.json`)

- single turns, 240: both spin states alike and no shift of the momentum in 28, all alike in all directions.
- pairs, 72,000: alike in 1,234; ruler by direction in 72, every one of them ONE direction. S1, S2 held.
  Kinds found (angle 0.2, change of E^2 per p^2, along the axis first):
  - tau_y sigma_n, two halves with the sign of the parity (24): (-0.151, 0, 0), rest energy untouched. Known.
  - tau_z sigma_n, equal turns after the move and after the second half, sign of the parity (6):
    (0, -0.138, -0.138), rest energy untouched. NEW: slows the two directions ACROSS the axis.
  - tau_y sigma_n, + in one place and - in another, unsigned (24): (+0.0098, 0, 0): a direction made faster.
  - three more that also change the rest energy.
- triples, 1,476,200 (signs parity or +; five sets of angles): alike in 2,238; several directions in none.
- two good pairs one after the other, 756,900: several directions in none.
So within this set a site reads one direction and no more. "Across an axis" is new but is the same count: with
the part alike in all it is one direction again.

## Step back: which directions should add up

The scan and the hand argument agree: one site, one direction. But the tensor count's own source is of that
kind: grad U times grad U is one direction at each place, and the count is a sum over places. And a body is
never at one site (matter spans two cells; a wave reads many). So let each site keep ONE direction b(x), and
let it differ from site to site. A wave long against the pattern should read the mean of b b^T over the sites,
which can be any tensor. What spoils a naive mean: the reading is of second order in b, so two directions on
one site, or correlated from site to site, give the cross term b1 b2^T too (nested directions are one
direction b1 + b2). The cross term goes if the relative sign of b1 and b2 changes from site to site in a
pattern that is not the parity: b = b1 + eta b2 with eta = +, +, -, - along a line (both parities see both).

Test (`pattern1080.py`): the adopted step with the two half flips of tau_y sigma.b round the dwell, b by site
as above, period four along x, waves in all three directions (a 16 x 16 matrix per momentum).
Prediction Q1: with eta = + everywhere, one direction b1 + b2 (check of the code).
Prediction Q2: with the pattern, at long waves the change of the ruler is the sum of the changes for b1 alone
   and b2 alone, to fourth order in the angles; no cross term.
Prediction Q3: the two spin states alike at long waves; I expect them to differ at short waves, at fourth
   order in the angles.
Prediction Q4: the rest energy untouched.
(First output of pattern1080.py was void: rows and columns of the step were in different orders.)

## Results of the pattern, period four (`pattern1080.py`, `res_pattern.json`)

Q1 held: the same b1 + b2 at every site is one direction with its cross term (code checked; dwell alone gives
the law's 0.290398 and 0.906938).
Q2 FAILED, in an instructive way. With b = b1 + eta b2, eta = + + - - along x (b1 0.2, b2 0.15):
   b1 = x, b2 = y: change of E^2 per p^2 (xx, yy, zz) = (-0.0422, -0.0221, -0.0221), no cross terms;
   b1 = y, b2 = z: (-0.0031, -0.0600, -0.0212), no cross terms.
   The two alone: 0.2 gives -0.0392 along itself, 0.15 gives -0.0222 along itself.
   So the cross term IS gone and b1 reads its own direction; but the part that changes sign from site to site
   has lost its direction: it slows the two directions across the line of the pattern (y and z, by 0.022,
   and x by 0.003) whether b2 is y or z.
Q3 held better than said: both spin states alike to 2e-15 at all momenta tried (to 0.3), not only long waves.
Q4 FAILED: the rest energy changes by -3.5e-3 (it does not for a direction that is the same at every site).
With eta the parity itself the spin states come apart (0.29): the pattern must not be the parity.
Reading: the reading is of second order in b, through in-between states. For a direction that is the same
everywhere those are at the same momentum; for one that changes over four sites they are a quarter of the
way across the zone, and what comes out is set by the line of the pattern. A mean of b b^T can only be
expected when b changes slowly against the lattice (and still fast against the wave).
Next: periods 8, 16, 32, a square wave and a cosine.
Prediction Q5: as the period grows the change of the ruler tends to the mean of b b^T (xx from b1, the b2
   direction from b2, nothing else), and the rest energy shift goes away, like 1/period or faster.
   I am not sure: the in-between states of the same band come close in energy, and that can leave a part
   that does not go away.

## Results for longer periods (`long1080.py`, `res_long.json`)

Q5 held for a smooth pattern and failed for a sharp one.
Cosine, b = b1 + sqrt2 cos(2 pi x / period) b2, b1 = 0.2 x, b2 = 0.15 y; the two alone add to (-0.0392, -0.0222, 0):
   period 8: (-0.0392, -0.0227, -0.0038), rest energy -5.9e-4
   period 16: (-0.0390, -0.0228, -0.0009), -1.4e-4
   period 32: (-0.0389, -0.0229, -0.0002), -3.4e-5
   period 64: (-0.0389, -0.0229, -0.00005), -8.4e-6
   so the parts that do not belong go as 1/period^2, and what stays (7e-4) is of fourth order in the angles
   (the mean of sin^2 of a cosine is not sin^2 of its root mean square). Same with b1 = y, b2 = z, and with
   b2 along the line of the pattern. No cross terms (1e-9). Both spin states alike to 1e-14 at every period.
Square wave (sharp changes of sign every half period): the rest energy shift stays (-3.5e-3 at every period)
   and the slowing along the line of the pattern grows with the period (-0.49 at 64): sharp changes of sign
   scatter the wave. Not a reading.
So: one direction per site, changing smoothly from site to site, is read by a wave that is long against the
changes as the MEAN of b b^T. Next: three directions at once, not along the axes (`three1080.py`).
Prediction Q6: three cosines of different periods carrying three directions at any angles give the sum of the
   three rank-one changes, to the fourth-order remainder (1e-3) and 1/period^2.

## Results for three directions (`three1080.py`, `res_three.json`)

Q6 held. Three cosines (periods P, P/2, P/3 along x) carrying three directions, along the axes and three sets
at random angles: the change of the ruler tends to the sum of the three rank-one changes: largest entry off
the sum 5e-3, 1.5e-3, 7e-4 at periods 24, 48, 96 (the changes themselves are 1e-2 to 4e-2); rest energy shift
-7e-4, -1.6e-4, -4e-5 (1/period^2); both spin states alike to 1e-14.

## Summary

- At one site: one direction, and no more. Gone through: 240 single turns, 72,000 pairs, 1.5 million triples,
  757,000 pairs of pairs, beside the dwell flip. New on the way: tau_z sigma_n after the move and after the
  second half slows the two directions across an axis (the same count as one direction).
- Over several sites: let each site keep its one direction and let the direction change SMOOTHLY from site to
  site. A wave long against the changes reads the mean of b b^T: any ruler by direction (three directions at
  any angles, checked), both spin states alike at every momentum tried, the rest energy untouched up to
  1/period^2. Sharp changes of sign do not do it (they scatter), and a pattern that follows the parity splits
  the spin states.
- This keeps the dwell flip and the adopted step. What it asks for is new and NOT adopted: a direction at
  every site that varies on a scale between the lattice and the body. To discuss with us.
- Not done: patterns along other lines than x and in three dimensions at once; a packet in place of a wave;
  what is written (the amounts, erasing); exactness (none claimed: computed, to a remainder of fourth order
  in the angles and 1/period^2); Lean; what would lay such a pattern down.
- My own faults in this run: four passes of the scan before it judged rightly (shift of the momentum taken for
  a ruler; a test that the lattice's own law fails; a replacement that did not apply), and a first pattern
  code with rows and columns in different orders. All void outputs are named above.
- Failed predictions: Q2, Q4, Q5 for the square wave.

## A direction that spirals round an axis (`spiral1080.py`; 20 Nov)


Earlier (18 Nov, runs 1046, 1047, 1050): the spiral is the hand on every site, the phase; a body's hand winds
from site to site by its momentum, and the phase is the two directions (0,j), (0,k) of the octonion together.
Test of the plainest form: the one direction b at a site turns round an axis n as one goes along a line
(a helix: b = b_along n + b_across (e1 cos + e2 sin)), no changes of sign, the same size at every site.
Prediction H1: the wave reads the mean: the single-direction change at b_along along n, and half the
   single-direction change at b_across on each of the two directions across n.
Prediction H2: because the size of b is the same at every site, no fourth-order remainder: off the mean only
   by 1/period^2.
Prediction H3: both spin states alike, for both senses of the helix.

Results (`res_spiral.json`).
H1 held: a helix across the axis (0.2) is read as a slowing of the two directions across the axis and none
   along it: -0.0227, -0.0204, -0.0199, -0.0198 at periods 8, 16, 32, 64, the mean says -0.0196; with a part
   along the axis that direction is slowed too (-0.0148 at 64; my formula for the mean in the mixed case was
   not the right one, so "off the mean" there is not a result). Both senses of the helix give the same numbers.
H2 not shown: what is left at period 64 is 1.5e-4 and no longer falls as 1/period^2.
H3 FAILED: the two spin states differ, by 2e-3, 4e-4, 1e-4, 3e-5 of energy at periods 8 to 64 (momenta up to
   0.2/period). The cosines along fixed directions had none (1e-15). A direction that turns tells the spin
   states apart a little; one that only swings does not.
Reading for our question, mine: the direction a hand winds along from site to site is the body's momentum,
and p p^T / E is what a body must write into the tensor count (by hand, run 1077): one direction per body, as
a site reads one direction. Not shown: that the winding of a hand IS the b the step reads; what turns a
winding into a turn of the step. And the body should read the count (the sum over places), not its source.
