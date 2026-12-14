# Run 2437: do meetings move bodies in space, now that the link order gives no drift?

**Searched first.** CRY-NEW-229 (run 2436: under the balanced order every lone root moves along time only; relative
motion in space must come from meetings); CRY-NEW-223, -226, -227 (runs 2430, 2433, 2434: neighbour exchange,
transport, the body-level seesaw, thrown out under 't mod 4', where the space-like drift outran them; kept as
patches). Registry search for kicks at meetings: nothing on the places.

**By hand first.** A place moves by the summed bit of its chronons, and the bit is linear in the root:
g(a) + g(b) = g(a + b). So a meeting inside one place that keeps the place's summed root (fuse: a, b -> a + b;
annihilation: a, -a -> nothing) cannot change how the place moves: no kick. Only a hand-over between two places
changes their sums: if place P hands a root r to place Q at tick t_m, then over the rest of the year
    P moves by x_S - x_r[t_m, Y),   Q by x_S' + x_r[t_m, Y),
x_r[t_m, Y) the path the root r alone would take from t_m to the year's end. Equal and opposite: what P loses, Q gains
(a conservation of the total place, as the total-place law already says). Over a whole year x_r is along time only,
but a part of a year is not: the kick has a part in space.

**Tested.** The three patches re-applied under the balanced order (3-way), each with its own probe; plus the kick
itself, x_r[t, Y) for the crossing roots (the W between p and n, the ring roots between like charges) at every t.

**Predicted.**
1. Kicks: nonzero in space for the W and the ring roots, bounded (the paths of a part of a year), equal and opposite.
2. Seesaw (2434) on the deuteron: rocking every tick while in the block; the two nucleons stay within the block for
   two years (no drift now to outrun it). Whether that is binding or only staying put is read against the control
   (no seesaw), which under the balanced order also stays put in space.
3. Positrons: kicks from the ring root; whether they part is the test of repulsion.
4. Hydrogen and p pbar: no hand-over (difference not a root), unchanged.
The honest risk: with no drift, everything already stays put in space; a rule that holds things is then not
distinguishable from no rule. What would show a force: two bodies started apart in space that come together (or part)
with the rule and not without.

**Results (exact; kicks.py, seesaw_probe.py, trend.py, transport_probe.py; the rules applied from the run 2433 and
2434 patches, the package restored after each; run 2430's exchange no longer applies, set aside).**
- Kicks (x_r[t, Y), all 120 start ticks): the W |kick in space| 0 to 2 (15 at rest, 30 light, 75 space-like link
  vectors); the 20 ring roots between positrons 0 to 4. Bounded, as predicted.
- Seesaw, level 1, 432 deuteron starts (12 directions): merged into one place 144 (72 without), stable for ten
  years; the rest stay near, their mean distance in space swinging with a period of four years (1.73, 1.34, 1.73,
  1.14, ...; largest 2.45); none parts. Without the seesaw nothing moves (72 merged, the rest fixed at 0.87 or 1.41).
- Seesaw, two positrons (360 starts 1.41 apart in space): merged 113 by year 2 (80 without); the rest are kicked to
  1 to 4.24 and freeze there (mean 1.5 to 1.9 over ten years, no trend outward).
- Hydrogen: no seesaw (p - e not a root); unchanged.
- Transport (chronon swap): positrons as the seesaw (a swap between two one-chronon places is the same trade);
  deuteron 65 swaps in 432, 10 pairs kicked 2 to 4 apart and frozen, merges 72 as without; hydrogen 12960 swaps,
  no change in space.

**Predictions.** 1 held (kicks real, bounded, equal and opposite by linearity). 2 held for the seesaw: the deuteron
stays together, now moving (a pair that breathes) and merging twice as often. 3 FAILED: no repulsion of positrons;
more of them merge. 4 held.

**Why.** (i) A meeting inside a place (fuse, annihilate) keeps the place's summed root and cannot kick: g is linear.
Only a hand-over between places moves anything in space. (ii) The hand-over acts only inside a block: once kicked out
of it, bodies have no relative motion and freeze, so every effect is short-range (no long-range force can come from
it). (iii) Places that land on one point merge for good: any kick that brings two bodies onto one point binds them,
like charges included.

**Verdict.** Motion in space does come back, from hand-overs only, as kicks. Neither rule goes into the package
(positrons bind). Leads: the range must come from a carrier in flight (the crossing root sent as a chronon of its own,
taken in elsewhere), and the merge of two places on one point must not bind what nature does not bind.
