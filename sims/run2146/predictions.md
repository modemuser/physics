# run2146: predictions, written BEFORE run.py was run (7 Dec)

## The coordinator's (verbatim, given to us before the run)
"With the dots-only hop and a sum-keeping meeting, two chronons of the same drift class that meet stay within a few
pixels for ever, because the sum's drift is kept. So 'bound' pairs exist, but only as two streams with equal drift, not
as something that pulls back. No pair with different drifts stays together."

Split for marking:
- C1: equal drift classes that meet stay within a few pixels for ever (sum-keeping rule).
- C2: bound pairs exist only as two streams with equal drift; nothing pulls back.
- C3: no pair with different drifts stays together.

## Mine (by hand, before running)
Setting: state of a pair = (x_a - x_b, a, b, t mod 4). One tick F = (meeting) o (hop). Meeting after the hop, none at
the start (src/python/physics/engine.py's order).

M1 (by hand, exact): the hop is a bijection on states and every rule R1, R2, R3 is an involution acting only at
   x_a = x_b, so F is a bijection of Z^2 x (finite set). Hence every orbit is EITHER exactly periodic (returns to its
   start state) OR never meets again after some tick and separates linearly with a nonzero difference of drift, and the
   same backwards. Nothing else (no slow growth, no capture: a pair cannot go from flying to bound for good).
   In layout (i), where every free root returns after 60 ticks, EVERY pair is periodic under every rule.
M2 (by hand): for a sum-keeping rule the hop is linear in the root, g(a) + g(b) = <W(a + b), theta>, so x_a + x_b moves
   as the free stream of the vector a + b at every tick, meetings or not; likewise T_a + T_b. The centre is free; a
   meeting can only act on the difference x_a - x_b, which hops by <W(a - b), theta>.
M3 (by hand): R1 changes the classes by sigma_a -> sigma_a - g, sigma_b -> sigma_b + g (g = <a, theta>, <theta, u2> = 1),
   so the difference of drifts changes by 2g. So R1 CAN turn a separating pair (classes differing by 2) into two equal
   streams and the reverse, at one tick. Guess (against C2, C3): in layout (ii) there ARE pairs that fly apart without
   meetings and are exactly periodic with them (they return because of the meetings), a few per cent of same-pixel
   starts at most; and pairs with equal classes that R1 sends apart.
M4 (by hand): R2 with product +1 is the exchange a <-> b (reflection in a - b): the same plate history as no meeting.
   With product -1 the roots c orthogonal to a + b with <c, a> = +-1 are 54 (27 up to sign), the 27 other ways to
   split the root a + b into two roots; nothing in the pair singles one out; theta is among them exactly when R1's
   condition holds. So R2 is not one rule; not run as dynamics beyond R1.
M5 (by hand): R3 (a, b) -> (-b, -a) sends the classes to (-sigma_b, -sigma_a): the difference is kept, the sum is
   reversed. So under R3 no pair changes between separating and bounded in layout (ii) (to be checked: positions inside
   the period shift, the classes do not), but the pair's centre turns round.
M6 (guess): bounded pairs with meetings have periods that are multiples of 60, mostly 60 itself, a few meetings a period.
M7 (guess): (d) no attraction on average: the mean later separation with meetings is not smaller than without
   (R1: larger, since it changes drifts; R3: equal within a pixel or so).
M8 (by hand): four E8 roots with ALL products -1 do not exist (Gram 3I - J on four vectors has a negative direction;
   E8's form is positive; three with all products -1 add to nought). CRY-1619's fours are four perpendicular roots, one
   on each link of E12. So (c) is run on: threes with all products -1; fours from the sets of 8 mutually meetable roots;
   fours of perpendicular roots; random fours. Guess: four on ONE pixel never meet under 'exactly two' until hops part
   them; fours stay together only when all four classes are equal; R1 lets a minority of mixed fours come back.
