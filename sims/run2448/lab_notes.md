# Run 2448: light, completely: its heading, its reflection, its emission, and Einstein's box

Searched first: CRY-NEW-242 to 244 (reflection as a hand-over, bouncing pairs, the energy-momentum shape as tests),
run 2440 (light on one link), the earlier picture (a single frame is light-like, four frames a body).

Geometry (by hand, checked in the tests): on E12's four null links (form eta = 1 - J) parity is P = J/2 - I,
P(c) = (sum c / 2)(1, 1, 1, 1) - c: an isometry of eta, an involution, it keeps time (1,1,1,1) and negates every
momentum (sum p = 0). Light heading along link j has direction e_j; reflected, P e_j = (1/2)(1,1,1,1) - e_j, null again.

Built (modem.places, modem.links): a place may carry a heading d (a null direction on the links): it is light; each
tick it moves g d (its chronon's bit), not g e_(link of the tick). A reflection reverses a light's heading (P d).
Under the 'reflect' meeting two opposite chronons radiate: they part as two lights, headings e_j and P e_j, j the link of
the tick, back to back; nothing dies, the roots go on.

Predictions:
- L1 a light's move is null over every window (g d summed, d null).
- L2 two lights radiated back to back have zero total momentum; their energies add; the summed brightness (4) is kept
  (the owed annihilation test becomes: nothing lost).
- L3 Einstein's box: light reflected back and forth moves (A/2)(1,1,1,1) over a round trip: pure time, m2 = 12 E^2, E the
  sum of the legs' energies; a box at rest with light bouncing inside: m2 = 12 (E_box + E_light)^2.
- L4 owed: recoil. A reflection flips the light's momentum; the body takes the hand-over h in its root, but its move
  (balanced order) has no momentum over a year: total momentum is not kept tick by tick.

## Done differently from the plan above

The energy is not the linear move (owed in run 2447): it must be C-even (the same for a and -a). The forced C-even
reading of the bit is its square. So each place keeps two moves on the same steps: the charge move c (sum g u, where it
is, who meets whom) and the energy move (sum g^2 u). Under the 'reflect' meeting opposites radiate (world event
'radiate', both live; the places give them headings e_j and P e_j).

## Results (exact; tests/modem/test_light.py, all seven pass)

- E(a) = sum_day g^2 = |P_30 a|^2 + 15 |P_2 a|^2 + 10 |P_3 a|^2 + 6 |P_5 a|^2: each clock weighted by its turns a day
  (30/period). E(a) = E(-a). Values 6, 12, 14, 15, 19, 20, 30. Reading, not shown: the shape of E = h nu, a clock's
  energy its frequency times its brightness.
- Parity P = J/2 - I on the links: an isometry of 1 - J, an involution, time kept, momentum negated.
- A body at rest: energy move E (1,1,1,1) a year, m2 = 12 E^2; the same chronon as a light: 4 E d, null, time part E.
- Every unique elastic reflection (14 888) keeps each chronon's E: a perfect mirror.
- L2 held, E = m c^2: all 126 opposite pairs that meet at tick 1 radiate; the two lights' squared bits are equal at
  every tick, headings add to (1/2)(1,1,1,1), so momentum cancels tick by tick; over the year the two lights move
  2E (1,1,1,1): the energy and the rest mass of the two as bodies, each light null leg by leg.
- L3 failed (prediction wrong): Einstein's box. The body does not take up the light's turned momentum; the hand-over
  changes its root and shuffles its squared bits a little, unrelated to the turn. Of 343 bounced pairs (sample) 25 keep
  the light's unbounced momentum. Owed: a recoil, a body's steps turning by the light's turn.
- Slip and finding: the year's energy move is exact only when no bounce falls inside a day of a changed root: 221 of
  343 exact, 101 short by 2 or 4, 21 over (out of ~120). Energy is sharp over a day, not across an event inside one.
  The lean to loss is a lead (Tom's mirror box loses a bit each turn), not shown: it may be only where in the day the
  bounces fall.
- Slip: I first asserted the body's year energy move stays E_b (1,1,1,1); it does not (above).

Not looked at: whether the positions (the charge move) or the energy move should place a light (a light's position
goes back and forth along its null line with its signed bits); a body's recoil; a light absorbed (fuse) and emitted.
