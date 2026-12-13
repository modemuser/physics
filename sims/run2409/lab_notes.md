# Run 2409: connecting the pixels, first look: does a nucleon's quark triple stay together? (13 Dec 2026)

**Searched first.** `machine.plate` (run 2139, CRY-1812: the hop along the four links; meetings of exactly two on a
pixel: 'reflect' (default, CRY-1579), 'pass' (the bit passes, a + b kept), 'fuse', 'light', all put-ins). Run 2407/2408:
a nucleon's quark triple is colourless at every tick; the loop (machine/loop.py). The neighbour rule of the field
(CRY-NEW-192) is open.

**Tested.** Three quark roots summing to the proton root, on three neighbouring pixels, run a year through the loop
under each meeting rule (none, reflect, pass, fuse). Read once a day: the spread (largest distance between two of the
three on the four links), and the colour of each one.

**Predicted.**
- C1: with no meetings the three drift apart: the spread grows without bound (each root has its own drift).
- C2: at least one meeting rule keeps the spread bounded over a year (confinement from the connection). Which one, I
  do not know.
- C3: the total colour stays nought under every rule (the meetings keep a + b or swap roots).

**Results** (out.txt; test `test_loop.test_meetings_on_one_pixel_do_not_hold_a_nucleon`).
- C1 held: with no meetings the spread on the four links grows 15 steps a day: 60 at a year, 240 at four years, for all
  30 triples tried.
- C2 failed: no meeting rule holds the triple. Under reflect, pass and fuse the meetings of the first ticks move the
  spread by one or two, then the three never share a pixel again and drift as without meetings.
- C3: the total colour stays nought every hour under none, pass and fuse; under reflect it does not, because
  (a, b) -> (-b, -a) turns the sum of the two over, and with it their colour.
**So** meetings on one pixel do not connect pixels: a rule that acts only where two share a pixel cannot hold things
that have moved apart. What is missing is a rule between neighbouring pixels, the hop term of the field step
(CRY-NEW-192), a bracket along a link with a charge-dependent amplitude (CRY-969).
**Limits.** One proton root and its 90 triples (30 tried); three starting pixels; plate resolution only.

## The holon net: pixels connected by their own chronons

**Searched.** `machine.holons` (run 2272, CRY-NEW-56): a holon is a point x of E8's lattice, its 240 chronons the
edges to x + r; shown through the screen's decagon window; rings of the day's five chronons and their opposites.
**Tested (exploring, rule chosen as the obvious one, all three kept).** A chronon crosses its own edge, x -> x + alpha,
and turns, alpha -> W alpha: on bit ticks ('bit'), by the bit's sign ('signed'), or every tick ('every').
**Found** (engine `holons.Net`, test `test_loop.test_on_the_holon_net_the_left_handed_proton_moves_as_one`): of the 90
proton-root triples exactly the 18 Q Q Q (three left-handed quarks, Y = 1/6 each) are back together at the end of every
day, under all three rules; the 66 Q d u and 6 X u u part. Under 'every' a day's move is exactly 30 P_1 alpha, the
steady part, hypercharge: equal hypercharge, equal drift. On the plate the same Q Q Q triples part at 120 link steps a
year. Not predicted (the question was only whether anything holds).
**Reading, not shown:** the left-handed proton is a body on the holon net; the right-handed quarks (d, u, different Y)
are what makes the others part, so holding a u u d made of mixed hands needs the weak carrier or a meeting.
