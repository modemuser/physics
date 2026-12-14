# Run 2436: the balanced link order made the default

**Searched first.** CRY-NEW-228 (run 2435: over all link orders of period dividing 8, tying tick parity to links
always gives roots faster than light; every other order is one common boost; equal shares the rest frame).

**Done.** `modem.links.DEFAULT = 'forward then mirror'` (0 1 2 3 1 0 3 2); config `link_order` set to it. The plate
(machine.plate, run 2416) keeps its own t mod 4; tests that compare the world with the plate now ask the modem for
the plate's order.

**Predicted.** Tests that encoded the space-like drift change; nothing else.

**What changed (tests, exact).**
- Over a year every root moves c_j = f on every link (f its day sum): along time only; gluons, ring and W (f = 0)
  not at all. Was, over sixty ticks, c_j = (f - 15 sigma (-1)^j)/2 (kept as a check under 't mod 4').
- A QQQ proton: (-3, -3, -3, -3) a year (was (-9, 6, -9, 6) a period). With its electron as two bodies: p at
  (-3, -3, -3, -3) y, e at (3, 3, 3, 3) y: one point of space, parting along time (was (-18, 12, -18, 12) y and
  (18, -12, 18, -12) y).
- Hydrogen as one body: back at the start every year (was every period).
- A chronon and its opposite placed to meet at tick 7: all 240 annihilate once; first meetings 104, 54, 30, 20, 18,
  8, 6 at ticks 7 to 1 (were 106, 52, 32, 20, 12, 10, 8).
- A proton root and an electron root at one point (60 slot pairs): 12 fuse at tick 1, 2 at tick 8, 46 never (was
  12 and 48).
- Blocks held by the bond, level 2: 22 of the 24 other-slot cases part on the links (was 23).
- CPT: run back over a year (was a day; the day and the 8-tick order realign after a year), links mirrored by the
  order itself, 0 <-> 2 and 1 <-> 3 (was 0 <-> 1, 2 <-> 3 over a day): holds on all 240 roots.

**Full suite.** 530 passed, 0 failed, 15 skipped.
