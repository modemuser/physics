# Run 2429: the bus, steps 2 and 3: the world keeps no places; the modem reads places; headers do not cross

**Searched first.** CRY-NEW-221 (run 2428: places are the modem's, a QQQ proton one place, hydrogen as one body at
rest, nothing leaves a place); CRY-NEW-219 (a QQQ proton parted when each quark kept its own place); CRY-NEW-213.

**Changed.** machine/world.py keeps no places (no c, no starting place, no meetings of its own): it ticks roots, logs
bits (TickFrame) and answers meetings handed in (MeetFrame -> EventFrame). modem/places.py keeps each place's path and
says where any chronon was at any tick (a merged place stays where it merged, an ended chronon where it ended);
modem/modem.py reads places for the screen and sends bodies through them; universe.py ticks through the places.
The tests on the world, the universe, conservation and the edge cases were moved onto places.

**Predicted.** Meetings of two lone chronons unchanged; bodies hold; nothing leaves a place.

**Results (exact; full suite 527 passed, 0 failed, 15 skipped).**
- Unchanged: CPT on all 240 roots; a root and its opposite aimed to meet at tick 7 (106, 52, 32, 20, 12, 10, 8 at
  ticks 7 to 1); e+ e- annihilate at tick 1 in slots 3, 6, 8, 9; p and e roots fuse at tick 1 in 12 of 60; all
  240 roots apart track the plate; a chronon's place over sixty ticks c_j = (f - 15 sigma (-1)^j)/2; running back exact.
- Changed: a QQQ proton and its electron sent as two bodies: the proton holds at (-18, 12, -18, 12) y, the electron
  leaves to (18, -12, 18, -12) y (before: the quarks parted too). A proton triple and an antiproton triple sent to one
  place: none of 8100 meets in a year (before: 381 lost a pair); each moves as its whole root and they part at once.
- A random dense gas (400 roots on 5^4 points) clumps at tick 1 into places of up to nine and then hardly meets (no
  annihilation in a year, 3 fusions); the gas tests now use pairs aimed to meet (200 pairs: 200 annihilations; with
  'fuse' 101 annihilations, 99 fusions). The total place law holds summed over every place ever made.
- Headers do not cross (new test): a QQQ proton, all 90 triples of the proton root and the proton root sent as one
  chronon leave the same track, tick by tick, for a year.

**Slips.** None in the physics; one in the code: the fuse partner of a root was drawn from an empty list (some roots
have none), fixed.

**Limits.** Nothing leaves a place: clumps of more than two are frozen, matter and antimatter sent together never
annihilate whole, an electron sent beside a proton is not bound. That is the next job: emission.
