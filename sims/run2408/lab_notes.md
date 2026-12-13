# Run 2408: the hour's pair, mu and xi (13 Dec 2026)

**Searched first.** `physics.modem.modulation` (run 2297): a root's parts on the carriers d = 1 (steady), 2, 3, 5 of the
tick, brightness |P_d a|^2 adding to 2; the lowest harmonic of a carrier (run 2299). Run 2407 (CRY-NEW-195, 196):
labels ride on the rings of 3 and 5; the hour (gimel = 10 ticks) averages 2 and 5 and keeps 3; the three hours of a day
show a quark's three colours in turn. Registry search 'carrier' with 'colour': CRY-212 to CRY-249 place colour among
the copies (old labels); no record ties the carrier of three to colour in the tick's frame.

**Tested and why.** The hour reserves two Greek letters, mu and xi, as the tick has alpha and omega. If the carrier of
three is a plane, it holds two numbers per root, and if those are the root's colour, then mu and xi are the root's
coordinates on the carrier of three: what an hour reads, as alpha and omega are what a day's bit count reads.

**Predicted.**
- M1: the carrier of three has rank 2 (a plane), on which the tick turns by a third of a turn.
- M2: a root's part on the carrier of three is zero exactly for the colourless roots (leptons, W, colourless rest).
- M3: there is one linear map L with colour(a) = L(P_3 a) for all 240 roots (colour in physics.particles, tick's frame).
- M4: every quark root has the same brightness on the carrier of three.

**Results** (out.txt; test `test_dictionary.test_colour_is_the_carrier_of_three`; `windows.colour_share`).
All four held, and more:
- M1: carrier ranks 1, 1, 2, 4 for d = 1, 2, 3, 5 (adding to 8); the carrier of three is a plane.
- M2: its part is zero for exactly the 72 colourless roots, nonzero for the other 168.
- M3: one linear map takes it to colour; in fact an isometry: |P_3 a|^2 = |colour(a)|^2 for all 240.
- M4: every quark 2/3. The share of a root's length squared on the carrier of three is 0 (leptons, W, the ring), 1/3
  (quarks and the X), 1 (gluons: all colour).
- One tick turns every coloured root's colour by a third of a turn.
**So** colour is the tick's carrier of three, exactly; the hour (which keeps only that carrier besides the steady part)
reads colour. The hour's pair mu, xi: the two coordinates of a root on that plane. Which basis is open (an orthonormal
one needs sqrt 3; the weights' own basis is rational).
**Slips.** None. **Limits.** The copies' frame not checked.

## All four carriers (asked after the first results: are the Greek letters the carriers?)

The carriers' ranks 1 + 1 + 2 + 4 = 8 are the Cartan ranks of U(1), SU(2), SU(3) and a rank-4 rest. Checked on all
240 roots (test `test_the_carriers_are_the_forces`): |P_1 a|^2 = (6/5) Y^2 (steady part = hypercharge; zero exactly
for the 28 with Y = 0), |P_2 a|^2 = 2 T3^2 (carrier of two = weak isospin; zero for the 126 with T3 = 0), |P_3 a|^2 =
|colour|^2. The carrier of five (rank 4) holds the rest: 6/5 for L and d, 4/5 for Q, u, e, 2 for the ring, 0 for W, X,
gluons. **So** the modem's modulation is the forces: the steady part hypercharge, the carriers of two and three weak
isospin and colour, and the carrier of five the ring of five. The names are the package's labels (the tick's frame, CRY-975: colour the clock of three, weak the clock of two,
hypercharge the day's reading); the carriers give their charges exactly, with the constants 6/5, 2, 1.
**Reading (asked in the session), not shown:** the Greek letters name the carriers: the steady part what a day reads (rho),
the carrier of three the hour's pair (mu, xi, rank 2), the carrier of two one free number as alpha + omega = 1, the
carrier of five four numbers as a chronon chi is a quaternion.

## Into the code (labels), and a slip found on the way

`physics.labels` gains `UNITS` (tick, hour, day, year: ticks, the thing, the Greek letters), `CARRIERS` (each carrier
and its charge, `squared(a)` = charge squared) and `hour_pair(a)` = (mu, xi), a root's coordinates on the carrier of
three in the basis of one gluon root g and W g; tests in `test_labels.py`. **Slip:** the first `hour_pair` used
`e8.inner`, which cast its inputs to whole numbers and so truncated the carrier's fractional parts silently (a u
quark's tick image read (0, 0)). Fixed with an exact form, and `e8.inner`, `e8.act`, `e8.labels_p` now raise on a
fractional entry (`e8._whole`); `hour_pair` asserts its values are thirds. Full suite rerun with the guards.

## The loop (machine/loop.py)

The machine as an engine loop: `Loop(engine, readers).run(ticks)` steps the engine one tick at a time and hands every
tick to readers; each reader closes once a window (tick, hour, day, year). Engines: `Roots` (roots that only tick) and
`machine.plate.Plate` (the hop along the four links, meetings). Readers: `Mean` (exact mean over the window),
`Snapshot` (a frame at the window's end). Tests (`test_loop.py`): a day brings every root back; readers close 120, 12,
4, 1 times a year; a quark's colour shows by the hour and not by the day; a nucleon triple is colourless at every tick;
the plate reads the same colour as the bare roots. Full suite with the integer guards: 425 passed, 0 failed, 15 skipped
(before test_loop was registered; it passes on its own).
