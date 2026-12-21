# Run 2839: light's two states looked for in the map

**Searched first.** The registry five times (polarisation, helicity, spin of light, two states of light, photon;
the third and fourth found nothing). Read in full: CRY-650 (run 1676: the helicity state of two lights is forced
by J_z = 0 and a source of definite parity, on E12's walkers; a light there is a left-handed walker with the
antiparticle of a right-handed one or the reverse, the two kinds exchanged by parity; the superposition of the
two kinds, the source and the projector are put in); CRY-1930 (two halves add to k steps of the null direction,
whose root space has eight dimensions, by hand; "the 8-dimensional root space against two polarisations is not
looked at"); CRY-1705 (a body sheds one link's day sum); ONE-064 (the charge as five chronon pairs and the W
pair); ONE-454 (q = T_3 + Y, T_3 on the clock of two, Y on the steady clock, w q = Y - T_3, cos^2(u2, q) = 3/8);
ONE-456 (an expected failure already stands for "two polarisations transverse to the motion": the polarisations
of lights with one move span 7 directions, not 2). Also seen: CRY-1421 and CRY-1373 (4 - 1 - 1 = 2 by hand),
CRY-804 and CRY-820 (two states on E12's combined tick), CRY-1950 (no helicity adds under sums of roots),
ONE-567, ONE-569 (runs 2834, 2836).
NEW relative to ONE-454: the partner w q read as the charge of the weak partner, the products 12, 3, 12 and the
cosine 1/4. NEW relative to CRY-1930: the eight directions sorted by what they push on (one line pushes on charge
alone; two on nothing of colour or the corners). NEW relative to ONE-569: the two orders of the halves and their
opening and closing along the stack. NEW relative to CRY-650: its pair of walkers put on the map.

**Tested, and why.** The owner: light has exactly two states, exchanged by a mirror; find what in the map could
be the two. Three lines: the clock of two, the eight directions, the two halves; then the target as a test.

**Predicted before running** (by hand, before the probe).
(1) The clock of two's pair q, q' is not light's two states: the two span the plane of the day vector and u2,
products 12, 3, 12 for 3q (from |q|^2 = 4/3 and the parts 5/6 and 1/2 of ONE-454), sum along the day vector,
difference along u2, and q' pushes on neutral roots. HELD, exactly.
(2) Of the eight directions only the kept and the reversed have a product with q; "pushes on charge alone" leaves
one direction, "nothing of colour or the corners" leaves two, the second being the direction at right angles to
q in that plane. HELD: the neutral roots have rank 7; gluons and neutral ring roots rank 6; the second is
b + 5 u2.
(3) Two halves apart have exactly two orders, exchanged by a -> -a; they are one line with two signs, not two
independent states. HELD. Not predicted: that one order opens and the other closes (found in the probe).
(4) The target stays an expected failure. HELD.
(5) A guess made on the way: the tick's fifteenth power is the mirror a -> -a. FAILED: it is not (the tick keeps
the day vector); a -> -a is no power of the tick.

**Results.** Eight tests ok, one expected failure (tests/modem/stack/test_halves_turn.py; modem.stack.halves_turn).
1. The clock of two. 3q' = tick on 3q, back after two ticks. <3q,3q> = <3q',3q'> = 12, <3q,3q'> = 3: cosine 1/4
   = 1 - 2 (3/8). 3q + 3q' = -b, 3q - 3q' = 3 u2. Lengths^2 by clock for both: 15/2 (kept), 9/2 (reversed), 0, 0.
   <q', r> = <q, s r>, s the reflection in u2: q' reads the charge of a root's weak partner. Equal to the charge
   on 126 roots, different on 114; pushes on 20 neutral roots (neutral members of the lepton doublets) and on
   none of 20 charged ones.
2. The eight directions. Two see charge (b, u2); the plane of thirds (2) and the ring (4) have product 0 with q.
   46 neutral roots, rank 7: one direction pushes on nothing neutral. Gluons (6 roots, rank 2) and neutral ring
   roots (20, rank 4): two directions push on neither; besides q it is b + 5 u2 (length^2 80), which pushes on
   the same 20 neutral lepton roots.
3. Two halves. At two different levels: exactly two pairs, exchanged by a -> -a; at one level: one. Both add to
   no root and the levels' sum. Over a day the distance changes by twice the time part, with opposite sign in
   the two orders: 0 for 28 roots (the W, the gluons, the neutral ring roots), 2: 60, 4: 60, 6: 40, 8: 30,
   10: 12, 12: 10. No root lies on q's line. The three roots adding to 3q (X-like, 5 levels a day each) as
   three pairs in one order: sums nothing; lower less upper +6q and -6q, one line.
4. CRY-650's pair on the map: a left-handed charged lepton's root less a right-handed one's of the same charge
   is a root in 60 cases, always a neutral member of a lepton doublet: not a day of nothing.
5. Expected failure: light has exactly two states, exchanged by a mirror, both pushing on charge alone. What is
   there: exactly two orders and a mirror. What is missing: something that tells the two orders apart for a root
   they meet while both push as the charge with one sign. A second direction cannot do it (one line only).

**Slips.** The tests were written after a probe script had shown the numbers, so apart from the missing module
none was seen red for its content; the predictions above were made by hand before the probe. The count in
result 4 was probed for one sign pairing at a time (30 and 30) and asserted for both together (60).

**Limits.** "Push" is the product with a root; for a pair of halves two readings were tried (the sum; lower less
upper) and the second is this run's own choice of reading, not forced. The eight directions of the null
direction are taken as the eight of E8's space (CRY-1930, by hand); the stack's own mirror (k steps up against k
steps down) was not coded: it would give two states with the same push, but whether that is two states of one
light or a light given off and one taken in is not tested. E12's walkers (where CRY-650's helicity lives) are
not joined to the map here. Nothing is said about spin one or about transverse to a motion.
