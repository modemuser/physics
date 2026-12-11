# Run 1460: exact counts for the top-down look at matter (28 Nov)

Part of the top-down matter note (notes/nuts/top-down-matter-2026-11-28.md). One round, exact
arithmetic (Python integers and Fractions; sympy for one series). No random numbers.

## Searched first

`registry.py find families generation`, `find chiral hand doubler weak`, `find mirror E8 sixteen`;
`seen.py standard model higgs`, `seen.py top down standard model families`. Read: MAT-046, MAT-049 to
MAT-059, MAT-068, MAT-073, MAT-074, MAT-075, MAT-083 to MAT-101, MAT-105, MAT-107, MAT-108, MAT-110,
MAT-119 to MAT-124, MAT-125 to MAT-133, MAT-140 to MAT-153, BOT-060, BOT-164, BOT-190, BOT-217,
BOT-224, BOT-240, BOT-291, BOT-324, BOT-333 to BOT-339, QUA-127 to QUA-131, WAL-165, WAL-166, BOD-015;
the headers of TopDown/Matter/AnomalySums, TopDown/Matter/ComplementCharge, TopDown/Rule/ComplexEventGauge,
TopDown/Rule/ThreeWayMeeting; notes/nuts/order-of-thirds, nots-in-pairs, eight-wires (parts).
Not found on the map: the mass pairing of the sixteen as a bit rule (part C below); the tie of the
three-wire parity of E8's 4 to the D5 parity (part A, textbook in content); the doubler's cubic sign
(part B; it follows by hand from MAT-120's "ccc - sss").

## Tested

A. E8 in the even frame (112 signed pairs, 128 sign patterns with an even number of minus signs),
   wires 1 to 5 as D5 (SO(10)) and wires 6 to 8 as SU(4) = SO(6): the split of the 240; whether the
   D5 parity of a pattern always equals the parity of its last three signs; what the cyclic turn of
   wires 6, 7, 8 does to the four 16s.
B. The walk's half trace r = c1 c2 c3 + s1 s2 s3 (DiracWalk.weyl) near 0 and near (pi/2, pi/2, pi/2):
   the coefficient of q1 q2 q3 in 1 - r^2.
C. On the sixteen even choices among five (charges as in AnomalySums: Q3, Y6, T2, H3, H8): which
   maps "NOT on a fixed set m of the five slots" send every kind to a partner such that the pair is
   colourless and has no electric charge (the shape of a mass term), for all sixteen at once.
D. A held state on the fifth slot (the one light does not see): which of the twelve carriers of
   MAT-057 leave it unchanged.

## Predicted before

A. 240 = 40 (pairs within 1-5) + 12 (within 6-8) + 60 (mixed) + 64 + 64 patterns; D5 parity equals
   three-wire parity on all 128 (forced by the even total); the cyclic turn fixes the 16 whose
   last three signs are (+,+,+) and carries the other three round; order three.
B. -2 at 0, +2 at the doubler (by hand from MAT-120).
C. Exactly one m: {0,1,2,3} (NOT on the three alike and the fourth, leaving the fifth). Every pair
   joins a weak-doublet member and a weak singlet; the pair carries (T3, Y) = (+1/2, -1/2) when the
   fifth is empty and (-1/2, +1/2) when it is full.
D. 8 + 1 unchanged (the eight among the three, and Q = T3 + Y); three changed (W+, W-, and one
   neutral combination).

## Results


### Added after A to D came out (same round), predicted before running E

E. The tick of a ring of three NOT gates (BOT-190: shift by one with a flip) read on the three family
   wires 6, 7, 8 of part A: s -> (-s8, -s6, -s7). Predicted: it is three NOTs and a turn, an odd
   number of NOTs, so it carries E8's even frame onto the odd one (BOT-336), every one of the 128
   even patterns to an odd one, the 112 pairs to pairs; two ticks are the plain cyclic turn of A
   (inside E8, fixing the (+,+,+) block and carrying the other three round); six ticks the identity.

## Results (computed, exact; results.json)

Every prediction held.
A. 240 = 40 + 12 + 60 + 64 + 64 (with the 5 + 3 Cartan directions: 45, 15, (10,6), (16,4), (16bar,4bar);
   textbook). The D5 parity of a sign pattern equals the parity of its last three signs on all 128.
   The cyclic turn of wires 6, 7, 8 keeps the 240, its cube is the identity, it fixes the blocks
   (+,+,+) and (-,-,-) and carries (+,-,-), (-,+,-), (-,-,+) round (and the three odd ones round).
B. 1 - r^2 = k^2 - 2 q1 q2 q3 + ... at 0 and k^2 + 2 q1 q2 q3 + ... at (pi/2, pi/2, pi/2) (sympy series).
   With MAT-119 (the hands there are opposite), hand times the sign of the cubic is the same at both
   points: the fixed order ties the hand to a tetrahedron of directions; it does not remove a hand.
C. Of the 32 sets m, exactly one, {0,1,2,3}, sends every even choice s to s xor m with the pair
   colourless and of charge nothing for all sixteen. The eight pairs are: nothing with {0,1,2,3}
   (the two neutrinos), {i,3} with the other two colours (up with anti-up, three colours), {i,4} with
   {j,k,3,4} (down with anti-down), {3,4} with {0,1,2,4} (electron with anti-electron). Each pair
   joins a weak-doublet member and a weak singlet; the pair carries (T3, Y) = (+1/2, -1/2) when the
   fifth slot is empty and (-1/2, +1/2) when it is full: the two neutral faces of one weak doublet.
D. With a held state on the fifth slot: 6 of the 8 moves avoid it, the two colour diagonals and
   one combination of T3 and Y (3 T2 + Y6 = 6Q) do not read it: 9 of 12 untouched, 3 touched.
E. One tick of the ring of three NOTs on wires 6, 7, 8 takes the 112 pairs to pairs and every one of
   the 128 even patterns to an odd one (the other E8); two ticks are the cyclic turn of A (inside
   E8); six ticks the identity, three not. The block (+,-,-) runs round all six mixed blocks,
   even ticks on the three (16,4) family blocks, odd ticks on the three mirror (16bar,4bar) blocks;
   (+,+,+) and (-,-,-) swap every tick (the ring's two unmixed starts, period 2, BOT-190).

## Slips

None in the code that changed a result. Part E was added after A to D, inside the same round, with
its prediction written first.

## Limits

D and the commutant reading are textbook (the stabiliser of a held vector). C rests on the charges put
in (MAT-049 to MAT-052, MAT-055) and on "a mass pairs a kind with a NOT of it on a fixed set of
slots", a shape put in here, new. A, E rest on the even frame and on reading wires 6, 7, 8 as the
SU(4) of MAT-146 (a choice of frame among E8's; which of the four 16s of MAT-146 the block (+,+,+) is
in the tower's node order is not computed). B's hands are MAT-119's, not recomputed. Nothing here is
a gate net doing the work.

## What it is and is not

Exact counts that sharpen the top-down requirements. Not a derivation of anything from bits and ticks.
The match of the ring of three's 6 + 2 states with three families plus their mirrors and one left-out
16 plus its mirror holds once wires 6, 7, 8 are taken as the ring's three gates; that taking is put
in, and any three bits have eight states. Kept as a lead, not closed and not claimed.
