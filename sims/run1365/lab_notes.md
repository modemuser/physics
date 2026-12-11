# Run 1365: a body's step on the clean crystal, checked against the old walk's list

27 to 28 Nov 2026. Exploring: small exact computation on the 240 roots (`tower/`), one round.
No Lean, no lattice run. Guides are named as guides.

## Searched first

`registry.py find Dirac walk`, `find half pattern hand sixteen`, `find quaternion left right mirror
anticommute four`; `seen.py spin anticommute`, `seen.py body step clean crystal`, `seen.py "turning
round" hands mass exchange`. Found and read: BOD-040, BOD-041, BOD-042, BOD-043, BOD-044, BOD-050,
QUA-001, QUA-005, QUA-127, BOT-103, BOT-104, BOT-109, BOT-339, BOT-369, BOT-393, BOT-396, MAT-164,
CRY-014, CRY-046, CRY-054, CRY-060, CRY-088 to CRY-093, CRY-101, CRY-102, CRY-118, CRY-122, CRY-128,
CRY-186, CRY-187, CRY-189; Lean `TopDown/Dynamics/Body/DiracWalk`, `Physics/Particles/SpinInTheBlocks`,
`Mixed/Bridge/FourIsAChi`, `Mixed/Bridge/HubIsThePlace`. Nearest earlier work: BOT-393 (three anticommuting
rounds on eight links, put in), BOT-369 (left turns i, j, k one per third), MAT-164 (two threes of
turns, the mass flip exchanges them), CRY-060 (left multiplication by i is four mirrors of the four;
"from the right, the walk's spin, is not matched"). Not found anywhere: what the four's own maps do
to the half patterns of the sixteen, whether the mass pairing exchanges the two hands, or a count of
the four's maps whose square is its turning round. Name `sims/run1365` was free (`ls`).

## What is tested and why

The old walk (`DiracWalk`) takes as given: two hands, each a quaternion; for each axis an
involution `chi -> q chi i` that splits a hand into a part moved forward and a part moved back; three
such that do not commute; a flip that turns the hands into each other. The clean crystal has a half
with a hand (CRY-187), a place with three axes (CRY-118, CRY-128), the four as the whole quaternions
(CRY-060), a mass as the turning round of a four (CRY-014). The run tabulates what each of the
crystal's own maps does to the 16 half patterns and to the place, and tests whether the old walk's
pieces are among them.

Notation: N is the turning round of the first four (minus one on its four wires, nothing on the
rest). L_q, R_q are left and right multiplication by q = i, j, k in CRY-060's map (rOne, rI, rJ, rK
as 1, i, j, k), extended by nothing on what is at right angles to the first four.

## Predictions (written before the first run)

P1. Reproduce CRY-187: in F_v0 every root of each of the 8 copies has four doubled values +-1, the 16
    patterns once each, 8 of each product; block = product.
P2. The mass pairing (CRY-014) keeps each of the 8 copies, flips exactly three of the four F_v0 signs
    (and the fifth wire), so it exchanges the two hands of every copy. (By hand: its four lies in
    storey 5 and is not the first four, so it holds the fifth wire and three of F_v0's.)
P3. On the first four the mass pairing keeps no root: 12 go to their opposites and 12 to a root at
    right angles. It is a mirror kind of map (determinant minus one on the four's space), and it
    exchanges the left three L with the right three R.
P4. Among the maps made of the first four's mirrors (192) exactly 12 have square N: +-L_i, +-L_j,
    +-L_k, +-R_i, +-R_j, +-R_k. Two of one three anticommute, with N as the minus; one of each three
    commute. Taking one map per axis (8 ways up to sign): 2 ways all anticommute, 6 mixed, none all
    commute.
P5. The three mirrors of the axes commute; the three half turns commute; the three single quarter
    turns (place to axis, the other two axes left) carry the four's roots to roots, are not made of
    its mirrors, and neither commute nor anticommute.
P6. The old walk's axis involution chi -> q chi c (q, c in i, j, k; nine of them) is each a product
    of two mirrors of the four in roots at right angles, keeps every copy and both hands.
P7. Flipping one wire of F_v0 together with one wire of S_v0 is a map of the 240 (all 16 pairs). The
    four with the first wire of S_v0 keep every copy and exchange its hands; they commute; the mass
    pairing is the product of three of them. Flipping one wire of F_v0 alone is not a map of the 240.
P8. A root of the sixteen splits into two roots in 28 ways: 6 as (root of the first four, same hand),
    6 as (root of the second four, same hand), 16 as (block 0, other hand); never into two roots of
    the fours.
P9. Inside a copy: two roots of one hand pair to 2, 1, 0 (1, 6, 1); a root pairs to 1 with four of
    the other hand and to 0 with four; the mass partner pairs to 0. No two roots of one copy meet.
P10. The place rule does not carry copies to copies (no sharp count predicted beyond CRY-187's
    rho_blocks). A hop's mirror (in an arm of the place) is a mirror of the four: covered by
    CRY-187's three kinds.
P11. Left multiplication by a half of the place (a neighbour, order six) carries the four's roots to
    roots, carries the three frames round, and is not a map of the 240 with nothing done on the rest.
P12. (A guess, numbers.) Building the walk from the crystal's pieces: hand one moved by L, hand two
    the mass's mirror image of it. If the mirror image keeps the order of the thirds, the law is not
    exactly the old one (cos E = cos a (ccc + sss)); if hand two is the first hand's move undone, it
    is the old law. And if the mass pairing is the flip while both hands move by L, half the states
    have no gap.

## Results (computed, exact unless said; `results.json`; `run.py`)

P1 held. 8 copies, 16 patterns each, 8 of each product; the copies are exactly blocks 1 and 2.
P2 held. The mass pairing keeps all 8 copies and exchanges the hands of all 128 roots. In F_v0 it
   keeps wire 1 and flips wires 2, 3, 4; in S_v0 it flips wire 1 (the fifth wire) and keeps the rest.
   A root and its mass partner pair to 0.
P3 held. On the first four: 12 roots to their opposites, 12 to a root at right angles, none kept;
   determinant minus one. It sends the place to the axis j and back, i to -i, k to -k. It carries
   L_i to -R_k, L_j to -R_j, L_k to R_i (and back): the left three to the right three, with the
   product rule mirrored.
P4 held. 192 maps made of the four's mirrors; exactly 12 have square N, and they are +-L, +-R. In
   the larger group of all maps of the four's 24 roots (1152) there are still only 12. Inside L:
   anticommute. Inside R: anticommute. L with R: commute. One map per axis: LLL and RRR all
   anticommute; the six mixed choices have one anticommuting pair and two commuting; none all
   commute. On the 240: L_i L_j = N L_j L_i, L_i^2 = N, N is a map of the 240. Of the 48 maps of the
   four's roots that keep the place, none splits the left three between left and right.
P5 held. Mirrors of the axes commute, half turns commute, single quarter turns neither; the single
   quarter turns carry the four's 24 roots to themselves, are not made of its mirrors, are not maps
   of the 240 with the rest left alone, and each exchanges two of the three frames.
P6 held. All nine chi -> q chi c are maps of the 240, keep every copy and hand, have square one and
   are two mirrors of the four in roots at right angles: for q = c the place's and the axis's; for
   q different from c two halves of the place (two of its eight neighbours, at right angles).
P7 held. One wire of F_v0 alone: not a map of the 240. With any wire of S_v0: a map, exchanging hands
   on all 128. With S_v0's first wire: keeps all 8 copies; with another: keeps none. The four with
   the first wire commute; each is two mirrors in block 0 roots at right angles; the mass pairing is
   the product of those on F_v0's wires 2, 3, 4.
P8 held. 28 splits: 6 (first four + same hand), 6 (second four + same hand), 16 (block 0 + other
   hand).
P9 held. Same hand 2, 1 (six), 0; other hand 1 (four), 0 (four); no two roots of one copy meet. A
   root of a copy meets 10 roots of the mirror copy (5 of each hand).
P10 held as far as predicted. The place rule keeps no copy and is not a map of patterns: of the
   128, 70 go to the mirror copy with the same hand, 2 stay in their copy, 32 go to block 0, 12 into
   each four; it never exchanges hands. Mirrors of the four: 12 exchange two wires of F_v0, 12
   exchange two and flip both. The mirror of a hop (in an arm) keeps every copy and hand.
P11 held. Order six; the four's roots to roots; F_v0 to F_v1 to F_v2 to F_v0; not a map of the 240
   with the rest left alone.
P12 held (floating point, two momenta). A (the old walk): the old law on all 8. B1 (flip is the
   mass pairing, both hands by the left three): 4 of 8 states obey the old law, 4 have phase
   (move's angle) +- (flip angle): no gap. B2 (hand two is the mass's image of hand one's move
   undone): the old law on all 8. B3 (image, steps turned, order of thirds kept): not the old law;
   two values whose cosines average cos a ccc (seen at two points, a reading). B4 (image of the
   same move): no gap.

## Added after the first run (no predictions written; finite checks of shapes seen in the table)

A1. At each of the 24 places the six roots at right angles are three lines, and each of the three
    frames has exactly one of them on the same two wires as the place; the three are different. So
    the three frames name the three axes. For rOne with CRY-060's units: F_v0 names j, F_v1 (hand
    one's lines) names k, F_v2 (hand two's lines) names i.
A2. The maps made of the four's mirrors that keep the place are 8 and only flip axes: none moves an
    axis to another.
A3. In each hand of each copy the differences of two roots that pair to 1 are exactly the 24 roots
    of the first four, each twice. Between the two hands of a copy the differences are 8 roots of
    block 0, in storey 5, whole on the fifth wire.
A4. See P12, B3.

## Slips

- The first run stopped on a bug of mine in one print line (a loop name used outside its loop);
  fixed, nothing else changed, run again. No result was seen before the fix beyond the lines above
  that line.
- My first by-hand guess, that the mass pairing would be the quaternion's conjugation about the
  place, was wrong before I wrote the predictions: it keeps no root of the four (P3 as written).
- A1 to A4 were added after seeing the table, so they are not predictions.

## Limits

One round. Everything is at one place (rOne) with CRY-060's put-in units, except A1 (all 24 places)
and the copy counts (all 8). The second four has no quaternion reading here. P12 is floating point
at two momenta and uses the old walk's own formula for the move: it tests which way of joining the
hands gives the old law, not that the crystal makes a walk. No net, no stack, no amounts: nothing
here is a walk on the clean crystal. No hostile read.
