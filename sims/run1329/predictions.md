# Predictions saved before the first real run (run 1329, BOT-336 box, 28 Nov)

Setting (mine, a reading): a net of places and links; a place has 8 link slots (coordinates); a hop across a link is a signed permutation of the 8 slots (the link's own sign, a NOT, is a minus sign on the slot it joins; the other slots are carried plain). The holonomy of a loop is the product of the hops. E8's 240 roots at the place are the 112 signed pairs (+-2 on two wires) and the 128 even sign patterns (+-1 on all).

P1. A signed permutation keeps the 112 pairs always. It keeps the 128 even patterns iff its number of minus signs is even, else sends them to the 128 odd patterns (product of all entries is multiplied by the product of the signs).
P2. So a loop with an odd product of signs carries the 240 to (112 pairs + 128 ODD patterns), never back to themselves; an even loop carries them onto themselves. Independent of loop length (2 places two links, triangle, square), of the slot identifications and of the loop's start.
P3. Relabelling a link (a NOT on one slot at each of its two places, any sign choice of the frames) changes each of the two places' own copy (240 -> odd copy there) but leaves the loop sign, and so the answer for the loop, unchanged. The per-place NOT count is not invariant; the loop product is.
P4. Two laps of an odd loop return the 240 (sign squared), the same as TopDown/Floor/Twist's two laps.
P5. A caveat I expect: the loop sign is defined only with a convention for the six slots off the loop (carried plain). A single NOT on an off-loop slot of the carry changes the parity: so the statement is about the loop's links, and the convention is put in.
P6 (Lean): for a connected net the classes of signs under relabelling of places number 2^(links - places + 1); on a tree (links + 1 = places) one class.
