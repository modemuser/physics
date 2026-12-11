# run2150: predictions, written BEFORE the scripts were written or run (7 Dec)

## The coordinator's (verbatim)
"The three period-3 roots that add to zero, placed at the right pixels, hold together as a set of three. For the other
162 roots, the three copies do not hold exactly: their differences are roots of the plane, but run 2147's non-growing
lattice is the coarser one built from the differences of the six, so they part. I do not predict how slowly. Nothing
outside this plane holds at all."

## Mine (by hand, from run 2147's K: Gram 4 x A2, E8 part 3 x A2, link part A2; no pure pixel and no pure E8 vector in K)
P1. K's E8 parts are exactly the lattice spanned by g - W^10 g (g a period-3 root): (1 - W^10) A2, index 3 in the A2
    of the six (Gram ((6,3),(3,6)) has determinant 27 = 9 x 3). Not the whole A2.
P2. Chronons on the plate (an E8 root at any pixel): a difference of two roots in K has E8 norm 6 (the only norm of
    3 x A2 that is <= 8), so <a, b> = -1 and a - b = g_i - g_j. Complete list: the six pairs (twelve ordered) of run
    2147 and exactly TWO sets of three (g, W^10 g, W^20 g and their opposites), at any base pixel; nothing larger
    (three roots with mutual products -1 add to nought; a fourth is impossible). Root sum 0, day sum 0, sigma 0.
P3. Norm-2 vectors of E12's lattice whose E8 part need not be a root: the set that holds with s is
    {s + k : k in K, |k + p| = |p|}, p the projection of s on K's plane: points of a coset of K on a circle. Finite
    for each s; no infinite sheet. Sizes above 3 exist (6 at least) and are unbounded as |p| grows (many points of a
    hexagonal lattice on one circle), but those need a large E8 part or far pixels. Guess: within |x_i| <= 3 and
    E8 norm <= 8 the largest is 6.
P4. The 162's triples do NOT hold, exactly (their E8 differences have norm 2, K's have norm >= 6). At one pixel
    |c_+| = 0.0515, 0.0650, 0.1165 (the period-3 values of run 2147), so they are 1 link apart in about 10 ticks.
    With offsets in |dx_i| <= 3 I expect min |c_+| about 1e-3 to 1e-4; a lifetime of about ln(1/|c_+|)/ln rho, i.e.
    about 10 ticks per factor ten: 30 to 45 ticks.
P5. Near misses: |c_+| can be made arbitrarily small (the four coefficients are independent over Q), min over a box
    of side L about L^-3, so a lifetime tau needs separations about rho^(tau/3): 30 log10 L ticks. Long life needs
    exponentially large sets. No cheap long-lived family.
P6. A holding set: internal period 3 in the fixed frame, 12 with the links' turn; all members share c_+ and ride the
    one growing line; their E8 parts do NOT stay roots and do not leave at the same tick (a.a = <s,s> - q(x(t)), the
    pixels differ).
P7. Control triples (mutual products +1, not W^10 copies) behave as the 162's triples: no exact holding; no worse, no
    better in kind.
P8. The Phi_3 factor of W_12 is not a new fact beside W^10: K's E8 part lies in V_3, and index 3 = Phi_3(1).
