# run2155: predictions, written BEFORE any script (9 Dec)

Question (9 Dec): do E12's four null links map onto b, u2 and the plane of the thirds in a way the tick respects,
so that M supplies time's sign and V4 supplies the clocks?

## The coordinator's (verbatim)
N1. W_12 has no eigenvalue 1 or -1, so no map from M onto b and u2 intertwines W_12 with W; only the plane of thirds K corresponds (guess: K projects onto the tick's plane of thirds in E8).
N2. M tensor Q has an isometry g of order 6 with spectrum 1, -1, cube roots: a turn by a third about one link's space direction combined with reversing that direction; its fixed vector is time-like. It is rational only when the axis is a link's own space direction (a cube diagonal), not a cube edge; so the plate's drift axis from the link order (a cube edge) is NOT such an axis.
N3. This g sends the tetrahedron of the four space parts to the opposite tetrahedron (as the tick exchanges the two sets of eight places); it is not a permutation of the links, and (guess) not a lattice automorphism of M.
N4. An intertwining Phi exists and pulls M's form back to an invariant q on V4 with b time-like and u2, thirds space-like: time's sign is supplied by M. Equivariance leaves constants free (one scale on each of the three parts and a turn in the plane); demanding lattice to lattice or agreement with run 2154's hop fixes some; guess: not all three demands can be met at once.
N5. Under the carried hop light (+-u2) is null and every other root is time-like or stays (guess); if some roots come out space-like, that is a failure to report with counts.

## Mine (worked by hand first; tau = n_1+n_2+n_3+n_4, delta' = n_1-n_2+n_3-n_4, omega a primitive cube root of one)
P1. Invariant forms on V4: exactly three constants, q = c1|P1 x|^2 + c2|P2 x|^2 + c3|P3 x|^2 (the three parts are
    pairwise inequivalent; on the plane a symmetric map commuting with a turn by a third is a scalar). Signature (3,1)
    in TWO ways: c1 < 0 < c2, c3 (b time-like) or c2 < 0 < c1, c3 (u2 time-like). c3 < 0 gives two minus signs.
P2. Rational isometries of (M x Q, I - J) with spectrum 1, -1, omega, omega-bar: the plane must be positive definite, so
    one of (fixed, reversed) is time-like and the other space-like: two families, (a) fixed time-like, (b) reversed
    time-like. Given orthogonal rational v1 (fixed), v2 (reversed), a rational g exists iff q(v1) q(v2) is minus a
    rational square (the plane then has determinant 3 x square). So N2's "fixed vector is time-like" is one family of two.
    With tau fixed the axis a (in space coordinates) needs a.a = 3 k^2: the cube diagonals, but also (1,1,5), (1,5,7)...:
    N2's "only a cube diagonal" holds for lattice-like small axes, fails as stated over Q. A cube edge (norm 1): never
    with tau fixed. But delta' IS the reversed axis of a rational g whose fixed vector is another time-like vector,
    e.g. 3n_1 + n_2 - n_3 + n_4 (norm -4): -4 x 4 = -16.
P3. Among the 48 maps (a permutation of the links, times +-1): none has the spectrum (a 3-cycle has 1 twice, a 4-cycle
    has +-i). The 4-cycle (1234), the plate's link order, has tau fixed and delta' reversed: a quarter turn where the
    tick has a third.
P4. N3 FAILS on the tetrahedron: the g with tau fixed about link 1 is (mirror in the plane across s_1) x (third turn):
    n_1 -> tau/2 - n_1 (the opposite corner) but n_k -> n_(k') + (3n_1 - n_2 - n_3 - n_4)/6, not a cube corner. The map
    that does send the tetrahedron to the opposite one (space inversion x third turn) has spectrum 1, -1, -omega,
    -omega-bar (sixth roots), not the tick's. It is not a permutation: held. Not a lattice automorphism: held for this g.
P5. But lattice automorphisms with the spectrum EXIST (N3's guess fails in general): M = U + A2 with U = (n_1, n_2);
    g_Z = (n_1 <-> n_2) + (third turn of A2 = the lattice orthogonal to n_1, n_2). Fixed n_1 + n_2 (norm -2, not T's
    direction), reversed n_1 - n_2 (norm 2). Also minus-type (family b) ones.
P6. Intertwiners: for each g a 4-dim rational space (scale on b, scale on u2, a complex number a + b omega on the
    plane). Every invertible one is an isometry onto (V4, q) for exactly one (c1, c2, c3) [Schur; trivial], c1 has the
    sign of q(v1): b is time-like iff g's fixed vector is.
P7. Phi_Z for g_Z: n_1, n_2 -> (b +- u2)/2 (the two grade vectors of run 2153, lattice vectors of norm 8), A2 -> the A2
    of the plane of thirds isometrically: lattice into E8's lattice, an isometry for q = -(1/15)|P1|^2 + |P2|^2 + |P3|^2;
    image of index 3 in the still A4. Then n_3, n_4 -> b + r, b + r' (r, r' roots of the plane at 60 degrees).
P8. Phi_tau for the tau-fixing g about link 1 with Phi(tau) = 2b/15 (run 2154's) and Phi(4n_1 - tau) = -+6 u2, weights
    to weights: then the V4 part of theta is the image of a link, P_V4 theta = Phi(n_k); (c1, c2, c3) = (-45/2, 1/6, 1).
    Not into E8's projected lattice (guess).
P9. No rational Phi agrees with run 2154's Phi on BOTH tau and delta' while intertwining a rational g: it would need
    tau fixed and delta' reversed, -12 x 4 = -48 not minus a square (needs root 3). All three demands at once: no (N4's
    last guess holds).
P10. The five weights of the still A4 (Gram 1 - J/5, five vectors in 4 dimensions summing to nought) are not the four
    links plus one: five null vectors with mutual product -1 need five dimensions. Under q the three cycled weights and
    the two exchanged ones cannot all be null with equal products.
P11. D: the factor of degree ten is irreducible; W_12 has no eigenvalue +-1 (N1 holds). Cutting the edge between nodes
    9 and 10 (a coupling s from 1 to 0) the characteristic polynomial becomes E9's times A3's:
    (x-1)^2 (x+1) (x^2+x+1) Phi_5 x (x+1)(x^2+1), so the ten is a deformation of [(x-1)(x+1)Phi_5] x [x^4 - 1]: the
    quartic from M is the QUARTER turn of the links, not a third turn. Guess: x^2+x+1 is a factor for every s.
    Guess: K projects onto the tick's plane of thirds in E8; its projection on M is a plane (which: no guess).
P12. E: in M's form light (+-u2) is SPACE-like with T = 0 under any intertwining Phi (its day's hop has no part along
    b): N5 fails as stated. The 10 roots with only a b part (places of the five and opposites) are time-like, the 20
    movers within the five have no V4 part (stay). With the tick count as time: under Phi_Z nothing is faster than light
    (speed^2/light^2 = sigma^2/4 + (2/9)|a_3|^2), under Phi_tau the six movers within the three are.
