# Run 1130: the two-share account against the tensor count (2026-11-20)


(Floor paper: "the wall reads and never writes", "the wall: where a bit is made". Here: a body reads one
share and writes the other. Our identification; not written into a paper by me.)

The two accounts of a pair at second order:
 (A) two shares (run 1129): bodies at an instant at rest and free; space is psi^4 x flat: the same in all
     directions at every place (conformally flat), only its size varies.
 (B) paper III, (eq:tensor): bodies at rest and held; space is [L^2 + U^2/2] delta - 4 chi_ij, with the tensor
     count Laplacian(chi_ij) = d_iU d_jU.
Are they the same space in two sets of coordinates? A test that does not care about coordinates or about
parts alike in all directions: the Cotton tensor (to this order: C_ij = eps_ikl d_k (R_lj - delta_lj R/4) of the
second-order part, R_ij its linearised Ricci tensor). It is zero exactly when space is conformally flat. For
(A) it is zero. For (B) only chi_ij can make it non-zero.
For point masses chi is known in closed form: each body's own part m^2 (delta - n n)/(4 r^2), and the pair's
part m1 m2 (D1_i D2_j + D1_j D2_i) ln(r1 + r2 + d), D1, D2 the slopes in the two bodies' places.

## Predictions
C1. One body: the Cotton tensor of its own chi is zero (it is a part alike in all directions plus a
    relabelling, `OneBody.lean`).
C2. Two bodies: the Cotton tensor of chi is NOT zero; it comes from the pair's part alone and goes as m1 m2.
    So (B) is not (A) in other coordinates: they differ by a part of space's shape that only a pair has.
C3. That part has no trace and no divergence (the Cotton tensor always has none): the two free numbers the
    paper calls + and x.

## Results (exact computer algebra, numbers at one place, 30 digits)
Check of the closed form: the pair's part of chi has Laplacian d_iU1 d_jU2 + d_iU2 d_jU1 (1e-165).
C1. Held: one body's own chi has Cotton tensor exactly 0.
C2. Held: the pair's part has Cotton tensor with largest entry 2.79e-6 at the place tried; doubling m1 doubles
    it (x2.000), tripling m2 triples it (x3.000): it goes as m1 m2.
C3. Held: no trace (0), symmetric (0), no divergence (5e-172).

## What it means
The two accounts are NOT the same space in two sets of coordinates. The space of a pair held at rest
(paper III, with the tensor count) is not the same in all directions; the space of a pair at an instant at
rest and free (two shares) is. They differ by a part of the shape of space that one body does not have,
that goes as the product of the two masses, and that has no trace and no divergence: the paper's two free
numbers, + and x.
So for a pair there are three things at second order, not one: the two shares' strengths (alike in all
directions, run 1129) and this part of the shape, which the tensor count carries and the shares cannot.
Whether a free pair's space has it or not depends on its history, as with any wave: the two-share space is
the one with none of it at that instant.
Not done: the size of this part compared with the rest of the second order; what holds a pair on the
lattice; Lean (the Cotton tensor of one body's count is zero: provable in the setting of `OneBody.lean`).
