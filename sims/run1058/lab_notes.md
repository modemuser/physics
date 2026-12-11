# Run 1058: are both leftovers products of two slopes of the potentials? (2026-11-18; exact symbolic)

Test "gravity reads things twice" against the two leftovers we have computed.
The two leftovers.
 (a) two bodies at rest (run 1055): cancelled by a tensor with laplacian d_iu d_ju: slope of the field times
     slope of the field. That is the field's own stress. Already known to hold.
 (b) a turning body next to a mass (run 1057): R_0i at the order mass x spin with g_0i = -4 L_i (1 + c u) is
     4c d_ku d_kL_i + (4 - 2c) d_ku d_iL_k - (4 + 2c) L_k d_kd_iu.
By hand before the run: write P_i = d_ku d_iL_k - d_ku d_kL_i = (grad u) x (curl L), the form of a field's own
momentum (as the flow of energy of an electric and a magnetic field). The formula in (b) equals
   -4c P_i + (4 + 2c) (d_ku d_iL_k - L_k d_kd_iu),
so at c = -2 it is 8 P_i and nothing else. And 1 - 2u is the clock over the ruler to first order, the speed of
light in the field.
Predictions.
W1. With g_0i = -4 L_i (1 - 2u), R_0i at the order mass x spin is exactly 8 (grad u) x (curl L), for every
    harmonic u and every harmonic L without divergence.
W2. For no other c is the leftover a multiple of (grad u) x (curl L).
W3. For one turning body alone 8 P_i = -8 m L_i / r^3 (by hand), which the local term of "per node" (c from
    -2 to -1) cancels: one body has no pair term, as in run 1056 for the tensor.

Results (`poynting1058.py`, `res_poynting.json`; general u with 9 and general L with 23 free coefficients).
W1 and W2 held, exactly: R_0i is a multiple of (grad u) x (curl L) for one choice only, c = -2, and then
   R_0i = 8 (grad u) x (curl L).
   P_i is the cross product (checked), and it has no divergence (0).
W3 is by hand, as written above.

Summary. Both leftovers are products of two first slopes of the potentials, and of nothing else:
   two bodies at rest:            slope of u times slope of u           the field's own stress
   a turning body next to a mass: (slope of u) x (curl of L), times 8   the field's own momentum
The second holds when the dragging term is the label times the speed of light in the field, 1 - 2u (clock
over ruler). So what was missing in both cases is that the field itself is a source: its stress writes the
tensor, its momentum writes the dragging. With the energy of the field (which is in the part of the ruler that
is the same in all directions, laplacian(u^2/2) = |grad u|^2) that is all ten numbers of the field. On the
links these are the three counts of `Links.lean`, proven there for the field u; the mixed count of u and L is
not in Lean. Exact symbolic at this order, steady fields; nothing here says how the field writes.
