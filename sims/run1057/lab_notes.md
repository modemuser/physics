# Run 1057: rotation next to a second body: the order "mass times spin" (2026-11-18; exact symbolic; W45)

Take the tensor as an input and use the model. One body is paper I, pairs are runs 1055 and 1056; now
rotation.
What is there already. With the three potentials as inputs (field u, label L_i with the 4, tensor with the 4)
the first order is the one rule of run 1028, which is general relativity's first order: dragging by a turning
or moving mass follows. For one turning body paper II has more, in Lean: the label read per node (divided by
the ruler) gives the dragging rate of a slowly turning black hole at every strength of the field
(`hartle_holds`). Not looked at: a turning body together with other masses.

The test (`mixed1057.py`, exact symbolic arithmetic). A space that does not change in time, with
   g_00 = -(1 - 2 eps u),  g_ij = (1 + 2 eps u) delta_ij,  g_0i = -4 eta L_i - 4 eps eta c u L_i,
u a general harmonic polynomial (any masses), L_i a general polynomial vector field that is harmonic and has
no divergence (any steady dragging). Ricci tensor R_0i at the order eps x eta.
Predictions.
M1. At order eta alone R_0i vanishes for every such L (the first order is right for any strength 4; nothing
    is tested there).
M2. At order eps x eta, with c = 0, R_0i does not vanish: it is a sum of products of one slope of u and one
    slope of L (and u or L times a second slope).
M3. "Per node" is c = -1 to this order (1 / (1 + u/2)^2 = 1 - u). Guess: no value of c makes R_0i vanish for
    every u and L; what is left over needs a term that belongs to the pair (a potential whose source is a
    product of slopes of u and of L), as chi_ij did for bodies at rest. For one turning body alone (u = m/r,
    L = J x x / 2r^3) c = -1 works. I check that case by itself.

Results (`mixed1057.py`, `res_mixed.json`; general u with 9 and general L with 23 free coefficients).
M1 held: R_0i = 0 at order eta.
M2 held: with c = 0, at order eps x eta,
     R_0i = 4 d_ku d_iL_k - 4 L_k d_kd_iu.
M3 held: no value of c makes it vanish for every u and L. With c = -1 ("per node"):
     R_0i = -4 d_ku d_kL_i + 6 d_ku d_iL_k - 2 L_k d_kd_iu.
   One turning body alone (u = m/r, L = J x x / 2r^3; by hand from the formulas above, using L.x = 0 and that
   L falls as 1/r^2): every term is a multiple of m L_i / r^3 and the sum is 8 (1 + c) m L_i / r^3, so c = -1
   works, as the Lean result for one body says.
   The leftover has no divergence (by hand: the three terms give (-4 + 6 - 2) d_id_ku d_kL_i = 0), so a
   vector field that cancels it exists. Its source is a product of a slope of u and a slope of L (and L times
   a second slope of u): a term that belongs to the pair "a mass and a turning body".

Summary. With the label read per node, the dragging by one turning body is right at every strength of its
own field (Lean), and the dragging of anything at first order (the one rule). A turning body next to another
mass is not right at the order mass x spin: a pair term is missing, just as the tensor chi_ij was missing for
two bodies at rest. Reading: for bodies at rest the missing source was the field's own stress; here it would
be the field's own momentum (the field of the mass and the field of the turning body together). Not checked.
Nothing in Lean; exact symbolic for a general steady field at this order.
