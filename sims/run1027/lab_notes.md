# Run 1027: is the stress already in the model? (2026-11-18)

We need a mechanism for the stress; we have many parts already; hope there is only one way; grow it from
what we have first. Exploration. Nothing here is adopted or in the papers.

## What the model already has (by hand, before any run)

1. The field's energy sits on the links. With d(x, e) = U(t+1, x) - U(t, x + e), the change of the field along
   the link from the neighbour x + e to x during one step (e one of the eight steps (+-1, +-1, +-1)):

       energy   E_f   = (1/4g) sum_x [U(t+1)^2 + U(t)^2 - 2 U(t+1) avg U(t)]  =  (1/32g) sum over links of d^2
       momentum P_f,i = -(1/2g) sum_x U(t+1) D_i U(t)                          =  (1/32g) sum over links of e_i d^2

   with D_i f(x) = (1/8) sum_e e_i f(x + e), the lattice's own derivative (the mean of the central differences
   along the four diagonals). Both are identities (expand the square; the lattice is the same at every site).
   So every link carries an amount d^2 >= 0 that points along the link: summed it is the field's energy, summed
   with its direction it is the field's momentum. Zeroth and first count of one thing.
2. The second count of the same thing, sum over links of e_i e_j d^2, is then the natural candidate for the
   stress. For smooth fields d = U_t - e.grad U, and for i != j it gives (1/2g) dU/dx_i dU/dx_j, the off-diagonal
   stress of the field exactly. For i = j it gives the energy three times over, because a step has e_i^2 = 1
   on every axis: one step cannot tell xx from yy. Those two parts (xx - yy and the like) need two links that
   differ along one axis, that is neighbours two sites apart along an axis.
3. Paper I already has this object from the other side. For two bodies the ruler fails, and the leftover
   curvature is R_ij = (U d_i d_j U - 3 d_i U d_j U + delta_ij |grad U|^2) / (8 alpha omega) (`ricci_ij_U`): products
   of two gradients. The stress of the field is products of two gradients. General relativity cures both with
   one potential, sourced by the stress of the matter and by d_i U d_j U.
4. The stress of the forces between two bodies is the stress of the field between them: for two bodies at rest
   the space integral of the field's stress, the part that needs both fields, is -M1 M2 r_i r_j / r^3 for i != j
   (r from one to the other): what run 1026 found missing, half of (1/2) Q''_ij for a circular orbit. The
   other half is the bodies' own m v_i v_j.
5. The source of each potential is forced the same way. `forced_proportional` holds for any field that enters
   a body's energy: momentum is kept only if the body's source for that field is the slope of its energy in
   that field. For U that is the forced source (energy plus trace of the stress). For the label, which enters
   as 4 L.p / ruler^2, it is the body's momentum, not "the velocity stamped on a bit". For a ruler that differs
   by direction it would be p_i p_j / E, the body's own stress.

So the three sources (energy, momentum, stress) are the zeroth, first and second count over directions, for
the field on its links and for a body alike. What the model does not have is the carriers of the second and
third: potentials that obey the rule with these as sources. The label is such a carrier, put in by hand.

## The run. `links1027.py`

  identity  random fields on a small periodic lattice: the two identities of point 1
  static    one blob of matter (width 2) at rest, its field settled with the rule (384 sites across); a second
            body is the same field moved by r. The sums over links that need both fields:
            zeroth count, second count for i != j, and the diagonal differences from neighbours two sites apart.

Predictions, written before the runs (units in which the static field is M/r).
S1. identity: both hold to rounding.
S2. static, zeroth count (the energy the two fields share): +M1 M2 / r, to 2%.
S3. static, r = (12, 12, 0): second count, xy part: -M1 M2 r_x r_y / r^3 = -M^2 / (2 r), to 3%; xz and yz parts
    below 1% of that. r = (16, 0, 0): all three off-diagonal parts below 1% of M^2 / r.
S4. static, diagonal differences from neighbours two apart: r = (16, 0, 0): xx - yy = -M^2 / r to 3%, yy - zz = 0;
    r = (12, 12, 0): xx - yy = 0, xx - zz = -M^2 / (2 r) to 3%.

## Results (`res_identity.json`, `res_static.json`)

S1 held: on random fields the energy from the sites and from the links agree to all twelve digits printed, and
so do the three components of the momentum.

static, in units of M1 M2 / r (M = 1.0876):
  second body at   zeroth count   xy        xz        yz        xx - yy (two apart)   yy - zz (two apart)
  (12, 12, 0)      +0.8314        -0.4584   0.0000    0.0000     0.0000               -0.4363
  (16, 0, 0)       +0.8392         0.0000   0.0000    0.0000    -0.8907                0.0000
  (10, 10, 10)     +0.8286        -0.3079  -0.3079   -0.3079     0.0000                0.0000
  The xx, yy and zz parts of the second count over single links all equal the zeroth count, as said.

S2 failed as written, and so did the sizes in S3 and S4; the zeros, the signs and the pattern held exactly.
Two mistakes in my predictions, found by repeating the sums with an exact 1/r field and by integrating the
continuum stress directly:
- The energy the two fields share converges slowly; cut at 100 sites it is 1 - r/100 of M1 M2 / r: 0.830, 0.840,
  0.827 expected, 0.831, 0.839, 0.829 measured. I had only checked that the stress parts converge fast.
- My values were for point bodies. For bodies of width sigma the stress between them has a further term from
  each body's extent in the other's field, 6 sigma^2 / r^2 of the point value. For sigma = 2:
    (12, 12, 0)    xy expected -0.5 x (1 - 0.0833) = -0.4583   measured -0.4584
    (10, 10, 10)   -0.3333 x (1 - 0.08) = -0.3067              measured -0.3079
    (16, 0, 0)     xx - yy expected -(1 - 0.094) = -0.906      measured -0.891 (from neighbours two apart)
    (12, 12, 0)    yy - zz expected -0.4583                    measured -0.436 (from neighbours two apart)
  (A softened 1/r field, 1/sqrt(r^2 + a^2), has a body with long tails and loses more: 8%, 3%, 1% at a = 2, 1,
  0.5 in the continuum integral; the link sum gives the same to 0.7%.)

Summary of run 1027.
- The field's energy and momentum are sums over links of one non-negative amount, d^2, and of d^2 times the
  direction of the link. Identities.
- The same amount times the direction twice, summed, is the stress of the field for the three off-diagonal
  parts. Between two bodies at rest it is the stress of the force between them, to 0.02% and 0.4% in the two
  cases tried, once the bodies' width is counted. The two diagonal differences are not on single links; from
  neighbours two sites apart along an axis they come out to 2% and 5%.
- So the half that run 1026 found missing beyond m v_i v_j, the stress of the forces, is already in the model,
  on the links of the field. Energy, momentum and stress are the zeroth, first and second count over
  directions of one thing.
- Not in the model: carriers. The field U is made by the count of what is written. Nothing is made by the
  first count except the label, which is put in, and nothing by the second. And the first and second counts
  of the field itself are not sources of anything yet.
- Not done: the two identities in Lean; the local law (momentum density changes by the divergence of this
  stress) on the lattice; the same counts for a body that is a walk; any dynamics.
