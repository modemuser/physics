# Run 1146: two labellings for a source near at hand

Run 1144 reconciled paper III's labelling (all ten obey the wave rule) with
the count-down's (shares obey the plain rule at each instant) for waves far from sources. Left open: a source
near at hand.

First order in the field throughout. Write the first-order part of the ten as: clock part h_00 = a, ruler part
h_ij = b delta_ij (alike in all directions), flow part h_0i = f_i. In paper one's shares b = 2U, a = 2U.

## By hand, before the algebra
For such an h the linearised equations are, exactly,
   R_00 = (1/2) [ 2 d_t (div f) - lap a - 3 d_t^2 b ],
   R_0i = (1/2) [ -2 d_i d_t b + d_i (div f) - lap f_i ].
So outside matter:
 - the mixed ones see only the curl of the flow (a gradient added to f drops out): run 1143's statement;
 - the clock part a obeys the plain rule at each instant exactly when  div f = (3/2) d_t b  (up to a part
   constant in time), i.e. div f = 3 dU/dt. With another divergence the clock obeys something else.
The count-down's labelling is therefore: space alike in all directions AND div f = 3 dU/dt.
Paper III's labelling has div f = 4 dU/dt (f = -4V, div V = -dU/dt), and its clock then obeys
lap a = 2 d_t^2 U: the slow-motion form of the wave rule.
The two differ by a relabelling of time alone, xi_0 = (1/2) d_t X with lap X = 2U (for point bodies X = sum M r).

## Predictions for one body in arbitrary slow motion along z, position zeta(t), U = M/r, V = M zeta' z^/r
N1. The two identities above hold for general a, b, f (computer algebra; then Lean).
N2. Paper III's fields, a = 2U + M d_t^2 r, b = 2U, f = -4V: R_00 = 0 and R_0i = 0 outside the body, exactly,
    for any zeta(t). The clock contains the body's acceleration zeta''.
N3. After xi_0 = (1/2) M d_t r: a' = 2U exactly (no acceleration in it: the clock follows where the body is),
    b' = b, f' = -(7/2) V - (1/2) W with W_i = M (v.n) n_i / r; div f' = 3 dU/dt; R_00 = 0, R_0i = 0 still.
N4. Control: the count-down's clock a = 2U with paper III's flow f = -4V does NOT satisfy R_00 = 0 once the
    body accelerates or moves (R_00 = d_t^2 U, not zero): the two labellings cannot be mixed.

## Results (near1146.py exact; NearSource.lean)
N1. Held: both identities, to zero. Lean: ricci2_00_share, ricci2_0i_share.
N2. Held: paper III's fields: R_00 = 0, R_0i = 0 for any zeta(t); its clock contains zeta''.
N3. Held: clock - 2U = 0, no acceleration in it; flow + (7/2)V + (1/2)W = 0; div f' = 3 dU/dt; equations hold.
N4. Held: mixing leaves R_00 = d_t^2 U exactly.
Lean also: clock_plain_iff, time_relabel_share, same_source_relabelled.

## What it means
The count-down's labelling is pinned down: space alike in all directions and the flow's divergence three times
the field's rate. Paper III's is four times. One relabelling of time takes one to the other for a body in any slow
motion; the clock stops holding the acceleration and the flow becomes -(7/2)V - (1/2)W.
Correction: run 1143 and the ladder paper said the shares obey the plain rule at each instant, without the
condition on the flow. With the condition it is right; without it, it is not a statement.
Not shown: several bodies in motion (the same algebra should add, since all is first order, but it is not run);
anything beyond first order in the field; the lattice.
