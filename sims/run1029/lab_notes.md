# Run 1029: the gap: the local law, and the two diagonal parts of the stress (2026-11-18)

Probing, as runs 1027 and 1028. Nothing adopted.

## By hand, before any run

What is on a link moves. d(x, e) at t + 1/2 is U(t+1, x) - U(t, x + e). Call it the mover that left x at step
t towards x + e. One step later it arrives at x + e. At a site, at step t, eight movers arrive, one from each
neighbour, and eight leave, one back to each neighbour. With `in_e` the one that came from x + e and `out_e`
the one that goes back there, the rule in time says exactly

    out_e = 2 x (mean of the eight arrivals) - in_e          (empty space).

This is the walk of section 3.3 of paper II: "what arrives at a node leaves as twice the mean of the node
minus itself". So the link amounts of run 1027 are the squares of that walk's amplitudes, in empty space; the
walk is the same thing as the rule, read on the links.
- Energy. The eight that leave carry what the eight that arrived carried, sum of squares, at every site and
  every step. Energy is kept site by site.
- Momentum. A mover carries e d^2, along its link. At a site the momentum is NOT kept: the eight that leave
  carry more than the eight that arrived by

      push(x) = (1/16g) sum_e e (U(t, x + e) - avg U(t, x))^2,

  the spread of the field among the eight neighbours, counted with direction (exact; two lines). Summed over
  all sites the pushes cancel (that is the conservation of the field's momentum, `field_mom`).
- So the stress has two parts. What the movers carry along the links: the second count of run 1027, which has
  the three off-diagonal parts and the same amount on each diagonal place. And what the sites hand over, the
  push. For smooth fields the push along x is (1/2g) d/dx [ (dU/dy)^2 + (dU/dz)^2 ]: the divergence of a stress
  on the diagonal, -(1/2g) (|grad U|^2 - (dU/dx_i)^2). Together they are the stress of the field in full.
- Where the diagonal part sits. Along x, the push compares the four neighbours in front (e_x = +1) with the
  four behind. The spread of the field among four such neighbours, a square of side two across the axis, is
  (dU/dy)^2 + (dU/dz)^2 times four. So the two diagonal differences are on squares of four sites: links hold
  energy, momentum and the off-diagonal stress; squares hold the rest.

## The run. `local1029.py`

  identity  random fields on a small periodic lattice, one step of the rule: at every site, energy out against
            energy in, and momentum out minus in against the push; the sum of the pushes
  smooth    a smooth field: the push against (1/2g) d/dx_i of the transverse gradient squared
  static    the two bodies of run 1027: the diagonal differences of the stress between them, from squares

Predictions, written before the runs.
G1. identity: energy kept at every site to rounding; momentum out minus in equals the push at every site to
    rounding; the pushes sum to zero to rounding.
G2. smooth (a Gaussian bump 12 sites wide): push within 2% of the continuum expression where it is large.
G3. static, from squares, in units of M1 M2 / r, with the bodies' width counted (factor 1 - 6 sigma^2 / r^2):
    second body at (16, 0, 0): xx - yy = -0.906 to 1%, yy - zz = 0; at (12, 12, 0): xx - yy = 0,
    yy - zz = -0.458 to 1%; at (10, 10, 10): both 0. (From neighbours two apart run 1027 had -0.891 and -0.436.)

## Results (`res_identity.json`, `res_smooth.json`, `res_static.json`)

G1 held. On random fields, at every site: energy out equals energy in to 3e-16; momentum out minus momentum in
equals the push to 5e-16; the pushes sum to zero over the lattice.
G2 held. Smooth bump: push over (1/2g) d/dx_i [transverse gradient squared] = 1.002, 1.019, 0.994 along x, y, z.
G3 held but for one bound. From squares, in units of M1 M2 / r:
    second body at (12, 12, 0):   yy - zz -0.4582 (expected -0.4583), xx - yy 0
    second body at (16, 0, 0):    xx - yy -0.8940 (expected -0.9062; 1.3% low, I had said 1%), yy - zz 0
    second body at (24, 0, 0):    xx - yy -0.9516 (expected -0.9583; 0.7% low)
    second body at (10, 10, 10):  both 0
  (Run 1027, from neighbours two apart: -0.891 and -0.436.)

Summary of run 1029.
- The amounts on the links are movers: each goes one link per step, and at every site the eight arrivals
  leave as twice their mean minus themselves. That is the walk of section 3.3 of paper II, which is the rule
  in time read on the links. (Empty space; at a matter site what is written adds to the eight that leave.)
- Energy is kept at every site and every step.
- Momentum is carried along links and changed at sites by the push,
  (1/16g) sum_e e (U(t, x+e) - avg U(t, x))^2. The pushes cancel over the lattice.
- The stress in full = what the movers carry (the second count over links: the three off-diagonal parts and
  an equal amount on each diagonal place) + what the sites hand over (a diagonal part that sits on squares of
  four neighbours across an axis). From the squares the two diagonal differences between two bodies come out
  to 0.02%, 0.7% and 1.3%.
- So links (two sites) hold energy, momentum and three parts of the stress; squares (four sites) hold the
  other two; nothing else is needed.

## Formulas to tie down, added to F1-F7 of run 1028

F3'. (replaces F3) At every site: out_e = 2 mean(in) - in_e; sum of out^2 = sum of in^2;
     sum_e e out_e^2 + sum_e e in_e^2 = (1/2) ... exactly: momentum out - momentum in
     = (1/16g) sum_e e (U(t, x+e) - avg U(t, x))^2.
F8.  The spread of the field among the four neighbours in front of a site along an axis, and the four behind,
     is the diagonal part of the stress: for smooth fields 4 [(grad U)^2 - (dU/dx_i)^2] each.
