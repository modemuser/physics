# Run 1123: the term in field times flow that the flow's rule lacks (2026-11-20)

 and while I worked.

Two exact fields of one body are in hand, each to first order in the motion and at every strength:
 (boost, run 1121)   a body moving at V:   g_0i = -(L^2 - N^2) V_i                    = -4 U V_i (1 - U/8 + ...)
 (turning, `labels_per_node_drag`, `hartle_holds`)  dragging rate 2J/R^3 with R = r L the areal radius, so
                      g_0i = -(2J/R^3) L^2 (z x x)_i = -4 F_i / L,  F = J x x / 2r^3   = -4 F_i (1 - U + ...)
   (the paper's "reading per node", c = -1).
First order: G = -4 F with F harmonic (F = U V, or J x x / 2r^3). Second order: what must a rule
   lap G_i + a (g.grad) G_i + b g_j d_i G_j + c g_i d_j G_j + d G_j H_ji = 0     (g = grad U, H its second slopes)
have for BOTH to solve it to second order outside the body?
By hand. A link weight alone (b = c = d = 0) cannot do it: the boost asks a = 1/4, the turning body a = 2.
With all four:  a = 1/4,  b - d = 7/2,  c = d - b = -7/2,  d free. The d part is d_i (g.G), a gradient, i.e. a
relabelling. So, up to a relabelling,
   lap G + (15/4) (g.grad) G + (7/2) [ g x (curl G) ] - (7/2) g (div G) = 0 :
a link weight, a divergence term, and (7/2) grad U x curl G: a slope crossed with a curl, the form of paper
III's pair term R_0i = 8 (grad U x (curl F)).
The numbers 1/4 and 7/2 belong to the variable G = g_0i; in another variable (the offsets, or per node) the
link-weight part changes and the 7/2 does not (by hand).

## Prediction
M1. Numerically, at 40 digits, for both exact fields: the left side with a = 1/4, b = 7/2, c = -7/2, d = 0,
    divided by M^2, goes to zero in proportion to M (it is of third order), at masses 0.1, 0.05, 0.025; and
    with b = c = 0 (link weight alone, either a) it does not for at least one of the two.

## Results (term1123.py; residual of the rule divided by M^2, at M = 0.1, 0.05, 0.025; 40 digits)
   a = 1/4, b = 7/2, c = -7/2, d = 0:   moving body 5.8e-2, 3.0e-2, 1.5e-2;   turning body 1.7e-2, 8.7e-3, 4.5e-3
   link weight alone, a = 1/4:           moving body the same (falls);         turning body 0.31, 0.32, 0.33
   link weight alone, a = 2:             moving body 0.68, 0.65, 0.64;         turning body 7.5e-3, 4.0e-3, 2.1e-3
   nothing added:                        moving body 0.03, 0.06, 0.07;         turning body 0.35, 0.37, 0.38
   with d = 2 as well:                   moving body 2.0, 2.0, 2.0 (a gradient is left, as it should be: not
                                         zero, but a relabelling);              turning body unchanged
M1. Held: with all three terms the residual over M^2 halves with M for both fields (third order). A link
    weight alone serves one field or the other, not both.

## What it means
Our bet holds. The moving body by itself would be satisfied by a link weight for the flow. It is the
turning body, the 2J/R^3 of the Lean crystal, that asks for more, and what it asks for is
(7/2) grad U x curl G: a slope crossed with a curl. That is the form paper III found as the pair term of a
turning body next to a mass, R_0i = 8 (grad U x (curl F)), and called "the momentum of a field".
So the term in field times flow that the lattice's flow lacks is, for the mixed part G of the field,
   a link weight (15/4)(g.grad)G, a term -(7/2) g (div G), and (7/2) g x curl G,   up to a relabelling.
Limits: fixed from two exact fields of ONE body; a term that vanishes on both would not show. The numbers
belong to the variable G = g_0i. Not compared in detail with the paper's 8 (another variable and gauge).
Not built on the lattice. Not in Lean.
