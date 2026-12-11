# Run 1147: six cells with link lengths from a rule: which rule the lattice needs

Run 1139: with links measured along true straightest paths the fifteenth
link's disagreement is the curvature; with the cheap rule (metric at the middle of the link) it is off by a
steady 17 to 20%. Run 1135: sums of gaps over many solids are right with a cheap rule; single gaps are not.

Why (by hand): a link of size s has squared length of order s^2; the curvature shows at order s^4. Any rule from
the shares at the two ends (or the middle) alone is wrong at order s^4 too, by terms with second differences
and squared slopes of the ruler: the same size as what is to be read. In sums these wrong terms cancel; in a
single six they do not.
The straightest path's squared length to that order, about the middle m of the link, D the step between its ends:
   sigma = g_ab(m) D^a D^b + (1/12) [ (1/2) d_c d_d g_ab - g_ef Gamma^e_ab Gamma^f_cd ] D^a D^b D^c D^d.
(Checked by hand in one direction, g = f^2: gives f f''/12, right; and where the slopes vanish at m it gives
nothing, right.) The first part of the bracket is the second difference of the ruler along the link, the second
is squared slopes: both are differences between neighbouring cells.

Setup as run 1139: exact one-body field, m = 1, point (6, 5, 4), six events at sizes s = 1, 0.5, 0.25.
Rules: (a) middle of the link; (b) mean of the two ends; (c) length of the straight line in the lattice's own
labelling (the second-difference part only, no squared slopes); (e) the full rule above with exact slopes;
(f) the full rule with slopes and second differences taken as differences over the link's own size.

## Predictions (before the run)
K1. Rule (e) gives each link's squared length to order s^6: its worst miss against the true straightest path, as a
    fraction of the link, falls by about 16 per halving of s.
K2. With rule (e) the fifteenth link's disagreement over the true one is within 5% of 1 at s = 0.5 and closer
    at 0.25.
K3. Rules (a), (b), (c) each miss by their own steady fraction, not improving. (c) shows that the second
    difference alone is not enough: the squared slopes are needed.
K4. Rule (f), differences in place of slopes, also goes to 1, more slowly than (e).

## Results (rule1147.py)
                                  disagreement over the true one, s = 1, 0.5, 0.25     worst miss of a link (of itself)
(a) middle of the link             1.204   1.178   1.165                                3.8e-3  9.7e-4  2.5e-4
(b) mean of the two ends          -0.551  -0.576  -0.590   (wrong sign)                 6.6e-3  1.7e-3  4.2e-4
(c) second difference only         0.611   0.591   0.579                                3.4e-4  8.8e-5  2.2e-5
(e) full rule, exact slopes        0.9940  0.9985  0.9996                               2.0e-6  1.2e-7  6.8e-9
(f) full rule, differences         1.192   1.051   1.013                                7.7e-5  5.4e-6  3.5e-7
K1. Held: (e)'s link miss falls by 17.5 and 17 per halving.
K2. Held, with room: 0.6%, 0.15%, 0.04% from 1.
K3. Held: (a), (b), (c) each steady at its own figure; (b) even has the wrong sign; (c) is 40% short.
K4. Held: (f) goes 19%, 5%, 1.3% from 1.

## What it means
A single six on the lattice can read the curvature, if a link's length is taken from more than its two ends:
the ruler at the middle, plus a twelfth of [half the second difference of the ruler along the link, less the
squared slopes]. Both corrections are differences between neighbouring cells, and with differences taken over
the link's own size the reading goes to the right figure as the six shrink against the field's scale.
A rule from the two ends alone cannot do it, whatever mean is used: its error is of the size of what is read.
That is why sums over many solids were right in run 1135 and single gaps were not.
Limits: one field (one body, outside it), one six, three sizes. The expansion of the squared length is by hand
(checked in one direction and against the true paths here), not Lean. The events are still placed by straightest
paths from the centre; only the links between them use the rule. Not done: the cubic lattice of solids redone
with this rule, cell by cell (run 1135's sums and single gaps); inside matter; links in time on a moving field.
