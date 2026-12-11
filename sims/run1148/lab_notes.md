# Run 1148: the lattice of solids redone cell by cell with the link rule of run 1147

Run 1135 (ball1135.py): cubic lattice 32^3 cut into solids of four cells, a ball of
mass 1.2 and radius 4 with its exact field, link length = step x psi at one end x psi at the other. Sums of gaps
came out right; single gaps did not mean anything. Run 1147: a single six needs a link rule that uses neighbours.

Three link rules here, squared length sigma of a link with step D, ruler squared Lsq = psi^4:
  prod : (|D| psi_i psi_j)^2                                                              (run 1135's)
  full : Lsq(m)|D|^2 + (1/12)[ (1/2)|D|^2 (D.grad)^2 Lsq - |D|^4 |grad Lsq|^2 / (4 Lsq) ]  at the middle m, exact slopes
  latt : (1/2)(Lsq_i + Lsq_j)|D|^2 - (1/12)|D|^2 (second difference of Lsq along the link, from the two cells
         beyond its ends) - |D|^4 (mean over the two ends of |grad Lsq|^2 / Lsq, slopes from neighbouring cells) / 48
         : cell values only.
(The full rule above is run 1147's formula for a ruler alike in all directions; the squared-slopes term reduces
to |D|^4 |grad Lsq|^2 / 4 Lsq.)

Cell reading, new: from the gaps eps_d round the seven kinds of link d at a cell, with lengths l_d,
   T^ab = - sum_d eps_d d^a d^b / l_d      (each link shared out over the cubes it borders),
which should be the six numbers G^ab sqrt(g) of space's curvature at the cube's centre (from how the sum of
gap x length changes when the lengths change). Its trace is run 1135's sum; the other five are new.
Outside the ball the trace is zero and the five are the tide of the body, of order m/r^3.

## Predictions (before the run)
Q0. Flat space: all gaps zero to 1e-12 for all three rules.
Q1. Sums as in run 1135 (gaps within 5.5 cells over 8 pi sum(psi rho); between 5.5 and 13 cells as a fraction of
    that): the three rules agree with each other within 2%. The sums never needed the better rule.
Q2. Single gaps between 7 and 12 cells: the old rule's differ from the full rule's by more than 20% of the
    full rule's size (rms); the lattice-only rule's by less than 10%.
Q3. The six numbers at a cell, between 7 and 12 cells, against the exact field's G^ab sqrt(g) at the cube's
    centre (rms of the difference over rms of the exact, all six entries): full rule under 10%, lattice-only
    under 15%, old rule over 30%.

## First pass: my fault
The "prod" rule squared its link length twice (sum within 5.5 cells 2.76 where run 1135 had 1.06). One line
fixed; rerun. The other two rules were unaffected.

## Results (cells1148.py, second pass)
Q0. Held: flat space closes to 2e-15 for all three rules.
Q1. Held: gaps within 5.5 cells over 8 pi sum(psi rho): prod 1.0589, full 1.0610, latt 1.0571; between 5.5 and
    13 cells +0.48%, +0.26%, +0.64% of the inner total.
Q2. Half held. Single gaps between 7 and 12 cells: prod differs from full by 57.9% of the full rule's rms (said
    over 20%: held). latt differs by 20.3% (said under 10%: FAILED).
Q3. FAILED for the old rule, held for the others. The six numbers at a cell against the exact field's, rms
    difference over rms: prod 2.5%, full 2.5%, latt 2.8% (nearer shell 2.8, 2.7, 3.1%; farther 1.6, 1.6, 1.7%).
    Off-diagonal entries over the exact ones: 0.997, 0.999, 0.999. I had said the old rule would be over 30% off.
    It is as good as the full rule.

## What it means
The cell's reading does not need the better link rule. Single gaps under the cheap rule differ from the true
ones by more than half their size, and still the combination a cell forms from its seven kinds of link,
  T^ab = - sum eps d^a d^b / l,
gives all six numbers of space's curvature there, to 2.5%, falling with distance from the ball (the cells'
coarseness against the field). The errors of the single gaps cancel inside one cell, not only in sums over
regions. So:
  - one six, or one gap, read alone: needs the link rule of run 1147;
  - a cell's six numbers: any sensible rule from the two ends will do.
Outside the ball the trace of the six is zero and the other five are the body's tide; the five are read right.
I do not have the reason in hand; my guess is that a rule's error changes the sum of gap x length only by
something that adds to nothing over a cell, so its slope in the lengths, which is T, is untouched.
Limits: space at one instant, one ball, one lattice size, 7 to 12 cells out; the relation T = G sqrt(g) is by
hand (from how sum(gap x length) changes with the lengths), not Lean; inside the ball not compared; links in
time not done.
