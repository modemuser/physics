# Run 1106: the body's lengths: a tilt with the cell's parity sign (2026-11-20; probing)



By hand: the lengths the count asks for only shorten (T = -4 chi is a positive sum of one-direction parts,
run 1096), K_aa = 1 - T_aa. Run 1087: an axis is shortened by the spread of its direction. Candidate: the
frame's tilt of each part of the move, taken with the sign s of the cell's parity: n_a = e_a cos(d_a) +
s sin(d_a) u_a. Its mean over the two parities is e_a cos(d_a): no shear, length cos^2(d_a). Together with
the plain tilts (no sign): angle f_a + s d_a.

Single waves (run 1086's code; the two steps of a pair take s = -1, +1).

## Predictions
H1. Light, odd tilts only (0.3, 0.2, 0.1): table = cos^2(dwell) diag(cos^2 d_a), off-diagonal 0, to 1e-6;
    spin states together (1e-12).
H2. With mass 0.3 and a direction on: spin states still together (1e-12); rest energy unchanged (1e-12);
    table = the law's factor times cos^2(dwell)(cos^2(mu) Nbar Nbar^T - direction's part), Nbar the mean
    frame.
H3. Plain and odd tilts together: table from the mean frame Nbar (rows e_a turned by f_a, shortened by
    cos d_a), 1e-6.
H4. 10 random shortening rulers (three slowings 2 to 20% about random axes): solved by dwell + three plain
    tilts + three odd tilts, no direction; light shows the wanted table to 1e-6; spin states together.
Unsure of all four: an alternating direction split the spin states (run 1094).

## Results
H1. FAILED: lengths roughly right (0.862, 0.904, 0.930 against 0.857, 0.902, 0.929; off 5e-3) but the spin
    states are apart by 0.3.
H2. FAILED: rest energy unchanged (0), table off 9e-4, spin states apart 0.3.
H3. FAILED: off 5e-3, spin states apart 0.3.
H4. Tables: 10 of 10 matched (4e-6); every solution splits (0.1 to 0.3). FAILED.
A tilt that alternates with the parity splits the spin states, like every alternating thing tried
(runs 1094, 1098). Smooth changes over four cells or more do not (run 1087).

## Follow-up: the recipe at one site (prediction)
Run 1086 (J3): dwell + three tilts + one direction read any shortening ruler at one site, no split (the
law). Missing was the rule that shares a given table among them. By hand, with K = cos^2(dwell) (1 - T):
   dwell: already set by the field (the alpha/omega ruler); not free.
   direction: v_a = +-sqrt(T_aa) (possible because T is positive); b = N^-1 v, sin(beta) = |b|.
   tilts: the frame's products n_a.n_b = -T_ab + v_a v_b (a != b).
For T = t t^T (one part) v = t and all tilts vanish. For several parts the tilts are the spread
T_ab - v_a v_b that one direction misses (Cauchy-Schwarz: zero only if the parts are along each other).
Free: the signs of the v_a (four patterns).
K1. 20 random positive T (sums of three one-direction parts, entries up to 0.1), dwell 0.25: the recipe's
    dwell, frame and direction give light the table cos^2(dwell)(1 - T) to 1e-6 in the exact wave model,
    for every sign pattern; spin states together with mass 0.3 (1e-12).
K2. T of one part: tilts all zero (1e-12) with the signs of t.

## Follow-up results
K1. Held: 20 random positive tables x 4 sign patterns: light's table = cos^2(dwell)(1 - T) to 1.6e-6 (the
    difference quotient's own error; my bound said 1e-6), spin states together with mass (2e-16).
    The four sign patterns all work; they differ in how much goes to the tilts (sum of the three tilts'
    sizes: least 0.045, largest 0.125 on average).
K2. Held: one part t: tilts exactly zero, direction along t with sin(size) = |t|, table to 9e-7.

## What it means
The body with mass reads the whole table at ONE site, lengths included, with what it already has: the
dwell (set by the field U), one direction (v_a = +-sqrt(T_aa)), and the frame's tilts carrying the spread
-T_ab + v_a v_b. No alternation, no new numbers. One body's part needs no tilts at all; tilts are exactly
what several parts add beyond one direction.
Not forced: the signs of the v_a (four patterns, all exact). A candidate rule (least tilt) is not adopted.
Open: this on the lattice with the six entries as fields (the body reading run 1104's table); that what
the body then writes is its stress (by hand it must be, since its phase depends on the fields only
through the table); Lean for the recipe (an algebraic identity).
