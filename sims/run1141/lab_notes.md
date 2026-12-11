# Run 1141: counting down from the solids to the two shares



Counting first. n cells in a world of d directions have n(n-1)/2 links; d+1 cells have exactly as many links as a
ruler-and-clock table of d directions has entries (1, 3, 6, 10 for d = 1, 2, 3, 4); one cell more is the first
that can disagree, by exactly one number; in general (n-d)(n-d-1)/2 disagreements. Taking a cell away takes away
its n-1 links: 10 = 6 + 4 (clock, three of flow), 6 = 3 + 3, 3 = 1 + 2, 1 = 0 + 1.

Then the content. Top: solids close up outside matter (ten link equations a solid). Count down to paper I's cell,
which keeps two of the ten: the clock N and one ruler L, alike in all directions, steady, no flow. Written with
the two shares, N = alpha/omega, L = (2 omega)^2 (run 1129: psi = 2 omega, N psi = 2 alpha).

## Predictions (worked out by hand before the computer algebra)
D1. The ten equations become, exactly, for any alpha(x), omega(x):
    - the two that are alike in all directions hold exactly when lap(alpha) = 0 and lap(omega) = 0 (each share
      obeys the plain rule; nothing else enters them);
    - the five-number part that is not alike in all directions is
        R_ij (trace removed) = - E_ij / (alpha omega),
        E_ij = trace-free part of [ alpha d_i d_j omega + omega d_i d_j alpha - 3 (d_i alpha d_j omega + d_j alpha d_i omega) ]
             = trace-free part of [ d_i d_j (alpha omega) - 4 (d_i alpha d_j omega + d_j alpha d_i omega) ];
    - the three mixed (flow) equations hold identically.
D2. One body, alpha = (1-u)/2, omega = (1+u)/2, u = m/2r: E_ij = 0 identically.
D3. Two bodies, each share a sum over the bodies (run 1129's free pair): E_ij is not zero: this is the piece the
    two shares cannot carry, the room the six lengths and tilts are for. With one u for both shares it reads
    E = trace-free [ 2 d_i u d_j u - d_i d_j (u^2)/4 ]: a relabelling plus a product of gradients, the same form
    as the tensor count's source (d_i U d_j U with U = 2u gives 1/2 d_i U d_j U).

## Results (down1141.py, exact computer algebra; CountDown.lean for the counting and the algebra)
D1. Held exactly, for any alpha(x), omega(x). The two alike in all directions:
      R_tt = alpha (omega lap alpha - alpha lap omega) / (16 omega^7),
      trace of the space part = -(omega lap alpha + 7 alpha lap omega) / (alpha omega);
    both vanish exactly when both laplacians do (Lean: shares_plain). Mixed ones: 0, 0, 0. Five-number part as
    predicted, both forms.
D2. Held: one body, E = 0 identically.
D3. Held: two bodies with one u: E not zero (entries up to 1.9e-4 at the test point), and equal to
    tracefree[2 du du - dd(u^2)/4] exactly.

## What it means
Counting down from the solids, paper I's cell is what is left when five of the ten are set aside: each share
obeys the plain rule, and the flow's three ask nothing. The five set aside are not free to ignore: they vanish
for one body and not for two, and their form is a relabelling plus the product of the two shares' slopes, which
is the form of the tensor count's source. Symmetric in alpha and omega.
Limits: the curvature is by computer algebra, not Lean. Not checked: that E reproduces paper III's -4 chi in size
and sign (only the form). Steady fields without flow only. The body (two cells) and the field (three) are not
yet counted down from the top.
