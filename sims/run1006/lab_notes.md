# Run 1006: balls with matter on every site (box W32) (2026-11-16)

Paper I's clump section (run 969) has matter on the even sites only, in units of two sites. Here the same
measurements with matter on sites of either kind, lengths in sites.

## Method

Source system as in run 934 and `Half.lean`: (eps I + G_SS) Q = 2, eps = (1 - k)/k, with G the Green's function of
the always-move walk between any two sites. Even site i at 2i, odd site j at 2j + 1. Between two even or two odd
sites G = Gz(index difference) (run 969's table); between an even and an odd site G is the mean of Gz over the eight
corners, because G(x) = mean of G over the neighbours of x for x != 0. So with V = Gz * Q on each grid,
U_even = V_even + up(V_odd), U_odd = down(V_even) + V_odd. Two FFT convolutions per product; preconditioned CG as in
run 969 with B = I - (mean over the eight neighbours) on the matter; the core by Jacobi, w = mean(w)/(1 + c) with
c = k/(1 - k), from the boundary layer inward. M = (2/pi) sum Q.

Checks before the sweep: one site and two adjacent sites against the proven values 2/(1 + G0) and 1/G0; a small ball
against a dense solve.

## Predictions (written before the sweep)

1. The gap at the centre falls as e^(-a R) with R in sites. The proven bound gives a >= 0.69, 2.3, 4.6 per site for
   k = 0.5, 0.9, 0.99 (`Depth.gap_deep`). With matter on even sites only the measured rates were 1.7, 3.2, 4.9 per two
   sites, that is 0.85, 1.6, 2.45 per site. With matter on every site a tick meets matter at every step instead of
   every second step, so I expect about twice those: 1.5 to 1.9, 3 to 3.4, 4.7 to 5.1 per site.
2. The mass approaches 2 (R + c) with c between 0 and 1.5 sites: the surface sits at r = M/2.
3. The outermost layer writes most of the bits; the share should be above the even-site values (92%, 99%, 99.9%)
   because the layer is denser.
4. Outside, the field is M/r to 1e-6 or better beyond four radii.
5. kappa M tends to 1/4. A cube has M/L near 1.3214 (twice the capacitance of a cube, a continuum number).

## Results

Checks (`balls1006.py check`): one site Q = 0.83569978 (proven 0.835699781), two adjacent sites 0.71777001 each
(proven 0.717770011); a ball of radius 7 against a dense solve: Q to 1.4e-14, gap 6.176831e-4 both ways.

Sweep (`results/summary.txt`, 33 balls with R = 8 to 256 sites, 6 cubes; the largest ball has 17.6 million matter
sites and took 13 minutes):

| | k = 0.5 | k = 0.9 | k = 0.99 |
| --- | --- | --- | --- |
| rate a of the gap, per site (large R) | 1.23 | 2.44 | 3.84 |
| bound for the cube inside the ball, -ln(1 - k)/sqrt 3 | 0.40 | 1.33 | 2.66 |
| gap at R = 256 | 1.7e-137 | 2.4e-272 | below 1e-323 (8.4e-323 at R = 192) |
| share of the outermost layer | 0.840 | 0.975 | 0.998 |
| M/2 - R at R = 256 | -0.88 | -0.59 | -0.54 |
| kappa M at R = 256 | 0.249997 | 0.249998 | 0.249999 |
| largest deviation from M/r beyond 4 radii, R = 256 | 1.3e-7 | 4.1e-7 | 4.8e-7 |
| the same near the surface (r < 1.2 r_s) | 8.5e-4 | 9.0e-4 | 9.1e-4 |

Cubes, M/L for L = 24, 48, 96: k = 0.5: 1.295, 1.307, 1.313; k = 0.99: 1.332, 1.326, 1.323. Textbook 1.3214.
Sites in the outermost layer: 76466 at R = 128, 307166 at R = 256, a factor 4.02; M doubles.

Against the predictions:
1. Wrong. The rates are 1.23, 2.44, 3.84 per site, not 1.5-1.9, 3-3.4, 4.7-5.1. They are about 1.5 times the
   even-site rates per site, not twice. I also compared with the wrong bound: a ball of radius R holds a cube of
   half-width R/sqrt 3, so the proven rate in R is -ln(1 - k)/sqrt 3, which the measured rates exceed.
2. Wrong in sign. M approaches 2(R - c) with c = 0.9, 0.6, 0.5 sites: the surface sits just inside the outermost
   sites, not outside them.
3. Wrong. The outermost layer's share is lower than with matter on the even sites (84%, 97.5%, 99.8% against 92%,
   99%, 99.9%): a layer of sites with a neighbour outside is thinner than a layer of the two-step picture.
4. Held for R >= 128 (below 1e-6 beyond four radii); smaller balls show the lattice term.
5. Held: kappa M = 0.25000 to five digits; cubes approach 1.3214 from both sides.

Paper I's clump section and figure 3 now use these numbers. Run 969 stays in the repository as the earlier
computation with matter on the even sites.
