# Run 2199: predictions (written before any computation, 9 Dec)

Aim: take the put-in lens of run 2198 (U = -lambda R/(r (r+R)^2)) out of the periodic-table result by deriving the
atom's field: the nucleus's 1/r (net's kernel, CRY-1246/CRY-1984), filling by count (exclusion; Cl(10) CAR only,
CRY-162/CRY-426; QUA-102 and MAT-007 open), screening by Thomas-Fermi (density from phase-space count, field from
Poisson). Then levels for Z = 1..120 and the Mercator reading.

Things known from memory (flagged, not checked): chi'(0) = -1.588071; b = 0.8853 Z^(-1/3) = (9 pi^2/128)^(1/3) Z^(-1/3);
Sommerfeld's tail chi -> 144/x^3; Tietz (1956) chi_T = 1/(1 + a x)^2 with a about 0.536; Latter (1955) cut
V = min(-Z chi/r, -1/r); Fermi's estimate that l first appears at Z about 0.155 (2l+1)^3 (5, 21, 58 for p, d, f);
the ground configurations and the exception list (Cr, Cu, Nb, Mo, Ru, Rh, Pd, Ag, La, Ce, Gd, Pt, Au, Ac, Th, Pa, U,
Np, Cm, Lr).

A point seen while planning (by hand, before computing): Tietz's form is the run-2198 lens exactly.
-Z chi_T(r/b)/r = -Z R^2/(r (r+R)^2) with R = b/a, so in atomic units (u'' = [l(l+1)/r^2 + 2V - 2E] u) the coupling
of 2198 is lambda = 2 Z R = (2 * 0.8853 / a) Z^(2/3). And the neutral Thomas-Fermi atom has chemical potential
mu = 0, so the orbitals being filled are the ones at E = 0: the zero-energy (Sturmian) question of 2198 is the
question TF asks. Also x/(1 + a x)^2 = (1/(4a)) sech^2(ln(a x)/2): Tietz is exactly the modem's sech^2 in Mercator's
ln x with width 2 (the mu = 1/2 of 2198).

## Predictions

P1 (90 %). Shooting / BVP reproduces chi'(0) = -1.58807 to 5 digits.

P2 (70 %). Tietz with its best a (about 0.53 to 0.55) is within 10 % of TF for x <= 10 (where most of the charge sits),
but the tails differ (Tietz 1/(a^2 x^2), TF 144/x^3), so the relative deviation grows without bound at large x;
the a fixed by chi'(0) (a = 0.794) is much worse in the middle.

P3 (60 %). TF zero-energy thresholds: the universal Sturmian problem -u'' + l(l+1)u/x^2 = g chi(x) u/x has
thresholds g_c(n, l), Z_c = (g_c / (2 * 0.8853))^(3/2). The first p, d, f appear near Z = 5, 21, 58 (within 30 %).
The thresholds cluster by n + l but are not exactly degenerate; the order of the first 19 subshells (to 7p) matches
Madelung's in all but 2 to 4 places, the misses at the 4f/5d/6s and 5f/6d/7s groups.

P4 (60 %). Energy filling in TF + Latter tail, Z = 1..120: the closures 2, 10, 18, 36, 54, 86 are reproduced
(new period starts with an s after them); 118 likely. Configurations differ from Madelung's at 10 to 25 values of Z,
concentrated in the 3d, 4d, 4f, 5f rows (in a fixed potential the filling is whole subshells in sequence, so the
one-s-electron exceptions Cr, Cu, Nb, Mo, Ru, Rh, Pd, Ag, Pt, Au cannot be reproduced in principle); a few f/d swaps
(La, Ac, Th, Gd-type) may come out right by order alone.

P5 (70 %). Mercator: x chi(x) against t = ln x is a one-hump well, asymmetric (rises like e^t, falls like e^(-2t));
the best sech^2((t - t0)/w) fit misses by 10 to 20 % of the peak, mostly on the far side; Tietz is exactly sech^2
with w = 2 (by hand).

P6 (50 %). The quantum count of bound states of the bare TF potential, N(Z) = sum over Z_c < Z of 2(2l+1), tracks Z
within 20 % for Z > 20 (semiclassically the TF count is Z exactly).
