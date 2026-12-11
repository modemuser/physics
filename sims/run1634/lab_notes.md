# run1634: what mass does a link carrying a root get? (PF radii vs eigenphases vs the Toda mass matrix)

## Searched first
registry find "Toda mass Perron", "mark-weighted mirrors affine"; seen.py "Coxeter ring radius", "Zamolodchikov" (hits: CRY-295 etc. no record of the mark-weighted mass matrix; run 1630 has the ring radii = PF). Read runs 1630, 1622, 1614 helpers. Toda mass matrix / Kostant are known mathematics, tested here, no measurements.

## Tested
Roots, T_8 rings, b (run 1622/1630), delta=(2,3,4,6,5,4,3,2,1). Candidates per root (a)-(e); M2 = sum_{i=0..8} n_i alpha_i alpha_i^T (alpha_0 = -theta, n_0=1); identity M2 = 30 - sum n_i s_i; spectrum vs PF; e^T M2 e per root, ring average; overlap of M2 eigen-directions with Coxeter planes and rings; closed forms.

## Predictions (before running)
1. M2 eigenvalues sqrt proportional to PF (Toda); trace M2 = 2*30 = 60 so lambda_a = 60 pf_a^2/S, S = sum pf^2 = 70.477.
2. 2 sin(pi m/60) ratios do NOT match PF (ratio 6.9 vs 1.618).
3. e^T M2 e is not constant on a T_8 ring (M2 does not commute with T_8); its ring average is a mix, not r^2 or r.
4. e.b amplitude on a ring is proportional to r; eigenphases 2 pi m/30 give 1:7:11:13, not PF.
5. M2 eigenvectors are not the Coxeter-plane vectors; the overlap with rings is spread, not diagonal.
6. Verdict guess: a quadratic operator gives lambda ~ r^2, i.e. masses ~ r only as sqrt of eigenvalue; the mirror operator exists (exact) but is not tied to T_8's eigenphase.

## Results (run.py, results.json; mpmath 40 digits, sympy exact for M2)
1. Candidates per ring (ordered by r1, nodes 8,1,7,2,6,3,5,4): e.b ranges +-2,+-2,+-3,+-3,+-4,+-4,+-5,+-6; mean 0; <(e.b)^2> = 14/15, 34/15, 52/15, 74/15, 112/15, 132/15, 192/15, 290/15 (/(r1^2) = 16.4 .. 14.9, not constant). Fourier of e.b over a ring: m=1 amplitude = 5.4505 r1 exactly proportional to radius, plus smaller m=7,11,13 pieces (so e.b is not a pure cosine). Weights r_m^2/2 per ring are the four-plane superposition (sum 1). T_9 orbits on roots mod delta: sizes 2,3,3,5x6,6x2,10x4,15x6,30x2 (=240); net delta shift per cycle s with sum of e.b over the cycle = 30 s (e.b constant on each T_9 orbit: 0, +-6, +-5, +-3, +-2, +-4(15), +-1): the day shift is a per-T_9-orbit integer, unrelated to PF.
2. M2 = sum_{i=0..8} n_i alpha_i alpha_i^T = (diag(2,3,4,6,5,4,3,2) + t t^T) C8 in root coordinates (t = theta coordinates, n_0=1): trace 60 = 2*sum n_i; charpoly = (x^4-30x^3+240x^2-720x+720)(x^4-30x^3+300x^2-1080x+720); det 518400 = 720^2. 30 - sum n_i s_i == M2 exactly (sum n_i = 30 = h). sqrt(lambda_a) = c * PF_a, lambda_a = 60 PF_a^2 / S (S=70.47699609782...), agreement 2.3e-39. lambda: 0.85134, 2.22884, 3.36816, 4.92364, 7.44045, 8.81795, 12.89025, 19.47936. (1/30) sum n_i s_i eigenvalues = 1 - lambda_a/30. 2 sin(pi m/60) ratios (1, 6.85, 10.4, 12.0, 14.8, 16.0, 17.8, 19.1) do NOT match PF.
3. M2 does not commute with T_8. e^T M2 e takes values 4,6,...,24,30,36 (mult 2,10,16,24,38,34,36,32,22,10,12,2,2), not constant on a ring; ring average (rings by r1 ascending) 68/5, 68/5, 72/5, 72/5, 76/5, 76/5, 16, 88/5: rational, proportional neither to r nor r^2. M2's eigen-directions: each lies 70-90% in one Coxeter plane (planes 1,7,11,13,13,11,7,1 for ascending lambda) but not exactly; ring-averaged (e.v_a)^2 is a spread (full) matrix, no ring <-> eigen-direction diagonal. So the Toda mass of an eigen-direction is not a property of a root or ring.
5. lambda_min = 10 - 4c1 - 2c2 - 4c4 (c_j = 2cos(2 pi j/15)) (PSLQ, 40 digits); 1/lambda_min = (4+13c1+7c2+9c4)/30; lambda_max/lambda_min = (sin(pi/6)/sin(pi/30))^2 = 22.8808. No 4 sin^2 form for the heavy ones (lambda up to 19.5 > 4). Scale in this normalisation (roots of norm 2, marks as weights) is fixed by trace 60.

## Failures / slips
- Prediction 5/6: expected diffuse overlap; got near-plane dominance (70-90%) but not exact. Prediction 3 held. The rational ring averages were not predicted.
- T_9 orbit code was hand-rolled; sizes add to 240 and sums = 30 s, consistent.
## Limits
No bridge from this operator to the walk's P_t/P_s coupling was built or tested (task point 4 only analysed, not run). ring identification of eigen-directions with particles not found.
