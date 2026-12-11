# run2200: predictions, written before any computation (9 Dec 2026)

Aim: take put-ins out of run 2194's magic numbers
(CRY-1993, CRY-1994). Run 2194 put in: the well's shape (Woods-Saxon), size R = 24, diffuseness d = 2.4, central
depth D = 0.10, the ratio r_v = g_v/g_s (scanned; window 0.8 to 0.85), the gap threshold (1.5 x mean spacing).

Model throughout: run 2194's control B (the four-component step of run 2185, no-pair on the positive spin-1/2 bands,
walker mass M = tan(pi/4) = 1, net units: cube side 2), H = P[(w - m) - g_s f X + g_v f]P, (g_s - g_v) f(0) = D.
The spin-orbit split is not added: it comes out of the step. B is used because the walk A4 reproduced it to 1.5 per
cent in 2194 and A4 does not fit in 1 GB at the sizes needed; one A4 check at small size if memory allows.

Modem shares: alpha = (1 - tanh phi)/2, omega = (1 + tanh phi)/2, u = omega - alpha = tanh phi = sin theta,
cos theta = sech phi = 2 sqrt(alpha omega).

## Test 1: is g_v/g_s fixed by the modem?

In the eigenbasis of the mass operator X the binding U = -g_s f X + g_v f is a pair of phases per tick:
on X = +1 it is Sigma = V + S = -(g_s - g_v) f (the central binding), on X = -1 it is Delta = V - S = (g_s + g_v) f
(what drives the spin-orbit). So r_v = (Delta - |Sigma|)/(Delta + |Sigma|), and the window 0.8 to 0.85 is
Delta/|Sigma| = (1 + r_v)/(1 - r_v) = 9 to 12.3.

Candidates, each stated before computing (the value at the 2/9 point alpha = 1/3, omega = 2/3 is a GUIDE: nothing
forces the binding to sit at that point):

- K1, the shares on the two halves: |Sigma| : Delta = alpha : omega, i.e. g_s = c (alpha + omega) = c (the One) and
  g_v = c (omega - alpha). Then r_v = u = tanh phi. At 2/9: r_v = 1/3. Window needs u in [0.8, 0.85], i.e.
  alpha in [0.075, 0.10], e^(2 phi) in [9, 12.3]; u = 4/5 is phi = ln 3 (cos theta = 3/5). Predict: 1/3 is out of
  the window; closures as 2194's r_v = 0.5 or below: 2, 8, 20, 40; no 28, no 50.
- K2, our pairing: scalar ~ cos theta, vector ~ sin theta = u. r_v = tan theta = sinh phi. At 2/9:
  1/(2 sqrt 2) = 0.354. Out of the window; same closures as K1.
- K3, vector ~ cos theta = 2 sqrt(alpha omega), scalar ~ 1. At 2/9: 2 sqrt2/3 = 0.943. Out (above); predict overshoot:
  2, 8, 14, 28; 20 under threshold; 50 not reached or sunk.
- K4, r_v = 4 alpha omega = cos^2 theta. At 2/9: 8/9 = 0.889 (our guide). Out (just above 0.85). Predict 2, 8, 28
  clear 1.5 x mean, 50 at 1.2 to 1.6 (50 per cent that it clears), 20 under threshold (70 per cent).
- K5, r_v = omega. At 2/9: 2/3. Out (below). Predict 2, 8, 20, 40 weakening; 28 at about 0.9 x mean, 50 at about 1.3.
- K6, one field read by two densities with one coupling (the Walecka pair with equal strengths): V/|S| =
  rho_B/rho_s > 1, so there is no binding at all. Excluded by hand; not run.
Overall prediction: none of K1 to K5 evaluated at the 2/9 point lands in 0.8 to 0.85 (this is arithmetic, certain).
K1 is the one with a structural reading (scalar = the One, vector = the difference of the shares); it would land
only at alpha = 1/10 to 3/40, a point nothing here forces. So the ratio stays put in (90 per cent).

## Test 2: the surface; a folded Yukawa against the share

By hand, before sympy: in the planar limit (R >> range) a sharp edge folded with a Yukawa of mass mu is the Laplace
profile f = 1 - e^(mu x)/2 (x < 0), e^(-mu x)/2 (x > 0); the share alpha(x/2a) = 1/(1 + e^(x/a)) is a sharp edge
folded with the 1D kernel alpha omega / a = sech^2(x/2a)/(4a), whose 3D parent is a tower of Yukawas at masses n/a
with weights (-1)^(n+1) 2 n^2 (from x/sinh x = 2 sum (-1)^(n+1) n^2 pi^2/(x^2 + n^2 pi^2)). Predictions (exact):
- matching a to mu: by slope at the surface a = 1/(2 mu); by 10-90 thickness a = (ln 5/ln 9)/mu = 0.7325/mu; by the
  surface width sigma (sigma_WS = pi a/sqrt 3, sigma_fold = sqrt 2/mu) a = sqrt6/(pi mu) = 0.7797/mu; by the tail
  a = 1/mu. No single a makes them equal: the profiles differ by about 0.02 to 0.05 at their best (predict max |diff|
  between 0.02 and 0.06 at the sigma match).
- 2194's folded Yukawa (range 2.4) is therefore a SHARPER surface than its Woods-Saxon d = 2.4: about a = 1.87 by
  sigma. Prediction: a fold with mu = 0.7797/2.4 = 0.3249 (sigma-matched) gives WS's closures at r_v = 0.8 and 0.85
  (the same list over 1.5 x mean, 70 per cent), and the hostile read's "the folded Yukawa at 0.85 clears only 2, 8,
  28" is partly a truncation: in 2194 the fy run at 0.85 stopped at count 50 (k too small, 16 states unfinished), so the
  gap at 50 was never measured. Predict: rerun with more levels shows a gap at 50 at 1.5 x mean or more (55 per cent).

## Test 3: the size R = r0 A^(1/3), each closure in its own well

R_N = r0 (2N)^(1/3) (A = 2N, both kinds alike; a guide), r0 = 24/100^(1/3) = 5.17 so that R_50 = 24 (2194's well);
a = 2.4, D = 0.10 kept (put in, as 2194). N = 8, 20, 28, 50, 82: R = 13.0, 17.7, 19.7, 24.0, 28.3. r_v in
{0, 0.5, 0.7, 0.75, 0.8, 0.85, 0.9}. Threshold: the gap at N > 1.5 x the mean centroid spacing (2194's convention),
reported beside gap/hw (hw the major-shell spacing) and the gap's rank.
- 8 in R = 13: clears at r_v <= 0.85 (80 per cent); 20 in R = 17.7: clears at r_v <= 0.8, fails at 0.9 (65 per cent);
  28 in R = 19.7: clears from r_v = 0.8 (60 per cent; at 0.75 under); 50 in R = 24: as 2194 (0.8, 0.85 clear);
  82 in R = 28.3: clears at 0.8 to 0.85 (50 per cent; at D = 0.10 its levels may not be bound).
- The common window where all of 8, 20, 28, 50 clear in their own wells: r_v = 0.8 (50 per cent), possibly empty;
  if non-empty it lies within 0.75 to 0.85 (75 per cent). Smaller wells have relatively larger spin-orbit at the Fermi
  level?: undecided before running.

What would count as a put-in removed: a/R forced (it is not expected to be: a is the exchange's range, R the
density's), g_v/g_s forced (not expected), the size law R ~ A^(1/3) shown to keep the window (expected, as a read).
