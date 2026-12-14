# Run 2537: the 1s on the walk with two chiralities: Dirac's, not Klein and Gordon's

## Searched first
- `registry.py find dirac`, `chirality`, `darwin`, `spin-orbit`; the package (quantum/spin.py).
- Runs 2230 and 2265 (CRY-2072, CRY-NEW-32): hydrogen on the 16-component walk with two chiralities
  (`quantum.spin.solve_walk_fine_structure`, no-pair, the net's Green kernel): the 2p split is Dirac's times sec^2 m,
  to Dirac's as m -> 0 (2.1 at pi/4 to 1.06 at m = 0.1); the 2s - 2p_1/2 gap tracks Brown and Ravenhall's no-pair value.
  The 1s itself was computed there (e_1s) but never compared.
- Run 2536 (CRY-NEW-356): on the scalar walk the 1s lies deeper by 5 alpha^2/4 (Klein-Gordon) plus the net's
  C alpha^2 tan^2 m.
- New here: the 1s on the walk with spin against Dirac, Brown-Ravenhall and Klein-Gordon, over m.

## Probe before the predictions
One point, alpha = 0.3, m = 0.3 (L = 238, n_max = 22): delta_1s = E_1s/E1c - 1 = 0.0181 (E1c = -tan m alpha^2/2).

## References (exact or quadrature, in the package)
| alpha | Dirac | Brown-Ravenhall (quadrature) | Klein-Gordon |
|---|---|---|---|
| 0.3 | 0.0236 | 0.0317 | 0.140 |
| 0.2 | 0.0102 | 0.0132 | about 0.051 |

## Predictions (before the scan)
1. As m -> 0 at alpha = 0.3, delta_1s on the spin walk tends to a value between Dirac's 0.0236 and Brown-Ravenhall's
   0.0317, far from Klein-Gordon's 0.140; the distance from that limit falls like tan^2 m.
2. The same at alpha = 0.2 (limit between 0.0102 and 0.0132).
3. n_max 18 / 22 / 26 at alpha = 0.3, m = 0.2 moves delta_1s by less than 0.002.

## Results
Scan at n_max = 22 (box 22 a_B, q_c a_B = 6.3):

| alpha | m = pi/4 | 0.5 | 0.3 | 0.2 | 0.1 |
|---|---|---|---|---|---|
| 0.3 | 0.0287 | 0.0391 | 0.0181 | 0.0134 | 0.0107 |
| 0.2 | 0.0292 | 0.0084 | 0.0010 | -0.0010 | -0.0020 |

Convergence at alpha = 0.3 (prediction 3 FAILED: the 1s moves with the momentum cutoff far beyond 0.002):

| n_max | q_c a_B | m = 0.2 | m = 0.1 |
|---|---|---|---|
| 18 | 5.1 | 0.0022 | |
| 22 | 6.3 | 0.0134 | 0.0107 |
| 26 | 7.4 | 0.0201 | 0.0170 |
| 30 | 8.6 | 0.0244 | 0.0210 |
| 34 | 9.7 | 0.0273 | 0.0236 |
| limit (linear in 1/(q_c a_B)^2) | | 0.0377 | 0.0331 |

The n_max = 22 table above is therefore set by the cutoff, not by the walk; only the limits are read.
The limit is linear in 1/(q_c a_B)^2 to the last digit kept: from 26, 30, 34 and from 30, 34 the same 0.0376 to 0.0377 (m = 0.2) and 0.0331 (m = 0.1).

delta = delta_0 + K tan^2 m through the two limits: delta_0 = 0.0316, K = 0.148 = C alpha^2, C = 1.65.
Brown and Ravenhall's no-pair 1s at alpha = 0.3 (the package's quadrature): 0.0317. Dirac's 0.0236, Klein and
Gordon's 0.140.

- Prediction 1 HELD, sharper than predicted: the limit is Brown and Ravenhall's to 0.3 per cent, not just between it
  and Dirac's. With spin the walk's ground is the no-pair Dirac 1s; without spin (run 2536) it was Klein and Gordon's.
- The net's own part with spin: C = 1.65 (2.9 for the scalar walk).
- Prediction 2 (alpha = 0.2) not tested at converged cutoffs: its n_max = 22 values carry the same cutoff error.

## Lead (not chased)
No-pair is not Dirac: Brown and Ravenhall's 1s lies below Dirac's by 0.0081 of the Rydberg at alpha = 0.3 and 0.0030
at 0.2 (about alpha^2.5 to alpha^3). Carried to the real alpha that is 1e-7 to 1e-6 of the Rydberg, above the 1.2e-8
hydrogen leaves room for (run 2536): the walk restricted to its positive-energy bands misses Dirac at the Lamb shift's
order. Its negative-energy bands (the pairs) belong with the Lamb shift (atoms.lamb's screening pairs).

## Slips
- The n_max = 22 table was run before the convergence check; it took the convergence run to see it was cutoff-set.

## Shaken: the physics before calling a test slow
The box of 22 a_B was run 2265's, for the 2s and 2p. The 1s outside R = 7 a_B weighs e^-14 (1 + 14 + 98) ~ 1e-4,
costing ~3e-5 of the Rydberg; in a box of 14 a_B the cutoff q_c a_B = 2 pi n_max / 14 reaches 9.9 at n_max = 22.
Box 14 a_B, n_max 19 and 22: 0.0243, 0.0277 (m = 0.2) and 0.0209, 0.0240 (m = 0.1), limits 0.0377 and 0.0331, the
same as from n_max 30, 34 in 22 a_B. The test runs in 96 s instead of about 8 minutes.

## Limits
- One coupling (alpha = 0.3) and two mass angles; the cutoff limit is a two-point linear extrapolation in
  1/(q_c a_B)^2 checked against a third point.
- Brown and Ravenhall's value is the package's own quadrature (quantum.spin), not checked against the literature here.
