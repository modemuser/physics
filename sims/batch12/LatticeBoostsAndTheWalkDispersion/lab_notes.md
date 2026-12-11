# Lab Notes: B11 LatticeBoostsAndTheWalkDispersion

## Searched first
- `.venv/bin/python scripts/registry.py find boost dispersion isotropy` (and `seen.py boost dispersion isotropy`: CRY-550, CRY-566, CRY-1050, CRY-1052, `sims/run1854/run_b.py`, `sims/run1854/results_b.json`)
- Found: `CRY-1052` found pure lattice boosts at `T = 7` (`lambda = phi^4`, `CRY-550`), `14`, `23`, `34`, and `T = 3` (`lambda = phi^2`) only together with a half-turn about the axis; the 4-link dispersion changes by `0.3` to `1.7` under the `T = 7` boost. `CRY-1050` showed the 8-link walk's `sin^2 Phi` is isotropic at 2nd order (`|q|^2 / 4`) and anisotropic at 4th order (`-(|q|^4 + 4 sum_{a<b} q_a^2 q_b^2)/384` or similar).

## Tested
- Extract the `T = 3` (with half-turn) and `T = 7` (`CRY-550`) integral `4 x 4` boost matrices `B` from `sims/run1854/run_b.py` (preserving `G_4 = I - J_4`), verify their Lorentz-transformation on `(T_prop, x)` or `(p_1, p_2, p_3, p_4)`, and evaluate the boosted dispersion vs Lorentz-transformed dispersion for:
  1. 4-link scattering walk (`cos omega = (1/4) sum cos theta_j`)
  2. 8-link scattering walk (`cos omega = prod cos(q_a/2)`)
  3. Combined step (`V* = Rev diag(A, B) S_8`, whose moving bands obey `cos omega = prod cos(q_a/2)` and `cos 2 theta = prod cos q_a`).
- Compute both exact `sympy` series in `q` (exact rational coefficients as functions of boost entries) and log-log slopes on `|q| in [10^-3, 1]` across several directions.

## Predictions (written BEFORE running)
- Boost invariance holds at 2nd order in `|q|` (the cone `omega^2 = |q|^2/4` or `|p|^2` is preserved by `O(3,1)`) and is violated at 4th order (`log-log slope = 4`) with a cubic-symmetric quartic term proportional to `( |q|^4 + 4 sum_{a<b} q_a^2 q_b^2 ) / 384` (from `CRY-1050`).

## Results
- Verified `B7` (`CRY-550`, `T = 7`, charpoly `(lambda - 1)^2 (lambda^2 - 7 lambda + 1)`) and `B3` (`T = 3` with half-turn, charpoly `lambda^4 - lambda^3 - 3 lambda^2 - lambda + 1`) preserve `G_4 = I - J_4`.
- With the spacetime `(T; x)` metric `G_tx = diag(-3/4, 1, 1, 1)` and walk-to-L time scaling `omega_L = sqrt(3) * omega` (so `c = (-omega_L, q)` preserves `c^T G_tx^{-1} c = |q|^2 - 4 omega^2` under `L_B^{-T}`):
  - **O(eps^2) mismatch**: identically `0` (`order2_8 = "0"`, `order2_c2 = "0"`) for BOTH `T = 3` and `T = 7` on the 4-link/8-link walk (`cos omega = (1/4) sum cos(s_j . q) = prod cos(q_a/2)`), combined-step branch 1, AND combined-step branch 2 (`cos(2 omega) = prod cos q_a`).
  - **O(eps^4) mismatch**: nonzero rational polynomials + `sqrt(3)*|q|` cross terms (saved in `results.json["T3_halfturn"]["order4_8"]`, `order4_c2`, and `["T7_CRY550"]`), NOT purely cubic-symmetric once the boost picks a preferred axis! Numeric log-log slopes on `|q| in [10^-3, 3*10^-2]` are `3.99–4.00` on `x, y, z, diag` for `T = 3` and `x, y, z` for `T = 7`; on `T = 7` along `diag = (1,1,1)/sqrt(3)`, `order4_8.subs({qx:1,qy:1,qz:1}) = 0` (`err_at_1e_2 = 1.44e-15`, machine noise, giving higher-order vanishing).
  - Contrast with literal spatial-only `p -> B^{-T} p` (`T = 0`, `omega = 0`): fails already at `O(eps^2)` (`-3 qx^2/32 + ...` for `T=3`, `-243 qx^2/32 - ...` for `T=7`) because `B` mixes `T` and `x`.
- Prediction status: `O(eps^2) = 0` and `O(eps^4) != 0` with slope `4` confirmed; slight surprise that (a) the `O(eps^4)` violation includes non-cubic `sqrt(3) q_a^3 |q|` terms from `omega(q)` cross-feeding through `L_B`, and (b) `T = 7` along `(1,1,1)` cancels at `O(eps^4)`.

## Slips / Limits
- Initial run had `c_0 = -(3/4) sqrt(3) omega` instead of `-sqrt(3) omega` (mixing `G_tx` and `G_tx^{-1}` factors), which caused a spurious `O(eps^2)` mismatch; caught and corrected.
- Exact `sympy` series computed to `O(eps^4)`; only `T = 3` and `T = 7` tested (not `T = 14, 23, 34`).
