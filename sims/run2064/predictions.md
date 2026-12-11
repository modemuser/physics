# Run 2064 Predictions (Written BEFORE `run.py`)

**Date:** 2026-12-06  
**Frame / Order:** `tick_frame_label` (`{1, 2, 3, 4, X}`), standard Coxeter reflection order `std_ord` (with `CRY-1781` `tilde{g}_8` invariance to bipartite order noted on file).  
**Guide:** `get_sm_3L_Mt(1e16, True)` and `SIGMA17_PDG` from `sims/run2057/run.py`, plus `5p_A` baseline (`chi2 = 2.714`) from `sims/run2060/run.py`.

## Explicit Falsifiable Predictions

### (a) Non-Perturbative `5x5` and `5x10` SVD Extraction & Finite `\Lambda_{4X}` Scan
- **P(a1) Full SVD vs `eigh(Mf^H Mf)`:**
  - On `U5` (`5x5`), full SVD `U, S, Vh` selecting the 3 modes by light-row/col overlap (`||U[:3, k]||^2 + ||Vh[k, :3]||^2`) will converge cleanly to `5p_A`'s `U_eff` at `M_big = 1e6..1e8`.
  - **Key test on `5x10` (`D5, L5`):** Because `D5[3:, 3:]` and `L5[3:, 3:]` are `2x7` (rank 2, 5D right kernel `ker(M_HH)`), if `D5[:3, 3:]` / `L5[:3, 3:]` are nonzero on `ker(M_HH)`, literal `5x10` `Mf` with `sqrt(M_big)` on `Mf[:3, 3:]` and `M_big` on `Mf[3:, 3:]` will lift the 3 remaining singular values to `O(sqrt(M_big))` and FAIL to converge to `5p_A` (`chi2 >> 2.714`). Conversely, projecting `D5, L5` onto the 2D row space of `M_HH` (`5x5` reduced heavy space, whose Schur complement equals `M_33 - M_3H M_HH^+ M_H3`), OR lifting the 5 `ker(M_HH)` columns explicitly to `O(M_big)`, WILL converge to `5p_A` (`chi2 = 2.714` to `< 1e-4`) at `M_big = 1e6..1e8`.
- **P(a2) Finite Physical Scale `\Lambda_{4X}`:**
  - Scanning finite `\Lambda` (both in `Mf` with physical `M_33`, `sqrt(Lam)*M_3H`, `Lam*M_HH` and in `M_33 - M_3H (M_HH + Lam*M_pert)^{-1} M_H3`) will identify whether any finite physical `\Lambda` preserves `chi2 < 20`, or whether `Lam >= 1e3` is required to match `5p_A`.

### (b) Origin of `\xi_u \approx 14` vs `\xi_d = \xi_\ell = 1`
- **P(b1) Part-2 Operator Normalization:**
  - Under exact Schur `M_33 - M_3H M_HH^+ M_H3`, scaling `H_f -> H_f / ||H_f||_F` cancels in `M_sch / M_33`, so `||H_f||_F` alone does NOT alter `\xi_u` in `5p_A`'s formula (it only shifts the relative overall norms `||U|| : ||D|| : ||L||`, i.e., `b/t` and `tau/b` / effective `\tan\beta`).
  - However, we expect `||Hu||_F`, `||Hd||_F`, `||Hl||_F` to differ by `O(2..15)` (since `Hu` lacks `K8inv = H38` while `Hd` includes `H38`), AND we will test whether `||U_sch|| / ||U_33||` is naturally `~14x` smaller than `||D_sch|| / ||D_33||` and `||L_sch|| / ||L_33||`, or whether an unnormalized heavy `M_pert` (`M_HH + Lam * M_pert`) produces `\xi_u ~ 14` due to operator norm mismatch.
- **P(b2) Restricting `D5, L5` Heavy Blocks `2x7 -> 2x2` & Direct `M_pert` Inversion:**
  - Restricting `D5, L5` heavy blocks from `2x7` to `2x2` (`P_0` + `4->X`-aligned cross mode, or projecting out the 6 `k4 <-> kX` states via `M_{4X}`) will discard orthogonal `CROSS` directions and degrade `5p_A` (`chi2 = 2.714 -> > 50`), unless `D_sch, L_sch` lie almost entirely inside a 2D subspace (`chi2 < 30`).
  - Direct `(M_HH + Lam * M_pert)^{-1}` will reveal whether any tower-native `M_pert` (identity, `M_{4X}`, `H_nu`-induced) boosts `\xi_u / \xi_d` toward `14`.

### (c) Explicit `N_\nu = 3` (`B 46`, `CRY-1695`) via `4 -> X` Heavy Mass
- **P(c1) Exact `M_{4X}^{(20)}` Pairing:**
  - In `L^0 \oplus \bar{L}^0` (`20x20`), the `4 -> X` mover block `M_{4X}^{(20)}` will have exact rank `12` (`6` Dirac pairs between `L^0_{k4} <-> \bar{L}^0_{kX}` and `L^0_{kX} <-> \bar{L}^0_{k4}`), and exact `0` rows/cols on `P_{cp}` and `P_0 = {4, X}`.
- **P(c2) `40x40` & `20x20` Spectrum + PMNS Stability:**
  - Adding `\Lambda_{4X} M_{4X}^{(20)}` to `M_e` (equivalently in the top-left `20x20` block of `M_{40}`) will push the `6` cross `L^0` states cleanly to `O(\Lambda_{4X}) >> M_Z/2` as `\Lambda_{4X} -> 10^6..10^{12}`, leaving `3` `P_{cp}` light states (plus `1` uncoupled `P_0` Higgs state).
  - **PMNS/splitting test:** Because decoupling `CROSS` at `\Lambda_{4X} \to \infty` cancels the `M_{0C} M_{0C}^H` cross-contribution inside `G_{20i}`, `r_{21}/r_{31}` and `(s^2_{12}, s^2_{23}, s^2_{13})` WILL shift away from `5p_A`'s `0.307, 0.561, 0.022, 0.030` — we predict a noticeable shift (`> 3\sigma` or qualitative preservation within `< 2x`, to be measured plainly). We will also test lifting `S_{20}` (`M_{ss}`) on `{4, X}`/`CROSS` movers to see if that preserves PMNS better.
