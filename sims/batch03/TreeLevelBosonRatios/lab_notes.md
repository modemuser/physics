# Lab Notes — TreeLevelBosonRatios (Batch 3, Item B4)

## Searched first
1. `.venv/bin/python scripts/registry.py find higgs boson m_W m_Z rho quartic`
   - Found `CRY-156` (open: E8 24-doublet Higgs census & V_YM tree EWSB no-go paired with 4x4 Hessian, `|D_mu H|^2` W/Z/photon masses, `rho = 1`), `CRY-352` (open: electroweak boson mass ratios `m_W/m_Z` and `m_H/m_Z`), `CRY-435` (computed: Trial #30, `sin^2 theta_W = 3/8`, 24 Higgs roots, `m_gamma = 0`, `rho = 1`, `m_W/m_Z = cos theta_W`).
2. `.venv/bin/python scripts/registry.py find higgs24 Cartan split mH_sq` and `.venv/bin/python scripts/seen.py higgs boson ratio` / `tree level W Z mass`
   - Found `CRY-436` (proven in Lean: `Reached/HiggsAndPhoton.HiggsEWSB_24Roots_MasslessPhoton_And_CustodialRhoOne`, `CRY-457` Master Bridge D showcase with `Reached/HiggsAndPhoton.E8_Higgs_YM_Quartic_CartanSplit_And_TwoHiggsFlavonPortal`, `CRY-458`/`CRY-459` put-in inventories, `CRY-353` EW hierarchy & `lambda_H`), and `CRY-827` (proven in Lean: `Physics/Matter/MassKeepsCharge`, unique mass pairing on the sixteen with joining weight `2 s_4` on the fifth slot: neutral, colourless, `T_3 = +-1/2, Y = +-1/2`).
3. Read `CRY-352`, `CRY-353`, `CRY-435`, `CRY-436`, `CRY-457`, `CRY-458`, `CRY-459`, `CRY-827`, `Reached/HiggsAndPhoton.lean` (sections 3 and 4: `ewDoublet40`, `higgs24`, `higgs24Pos6`, `T_ew`, `M2_EW`, `V_YM_1plane`, `V_SM_doublet`, `ewFamCartans8`, `cartanShare`, `twoHiggsPairs36`, `M2_quartic`), `Physics/Particles/WeinbergAngle.lean` (`tildeBetaLam`, `invAlphaRG`), `Physics/Matter/MassKeepsCharge.lean`, `tower/standard_model.py`, and `sims/batch3/RunningFromThreeEighths/results.json` (B1 results).

## Tested
We will write `sims/batch3/TreeLevelBosonRatios/compute_boson_ratios.py` (`.venv/bin/python`, `fractions` + `mpmath` at `mp.dps = 30`) to recompute from first principles:
1. **E8 Higgs-shaped root census & `CRY-827` joining weight:** Verify from `tower/e8.py` and `tower/charges.py` all `40` `(1, 2)_{+-1/2}` roots split into `24` `weakpair` (`(10, 6)`: `6` copies of `(1,2)_{+1/2} + (1,2)_{-1/2}`, `8` in Slab 7 + `16` in Slab 8) and `16` lepton doublets (`4 x 16 + 4 x 16bar`), plus the `CRY-827` joining weight `+-e_4` (`T_3 = +-1/2, Y = +-1/2, Q = 0`, colourless).
2. **Tree-level gauge-boson mass matrix & custodial `rho = 1`:** Construct `M^2_{EW}` symbolically/exactly in `Fraction` / `sympy` for a doublet VEV `(0, v/sqrt(2))` with `Y = +1/2` (and verify equivalence for all `6` `higgs24Pos6` doublets in `E_8`), proving `m_gamma^2 = 0`, `m_W^2 = g_2^2 v^2 / 4`, `m_Z^2 = (g_2^2 + g_Y^2) v^2 / 4`, `m_W / m_Z = cos theta_W`, and `rho = m_W^2 / (m_Z^2 cos^2 theta_W) = 1` identically.
3. **Higgs YM quartic & `4/5 + 6/5` Cartan split (`CRY-457`):** Recompute the `8D` orthogonal Cartan basis `ewFamCartans8`, verify `pairQ(v, v) = 2 = 4/5 + 6/5` across all `6` `higgs24Pos6` doublets (`1/2 SU(2)_L + 3/10 U(1)_Y = 4/5`; `1/5 U(1)_X + 1 A_3^{fam} = 6/5`), and recompute `m_H^2 / m_W^2` and `m_H / m_Z` for both:
   - full `E_8` 1-plane YM reading `lambda(M_U) = g_2^2 / 2` (`m_H^2 / m_W^2 = 4`),
   - `4/5` SM Cartan-share reading `lambda(M_U) = g_2^2 / 5` (`m_H^2 / m_W^2 = 8/5`),
   - plus the `36 = 24 + 6 + 6` two-Higgs decoupling formula `m_h^2 / m_W^2 = 4 + (c - 2) sin^2(2 beta)` (`c in {-2, -1, 0, +1, +2}`).
4. **Values at the top (`sin^2 theta_W = 3/8`) and at `M_Z` (using B1's RG-evolved `sin^2 theta_W(M_Z)`):**
   - Evaluate exact & 30-digit values at `sin^2 theta_W = 3/8` and at `M_Z` across B1's benchmark contents (`C01` SM 1-loop/2-loop, `C03` 48-rest nat 1-loop/2-loop, `C10` all-E8 nat, `C15` SM+6H 1-loop/2-loop, plus `C16`, `C17`, and `T28` for context).
   - Integrate the 1-loop Higgs quartic RGE from `M_U` to `M_Z` (at `mp.dps = 30`, RK4 with step refinement check) for:
     - `y_t = 0` (`CRY-457` `tildeBetaLam` for `C01`, and generalized `(b_1, b_2)` for `C03`, `C15`), and
     - physical `y_t != 0` (evolving `y_t(mu)` with 1-loop SM Yukawa RGE from remembered `m_t = 172.7 GeV`, `v = 246.22 GeV`, `'from memory, to be checked'`, using `C01` SM gauge couplings and noting that `y_t` is put in from memory and single-Higgs `lambda(mu)` RGE strictly applies only to `n_H = 1`).
5. **Comparison with remembered PDG values (`'from memory, to be checked'`):** `m_W/m_Z = 0.88145(13)`, `rho_0 = 1.00038(20)`, `m_H/m_Z = 1.3736(15)`, `m_H/m_W = 1.5583(19)`.

## Predicted (written before computing)
1. **Census & `rho = 1`:** Exact `40 = 24 + 16` root split and exact `rho = 1` identically for any `SU(2)_L` doublet VEV with `Y = +-1/2` (no triplet VEV). Against remembered PDG `rho_0 = 1.00038(20)`, tree-level `rho = 1` agrees within `1.9 sigma` (and exact 1-loop SM radiative shift is known to be `O(alpha m_t^2 / m_W^2)`).
2. **At the top (`sin^2 theta_W = 3/8`):**
   - `m_W / m_Z = sqrt(5/8) = 0.790569415...` (`-10.3%` below remembered PDG `0.88145(13)`).
   - Full `E_8` YM (`lambda = g_2^2/2`): `m_H / m_W = 2` (`+28.3%` above `1.5583`), `m_H / m_Z = sqrt(5/2) = 1.581138830...` (`+15.1%` above `1.3736`).
   - `4/5` Cartan share (`lambda = g_2^2/5`): `m_H / m_W = sqrt(8/5) = 1.264911064...` (`-18.8%`), `m_H / m_Z = 1` (`-27.2%`).
3. **At `M_Z` using B1's `sin^2 theta_W(M_Z)`:**
   - `m_W / m_Z = sqrt(1 - sin^2 theta_W(M_Z))` gives `~0.8902` (`C01` 1-loop) / `~0.8885` (`C01` 2-loop), `~0.8925` (`C03` 1-loop), and `~0.8796` (`C15` 1-loop) / `~0.8777` (`C15` 2-loop). None of the threshold-free B1 contents hits `0.88145(13)` within `3 sigma` (note also the `MSbar` vs on-shell scheme difference `O(1%)` for `T28`).
4. **1-loop `lambda(mu)` running from `M_U` to `M_Z` (`C01` SM):**
   - At `y_t = 0`: because `tildeBetaLam > 0` (`d tilde_lam / dx < 0`) and `b_2 = -19/6 < 0`, `tilde_lam(x_MZ)` decreases from `0.5` (to roughly `~0.38`) and `g_2^2(M_Z)/g_U^2 = 1/(1 + b_2 x_MZ)` increases (`~1/0.64 ~ 1.56`), so `lam(M_Z)/g_2^2(M_Z) = tilde_lam * (1 + b_2 x_MZ)` drops from `0.5` to roughly `~0.24`, giving `m_H / m_W ~ 1.38-1.45` for `lambda(M_U) = g_U^2/2` (below PDG `1.5583`), and even lower (`~0.8-0.9`) for `lambda(M_U) = g_U^2/5`.
   - At physical `y_t != 0` (`y_t(M_Z) ~ 0.99`): the `-6 y_t^4` term in `d lam / d ln mu` makes `lam` GROW as `mu` runs down from `M_U` to `M_Z`, which will push `m_H / m_W` UP relative to the `y_t = 0` value (likely into the `1.6 - 2.0` range for `lambda(M_U) = g_U^2/2`, and closer to or below `1.5` for `lambda(M_U) = g_U^2/5`). We will record the exact computed values without tuning.

## Results
Script: `sims/batch3/TreeLevelBosonRatios/compute_boson_ratios.py` (`.venv/bin/python`, exact `Fraction` / `sympy` + `mpmath` at `mp.dps = 30`; 800-vs-1600 RK4 step-refinement difference `1.29e-16` on `lam(M_Z)`). Outputs saved in `sims/batch3/TreeLevelBosonRatios/results.json` and `results.txt`.

1. **Higgs-shaped roots & `CRY-827` joining weight:** Verified `40` `(1,2)_{+-1/2}` roots in `E_8`: `24` `weakpair` in `(10,6)` (`8` in Slab 7, `16` in Slab 8; `6` `Y = +1/2` doublets in `higgs24Pos6` lowered by `node(1)` to `Q = 0`) + `16` lepton doublets in `4 x 16 + 4 x 16bar`. Verified on `Up` (`16`) that `s(v) + s(massPair v)` carries `(T_3, Y, Q) = (+-1/2, -+1/2, 0)` and zero colour.
2. **Tree-level gauge-boson mass matrix & custodial `rho = 1`:** Verified symbolically in `sympy` that for any `SU(2)_L` doublet VEV `(0, v/sqrt(2))` with `Y = +1/2`, `Q |H_0> = 0`, `m_gamma^2 = 0`, `m_W^2 = g^2 v^2 / 4`, `m_Z^2 = (g^2 + g'^2) v^2 / 4`, `m_W/m_Z = cos theta_W`, and `rho = 1` identically (compared to `rho = 1/2` for an `SU(2)_L` complex triplet with `Y = 1`). Against remembered PDG `rho_0 = 1.00038(20)` (`'from memory, to be checked'`), tree-level `rho = 1` is `-1.9 sigma` (`-0.038%`, before SM 1-loop radiative `Delta rho > 0`).
3. **`CRY-457` Cartan split & Higgs quartic:** Verified `ewFamCartans8` orthogonality with norms `(1/2, 5/6, 5/4, 12, 2, 6, 1/2, 6)` and `4/5 + 6/5 = 2` (`1/2 + 3/10 = 4/5` SM; `1/5 + 1/3 + 2/3 = 6/5` non-SM) across all `6` `higgs24Pos6` doublets, plus the `36 = 24 + 6 + 6` two-Higgs `1`-plane couplings `c in {-1, 0, -2}`. Full `E_8` YM gives `lambda = g_2^2/2 -> m_H^2/m_W^2 = 4`; `4/5` Cartan share gives `lambda = g_2^2/5 -> m_H^2/m_W^2 = 8/5`.
4. **Top-scale values (`sin^2 theta_W = 3/8`):**
   - `m_W / m_Z = sqrt(5/8) = 0.790569415042...` (`-10.31%` vs remembered PDG `0.88145(13)`).
   - Full `E_8` YM (`lambda = g_2^2/2`): `m_H / m_W = 2` (`+28.35%` vs `1.5583`), `m_H / m_Z = sqrt(5/2) = 1.581138830084...` (`+15.11%` vs `1.3736`).
   - `4/5` Cartan share (`lambda = g_2^2/5`): `m_H / m_W = sqrt(8/5) = 1.264911064067...` (`-18.83%`), `m_H / m_Z = 1` (`-27.20%`).
5. **At `M_Z` (B1 benchmarks, plus 1-loop `lambda` RG):**
   - `C01_SM`: `m_W/m_Z = 0.89019` (1-loop, `+0.99%`, `+67.2 sigma`) / `0.88847` (2-loop, `+0.80%`, `+54.0 sigma`). 1-loop `lambda` RG: `y_t = 0` YM gives `m_H/m_W = 1.45446`, `m_H/mZ = 1.29475`; `y_t = 0` `4/5` gives `0.88595`, `0.78866`; physical `y_t(M_Z) = 0.9919` gives `m_H/m_W = 1.92440`, `m_H/m_Z = 1.71308` (YM) and `1.82192`, `1.62186` (`4/5`). Matching PDG `m_H/m_W = 1.5583` in `C01` requires `lambda(M_U)/g_U^2 = 0.6138` (`y_t = 0`) or `-0.1547` (`y_t = phys`).
   - `C03_SM_48_nat`: `m_W/m_Z = 0.89249` (1-loop, `+84.9 sigma`) / `0.89159` (2-loop, `+78.0 sigma`). (`C10` same 1-loop `sin^2`, non-perturbative.)
   - `C15_SM_nH6`: `m_W/m_Z = 0.87958` (1-loop, `-0.21%`, `-14.4 sigma`) / `0.87772` (2-loop, `-0.42%`, `-28.7 sigma`). (Single-Higgs `tildeBetaLam` applied to `C15`'s gauge couplings with `y_t = 0` gives `m_H/m_W = 1.5599`, `m_H/m_Z = 1.3720`, which is an artifact of mixing `n_H = 6` gauge running with `n_H = 1` `y_t = 0` quartic running; at `y_t = phys` it gives `2.0224` and `1.7789`.)
   - `C16_SM_kL1`: `m_W/m_Z = 0.88159` (1-loop, `+1.1 sigma`) / `0.87975` (2-loop, `-13.1 sigma`); note `C16` 1-loop `sin^2 theta_W = 0.22279` is `-3.6%` below `MSbar` `0.23122` and `alpha_s = 0.0938` (`-20.5%`), only mimicking on-shell `m_W/m_Z` at 1-loop because its `sin^2` error cancels the `MSbar`-to-on-shell `Delta r` shift.
   - `C17_SM_kL2`: `m_W/m_Z = 0.87384` (1-loop, `-58.5 sigma`) / `0.87190` (2-loop, `-73.5 sigma`).
   - `T28` (B1's tuned threshold matching `MSbar sin^2 theta_W = 0.23122`): tree-level `cos theta_W = 0.87680` (`-0.53%` below on-shell `m_W/m_Z = 0.88145`, reflecting the missing 1-loop `Delta r` radiative correction).

## Slips
- Initial run failed with `TypeError: cannot create mpf from Fraction(1, 2)` in `run_quartic_1loop`; fixed by converting `Fraction` via `f_to_mp`.
- Initial RK4 step-refinement assertion (`1e-22`) was too tight for 4000-vs-8000 steps (`2.07e-19`); set `n_steps = 800` vs `1600` checking `< 1e-15` (measured `1.29e-16`), and lowered `solve_lam_MU_for_target` lower bound from `0.01` to `-0.5` after observing `y_t = phys` overshoots `m_H/m_W = 1.5583` even at `lambda(M_U) = 0`.

## Limits
1. **Higgs field identity & VEV selection:** `E_8` contains `24` Higgs-shaped roots (`6` `Y = +1/2` doublets) and `CRY-827` fixes only the quantum numbers `+-e_4` (`T_3 = +-1/2, Y = +-1/2, Q = 0`, colourless), not which scalar field exists or gets a VEV, nor why `SU(2)` triplets/other scalars stay heavy or have zero VEV (`rho = 1` assumes doublet-only EWSB).
2. **Tree EWSB no-go:** `V_YM >= 0` vanishes iff `H = 0` (`CRY-457`). A negative `-mu^2 |H|^2` term (hence `v`) must be put in by hand; dynamical EWSB is open (`CRY-353`).
3. **`4/5` vs `2` quartic ambiguity & 2HDM `tan beta`:** `CRY-457` notes both full `E_8` 1-plane YM (`lambda = g_2^2/2`) and the `4/5` SM Cartan-share reading (`lambda = g_2^2/5`), and `36`-pair 2HDM gives `m_h^2/m_W^2 = 4 + (c-2) sin^2(2 beta)` (`c in {-2,-1,0,1,2}`) depending on unfixed `tan beta`.
4. **Scheme & radiative corrections:** Tree-level `m_W/m_Z = cos theta_W` omits SM 1-loop `Delta r` (`~0.5%` offset between `MSbar` `sin^2 theta_W(M_Z)` and on-shell `m_W/m_Z`); single-Higgs 1-loop `lambda(mu)` running is strictly valid only for `n_H = 1` (`C01`), and `y_t(M_Z) = 0.9919` is an external input from memory (whereas `CRY-457` has `y_t = 0`).

