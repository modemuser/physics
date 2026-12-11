# Run 2061 Lab Notes: Framework Derivation of Part 3 (`Z_10`, `Z_{d^c}/Z_L`, `4 -> X` Heavy Propagator, & Unified Part 2)

**Date:** 6 Dec 2026  
**Status:** Pre-run searches & falsifiable predictions written BEFORE running `sims/run2061/run.py`.

## Searched First (per `the working rules`)
1. `.venv/bin/python scripts/registry.py find kinetic metric mover 4X heavy Schur` -> 8 records (`CRY-1629`, `run2020`, `CRY-1783` / `run2024`, etc.): confirmed bare E8 root amounts stay degenerate (`m_u^2 + m_d^2 = S`), `40x40` neutral table has rank <= 36 leaving 2 massless doublets, and `10`-vs-`5bar` scaling with Schur lift reaches the realistic CKM + mass regime.
2. `.venv/bin/python scripts/seen.py kinetic wavefunction renormalization heavy mover 4X` -> 0 lines.
3. `.venv/bin/python scripts/registry.py find colour split dc L 5bar s10` -> 159 records (`CRY-005`, `CRY-219`, `MAT-089/096/111`): confirmed two-fives structure (`10` at places `k`, `5bar` at pairs `{i,j}`) and colour-singlet vs colour-triplet cuts, with no prior calculation deriving `s_{d^c} = (c25, 1/B, B)` vs `s_L = (1,1,1)` from `W^10` colour breaking.
4. `.venv/bin/python scripts/seen.py colour split dc L 5bar s10` -> 0 lines.
5. Literature/repo cross-check: `notes/mass-identity-synthesis.md` documents the full 4-part identity, all put-in operators (`Hu, Hd, Hl, Hnu`), and Rounds 7-10 fits (`5p -> 0p`) against 3L QCD + 1L QED `Mt`-matched 2L SM at `1e16 GeV`.

## What is Tested & Why
Instead of tuning more external fractions onto `s_10`, `s_{d^c}`, `xi_u`, and `(a_u, a_d, a_l)`, Run 2061 runs 8 parallel float64 diagnostic probes attacking the two main framework origins for Part 3 identified in `notes/mass-identity-synthesis.md`, plus Part 2 operator unification and the `N_nu = 3` / Koide audit:
- **Track 1 (`w1`, `w2`):** Kinetic / leg metrics `Z_10` and colour-only `Z_{d^c}/Z_L` directly from `E8..E38` tower Cartan projections `C_N P_N`, turning-pocket Hermitian pairings, `E38` Mercator modem (`u_orb`, `N_orb`), `B0 B0^H`, `G_10` + movers, and `W^{10}` colour-breaking (`k=1,2`) Fourier components.
- **Track 2 (`w3`, `w4`):** True `E8` `4 -> X` heavy-mover propagator `M_eff = M_LL - M_LH M_H^{-1} M_HL` (pairing `10_4 <-> 10bar_X` and `5bar_{k4} <-> 5_{kX}` through `m_{4X} in S_{20}`, plus full non-perturbative block singular values of `U_5, D_5, L_5`).
- **Track 3 (`w5`, `w6`, `w7`, `w8`):** Single unified Part-2 operator `H_all` across all 4 sectors `(U, D, L, nu)`; rephasing-invariant Schur phases & framework angles; full `10`-eigenvalue `G_{10}` neutral mass spectrum (`N_nu = 3` gap) and Koide `Q(Mt)`/`Q(1e16)`; and clean Part-3 prototype assembly.

## Pre-Run Predictions (Falsifiable — must report failures plainly)
- **P1 (`w1`):** At least one native `E8..E38` quadratic or two-step tower metric on `10` (`P_c`) will exhibit monotonic `(1, 2, 3)` hierarchy with `M1 / M2^2` within `2x` of `phi^2 = 2.6180`; alternatively, all single/two-step simple metrics fail to hit `~1176 : 21.2 : 1` within `5x`, sharply narrowing where `s_10` can come from.
- **P2 (`w2`):** The `W^{10}` colour-breaking Fourier (`k=1,2`) components of `H_{E38}, H_{E25}, u_orb` are identically zero on colourless `L` (`m = 0`) and nonzero on coloured `d^c` (`m > 0`). Prediction: test whether `d^c`'s non-$W^{10}$-averaged `u_orb` or pocket diagonal ratios across `P_{cp} = {(1,2),(1,3),(2,3)}` match `(c25, 1/B, B) ~ (0.535, 0.099, 10.09)` or stay `O(1)` without an amplification power.
- **P3 (`w3`):** Building `M_H` explicitly via the `4 -> X` mover `m_{4X}` (and via all 20 movers weighted by `M_ss`) produces a nonsingular heavy propagator with genuine complex phases and lifts `det M_u = 0`. Prediction: test whether the resulting Schur norm ratio `||U_sch|| / ||D_sch||` lands near `xi_u ~ 14` (within `3x`, i.e., `4.7..42`) and whether its intrinsic relative phases satisfy `a_u + a_d + a_l ~ 0` without hand-tuned phases.
- **P4 (`w4`):** Exact non-perturbative singular values of `(light + heavy)` at a single scale `Lambda_{4X}` will show whether `xi_u ~ 14` can arise from a single uniform `4 -> X` scale or requires distinct `10`-vs-`5bar` heavy scales (threshold: check if uniform `Lambda` achieves `chi2 < 30` with `s_10, s_dc` free or fixed).
- **P5 (`w5`):** Unifying the 4 distinct Part-2 operators `(Hu, Hd, Hl, Hnu)` into a single `H_all = c38 H_{38} + c25 H_{25} + c18 H_{18} + c13 H_{13}` will degrade `5p_A` (`chi2 = 2.71`), likely keeping `chi2 < 25` if 3 pockets are allowed, or breaking sharply (`chi2 > 50`) if `U` specifically requires `H_{25} - (1/3) H_{18}`.
- **P6 (`w6`):** Native rephasing-invariant Schur phases `arg tr(M_33^H M_sch)` will clarify whether `(-0.52073, +0.30303, +0.21770)pi` corresponds to a clean offset from `(-1/2, +3/10, +1/5)pi` (such as `arctan(1/M2)` or `1/(2*pi*M2)`) or an intrinsic invariant of `U_5, D_5, L_5`.
- **P7 (`w7`):** At `5p_A`, charged-lepton Koide `Q(Mt)` will lie within `1e-3` of `2/3 = 0.666667`, and the `10 x 10` matrix `G_10` will show 3 eigenvalues separated from the remaining 7 `L^0` states (quantifying the exact mass gap relevant to `N_nu = 3`).
- **P8 (`w8`):** Plugging pure native tower candidates directly into the 17-observable score will quantify honestly how close pure framework prototypes get before fitting scales.

---

## Verified Results (`run2061`, `3.46s` on 8 P-cores, exit 0)

### Exact Structural Verifications
- **`w3` (`pairing_summary`):** Verified `CRY-1622` identically inside `E_8`: the `4 -> X` mover (`m_4X, m_X4 in S_20`) pairs **2 (`4 <-> X`)** `10` states (`sv_Qu_4X = [12.9076, 12.9076]`, `sv_uc_4X = [18.5303, 18.5303]`) and **6 (`k4 <-> kX`)** cross `5bar` states (`sv_dc_4X = [79.89, 79.89, 48.57, 48.57, 47.40, 47.40, 0.0]`, `sv_lm_4X = [132.60, 132.60, 62.33, 62.33, 19.55, 19.55, 0.0]`), leaving `P_0 = {4, X}` strictly decoupled (`0.0`).
- **`w2` (`col_diff`):** Verified identically that **all 9 tower operators' `W^{10}` colour-breaking norms vanish (`L_brk_max = 0.0`) on colourless `L` and are strictly nonzero on coloured `d^c`** (`Q38_K8inv`, `Q38_K8inv2`, `Q25`, `Q18`, `Q13`, plus `u_orb` and `N_orb`). Ablating `s_{dc}` to `(1, 1, 1)` at `5p_A` blows up `chi2` from `2.714` to `364,934.4` (`Vus -495.79s`, `d_ckm -272.34s`, `s/d +85.64s`, `b/s -77.14s`).
- **`w7` (`G10_10state_spectrum` & `koide_Q`):**
  - `G_10` at `c25 = 0.535474` puts `97.6%, 85.5%, 88.1%` of `P_{cp}` weight on the 3 lightest modes `(1.0, 7.664, 44.552)`, followed by the 7 cross+`P_0` modes spanning `139.46` (`1X`) to `18,825.7` (`14`) relative to mode 0 (`sqrt` mass ratios). Thus bare `G_10` lifts the 7 extra `L^0` states above mode 2 by `3.1x .. 422x`, still far short of `M_Z/2` (`> 10^{11} x`, `B 46` / `CRY-1695`).
  - `5p_A` charged-lepton Koide `Q`: `L_1e16 = 0.6679316`, `L_Mt = 0.6679288` (vs `L_pole_PDG = 0.6666645`, `D_Mt = 0.746587`, `U_Mt = 0.887254`).

### Failed Predictions & Decisive Refutations (Plainly Reported)
1. **P1 FAILED (`w1`, `w8`):** Across `138` native tower vectors (`E10..E38` `kp/km/mu2`, `Q_N` Gram/Schur eigenvalues, `E38` modem profiles, `G_10` on `P_{cp}`) and 2-step products, the closest shapes to `s_10` are `Q38_K8inv2_EC_sch_eigs^5` (`1.242x`, `M1=987.3, M2=26.32, M1/M2^2=1.426`), `Q18_EC_eigs^6` (`1.394x`), `E38_mu2_QU^4` (`1.431x`, `M1/M2^2=4.809`), and `(Q25_EC_sch_eigs * E10_mu2_QU)^2` (`1.202x`, `M1/M2^2=4.074`). None hits `M1 / M2^2 = phi^2 = 2.6180`, and on the `0.05%` `mu/e, tau/mu` precision bars, replacing `s_10` gives `chi2 >= 289,252` (`541,785` for `Q38^5`, `161,327` in `w8` P5).
2. **P2 PARTIAL / AMPLIFICATION GAP (`w2`):** While `L_brk == 0` vs `DC_brk > 0` holds strictly, the closest power ratio to `s_{dc} = (0.5355, 0.0991, 10.091)` is `Q13.DC_brk^{-4}` (`[1/16, 1/81, 1]`, `1.257x`), still `26%` off at fourth power.
3. **P3 FAILED (`w3`):** True vector-like seesaw `-M_LH M_R^{-1} Y_tilde M_L^{-1} M_HL` (and coupled `4x4` / `9x9` heavy inverses `lamH = 0.2, 1.0, 5.0`) yields `xi_u / xi_d = 0.0001 .. 0.0034` (opposite direction from `xi_u ~ 14`), `ph_sum_pi = -0.22 .. -1.31`, and `chi2_no_added_ph >= 1.326e6`.
4. **P4 (`w4`) — Shared `xi_all` FAILED + Code Slip Noted:**
   - Exact Schur fit with one shared `xi_all = xi_u = xi_d = xi_l` fails completely (`chi2 = 303,304.7`), proving `xi_u != xi_d, xi_l` cannot be fixed by an overall common scale factor.
   - **Code slip in `w4.light_modes`:** Diagonalizing `10x10` `Mf^H Mf` on `5x10` `D5, L5` (which has 5 right-handed null modes in heavy columns) selected null heavy columns for `VR[:3, :3]`, causing `full_diag_at_5pA` (`chi2 = 1.03e7`) to fail spuriously. Non-perturbative `5x10` singular extraction requires explicit light-row overlap filtering rather than smallest eigenvalues of `Mf^H Mf`.
5. **P5 FAILED (`w5`):** Unifying the 4 distinct Part-2 operators `(Hu, Hd, Hl, Hnu)` into a single `H_all = H38 + c25*H25 + c18*H18` (including complex `c25`) fails cleanly across all 11 trials: best `8p` hits `chi2 = 10,873.6` (`max17 = 1.7698x`, `tau/b -68.67s`) and best `5p` hits `chi2 = 13,700.3` (`13,700..864,439`). The 4 gauge/Yukawa sectors genuinely couple to distinct tower pocket mixtures.
6. **P6 (`w6`) — Partial Positive Lead:** Framework-inspired phase relation `a_l = 2*pi/9, a_d = 3*pi/10` (`2/9` lies within `1.28s` of `5p_A`'s `a_l/pi = 0.21770 +- 0.00353`) achieves **`chi2_3p = 4.330`** (`max17 = 1.0181x`, `Vus +0.94s`). Adding `a_u = -pi/2 - 1/(pi*14)` (`1/xi_u` radian shift) gives `chi2_3p = 4.534` (`1.0207x`); `a_l = ln(2) rad, a_d = 3*pi/10` gives `chi2_3p = 3.952` (`chi2_0p = 5.081` on `2.1B_14_sqrt3/2phi`). However, `(-25/48, 10/33, ...)*pi` (`chi2_0p = 4.649`) was constructed around the `5p_A` values and is not a blind derivation.

## Limits
Float64 throughout; no `mpmath` 70/100-digit check; `w4`'s `light_modes` helper needs row-projection fix if non-perturbative `5x10` comparison is rerun; no Lean proofs.

