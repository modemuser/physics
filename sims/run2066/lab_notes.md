# Run 2066 Lab Notes: Full `40x40` `m_{4X}` Adjoint Decoupling, `N_\nu = 3`, & `P_{cp}` PMNS Recovery

**Date:** 2026-12-06  
**Status:** Completed (`exit 0`, `8.726s`, pure `float64`, single-threaded BLAS, `out.txt` and `results.json` verified).  
**Frame / Coxeter Order:** `tick_frame_label` (`{1, 2, 3, 4, X}`), standard Coxeter order `std_ord`, with second reflection orders `rev_std` and `bip_ord = (0, 2, 4, 6, 8, 1, 3, 5, 7)` checked (`W^30 = I`, `b = (3, 6, 8, 15, 10, 6, 3, 1)`); `old_label` mapping on file in `CRY-1695`, `CRY-1781`, `CRY-1785`.  
**Guide (strictly as guide, not derived):** `get_sm_3L_Mt(1e16, True)` and `SIGMA17_PDG` from `sims/run2057/run.py`, plus `5p_A` (`chi2 = 2.714`) from `sims/run2060/run.py` / `sims/run2064/run.py`.

---

## Searched First (per `the working rules`)

1. `.venv/bin/python scripts/registry.py find 4X neutrino N_nu` -> 10 records (`CRY-642`, `CRY-1576`, `CRY-1695`, `CRY-1709`, `CRY-1731`, etc.).
2. `.venv/bin/python scripts/registry.py find PMNS seesaw 5p_A` -> 10+ records (`CRY-351`, `CRY-1783`, `CRY-1785`, `CRY-1786`, etc.).
3. `.venv/bin/python scripts/seen.py neutral 4X seesaw` and `.venv/bin/python scripts/seen.py neutrino decoupling PMNS` (matched `sims/run2064/lab_notes.md`, `sims/run2064/predictions.md`, `sims/run2024/lab_notes.md`, `sims/run2026/predictions.md`).
4. Inspected `SPINE-INDEX.md` (`higgs-and-neutrinos`, `fourth-and-the-z`), `notes/mass-identity-synthesis.md` (Sections 2 & 5), and `sims/run2064/`.

---

## What Was Tested & Why

1. **Part 1 (Full `40x40` `m_{4X}` adjoint block):** Built `M_{40}(\Lambda_{4X}) = [[\Lambda_{4X} M_{4X}^{(20)}, B_0], [B_0^\dagger, M_{ss} + \Lambda_{4X} M_{4X}^{(ss)}]]` on `L^0(10) + \bar{L}^0(10) + S_{20}(20)` where `S_{4X} = \{m_{4X}, m_{X4}\} \subset S_{20}` acts in the true `E_8` adjoint on BOTH the `6` cross `L^0 <-> \bar{L}^0` pairs (`k4 <-> kX`) AND the `12` cross `S_{20}` movers (`(k,4), (4,k), (k,X), (X,k)`), verifying ranks (bare `E_8` and tower-weighted) and singular values across `\Lambda_{4X} \in \{0, 10^2, 10^4, 10^6, 10^{12}\}`.
2. **Part 2 (Decoupled `8x8` sector):** Inspected `B_{0, 8\times 8}`, `M_{ss, 8\times 8}`, `v_0`, `r_{21/31}`, `(s^2_{12}, s^2_{23}, s^2_{13})`, and `5p_A` `chi2` at `\Lambda_{4X} = 10^6` (`20_seesaw` and `40_direct`) and in the exact analytical `8x8` decoupling limit (`\Lambda_{4X} \to \infty`), plus exact block norms of `(U_5, D_5, L_5)` when `v_0[\text{CROSS}] = 0`.
3. **Part 3 (Recovering PMNS & full `5p_A` with `N_\nu = 3`):** Scanned `c_{25}` and `(c_{25}, c_{18}, c_{13})` in `H_\nu = (H_{38} + c_{25} H_{25} + c_{18} H_{18} + c_{13} H_{13})^*` on the decoupled `8x8` (`6x6` active `P_{cp}`) neutral block using `Nelder-Mead`, then tested full 17-observable optimization `(M_2, \xi_u, c_{25}, c_{18}, c_{13}, c_{P_0}, a_u, a_d)` with and without explicit `P_0` Higgs VEV `c_{P_0}`.

---

## Pre-Run Predictions vs Results (Failed Predictions Plainly First)

### Failed / Refuted Predictions (Plainly Stated First)
1. **P1b / P2b (`8x8` full-rank expectation & `G_{10}` float64 stability at `10^6`):**
   - `B_{0, 8\times 8}` and `M_{ss, 8\times 8}` do **NOT** have rank `8`: both have **exact rank `6`** (`sv = [0.151..3.824, 0, 0]` and `[0.274(x2)..4.430(x2), 0, 0]`) because `P_0 = {4, X}` (`L^0_{4X}, \bar{L}^0_{4X}` and movers `(4,X), (X,4)`) has **identically `0.0`** `E_8` bracket with all `P_{cp}` states (`||B_{0, P_0 \to S_8}||_F = ||B_{0, P_{cp} \to S_0}||_F = ||M_{ss, P_0 \to S_8}||_F = 0.0`).
   - Consequently, in `exact_8x8_decoupled`, `v_0[P_0] = 0.0` AND `v_0[\text{CROSS}] = 0.0`, making `det(U_5[3:5, 3:5]) = 0` (`chi2 = 42500.0` sentinel) and killing ALL charged-sector Schur off-diagonals (`||U_{32}||_F = ||U_{23}||_F = ||D_{23}||_F = ||L_{23}||_F = 0.0` identically when `v_0[\text{CROSS}] = 0`).
2. **P3 (Full 17-observable `5p_A` fit using decoupled `v_0` FAILED, `chi2 = 1.78e6`):**
   - Even adding an explicit `P_0` component `c_{P_0} \approx 0.02` to `v_0` from the decoupled `6x6` `P_{cp}` block fails at `chi2 = 1,780,852 .. 1,793,767` (`t/c` pull `-1029.8\sigma`, `V_{us}` `+497.0\sigma`), because `U_{32}, U_{23}, D_{23}, L_{23}` require `v_0[\text{CROSS}] \ne 0` (`CRY-1626` leaves `U_c = U_{33}` with zero diagonal once `v_0[\text{CROSS}] = 0`).

### Confirmed Predictions & Key Positive Finding
1. **P1a CONFIRMED (`rank(M_{4X}^{(40)}) = 24`):**
   - Both bare `E_8` and tower-weighted `M_{4X}^{(20)}` have rank `12`, `M_{4X}^{(ss)}` has rank `12`, and `M_{4X}^{(40)}` has exact **rank `24`** (`16` zero modes: `8` in `L^0+\bar{L}^0`, `8` in `S_{20}`).
   - In `M_{40}(\Lambda_{4X})`, `24` singular values scale as `O(\Lambda_{4X})` (`[3.66e5..1.47e6]` at `\Lambda_{4X}=10^4`; `[3.66e13..1.47e14]` at `10^{12}`), leaving `6` `P_{cp}` states (`sv = 0.0873..37.98`) + `2` `P_0` states (`sv \to 0`).
2. **P2 CONFIRMED (Decoupled `6x6` `P_{cp}` at `5p_A`):**
   - At `c_{25} = 0.535474`, the exact `8x8` (`6x6` active `P_{cp}`) block gives `(s^2_{12}, s^2_{23}, s^2_{13}, r_{21}) = (0.09878, 0.78172, 0.10211, 0.11425)` (`chi2 = 6393.91` with `5p_A` charged matrices).
3. **P3 PARTIALLY SUCCEEDED (`N_\nu = 3` + PMNS `chi2 < 20` recovered with `c_{18} H_{18}`!):**
   - `c_{25}` alone fails (`pmns_chi2 >= 1422.4` at `c_{25} = 2.9`).
   - Adding `c_{18} H_{18}` (`H_\nu = (H_{38} + c_{25} H_{25} + c_{18} H_{18})^*`) on the decoupled `6x6` `P_{cp}` block (`N_\nu = 3` satisfied!) hits **`pmns_chi2 = 11.456`** at **`(c_{25}, c_{18}) = (0.37100, -0.38100)`**:
     $$(s^2_{12},\; s^2_{23},\; s^2_{13},\; r_{21}) = (0.29385,\; 0.51831,\; 0.02272,\; 0.02930).$$
   - Combined with `5p_A`'s `v_0` on the charged sectors (`Uc0, Dc0, Lc0`), the full 17-observable score is **`chi2 = 13.687 < 20`** (PMNS pulls `[-1.12, -2.97, +1.16, -0.24]\sigma`). Adding `c_{13} H_{13}` gives no further improvement (`c_{13} = 0.0`).

---

## Slips & Limits

- **Float64 condition-number limit at `\Lambda_{4X} = 10^6`:** In `20_seesaw` and `40_direct`, because `P_0` only couples via `O(1)` `B_0, M_{ss}` off-diagonals to `O(\Lambda_{4X})` cross states, `P_0`'s `sv` scales as `O(1/\Lambda_{4X})`, giving `1/sv^2 ~ 10^{12}` in `G_{20i}` alongside `O(10^{-16})` `CROSS` entries (`cond > 10^{28}`). `pinvh(G_{20i}[:10,:10])` then produces spurious negative eigenvalues (`-22.29, -3.70`) and flips `v_0` onto `CROSS`. Resolved cleanly by using the exact analytical `8x8` (`6x6` `P_{cp}`) decoupling limit.
- **No exact `Q(\lambda_n)` / `mpmath` 70-dps check** and **no Lean proof** in this run (pure `float64`).

---

## STRUCTURE vs READING (and New Relative to `CRY-1695`, `CRY-1622`, `CRY-1626`, `CRY-1709`, `CRY-1731`, `run2064`)

- **STRUCTURE:**
  1. In the full `40x40` neutral block, `S_{4X} = \{m_{4X}, m_{X4}\}` acts in the `E_8` adjoint with exact rank `24` (`12` on `L^0+\bar{L}^0` + `12` on `S_{20}`), cleanly decoupling all `6` cross `L^0` states + `12` cross `S_{20}` movers (`N_\nu = 3`).
  2. On the remaining `8x8` (`P_{cp} \oplus P_0`) subspace, `P_0 = {4, X}` (`L^0_{4X}, \bar{L}^0_{4X}` and movers `(4,X), (X,4)`) decouples **identically (`0.0`)** from `P_{cp}` in both `B_0` and `M_{ss}`, leaving an exact `6x6` `P_{cp}` seesaw (`rank = 6`).
  3. On `U_5, D_5, L_5`, setting `v_0[\text{CROSS}] = 0` forces `||U_{32}||_F = ||U_{23}||_F = ||D_{23}||_F = ||L_{23}||_F = 0.0` identically; thus the charged-sector Schur mechanism (`U_c` rank `3` via `CRY-1626`) **structurally requires** nonzero `CROSS` weight in the Higgs VEV `v_H`.
  4. On the decoupled `6x6` `P_{cp}` block (`N_\nu = 3`), `H_\nu = (H_{38} + 0.371 H_{25} - 0.381 H_{18})^*` yields `pmns_chi2 = 11.456` (`13.687` across all 17 observables with `5p_A` charged matrices).
- **READING:** `N_\nu = 3` via `m_{4X}` in `40x40` is compatible with realistic PMNS once `H_{18}` enters `H_\nu`, **but** the Higgs VEV vector `v_H` driving charged fermion masses (`P_0` + `2.4%` `CROSS` + `P_{cp}`) cannot be identified with the decoupled light-neutrino `P_{cp}` seesaw eigenvector `v_0` alone.

---

## Next Computation

Test whether a two-scale `4 -> X` symmetry breaking — where `m_{4X}` lifts `L^0_{\text{cross}}` and `S_{20,\text{cross}}` at `\Lambda_{4X} \gg M_Z` for `N_\nu = 3`, while the electroweak Higgs VEV `v_H` comes from a separate `L^0` direction (e.g. `e_{P_0} + \epsilon\,\text{CROSS} + \dots` or `G_{10}` from `M_{40}` at finite `\Lambda_{4X}` / `v_H` minimizing the `E_8` quartic/modem potential) — simultaneously reproduces `chi2_{17} < 10` with `(c_{25}, c_{18}) \approx (3/8, -3/8)` and `N_\nu = 3` at 70-dps precision.
