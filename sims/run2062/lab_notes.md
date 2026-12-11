# Run 2062 Lab Notes: Exponential, Rapidities, & Non-Diagonal `Z_10` Leg Metric Hunt

**Date:** 6 Dec 2026  
**Status:** Pre-run searches, scope, and falsifiable predictions written BEFORE creating or running `sims/run2062/run.py`.

---

## Searched First (per `the working rules`)
1. `.venv/bin/python scripts/registry.py find "Zamolodchikov Toda E9_Phi5 pocket det 125"` and `.venv/bin/python scripts/seen.py "Zamolodchikov Toda E9_Phi5 pocket"` -> 0 multi-keyword hits on the full string.
2. `.venv/bin/python scripts/registry.py find "Mercator rapidity exponential wave function renormalization s10"` and `.venv/bin/python scripts/seen.py "Mercator rapidity exponential metric s10"` -> 0 multi-keyword hits on the full string.
3. Focused follow-up searches:
   - `.venv/bin/python scripts/registry.py find "CRY-568"` -> 9 records (`CRY-568`, `CRY-571`, `CRY-1720`, etc.): `E8` affine Toda mass matrix $M^2 = \sum_{i=0}^8 n_i \alpha_i \alpha_i^T = 30 - \sum_{i=0}^8 n_i s_i$, $\operatorname{tr} M^2 = 60$, $\det M^2 = 720^2$, eigenvalues $60\,\mathrm{PF}_a^2 / S$ from two quartics, $\lambda_{\max}/\lambda_{\min} = (\sin(\pi/6)/\sin(\pi/30))^2 \approx 22.88$.
   - `.venv/bin/python scripts/registry.py find "Toda mass"` -> 3 records including `CRY-681` (`E9_Phi5` pocket: rank 4, $\det = 125 = 5^3$, $A_4^*(5)$ theta series, $T_9$ of order 5, $\mathbb{Q}(\varphi)$ plane norms; `E13_Phi8`: $\det = 196$), `CRY-1780` (`run2020`).
   - `.venv/bin/python scripts/registry.py find "pocket 125"` / `"Phi5 pocket 125"` / `"Mercator rapidity"` and `.venv/bin/python scripts/seen.py "Phi5 125"` / `"Mercator rapidity"` -> 0 hits; `SPINE-INDEX.md` inspected for `CRY-568`, `CRY-563`, `CRY-1255`, `CRY-1281`.
4. Synthesis & prior run cross-check: `notes/mass-identity-synthesis.md` and `sims/run2061/lab_notes.md` (`run2061` ruled out low powers of single/2-step `Q_N` and `mu2` pocket projections for `s_10 = (1/M1, 1/M2, 1)`, closest `Q38^5` at `1.242x` and `chi2 >= 161k` on `mu/e, tau/mu`).

---

## What is Tested & Why

Target reference (`5p_A` in `run2059`/`run2060`/`run2061`): $M_2 = 21.192537$ ($\approx 5\varphi^3 = 21.180340$), $M_1 = \varphi^2 M_2^2 = 1175.820914$ ($\approx 25\varphi^8 = 1174.467844$), $s_{10} = (1/M_1, 1/M_2, 1)$ on $P_c = \{1, 2, 3\}$ (tick's-frame labels), with $\ln M_1 / \ln M_2 = 2 + 2\ln\varphi / \ln M_2 = 2.315172$.

- **(a) Log-ratio / exponential origin of $M_1 = \varphi^2 M_2^2$ (`w1`, `w2`):**
  - Extract native place-quantities $(L_1, L_2, L_3)$ on $P_c = \{1, 2, 3\}$ (on $Q_u, u^c, e^c, Q_d$ in tick-frame labels, and on copies $(1,2,3)$ in old labels, testing two reflection orders `std_ord`/`STANDARD_ORDER` and `literal`/`FG`-bipartite) from:
    1. $E_{38}$ Mercator modem (`phi_orb`, `alpha_orb`, `omega_orb`, `u_orb`, `alpha_orb/omega_orb`, `N_orb`, `psi2`, `sech2` and their logs) + pocket-Mercator (`alpha_N, omega_N, phi_N` from $Q_N, Q_N^2$ for $N \in \{12,13,14,18,25,38\}$).
    2. Coxeter billiard / wave invariants (`kp, km, mu2, kp/km` and their logs across $E_{10}\dots E_{38}$).
    3. Pocket projections $Q_N$, $Q_{38,K_8^{-2}}$, $J_{13}, J_{18}, J_{25}$, tower Hermitian pairings $H_N$, seesaw $B_0 B_0^\dagger$ and $G_{10}$, and $E_N$ inverse Cartan Green's forms $(C_N^{-1})|_{8\times 8}$ ($N=10\dots 38$).
  - Test both $L_1 - L_3 = 2(L_2 - L_3)$ (up to $2\ln\varphi/c$) and $(L_1 - L_3)/(L_2 - L_3) \approx 2.315172$, evaluate $Z_{10} = \exp(-c\,\operatorname{diag}(L - L_3))$ (with and without $\varphi^2$ shift) and linear/polynomial combinations in $(c, \varphi)$ across $\{E_{12}, E_{13}, E_{18}, E_{25}, E_{38}\}$ directly in the 17-observable `SIGMA17_PDG` score (`get_sm_3L_Mt(1e16, True)`).

- **(b) Non-diagonal $3\times 3$ Hermitian kinetic metric $Z_{10} = K_{10}^{-p/2}$ (`w3`, `w4`):**
  - Construct full non-diagonal $3\times 3$ Hermitian matrices $K_{10}$ on `10` roots ($Q_u, u^c, e^c, Q_d$ on $P_c$) from:
    - $Q_N$ ($N \in \{12,13,14,18,25,38\}$, $Q_{38,K_8^{-2}}$, $J_{13}, J_{18}, J_{25}$) both direct $3\times 3$ and Schur-reduced $5\to 3$ ($P_c + P_0$),
    - Complex Hermitian $H_{\text{tower}}$ ($H_{38}, H_{25}, H_{18}, H_{13}, H_u, H_d, H_\ell, H_\nu$) direct $3\times 3$ and Schur $5\to 3$,
    - $B_0 B_0^\dagger$ and $G_{10}$ mapped to $P_c$ ($3\times 3$ on $P_{cp}$ complement and Schur $10\to 3$),
    - $E_N$ Cartan Green's blocks $(C_N^{-1})|_{8\times 8}$ on $P_c$ ($3\times 3$ and Schur $5\to 3$).
  - Apply Hermitian matrix functions $Z_{10} = K_{10}^{-p/2}$ (and $\exp(-c\,K_{10})$, normalized to $\lambda_{\max}(Z_{10}) = 1$, with $c_d = -\lambda_{\min}(Z_{10})$) directly in `Uc = Z_10 U_raw Z_10`, `Dc = Z_10 D_raw diag(sdc)`, `Lc = Z_10 L_raw` against `SIGMA17_PDG`, fixing the rest at `5p_A` and optimizing `[xi_u, c25, au, ad]` (plus `p` or `c` when continuous). Compare non-diagonal $Z_{10}$ vs sorted-eigenvalue diagonal $Z_{10}$ to isolate off-diagonal basis-rotation effects.

- **(c) Where does $5\varphi^3 = 21.18034$ ($M_1 = 25\varphi^8 = 1174.47$) live in $E_8\dots E_{38}$? (`w5`, `w6`):**
  - Audit (1) $E_8$ Zamolodchikov $M^2 = 30 - \sum_{i=0}^8 n_i s_i$ Toda spectrum (`CRY-568`), ratios, root expectations, and $P_c$ blocks; (2) $E_9(\Phi_5)$ pocket ($\det = 125 = 5^3$, `CRY-681`) in both `STANDARD_ORDER` and `LITERAL_ORDER`/`FG(9)` bipartite order, its Gram, inverse Gram, $E_8$ projection, and $\mathbb{Q}(\varphi)$ invariants; (3) Coxeter traces $\operatorname{tr}(T_N^k)$, Cartan determinants $\det C_N = 9 - N$ and minors, $C_N^{-1}$, $K_8$ ($\det = 1711$), and Salem invariants ($\lambda_N, D(N), \lambda_N^k, \kappa_m$) across $E_8\dots E_{38}$.

---

## Pre-Run Falsifiable Predictions

- **P1 (Task a — Log-ratio `2.0` vs `2.315`):** Among single native place-quantities $(L_1, L_2, L_3)$ on $P_c$, at least one Mercator/billiard/Green quantity will show a clean log-ratio $(L_1 - L_3)/(L_2 - L_3)$ within `5%` of `2.0` or `2.3152` in natural $(1,2,3)$ order; falsified if no single native quantity hits within `5%`, or if every single-quantity `exp(-c * L)` fit yields `chi2 > 1000` on `SIGMA17_PDG` (`mu/e, tau/mu` `0.05%` precision).
- **P2 (Task a — Multi-pocket `(c, phi)` combinations across `E12..E38`):** A 1-parameter exponential `exp(-c * L)` built from a locked `(1, phi)` combination across `{E12, E13, E18, E25, E38}` will improve on `run2061`'s `161k` floor, and we test whether any simple `O(1)` rational/$\varphi$ combination reaches `chi2 < 50` in the 4-param `[xi_u, c25, au, ad]` fit (falsified if all locked combinations stay at `chi2 > 100` and only a tuned 2-coefficient fit matches `(M1, M2)`).
- **P3 (Task b — Non-diagonal $3\times 3$ `K_10^{-p/2}` vs diagonal):** Non-diagonal $3\times 3$ Hermitian $Z_{10} = K_{10}^{-p/2}$ will shift CKM/PMNS mixings relative to diagonal sorted-eigenvalue `Z_10`; however, for discrete half-integer/integer `p` on single-pocket `K_10`, we predict `chi2` will remain `> 1000` unless `K_10`'s eigenvalue ratios match `1175.8 : 21.19 : 1` within `< 0.5%`, and we test whether continuous `p` or `exp(-c * K_10)` breaks below `chi2 < 100`.
- **P4 (Task c — `5*phi^3` and `25*phi^8` in `E8..E38`):** Raw eigenvalues of $E_8$ Toda $M^2$ (`max/min = 22.88`) and $E_9(\Phi_5)$ Gram ($\det = 125 = 5^3$) will NOT directly equal $5\varphi^3 = 21.18034$ within `0.1%`, whereas `5^3 = 125` appears as $\det(E_9(\Phi_5))$ and $\varphi$ as the $\Phi_5$ Coxeter golden ratio; any exact or `< 0.1%` match to $5\varphi^3$ or $25\varphi^8$ in Coxeter traces, Cartan minors, or Salem invariants will be flagged cleanly (and its absence reported plainly if none occurs).
- **P5 (Order & Labelling Invariance):** Intrinsic spectra ($\det E_9(\Phi_5) = 125$, Toda $M^2$ eigenvalues, $\det C_N = 9 - N$, $\lambda_N$) are invariant between `STANDARD_ORDER` and `LITERAL_ORDER`/`FG` bipartite order, while root-level place vectors depend cleanly on tick-frame ($P_c = \{1,2,3\}$) vs old-label (`copy = 1,2,3`) conventions.

---

## Verified Results (`sims/run2062/run.py`, `12.33s`, Pure Float64, Exit `0`)

Full output in [sims/run2062/out.txt](file://<local-path>) and structured JSON in [sims/run2062/results.json](file://<local-path>).

### Failed Predictions (Plainly Reported First)

1. **P3 (Task b — Non-diagonal $3\times 3$ Hermitian $Z_{10} = K_{10}^{-p/2}$ and $\exp(-c K_{10})$) FAILED COMPLETELY:**
   - Across `264` non-diagonal $3\times 3$ Hermitian matrices $K_{10}$ (`Q_N`, `Q_N` Schur `5->3`, `H_tower`, `B_0 B_0^H`, `G_{10}`, `(C_N^{-1})[:8,:8]`) and `2,746` $(K_{10}, p)$ pairs (`w3`), **every non-diagonal `K_{10}^{-p/2}` fails badly** in the 17-observable `SIGMA17_PDG` 4-param fit `[xi_u, c25, au, ad]`: best is `Q18_UC_3x3^{+4}` (`p=-8`, `chi2_4p = 397,225.29`, `max17 = 11.635x`), `Q25_EC_3sq^{+6}` (`chi2_4p = 463,755.63`), `H38_c0_QU_3x3^{+2}` (`chi2_4p = 1,284,671.91`). Even continuous `p` (`w4`) reaches only `chi2_5p = 1,128,327.15` (`Q25_QU_sch`, `p = 9.1634`), and non-diagonal matrix exponential `exp(-c K_10)` (`w4`) reaches only `chi2_5p = 571,511.58` (`Q38_c0_QU_sch`, `c = 7.1684`, `max17 = 14.44x`).
   - Crucially, non-diagonal off-diagonal mixing (`off_frac = 0.20..0.83`) performs **10x to 260x worse** than the sorted-eigenvalue diagonal counterpart on the same matrix (`Q18_QU_3x3`: `3,631,736` non-diag vs `13,766` sort-diag; `Q38_c0_QU_sch` exp: `571,512` vs `26,516`). Thus $Z_{10}$ cannot carry large off-diagonal rotations in $P_c = \{1, 2, 3\}$ without destroying the `E8` CKM/PMNS alignment already present in $U_{\text{raw}}, D_{\text{raw}}, L_{\text{raw}}$.
2. **P2 (Task a — Locked 2-pocket `(c, phi)` linear combinations across `E12..E38`) PARTIALLY FAILED:**
   - None of the `8` clean-coefficient pairwise combinations in `w2` (`-1/2 G_CNinv_E13 + G_CNinv_E38`, `pi * G_CNinv_E25_QU5_sch + G_CNinv_E38_diag_EC`, `phi^3 * G_CNinv_E18_QU5_sch + G_CNinv_E38_diag_QU`, etc.) beat `chi2 = 100` (`best = 126.78`, `max17 = 1.1442x` for `pi*G_CNinv_E25_QU5_sch + G_CNinv_E38_diag_EC`), because `0.14%..0.44%` residual ratio errors trip the `0.05%` `mu/e, tau/mu` constraints.
3. **P1 (Task a — Single-quantity Mercator rapidity `phi_orb`):**
   - `E38` Mercator `phi_orb, alpha_orb, omega_orb, N_orb` did **not** make the top 12 near `R_log = 2.3152` or `2.0`. Instead, the surprise winner came from **`E18` Coxeter billiard waves** (`kp, km`) and **`Q13` / `E10` (`R_log = 2.0`)**.
4. **P4 (Task c — `5*phi^3` and `25*phi^8` in `E8..E38`):**
   - Confirmed as predicted that neither `E8` Toda $M^2$ (`lam_max/lam_min = 22.8808`, `lam[7] = 19.4794`, `7.2%..8.0%` off) nor `E9(\Phi_5)` eigenvalues (`det = 125 = 5^3`, `FG9` `ev_G[3]/ev_G[0] = 22.0049`, `3.89%` off) nor Cartan determinants (`9 - N`) nor Coxeter traces (`tr(T_N) = -1, tr(T_N^2) = 1`) match `5*phi^3 = 21.18034` or `25*phi^8 = 1174.4678` within `0.5%`.
   - Across `~3,000` Salem/minor trials in `w6`, `4` hits land within `0.2%`: `E20_lam^11 = 21.175882` (`0.021%` from `5*phi^3`), `E24_5*lam^8 = 46.986073` (`0.016%` from `phi^8`), `E38_lam^20 * phi^3 = 1172.846565` (`0.138%` from `25*phi^8`), `Q25_tr = 4.228311` (`0.183%` from `phi^3`). Without a derivation of why `E20` or `lam_38^20` should enter, these Salem coincidences remain unforced leads.
5. **P5 (Order invariance) — Nuanced Split:**
   - Intrinsic algebraic invariants (`lam_N` to `1.34e-8`, `det E9_Phi5 = 125`, `det C_N = 9 - N`) are invariant across `std_ord`, `fg_ord`, and `rev_ord`. However, `E9(\Phi_5)` `E8`-projected eigenvalues and `E18_kp/km` place ratios **depend on the Coxeter reflection order** (`R_log = 1 + lam_18` holds in `std_ord(18)` and fails in `fg_ord(18)` and `rev_ord(18)`).

---

### Key Positive Structural Results

1. **Task (a) — Exact `1 + lam_18` Geometric Step Law in `E18` Coxeter Waves (`w1`):**
   - In `std_ord(18)` (the same standard reflection order `(4,2,3,5,1,6,7,8,9..18)` used across Tier 1), the `E18` Coxeter wave eigenvectors `kp` and `km` (`T_18 v_p = lam_18 v_p`, `T_18 v_m = lam_18^{-1} v_m`, `lam_18 = 1.31591443`) have **exact place step ratio** across `P_c = {1, 2, 3}` (identical for `QU, UC, EC, LM, DC` in tick-frame AND `old_u, old_ec` in old-label `copy = 1,2,3`):
     - `E18_km_nat` (`QU, UC, EC`): `R_log = (L_1 - L_3)/(L_2 - L_3) = 1 + lam_18 = 2.31591443` (`0.032%` from target `2 + 2 ln(phi)/ln(M2) = 2.3151724`!).
     - `E18_kp_nat` (`QU, UC, EC, old_u`): `R_log = 1 + lam_18^{-1} = 1.759928` (`2.315914` in reverse order `(3,2,1)`).
   - Plugging `Z_10 = exp(-c * (L - L_3))` directly into `SIGMA17_PDG` (with the rest fixed at `5p_A`):
     - **0 extra scaling params** (`c` locked to `ln(M2_ref)/(L_2 - L_3) = 3.550582` on `E18_kp[rev]` or `-103.984089` on `E18_km_nat`): **`chi2_raw = 24.59`**, and 4-param `[xi_u, c25, au, ad]` gives **`chi2_4p = 13.37` (`max17 = 1.0393x`)**.
     - **1 scaling param** (`c_opt = 3.548756` on `E18_kp[rev]`, `M1 = 1174.21`, `M2 = 21.1593`, `M1/M2^2 = 2.6227` vs `phi^2 = 2.6180`): **`chi2_5p = 3.7392` (`max17 = 1.0140x`, `Vus +1.40s`, `mu/e +0.42s`, `tau/mu -0.12s`)** — matching `run2060`'s `2p_sqrt3` (`3.742`) while replacing the two independent scales `(M1, M2)` and `phi^2` tie with a **single** exponential coupling `c` on the native `E18` wave!
   - **Order-dependence caveat:** Under `fg_ord(18)` (`R_km18_nat = 1.5009`, `R_kp18_nat = 0.0161`) and `rev_ord(18)` (`R_km18_nat = 1.0070`, `R_kp18_nat = 1.7437`), this `1 + lam_18` ratio does NOT hold; it is specific to `std_ord(18)` (`(4,2,3,5,1)` tick core + `6..18` tail).

2. **Task (a) — Exact `R_log = 2.000000` Laws (`Q13_EC5_eig` & `ln(E10_kp)_EC`) (`w1`):**
   - `Q13_EC5_eig` (`[0.369398, 4/7, 0.773459]`) and `ln(E10_kp)_EC` (`[1.586558, 1.748916, 1.911273]`, `std_ord` only) both satisfy `L_1 - L_3 = 2 (L_2 - L_3)` **to machine precision (`0.000%`)**, so `exp(-c*(L - L_3)) * diag(phi^{-2}, 1, 1)` reproduces `5p_A` identically (`chi2_4p = 2.71`, `max17 = 1.0124x`).

3. **Task (c) — Exact `E8` Toda & `E9_Phi5` (`det = 125 = 5^3`) Audit (`w5`, `w6`):**
   - `E8` Toda `M^2 = 30 - sum_{i=0}^8 n_i s_i` verified exact (`tr = 60`, `det = 518400`, `lam_max/lam_min = 22.880783`).
   - `E9(\Phi_5)` verified exact integer `det(G) = det(G_e) = 125 = 5^3` (`G_m = 0`) across all 3 orders (`FG9_bipartite`, `std_ord9`, `TICK_STD_0to9`). `std_ord9` and `TICK_STD_0to9` coincide identically (`ev_G = [0.640797, 1.533372, 8.078659, 15.747172]`, flat `Q_phi5_diag_EC = Q_phi5_diag_QU = [0.8, 0.8, 0.8]`), whereas `FG9_bipartite` gives `ev_G = [0.594875, 1.909830, 8.405125, 13.090170]` and `Q_phi5_diag_EC = [1.2, 2.0, 0.8]`.

---

## STRUCTURE vs READING
- **STRUCTURE:**
  1. In `std_ord(18)`, `E18` Coxeter wave differences on $P_c = \{1,2,3\}$ (and old-label copies `1,2,3`) form a geometric step ratio `1 + lam_18 = 2.31591443`, giving `Z_10 = exp(-c * (L - L_3))` at `c = 3.548756` (`chi2_5p = 3.7392`, `max17 = 1.0140x`). This ratio is absent in `fg_ord(18)` and `rev_ord(18)`.
  2. `Q13_EC5_eig` and `ln(E10_kp)_EC` (`std_ord`) satisfy `L_1 - L_3 = 2(L_2 - L_3)` identically.
  3. Non-diagonal $3\times 3$ Hermitian `K_10^{-p/2}` and `exp(-c K_10)` (`264` matrices from `E8..E38`) fail universally (`chi2 >= 397k` power, `>= 571k` exp), performing `10x–260x` worse than sorted-diagonal `Z_10`.
  4. `det(E9_Phi5) = 125 = 5^3` across all orders; neither `E8` Toda `M^2` nor `E9_Phi5` nor Cartan/trace invariants hit `5*phi^3 = 21.18034` or `25*phi^8 = 1174.47` within `0.5%` (only Salem trial hits `E20_lam^11 = 21.1759` and `E38_lam^20 * phi^3 = 1172.85`).
- **READING:**
  - `Z_10` must be diagonal (exponential of a place-scalar along $P_c$) rather than a non-diagonal $3\times 3$ Hermitian metric in the generation basis; the near-`2.315` hierarchy $M_1 \approx \varphi^2 M_2^2$ naturally matches a single exponential `exp(-c * E18_kp/km)` in `std_ord(18)` because `1 + lam_18 = 2.31591` sits `0.032%` from `2 + 2 ln(phi)/ln(M2)`, though why `c = 3.5488` (and why `std_ord(18)` is selected) remains open.

## Limits
- Pure `float64` (`scipy.optimize.least_squares` / `la.eigh` / `la.svd`), except exact Python integer/Fraction verification for `det(E9_Phi5) = 125`; no `70-dps` `mpmath` check; `w1` `max_std_vs_fg_diff` reflects unnormalized `kp`/`km` eigenvector norms across orders (resolved cleanly in `order_audit` via scale-free `R_log`).
- Relative to `run2061` (`w1`, `w8`, `chi2 >= 161k`), `run2062` drops 1-parameter `Z_10` fitting all the way from `chi2 = 161,327` to **`chi2 = 3.74`** (`E18_kp/km`) while decisively closing the non-diagonal `3x3` `K_10^{-p/2}` hypothesis.

## Next Computation
- Test whether **`c = 3.5488` on `E18_kp` (or `c = -103.93` on `E18_km`)** has an exact normalization-independent framework form (`c_norm * (kp / |kp|)` or `ln(D(38))` / `phi^k` / `pi`) AND whether `E18`'s `(4,2,3,5,1)` reflection order is forced by matching `tick.STANDARD_ORDER` on `E_8`, alongside extending the same exponential `exp(-c * L)` test to colour-split `s_{d^c} = (c25, 1/B, B)`.

