# Run 2064 Lab Notes: True Heavy-Sector Schur, Normalized `xi_u ~ 14`, & `N_nu = 3` (`4 -> X`)

**Date:** 2026-12-06  
**Status:** Completed (`exit 0`, `0.138s`, pure `float64`, `out.txt` read in full).  
**Frame / Coxeter Order:** `tick_frame_label` (`{1, 2, 3, 4, X}`), standard Coxeter order `std_ord` (`tilde{g}_8` invariance across standard and bipartite orders is on file in `CRY-1781`).  
**Guide:** `get_sm_3L_Mt(1e16, True)` and `SIGMA17_PDG` from `sims/run2057/run.py`, plus `5p_A` (`chi2 = 2.714`) from `sims/run2060/run.py`.

---

## Searched First (per `the working rules`)

1. `.venv/bin/python scripts/registry.py find "4 -> X" Schur heavy seesaw` -> 7 records (`CRY-470`, `CRY-1193`, `CRY-1695`, `CRY-1704`, `CRY-1781`, etc.).
2. `.venv/bin/python scripts/registry.py find neutrino N_nu L0 S20` -> 5 records (`CRY-1622`, `CRY-1695`, `CRY-1761`, etc.).
3. `.venv/bin/python scripts/seen.py Schur heavy 4X xi_u` (10 matches: `sims/run2061/lab_notes.md`, `notes/mass-identity-synthesis.md`, `sims/run1832/lab_notes.md`) and `.venv/bin/python scripts/seen.py N_nu L0` (0 lines).
4. Checked `SPINE-INDEX.md` (`fourth-and-the-z`, `mass-joins-two`, `higgs-and-neutrinos`), `notes/mass-identity-synthesis.md`, and `sims/run2061/lab_notes.md`.

---

## What Was Tested & Why

1. **Part (a):** Fixed `run2061` `w4`'s non-perturbative `5x5` and `5x10` extraction via full SVD `U, S, Vh = la.svd(Mf, full_matrices=True)` selecting the 3 light modes by `||U[:3, k]||^2 + ||Vh[k, :3]||^2`, comparing `literal_5x10` vs `proj_2x2` (projecting `D5, L5` heavy columns onto the 2D row space of `M_HH`) vs `lifted_10x10` (lifting the 5D `ker(M_HH)` by `M_big * I_5`), and scanning finite `\Lambda_{4X}`.
2. **Part (b):** Audited exact norms, singular values, condition numbers, and entry magnitudes of `U5` (`5x5`), `D5` (`5x10`), and `L5` (`5x10`), testing (1) unit-Frobenius-normalizing `H_u, H_d, H_l`, (2) restricting `D5, L5` heavy blocks from `2x7` down to `2x2` (`P_0 + cross_even/odd/sv0/M_4X`, `P_0`-only, `CROSS`-only), and (3) direct `M_3H (M_HH + \Lambda M_{pert})^{-1} M_H3`.
3. **Part (c):** Built the explicit `20x20` `4 -> X` mover block `M_{4X}^{(20)}` on `L^0 + \bar{L}^0` (and `40x40` `M_{40} = [[\Lambda_{4X} M_{4X}^{(20)}, B_0], [B_0^\dagger, M_{ss}]]`) plus `S_{20}` `4/X`-weighted `M_{ss}`, scanning `\Lambda_{4X}` to test lifting the 6 cross `L^0` states above `M_Z/2` while checking `P_{cp}` neutrinos, `r_{21}/r_{31}`, and PMNS.

---

## Pre-Run Predictions vs Observed Results (Failed Predictions Plainly First)

### Failed / Refuted Predictions (Plainly Stated First)
1. **P(b1) / Operator-normalization hypothesis for `\xi_u ~ 14` FAILED (`chi2 = 6123.7`):**
   - `||H_u||_F = 63.901`, `||H_d||_F = 54.914`, `||H_l||_F = 80.959`, `||H_\nu||_F = 85.202` (`Hd/Hu = 0.8594`, `Hl/Hu = 1.2669`) — all `O(1)` relative to each other, NOT `O(14)`.
   - Unit-Frobenius normalizing `H_u, H_d, H_l` leaves `\xi_u = 13.958` unchanged (vs `13.976`), shifts compensated `\tan\beta` from `\pi` to `3.6637`, and breaks `\tau/b` by `Hd/Hl = 0.6783` (`chi2 = 6123.74`).
   - Direct `M_3H (M_HH + \Lambda M_{pert})^{-1} M_H3` (across `M_{pert} = H_\nu` or `I_2` / `4X`-cross suppression, raw or unit-Frobenius `H_f`) yields `\xi_u / \xi_d <= 1.118` (and drops to `0.0009..0.95` at large `\Lambda`), NEVER `\sim 14`.
2. **P(a2) / Finite physical `\Lambda_{4X}` window FAILED (`chi2 >= 7582` below `1e4`):**
   - With `sqrt(\Lambda)` off-diagonal scaling on `proj_2x2`, `chi2` stays `5.19e5` at `\Lambda = 0.1`, `2.05e5` at `10`, `7581.6` at `1e3`, `146.63` at `1e4`, and only reaches `2.781` at `1e6`. Without `sqrt(\Lambda)` scaling on `M_3H`, minimum `chi2` is `355,767.5` (`\Lambda = 0.5`).
3. **P(c2) / Simultaneous `N_\nu = 3` + PMNS preservation under `M_{4X}^{(20)}` FAILED (`chi2 = 1556.6` at `\Lambda_{4X} \to \infty`):**
   - Although `\Lambda_{4X} M_{4X}^{(20)}` cleanly pushes ALL 6 `CROSS` states to `5.28e7 .. 1.18e8` (`5e7 x` light `P_{cp}` at `\Lambda_{4X} = 1e6`, scaling linearly as `\Lambda_{4X}`), decoupling `CROSS` inside `G_{20i}` shifts PMNS from `(s^2_{12}, s^2_{23}, s^2_{13}, r_{21}) = (0.3043, 0.5543, 0.02188, 0.02988)` at `\Lambda_{4X} = 0` to **`(0.08674, 0.98600, 0.01806, 0.03184)`** at `\Lambda_{4X} \to \infty` (`chi2_{5pA} = 1556.57`, `max17 = 3.5395x`).
   - Lifting `S_{20}` in `M_{ss}` (`only_4X_X4` or `all_12_touching_4_or_X` up to `1e6`) also fails to decouple all 6 cross states cleanly above `P_0` (`G_{10}` mode 4 is `5.6..554x` above mode 2) and breaks PMNS (`chi2 = 6324..6455`, `s^2_{23} = 0.14..0.21`).
4. **P(b2) Confirmed-Negative (`2x7 -> 2x2` restriction breaks `5p_A`, `chi2 >= 51,922`):**
   - Every `2x2` restriction built from `P_0` + one `CROSS` combination gives `chi2_{5pA} = 89,005 .. 426,986` (`51,922 .. 139,829` even refitting all three `\xi_u, \xi_d, \xi_l`).

### Confirmed Predictions & Exact Structural Findings
1. **Part (a) — Two `w4` bugs identified & `5p_A` convergence verified (`P(a1)` CONFIRMED):**
   - First, in `run2061` `w4`, besides `eigh(Mf^H Mf)[:3]` grabbing `5x10` right-null modes, `Mf[3:, 3:]` had a **sign bug** `-(M_big / lamH) e^{-i \theta}` (giving `M_33 + \xi M_{sch}` instead of `M_33 - \xi M_{sch}`!). Fixing to `+(M_big / lamH) e^{-i \theta}` restores exact Schur convergence.
   - Second, `D_LH` and `L_LH` have nonzero overlap on `ker(M_{HH})` (`sv = [11.939, 1.298, 0.714]` for `D`, `[8.787, 2.441, 0.581]` for `L`). Hence `literal_5x10` lifts the 3 remaining singular values to `O(\sqrt{M_{big}})` (`[35423, 690.6, 18.1]` at `1e8`, `D_light_ovR_min = 0.0`, `chi2 = 1.29e7`), whereas both `proj_2x2` (exact 2D row-space projection) and `lifted_10x10` (lifting `ker(M_{HH})` to `M_{big}`) give `ovR_min = 1.0` and converge to `5p_A` (`chi2 = 2.7140, max17 = 1.01243`):
     - `proj_2x2`: `chi2 = 146.63` (`1e4`), **`2.7807`** (`1e6`, `max17 = 1.01245`), **`2.6198`** (`1e8`, `max17 = 1.01243`, `O(1e-2)` float64 roundoff at `cond ~ 1e14`).
     - `lifted_10x10`: `chi2 = 151.44` (`1e4`), **`2.7859`** (`1e6`, `max17 = 1.01243`), `3.4376` (`1e8`).
2. **Part (b) — Exact Structural Mechanism Behind `\xi_u \approx 14` & `P_0` Vanishing in `D, L`:**
   - **Why `D, L` have `0%` `P_0` contribution (`2x6_cross_only_no_P0` = `2.71` vs `2x1_P0_only` = `0.0`):** By `CRY-1622`, `Q_{4,X} + d^c_{4X} + h` cannot cover all 5 places (`{4, X} \supset {4}`), so column `P_0 = {4, X}` of `D5[3:, 3:]` and `L5[3:, 3:]` is **identically zero**. All `D_{sch}, L_{sch}` come 100% from the `2x6` `CROSS` block `k4 <-> kX` (`||D_{37}|| = 12.12, ||D_{27}|| = 11.91` vs `||D_{33}|| = 0.0183`).
   - **Why `\xi_u \approx 14` while `\xi_d = \xi_l = 1`:**
     - Inspecting raw blocks: `||U_{sch}||_F / ||U_{33}||_F = 0.3534` (and after `s_{10}`, `||Us_{sch}||_F / ||Us_{33}||_F = 0.7899`, comparable to `||Ds_{sch}|| / ||Ds_{33}|| = 1.0431`!).
     - **HOWEVER**, by `CRY-1626`, `U_{33}` has **exact zeros on its diagonal**, so `(U_{33})_{22} = 0` and `(Us_{33})_{22} = 0` (`Us_{33}` has largest entries `(2,1) = 0.01769` and `(1,2) = 0.01008`, giving degenerate `t/c \approx 1.75` without Schur!).
     - Meanwhile `U_{sch}` concentrates most of its Frobenius norm `0.2277` in col `0` (`|U_{sch}[0,0]| = 0.1546, |U_{sch}[2,0]| = 0.1464`), which is suppressed by `s_{10}[0] = 1/M_1 = 1/1175.8`, leaving **`|U_{sch}[2, 2]| = 0.015947`** (`14.28x` smaller than `||U_{sch}||_F`!) as the ONLY top-quark `(3,3)` diagonal entry! Multiplying by `\xi_u \approx 14` lifts `|U_c[2, 2]| = 13.976 \times 0.015947 = 0.2229` to produce `t/c \approx 320` and `b/t` at `\tan\beta = \pi`.
3. **Part (c) — Exact `M_{4X}^{(20)}` Rank 12 & `N_\nu = 3` Gap vs PMNS Coupling (`P(c1)` CONFIRMED):**
   - `M_{4X}^{(20)}` has exact **rank 12** (`sv = [117.81(x4), 54.95(x4), 52.83(x4), 0(x8)]`), pairing the 6 cross states `L^0_{k4} <-> \bar{L}^0_{kX}` and `L^0_{kX} <-> \bar{L}^0_{k4}`, with **exact `0.0` coupling to `P_{cp}` and `P_0`**.
   - Adding `\Lambda_{4X} M_{4X}^{(20)}` cleanly separates `6` cross states (`sv ~ 52.8 \Lambda_{4X}`) from `3 P_{cp} + 1 P_0` (`sv = [0.020, 0.378, 0.837, 1.017]` in `8x8`), so `\Lambda_{4X} \ge 10^{11} m_{\nu_3}` pushes all 6 cross `L^0` states above `M_Z/2`. (Note `P_0 = {4, X}` stays at `O(1)` in `M_{4X}^{(20)}` unless given its own Higgs-scale mass; adding `1e2 * M_{P0}` at `\Lambda_{4X} = 1e4` leaves `G_{10}` modes `0..2` at `99.9% P_{cp}`, mode `3` at `96.9% P_0`, and modes `4..9` at `100% CROSS` lifted by `6170..341,049x`.)

---

## Slips & Limits

- **Slip caught & fixed from `run2061` `w4`:** Fixed `-(M_big / lamH)` to `+(M_big / lamH)` in `_build_Mf` (plus the `5x10` `eigh` right-null bug via full SVD `U, S, Vh`).
- **Numerical limit:** Pure `float64` loses precision in `G_{20i} = (M_e M_e^H)^{-1}` when `\Lambda_{4X} >= 1e6` (`cond ~ 1e20`); mitigated cleanly by evaluating the exact analytical `\Lambda_{4X} \to \infty` limit on the decoupled `8x8` `P_{cp} \oplus P_0` block (which matches `\Lambda_{4X} = 1e6` PMNS to `5` digits). No `mpmath`/exact `Q(\lambda_n)` run and no Lean proofs here.

---

## STRUCTURE vs READING (and What Is New Relative to Existing Records)

- **New relative to `CRY-1781`, `CRY-1695`, `CRY-1622`, `CRY-1626`, `run2061`:**
  - **STRUCTURE:** (1) Exact explanation of why `literal_5x10` SVD diverges (`O(\sqrt{M_{big}})` on `ker(M_{HH})`) while `proj_2x2` and `lifted_10x10` converge to `M_{33} - M_{3H} M_{HH}^+ M_{H3}`; (2) Proof that `P_0 = {4, X}` vanishes identically in `D5[3:, 3:], L5[3:, 3:]` by `CRY-1622`, so `D_{sch}, L_{sch}` come 100% from `CROSS`; (3) Exact structural source of `\xi_u \approx 14` (`U_{33}[2,2] = 0` by `CRY-1626` while `||U_{sch}||_F / |U_{sch}[2,2]| = 14.28`, NOT Part-2 operator norms); (4) Exact rank-12 `M_{4X}^{(20)}` pairing in `L^0 + \bar{L}^0` lifting all 6 cross states cleanly above `M_Z/2` while shifting `G_\nu` to the `P_{cp} \oplus P_0` `8x8` block.
  - **READING:** The `4 -> X` heavy mass `\Lambda_{4X}` solves `N_\nu = 3` (`B 46`, `CRY-1695`, once `P_0` plays the Higgs role), **but** reveals a sharp structural tension: `run2054`–`run2060`'s good PMNS (`s^2_{12} = 0.304, s^2_{23} = 0.554`) relied on `CROSS` sitting at the same seesaw scale as `P_{cp}` (`\Lambda_{4X} = 0`), whereas decoupling `CROSS` at `\Lambda_{4X} \to \infty` drives `s^2_{12} \to 0.0867, s^2_{23} \to 0.986`.

---

## Next Computation

Test whether lifting the 6 `CROSS` states in `L^0 + \bar{L}^0` via an intermediate/GUT-scale `4 -> X` pairing **together with** re-evaluating `H_\nu` (`c_{25}` and/or `H_{18}, H_{13}`) on the decoupled `8x8` (`P_{cp} \oplus P_0`) neutral block (or including `4 -> X` in `M_{ss}` + `B_0` asymmetrically) can recover `s^2_{12} \approx 0.307, s^2_{23} \approx 0.561` while keeping all 6 `CROSS` states above `M_Z/2`, and test whether `(U_{33} - \xi_u U_{sch})` with `\xi_u \approx 14` arises from a `Q_4, u^c_4 <-> Q_X, u^c_X` heavy-scale ratio (`M_{4X}^{(10)} \ll M_{4X}^{(5bar)}`) rather than uniform `\Lambda_{4X}`.
