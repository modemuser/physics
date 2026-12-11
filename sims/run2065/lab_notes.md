# Run 2065 Lab Notes: Exact Phase Law (`2*pi/9` Bridge, Single-Phase Generators, & Rephasing Invariants)

**Date:** 2026-12-06  
**Status:** Completed (`6.22s` wall time, 7 parallel `float64` workers, exit code `0`, `sims/run2065/out.txt` read in full).  
**Notation:** $\varphi = \sqrt{5}$, $\phi = (1 + \varphi)/2$.  
**Labelling & Orders:** Primary frame is `tick_frame_label` (`{1,2,3,4,X}`, `P0 = {4,X}`, `Pc = {1,2,3}`, `Pcp = {(1,2),(1,3),(2,3)}`); `w1` cross-checks `physics.tick.LITERAL_ORDER` vs `physics.tick.STANDARD_ORDER` and `w4` audits `old_label` (`copies 1..4`) alongside `tick_frame_label`.

---

## Searched First (per `the working rules`)
1. `.venv/bin/python scripts/registry.py find phase Schur Koide 2/9 a_u a_d a_l` -> 4 records (`CRY-1171`, `CRY-1230`, etc.): `CRY-1171` places $2/9$ on E12's ring of 9 ($\alpha\omega = 2/9$ only at $(1/3, 2/3)$ and $Q = 2/3$ on every third site); `CRY-1230` audits 9-ring shares ($Q \le 3/8$ on 3-cosets). None addresses the `5p_A` Part-3 Schur phases $(a_u, a_d, a_\ell)$.
2. `.venv/bin/python scripts/seen.py phase Schur Koide 2/9 a_u a_d a_l` -> 0 lines.
3. `.venv/bin/python scripts/registry.py find complexification rephasing CKM Jarlskog Coxeter tick phase` -> 5 records (`CRY-350`, `CRY-654`, `CRY-1779`, `CRY-1782`, etc.): `CRY-1782` (`run2023`) tested complex E38 boost fusion (`+i*Om_m`, `+i*J`, `+i*K8invJ`) and 1D unit-modulus phases; `CRY-654` studied the `A_6` chain and link-pair phases. None tested replacing `(a_u, a_d, a_l)` at `5p_A` by single-phase generators inside Parts 1–2, nor computed the `5p_A` Jacobian or random-universe null calibration.
4. `.venv/bin/python scripts/seen.py complexification rephasing CKM Jarlskog Coxeter tick phase` -> 0 lines.
5. Literature/repo cross-check: `notes/mass-identity-synthesis.md`, `sims/run2061/lab_notes.md`, `sims/run2060/run.py`, `sims/run2057/run.py` (`get_sm_3L_Mt(1e16, True)`, `SIGMA17_PDG`), and `SPINE-INDEX.md`.

---

## What Was Tested & Why
Investigated the physical origin of `5p_A` phases $(a_u, a_d, a_\ell) \approx (-0.52075, +0.30300, +0.21774)\pi$ and the sum rule $a_u + a_d + a_\ell = 0$ across 7 workers in pure `float64`:
- **`w1`:** `17x3` phase Jacobian `d(pull_i)/d(a_f)` at `5p_A`, Fisher information shares, `6p_A` relaxation (`a_u + a_d + a_l` free), leave-one-out phase shifts, and `STANDARD_ORDER` vs `LITERAL_ORDER` check.
- **`w2`:** Family 1 single-phase generators (`a_f = 0`): complex `c25 = |c25| e^{i theta}` in `H_nu` (`B0, Mss`) and/or `H_d, H_u` (7 variants, `1p` & `4p`).
- **`w3`:** Family 2 single-phase generators (`a_f = 0`): rotating complex structure `H_f = Re + e^{i theta}(i Im)`, `J -> cos(theta) J`, and Hermitian `cos(theta) Re + i sin(theta) Im` across all 4 sectors vs charged-3 sectors (6 variants, `1p` & `4p`).
- **`w4`:** Family 3 single-phase generators (`a_f = 0`): `E8` hypercharge/day-sum `exp(i c f theta)` and Coxeter tick/place phases `exp(i theta t)` on joining root `h` vs fermion legs `(Q, u^c, d^c, e^c, L)` and non-separable pair differences (18 variants, `1p` & `4p`), plus block audit of `h` in `U5, D5, L5`.
- **`w5`:** Koide `Q_L` (`1e16`, `Mt`, `pole`) vs `a_l` scan (`[0.18*pi, 0.25*pi]`), exact roots of `Q_L = 2/3`, and comparison of `2*pi/9`, `2/3 rad`, `ln(2) rad`, and `5p_A`.
- **`w6` & `w7`:** `20`-trial random-universe null calibration (`+-15%` uniform multiplicative noise on all 17 observables, fixed `SIGMA17_PDG`), multi-start fitting `5p_A`, `3p(2*pi/9, 3*pi/10)`, `3p(ln(2), 3*pi/10)`, and evaluating `0p`.

---

## Pre-Run Predictions & Plain Failure Audit
- **P1a (PARTIALLY FAILED on exact driver weights):** Predicted `>80%` Fisher info on `a_l` from `mu/e, tau/mu` (`tau/mu` alone is `98.80%`, `mu/e` is only **`0.11%`** directly, though `mu/e` shifts `a_l` by `+0.00117 pi` via correlation with `M_2`); predicted `b/t` and `b/s` as top direct drivers of `a_u` and `a_d` — **FAILED**: `a_u` is **`92.81%` from `t/c`** (`b/t` is `0.00%`), and `a_d` is **`65.04%` from `V_us`** (`b/s` is `0.08%`, `tau/b` `12.23%`, `|J_CKM|` `9.45%`, `b/t` `8.49%`).
- **P1b (CONFIRMED):** Relaxing `a_u + a_d + a_l = 0` (`6p_A`) drops `chi2` from `2.7139` to `1.9784` (`Delta chi2 = 0.7355`), giving `a_u + a_d + a_l = (-0.01301 +- 0.01542)*pi` (`-0.844 sigma` from `0`).
- **P1c (CONFIRMED with mismatch check):** `W_std` and `W_lit` share identical `Tr(W^k)` (`k=1..30`) and day-sum multisets; applying `W_lit^{10}` directly onto unrotated `STANDARD_ORDER` labels breaks `5p_A` to `chi2 = 853,694.28`.
- **P2, P3, P4 (CONFIRMED in negative direction — ALL 31 SINGLE-PHASE GENERATORS FAILED TO REPLACE `(a_u, a_d, a_l)`):**
  - Best of all 31 single-phase generators is `J_rot:exp_rot_all4` at `chi2_4p = 31,720.38` (`max17 = 3.1945x`, `b/t = -100.06s`), followed by `complex_c25:Hnu_only_vd_phase` (`34,749.59`) and `h_u_orb_signed` (`38,524.94`).
  - As predicted in P4, every separable leg phase (`legs_hypercharge_L`, `legs_day_sum_L`, `legs_place_L`, `legs_tick_ph_L/R`) leaves `chi2_1p = 126,617.6` identically invariant to `theta` (exact Schur cancellation), AND we discovered **`h_n_heavy` (`exp(i theta * n_heavy(h))`) ALSO cancels identically** because `a + b + h = 0` on `{1,2,3,4,X}` makes `n_heavy(h) = 2 - n_heavy(a) - n_heavy(b)` strictly separable!
- **P5 (CONFIRMED):** Forcing `Q_L(M_t) = 2/3` pushes `a_l` to `0.25886*pi` (`chi2 = 4099.39`, `tau/mu = -25.12s`), whereas `Q_L(pole) = 2/3` sits at `0.21767*pi` (`fixed 5pA`, `chi2 = 2.725`) / `0.21733*pi` (`profiled 4p`, `chi2 = 2.726`) — right on `5p_A` (`0.21774*pi`), **between** `2/3 rad` (`0.21221*pi`) and `2*pi/9` (`0.22222*pi`), NOT pinning `a_l` onto `2*pi/9` or `2/3 rad`.
- **P6 (CONFIRMED):** `0 / 20` random `+-15%` universes beat `chi2_5p <= 2.714` (`min = 145.02`, `median = 1997.76`), `0 / 20` beat `chi2_3p(2*pi/9, 3*pi/10) <= 4.330` (`min = 186.53`, `median = 18273.65`), and `0 / 20` beat `chi2_0p <= 5.081` (`min = 3565.86`, `median = 89139.53`).

---

## Verified Numerical Results (`run2065`, `6.22s`)

### (a) Exact `5p_A` Jacobian, `6p_A` Sum Rule, and Phase Pinning
- `5p_A` optimum (`chi2 = 2.7139`, `max17 = 1.01252x`, `d_ckm = 65.769 deg`):
  - `M2 = 21.1927 +- 0.0137`, `xi_u = 13.9795 +- 0.1689`, `c25 = 0.53554 +- 0.00395`
  - `au = (-0.52075 +- 0.00170)*pi`, `ad = (+0.30300 +- 0.00278)*pi`, `al = (+0.21774 +- 0.00353)*pi`.
- Direct Jacobian `J_ph[i, f] = d(pull_i)/d(a_f [rad])` & Fisher shares:
  - `a_u`: `t/c` (`-405.01 rad^-1`, `92.81%`), `c/u` (`+82.65`, `3.86%`), `V_us` (`-53.58`, `1.62%`), `V_cb` (`+48.61`, `1.34%`), `|J_CKM|` (`+23.67`, `0.32%`).
  - `a_d`: `V_us` (`+19.78 rad^-1`, `65.04%`), `tau/b` (`+8.58`, `12.23%`), `|J_CKM|` (`+7.54`, `9.45%`), `b/t` (`-7.15`, `8.49%`), `V_ub` (`+4.07`, `2.76%`).
  - `a_l`: `tau/mu` (`-192.46 rad^-1`, `98.80%`), `tau/b` (`-19.78`, `1.04%`), `mu/e` (`+6.46`, `0.11%`).
- Relaxing `a_u + a_d + a_l = 0` (`6p_A`, `chi2 = 1.9784`):
  - `au = -0.52037 +- 0.00176`, `ad = +0.29090 +- 0.01461`, `al = +0.21646 +- 0.00384` (all `*pi`).
  - Notice `sigma(a_d)` inflates `5.25x` (`0.00278 -> 0.01461 * pi`) when the sum rule is removed: `t/c` pins `a_u` and `tau/mu` pins `a_l`, while `a_d` gets its `5x` precision from `a_u + a_d + a_l = 0`!

### (b) Single-Phase Generators (`a_f = 0` in Part 3)
- Baseline (`a_f = 0`, no generator): `arg tr(M_{33}^H M_{sch}) / pi = (+0.8538, -0.9826, +0.9779)` for `(U, D, L)`.
- Target at `5p_A`: shifting `M_{sch} -> exp(i a_f) M_{sch}` moves `arg tr(M_{33}^H M_{sch}) / pi` by `(-0.521, +0.303, +0.218)` to `(+0.333, -0.680, -0.804)`.
- Top single-phase generators across all 3 families (`31` total):
  1. `J_rot:exp_rot_all4` (`Re + e^{i theta}(i Im)` pre-conj on all 4 sectors): `chi2_4p = 31,720.38`, `max17 = 3.1945x`, `induced = (+0.886, -0.995, -0.951)*pi`.
  2. `complex_c25:Hnu_only_vd_phase`: `chi2_4p = 34,749.59`, `max17 = 3.8273x`, `induced = (+0.842, -0.972, +0.874)*pi`.
  3. `complex_c25:Hnu_only`: `chi2_4p = 35,562.67`, `max17 = 3.7934x`, `induced = (+0.839, -0.970, +0.879)*pi`.
  4. `h_u_orb_signed`: `chi2_4p = 38,524.94`, `max17 = 2.9859x`, `induced = (+0.884, -0.924, -0.981)*pi`.
  5. `J_rot:exp_rot_chg3`: `chi2_4p = 40,424.95`; `h_place_sum`: `44,740.15`; `J_rot:rot_herm_chg3`: `44,921.41`.
- **Algebraic root cause:** None of these Part 1–2 complexifications moves the relative Schur phases by the required `(-94 deg, +55 deg, +39 deg)` — all stay trapped within `~0.1*pi` of the real-Schur baseline `(+0.85, -0.98, +0.98)*pi`.

### (c) Koide Bridge & 20-Trial Null Calibration
- SM QED shift on PDG leptons: `Q_pole_PDG = 0.6666645`, `Q_MZ = 0.6679289`, `Q_Mt = 0.6679289`, `Q_1e16 = 0.6679317` (`delta_Q_QED = +0.0012644`).
- `Q_L(pole) = 2/3` crosses at `a_l = 0.217671*pi` (`fixed 5pA`, `chi2 = 2.725`) / `0.217330*pi` (`profiled 4p`, `chi2 = 2.726`).
- Special angles (`profiled 4p` / `ad=3pi/10 3p`):
  - `5p_A` (`0.21774*pi`): `chi2 = 2.714 / 7.898`, `Q_pole = 0.6666644`
  - `ln(2) rad` (`0.22064*pi`): `chi2 = 3.391 / 3.952`, `Q_pole = 0.6666486`
  - `2*pi/9` (`0.22222*pi`): `chi2 = 4.325 / 4.330`, `Q_pole = 0.6666406`
  - `2/3 rad` (`0.21221*pi`): `chi2 = 5.189 / 33.210`, `Q_pole = 0.6666944`
  - `pi/5` (`0.20000*pi`): `chi2 = 29.135 / 176.822`, `Q_pole = 0.6667643`
- `20`-trial random `+-15%` universe null calibration: `0/20` hits below real `chi2` for every model (`5p_A`: min `145.02`, median `1997.76` vs `2.714`; `3p(2*pi/9, 3*pi/10)`: min `186.53`, median `18273.65` vs `4.330`; `0p(ln2, 3*pi/10)`: min `3565.86`, median `89139.53` vs `5.081`).

---

## STRUCTURE vs READING, New Relative to Prior Work, Slips & Limits
- **STRUCTURE (mathematics alone):** (1) Exact Schur cancellation of separable diagonal leg phases AND `n_heavy(h) = 2 - n_heavy(a) - n_heavy(b)` in `U5, D5, L5`; (2) `L^0` roots all carry day sum `f=+3` (`Y=-1/2`), `LB^0` carry `f=-3` (`Y=+1/2`); (3) `W_std` and `W_lit` have identical traces `k=1..30` and day-sum multisets; (4) `J_ph` partial derivatives and `6p_A` vs `5p_A` covariance show `a_d`'s `+-0.00278*pi` precision relies `5.25x` on the sum-zero constraint `a_u + a_d + a_l = 0`; (5) all 31 tested single-phase Part 1–2 generators shift `arg tr(M_{33}^H M_{sch})` by at most `~0.1*pi`.
- **READING (physics/targets):** Against the `3L+Mt` 2L SM `1e16` target and `SIGMA17_PDG`, `t/c` (`92.8%`) fixes `a_u`, `tau/mu` (`98.8%`) fixes `a_l`, and `V_us` (`65.0%`) + sum-zero fixes `a_d`; `Q_L(pole) = 2/3` is a target-matching property of `5p_A` (`0.2177*pi`) rather than a selector of `2*pi/9` or `2/3 rad`; and `chi2_3p = 4.330` / `chi2_0p = 5.081` are decisively non-accidental (`0/20` false positives under `+-15%` null scrambling).
- **New relative to `run2060` & `run2061`:** First exact `17x3` phase Jacobian & Fisher attribution at `5p_A`; first `6p_A` relaxation (`sum = -0.013 +- 0.015 pi`); exhaustive refutation of 31 single-phase Part 1–2 generators (including the algebraic `n_heavy(h)` cancellation theorem); exact QED-corrected `Q_L(pole) = 2/3` crossing; and first `20`-trial random-universe null calibration.
- **Slips & Limits:** Pure `float64` throughout (no `mpmath` 70-dps check); null calibration used `4` multi-starts (`max_nfev=110`) per trial on `20` trials (`+-15%` uniform noise); only two Coxeter orders (`STANDARD_ORDER`, `LITERAL_ORDER`) checked; not Lean.

## Next Computation
Test **non-diagonal / block-level phase mechanisms inside Part 3 itself** — specifically, complexified heavy vector-like propagators `M_H + i * Gamma_H` (or complex E8 Cartan/Coxeter phases between the `3x3` light block and `{4,X}` heavy block, e.g. `1/(M_H + i \Delta)` or `arg(M_{HH})` from a complex heavy-mover scale $\Lambda_{4X} e^{i \theta}$ in `D5, L5, U5`, fixing `run2061` `w4`'s `5x10` light-row projection) since Part 1–2 complexifications alone shift Schur phases by `< 0.1\pi` whereas Part 3 needs `(-0.52, +0.30, +0.22)\pi`.
