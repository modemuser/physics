# Run 2063 Lab Notes: Colour-Only `Z_{d^c}/Z_L` & Representation-Driven Part 2

**Date:** 2026-12-06  
**Run time:** `7.25s` (`OMP_NUM_THREADS=...=1`, float64, exit code `0`, `sims/run2063/out.txt` & `sims/run2063/results.json`).

## Searched First (per `the working rules`)
1. `.venv/bin/python scripts/registry.py find Casimir representation Yukawa H25 H38 H18` -> 0 records.
2. `.venv/bin/python scripts/seen.py Casimir representation Yukawa H25 H18` -> 0 lines.
3. `.venv/bin/python scripts/registry.py find Mercator rapidity colour W10 Fourier dc` -> 1 record: `CRY-1782` (Complex E38 boost fusion, HL-35 Mercator modem bridge on Plain 5-2, `std == bip_g8_tits` invariance).
4. `.venv/bin/python scripts/seen.py Mercator rapidity colour W10 Fourier` -> 0 lines.
5. Baseline files read: `notes/mass-identity-synthesis.md`, `sims/run2061/lab_notes.md`, `sims/run2061/out.txt`, `sims/run2057/run.py`, `sims/run2054/run.py`, `sims/neu_lib.py`, `src/python/physics/labels.py`, `src/python/physics/tick.py`, `sims/run2023/run.py`.

## What Was Tested & Why
1. **Track A (`w1`, Part (a)):** Exact `E_8` quantum numbers (`tick_frame_label` and `old_label`) on all sectors `(Q_u, u^c, Q_d, d^c, e^c, L, L^0, LB^0, S_{20})` — `(E, Q)`, `f = 6Y`, `C_2(SU(3)_c)`, `T_3`, `C_2(SU(2)_L)`, `Q_{em}`, `SU(5)` rep — and testing whether ONE universal `H(a,b) = c_{38}(a,b) H_{38} + c_{25}(a,b) H_{25} + c_{18}(a,b) H_{18}` generates `(H_u, H_d, H_l, H_\nu)` with `\chi^2 < 20`.
2. **Track B (`w2`, `w3`, Part (b)):** Colour-only `Z_{d^c}` vs `Z_L = I_3` inside the 17-observable evaluator (`get_sm_3L_Mt(1e16, True)`, `SIGMA17_PDG`, `5p_A` rest fixed and refitting `[M_2, \xi_u, a_u, a_d]`): non-`W^{10}`-averaged `u_{orb}` Mercator rapidity boosts `\exp(c(\phi_{d^c} - \phi_L))` (colour-mean, per-colour `c=0,1,2`, incoherent `G_D` and coherent average), `W^{10}` Fourier `k=1,2` norms `|F_1|`, `SU(3)_c` gluon-exchange dressings `G_{col}` (via the 6 gluon roots), non-diagonal `3\times 3` `W^{10}`-breaking `Z_{d^c}`, and unconstrained `3\times 3` symmetric `Z_{d^c}` (`6` params).
3. **Track C (`w4`):** `standard` vs `bipartite` Coxeter reflection orders (`g_8` Weyl transport) and explicit `tick_frame_label` (`1,2,3,4,X`) vs `old_label` (`copy 1..4`) audit.

---

## Pre-Run Predictions & Outcomes (Failed Predictions First)

### Failed Predictions (Plainly Reported)
1. **P2 FAILED (`w1`):** Predicted that a smooth 3-to-4 parameter universal representation rule in `(C_2, T_3, Y, f, E, Q)` would hit `\chi^2 < 20`. **Observed:** ALL smooth 2-to-4 parameter polynomial/exponential/tick-count rules tested FAILED `\chi^2 < 20` (`R2`: `1,987.35`; `R3` 4-param polynomial: `344.96`, `Vcb +13.94\sigma`; `R4` `exp(-a Q_{em}^2)`: `929.87`; `R5`: `2,605.62`; `R6` tick `(E, Q)`: `369,266.88`). **Why:** In `R3`, forcing a smooth polynomial in `{1, Q_{em}^2, C_2^c(1/2 \pm T_{3,h})}` leaks `c_{38}(U) = 0.449` instead of `0.0`, while ablations `R9` (`H_u = H_{25}`, `\chi^2 = 1,054.58`) and `R10` (`H_d = H_{25}`, `\chi^2 = 3,789.80`) show the 4 sectors sharply require `c_{38}(U) = c_{38}(L) = 0`, `c_{18}/c_{25}(U) = -1/3`, and `c_{25}/c_{38}(D) = 1/8`. Only a **discrete threshold** SM-quantum-number rule `R7` (`|Q_{em}| < 0.4` step for `c_{38}`, `3 Y_a Y_b = -1/3` for `c_{18}`, discrete `1/8` on `D`) hits `\chi^2 = 2.683` (`max17 = 1.0128x`).
2. **P4 OPEN RESOLVED NEGATIVELY (`w2`, `w3`):** All tested colour-only `u_{orb}` rapidity boosts, `W^{10}` `k=1,2` norms, `SU(3)_c` gluon-exchange dressings `G_{col}`, and non-diagonal `3\times 3` `W^{10}`-breaking matrices **FAILED** to reach `\chi^2 < 20` (`4,005.29` to `243,146.85`). Even per-colour `c=2` (`\phi_{d^c} - \phi_L = (-0.1338, -0.0437, +0.0489)` matching `(-,-,+)` signs) fails at `\chi^2 = 192,991.99` because `|-0.1338 / -0.0437| = 3.06` inverts `s_{d^c}[0] > s_{d^c}[1]`.

### Confirmed Predictions
1. **P1 CONFIRMED (`w1`):** `R0` (pure `W^{10}` singlet+triplet `H^{(0)} + \gamma H^{(brk)}` with no `T_3/Y`) fails at `\chi^2 = 8,130.16` (`tau/b -72.66\sigma`), proving `SU(3)_c` / `W^{10}` decomposition alone cannot separate `U` from `D` or `L` from `\nu`.
2. **P3 CONFIRMED (`w2`):** `L` has `L_W10_exact_diff = 0.0` across all 5 pocket operators and `u_{orb}`, while colour-averaged `\exp(c \cdot \overline{\Delta\phi})` gives `\chi^2 = 241,481.04` and unsigned `|F_1|` gives `162,463..243,147`.
3. **P5 CONFIRMED (`w4`):** `standard` and `bipartite` Coxeter orders match identically to `0.0` under `g_8` Weyl transport (`max_abs_u_bip_g8_transport_diff = 0.0`, `|F_1(u_{orb})| = [0.030966, 0.031879, 0.046412]`), whereas fixed-label `bipartite` differs by `0.212685`.

---

## Verified Results (Exact Numbers & Formulas)

### STRUCTURE (What the Mathematics Gives — `tick_frame_label` unless noted)
1. **Exact `E_8` Quantum Numbers (`w1`):**
   - `Q_u`: `3`, `C_2^c=4/3`, `T_3=+1/2`, `Y=+1/6`, `Q_{em}=+2/3`, `(E,Q)=(14,16)`, `f_{day}=-1`, `10`.
   - `u^c`: `3bar`, `C_2^c=4/3`, `T_3=0`, `Y=-2/3`, `Q_{em}=-2/3`, `(E,Q)=(18,12)`, `f_{day}=+4`, `10`.
   - `Q_d`: `3`, `C_2^c=4/3`, `T_3=-1/2`, `Y=+1/6`, `Q_{em}=-1/3`, `(E,Q)=(14,16)`, `f_{day}=-1`, `10`.
   - `d^c`: `3bar`, `C_2^c=4/3`, `T_3=0`, `Y=+1/3`, `Q_{em}=+1/3`, `(E,Q)=(16,14)`, `f_{day}=-2`, `5bar`.
   - `e^c`: `1`, `C_2^c=0`, `T_3=0`, `Y=+1`, `Q_{em}=+1`, `(E,Q)=(24,6)`, `f_{day}=-6`, `10`.
   - `L`: `1`, `C_2^c=0`, `T_3=-1/2`, `Y=-1/2`, `Q_{em}=-1`, `(E,Q)=(15,15)`, `f_{day}=+3`, `5bar`.
   - `L^0 / LB^0`: `1`, `C_2^c=0`, `T_3=\pm 1/2`, `Y=\mp 1/2`, `Q_{em}=0`, `(E,Q)=(15,15)`, `f_{day}=\pm 3`, `5bar`.
   - `S_{20}`: all `20/20` roots have `1`, `C_2^c=0`, `T_3=Y=Q_{em}=0`, `(E,Q)=(18,12)`, `f_{day}=0`.
   - Notice `3 Y_a Y_b = -1/3` identically on `U` (`(1/6)(-2/3) = -1/9`) and `C_2^c (\frac{1}{2} - T_{3,h}) = 4/3` ONLY on `U` (`0` on `D, L, \nu`).
   - Under `old_label`, `QU, QD, UC, EC` at `{1,2,3,4}` carry `copy 1..4`, while `DC, LM` on `P_{cp}` carry `copy = None` (`other_triplet_or_10_6` / `Higgs_10_6`).
2. **Exact Colour-Blindness of `L` vs Colour-Breaking on `d^c` (`w2`, `w3`):**
   - `L_W10_exact_diff = 0.0` for `Q_{38}, Q_{38}^2, Q_{25}, Q_{18}, Q_{13}`, and `max_abs_inner_L_gluon = 0` for all `6` `E_8` gluon roots.
   - On `d^c`, `\sum_g T_g^\dagger T_g = 2 I_9` (`C_2` uniform across `P_{cp}`), while gluon-dressed `G_{col}` (`36` matrices from `H_N, Q_N`) and `W^{10}` Fourier `k=1` modes `|F_1|` are strictly nonzero (`|F_1(\phi_{orb})| = [0.044604, 0.040397, 0.068475]`).
3. **Standard vs Bipartite Invariance (`w4`):**
   - `u_{bip}[g_8(r)] = u_{std}[r]` identically (`max diff = 0.0`); `|F_1(u_{orb})|` multiset `[0.030966, 0.031879, 0.046412]` is invariant under `g_8` transport.

### READING (Against `get_sm_3L_Mt(1e16, True)` and `SIGMA17_PDG`)
1. **Part 2 Representation Rule (`w1`):**
   - `R7` (threshold SM-quantum-number rule with `c_{25} = \sqrt{3}/(2\varphi) = 0.53523`, `c_{38} = 1_{(|Q_{em}|<0.4)}`, `c_{18} = 3 Y_a Y_b \cdot 1_{(C_2^c>0, Y_a Y_b<0)} = -1/3` on `U`, `c_{25}(D) = 1/8`): **`chi2 = 2.683` (`max17 = 1.0128x`, `Vus +1.02\sigma`)**.
   - Smooth universal polynomials/exponentials (`R2..R6`): best `R3` (4-param) gives `chi2 = 344.958` (`max17 = 1.3587x`).
   - `R0` (`W^{10}` singlet+triplet only): `chi2 = 8,130.159`.
2. **Colour-Only `Z_{d^c}` (`w2`, `w3`):**
   - Best 2-param Fourier+rapidity boost `exp(4.1138 * mean_dphi + 164.0312 * (|F1_phi| - mean))`: **`chi2 = 4,005.29`** (`Z_{d^c} = [0.2840, 0.1336, 13.1471]`, `Vus -40.36\sigma`; 91x lower than `s_{d^c}=1` at `364,934`, still far above `20`).
   - Best 1-param `|F1_phi| - mean` boost: `chi2 = 21,771.83` (`Z_{d^c} = [0.4554, 0.2749, 7.9881]`).
   - Best single `G_{col}` / `W^{10}`-breaking `3\times 3` matrix: `Z_{d^c} = I_3 - 2.6391 Q_{25,W10brk2}` (`chi2 = 87,825.30`); best 2-op `exp(1.2862 Q_{25,W10brk2} + 4.5646 Q_{13,brk_c0})` gives `chi2 = 21,911.08`.
   - Non-`W^{10}`-averaged per-colour `D_5^{(c)}` with `Z_{d^c}^{(c)} = exp(c \Delta\phi_c)`: `chi2 = 93,033..127,468`.
   - **Unconstrained `6`-param symmetric `3\times 3` `Z_{d^c}` (`w3`):** Converges from `s_{d^c}` to **`chi2 = 0.690`** with `Z_{d^c} = [[0.53245, -0.00369, 0.00321], [-0.00369, 0.09798, -0.00711], [0.00321, -0.00711, 10.03416]]` (off-diagonals `< 0.008`!), and from `I_3` to a secondary minimum `chi2 = 201.729` (`diag = [0.516, 0.010, 9.457]`, off-diagonals `0.24, -0.01, 0.12`). Thus the data strictly demand a **nearly diagonal** `Z_{d^c} \approx \operatorname{diag}(c_{25}, 1/B, B)` in `P_{cp}`.

## Slips, Limits & New Relative to Prior Records
- **Slips:** Fixed two initial coding bugs in `run.py` before obtaining results (`None` vs `int` in `old_copies` sorting; `qu5[0]+uc5[0]` non-root sum replaced by `nl.LB0[P0]`). No bugs remain in the completed run.
- **Limits:** Pure `float64` throughout (no `70`-dps `mpmath` verification); `W^{10}` Fourier `k=1` phases were only tested via `|F_1|` and `3\times 3` Hermitian `G_{col}` blocks, not complex non-Hermitian `Z_{d^c}`; only `standard` and `bipartite` Coxeter orders checked (not all `256` `E_9` orientations).
- **New relative to `run2061`, `CRY-1782`, `CRY-1690`:** Proves (1) `S_{20}` is uniform `(18, 12)` under `(E, Q)`; (2) Part 2's `-1/3` in `H_u` equals `3 Y_a Y_b` on `(Q_u, u^c)` and a threshold SM-quantum-number rule hits `\chi^2 = 2.683`, while smooth `2..4`-param rules fail (`\chi^2 \ge 344.96`); (3) colour-only `Z_{d^c}` cannot be non-diagonal (`off-diag < 0.008` at `\chi^2 = 0.69`), and single/2-op `u_{orb}` rapidity / `W^{10}` `k=1,2` / `G_{col}` dressings miss `B = 10.09` (`\chi^2 \ge 4,005`).

## Next Computation
Test **higher-storey / `E_9..E_{38}` cumulative propagator or RGE-like colour-dependent anomalous dimensions** on `P_{cp}` (e.g., `\exp(\eta K_8^{-1} \cdot \Delta_{col})` or multi-step Coxeter transfer matrices `T_{38}^m` acting on `d^c` vs `L`) that can generate the diagonal `B / (1/B) = B^2 \approx 101.8` boost alongside `M_1 = \varphi^2 M_2^2` in `s_{10}`, and check why `D` selects `H_{38} + \frac{1}{8} H_{25}` (`1/8 = 1/\operatorname{rank}(E_8)`) while `U` selects `H_{25} + 3 Y_a Y_b H_{18}`.
