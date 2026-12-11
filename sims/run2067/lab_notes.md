# Run 2067 Lab Notes: Mechanism of `E_{18}` `1 + \lambda_{18}` & `5 = 3 + 2` Lifted-Mirror Phase Law

**Date:** 2026-12-06  
**Runtime:** `0.644s`, pure `float64` + `int64` matrices, single-threaded BLAS, exit `0`.  
**Full Output:** [out.txt](file://<local-path>), [results.json](file://<local-path>), [run.py](file://<local-path>).  
**Guide Only (not a derivation):** `get_sm_3L_Mt(1e16, True)` and `SIGMA17_PDG` from `sims/run2057/run.py`.

---

## Searched First (per `the working rules`)
1. `.venv/bin/python scripts/registry.py find E18 Coxeter wave lifted reflection` -> 18 records (`CRY-663`, `CRY-1766`, etc.).
2. `.venv/bin/python scripts/seen.py lifted reflection 4X 5=3+2` -> 3 hits (`CRY-1746`, `sims/run1837/lab_notes.md`).
3. `.venv/bin/python scripts/registry.py find k_- 1+lam18 generation movers` -> 25 records (`CRY-253`, `CRY-1760`, `CRY-1761`, `CRY-1766`, `CRY-1776`, etc.).
4. `.venv/bin/python scripts/seen.py E18 k_- phase 3/5 2/5` -> 0 hits.
5. Inspected `SPINE-INDEX.md`, `notes/mass-identity-synthesis.md` (Sections 2 & 5), `CRY-1632`, `CRY-1704`, `CRY-1746`, `CRY-1761`, and `sims/run2062/`, `sims/run2061/`, `sims/run2060/`, `sims/run2057/`.

---

## Pre-Run Predictions (Closed in [predictions.md](file://<local-path>))
- **P1a:** `k_-(m_{12})/k_-(m_{23}) = \lambda_{18}` via `T_{18}` (`std_ord(18)`) mapping `m_{23} \leftrightarrow m_{12}` (up to `\ker(C_{18} v_p)`), failing in `fg_ord(18)` and `rev_ord(18)` and holding in `old_label` via `g_N`.
- **P1b:** `c * (L_2 - L_3) = \ln(M_2) \approx 3.052`; open whether any canonical norm gives a simple multiple of `\ln(\lambda_{18})` or `\pi`.
- **P1c:** `k_-(E_{18})` is monotonic on `P_{cp}` and cannot match non-monotonic `s_{d^c} = (c_{25}, 1/B, B)` (`\chi^2 > 1000`).
- **P2a:** `\Phi_{4X} = \pi/2` gives `\chi^2 \approx 173` (with scales free), while `\Phi_{4X} = \pi/2 + \theta` and the 1-angle fit drop `\chi^2` to `~10\text{--}35`.
- **P2b:** Direct real `n_{4X}` matrix insertion on `{4, X}` in `U_5, D_5, L_5` fails (`\chi^2 \gg 100`); open what `+i/-i` sector projections or `\exp(a_f J_{4X})` give.

---

## Failed Predictions & Slips (Reported Plainly First)
1. **Slips in initial script (`run2067` first edit, fixed before final run):**
   - Initially transposed `P_dc_7` and `P_qd` dimensions in `D5[3:, 3:]` (`2x7`), raising a `ValueError` (fixed immediately).
   - Initial `norm_audit` mistakenly multiplied `c_kp_opt = 3.548756` by `d23_kp = 1.13174` (`L_1 - L_2` of `E18_kp[rev]`) instead of `d12_kp = 0.8600418` (`L_2 - L_3` of `E18_kp[rev]`), inflating `ln(M_2)` to `4.016`; fixed to `d12_kp = 0.86004180`, giving `ln(M_{2,\text{opt}}) = 3.05207866 = \ln(21.15928)`.
2. **Nuance on P1a (`T_{18}` action and `E_N` generality):**
   - P1a predicted `T_{18}` maps `m_{12}` to `m_{23}` modulo `\ker(C_{18} v_p)` specifically at `E_{18}` (`T_{18} m_{12} = m_{23}` or vice versa). In fact, **$T_N(m_{12}) = m_{23}$ holds EXACTLY in $\mathbb{Z}^N$ with zero kernel remainder, AND for ALL $N \ge 6$** (`E_{10}` through `E_{38}`), not just `E_{18}`! `E_{18}` was singled out in `run2062` only because `1 + \lambda_N` monotonically crosses `2.3152` near `N = 18` (`2.315914`).
   - Also in `place_diffs_check`: in `tick_frame_label`, `QU(1)-QU(2) = UC(1)-UC(2) = EC(1)-EC(2) = QD(1)-QD(2) = -m_{12}` and `r(2)-r(3) = -m_{23}` (same as `old_u(1)-old_u(2) = -m_{12}` and `old_ec(1)-old_ec(2) = -m_{12}`), so all `10`-plet place differences carry the same `-m_{12}, -m_{23}` sign convention.
3. **P2b outcome (all direct `n_{4X}` matrix replacements fail):**
   - Not only real `n_{4X}` (`\chi^2 = 655k\text{--}6.94M`), but also `+i/-i` eigen-sector projections (`1.66M\text{--}4.20M`) AND fractional matrix exponentials `\exp(a_f J_{4X})` (`545,685\text{--}6.86M`) ALL fail catastrophically (worse than `a_f = 0`'s `126,618`).
4. **P1b canonical norm check (no exact rational/pi identity):**
   - None of the canonical normalizations of `k_-` or `k_+` yields an exact integer/simple rational multiple of `\ln(\lambda_{18})` or `\pi` (closest is `||k_-||_2 = 1`: `c = 11.2397 = 39.973 \ln(\lambda_{38})`, `0.066%` from `40 \ln(\lambda_{38})`).

---

## Verified Results & Exact Formulas

### 1. Exact Mechanism of `E_{18}`'s `1 + \lambda_{18}` (Both Labellings & Multiple Orders)
- **Labelling check:** In `tick_frame_label` (`P_c = (1, 2, 3)` on `QU, UC, EC, QD`) AND in `old_label` (`copy = (1, 2, 3)` on `old_u, old_ec`), the generation steps are identically:
  $$r(1) - r(2) = -m_{12} = (-1, 0, -1, -1, -1, -1, 0, 0), \qquad r(2) - r(3) = -m_{23} = (0, -1, -1, -1, -1, 0, 0, 0),$$
  where $m_{12} = \chi_1 - \chi_2$, $m_{23} = \chi_2 - \chi_3$, $m_{13} = m_{12} + m_{23}$.
- **Exact algebraic proof in `std_ord(N) = (4, 2, 3, 5, 1, 6, 7, \dots, N)`:**
  Applying simple reflections in order (`T_N = s_N \cdots s_6 s_1 s_5 s_3 s_2 s_4`):
  $$m_{12} = (1,0,1,1,1,1,0,0) \xrightarrow{s_4} m_{12} \xrightarrow{s_2} (1,1,1,1,1,1,0,0) \xrightarrow{s_3, s_5} (1,1,1,1,1,1,0,0) \xrightarrow{s_1} (0,1,1,1,1,1,0,0) \xrightarrow{s_6} (0,1,1,1,1,0,0,0) = m_{23},$$
  and since $c_6 = c_7 = c_8 = 0$ in $m_{23}$, every $s_k$ for $k \ge 7$ fixes $m_{23}$. Hence **$T_N(m_{12}) = m_{23}$ and $T_N^{-1}(m_{23}) = m_{12}$ identically in $\mathbb{Z}^N$ for all $N \ge 6$.**
  Using $C_N$-orthogonality $T_N^T C_N T_N = C_N$ and $T_N v_p = \lambda_N v_p$, $T_N v_m = \lambda_N^{-1} v_m$:
  $$k_-(m_{23}) = \langle T_N m_{12}, v_p \rangle_{C_N} = \langle m_{12}, T_N^{-1} v_p \rangle_{C_N} = \lambda_N^{-1} k_-(m_{12}) \implies \frac{k_-(m_{13})}{k_-(m_{23})} = 1 + \lambda_N,$$
  and symmetrically $k_+(m_{13})/k_+(m_{12}) = 1 + \lambda_N$. Verified across `E_{10}..E_{38}` (`E_{10}: 2.17628`, `E_{13}: 2.28064`, `E_{18}: 2.31591443`, `E_{38}: 2.32469`).
- **Order dependence (`std_ord`, `fg_ord`, `rev_ord` at `E_{18}`):**
  `std_ord(18)` gives `T_{18}(m_{12}) = m_{23}`, `km(m_{13})/km(m_{23}) = 2.31591443 = 1 + \lambda_{18}`. Both `fg_ord(18)` (`km(m_{13})/km(m_{23}) = 0.750643`, `R_{km,QU} = 1.50092`) and `rev_ord(18)` (`km(m_{13})/km(m_{23}) = 1.006991`, `R_{km,QU} = 1.00699`) break `T_{18}(m_{12}) = m_{23}` and lose the `1 + \lambda_{18}` step ratio.
- **Canonical norms & `c = 3.548756`:**
  In `run2062` (`||v_p||_2 = 1`, `v_p^T C_{18} v_m = 1`), `d_{12}(k_+) = 0.86004180`, so `c_{kp} \cdot d_{12}(k_+) = \ln(M_{2,\text{opt}}) = 3.05207866` (`11.1174 \ln(\lambda_{18})`, `10.8546 \ln(\lambda_{38})`, `0.9715 \pi`). Under canonical normalizations: `||k_-||_2 = 1 \implies c = 11.2397` (`39.973 \ln(\lambda_{38})`), `||k_-||_{C_8^{-1}} = 1 \implies c = 26.7392`, `||k_+||_2 = 1 \implies c = 22.0478`, `||k_+||_{C_8^{-1}} = 1 \implies c = 15.4416`, and scale-invariant `c_{\text{sym}, C_8^{-1}} = 20.3198`.
- **Action on `d^c` (`P_{cp} = [(1,2), (1,3), (2,3)]`):**
  `k_-(E_{18})` is strictly monotonic on `P_{cp}` (`[0.00148086, 0.02788564, 0.06652945]` abs; `[-0.00148086, 0.02788564, 0.06652945]` signed with step ratio `1 + \lambda_{18}^{-1} = 1.75992783`), whereas `s_{d^c} = (c_{25}, 1/B, B) = (0.5355, 0.0991, 10.09)` is non-monotonic. `exp(-c_d k_-)` fails `s_{d^c}` (`6.67\times`–`7.08\times`) and `SIGMA17_PDG` (`\chi^2 = 102,469`–`154,469`); `k_+` gives `\chi^2 = 134,679`.

### 2. `5 = 3 + 2` Lifted-Mirror Phase Law (`CRY-1632` / `CRY-1704`)
- **1-angle law `(a_u, a_d, a_l) = (-1, +3/5, +2/5) \Phi_{4X}`:**
  - `\Phi_{4X} = \pi/2`: `\chi^2 = 813.43` (`5pA_ref`), `804.15` (`2p_1528`), `176.82` (`3`-scale fit, `t/c -6.96\sigma`).
  - Clean shifts `\Phi_{4X} = \pi/2 + \theta`:
    - `\theta = (\pi/2)/24 = \pi/48` (`\Phi_{4X} = 25\pi/48`): `27.122` (`2p_1528`), **`14.755`** (`3`-scale fit, `max17 = 1.0352\times`, `\tau/\mu +1.80\sigma`).
    - `\theta = \arctan(1/14)`: `29.462` (`2p_1528`), `20.871` (`3`-scale fit); `\theta = 1/14`: `29.646` (`2p_1528`), `21.033` (`3`-scale fit).
    - `\theta = (1 - 1/\lambda_{18})/5`: `93.870` (`2p_1528`), `16.546` (`3`-scale fit).
  - 1-angle fit: `1p` (`2p_1528` scales) `\chi^2 = 26.486` (`\Phi_{4X} = 0.521424\pi = \pi/2 + 0.06731\text{ rad}`); `4p` (`[M_2, \xi_u, c_{25}, \Phi_{4X}]`) **`\chi^2 = 11.817`** (`\chi^2/\text{dof} = 0.909`, `max17 = 1.0502\times`, `|J_{CKM}| +1.70\sigma`) at `\Phi_{4X} = 0.518383\pi = \pi/2 + 0.05775\text{ rad}` vs `5p_A` (`\chi^2 = 2.714`, `\Delta\chi^2 = 9.10` from `(0.600, 0.400)` vs `(0.582, 0.418)`).
- **Direct `n_{4X}` matrix replacement on `{4, X}` inside `U_5, D_5, L_5`:**
  - Verified exact `n_{4X}` (`n_{4X}^4 = I`, `N_{qu}, N_{qd}, N_{ec}` antisymmetric `2\times 2` on `{4,X}`, `N_{dc}, N_{lm}` three `2\times 2` blocks on `{k4,kX}` + `+1` on `P_0`).
  - All 14 direct matrix insertions fail (`\chi^2 = 545,685` to `6,943,019` vs `a=0`'s `126,618`): real `n_{4X}` swaps `4` (`E_{38}`) and `X` (`E_{25}`) in `{4, X}` space, `P_{\pm i}` reduces `U_{2\times 2}` rank to 1, and `\exp(a_f J_{4X})` rotates in `SU(2)_{4X}` rather than multiplying by scalar `e^{i a_f}`.

---

## STRUCTURE vs READING
- **STRUCTURE:**
  1. In `std_ord(N)`, $T_N(m_{12}) = m_{23}$ identically in $\mathbb{Z}^N$ for all $N \ge 6$, forcing $k_-(m_{13})/k_-(m_{23}) = 1 + \lambda_N$ (and $k_+(m_{13})/k_+(m_{12}) = 1 + \lambda_N$) across all $N \ge 10$ in both `tick_frame_label` and `old_label`, and failing under `fg_ord(18)` and `rev_ord(18)`.
  2. `k_-(E_{18})` is monotonic on `P_{cp}` with step ratio `1 + \lambda_{18}^{-1}` (`exp(-c_d k_-)` cannot produce non-monotonic `(c_{25}, 1/B, B)`).
  3. Direct `n_{4X}` matrix insertion, `+i/-i` projections, and `\exp(a_f J_{4X})` on `{4, X}` inside `U_5, D_5, L_5` fail at `\chi^2 \ge 545,685`; the 1-angle scalar law `(-1, +3/5, +2/5)\Phi_{4X}` reaches `\chi^2 = 11.82` (`4p`, `\Phi_{4X} = 0.51838\pi`) vs `5p_A`'s `2.714` (`\Delta\chi^2 = 9.10`).
- **READING:**
  - `E_{18}`'s `1 + \lambda_{18}` match to `2 + 2\ln\phi/\ln M_2` is a real algebraic consequence of $T_N(m_{12}) = m_{23}$ in `std_ord`, not an `E_{18}` accident — though why $N=18$ (among $N \ge 10$) and why $c \approx 3.5488$ (`\ln M_2 \approx 3.052`) occur remain open; meanwhile `k_-(E_{18})` alone cannot generate `s_{d^c}` (`W^{10}` colour-breaking stays separate).
  - The `5 = 3 + 2` phase split `(-1, 3/5, 2/5)` captures most of `(a_u, a_d, a_l)` once shifted `~3.3^\circ` above `\pi/2` (`\chi^2 = 813 \to 11.8`), but works only as a **scalar `U(1)` Schur phase** `e^{i a_f}`, NOT as a direct `{4, X}` `n_{4X}` matrix rotation.

## Limits & New Relative to Which Record
- Pure `float64` + `int64` matrices (exact integer proof verified for `T_N(m_{12}) = m_{23}`), no `70-dps` `mpmath` check, no Lean formalization.
- **New relative to `CRY-1761` and `run2062`:** Proves the exact algebraic origin of `1 + \lambda_{18}` (`T_N(m_{12}) = m_{23}` for all `N \ge 6` in `std_ord`), audits canonical norms of `k_\pm` and `P_{cp}` failure, and establishes that the `5 = 3 + 2` mirror phase acts only as a shifted scalar `U(1)` Schur phase (`\chi^2 = 11.82` at `\Phi_{4X} = 0.5184\pi`), not via direct `{4, X}` `n_{4X}` matrix action.

## Next Computation
- Test what **complex $W^{10}$ colour-clock (`k=1,2` Fourier) + $E_{18}/E_{25}/E_{38}$ operator** produces the non-monotonic `d^c` weights `s_{d^c} = (c_{25}, 1/B, B)` (since `k_-(E_{18})` is proven strictly monotonic on `P_{cp}`), and test whether the `~3.3^\circ` (`\Delta\chi^2 = 9.10`) departure of `(a_u, a_d, a_l)` from `(-1, 3/5, 2/5)\Phi_{4X}` comes from `a_\ell = 2\pi/9` (`HL-03`).
