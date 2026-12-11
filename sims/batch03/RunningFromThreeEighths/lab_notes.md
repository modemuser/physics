# RunningFromThreeEighths (Batch 3, Item B1)

## Searched first
- `.venv/bin/python scripts/registry.py find "Weinberg angle" "beta function" "running" "E8" "48"`: 8 records, including `CRY-152`, `CRY-206`, `CRY-331`, `CRY-457`.
- `.venv/bin/python scripts/seen.py "three eighths" "unification" "running" "SU(5)" "multiplets"`: 0 lines matching most; `.venv/bin/python scripts/seen.py "Weinberg"` returned 293 lines pointing to `CRY-344`, `CRY-402`, `CRY-435`, `CRY-436`, `CRY-437`, `CRY-438`, `CRY-457`, `CRY-458`, `CRY-459`, `CRY-624`, and `Physics/Particles/WeinbergAngle.lean`.
- `.venv/bin/python scripts/registry.py find "3/8" "Weinberg"`: 44 records, including `CRY-152`, `CRY-206`, `CRY-402`, `CRY-436`, `CRY-457`, `CRY-624`.
- Read `CRY-213`, `CRY-216`, `CRY-402`, `CRY-436`, `CRY-438`, `CRY-457`, `CRY-458`, `CRY-459`, `CRY-624`, `sims/run1369/lab_notes.md`, `sims/run1369/results.json`, `tower/standard_model.py`, and `Physics/Particles/WeinbergAngle.lean`.
- Findings before computing:
  - `CRY-624` (Lean `Physics/E8/Hub`) and `CRY-206` establish `k_Y = 5/3` and tree-level `sin^2(theta_W) = 3/8` from the $E_4$ diagram form.
  - `CRY-213` and `sims/run1369/results.json` (`tower/standard_model.py`) decompose all 248 states (240 roots + 8 wires) of $E_8$ into 99 multiplets under $SU(3)_c \times SU(2)_L \times U(1)_Y$: 3 SM carriers (8 roots + 4 wires = 12 states), 48 matter multiplets across 8 copies of the 16 (4 matter + 4 mirror, 128 roots), and 48 further multiplets (104 roots + 4 wires = 108 states: 2 leptoquark multiplets = 12 roots, 6 slab-5 multiplets = 20 roots, 12 weak doublets = 24 roots, 12 colour triplets = 36 roots, 16 neutral singlets = 12 roots + 4 wires).
  - `CRY-216` proves the hub coweight sets 3 matter copies at levels $0..3$ and the 4th copy at $-6..-3$ (mirrors opposite).
  - `CRY-402` tested 1-step SM running (`sin^2(theta_W) = 0.207559`, `alpha_s = 0.07114` at $M_Z$, 3.974-decade unification gap) and 2-step Pati-Salam with put-in scales.
  - `Physics/Particles/WeinbergAngle.lean` proves `b_i` for $(N_{\rm gen}, n_H, k_{10})$, `RG_scaling_degeneracy`, and the QCD-pole invariant `sin^2(theta_W)(x_QCD) = 23/134` for complete `16` and `10` extensions with $n_H = 1$. It does NOT compute the full 48 further multiplets' running (`leptoquark`, `slab5`, split `weakpair`/`coltrip`, mirror copies, scalar vs Weyl vs gauge spin choices) or thresholds $M_4, M_X, M_{\rm mirror}$ against measured values.

## Tested
1. Independently verify the exact decomposition of all 248 states (99 multiplets) of $E_8$ from `tower/standard_model.py` and group them into the $SU(5)_{\rm SM} \times SU(5)_{\rm room}$ pieces.
2. Compute exact Dynkin indices $(T_1, T_2, T_3)$ (`fractions.Fraction`) for each multiplet group and exact 1-loop (and 2-loop $b_{ij}$) beta coefficients $(b_1, b_2, b_3)$ across a complete, pre-counted catalogue of $k$ content choices covering:
   - (i) SM fields only (`copy1..3`, 1 Higgs doublet, SM gauge);
   - (ii) SM + 4th copy (`copy4`) at $M_4 = M_Z$ and as a function of threshold $M_4 \in [M_Z, M_U]$;
   - (iii) SM (+ optional 4th copy) + the 48 further multiplets at $M_X = M_Z$ and as a function of $M_X \in [M_Z, M_U]$, across explicit spin assignments (since $E_8$ roots do not fix spin): (a) leptoquarks as gauge vectors (entering only at $M_U$), `slab5` as Weyl fermions, `weakpair` + `coltrip` as scalars (1 light Higgs + 5 doublets + 6 triplets at $M_X$); (b) all 48 as Weyl fermions (with and without leptoquarks); (c) all 48 as complex scalars (with and without leptoquarks); (d) leptoquarks as massive gauge vectors at $M_X < M_U$; (e) split doublet-triplet thresholds ($n_H \in \{0,1,2,3,4,5,6\}$ complex Higgs doublets from `weakpair` at $M_Z$ or $M_H$, and fermionic doublet splits $k_L \in \{1..6\}$ from `weakpair` at $M_Z$);
   - (iv) Mirror copies ($4 \times \overline{16}$) at $M_{\rm mirror} = M_Z$ and as a function of $M_{\rm mirror}$, with 3 or 4 matter copies and with/without the 48 further multiplets;
   - (v) Framework-distinguished threshold-free candidates (plain SM, 3 gen + $3 \times 10$ from $E_6 \times A_2$, 3 gen + 6 light Higgs doublets from `weakpair`, all-$E_8$ light).
3. Compute the exact unification predictions $\sin^2\theta_W(M_Z)$ as a function of $\alpha_s(M_Z)$ (and vice versa), $\log_{10}(M_U/\text{GeV})$, and $\alpha_U^{-1}$ (checking perturbativity $\alpha_U^{-1} > 0$), plus 2-loop numerical RG checks via `mpmath` (dps = 30) RK4 integration.
4. State results explicitly as functions of thresholds, compute what thresholds the remembered PDG values (`alpha_EM^-1(M_Z) = 127.95(2)`, `sin^2 theta_W(M_Z) = 0.23122(4)`, `alpha_s(M_Z) = 0.1180(9)`, `M_Z = 91.1876 GeV`, all `'from memory, to be checked'`) would require, and check whether any threshold-free content is compatible.

## Predicted (written before computing)
1. **Exact multiplet sum check**: Sum of `(T_1, T_2, T_3)` over all 240 $E_8$ roots must equal `(30, 30, 30)` ($C_2(E_8) = 30$): SM carriers `(0, 2, 3)`, leptoquarks `(5, 3, 2)`, 4 matter copies `4*(2, 2, 2) = (8, 8, 8)`, 4 mirror copies `4*(2, 2, 2) = (8, 8, 8)`, slab 5 `(3, 3, 3)`, weak doublets `(18/5, 6, 0)`, colour triplets `(12/5, 0, 6)`, singlets `(0, 0, 0)`.
2. **Exact 1-loop invariance theorem**:
   $$\sin^2\theta_W(M_Z) = \frac{3 B + 5\,\alpha_{\rm EM}(M_Z)/\alpha_s(M_Z)}{5 + 8 B}, \quad B = \frac{b_2 - b_3}{b_1 - b_2}, \quad \ln\left(\frac{M_U}{M_Z}\right) = 2\pi \frac{3\alpha_{\rm EM}^{-1}(M_Z) - 8\alpha_s^{-1}(M_Z)}{5 b_1 + 3 b_2 - 8 b_3}.$$
   Because complete $SU(5)/SO(10)$ multiplets (`copy4`, mirror copies, `slab5` $10+\overline{10}$, degenerate `weakpair`+`coltrip` = $6\times(5+\bar{5})$) shift $b_1, b_2, b_3$ by an equal $\Delta b$, ANY common threshold $M_4$, $M_{\rm mirror}$, or degenerate $M_X$ leaves $(b_1 - b_2)$, $(b_2 - b_3)$, $B$, and $(5 b_1 + 3 b_2 - 8 b_3)$ invariant. Therefore at 1-loop:
   - Adding `copy4` at any $M_4$, mirrors at any $M_{\rm mirror}$, or `slab5` + degenerate $(10,6)$ at any $M_X$ gives the **exact same** $\sin^2\theta_W(M_Z) \approx 0.2076$ and $\log_{10}(M_U/\text{GeV}) \approx 14.91$ as the plain SM (failing measured `0.23122(4)` by $\sim -0.0237$, i.e. $> 500\sigma$), while pushing $\alpha_U^{-1}$ lower and hitting a Landau pole ($\alpha_U^{-1} \le 0$) if too many light multiplets are added at low $M_4$ or $M_{\rm mirror}$ (specifically, 8 Weyl copies + 48 further multiplets all at $M_Z$ will hit a UV Landau pole well below $M_U$).
3. **Only non-universal threshold splittings can shift $\sin^2\theta_W(M_Z)$ at 1-loop**:
   - Splitting Higgs doublets (`weakpair`) light vs colour triplets (`coltrip`) heavy: $n_H = 6$ complex Higgs doublets at $M_Z$ gives $B = 35/52 \approx 0.6731$, raising $\sin^2\theta_W(M_Z)$ to $\approx 0.2263$ (still below `0.23122`), and $\log_{10}(M_U/\text{GeV})$ drops slightly because $5 b_1 + 3 b_2 - 8 b_3 = 66 + n_H = 72$.
   - Making `weakpair` (or part of it) fermionic doublets below $M_X$ increases $B$ further ($k_L = 1$ gives $B = 9/14 \approx 0.643$, $k_L = 2$ gives $B = 155/202 \approx 0.767$, overshooting $B_{\rm req} \approx 0.717$!). Thus an intermediate threshold $M_L$ for 2 Weyl doublet pairs (or Higgsinos) or split doublet-triplet scales could match `0.23122` if fitted, whereas NO threshold-free content matches.
   - Including leptoquarks $(3,2)_{-5/6} + (\bar{3},2)_{5/6}$ below $M_U$ shifts $(b_1, b_2, b_3)$ non-universally by $-\frac{11}{3}(5,3,2)$ (vectors), $(10/3,2,4/3)$ (Weyl), or $(5/6,1/2,1/3)$ (scalars), lowering $B$ for vectors (making the discrepancy worse!) and slightly raising $B$ for Weyl/scalars while drastically increasing $5 b_1 + 3 b_2 - 8 b_3$ or decreasing it.
4. **2-loop corrections**: Adding 2-loop $b_{ij}$ breaks exact complete-multiplet invariance slightly because $\alpha_1 \neq \alpha_2 \neq \alpha_3$ during running, shifting $\sin^2\theta_W(M_Z)$ by $O(10^{-3})$ (still far from `0.23122` for SM and complete-multiplet extensions).
5. **Question for the verdict**: The framework algebraically distinguishes `copy1..3` from `copy4`, the mirrors, and the 48 others (`CRY-216`), but does NOT fix mass thresholds or spin/statistics for the 48 others (`CRY-213`, `CRY-457`). Thus no threshold-free content singled out by the framework matches measured $(\sin^2\theta_W, \alpha_s, \alpha_{\rm EM})$ at $M_Z$.

## Results
Script: `.venv/bin/python sims/batch3/RunningFromThreeEighths/run.py`, outputs saved in `sims/batch3/RunningFromThreeEighths/results.txt` and `results.json`. Exact `fractions.Fraction` for all beta coefficients, $B$-ratios, and threshold slopes; `mpmath` (`mp.dps = 30`) for logarithms and 2-loop RK4 ODE integration (400 steps).

1. **E8 multiplet census verified (99 multiplets, 248 states)**:
   - `carriers`: 3 instances (8 roots + 4 wires = 12 states), $T = (0, 2, 3)$.
   - `matter` (8 copies of 16): 48 instances (128 roots), $T = (16, 16, 16)$ ($T = (2,2,2)$ per copy).
   - `leptoquark`: 2 instances (12 roots), $T = (5, 3, 2)$.
   - `slab5` ($10 + \overline{10}$): 6 instances (20 roots), $T = (3, 3, 3)$.
   - `weakpair`: 12 instances (24 roots, $6\times[(1,2)_{1/2} + (1,2)_{-1/2}]$), $T = (18/5, 6, 0)$.
   - `coltrip`: 12 instances (36 roots, $6\times[(3,1)_{-1/3} + (\bar{3},1)_{1/3}]$), $T = (12/5, 0, 6)$.
   - `nocharge`: 16 instances (12 roots + 4 wires = 16 singlets $(1,1)_0$), $T = (0, 0, 0)$.
   - Total over all 240 roots: $(T_1, T_2, T_3) = (30, 30, 30)$, exact match to Prediction 1.

2. **Threshold-free contents ($k_{\text{tf}} = 19$ out of $k = 30$ total candidates)**:
   - **Prediction 2 confirmed**: All complete-$SU(5)$/$SO(10)$ extensions with $n_H=1$ (`C01_SM`, `C02_SM_copy4`, `C04_SM_48_Weyl_noLQ`, `C09_SM_8copies`, `C12_E6_3x27`) share exact 1-loop $B = 115/218$ and $D = 5b_1+3b_2-8b_3 = 67$, giving $\sin^2\theta_W(M_Z) = 0.207559$ ($-10.23\%$ vs remembered `0.23122(4)`), $\alpha_s(M_Z) = 0.07114$ ($-39.7\%$ vs `0.1180(9)`), $\log_{10}(M_U/\text{GeV}) = 14.832$.
   - Adding the 48 further multiplets with `slab5` Weyl and `(10,6)` scalars (`C03_SM_48_nat`), or all scalars (`C06`, `C07`), or $n_H = 0$ (`C13`), or all-$E_8$ with `(10,6)` scalars (`C10`) shifts $B$ to $1/2$, worsening the mismatch: $\sin^2\theta_W(M_Z) = 0.203463$ ($-12.00\%$).
   - Making leptoquarks massive gauge vectors (`C08`) forces $b_1 = b_2 = b_3 = -34/3$, keeping $\sin^2\theta_W = 3/8$ at all scales (ruled out). Making leptoquarks Weyl fermions (`C05`, `C11`) gives $B = 45/86$, $\sin^2\theta_W = 0.206937$ ($-10.50\%$).
   - **All-$E_8$ light UV Landau pole confirmed**: `C10_allE8_nat` ($b_3 = 8/3 > 0$, $\alpha_U^{-1} = -4.30$) hits a QCD Landau pole at $10^{10.63}\text{ GeV} < M_U = 10^{15.03}\text{ GeV}$; `C11_allE8_Weyl` ($b_3 = 7 > 0$, $\alpha_U^{-1} = -19.53$) hits a QCD Landau pole at $10^{5.26}\text{ GeV} < M_U = 10^{12.88}\text{ GeV}$.
   - **Split Higgs/doublet thresholds**: `C15_SM_nH6` (all 24 `weakpair` roots as 6 light complex Higgs doublets, `coltrip` at $M_U$) gives $B = 35/52$, $\sin^2\theta_W = 0.226335$ at 1-loop ($-2.11\%$) and $0.229613$ at 2-loop ($-0.70\%$, still $-40\sigma$ below `0.23122(4)`), $\log_{10}(M_U/\text{GeV}) = 13.726$ (2-loop). Fermionic doublets `C16` ($k_L=1$) gives $0.222791$ (1-loop) / $0.226040$ (2-loop), and `C17` ($k_L=2$) overshoots to $0.236398$ (1-loop) / $0.239789$ (2-loop).
   - **Zero of 19 threshold-free contents** match remembered PDG values (`sin^2 theta_W = 0.23122(4)`).

3. **Thresholded contents ($k_{\text{th}} = 11$, total $k = 30$)**:
   - Exact universal thresholds (`T20_copy4_M4`, `T22_48Weyl_noLQ_MX`, `T25_4mirrors_Mmir`, `T30_allE8_Weyl_noLQ_MX`): $M_I$ drops out identically at 1-loop ($\sin^2\theta_W = 0.207559$, $\log_{10} M_U = 14.832$), with perturbativity bounds $\log_{10}(M_I^{\min}/\text{GeV}) = 1.960$ ($M_Z$) for `T20/T22/T25` and $5.893$ ($7.8\times 10^5$ GeV) for `T30`. At 2-loop, `T20` at $M_4 = 1\text{ TeV}$ shifts $\sin^2\theta_W$ from `0.210627` (SM) to `0.210505` (difference $-0.00012$, confirming Prediction 4).
   - Non-universal 48-multiplet thresholds (`T21`, `T23`, `T26`, `T27`, `T29`) fail to reach `0.23122` for any physical threshold $M_Z \le M_I \le M_U$ (required $\log_{10} M_I = 89.2, 504.3, 89.2, -1.39, 16.50$ respectively, all outside $[1.96, \log_{10} M_U]$). For `T26_allE8nat_MX`, perturbativity requires $\log_{10}(M_X/\text{GeV}) \ge 3.167$ ($M_X \ge 1.47\text{ TeV}$).
   - Only `T28_2WeylDoub_ML` (hand-picking $k_L=2$ Weyl doublet pairs from `weakpair` at an intermediate scale while keeping `coltrip` at $M_U$ and 1 Higgs at $M_Z$) fits `0.23122` at $\log_{10}(M_L/\text{GeV}) = 4.271$ (1-loop) / $5.664$ (2-loop), with $\log_{10}(M_U/\text{GeV}) = 13.706$ (1-loop) / $13.660$ (2-loop) — which is both tuned to fit and $\sim 70\times$ below standard $SU(5)$ proton-decay limits ($\sim 10^{15.5}\text{ GeV}$).

## Slips
1. First run failed an MSSM 2-loop sanity assertion in `run.py`: (a) `H_u, H_d` had been doubled to 2 pairs instead of 1 pair in the MSSM test; (b) non-SUSY $\overline{\text{MS}}$ Machacek-Vaughn $b_{ij}$ differs from MSSM $b_{ij}$ by the super-gauge gaugino-sfermion-fermion Yukawa terms. Fixed by setting `mult=1` for `H_u, H_d` (verifying 1-loop MSSM `(33/5, 1, -3)`) and adding an exact 2-loop 2HDM check `((104/25, 18/5, 44/5), (6/5, 8, 12), (11/10, 9/2, -26))`.
2. Initial `standard_model.shorthand` reference was a closure local to `build()`; replaced with `rep_shorthand` in `run.py`.
3. `T26_allE8nat_MX` initially omitted `min_log10_MI_GeV_for_perturbativity` in the non-universal branch; added exact linear solve in `run.py`.

## Limits
- Measured values at $M_Z$ are `'from memory, to be checked'` (no network lookup).
- Top Yukawa $y_t$, Higgs quartic $\lambda_H$, and electroweak/finite threshold corrections ($m_t$, $m_H$, $\alpha_s$ matching) are omitted from the pure gauge 2-loop RGEs (standard $O(10^{-3})$ corrections, cannot bridge the $10\%$ SM gap).
- $E_8$ root census fixes $(SU(3)_c \times SU(2)_L \times U(1)_Y)$ representations, not spin/statistics or mass thresholds; all spin assignments and threshold scales are explicit choices tested here.

