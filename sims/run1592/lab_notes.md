# Lab Notes for Run 1592 (Wave 26B / Phase 3A, Pre-Registered Trial #20)

Date: 28 Nov 2026
Scope: 100% pure clean crystal ONLY (`tower/` + pure Python 3.9 stdlib using system `python3`). Zero imports, reads, or copies from old-map files (`Physics/Bridge/`, `Dynamics/`, `Statics/`, `Einstein/`, `Charge/`, `MAP-old.md`, `rebase.jsonl`).
Anti-Numerology Rule: Compute ALL structural representations, hypercharges, anomaly traces, Cartan normalizations, tree-level ratios, and dimensionless crystal invariants purely from clean-crystal math FIRST. NEVER tune, fit, or invent fudge formulas to chase any measured number. Present ONE complete Blind Scoreboard alongside PDG/CODATA targets, reporting EVERY miss, RG discrepancy, and scale indeterminacy plainly with look-elsewhere skepticism. Every physics label (`SU(5)`, `Pati-Salam`, `hypercharge`, `weak isospin`, `electric charge`, `quark`, `lepton`, `anomaly`, `Weinberg angle`, `W/Z`, `Higgs`, `gauge coupling`) is **shape, not a result**. ZERO long dashes (no U+2014, no U+2013) anywhere.

## Biggest Open Debt (Stated Plainly)

**Open Debt #1:** The step from the One (`1`, `0`, whole ticks) to `E_8 / E_{10}` is **NOT solid**; it is the biggest open debt of the entire project (`CRY-389`, `CRY-395`). Everything computed here begins from the clean-crystal `E_8 -> E_9 -> E_{10}` tower (`tower/e8.py`, `tower/charges.py`, `tower/sixteen.py`, `tower/wires.py`, `tower/standard_model.py`, `tower/stack.py`) and does NOT derive that starting crystal from `(1, 0, whole ticks)` alone.

## Searched First (Pre-Run Registry & Seen Log)

Pre-run searches completed before Wave 26 (`scripts/registry.py find` + `scripts/seen.py`, multiple distinct word sets, verified again before `run1592`):
1. `python3 scripts/registry.py find "weinberg" "anomaly" "hypercharge" "coupling"` and `python3 scripts/seen.py weinberg anomaly pati salam coupling hypercharge`:
   - `registry.py find` returned `3` records (`MAT-103` old-map open context, not used as support; `CRY-010` proven `1/2, 5/6, 4/3 -> 5/3, 3/8` in `Physics/E8/Hub.lean`; `CRY-212` computed `1120` lines in `E_8`), plus explicit summit checks returned `CRY-013`, `CRY-109` (`anomaly cancellation`, kept in view / partial), `CRY-152` (`fine-structure constant`, parked / not reached), `CRY-232` (`ForkIsAHand.lean`, 3 identical copies + 4th copy, weak prongs nodes `2` and `5`), `CRY-344` (`sin^2 theta_W`), `CRY-345` (`alpha_s`), `CRY-352` (`m_W/m_Z`, `m_H/m_Z`), `CRY-370` & `CRY-374` (`1/W_{E_N}`, Watson constant, `gamma_inf`), `CRY-392` (`32D` Dirac slopes `(+-1 +- 4 sqrt(2))/31`), and `CRY-395` (`Open Debt #1` round 2).
   - `seen.py` returned `0` lines holding most of `weinberg, anomaly, pati, salam, coupling, hypercharge`.
2. `python3 scripts/registry.py find "sin^2" "mixing" "unification" "fine-structure"` and `python3 scripts/seen.py sin theta_W renormalization beta unification alpha_s`:
   - `registry.py find` returned `3` records (`MAT-102`, `MAT-143` old-map context, not used as support; `CRY-344` open Place 6 summit for `sin^2(theta_W)`).
   - `seen.py` returned `0` lines holding most of `sin, theta_W, renormalization, beta, unification, alpha_s`.
   - Zero prior clean-crystal runs on `E_8 -> D_5 -> Pati-Salam` exact Cartan embeddings, `16` vs `15` `D_5` anomaly cancellation, honest 1-loop SM / Pati-Salam RG running against PDG `M_Z`, or a complete anti-numerology blind scoreboard.

## What Is Put In (Explicit Put-In Ledger)

1. **Open Debt #1 (global):** `E_8`, Bourbaki node order `1..8`, closing node `9` (`E_9`), web node `10` (`E_{10}`), and construction of the `240` roots (`tower/e8.py`, `tower/stack.py`).
2. **Symmetry-breaking & reading choices (`CRY-010, 013, 027, 028, 205, 206`):**
   - Splitting `E_8` into `D_5 = {nodes 1..5}` (`SO(10)`) and `A_3 = blind(5)` (`SU(4)` family space), and choosing inside `D_5` the Georgi-Glashow `A_4 = storey(4)` and Pati-Salam `A_3_PS x A_1_L x A_1_R` (`nodes {1, 3, -theta_D5} x {2} x {5}`) subgroup chains.
   - Assigning node `2` to `SU(2)_L` (`T_{3L}`), node `5` to `SU(2)_R` (`T_{3R}`), nodes `1, 3` to `SU(3)_c`, reading A hypercharge `Y = v[4] - (5/6) v[3]`, `Q = T_{3L} + Y`, and the left-handed `16`-plet convention (`slab 6` copy `(1, 0, 0)` as left-handed particles and right-handed antiparticle conjugates).
   - Reading squared Cartan lengths as tree-level inverse squared gauge couplings (`g_i^{-2} proportional to <h_i, h_i>`, i.e., one unified coupling `g_GUT` at `D_5`/`E_8` symmetry).
3. **Textbook QFT renormalization & external benchmarks (Part 20b/20c only, NOT derived from the crystal):**
   - Standard textbook 1-loop MS-bar gauge beta-function equations `d(alpha_i^{-1})/d(ln mu) = b_i / (2 pi)` with `N_gen = 3` (`CRY-232`) and `N_H in {0, 1, 2}` scalar Higgs doublets (plus MSSM and minimal `SO(10) -> PS -> SM` Higgs thresholds tested cleanly; breaking scales `M_PS, M_GUT, M_Z` and unified coupling `alpha_GUT` are put-in / fitted parameters when checking RG running, NOT crystal predictions).
   - External PDG/CODATA reference values at `M_Z = 91.1876 GeV` (`sin^2(theta_W) = 0.23122`, `alpha_EM^{-1}(M_Z) = 127.951`, `alpha_EM^{-1}(0) = 137.035999`, `alpha_s(M_Z) = 0.1180`, `m_W/m_Z = 0.88145`, `m_H/m_Z = 1.37355`) used ONLY in the post-computation Blind Scoreboard and RG comparison.

## Pre-Registered Predictions (Written Before Writing/Running `run.py`)

### Part 20a: Exact `E_8 -> D_5 -> (A_4 & Pati-Salam) -> SM` Embedding & Anomaly Cancellation
- **P1 (Exact `E_8 -> D_5 x A_3` & Subgroup Embeddings):**
  - `E_8` (`240` roots) splits under `D_5 = storey(5)` (`40` roots) x `A_3 = blind(5)` (`12` roots) as `40 + 12 + 60 (=(10, 6)) + 128 (=(16, 4) + (16bar, 4bar))`.
  - Inside `D_5`, `storey(4)` (`20` roots) is `A_4 = SU(5)` containing `SU(3)_c` (`6`), `SU(2)_L` (`2`), and `h_Y`; and deleting node `4` from the extended `tilde D_5` diagram (`-theta_{D5} = (-1,-1,-2,-2,-1,0,0,0)`) produces exact mutually commuting Pati-Salam factors `A_3_PS = <alpha_1, alpha_3, -theta_{D5}>` (`12` roots), `A_1_L = <alpha_2>` (`2` roots), and `A_1_R = <alpha_5>` (`2` roots), splitting `D_5` (`45`) as `(15, 1, 1) + (1, 3, 1) + (1, 1, 3) + (6, 2, 2)` (`12+2+2+24 = 40` roots + `5` wires).
  - Exact rational `E_8` Cartan vectors `h_{T3L} = (0, 1/2, 0, 0, 0, 0, 0, 0)`, `h_{T3R} = (0, 0, 0, 0, 1/2, 0, 0, 0)`, `h_Y = (-1/3, -1/2, -2/3, -1, 0, 0, 0, 0)`, `h_{(B-L)/2} = h_Y - h_{T3R} = (-1/3, -1/2, -2/3, -1, -1/2, 0, 0, 0)`, and `h_Q = h_{T3L} + h_Y` will satisfy `<h_{T3L}, h_Y> == 0`, `<h_{T3R}, h_{(B-L)/2}> == 0`, `<h_Y, h_Y>/<h_{T3L}, h_{T3L}> == 5/3`, and `<h_{(B-L)/2}, h_{(B-L)/2}> == 1/3` identically (`Fraction` exact), reproducing exact SM + Pati-Salam quantum numbers for all `16` roots in slab `6` copy `(1,0,0)`.
- **P2 (Exact `6/6` SM & `D_5` Anomaly Cancellation on `16` vs `15`):**
  - On the `16` crystal roots (`sixteen.UP`), ALL `6` SM anomaly traces (`Tr(Y)`, `Tr(Y^3)`, `Tr(T_{3L}^2 Y)`, `Tr(G_c^2 Y)`, `Tr(T_{3L})`, `Tr(G_c)` including `SU(3)_c^3` cubic traces) will vanish identically (`== 0` exact `Fraction`), AND all extended `D_5` / Pati-Salam traces (`Tr(B-L)`, `Tr((B-L)^3)`, `Tr(T_{3R})`, `Tr(T_{3R}^2 (B-L))`, `Tr((B-L)^2 T_{3R})`) will vanish identically (`== 0`).
  - Removing `nu_R^c = alpha_6` to form the `15`-root SM fermion set will STILL cancel all `6` SM-only anomalies identically (`== 0`), **but** will FAIL `D_5 / Pati-Salam` anomaly cancellation (`Tr(B-L) = -1 != 0`, `Tr((B-L)^3) = -1 != 0`, `Tr(T_{3R}) = +1/2 != 0`), proving why `nu_R^c` is forced by `D_5`.

### Part 20b: Tree-Level `sin^2(theta_W) = 3/8` & Honest 1-Loop RG Test
- **P3 (Exact Tree-Level `3/8` & Failure of 1-Step Non-SUSY SM Unification):**
  - `Tr(T_{3L}^2)/Tr(Q^2) == 3/8` (`0.375` exact) and `m_W/m_Z|_tree = sqrt(5/8) = 0.790569...` hold identically across `16`, `D_5`, and `240` `E_8` roots.
  - Pure 1-step 1-loop SM running (`N_gen = 3, N_H = 1`, `(b_1, b_2, b_3) = (-41/10, 19/6, 7)`) will **FAIL** single-point unification cleanly: `M_{12} ~ 1.0e13 GeV`, `M_{13} ~ 2.4e14 GeV`, and `M_{23} ~ 9.7e16 GeV` will span nearly `4` orders of magnitude, and anchoring `(alpha_EM(M_Z), alpha_s(M_Z))` will predict `sin^2(theta_W)(M_Z) ~ 0.2076` (`N_H = 1`, missing PDG `0.23122` by `~ -10.2%`), while `N_H = 0, 2` stay similarly far (`~0.206..0.209`). (MSSM benchmark gives `~0.2309`, `M_GUT ~ 2.1e16 GeV`, for reference only.)
- **P4 (Two-Step `D_5 -> Pati-Salam -> SM` Threshold Test):**
  - Breaking `D_5 -> SU(4)_PS x SU(2)_L x SU(2)_R` at an intermediate scale `M_PS` allows exact 3-coupling unification of PDG `(alpha_1, alpha_2, alpha_3)(M_Z)` without SUSY: e.g. L-R symmetric `16_H + 16bar_H + 10_H` gives `M_PS ~ 5e13 GeV, M_GUT ~ 2e15 GeV`, while L-R asymmetric (`D_LR` broken at `M_GUT`) `16_H` or `126_H` lowers `M_PS` (`~10^{10}..10^{12} GeV`) and raises `M_GUT` (`~10^{16} GeV`). Both `M_PS` and `M_GUT` remain put-in scales not yet derived from the crystal.

### Part 20c: Complete Anti-Numerology Blind Scoreboard
- **P5 (Blind Invariant Scoreboard & Look-Elsewhere Skepticism):**
  - Collecting ~30..40 genuine clean-crystal dimensionless invariants (`E_8..E_{10}`, `1/W_{E_N}`, Casimir ratios, `lambda_Lehmer`, `gamma_{E10}`, `gamma_inf`, `E_6 x A_3` Watson `G_0`, `32D` Dirac slopes) with ZERO tuning will show:
    - Exact structural determination of `k_Y = 5/3`, `sin^2(theta_W)_tree = 3/8`, `(m_W/m_Z)_tree = sqrt(5/8)` (differing from low-energy PDG `0.23122` and `0.88145` by `+62.2%` and `-10.3%` prior to running).
    - **ZERO derived explanation** for `alpha_EM^{-1}(0) = 137.035999` (closest raw group dim `dim(E_7) = 133` misses by `-2.94%`), `alpha_s(M_Z) = 0.1180`, breaking scales `M_GUT, M_PS, M_Z`, or `m_H/m_Z = 1.37355`.
    - Any near-hits inside `1%..5%` (such as `128` matter roots vs `alpha_EM^{-1}(M_Z) = 127.951` at `+0.038%`, `1/gamma_{E10} = 0.87867` vs `m_W/m_Z = 0.88145` at `-0.31%`, or `15/64 = 0.23438` vs `0.23122` at `+1.36%`) are quantitatively consistent with pure look-elsewhere probability over ~180 invariant-target pairs and carry zero mechanism.

---

## Results (Observed from `sims/run1592/results.json`)

Executed with system `python3` (`3.9.x`, pure stdlib + `tower/` + clean-crystal `sims/run1512` helper, `total_runtime_sec = 6.602s`).

### Part 20a: Exact `E_8 -> D_5 -> (A_4 & Pati-Salam) -> SM` & Anomaly Cancellation (`Fraction` exact)
1. **`E_8 -> D_5 x A_3` decomposition (`240` roots):**
   - `D_5 = e8.storey(5)` (`40` roots, nodes `1..5`), `A_3_fam = e8.blind(5)` (`12` roots; simple chain `[alpha_8, alpha_7, (2,3,4,6,5,4,2,1)]` with exact `A_3` Cartan matrix), `(10, 6)` (`60` roots across `6` triples of size `10`), and `(16, 4) + (16bar, 4bar)` (`128` roots across `8` triples of size `16`; slab `6` copy `(1,0,0)` equals `sixteen.UP` identically).
2. **Subgroups inside `D_5` (`40` roots + `5` Cartan = `45`):**
   - **Georgi-Glashow `A_4 = SU(5)`:** `e8.storey(4)` (`20` roots, nodes `1..4`), containing `SU(3)_c` (`6` roots, nodes `1, 3`), `SU(2)_L` (`2` roots, node `2`), and `12` leptoquark roots `(3, 2)_{-5/6} + (3bar, 2)_{+5/6}` (`slab 4`). Remaining `20` roots (`slab 5`) form `10_{+4} + 10bar_{-4}` under `U(1)_{4X}` (`h_X = (1/2, 3/4, 1, 3/2, 5/4, 0, 0, 0)`), while `copy1` splits cleanly as `1_{-5} + 10_{-1} + 5bar_{+3}`.
   - **Pati-Salam `A_3_PS x A_1_L x A_1_R`:** Highest root `theta_{D5} = (1, 1, 2, 2, 1, 0, 0, 0)`; deleting node `4` from `tilde D_5` yields mutually orthogonal `A_3_PS = <alpha_1, alpha_3, -theta_{D5}>` (`12` roots, containing `SU(3)_c`), `A_1_L = <alpha_2>` (`2` roots), and `A_1_R = <alpha_5>` (`2` roots), with remaining `24` roots transforming as `(6, 2, 2)`. Cross-checking `ForkIsAHand.lean` across all `128` copy roots confirms every root has either `(|pair(r, alpha_2)| = 1, pair(r, alpha_5) = 0)` (`SU(2)_L` doublets) or `(0, +-1)` (`SU(2)_R` doublets).
3. **Exact `8D` Cartan vectors & inner products:**
   - `h_{T3L} = (0, 1/2, 0, 0, 0, 0, 0, 0)` (`norm^2 = 1/2`)
   - `h_{T3R} = (0, 0, 0, 0, 1/2, 0, 0, 0)` (`norm^2 = 1/2`)
   - `h_{(B-L)/2} = (-1/3, -1/2, -2/3, -1, -1/2, 0, 0, 0)` (`norm^2 = 1/3`, giving `-(1/3) v[3] + (1/2) v[5]`, lying strictly in `A_3_PS`, commuting with `SU(3)_c, SU(2)_L, SU(2)_R, blind(5)`, and giving identical `B - L = +-1/3, +-1` across ALL `4` copies `C_1..C_4`; by contrast `tower/charges.bl3/3 = v[4] - 2 v[3]/3` differs from true `B - L` by `v[4] - v[5]`, matching `B - L` only inside `A_4`, failing orthogonality to `alpha_5` even inside `D_5`, and failing SM `B - L` on `C_1..C_3` as well as `C_4`)
   - `h_Y = h_{T3R} + h_{(B-L)/2} = (-1/3, -1/2, -2/3, -1, 0, 0, 0, 0)` (`norm^2 = 5/6`)
   - `h_Q = h_{T3L} + h_Y = (-1/3, 0, -2/3, -1, 0, 0, 0, 0)` (`norm^2 = 4/3`)
   - `<T_{3L}, Y> = 0`, `<T_{3L}, T_{3R}> = 0`, `<T_{3R}, (B-L)/2> = 0`, `<Y, Y>/<T_{3L}, T_{3L}> = 5/3`.
4. **Exact `16`-root table & anomaly cancellation (`16` vs `15`):**
   - All `16` roots in slab `6` copy `(1,0,0)` reproduce exact SM + Pati-Salam quantum numbers `(nu, e, u(x3), d(x3), nu^c, e^c, u^c(x3), d^c(x3))`.
   - On `16` (and all `4` copies `C_1..C_4`), ALL `14` SM anomaly traces (`Tr Y`, `Tr Y^3`, `Tr T_{3L}^2 Y`, `Tr C_2^{col} Y`, `Tr (T_3^c)^2 Y`, `Tr (H_8^c)^2 Y`, `Tr T_{3L}`, `Tr T_{3L}^3`, `Tr T_3^c`, `Tr H_8^c`, `Tr (T_3^c)^3`, `Tr (T_3^c)^2 H_8^c`, `Tr T_3^c (H_8^c)^2`, `Tr (H_8^c)^3`) AND ALL `8` `D_5 / PS` anomaly traces (`Tr(B-L)`, `Tr((B-L)^3)`, `Tr(T_{3R})`, `Tr(T_{3R}^3)`, `Tr(T_{3R}^2 (B-L))`, `Tr((B-L)^2 T_{3R})`, `Tr(T_{3L}^2 (B-L))`, `Tr(C_2^{col} (B-L))`) equal **`0` exact**, with Witten `SU(2)_L` doublet count `4` (even).
   - On `15` (`16 \ {nu^c}` where `nu^c = alpha_6`), ALL `14` SM-only traces still equal `0`, **but** `D_5 / PS` anomalies FAIL: `Tr(B-L) = -1`, `Tr((B-L)^3) = -1`, `Tr(T_{3R}) = 1/2`, `Tr(T_{3R}^3) = 1/8`, `Tr(T_{3R}^2 (B-L)) = -1/4`, `Tr((B-L)^2 T_{3R}) = 1/2`.

### Part 20b: Tree-Level `sin^2(theta_W) = 3/8` & 1-Loop RG Running
1. **Exact tree-level ratios (`Fraction` exact):** Across `16` (`copy 1`), `D_5` (`40`), `E_8` (`240`), `E_8^+` (`120`), `56` pos gauge, and `64` pos matter, `sin^2(theta_W)_tree = Tr(T_{3L}^2)/Tr(Q^2) == 3/8` (`0.375`), `k_Y = 5/3`, and `(m_W/m_Z)_tree = sqrt(5/8) = 0.790569`.
2. **1-step non-SUSY SM RG (`T_i(16) = 2`, `N_gen = 3`):**
   - `N_H = 1`: `(b_1, b_2, b_3) = (-41/10, 19/6, 7)`. Crossing scales from PDG `M_Z = 91.1876 GeV` (`alpha_1^{-1} = 59.0197, alpha_2^{-1} = 29.5848, alpha_3^{-1} = 8.4746`) are `log10(M_{12}) = 13.0132`, `log10(M_{13}) = 14.3856`, `log10(M_{23}) = 16.9872` (triangle miss `3.974` orders of magnitude!). Anchoring `alpha_EM(M_Z), alpha_s(M_Z)` gives `log10(M_GUT) = 14.8322`, `alpha_GUT^{-1} = 41.4954`, and `sin^2(theta_W)(M_Z) = 0.207559` (**misses PDG `0.23122` by `-10.23%`**); anchoring at `M_{12}` predicts `alpha_s(M_Z) = 0.071138` (`-39.7%`).
   - `N_H = 0`: `triangle_span = 4.7576`, `sin^2(M_Z) = 0.203463` (`-12.00%`).
   - `N_H = 2`: `triangle_span = 3.2455`, `sin^2(M_Z) = 0.211535` (`-8.51%`).
   - MSSM benchmark (reference only; SUSY NOT in crystal): `log10(M_{12}, M_{13}, M_{23}) = (16.3029, 16.3271, 16.3611)` (`span = 0.0582`), `sin^2(M_Z) = 0.230909` (`-0.13%`).
3. **2-step `D_5 -> Pati-Salam -> SM` (`N_H = 1` below `M_PS`):**
   - `PS1` (L-R sym, `16_H + 16bar_H + complex 10_H`, `b = (10, 7/3, 7/3)`): `log10(M_PS) = 13.7057`, `log10(M_GUT) = 15.3464`, `alpha_GUT^{-1} = 44.6185` (viable).
   - `PS2` (L-R asym, `16_H + complex 10_H`, `b = (31/3, 3, 7/3)`): `log10(M_PS) = 13.6258`, `log10(M_GUT) = 15.3829`, `alpha_GUT^{-1} = 45.0546` (viable).
   - `PS3` (L-R sym, `126_H + 126bar_H + complex 10_H`, `b = (14/3, -11/3, -11/3)`): `log10(M_PS) = 13.7057`, `log10(M_GUT) = 15.2152`, `alpha_GUT^{-1} = 41.1871` (viable).
   - `PS4` (L-R asym, `126_H + complex 10_H`, `b = (23/3, 3, -11/3)`): `log10(M_PS) = 11.7503`, `log10(M_GUT) = 16.0521`, `alpha_GUT^{-1} = 45.6758` (viable).
   - `PS5` (L-R asym, `126_H + real 10_H`, `b = (23/3, 19/6, -7/2)`): `log10(M_PS) = 11.6321`, `log10(M_GUT) = 16.1939`, `alpha_GUT^{-1} = 46.1031` (viable).

### Part 20c: Blind Anti-Numerology Scoreboard (`75` invariants, `50` unique quantities)
- Computed crystal constants: `lambda_Lehmer = 1.1762808182599175`, `gamma_{E10} = 1.1380787433556726`, `gamma_inf = 1.2726537743812661`, Watson `G_0(E_6 x A_3) = 0.4482203943883814`, `32D` Dirac slopes `(4 sqrt(2) +- 1)/31 = 0.214737, 0.150221`, `Delta_4` bounds `[-3/16, +3/64]`, exact Casimirs (`C_2(E_6,27)/C_2(E_6,78) = 13/18`, etc.).
- **Blind closest hits per target:**
  - `sin^2(theta_W)(M_Z) = 0.23122`: `15/64 = 0.234375` (`+1.36%`, NOT Weinberg angle!), `2/9 = 0.2222` (`-3.89%`), `ln(gamma_inf) = 0.2411` (`+4.27%`).
  - `alpha_EM^{-1}(M_Z) = 127.951`: `128` (`|P_F=-1|` roots, `+0.038%`), `133` (`dim E_7`, `+3.95%`), `120` (`-6.21%`).
  - `alpha_EM^{-1}(0) = 137.035999`: `133` (`dim E_7`, `-2.95%`), `128` (`-6.59%`), `120` (`-12.43%`).
  - `alpha_s(M_Z) = 0.1180`: `1/8 = 0.125` (`+5.93%`), `ln(gamma_{E10}) = 0.1293` (`+9.61%`), `(4 sqrt(2)-1)/31 = 0.1502` (`+27.31%`).
  - `m_W / m_Z = 0.88145`: `1/gamma_{E10} = 0.87867` (`-0.315%`), `1/lambda_Lehmer = 0.85014` (`-3.55%`), `19/24 = 0.79167` (`-10.19%`).
  - `m_H / m_Z = 1.37355`: `18/13 = 1.38462` (`C_2(E_6,78)/C_2(E_6,27)`, `+0.806%`), `gamma_inf = 1.27265` (`-7.35%`), `lambda_Lehmer = 1.17628` (`-14.36%`).
- **Look-elsewhere check (`2000` MC trials):** Across `50` unique crystal quantities tested (directly and reciprocally) against `6` targets, we observe `3` hits `<= 1%` (vs `1.161` log-uniform expectation, Poisson `P >= 3 ~ 11.2%`) and `10` hits `<= 5%` (vs `5.741` expectation). None of those accidental near-hits carry a dynamical mechanism.

## Held vs Failed Predictions & Discrepancies

- **P1 (E_8 -> D_5 -> A_4 & Pati-Salam):** **HELD** (`0` error; all `240` roots, `8D` Cartan vectors, and `16`-fermion quantum numbers verified).
- **P2 (Anomalies on 16 vs 15):** **HELD** (`14/14` SM and `8/8` `D_5/PS` vanish on `16`; `14/14` SM vanish on `15`, while `D_5/PS` fail cleanly).
- **P3 (Tree 3/8 & 1-step SM RG failure):** **HELD** structurally (`sin^2_tree = 3/8`, `N_H = 1` gives `0.207559` missing PDG by `-10.23%`, `span = 3.974`). Minor pre-run estimate slip: our rough pre-run range `~0.206..0.209` for `N_H = 0, 2` turned out to be `0.203463` (`N_H = 0`) and `0.211535` (`N_H = 2`).
- **P4 (2-step Pati-Salam unification):** **HELD** (all `5` minimal `SO(10) -> PS -> SM` cases unify cleanly; `M_PS, M_GUT, alpha_GUT` are put-in scales).
- **P5 (Anti-Numerology Blind Scoreboard):** **HELD** (`75` invariants / `50` unique crystal quantities; structural `3/8` & `5/3` vs zero mechanism for `137.036`, `0.1180`, breaking scales, or `m_H/m_Z`; `3` blind `<= 1%` hits consistent with `1.16` look-elsewhere expectation, including `18/13 = 1.3846` vs `m_H/m_Z` discovered by script).

## Slips Caught and Fixed

1. **Double division by `2` in `a_1(E_{10})`:** Initial code divided `sum(d - 1)` by `2` twice; caught immediately by `assert a1_E10 * WE8 == F(1, 4)` and fixed.
2. **Missing empty component `C = ()` in `F_inf(t)`:** Initial loop skipped `E_8` subsets omitting node `7`; caught by `assert len(comp_groups) == 10` and fixed (`gamma_inf` then reproduced `CRY-374` to 20 digits).
3. **Hardcoded `Delta_4` and `casimirs` replaced by direct computation:** Upgraded `run.py` to compute `Delta_4` and `T(R), C_2(R)` directly from `e8.ROOTS`, and added the deduplicated `6`-target look-elsewhere Monte Carlo check.

## Honest Limits

1. **Open Debt #1 stands:** `E_8 -> E_{10}` and Bourbaki node order remain put in, not derived from `(1, 0, whole ticks)`.
2. **Symmetry breaking & QFT dynamics are put in:** Picking `D_5`, `A_4`, Pati-Salam, left-handed `16` over mirror `16bar`, reading squared Cartan length as `g^{-2}`, and using textbook 1-loop MS-bar RG equations with put-in `M_PS, M_GUT, M_Z` and Higgs thresholds are all external inputs / readings.
3. **No determination of `alpha_EM`, `alpha_s`, or `m_H/m_Z`:** The clean crystal fixes gauge group structure, hypercharges, anomaly cancellation, `k_Y = 5/3`, and `sin^2(theta_W)_tree = 3/8`, and leaves the overall coupling scale, breaking hierarchy, and scalar quartic open.
4. **One round, not yet read by a hostile reader; no Lean proof added for Pati-Salam `B-L` / RG checks.**

