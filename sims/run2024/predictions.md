# Predictions for Run 2024 (before writing or running `run.py`)

**Goal:** Joint 16-observable probe anchoring `5bar` + `L^0` onto the top `run2019` PMNS/neutrino winners (`1.42x` `K8inv/uniform/dist_sqrt_max/s20_bracket/P=4X`, `1.44x` `Q18_skew/uniform/dist_sqrt_max/none/P=24`, `1.51x` `I_plus_13J13/h_mir_root/dist_sqrt_root/s20_bracket/P=24`, plus `1.28x angF` `K8inv_plus_13J13/h_mir_max/none/s20_bracket/P=12`), keeping `v(h)` fixed in `L^0`, and applying steeper tower powers / Copy-4 seesaw asymmetrically on the `10`-plet in both `tick_frame_label` Plain `5-2` and `old_label`.

## Searched First
- `.venv/bin/python scripts/registry.py find Higgs neutrino L0` and `seen.py Higgs neutrino L0`: found `CRY-1627`, `CRY-1629`, `CRY-1694`, `CRY-1731` (section `HL-78`: "Higgs and neutrinos: one slot").
- `.venv/bin/python scripts/registry.py find PMNS neutral 40x40` and `seen.py PMNS neutral 40x40`: found `CRY-403`, `CRY-1007`.
- `.venv/bin/python scripts/registry.py find "Plain 5-2" "old_label"`: found `CRY-1778` (`run2015`), `CRY-1779` (`run2012`), `CRY-1777` (`run2016`), `CRY-1780` (`run2020`, `old_label` Copy-4 seesaw `10-vs-5bar` hitting `1.176x` on 9 masses alone and `2.927x` wall with CKM).
- Read `sims/run2019/out.txt` and `sims/run2019/run.py` (without modifying `sims/run2019/`).

## Quantitative Predictions (closed before any computation)

1. **PMNS preservation under asymmetric `10`-plet scaling (`tick_frame_label` Plain `5-2`):**
   - In `lep_strict` (`3x3` `e^c(Pc) x L^-(Pc_pairs)` via `L^0(P)`), the mass matrix is monomial (one nonzero entry per row and column). Scaling the `10`-plet `e^c` rows scales the lepton singular values directly while keeping `U_e` a permutation matrix.
   - Therefore, for `lep_strict`, at least one monotonic `10`-plet scaling ordering on `Pc` will preserve the exact `1.42x / 1.44x / 1.51x` PMNS score of the `run2019` anchors while lifting `mu/e` and `tau/mu` into the `O(10^2)` and `O(10)` range (`<= 2x` on lepton and down ratios).
   - *Uncertainty:* With `lep_wide` (`3x4`), the 4th column `L^-(P)` breaks monomiality and rotates `U_e`; we do not know whether `lep_wide` preserves `PMNS <= 2x`.

2. **Structural `t/c` bottleneck in `3x3` Plain `5-2` vs Copy-4 seesaw in `old_label`:**
   - In `tick_frame_label` Plain `5-2`, the `3x3` `up` matrix `Q_u(Pc) x u^c(Pc)` has **exact zeros on the diagonal**. For any steep hierarchical `10`-plet profile `s_1 << s_2 << s_3`, `D_10 M_{up,0} D_10` has singular values scaling as `(O(s_1^2), O(s_2 s_3), O(s_2 s_3))` rather than `(s_1^2, s_2^2, s_3^2)`. Thus we predict `t/c` in `3x3` Plain `5-2` will stay `<= 30` (missing PDG/MZ `t/c ~ 277` by `> 5x`) unless `M_{up,0}` itself has huge `23`-vs-`32` asymmetry.
   - Conversely, in **`old_label` `4x4` Copy-4 seesaw** (`M_eff = M_33 - M_31 M_44^-1 M_13`, where `gN` maps `nu(1..4)` to `L^0(1X,2X,3X,4X)` and `Higgs_10_6` to the remaining 6 `L^0` pairs), the seesaw rank-1 term restores the diagonal `O(s_3^2/Lambda_4)`, enabling double hierarchy (`t/c > 100` and `c/u > 100`, `ew6 <= 2x`). However, we predict the `CRY-1780` `D_10` CKM trade-off wall (`>= 2.5x`) will persist or tighten when jointly scoring `old_label` PMNS. We do not know beforehand whether `old_label` `nu(1,2,3)` gives `< 3x` PMNS simultaneously with Copy-4 seesaw.

3. **Overall 16-observable joint score (`9 masses + 4 CKM + 4 PMNS`):**
   - Asymmetric `10`-plet scaling (`10 x 10` vs `10 x 5bar`) will naturally bring `b/t` down from `O(1)` into the `O(0.01–0.05)` window (`<= 2.5x` of PDG/MZ).
   - We predict **zero models** across both `tick_frame_label` Plain `5-2` and `old_label` will achieve `<= 2.0x` on all 16 observables simultaneously (predicting best joint `maxF_16 >= 3.0x` in `tick_frame_label` due to `t/c` or CKM, and `>= 2.5x` in `old_label`).

4. **Order invariance (`std == bip_g8_tits`):**
   - On the top 1-3 winners checked in 70-dps `mpmath`, `standard` and `bip_g8_tits` will agree to `< 1e-45` relative difference across all 16 observables, spectra, and mixing parameters.

## Labellings & Reflection Orders
- Will carry both `tick_frame_label` (`1, 2, 3, 4, X`) and `old_label` (Copies `1, 2, 3, 4` via `gN`), clearly stating which each statement uses.
- Will test `standard` in fast vectorized `numpy`/`scipy` scans, and verify top 1-3 winners in 70-dps `mpmath` in both `standard` and `bip_g8_tits` (full Tits lift `g8_tilde`).
- Will write `\varphi` for `\sqrt{5}` where needed.
