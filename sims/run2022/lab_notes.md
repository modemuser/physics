# Lab Notes — Run 2022 (`10`-vs-`5bar` Plain `5-2` Inversion Probe on `tick_frame_label`)

## 1. Searched first
- `.venv/bin/python scripts/registry.py find tick_frame_label 5-2` and `.venv/bin/python scripts/seen.py tick_frame_label 5-2` -> `CRY-1779` (`run2012`), `CRY-1778` (`run2015`), `CRY-1777` (`run2016`), `CRY-1780` (`run2020`).
- `.venv/bin/python scripts/registry.py find 10-vs-5bar seesaw` and `.venv/bin/python scripts/seen.py 10-vs-5bar seesaw` -> `CRY-1780` (`run2020`: `old_label` `(E18, E25, E38, E38)` + `h_O` + Copy-4 seesaw hit `1.176x` on 9 masses alone, `2.927x` PDG / `2.948x` MZ_MEM wall on `all12` once CKM is included, due to shared diagonal `D_10` locking `m_c/m_u` against `|V_us|`).
- Read `SPINE-INDEX.md` section `A mass joins left to right` (HL-76), `src/python/physics/labels.py`, `sims/run2015/run.py`, and `sims/run2020/run.py`.

## 2. Labellings, orders, and exact setup tested
- **Labelling:** `tick_frame_label` (`physics.labels.tick_frame_label`), tick's five places `1, 2, 3, 4, X`, Plain `5 - 2` across all `10` joining pairs `P = (p_a, p_b)` (`Pc` = 3 remaining single places for `10`-plet `Q, u^c, e^c`; `Pc_pairs` = 3 pairs in `Pc` for `5bar`-plet `d^c, L`, plus `P` in `wide` `3x4`). Contrasted directly against `old_label` (`CRY-1780`, Copies `1..4` at storeys `6,7,8,8`).
- **Orders & Tits lift:** Constructed operators in exact `Q[u]/<u^8 - 7u^6 + 14u^4 - 8u^2 + 1>` and SymPy `Rationals` across both `standard` and `bipartite` Coxeter orders, and verified exact invariance (`std == bip_g8_tits`) on all top winners at 70-dps `mpmath` using the unique `g_8 in W(E_8)` (`det = -1`) lifted to `tilde{g}_8 in Aut(E_8)` with Chevalley signs `g8_eta` and weak-doublet `E_W` row alignment.
- **Operators (`h_O(a,b) = <a, O b> + i <a, O J b>` or `Q13_J13`):** `I`, `K8inv`, `Q18_skew`, `13_J13`.
- **Modes (`L^0` paired with `5bar`, colour-traced quarks `G = sum_c M_c M_c^H`):**
  1. `strict_noSS_v1`: `3x3` `up` (`M_u[i,i]=0`), `3x3` anti-diagonal `dn_strict`, `lep_strict`, `v(h)=1`.
  2. `strict_Pss_v1`: `5x5 -> 3x3` `P`-seesaw on `up`, `M_eff = M_{Pc,Pc} - xi_4 M_{Pc,P} M_{P,P}^{-1} M_{P,Pc}` (per colour `c`, integrating out the 2 `P`-places via `LB0[P]`), with `3x3` `dn_strict`/`lep_strict`.
  3. `wide_noSS_v1`: `3x3` `up`, `3x4` `dn_wide`/`lep_wide` (`v(h)=1`).
  4. `wide_Pss_v1`: `5x5 -> 3x3` `P`-seesaw on `up`, `3x4` `dn_wide`/`lep_wide` (`v(h)=1`).
  5. `wide_Pss_L05b`: same as `wide_Pss_v1`, with `L^0[Pc \ {p_i}]` carrying `S^{(5bar)}_{2-i}` (`L^0` paired with `5bar`).
- **Parameters:** Positive scales `(S^{(10)}_0, S^{(10)}_1, S^{(10)}_2 = 1)` on `Pc`, `(S^{(5bar)}_0, S^{(5bar)}_1, S^{(5bar)}_2)` on `Pc_pairs` (+ `S^{(5bar)}_P` in `wide`, + `xi_4 > 0` in `Pss`).
- **Targets (post-structural guide only):** PDG 2026 (`sims/run1926/pdg/*.json`) & `MZ_MEM` (`sims/run1875/run.py`) 9 fermion masses + PDG CKM (`|V_us|=0.22517, |V_cb|=0.04189, |V_ub|=0.003763, |J|=3.16e-5`). Metrics: `all13 = max(ew9, eckm)` (`ew9` = max factor over 9 masses with one optimal overall scale) and `all12 = max(m8, eckm)` (`m8` = max factor over 8 adjacent/cross ratios, matching `CRY-1780`).

## 3. Predictions vs. Results (Failed predictions FIRST)
- **FAILED / PARTIAL — Breaking `CRY-1780`'s `2.93x` wall (P2):**
  - On `CRY-1780`'s exact `all12` metric (`8` mass ratios + `4` CKM), `tick_frame_label` Plain `5-2` does **NOT** beat `CRY-1780`'s `2.927x` PDG / `2.948x` MZ_MEM wall: best `all12` here is **`3.088x` PDG** (`wide_Pss_v1`, `13_J13`, `P=34`, limited by `m_t/m_c` off by `3.09x`) and **`4.319x` MZ_MEM** (`wide_Pss_L05b`, `13_J13`, `P=34`).
  - Even on **9 masses alone (`ew9`)**, `wide_Pss_v1` `13_J13` `P=34` only reaches **`1.7321x` PDG** (worse than `old_label`'s `1.176x` `m8`).
  - On **`all13`** (simultaneous 9-mass max factor `ew9` + 4 CKM), `wide_Pss_v1` `13_J13` `P=34` reaches **`2.0396x` PDG** (`ew9 = 2.04x`, `ckm = 1.58x`) and **`2.7850x` MZ_MEM** (`ew9 = 2.79x`, `ckm = 1.78x`), which outperforms `run2020`'s `all12`-optimized `asym_rel` solution evaluated under `all13` (`5.080x` PDG / `7.229x` MZ_MEM) only because `run2020` had `U1*U2` compounding `m_t/m_u` to `5.08x`.
- **FAILED — `10`-vs-`5bar` span asymmetry (P3):** Predicted `10`-span (`20..35`) significantly larger than `5bar`-span. In `wide_Pss_v1` (`13_J13`, `P=34`), `10`-span is `20.44` (PDG) / `20.61` (MZ_MEM) `ln(lambda_38)`, while `5bar`-span (over `Pc_pairs`) is **`21.82` (PDG) / `24.32` (MZ_MEM)** `ln(lambda_38)` — actually *slightly larger* than the `10`-span! (Only in `strict_Pss_v1` and `wide_Pss_L05b` is `10`-span larger: `19.1..21.2` vs `12.7..13.2`.)
- **PASSED (P1):** Without `P`-seesaw, `strict_noSS_v1` (`62.365x` PDG / `94.147x` MZ_MEM) and `wide_noSS_v1` (`23.602x` PDG / `29.245x` MZ_MEM) fail catastrophically because `M_u[i,i] = 0` locks `m_t/m_c`.
- **PASSED (P4):** At 70-dps `mpmath`, `standard == bipartite_g8_tits` holds to **`2.26e-71 .. 7.24e-71`** on all 6 verified top winners.

## 4. Exact Results & Formulas
- **Sparsity & `5x5 -> 3x3` `P`-seesaw:** In `tick_frame_label` Plain `5-2`, `M_d` and `M_e` on `Pc x Pc_pairs` are anti-diagonal (`M[i, 2-i] != 0`), so `dn_strict` and `lep_strict` fix `m_{e,i}/m_{d,i}` independently of `(S^{(10)}, S^{(5bar)})`. Including `P` (`dc4, lm4`) adds column 3 (`M[i, 3]` via `L^0[Pc \ {p_i}]`). For `up` (`10 x 10`), `M_{Pc,Pc}[i,i] = 0`, whereas `M_{P,P}` (`2x2` on `P = {p_a, p_b}`, joined by `LB0[P]`) is off-diagonal (`M_{P,P}[0,0] = M_{P,P}[1,1] = 0`). Integrating out `P`:
  `M_{u,c}^{eff} = D_{10} ( M_{Pc,Pc,c} - xi_4 M_{Pc,P,c} M_{P,P,c}^{-1} M_{P,Pc,c} ) D_{10}`,
  where `S^{(10)}_a, S^{(10)}_b` cancel identically in `M_{Pc,P} M_{P,P}^{-1} M_{P,Pc}`, leaving a single seesaw coupling `xi_4 = 1/v(LB0[P])`.
- **Invertibility selection on `13_J13`:** For `I`, `K8inv`, `Q18_skew`, `det(M_{P,P,c}) != 0` on all `10` pairs `P` and `3` colours; for `13_J13`, `9/10` pairs have a zero `M_{P,P,c}` entry in at least one colour, leaving **`P = 34` as the unique nonsingular `13_J13` pair**.
- **Top PDG solutions (`all13` optimized, 70-dps verified):**
  - `wide_Pss_v1`, `13_J13`, `P=34`: `all13 = 2.0396x` (`ew9 = 2.04x`, `ckm = 1.58x`, `all12 = 3.088x`); scaled masses/PDG = `[1.544, 1.514, 0.490, 1.395, 1.630, 0.817, 0.951, 0.565, 0.874]`; CKM = `(|V_us|=0.251765, |V_cb|=0.028129, |V_ub|=0.003334, J=+2.00e-5)`; `ln(scale)/ln(lambda_38)` = `[-20.44, -18.69, -30.81, -8.98, -22.67, -16.09, -2.28]` for `(s10_0, s10_1, s5b_0, s5b_1, s5b_2, s5b_P, xi4)`.
  - `wide_Pss_L05b`, `13_J13`, `P=34`: `all13 = 2.2366x` (`ew9 = 2.24x`, `ckm = 1.47x`, `all12 = 3.393x`); CKM = `(0.282910, 0.028403, 0.004040, +2.34e-5)`.
  - `strict_Pss_v1`, `13_J13`, `P=34`: `all13 = 2.6492x` (`ew9 = 2.65x`, `ckm = 1.71x`, `all12 = 4.071x`).
  - Other operators in `wide_Pss_v1` (PDG `all13`): `K8inv` `4.399x (P=3X)`, `I` `5.429x (P=34)`, `Q18_skew` `5.684x (P=34)`.
- **Top `MZ_MEM` solutions (70-dps verified):**
  - `wide_Pss_v1`, `13_J13`, `P=34`: `all13 = 2.7850x` (`ew9 = 2.79x`, `ckm = 1.78x`, `all12 = 5.304x`).
  - `wide_Pss_L05b`, `13_J13`, `P=34`: `all13 = 2.9128x` (`ew9 = 2.91x`, `ckm = 1.67x`, `all12 = 4.319x`).

## 5. STRUCTURE vs READING
- **STRUCTURE:** Anti-diagonal `strict` `M_d, M_e`, zero-diagonal `M_{Pc,Pc}` in `up`, `S^{(10)}_{P}` cancellation in `5x5 -> 3x3` `P`-seesaw, unique nonsingularity of `13_J13` at `P=34`, and `std == bip_g8_tits` invariance to `<= 7.24e-71` are exact mathematical properties of E8 and the four operators.
- **READING:** Equating singular values of `M_{eff}` with PDG / `MZ_MEM` quark/lepton masses and treating `(S^{(10)}_p, S^{(5bar)}_p, xi_4)` as unconstrained tower boost parameters in `numpy`/`scipy` inversion is a deductive guide probe, not a forward derivation.

## 6. Slips, limits, and new relative to prior records
- **Slips fixed during development:** (i) Unsorted `(Pc + P)` pair keys raised `KeyError: ('3','1')` in `LB0` lookup -> replaced with `set(LB0.values())`; (ii) `13_J13` had singular `2x2` `M_{P,P,c}` on `9/10` pairs `P` -> guarded via `det > 1e-10`; (iii) `mp.matrix.inv()` -> `**-1`.
- **Limits:** Tested 4 operators (`I, K8inv, Q18_skew, 13_J13`), colour-traced quarks (`G = sum_c M_c M_c^H`), `5x5 -> 3x3` `P`-seesaw on `up` only (did not test `Class C` 1+2 mirror zero-block placements with `h_O`, `4x4` `u`-seesaw with `TH_3p1`-style diagonal, or `c0` single-colour CKM). Not Lean.
- **New relative to `CRY-1780`, `CRY-1778`, `CRY-1777`:** First full `10`-vs-`5bar` deductive inversion across all 10 pairs `P` of `tick_frame_label` Plain `5-2` with `5x5 -> 3x3` `P`-seesaw and `tilde{g}_8` invariance; shows `P`-seesaw drops `all13` by `~30x` (`62.4x -> 2.04x` PDG at `13_J13 P=34`) while leaving `all12 = 3.088x` (not breaking `CRY-1780`'s `2.93x` ratio wall).

## 7. Next computation
- Combine **`tick_frame_label` `Class C` (1+2 mirror placements of `CRY-1774`)** with **`h_O` (`Q18_skew`, `13_J13`) + `10`-vs-`5bar` tower weights**, OR test `P`-seesaw with `TH_3p1`-style diagonal / `c0` single-colour CKM on `13_J13 P=34` to test whether `m_t/m_c` (`3.09x`) and `m_e/m_d` (`1.73x` 9-mass floor) unlock simultaneously below `1.5x`.
