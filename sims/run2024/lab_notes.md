# Lab Notes — Run 2024

**Task:** Fast joint 16-observable probe (`Higgs = neutrino` in the `40x40` `L^0` slot + asymmetric `10`-vs-`5bar` scaling) in both `tick_frame_label` Plain `5-2` and `old_label` Copy-4 seesaw.

## 1. Searched First
- `.venv/bin/python scripts/registry.py find Higgs neutrino L0` & `seen.py Higgs neutrino L0` -> `CRY-1627`, `CRY-1629`, `CRY-1694`, `CRY-1731` (`HL-78`: `"Higgs and neutrinos: one slot"`).
- `.venv/bin/python scripts/registry.py find PMNS neutral 40x40` & `seen.py PMNS neutral 40x40` -> `CRY-403`, `CRY-1007`.
- `.venv/bin/python scripts/registry.py find "Plain 5-2" "old_label"` -> `CRY-1778` (`run2015`), `CRY-1779` (`run2012`), `CRY-1777` (`run2016`), `CRY-1780` (`run2020`, `old_label` Copy-4 seesaw).
- Read `sims/run2019/out.txt`, `sims/run2019/run.py`, `sims/run2020/out.txt`, `sims/run2020/run.py`, `notes/literature/pdg-ckm-2026.md`, and `sims/run1926/pdg/*.json` (without modifying any of them).

## 2. Tested & Predicted
- **Predictions (`sims/run2024/predictions.md`, written before `run.py`):**
  1. Monomial `lep_strict` (`3x3`) in `tick_frame_label` Plain `5-2` allows an ordering of asymmetric `10`-plet scaling to preserve the `1.42x–1.51x` PMNS anchor while lifting `mu/e, tau/mu` to `<= 2x`.
  2. In `3x3` Plain `5-2`, zero diagonal in `up` (`Q_u x u^c`) caps `t/c <= 30`, whereas `old_label` `4x4` Copy-4 seesaw supplies diagonal `O(s_3^2 / Lambda_4)` for `ew6 <= 2x` (with `>= 2.5x` CKM wall).
  3. Asymmetric `10`-plet scaling brings `b/t <= 2.5x`, with 0 models hitting `<= 2.0x` across all 16 observables.
  4. Exact `std == bip_g8_tits` invariance to `< 1e-45` at 70-dps `mpmath`.
- **Setup tested (`sims/run2024/run.py`, 249 lines, 9.26s):**
  - Anchored `5bar` + `L^0` onto the 4 top PMNS winners of `run2019/out.txt`:
    - `A1_K8inv_4X` (`uniform`, `K8inv`, `dist_sqrt_max`, `s20_bracket`, `P=4X`, `1.42x`),
    - `A2_Q18s_24` (`uniform`, `Q18_skew`, `dist_sqrt_max`, `mss=none`, `P=24`, `1.44x`),
    - `A3_Ip13J_24` (`h_mir_root`, `I_plus_13J13`, `dist_sqrt_root`, `s20_bracket`, `P=24`, `1.51x`),
    - `A4_K8Ip13J_12` (`h_mir_max`, `K8inv_plus_13J13`, `none`, `s20_bracket`, `P=12`, `1.28x` angF).
  - Scanned asymmetric `10`-plet weights: `dist_sqrt^p` (`p=1..10`), `(E18, E25, E38)^a` (`a=1..3`, 6 permutations), and integer `lambda_38^(0, k1, k2)` (`k1, k2 <= 29`, 6 permutations) in `tick_frame_label` Plain `5-2`; and `4x4 -> 3x3` Copy-4 seesaw (`only4_E12sgn`, `TH_3p1_E12`, `Lambda_4 = lambda_38^{8,16,24,29}`, `c_sh in {0, 8}`) with `gN`-mapped `nu_old = L^0(1X,2X,3X)` and `nu_anc = L^0(Pc_pairs)` in `old_label`.
  - Scored all 16 observables (`c/u, t/c, s/d, b/s, mu/e, tau/mu, b/t, tau/b, Vus, Vcb, Vub, |J_CKM|, s2_12, s2_23, s2_13, r21/31`) against PDG 2026 and `MZ_MEM`.

## 3. Failed Predictions Plainly First
- **Prediction 1 partially failed:** While `A2_Q18s_24` (`bg`, `lam38^(14,0,18)`) preserved `PMNS = 1.44x` identically (`s2 = (0.2885, 0.6862, 0.01933), r21/31 = 0.02099`) and hit `tau/mu = 23.44 (1.39x)`, `mu/e` only reached `76.27 (2.71x)` (missing `<= 2x`) and `b/s` collapsed to `3.008 (14.98x)` because the `5bar` anchor `dist_sqrt_max` misaligned with the `10`-plet ordering needed for `PMNS`. Conversely, `lam38^(22,12,0)` hit `mu/e = 304.6 (1.47x)` only by permuting `U_e` and blowing up `PMNS` to `19.10x` (`s2_23 = 0.0279, s2_13 = 0.308`).
- **Prediction 2 failed on `old_label` `ew6 <= 2x`:** With `5bar` anchored to `flat` or `dsqrt` and `L^0` anchored to `A1..A3`, `old_label` reached `ew6 = 6.56x` (not `<= 2x`), showing that `CRY-1780`'s `1.18x` required independent `5bar` `lambda_38` slopes rather than `5bar` fixed at `dsqrt`.

## 4. Results (STRUCTURE vs READING)
- **STRUCTURE (`tick_frame_label` Plain `5-2`):**
  1. `lep_strict` (`3x3`) is monomial (`1` entry per row/col), so `U_e` is a permutation matrix fixed solely by the mass ordering of the 3 `e^c` places; thus `lam38^(14,0,18)` on `A2_Q18s_24` preserves `U_PMNS` exactly while scaling `m_e : m_mu : m_tau`.
  2. Because `up` (`3x3`, `Q_u x u^c`) has zero diagonal in Plain `5-2`, steep `10`-plet scaling `(s_1 << s_2 << s_3)` yields singular values `(O(s_1^2), O(s_2 s_3), O(s_2 s_3))`, capping `t/c` at `4.232` (`U_tr` at `PMNS=1.44x`, `32.04x` miss) or `7.43–12.91` (`U_c0` at `23.50x`, `Vcb=0.9843` generation swap).
  3. **70-dps `std == bip_g8_tits`:** `rel_diff(nu) = 1.16e-67`, `rel_diff(up) = 3.94e-67`, `rel_diff(lep) = 2.19e-67`.
- **STRUCTURE (`old_label` Copy-4 seesaw + `gN`):**
  1. Under `gN` (`sims/run1937/results.json`), `L^0(1X,2X,3X,4X)` maps to `nu(1,2,3,4)` and the other 6 `L^0` pairs map to `Higgs_10_6`.
  2. Copy-4 Schur seesaw (`TH_3p1_E12`, `L4_k=8`, `A3_Ip13J_24`, `Schur10_eig0`, `dsqrt` on `5bar`, `lam38^(0,10,16,16)` with overall `c_sh=8` `10`-vs-`5bar` offset) removes the `t/c` zero-diagonal bottleneck and reaches **`max16 = 7.63x`** vs PDG (`7.81x` vs `MZ_MEM`):
     - Mass ratios (`ew6 = 6.56x, ew8 = 6.56x`): `c/u = 89.79 (6.56x)`, `t/c = 25.94 (5.23x)`, `s/d = 77.61 (3.93x)`, `b/s = 14.18 (3.18x)`, `mu/e = 35.24 (5.87x)`, `tau/mu = 42.8 (2.55x)`, `b/t = 0.04572 (1.89x)`, `tau/b = 0.5668 (1.34x)`.
     - CKM (`ckm = 7.63x`): `Vus = 0.02953 (7.63x)`, `Vcb = 0.2501 (5.97x)`, `Vub = 0.005558 (1.48x)`, `J_CKM = -2.119e-5 (1.49x)`.
     - PMNS (`nu_old`, `pmns = 4.41x`): `s2_12 = 0.1685 (1.82x)`, `s2_23 = 0.3027 (1.76x)`, `s2_13 = 0.09569 (4.41x)`, `r21/31 = 0.04862 (1.61x)`.
  3. **70-dps `std == bip_g8_tits`:** `rel_diff(nu) = 1.81e-63`, `rel_diff(up) = 4.07e-63`, `rel_diff(lep) = 1.40e-62`.
- **READING:** Anchoring `5bar + L^0` to the `run2019` PMNS winners and scaling `10` asymmetrically proves (a) Plain `5-2` `3x3` cannot get both `t/c` and `PMNS` without filling its `up` diagonal (e.g. via a 4th copy/seesaw), while (b) `old_label` Copy-4 seesaw gets all 16 observables within `7.63x` (no tuning beyond integer `lambda_38` exponents on `10`) and is limited by `Vus`/`c/u`/`s2_13` because `5bar` was frozen at `dsqrt`.

## 5. Slips, Limits & New Relative to Prior Records
- **Limits:** Tested 4 top `run2019` PMNS anchors (not all 6,498 neutral configs); only integer `lambda_38` up to 29 with step 2 on `10`-plet; `old_label` did not include `O = Q18` (`run2020`'s `2.93x` winner) because `Q18` was not a top `run2019` PMNS winner; not in Lean.
- **New relative to `CRY-1778`, `CRY-1780`, and `run2019`:** First simultaneous 16-observable (`9` charged fermion masses/ratios + `4` CKM + `4` PMNS/neutrino) test combining the `40x40` `L^0` neutrino-Higgs slot with asymmetric `10`-vs-`5bar` scaling across both `tick_frame_label` Plain `5-2` and `old_label` Copy-4 seesaw, proving the `t/c` zero-diagonal bottleneck in `3x3` Plain `5-2` and achieving `7.63x` joint across all 16 observables in `old_label`.

## 6. Next Computation
- Test `tick_frame_label` Plain `5-2` **extended to `4x4` with a `4th` copy / `X`-or-`P` seesaw** (or `E12` same-copy diagonal on `Q_u x u^c`) combined with `A2_Q18s_24` / `A1_K8inv_4X` so that `t/c` lifts off the zero-diagonal bottleneck while preserving `PMNS <= 1.5x`, OR test `old_label` `O = Q18` / `Q18_skew` with `lambda_38` slopes on `5bar` too inside the `40x40` neutral block (`nu_old` + `Higgs_10_6`).
