# Run 2026 Predictions — 16-Observable P-Seesaw + Mercator Modem + PMNS Anchor Probe

## 1. Searched first (before designing or running)
- `.venv/bin/python scripts/registry.py find "P-seesaw PMNS 16-observable"`, `"old_label Q18 nu_old"`, `"seesaw PMNS"`, `"Mercator modem masses"`, `"five minus two"`.
- `.venv/bin/python scripts/seen.py` with the same queries.
- Inspected `SPINE-INDEX.md` (`HL-76` *A mass joins left to right*, `HL-77` *Three is five minus two*, `HL-78` *Higgs and neutrinos: one slot*, `HL-79` *The up type*, `HL-81` *Mixing between generations`), `CRY-1761`, `CRY-1778`, `CRY-1779`, `CRY-1780` (`run2020`), `CRY-1781` (`run2022`), `CRY-1782` (`run2023`), `CRY-1783` (`run2024`), and `sims/run2019/out.txt`.
- Labels used throughout: both `tick_frame_label` (Part A, Plain 5-2 on places `1,2,3,4,X`) and `old_label` (Part B, Copy-4 seesaw on generations `1,2,3,4` via `gN`), verified across standard and bipartite Coxeter orders (`std == bip_g8_tits`).

## 2. What is being tested
- **Part A (`tick_frame_label` Plain `5-2`)**: Anchor `5bar + L^0` onto `run2019`'s top neutral `40x40` PMNS winners (`K8inv P=4X`, `Q18_skew P=24`, `13_J13 P=34`, `I+13J13 P=24`), turn ON `run2022`'s `5x5 -> 3x3` `P`-seesaw on `up`, and combine `E38` Mercator orbit shares (`none`, `orbLR:psi2`, `orbLR:sech2`, `orbLR:N`) with integer `lambda_38` slopes on `10` (and `5bar`). Score all 16 observables simultaneously against PDG 2026 and `MZ_MEM`.
- **Part B (`old_label` Copy-4 seesaw + `nu_old`)**: Extend `run2024`'s `7.63x` 16-observable winner by testing `O in {Q18, Q18_skew, 13_J13, I_plus_13J13}` and unfreezing `5bar` to allow integer `lambda_38` slopes on BOTH `10` and `5bar` inside the `40x40` neutral block (`nu_old` + `Higgs_10_6`) as well as in the charged sectors.
- **Verification**: Check `70`-dps `mpmath` `std == bip_g8_tits` Lie-algebra Tits invariance on the top 1-3 winners (and check `bip_g8_roots_only` failure).

## 3. Closed quantitative predictions (written before `run.py`)
1. **P1 (Part A `5x5->3x3` `P`-seesaw breaks `t/c = 4.23` cap)**:
   - Turning ON the `5x5 -> 3x3` `P`-seesaw in Plain `5-2` will lift `run2024`'s `t/c = 4.23` cap (`32.04x` with PMNS <= 2x, `23.50x` unconstrained) down to a joint 16-observable worst miss in the range **`3.5x` to `8.0x`**.
   - On `K8inv P=4X`, `Q18_skew P=24`, and `I+13J13 P=24`, using monomial `Ls` (`3x3`) for `U_e` keeps their exact `run2019` PMNS scores (`1.42x`, `1.44x`, `1.51x`) unchanged even under `E38` Mercator orbit shares and `10`/`5bar` `lambda_38` slopes.
   - `13_J13 P=34` (the unique pair where `13_J13` has nonsingular `M_{P,P}` in all 3 colours) will achieve the best charged+CKM score in Part A, while `Q18_skew P=24` or `K8inv P=4X` will win the joint 16-observable score if `13_J13 P=34` has a weak PMNS anchor (`> 3x`).
   - Adding `E38` Mercator orbit shares (`orbLR:{psi2, sech2, N}`) will improve the best 16-observable Plain `5-2` factor by at least `10%` compared to `orb=none`.
   - Plain `5-2` will NOT reach `<= 2.0x` simultaneously on all 16 observables (residual mass-vs-CKM or `b/t`/`tau/b` bottleneck >= `3.5x`).
2. **P2 (Part B `old_label` Copy-4 seesaw + `5bar` unfrozen)**:
   - Unfreezing `5bar` integer `lambda_38` slopes and testing `O in {Q18, Q18_skew, 13_J13, I+13J13}` will improve `run2024`'s `7.63x` 16-observable winner down to **`2.5x` to `4.5x`**.
   - `Q18_skew` (or `Q18`) will beat `I+13J13` on the 16-observable score.
   - Because scaling `nu_old` rows inside the `40x40` neutral block shifts `r21/31` and PMNS angles, the best 16-observable winners will either use small/moderate `5bar` slopes on `nu_old` (`|b_i| <= 8`) or benefit from decoupling `40x40` `5bar` weights from charged `5bar` slopes.
3. **P3 (70-dps `std == bip_g8_tits` Tits invariance)**:
   - Top Hermitian winners (`K8inv`, `Q18_skew`, `13_J13`, `I+13J13`) will satisfy `std == bip_g8_tits` to relative difference `< 1e-45` at 70 dps, while `bip_g8_roots_only` breaks invariance (`> 1e-5`) and non-skew `Q18` (`Q18 * J_mat`) may break `std == bip_g8_tits` as in `run2019`.
