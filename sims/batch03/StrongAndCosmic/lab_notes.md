# Lab Notes: B8 — StrongAndCosmic

## Searched first

Two distinct search queries were run in `scripts/registry.py find` and `scripts/seen.py`, followed by direct inspection of `registry/results/crystal.jsonl` and the Lean modules `Physics/Billiard/AtlasE8ToE12FormsAndThetaQCDNoGo.lean` and `Physics/Particles/StrongCP.lean`:

1. **Registry searches (`scripts/registry.py find`):**
   - `alpha_s strong coupling proton mass theta_QCD` -> surfaced `CRY-582` (15 constants list, conditional lattice `G`, missing lattice coupling `alpha_0`), `CRY-345`, `CRY-346`, `CRY-355`.
   - `cosmological constant Lambda baryon eta_B dark matter Omega_DM` -> surfaced `COS-126`, `CRY-356`, `CRY-506`, `CRY-357`.
   - `theta_QCD StrongCP Vafa-Witten Nelson-Barr` -> surfaced `CRY-355`, `CRY-435`, `CRY-521`.
   - `m_e m_p proton electron mass ratio QCD` -> surfaced `CRY-346`, `CRY-435`, `CRY-402`, `CRY-406`, `CRY-642`.
2. **Seen searches (`scripts/seen.py`):**
   - `alpha_s proton theta_QCD` -> `CRY-345`, `CRY-467`, `CRY-582`, `sims/run1602/lab_notes.md` (zero experimental comparisons).
   - `Lambda baryon dark matter Omega_DM` -> `CRY-357`, `Reached/BigBangHeatDeathCMBAndArrowOfTime.lean`, `notes/BRIDGES-A-TO-D-ROADMAP.md`, `notes/map-audit-2026-12-01-night.md`.
   - `CRY-521 CRY-436 CRY-583` -> `CRY-355`, `CRY-521`, `CRY-436`, `CRY-583`.
3. **Direct inspection of `registry/results/crystal.jsonl` and `Physics/Physics/`:**
   - Verified all 5 physical-constant summit records (`CRY-345`, `CRY-346`, `CRY-355`, `CRY-356`, `CRY-357`) are `open`, and the docked physics-law records (`CRY-134`, `CRY-135`, `CRY-138`, `CRY-155`, `CRY-157`) were demoted to `open` on 30 Nov 2026 with Lean proofs residing in quarantined `Physics/Targets/` (not bottom-up clean-crystal derivations).
   - Verified `CRY-436` (`Physics/Particles/WeinbergAngle.lean`, `StrongCP.lean`, `ThreeGenerations.lean`), `CRY-461` (`Physics/Particles/Z5Z6OrbifoldAndNelsonBarrCP.lean`), `CRY-467` (`Physics/SpaceTime/E11E12ShiftAndDynamicalOrbifoldLeptogenesis.lean`, `KKProtonStabilitySpin8PeriodicityAndBianchi.lean`), and `CRY-521` (`Physics/Billiard/AtlasE8ToE12FormsAndThetaQCDNoGo.lean` §B) are `proven` (`open_class: limit`) in clean-crystal Lean 4 with `shape, not a result` caveats and explicit put-in inventories (`CRY-437/438`, `CRY-462/463`, `CRY-468/469`, `CRY-522/523`).

## Tested

We write a read-only audit script `sims/batch3/StrongAndCosmic/audit.py` (using Python stdlib `json`, `fractions.Fraction`, `mpmath` at `mp.dps = 30`) to verify:
1. The exact status, open-class, and existence of all cited registry records (`CRY-345, 346, 355, 356, 357, 134, 135, 138, 152, 155, 156, 157, 229, 243, 245, 402, 406, 435, 436, 460, 461, 464, 467, 506, 521, 522, 523, 582, 583, 642`).
2. The exact closed-form numbers already recorded in those entries (no new physics calculations or parameter fits):
   - QCD 1-loop `b_0 = 11 - 4*N_gen/3 = 7` (`b0_qcd(3, 6) = 7`), Weinberg `B = (b_2 - b_3)/(b_1 - b_2) = 115/218`.
   - `U(1)_{v5}` PQ anomaly `A_3 = 6`, `A_EM = 16`, `E/N = 8/3`; `W(G_SM) x W(SU(5)')` group order `12 * 120 = 1440`.
   - `6 x 6` sphaleron `B/(B-L) = (8*N_g + 4*N_H)/(22*N_g + 13*N_H) = 28/79` at `(3,1)`, `8/23` at `(3,2)`, `20/59` at `(3,4)`.
   - Anarchy witness `J = 16/225`; hidden `SU(5)'` pure-gauge `b_0 = -55/3`.
   - `CRY-582` conditional lattice `G = 24/(pi^2*(3*G0 - 1))`, `l_P = sqrt(G)`, `G*(pi/2)^2`, and `CRY-582`/`CRY-583` guide numbers `2^202`, `202 * ln 2` e-folds, and `P_Lehmer` root in `(1.17628, 1.17629)`.
3. Exact Lean theorem names and line numbers in `Physics/Billiard/AtlasE8ToE12FormsAndThetaQCDNoGo.lean` and `Physics/Particles/StrongCP.lean`.

## Predicted (written before computing)

Before running `audit.py`, we predict:
1. All 5 summit records (`CRY-345, 346, 355, 356, 357`) and the 5 docked target records (`CRY-134, 135, 138, 155, 157`) have `status == "open"`.
2. None of the six constants (`alpha_s`, `m_e/m_p`, `theta_QCD`, `Lambda l_Pl^2`, `eta_B`, `Omega_DM/Omega_b`) has a derived numerical value in the registry.
3. Exact rational identities in the records evaluate to: `b_0 = 7`, `B = 115/218`, `E/N = 8/3`, `|W(G_SM) x W(SU(5)')| = 1440`, `B/(B-L) = 28/79` (SM), `J = 16/225`, `b_0(SU(5)') = -55/3`.
4. `CRY-582` formulas evaluate at 30 digits to `G0 = 1.3932039297...`, `G = 0.7647815...`, `l_P = 0.8745179...`, `G*(pi/2)^2 = 1.886972...`; `2^202` has `log10(2^202) = 60.808...` (`~ 6.428e60`) and `202 * ln 2 = 140.0157...` e-folds; `P_Lehmer(1.17628) < 0 < P_Lehmer(1.17629)`.
5. `AtlasE8ToE12FormsAndThetaQCDNoGo.lean` contains `discrete_vafa_witten_unique_theta_zero`, `wilson_dirac_det_pos`, `fcc12_parity_involution`, and `W_SU5p_no_Z6xZ7_nelson_barr_involution`, and `StrongCP.lean` contains `chevalley_involution_universal`, `real_mass_det_theta_zero`, `U1_v5_PQ_uniqueness`, and `StrongCP_RealChevalleyCP_And_UniqueU1v5_PecceiQuinn`.

## Results

`audit.py` ran cleanly (`results.txt`, exact `Fraction` + `mpmath` at `mp.dps = 30`):
1. **Statuses confirmed:** All 5 summit records (`CRY-345, 346, 355, 356, 357`) and all 5 docked target records (`CRY-134, 135, 138, 155, 157`) have `status = open` across `2,126` registry records.
2. **Exact rationals verified:** `b0_qcd(3, 6) = 7` (`b_3 = -7`), `B = 115/218`, `E/N = 8/3` (`16/6`), `|W(G_SM) x W(SU(5)')| = 12 * 120 = 1440`, `6 x 6` sphaleron `B/(B-L) = 28/79` (`8/23`, `20/59`), hidden `SU(5)'` pure-gauge `b_0 = -55/3`, anarchy witness `J = 16/225`.
3. **High-precision `CRY-582`/`CRY-583` values verified (`mp.dps = 30`):** `G0 = 1.393203929685677`, `G = 0.7647815421319947` axis-steps^2, `l_P = 0.8745178912589466` axis-steps (tick `= 1.14348718304712 t_P`), `G*(pi/2)^2 = 1.88702281852446`, `2^202 = 6.42775217704e+60` (`log10 = 60.80805912`, `140.0157305` e-folds), `P_Lehmer` root `1.176280818259918` in `(1.17628, 1.17629)`.
4. **Lean symbol locations verified:**
   - `AtlasE8ToE12FormsAndThetaQCDNoGo.lean`: `discVafaWittenZ` (5447), `discrete_vafa_witten_unique_theta_zero` (5489), `wilson_dirac_det_pos` (5617), `fcc12_parity_involution` (5801), `wA4_120` (117), `wGSM_12` (5840), `wZ7Grade` (121), `W_SU5p_no_Z6xZ7_nelson_barr_involution` (6057).
   - `StrongCP.lean`: `chevalley_involution_universal` (42), `real_mass_det_theta_zero` (110), `E8_PQ_higgs_triple_props` (153), `U1_v5_PQ_uniqueness` (178), `StrongCP_RealChevalleyCP_And_UniqueU1v5_PecceiQuinn` (241).

## Slips

- In the pre-run mental estimate for `G*(pi/2)^2 = 6/(3*G0 - 1)`, I wrote `1.886972...` in `## Predicted`; the 30-digit value is `1.88702281852446` (matching `CRY-582`'s `1.887`).
- No scans or new physics calculations were performed; `k = 6` constants audited (`0` free parameter fits).

## Limits

- This audit verifies only what is already proved/computed in the registry and the cited Lean files; it does not build Lean (`lake build` not run) and does not check `Physics/Targets/` proofs beyond confirming their quarantined `Targets/` paths and `open` registry status.
- Remembered experimental comparison numbers in `notes/batch3/StrongAndCosmic.md` are marked `'from memory, to be checked'` and were not used to tune anything.

