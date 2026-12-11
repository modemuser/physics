# Lab Notes: KindsOfPureNumbers (Batch 3, Item B5)

## Searched first
1. `.venv/bin/python scripts/registry.py find "pure numbers"` and `.venv/bin/python scripts/seen.py "pure numbers"`:
   - `registry.py` found 0 records with >= half of words; `seen.py` hit `MAP.md` (lines 40, 1131, 2000: physical constants section, `CRY-344`, `CRY-345`, etc.) and `sims/run1763/lab_notes.md` (line 55: turn = 1 tick, day = 30 ticks).
2. `.venv/bin/python scripts/registry.py find "kind ratio eigenvalue"` and `.venv/bin/python scripts/seen.py "kind ratio eigenvalue"`:
   - 0 hits in both.
3. Read input files and key records:
   - `notes/batch3/CensusOfExactPureNumbers.md` (A2 table with corrected KIND tags + hostile read omissions: `p_2(-1)=2131`, `3325/16`, `39744/2375`, `gamma_E10`, `gamma_E11`, `sqrt(3)*beta_12`).
   - `sims/batch3/CensusOfExactPureNumbers/results.json` (74 entries) and `recompute_all.py` (exact formulas).
   - `notes/batch3/CensusOfDimensionlessNumbers.md` and `sims/batch3/CensusOfDimensionlessNumbers/results.json` (35 measured dimensionless constants).
   - `registry/results/crystal.jsonl` records: `CRY-568`, `CRY-582`, `CRY-710`, `CRY-748`, `CRY-781`, `CRY-782`, `CRY-820`, `CRY-327`, `CRY-685`.

## Tested
1. Partition all A2 pure numbers (all 74 `results.json` entries plus the 6 items flagged in A2's hostile review) into:
   - **Already attached to an observable in A1/A2** (e.g., `(-1/3,-1/3,-1/3,1,0)` to `Q`; `3/8, 5/8, 5/3` to `sin^2 theta_W` / `m_W/m_Z`; `b_0=7, (41/10,-19/6,-7)` to SM 1-loop RG; `E/N=8/3` to PQ/strong CP; `m_H^2/m_W^2=4, m_H^2/m_Z^2=5/2` to `m_H/m_Z`; `Q=2/3, sqrt(2), p=1/2, 2/9, (2/3,1/3)` to Koide lepton reading; PPN `(1,1), 4, 6*pi, 3, 6, 3*sqrt(3), 1/4` to GR; `2*sqrt(2), 1/2` to QM bounds).
   - **Unattached pure numbers (no observable in A1/A2)**, grouped strictly by A2's corrected KIND tags.
2. Parse `exact` strings (never IEEE-754 `value` floats) via `fractions.Fraction` and `mpmath` (`mp.dps = 30` / `50`), recomputing `Zamolodchikov_8_ratios`, `lambda_10..13`, `rho`, `beta_10..13`, `sqrt(3)*beta_12`, `beta_inf`, `G_0`, `G`, `l_P`, `6/(3G_0-1)`, `1/pi`, `gamma_E10`, `gamma_E11`, and exact rationals `17388/5`, `3325/16`, `39744/2375`, `9/4`, `23/134`, `1/6`, `1/24`, `1/3`, `-5/16`, `1/2`.
3. Map A1's 35 measured constants (`'from memory, to be checked'`) to strict KINDs:
   - `ratio of eigenvalues` / `mass ratio`: 14 A1 mass ratios (`m_u/m_d`, `m_d/m_s`, `m_s/m_c`, `m_c/m_b`, `m_b/m_t`, `m_t/v_EW`, `m_e/m_p`, `m_mu/m_e`, `m_tau/m_e`, `m_W/m_Z`, `m_H/m_Z`, `m_nu/m_e`, `m_e/M_Pl`, `v_EW/M_Pl`), plus `m_tau/m_mu` (explicitly listed in A1 row 12) and `sqrt(Delta m^2_21/|Delta m^2_31|)` (square root of row 21 mass-squared ratio).
   - `count`: `N_gen = 3` (only discrete count in A1; `eta_B` is a cosmological density/number ratio, not a lattice/Gram basis count).
   - `dimensionless coupling` / `coupling ratio`: `alpha_EM(0)`, `alpha_EM(M_Z)`, `alpha_s`, `lambda_H`, `alpha_G` (and `sin^2 theta_W` for `coupling ratio`).
   - `angle`: CKM/PMNS mixing angles and `delta_CP^CKM`, `delta_CP^PMNS`, `theta_QCD`.
   - `growth rate per step`, `velocity tilt (|s|/t)`, `lattice speed`, `dispersion coefficient`, `inertia / acceleration ratio`, `Green-function / lattice constant`, `anisotropy coefficient`, `squared length / ratio of lengths`: **0** measured constants in A1.
4. Compute all pairwise relative distances `|x - y| / y` strictly within each KIND, count exact `k_kind` and total `k`, and compute the look-elsewhere chance probability of the best hit in each KIND.

## Predicted (written before computing)
- **Strict KIND overlap:** Only three KIND groups have both unattached A2 numbers and A1 measured constants:
  1. `ratio of eigenvalues` (`Zamolodchikov_8_ratios`, 8 values with 7 nontrivial > 1) vs A1 mass ratios (`16` entries counting `m_tau/m_mu` and `sqrt(dm21/dm31)`).
     - As-written (`>= 1` vs A1 values): best nontrivial match will be `Z_2 = 1.61803` vs `m_H/m_Z = 1.3736` (`~17.8%` off; trivial `Z_1 = 1` is `13.4%` from `m_W/m_Z = 0.8815`).
     - Orientation-matched (`>= 1` vs `max(r, 1/r)` of A1 mass ratios): `Z_6 = 3.21834` vs `m_b/m_c = 1/0.304 = 3.2895` will be `~2.16%` off (`~1.1 sigma` of A1's `0.304(6)` uncertainty), with `~35` effective in-range pairs `[1, 6]` giving look-elsewhere chance probability `p > 50%` (pure chance).
  2. `count` / `ratio of basis counts (Gram det)` vs `N_gen = 3`:
     - Integer `3` occurs trivially in `En_Cartan_det` (`det C(E_6) = 3`), `E8_hub_arm_orders` (`[2,3,5]`), `E8_SM_multiplets` (`3` gauge), `E9_ring_lengths` (`3`), `E9_marks` (`3`), none of which dynamically selects `N_gen = 3` (already tracked as `LEAD` via 3+1 split).
     - `17388/5` (`3477.6`), `3325/16` (`207.8125`), and `39744/2375` (`16.7343`) are `ratio of basis counts (Gram det)`, **NOT** `ratio of eigenvalues`, so they are NOT compared against `m_tau/m_e` or `m_mu/m_e`. Against `N_gen = 3` they are >450% off.
  3. `dimensionless coupling` (`6/(3G_0 - 1) = 1.88702`) and `coupling ratio` (`23/134 = 0.17164`, if included) vs A1 couplings:
     - `6/(3G_0 - 1)` is `> 1300%` away from `lambda_H = 0.129` and `alpha_s = 0.118` (`> 25000%` from `alpha_EM`). `23/134` is `-25.8%` from `sin^2 theta_W = 0.23122` and `+33%` from `lambda_H`.
- **All other KINDs** (`growth rate per step`, `velocity tilt (|s|/t)`, `dispersion coefficient`, `inertia / acceleration ratio`, `Green-function / lattice constant`, `anisotropy coefficient`, `squared length / ratio of lengths`, `angle` [0 unattached A2]): **0 pairs compared**, verdict `'no candidate'`.
- **Overall prediction:** Zero compelling non-accidental `LEAD`s emerge from strict within-kind matching (`Z_6` vs `m_b/m_c` at ~2.2% is at >50% chance level if orientation-inverted, and `'no candidate'` as-written).

## Results
- Script `sims/batch3/KindsOfPureNumbers/compare_by_kind.py` ran cleanly (`k = 203` as-written pairs + `128` orientation-matched mass-ratio pairs = `331` total pairs compared strictly within kind; `results.txt`, `results.json`).
- **Ratio of eigenvalues** (`Zamolodchikov_8_ratios` vs 16 A1 mass ratios, `k = 128`, `112` excluding trivial `Z_1=1`):
  - As-written: best nontrivial is `Z_2 = 1.618034` vs `m_H/m_Z = 1.3736` (`17.80%` off, `p_chance = 69.1%`).
  - Orientation-matched (`>= 1` vs `max(m, 1/m)`): best nontrivial is `Z_6 = 3.218340` vs `m_b/m_c = 1/0.304 = 3.289474` (`2.16%` off, `42` effective in-range `[1, 10]` pairs, `p_chance = 54.9%`). Pure chance -> `no candidate`.
- **Count & ratio of basis counts (Gram det)** (`58` distinct integer counts + `4` ratios `17388/5, 3325/16, 39744/2375, 9/4` vs `N_gen = 3`, `k = 62`):
  - Integer `3` appears trivially (`det C(E_6)=3`, `A_2` arm `3`, `3` gauge mults, ring length `3`, `p_chance = 66.7%`); `N_gen=3` is already tracked via 3+1 split.
  - Best basis-count ratio vs `3` is `9/4 = 2.25` (`25.0%` off). `17388/5` (`3477.6`), `3325/16` (`207.8125`), and `39744/2375` (`16.7343`) are Gram basis-count ratios (`ratio of basis counts`), NOT mass/eigenvalue ratios, so they are excluded from mass-ratio comparisons. Verdict: `no candidate`.
- **Dimensionless coupling & coupling ratio** (`6/(3G_0-1)` vs 6 A1 couplings, `k = 6`; `23/134` vs `sin^2 theta_W` + 6 couplings, `k = 7`):
  - Best coupling: `6/(3G_0-1) = 1.887023` vs `y_t = 0.992` (`90.22%` off; vs `lambda_H = 0.129` is `1362.8%`).
  - Best coupling ratio: `23/134 = 0.171642` vs `sin^2 theta_W = 0.23122` (`25.77%` off). Verdict: `no candidate`.
- **Zero-overlap KINDs** (`growth rate per step`, `velocity tilt (|s|/t)`, `lattice speed`, `dispersion coefficient`, `inertia / acceleration ratio`, `Green-function / lattice constant`, `anisotropy coefficient`, `squared length / share / ratio of lengths`, `angle (unattached)`, `correlation bound / uncertainty product`): `k = 0` pairs -> `no candidate`.

## Slips
- Initial run printed `1 A2 entries` for `angle (unattached)` because a descriptive placeholder string was placed in the list; fixed to empty list `[]` (`0 A2 entries`) and added `y_t` (`0.992`) and `correlation bound / uncertainty product` to complete the A2 partition.

## Limits
- Measured values in A1 are all `'from memory, to be checked'` with remembered uncertainties.
- `gamma_E10` and `gamma_E11` (`CRY-327`) were taken to 10 digits from `CRY-327` rather than re-running the 129-degree Poincaré rational generating function here (since A1 has 0 `growth rate per step` constants, `k = 0` pairs regardless).
- Orientation-matching for `Zamolodchikov_8_ratios` tests reciprocals `1/(m_c/m_b)` etc. because `Z_k >= 1` while A1 writes 11 of 16 mass ratios as lighter/heavier (`< 1`); reported both as-written and oriented counts explicitly.
