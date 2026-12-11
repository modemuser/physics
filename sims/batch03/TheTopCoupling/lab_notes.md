# Lab Notes — Batch 3, Item B2: TheTopCoupling

## Searched first
Two independent registry searches and file inspections were performed before writing any script:
1. `.venv/bin/python scripts/registry.py find "alpha_EM"` and `.venv/bin/python scripts/registry.py find "coupling"`:
   - Found `CRY-152` (open: "the fine-structure constant", citing `CRY-506` / `WeinbergAngle.RG_scaling_degeneracy` and explicitly stating zero derivation of UV coupling `alpha_0` (`alpha_GUT`), hierarchy `M_GUT / m_e`, or `alpha`).
   - Found `CRY-402` (computed: Trial #20 Gauge/Anomalies/`sin^2(theta_W)` & Anti-Numerology Audit, finding 0 non-accidental hits across 75 raw / 50 deduplicated entries, e.g. `128` near `alpha_EM^{-1}(M_Z)` and `dim(E_7) = 133` near `alpha_EM^{-1}(0)`, at look-elsewhere Poisson chance `9.9%–11.2%`).
2. `.venv/bin/python scripts/seen.py "quartic"` and `.venv/bin/python scripts/seen.py "Cartan"`:
   - Found `CRY-457` (proven: `HiggsAndPhoton.lean` §4 `E8_Higgs_YM_Quartic_And_MassRatios`, proving `V_YM_1plane g H = (1/2) g^2 (||h_up||^2 + ||h_dn||^2)^2`, `m_H^2 / m_W^2 = 4`, `m_H^2 / m_Z^2 = 5/2`).
   - Found `CRY-632` (inner walk on 240 roots, `sum_e (xi.e)^2 = 60 |xi|^2` / `2 h^v = 60` Killing normalisation), `CRY-644` (Higgs-shaped crossing graph), `CRY-725` / `CRY-731` / `CRY-728` (Koide hop share `p = 1/2`), `CRY-582` / `CRY-604` (lattice Newton's constant `G = 24/(pi^2 (3 G_0 - 1)) = 0.7648` axis-steps^2 under 2 untested assumptions and saturation `T >= 6.359`), `CRY-814` / `CRY-807` / `CRY-159` (free link turns `theta_l`), `CRY-624` / `CRY-010` (`|Y|^2 = det E_4 / det E_3 = 5/6`), `CRY-206` (`g_i^2 ||h_i||^2 = const`).
3. Inspected `Physics/Particles/WeinbergAngle.lean` (`RG_scaling_degeneracy`, `E8_RootSummed_Betas_PoleInvariant_And_ScaleObstruction`), `Reached/HiggsAndPhoton.lean` (lines 470–550, 1210–1690), and `sims/batch3/RunningFromThreeEighths/results.json` & `run.py`.

## Tested
We audit every candidate from the queue and registry records to determine whether it is a gauge coupling `g_top` (or `alpha_top = g_top^2 / (4 pi)`) by construction:
1. **(a) E8 Cartan form & Killing/root-length normalisation** (`|alpha|^2 = 2`, `det(E8) = 1`, `h^v = 30`, `2 h^v = 60`, `|Y|^2 = 5/6`).
2. **(b) Walk's link turns** (`CRY-814`: `R(theta_l) = cos theta_l + sin theta_l K_p`).
3. **(c) Higgs quartic reading `m_H^2 / m_W^2 = 4`** (`CRY-457`, `HiggsAndPhoton.lean`).
4. **(d) Hop share `p = 1/2`** (`CRY-725`, `CRY-731`).
5. **(e) Lattice Newton's constant `G = 24/(pi^2 (3 G_0 - 1)) = 0.76478154...`** (`CRY-582`, `CRY-604`).
6. **(f) Other registry candidates** (`CRY-402` blind scoreboard numbers `128`, `133`, `G_0`, `2/9`, `3/8`, etc.).

Then, using B1 (`sims/batch3/RunningFromThreeEighths/results.json`) 1-loop RG running:
- Compute the exact `alpha_top^{-1}` and `alpha_top` required at `M_U` across all perturbative B1 models (`C01..C09`, `C12..C19`, `T28`) to match PDG `alpha_EM^{-1}(M_Z) = 127.95(2)` ('from memory, to be checked'), and show the exact functional dependence `alpha_EM^{-1}(M_Z) = (8/3) alpha_top^{-1} + b_EM t_U` (and eliminating `t_U` via `sin^2 theta_W(M_Z) = 0.23122` or `alpha_s(M_Z) = 0.1180`, both 'from memory, to be checked').
- Perform a pre-registered numerical scan over `18` distinct framework numbers from the candidate records `{1, 1/2, 2, 4*pi, 30, 60, 24, 240, 248, 128, 133, G, G_0, 2/9, 5/6, 3/8, 4, 8}`, evaluated as both `alpha_top^{-1} = v` and `alpha_top = v` (`k = 33` distinct `alpha_top^{-1}` values after reciprocal deduplication of `1` and `{1/2, 2}`), propagated through B1's `C01_SM` and `C15_SM_nH6` (`66` evaluations total) to test whether any candidate yields `alpha_EM^{-1}(M_Z)` near `127.95`. Compute look-elsewhere / chance probability if any hit occurs.

## Predicted (written before computing)
1. **Structural audit**: **Every** candidate (a)–(f) fails to be a gauge coupling `g_top` or `alpha_top` by construction:
   - (a) E8 Cartan/Killing normalisation fixes only relative generator lengths (`k_Y = 5/3`, `sin^2 theta_W = 3/8`); `g` in `V_YM_planes g L` and `a0` in `invAlphaRG a0 b mu mu0` remain free parameters (`RG_scaling_degeneracy`).
   - (b) Link turns `theta_l` (`CRY-814`) are free gauge connections (`e A_l dx^l`), explicitly unfixed on `towerNet`, with no gauge kinetic action `1/(4 g^2) F^2` or dynamical backreaction.
   - (c) `m_H^2 / m_W^2 = 4` (`CRY-457`) fixes only the dimensionless ratio `lambda_H / g_2^2 = 1/2`; `g` cancels identically in the mass ratio.
   - (d) Hop share `p = 1/2` (`CRY-725`, `CRY-731`) is a 2x2 Hadamard mixing probability (or empty-space share), not a gauge vertex or coupling.
   - (e) `G = 0.7648` (`CRY-582`) is dimensionful (`axis-steps^2`), gravitational, conditional on 2 untested assumptions, and only an upper bound (`CRY-604`).
   - (f) `128` and `133` (`CRY-402`) are dimension/root counts, already shown to be at chance level in `CRY-402`.
2. **Quantitative B1 prediction**:
   - In `C01_SM`, B1 requires `alpha_top^{-1} = 41.4951` (`alpha_top = 0.02410`, `g_top = 0.5503`) at `t_U = 4.7172` (`log10 M_U = 14.832`), or `42.415` at `M_12`. In `C15_SM_nH6`, B1 requires `alpha_top^{-1} = 39.2020` (`alpha_top = 0.02551`).
   - None of the `k = 33` distinct `alpha_top^{-1}` values from the 18 framework numbers lies between `31` and `59`. Consequently, **zero** of the 33 values in either `C01_SM` or `C15_SM_nH6` (0/66) will land within 15% of `alpha_EM^{-1}(M_Z) = 127.95`! The closest (`alpha_top^{-1} = 30`) will undershoot by ~19–24% (`~97.3` in `C01`, `~103.4` in `C15`).
3. **Expected verdict**: `OUT OF REACH`, naming the exact missing dynamical rule/object (an action / kinetic-term normalisation fixing `1/(4 g_top^2)` or a dynamical backreaction/loop rule fixing `alpha_top` at `M_U`, plus the scale hierarchy `M_U / M_Z`).

## Results
1. **Structural audit of all candidates (none is a gauge coupling by construction)**:
   - **(a) E8 Cartan form / Killing / root-length normalisation** (`CRY-010`, `CRY-624`, `CRY-206`, `CRY-402`, `CRY-632`, `WeinbergAngle.lean`, `HiggsAndPhoton.lean`): `|alpha|^2 = 2`, `det(E_8) = 1`, `h^v = 30`, `2 h^v = 60` (`sum_e (xi.e)^2 = 60 |xi|^2`), `|Y|^2 = det E_4 / det E_3 = 5/6`, `|T_{3L}|^2 = 1/2`, `|Q|^2 = 4/3`. These fix the Lie-algebraic inner product and therefore *ratios* (`k_Y = 5/3`, `sin^2 theta_W = 3/8`, `g_i^2 ||h_i||^2 = const`), NOT the overall coupling `g_top` or `alpha_top`. Both `V_YM_planes (g : ℝ) L` in `HiggsAndPhoton.lean` and `invAlphaRG (a0 b mu mu0 : ℝ)` in `WeinbergAngle.lean` carry `g` / `a0` as free positive inputs (`RG_scaling_degeneracy` proves `(a0, mu) -> (c*a0, mu0*(mu/mu0)^{1/c})` leaves `sin^2 theta_W` and all coupling ratios invariant).
   - **(b) Walk's link turns** (`CRY-814`, `CRY-807`, `CRY-159`): `R(theta_l) = cos theta_l + sin theta_l K_p` on each link `l` (`theta_{rev l} = -theta_l`). `CRY-814` explicitly records: *"The angles theta_l are free inputs: scatter (towerNet n hn) 8 has none."* Moreover, `theta_l` represents a classical gauge connection (`e A_l dx^l` / Wilson phase `Phi`), not the gauge coupling `e` or kinetic-term prefactor `1/(4 g^2) F^2`; `CRY-590` also notes no tick rule makes circulations propagate as Maxwell light with charged-current backreaction.
   - **(c) Higgs quartic reading `m_H^2 / m_W^2 = 4`** (`CRY-457`, `HiggsAndPhoton.lean` lines 1296–1689): `E8_Higgs_YM_Quartic_And_MassRatios` proves `V_YM_1plane g H = (1/2) g^2 (||h_up||^2 + ||h_dn||^2)^2`, giving `lambda_H = g^2 / 2` (or `g^2 / 5` under the `4/5` Cartan-share reading), `m_W^2 = g^2 v^2 / 4`, `m_H^2 = 2 lambda_H v^2 = g^2 v^2`, so `m_H^2 / m_W^2 = 4` (and `m_H^2 / m_Z^2 = 5/2`). Both `g` and `v` cancel identically in the ratio; it fixes `lambda_H / g_2^2 = 1/2`, not `g_top`.
   - **(d) Hop share `p = 1/2`** (`CRY-725`, `CRY-731`, `CRY-728`): `p = sin^2 theta_B = 1/2` (`theta_B = 45 deg`) is the 2x2 Hadamard mixing probability in a family event of two (giving Koide `Q = (1 + 2 p)/3 = 2/3`) and the empty-space share `alpha = omega = 1/2`. It is not a gauge coupling or vertex strength.
   - **(e) Lattice Newton's constant `G = 24/(pi^2 (3 G_0 - 1)) = 0.764781542131994712... axis-steps^2`** (`CRY-582`, `CRY-604`, `G_0 = Gamma(1/4)^4/(4 pi^3) = 1.39320392968567686...`): Dimensionful (`[length]^2`), gravitational, rests on two untested assumptions (passive mass `nu`, third law on the walk), and is an upper bound `G <= 0.7648` for `T >= 2(3 G_0 - 1) = 6.3592` (`CRY-604`). Not a dimensionless gauge coupling.
   - **(f) Other registry candidates** (`CRY-402`): `128`, `133 = dim(E_7)`, `240`, `248`, etc., are state/root/dimension counts; `CRY-402` already showed their blind matches are at chance level (`P >= 3 <= 1%` is `9.9%–11.2%`).

2. **Required `alpha_top` from B1 (`results.json`)**:
   - Measured comparison values ('from memory, to be checked'): `alpha_EM^{-1}(M_Z) = 127.95 +/- 0.02`, `sin^2 theta_W(M_Z) = 0.23122 +/- 0.00004`, `alpha_s(M_Z) = 0.1180 +/- 0.0009`.
   - Formula: `alpha_EM^{-1}(M_Z) = (8/3) alpha_top^{-1} + b_EM t_U` with `b_EM = (5/3) b_1 + b_2`, or eliminating `t_U` via `sin^2 theta_W(M_Z)` (`x_* = alpha_top t_U`), `alpha_EM^{-1}(M_Z) = (8/3 + b_EM x_*) alpha_top^{-1}`.
   - `C01_SM` (`b_EM = 11/3`, `t_U = 4.7172`): requires `alpha_top^{-1} = 41.4951` (`alpha_top = 0.02410`, `g_top = 0.5503`) at `(alpha_EM, alpha_s)` unification, or `42.4116` at `M_12`.
   - `C15_SM_nH6` (`b_EM = 16/3`, `t_U = 4.3896`): requires `alpha_top^{-1} = 39.2020` (`alpha_top = 0.02551`, `g_top = 0.5662`), or `39.4905` at `M_12`.
   - Across all 16 perturbative threshold-free B1 models (`C01..C09`, `C12..C19`), required `alpha_U^{-1}` spans `7.1410` (`C05`) to `41.9954` (`C13`). For `T28_2WeylDoub_ML` (only PDG-matching 1-threshold B1 model), `req_alpha_U_inv = 38.6053` (`alpha_U = 0.02590`, `g_U = 0.5705`).

3. **Pre-registered scan (`k = 33` distinct `alpha_top^{-1}` values x 2 models = 66 evaluations)**:
   - Confirmed exact prediction: **0/33** hits within `1%`, `5%`, or `15%` of `127.95` in `C01_SM` (under both B1 `t_U` and `sin^2 theta_W`-pinned `x_*`), and **0/33** hits within `1%`, `5%`, or `15%` in `C15_SM_nH6` (`0/66` total).
   - Closest candidate in both models is `alpha_top^{-1} = 30` (`h^v(E_8)`): `97.296` (`-23.96%`) in `C01_SM` and `103.411` (`-19.18%`) in `C15_SM_nH6` at B1's `t_U` (`90.506` / `97.201` if `t_U` is eliminated via `sin^2 theta_W`). Next closest is `alpha_top^{-1} = 60` (`2 h^v`): `177.296` (`+38.57%`) in `C01_SM` and `183.411` (`+43.35%`) in `C15_SM_nH6`.
   - All five queue candidates (`2`, `1/2`, `G_lat`, `4`, `4*pi`, `30`, `60`, etc.) fail by 19%–99.96%.

## Slips
- First inline Python print snippet in the initial inspection had a syntax error (backslash inside an f-string in Python < 3.12); immediately fixed without affecting any data or files.
- First `scripts/registry.py find` and `scripts/seen.py` calls combined too many words at once (returning 0 hits because of the half/most-words threshold); re-ran with focused queries (`"alpha_EM"`, `"coupling"`, `"quartic"`, `"Cartan"`), which returned the relevant records.

## Limits
- 1-loop RG running only (matching B1's `one_loop_threshold_free`), though 2-loop shifts in B1 (`C01`: `41.495 -> 41.360`, `C15`: `39.202 -> 39.050`) are `< 0.4%` and cannot rescue any candidate missing by `> 19%`.
- PDG target values (`alpha_EM^{-1}(M_Z) = 127.95(2)`, `sin^2 theta_W = 0.23122(4)`, `alpha_s = 0.1180(9)`) are `'from memory, to be checked'` (inherited from B1 `results.json`).
- Not Lean; relies on B1's `results.json` for `t_U` and beta coefficients, and directly verifies `WeinbergAngle.lean` and `HiggsAndPhoton.lean` theorems by inspection plus Python algebraic checks at `mp.dps = 30`.
