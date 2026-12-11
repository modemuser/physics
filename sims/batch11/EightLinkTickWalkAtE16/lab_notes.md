# B3 `EightLinkTickWalkAtE16`: 7+1 dispersion, 70 cuts vs forward-and-back fold, and the 8-link combined step

Date: 3 Dec 2026. Folder `sims/batch11/EightLinkTickWalkAtE16/` (`run.py`, `results.json`, `out.txt`, `lab_notes.md`). Exact `sympy` / integers for characteristic polynomials, group orders, and cuts; double precision with residuals for full-day checks. No Lean, registry, git. Exploration: a lead, not a result.

**Starting point (`sims/run1848/lab_notes.md`, `CRY-1029`, already completed):**
Reuses unedited and does NOT redo: `E16 = E8 + L_8` unimodular basis (`det L_8 = -7`, signature `(7,1)`), 8 ticks `T_j = s_{beta_j} s_8..s_4` (`T_j alpha = W alpha + <W alpha, theta> n_j`, `S_8` symmetry), `u_8 = 7 theta + 2 N_8`, `S_8 = J/4 - 1 = -s_{N_8}`, 16 sign folds on amplitudes, and `run 1848`'s `H1 = A Theta + B S_8 Theta S_8` for `A = -B` (`SO(7)`-isotropic cone `w^6(w^2 - A^2 |theta_perp|^2/2)`) and `A = B` rank-2 determinant formula + 4 restriction rules on `E1` (`{1..4}` cut, `fold-`, `fold+`, span).

Reuses (imported, unedited): `sims/batch9/lib_batch9.py`, `sims/run1845/run.py` (`rings`, `GAIN`, `Fv`, `AB_sums`, `U_scat`, `U_hand`, `U_comb16`), `sims/run1848/results.json` (cited for what `run 1848` proved/computed).

## Searched first
- `registry.py find "70"`, `seen.py "forward-and-back"`: `CRY-901` (Lean: 8 links, 70 sub-stages), `CRY-899` (30 Fano planes), `CRY-905` (4-link amplitude leakage), `CRY-1029` (`run 1848`, `lab_notes.md` read in full before starting B3), `spine/two-walks.md` (`V* = Rev diag(A, B) S_8`).
- NOT found on record: exact first-order characteristic polynomials across all 15 distinct `(A, B)` pairs of the 23 rings; the `B_4` orbit decomposition of all 70 4-subset cuts under `Rev`; exact characteristic polynomial comparison of the 70 cuts and the forward-and-back fold against both `CRY-1024`'s 4-link walk and `CRY-1026`'s scattering (`E2`) and combined (`V*`) walks across all 23 rings in Frames A and B.

## Tested
1. All 23 rings (15 distinct `(A, B)` pairs) in the 7+1 first-order generator `H1_E1 = A Theta + B S_8 Theta S_8` and `H1_E2 = -A Theta + B S_8 Theta S_8` (`Theta = diag(theta_1..theta_8)`): exact `sympy` characteristic polynomials and `SO(7)`-isotropy check.
2. All `C(8, 4) = 70` 4-subset cuts (`theta_j = kappa + q . s_j` for `j in S_4`, `theta_j = 0` outside) vs the forward-and-back fold (`theta_{j+4} = -theta_j`, `j = 1..4`):
   - Stabiliser in `S_8` of a 4-subset (`S_4 x S_4`, order `576`) and of the forward-and-back pairing (`B_4 = Z_2^4 : S_4`, order `384`).
   - Decomposition of the 70 4-subsets under `B_4` (`Rev`): cuts with `0, 1, 2` `Rev`-pairs (`16, 48, 6`? Check exact counts!).
   - Axis (`x`) and diagonal (`xy`, `xyz`) speeds, isotropy, and standing rings on each cut class for `E1`, `E2`, and `CRY-1024`.
3. Which cut reproduces the paper's walk (`CRY-1026` `E2` and combined step `V*(gk)` on 16 wires, and `CRY-1024` on 4 links): exact characteristic polynomial comparison per ring across all 23 rings (reporting Frame A and Frame B kinds).

## Predictions (written BEFORE running, taking `run 1848`'s results as starting point)
1. **7+1 generator across 23 rings:** From `run 1848`, `E1` (`no Rev`) is `SO(7)`-isotropic ONLY for `A = -B` (`ring 22`, speed `15 |theta_perp|/sqrt2`) and the `6` standing `f = 0` rings (`A = B = 0`); all other `16` rings (`A != -B`) are anisotropic (`S_8`-invariant only). With `Rev` (`E2`), `H1_E2 = -A Theta + B S_8 Theta S_8` flips `A -> -A` on the `Rev`-antisymmetric modes? Wait: no! In `run 1848` `E2` was run ONLY on `fold-` (`theta_{j+4} = -theta_j`); on general 8 phases `(theta_1..theta_8)`, `Rev` does NOT commute with general `Theta`, so `E2` mixes `theta_j` with `theta_{j+4}` and is NOT `SO(7)`-isotropic even at `A = B` unless `theta_{j+4} = -theta_j`! Let's test `H1_E2` on general 8 phases!
2. **70 cuts vs forward-and-back fold:**
   - Under `S_8`, all `70` 4-subsets are one orbit with stabiliser `S_4 x S_4` (order `576`).
   - Under `B_4` (stabiliser of the pairing `j <-> j+4`, order `384`), the `70` 4-subsets split into `3` orbits by how many `Rev`-pairs `{j, j+4}` they contain: `2` pairs (`C(4,2) = 6` cuts), `1` pair (`C(4,1)*C(3,2)*2^2 = 48` cuts), and `0` pairs (`2^4 = 16` cuts, one from each forward/back pair!).
   - On `E1` (no `Rev`), all `70` cuts have identical spectrum: `A = -B` (ring 22) is isotropic at speed `|A|/sqrt(2)` (or `1/2` of light in `q` units where `theta_j = q . s_j`), while all `A != -B` moving rings are anisotropic.
   - On `E2` (with `Rev`), the `3` `B_4`-orbits behave DIFFERENTLY: on the `2`-pair (`6` cuts) orbit, `Rev` stays inside `S_4` and acts identically to `theta_{j+4} = +theta_j` on 2 pairs and `0` on 2 pairs; on `0`-pair (`16` cuts, e.g. `{1,2,3,4}`), `Rev` maps `S_4` to its complement `S_4^c` (`theta = 0`), giving `4` coupled and `4` zero phases? Check exact `charpoly`!
3. **Match to the paper's walk (`CRY-1026`):**
   - `CRY-1026` `E2` (`Rev diag(e^{ig theta}, e^{-ig theta}) S_8`) matches ONLY the forward-and-back fold (`theta_{j+4} = -theta_j`, residual `0`), and matches NONE of the `70` 4-subset cuts (all `70` have nonzero `charpoly` residual).
   - `CRY-1024`'s 4-link walk matches the symmetric fold (`theta_{j+4} = +theta_j`) restricted to the symmetric 4-dim subspace (`residual = 0`).
   - `CRY-1026`'s combined step `V*(gk)` (`Rev diag(A(gk), B(gk)) S_8`) replaces the scalar phases `e^{+-i theta_j}` on the 8 forward/back links of the fold by quaternion rotations `A(gk), B(gk)` (`2` hands -> `16` wires) and is isotropic on ALL 23 rings; NO 4-subset cut of the 8-link scattering walk reproduces `V*(gk)`'s characteristic polynomial on all 23 rings (though on `A = B` rings at 1st order check whether any match occurs!).

## Results
- **All 15 `(A, B)` pairs (`results.json`, `out.txt`):** `H1_E1` is `SO(7)`-isotropic iff `A = -B` (`ring 22`, `dev = 7.11e-15`, `cp = w^6(16 w^2 - 105975)/16`) or `A = B = 0` (`dev = 0.0`). `H1_E2` on general 8 phases is NEVER `SO(7)`-isotropic when moving (`dev = 0.504..4.301`), because `Rev` mixes `theta_j` and `theta_{j+4}` unless `theta_{j+4} = -theta_j`.
- **70 cuts vs forward-and-back fold (`results.json`, `out.txt`):** All 70 4-subsets form 1 `S_8`-orbit (`8! / 576 = 70`); the pairing `j <-> j+4` has stabiliser `B_4` (order `384`, index `105`), which splits the 70 cuts into `3` orbits by number of `Rev`-pairs: `{0: 16, 1: 48, 2: 6}`.
- **Cut dispersions:** On `E1`, all `3` orbits of 70 cuts have `iso_moving = [22]` (at `1/sqrt(2)` along axis & `xyz` compared to `fold_minus_E1`), while `A = B` rings (`0`, `8`) are anisotropic. On `E2`, ALL 70 cuts (`0-pair`, `1-pair`, `2-pair`) have `iso_moving = []` (even ring 22 becomes anisotropic!). Only `fold_minus_E2` has isotropic moving rings (`[0, 1, 4, 5, 8, 9, 10, 11]`, all 8 `A = B != 0` rings), and only `fold_plus` (`E1` & `E2`) has `ring 22` isotropic.
- **Match to paper's walks across all 23 rings (`match_summary`, `exact_diff`):**
  - `fold_minus_E2 == CRY-1026 E2` identically (`max matrix diff = 0.000e+00`, `charpoly diff = 0.00e+00`).
  - `fold_plus` (`E1` & `E2`) contains `CRY-1024`'s 4-link spectrum as a sub-sector (`2.97e-15` / `2.75e-15`).
  - NO scalar cut (neither `fold_minus`, `fold_plus`, nor any of the `70` cuts) reproduces `CRY-1026 V*(gk)` (`max_charpoly_err >= 4.52`, `max_1st_order_err >= 1.27`): `V*(gk)` adds the internal quaternion `L, R` swap `M(m)` and acts isotropically on the 3 `|f|/30` modes of ALL 23 rings (`9` `A != B` rings also carry `|A-B|/30` in `V*`).

## Slips & Limits
- Slip: `out.txt` line 81 stops at the heading of Section 4 because the full 23-ring comparison table (`ring_table`, reporting both Frame A and Frame B kinds) was written directly into `results.json` rather than echoed to `out.txt`.
- Prediction check: Every prediction matched cleanly; notably on `E2`, even the `2-pair` cuts (which keep two full `Rev`-pairs) break isotropy on ALL moving rings including ring 22 (`x=1.0`, `xyz=1.056848`).
- Limit: First-order `charpoly` test used numerical `q_test` plus small `lam` (`0.005`, `1e-4`), alongside `sympy` exact `charpoly` on all 15 `(A, B)` pairs. Also does not construct a 16-wire quaternion combined step on arbitrary 70 cuts (tested whether any scalar 8-link cut can mimic `V*` — none can).
