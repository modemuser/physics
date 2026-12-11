# Lab Notes: B5 FrameBBridgeWithTheHubLessInverted

## Searched first
- `.venv/bin/python scripts/registry.py find hub-less inverted torus` (`CRY-1072`, `MAT-161`, `CRY-390`)
- `.venv/bin/python scripts/seen.py hub-less inverted nodes`
- `.venv/bin/python scripts/registry.py find "D_torus" "Y_H" conjugator`
- `.venv/bin/python scripts/seen.py "D_torus" conjugator hypercharge`
- Reused: `sims/batch11/TheConjugatorLiftsToTheAffineTits/run.py`, `sims/run1857/common.py`, `sims/run1826`, `Physics/Particles/HubLessConjugateToTick.lean`.
- Found: `CRY-1072` showed the step-1 torus difference `D_torus = (g^ w^ g^^-1) h^^-1` has exponent `mu = [1, 0, 1, 0, 0, 1, 0, 0]` (`+1` on 48 odd, `-1` on 64 odd), and inverting nodes `[3, 5, 6]` (indices inside `HUB_LESS_8`) gives exact equality `g^ w^ g^^-1 = h^_{inv[3,5,6]}` on all `248` states. Note also `lib_batch9.HUB_LESS_8 = [2, 3, 5, 1, 6, 7, 8]` (1-based `7` nodes).

## Tested
- Rebuild the hub-less turn with nodes `[3, 5, 6]` inverted in TWO explicit checks (checking both `0`-based node numbers `[3, 5, 6]` AND `1`-based simple roots `{3, 5, 6}` vs `HUB_LESS_8` position indices as in Batch 11's `[3, 5, 6]`):
  - Identify the exact `h^'` built from `NS[k-1]` vs `NS_inv[k-1]` that satisfies `(g^ w^ g^^-1) (h^')^{-1} == I_248` (`D_torus = I_248`, `0` difference on all `248`!).
  - Re-run the full Frame B table (`CRY-1054`) of parity, generations, chirality, colour, weak, and hypercharge `Y_{H'} - Y_old` using `h^'` in place of `h^` (`H'|_{Cartan}` vs `H`, conjugated `g_8 W g_8^{-1} = H'`, kind agreement of all `128` matter+mirror roots against `old` / `Frame A`, and exact `Y_{H'} - Y_old = (2/3) c_4 - c_5`).
- Report both Frame A (`W`) and Frame B (`H` and `H'`).

## Predictions (written BEFORE running)
- Inverting a simple Tits generator `n_k -> n_k^{-1}` changes ONLY torus signs `±1` on root vectors while preserving the Weyl action on Cartan (`H' = H` on `ℤ^8`!), so `g_8 W g_8^{-1} = H'`, `D_torus = 0`, all `128` matter+mirror roots retain the exact same CRY-1054 parity, generations, chirality, colour, weak, and `13 / 128` kind agreement, and `Y_{H'} - Y_old = (2/3) c_4 - c_5` is completely unchanged.

## Results
- **Predictions vs outcome**: All predictions confirmed (`H' == H` on `ℤ^8`, `g_8 W g_8^{-1} = H' = H`, `D_torus = I_248`, `13 / 128` literal `oldkind == k_H` match, `20 / 128` where `Y_{H'} == Y_{old}`). Note one script slip caught during the first run: `dY` in `sims/run1837/run.py`'s Bourbaki numbering equals `(2/3) r_4 - r_5` (`r_k` = simple-root coordinates `R[i][3], R[i][4]`, norm² `4/3`), NOT `[c_5..c_8]` (`[4..7]`), which uses `r_4` (index `3`)!
- `(1)` On Cartan (`ℤ^8`): `H' = h_hat'|_{Cartan} == H0_mat` exactly, and `g_8 W g_8^{-1} = H' = H` exact over `ℤ` (`wordG` length `40` from `HubLessConjugateToTick.lean`).
- `(2)` Tits lift & torus sign discrepancy: before inverting nodes `[3, 5, 6]` in `HUB_LESS_8 = [2, 3, 5, 1, 6, 7, 8]` (1-based generator labels `{3, 5, 6}`), `(g^ w^ g^^-1) h^^-1` differs from `I_248` on `128/240` roots (`CRY-1072`). After inverting `n_3, n_5, n_6 -> n_3^{-1}, n_5^{-1}, n_6^{-1}` (`h_hat'`), `D_torus == I_248` identically (`0` difference on all `248` basis vectors; `h_hat'` automorphism residual `0.00e+00`, `(h_hat')^30 == (-1)^{⟨·, α_2⟩}` with `0/240` mismatches).
- `(3)` Re-run Frame B `CRY-1054` bridge table using `h_hat'` (`H' = H`):
  - Parity `(-1)^{h'} = (-1)^{⟨·, α_2⟩}` on `240/240` roots.
  - `T3_{H'} == T3_old` on `240/240` roots.
  - Colour & weak: `g_8(C_A) = \{α_3, α_1\} = C_B` (weak `(1:126, 2:112, 3:2)` exact dim match; colour `(1,1):72, (8,8):6, (3,3b):81, (3b,3):81`), `g_8(γ) = -α_2 = [2,3,4,5,4,3,2,1]`.
  - Exact `oldkind == k_H` matches on `13 / 128` matter+mirror roots (`L` copies `1,2,3`: 6; `Lbar` copies `-1,-2,-3`: 6; `e^c` copy `4`: 1). Up-to-conjugation (`strip('bar')`) matches `65 / 128`. Exact `Y_{H'} == Y_old` holds on `20 / 128` matter+mirror roots (`ΔY = (2/3) r_4 - r_5`, `‖ΔY‖² = 4/3`).
- Saved to `sims/batch12/FrameBBridgeWithTheHubLessInverted/{results.json, out.txt}`.

## Slips and limits
- **Slip fixed**: Initial draft hardcoded `Y_old` instead of importing `LH.Yv`, and assumed `R[4..7]` instead of checking all 8 simple-root coordinates (`r_4, r_5`). Also patched `ln9.GAMMA0` (`[2,3,4,6,4,3,2,1]`, not `W`-closing!) to true `γ = ±[1,2,2,3,2,2,1,1]` (`W γ = -γ`), confirming `g_8(-[1,2,2,3,2,2,1,1]) = [0, -1, 0, 0, 0, 0, 0, 0] = -α_2`. Using `LH.Yv` and solving across all `R[:, 0..7]` gave exact `dY = (2/3) r_4 - r_5` (`‖ΔY‖² = 4/3`).
- **Two frames**: Frame A (`W`, `γ`, `C_A`, `Y_A`) and Frame B (`H' = H = g_8 W g_8^{-1}`, `-α_2`, `C_B`, `Y_{H'}`) are literally isomorphic at the full `248 × 248` Tits-lift level via `g^ w^ g^^-1 = h^'`; Frame B's *old* `SO(10) × SU(4)` hypercharge `Y_old` differs from `Y_{H'}` by `(2/3) r_4 - r_5` and swaps `3 ↔ 3b`. Neither frame is selected.