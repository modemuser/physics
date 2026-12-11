# Run 2063 Pre-Run Predictions

**Date:** 2026-12-06  
**Folder:** `sims/run2063/`  
**Status:** Written BEFORE writing or running `sims/run2063/run.py`.

## Searched First
1. `.venv/bin/python scripts/registry.py find Casimir representation Yukawa H25 H38 H18` -> 0 records; `.venv/bin/python scripts/seen.py Casimir representation Yukawa H25 H18` -> 0 lines.
2. `.venv/bin/python scripts/registry.py find Mercator rapidity colour W10 Fourier dc` -> 1 record (`CRY-1782`: Complex E38 boost fusion, HL-35 Mercator modem bridge, `tilde_g_8` invariance); `.venv/bin/python scripts/seen.py Mercator rapidity colour W10 Fourier` -> 0 lines.
3. Context: `notes/mass-identity-synthesis.md`, `sims/run2061/lab_notes.md`, `sims/run2061/out.txt`, `sims/run2057/run.py`, `src/python/physics/labels.py`, `src/python/physics/tick.py`, `sims/neu_lib.py`.

## Falsifiable Predictions
- **P1 (Part 2 — `W^{10}` singlet/triplet vs electroweak quantum numbers):** In `tick_frame_label`, `U` and `D` are both `(3, 3bar)` under `SU(3)_c` (`C_2 = 4/3`) and `L` and `nu` are both `(1, 1)` (`C_2 = 0`). Thus `SU(3)_c` Casimir `C_2` or `W^{10}` singlet/triplet decomposition alone CANNOT separate `U` from `D` or `L` from `nu`. Any `chi2 < 20` universal representation rule `H(a, b) = c38(a,b) H38 + c25(a,b) H25 + c18(a,b) H18` must depend on electroweak/hypercharge/tick quantum numbers (`T_3`, `Y`, `f = 6Y`, or `(E, Q)`).
- **P2 (Part 2 — Universal `H(a, b)` parameter count & `chi2 < 20`):** A 2-to-4 parameter universal rule in `(C_2, T_3, Y, f, E, Q)` will be tested against the 4 sector operators `(H_u, H_d, H_l, H_nu)`. Prediction: a 3-to-4 parameter universal representation rule that separates `(U, D, L, nu)` by `(C_2, T_3, Y)` or `(E, Q)` will achieve `chi2 < 20` (matching Tier 1), whereas 1-to-2 parameter rules (or pure `W^{10}` singlet+triplet `H^{(0)} + \gamma H^{brk}` without `T_3/Y`) will fail (`chi2 > 100`). We do not know in advance whether a clean 2-parameter rule exists without fitting 4 sector weights.
- **P3 (Part (b) — Colour-averaged `u_orb` rapidity boosts):** `L` has `phi_dc - phi_L = 0`, `W^{10}` Fourier `k=1,2` norms = `0`, and gluon-exchange `G_{col} = 0` identically (`s_L = (1,1,1)`). On `d^c`, colour-averaged `exp(c * (mean_c(phi_{dc}) - phi_L))` and unsigned `exp(c * |F_1(u_orb)|)` will FAIL to reproduce `s_{dc} = (c25, 1/B, B) = (0.5355, 0.0991, 10.091)` (`chi2 > 1000` even refitting `[M2, xiu, au, ad]`), because `mean_c(phi_{dc}) - phi_L` is negative on all 3 pairs `P_{cp}` while `ln(s_{dc}) = (-0.625, -2.312, +2.312)` requires a sign flip on `(2, 3)`.
- **P4 (Part (b) — Colour-resolved `c=0,1,2`, `G_{col}`, and non-diagonal `3x3` `Z_{dc}`):** `G_{col}` vanishes identically on `L` and is nonzero on `d^c`. We do NOT know whether non-$W^{10}$-averaged per-colour `u_orb` boosts (note `c=2` has `phi_{dc} - phi_L` signs `(-, -, +)`), `exp(\alpha G_{col})`, or non-diagonal `3x3` `Z_{dc}` from `W^{10}` `k=1,2` blocks can achieve `chi2 < 20` when refitting `[M2, xiu, au, ad]` (with `5p_A` rest fixed), or whether they still miss the `10.09` / `0.099` boost hierarchy.
- **P5 (Reflection orders & labels):** `standard` and `bipartite` Coxeter orders will give identical `W^{10}` Fourier `k=1,2` multisets and `L = 0` vs `d^c > 0` separation under `tilde_g_8` transport; `tick_frame_label` and `old_label` are explicitly carried and distinguished.
