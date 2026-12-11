# C1 Lab Notes

Script: `sims/batch29/C1/run.py` -> `sims/batch29/C1/out.txt` (exact integer arithmetic on `src/python/physics/`).
Registry searches run prior to C1..C5: `registry.py find triality D4 "Z sees" Petersen` (5 matches incl. CRY-061, CRY-294), `seen.py stabiliser "five chi"` (CRY-1675), `seen.py "generations" "bodies"`, and `rg` for CRY-664, CRY-852, CRY-853, CRY-1622, CRY-1684.

Prediction check:
- Prediction 1 (10 pairs, off-pair 3 = 30+60 tens and 15+30 five-bars = 90 matter roots; mover `i>j` orthogonal to 90/90 and pairing leftover states): **Held.** Of the 110 leftover matter roots (`20` tens + `20` bar-tens at `p`, `35` five-bars + `35` bar-five-bars), `i>j` pairs 100/110 (`40` tens + `60` cross five-bars), leaving strictly the 10 five-bars living on `p` itself (`d^c(p), L(p), dbar(p), Lbar(p)`) unpaired (`<r, i>j> = 0`).
- Prediction 2 (selectors):
  - Tick `W`: **Held.** Cycles `(1->2->3->4->X->1)`; selects no pair. `W^10` fixes all 5 places and all 10 pairs; selects no pair.
  - `P3_tl = gN^{-1} (s_7 s_8) gN`: **Held.** Acts on `χ` as `('2','3','1','4','X')`, fixing `{4, X}` and `L0[('4','X')]`. Raw `s_7 s_8` breaks the five `χ`.
  - `C4_tl` (all 6 order-4 elements of `W(A_3)` conjugated by `gN`): **Held.** Cycle `{1,2,3,4}` and fix only `X`, selecting no pair (`preserved_pairs=[]`); raw `C4` break `χ`.
  - Batch 16 `W7` and `W7^4`: **Partly failed prediction.** `W7` breaks `χ` as predicted (`χ_4 -> X, χ_X -> ubar`), selecting no pair; unexpectedly, `W7^4` is NOT merely a related order-3 map — `W7^4` is **matrix-equal** (`P3_tl == W7^4` True) to `gN^{-1} s_7 s_8 gN`, acting identically on all 240 roots and fixing `{4, X}`! Standard Bourbaki `E_7` Coxeter `s_1..s_7` and `E7_std^6` break `χ`.
