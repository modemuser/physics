# Batch 26 R1: One Table, Two Dictionaries (`sims/batch26/R1`)

Machine / Mixed sides: E8 Weyl conjugation (Machine side) and two root-labelling dictionaries Reading A vs Reading B (Mixed sides).

new: against `CRY-981` (`HubLessConjugateToTick`), `CRY-975` (`TwoFivesR`), `CRY-1509` (count classes in Reading A), and Batch 25 `P5` / `R3`: conjugating `C4` into the hub-less frame, mapping the tick's ring of five into Reading B, re-running `P5` and `R3` counts with the tick's own induced turn across all 256 orientations, and auditing `notes/core/CORE-PAPER.md` against both dictionaries.
reproduced: `CRY-981` (`g W g⁻¹ = H`, `g dayVec = ω₄`), `CRY-979`, `CRY-1509`, Batch 25 `P5` / `R3` counts in standard order.

## Searched first
- `.venv/bin/python scripts/registry.py find "Schwarzschild" "complement"` / `"ring of nine" "null links"` and `seen.py` (see session log).
- Read `HubLessConjugateToTick.lean`, `TwoFivesR.lean`, `TheOrderOfTheNine.lean`, `ReadingA.lean`, `src/python/physics/labels.py`, `src/python/physics/tick.py`, `notes/batch25-draft-notes.md`, `notes/core/CORE-PAPER.md`.

## Tested
1. Under the explicit 40-reflection Weyl element `gMat` (`HubLessConjugateToTick.wordG`) satisfying `gMat * W * gInvMat = H` and `gMat *ᵥ dayVec = ω₄`, compute:
   - What `C4 = s_θ s_8 s_7` (in Reading B) becomes in the `H`-frame (`gMat * C4 * gInvMat`) and conversely what `gInvMat * C4 * gMat` is;
   - What the tick's ring of five `d5` (`TwoFivesR.d5`) becomes under `gMat` (`gMat *ᵥ d5 i`, the `H`-ring in the hub-less frame, `CRY-981`);
   - What `T4_A` (`ReadingA`) becomes under `gMat` (`gMat * T4_A * gInvMat`).
2. Re-run `P5` / `R3` preservation counts and `CRY-1509`'s count classes across all 256 orientations of E9 using each orientation's OWN induced turn `inducedC3(ord)` and `b_ord`.
3. Audit which statements in `notes/core/CORE-PAPER.md` hold in both dictionaries, only in Reading A, or only in Reading B.

## Predictions (before running)
1. `C4_H := gMat * C4 * gInvMat` has order 4, fixes 40 roots, preserves `E8`, and is a Coxeter element of a conjugate `A3` (since `gMat ∈ W(E8)`). Because `gMat *ᵥ dayVec = ω₄`, the Gram of `C4_H^(-i) ω₄` is `(30, 24, 22, 24)` (`C4` acts on `dayVec` the same way `C4_H` acts on `ω₄`), whereas `T4_A` fixes `dayVec` (rank 1).
2. `gMat *ᵥ d5 i` (`i = 0..4`) forms a 5-cycle under `H`, orthogonal to `ω₄`, lying in the 4D `H^6`-moving subspace `Q5_30` (the long arm + `-θ` / `E_{-1}..E_3` ring of `CRY-981`).
3. Across all 256 orientations, the induced turn `inducedC3(ord)` with its own `b_ord` gives the same `46` roots with `F(ind * v) = F(v)` (40 fixed by `ind` + 6 with `ΔF = 0`?) — wait: let's predict `| {v : F_ord(ind_ord v) = F_ord(v)} | = 46` in all 256 orders, since `(ind_ord, b_ord)` is conjugate to `(C4, b_std)` up to sign! And `W_ord` counts `(E, Q)` classes `(2, 6, 60, 52, 60, 50, 10)` identically in all 256 orientations because all 256 `W_ord` are conjugate by diagram source flips.
4. `W` keeps Reading B's generation on 56 of 240 roots in standard order; across 256 orders this count may vary since `COPYLAB` is tied to Bourbaki `(6, 7, 8)`.

## Results, slips, limits
- **Conjugation (`gMat`):** `gMat * dayVec = ω₄ = (10, 15, 20, 30, 24, 18, 12, 6)` and `gMat * W * gInvMat = H` (reproduced `CRY-981`).
- **`C4` conjugated:** Both `gMat * C4 * gInvMat` (`C4_H`) and `gInvMat * C4 * gMat` have order `4` and fix `40` roots. `C4_H^(-i) ω₄` has Gram `(30, 24, 22, 24)`. `C4_H` is `s_(gMat*θ) s_(gMat*a₈) s_(gMat*a₇)` with `gMat*θ = (1,1,1,1,1,1,1,1)`, `gMat*a₇ = (0,-1,0,-1,-1,-1,0,0)`, `gMat*a₈ = (0,0,-1,-1,-1,-1,-1,0)`.
- **Ring of five in `H`-frame (`gMat * d5`):** `gMat * d5[0..4]` are `(0,0,0,0,-4,-3,-2,-1), (0,0,0,0,1,-3,-2,-1), (0,0,0,0,1,2,-2,-1), (0,0,0,0,1,2,3,-1), (0,0,0,0,1,2,3,4)` (five weights of the long arm `A₄` on nodes `5..8`, all orthogonal to `ω₄`, cycled by `H`), and `gMat * eTurn` are `a_6, a_5, -(a_5+a_6+a_7+a_8)`.
- **Standard-order overlap counts (`R3` / `P5`):** `C4` keeps `Y_A = -F/6` on `46/240` roots, `T3_A` on `84/240`, turning-5 label `tl` on `40/240`. `W` keeps Reading B generation on `56/240` roots, Reading B hypercharge on `72/240` roots.
- **256-order sweep with `inducedC3(ord)` and `b_ord`:**
  - `|{r : F_ord(ind_ord r) = F_ord(r)}| = 46` in **256 / 256** orders.
  - `CRY-1509` `(E, Q)` class counts are `(0,30):2, (10,20):6, (14,16):60, (15,15):52, (16,14):60, (18,12):50, (24,6):10` in **256 / 256** orders.
  - `W_ord` keeps Reading B generation on `56/240` and Reading B hypercharge on `72/240` in **256 / 256** orders (sharpening Prediction 4: they do not vary across the 256 orders!).
- **Slips / limits:** None in computation; `gMat` word-list ordering in Python (`foldl` left-to-right `M @ S[k+1]`) verified against `gMat * W * gInvMat = H`. Note that `ReadingA` (`Y = -F/6`) and `ReadingB` (`Y = c_5 - (5/6) c_4`, generations on `(c_6, c_7, c_8)`) are two dictionaries on one E8/E9 structure.
