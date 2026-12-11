# Batch 26 R2: The Arrangement Round the Square (`sims/batch26/R2`)

Machine side: E8 only (`W(E2) × W(D6)` centraliser of the latch, `W(A3)`, all `256` orders of E9).

new: against `CRY-1470` and Batch 25 `S4` (`WhichTurnOfFour`), `S6` (`TheOrderOfTheNine`): reproducing the second read's exhaustive centraliser scan (`92,160` elements) for consecutive steps on the 128 matter roots, and verifying what `rank 4` depends on across all 256 orders.
reproduced: Batch 25 `S4` (`18,240` order-4 elements in `C(latch)`, `6` in `W(A3)`), `CRY-1515` (same multiset `{F, F+1, F+2, F+3}` for all 6 turns in `W(A3)`).

## Searched first
- Read `notes/batch25-draft-notes.md` §1 (S4, S6, (2)), `Physics/Tick/WhichTurnOfFour.lean`, `Physics/Tick/TheOrderOfTheNine.lean`.

## Tested
1. Enumerate `W(D6)` (`23,040` signed permutations of 6 coordinates with even number of minus signs) embedded in E8 orthogonal to `{alpha_1, alpha_2}`, combined with `<s_1, s_2>` (`4` elements) = `92,160` elements of `C_{W(E8)}(<s_1, s_2>)`.
2. Count order-4 elements (`18,240`), those giving the multiset `{F, F+1, F+2, F+3}` on all 128 `isOddN6` roots, and those giving consecutive steps `(+1,+1,+1,-3)` or `(-1,-1,-1,+3)` on all 128 `isOddN6` roots.
3. Verify `ord4A3` multiset vs arrangement across all 240 roots, and verify the Gram matrix of `(inducedC3(ord), b_ord)` vs `(C4_std, b_ord)` across all 256 orders.

## Predictions (before running)
1. Out of `92,160` elements in `C_{W(E8)}(<s_1, s_2>)`, `18,240` have order 4; `6` give the multiset `{F, F+1, F+2, F+3}` on all 128 `isOddN6` roots; and **exactly `2`** (`C4`, `C4inv`) give consecutive steps `(+1,+1,+1,-3)` / `(-1,-1,-1,+3)` on all 128.
2. In `W(A3)`, all 6 order-4 elements give the exact same multiset `{F, F+1, F+2, F+3}` on all 128 `isOddN6` roots and same constant frame on all 40 fixed roots; the other 72 roots differ.

## Results, slips, limits
- **Orthonormal `D6` basis `e₁..e₆`:** Constructed in `ℚ^8` from the 6 simple roots of `D6` inside `perp60`; `2⟨b, eᵢ⟩ = (7, -5, -3, -1, 1, 3)`.
- **Centraliser scan (`92,160` elements of `<s₁, s₂> × W(D6)`):**
  - Order-4 elements: `18,240` (matches Prediction 1).
  - Give multiset `{F, F+1, F+2, F+3}` on all 128 `isOddN6` roots: `6` (matches Prediction 1).
  - Give consecutive steps `(+1,+1,+1,-3)` or `(-1,-1,-1,+3)` on all 128 `isOddN6` roots: **exactly `2`** (`('1', (1,2,3,0,4,5), [-1,1,1,-1,1,1])` and `('1', (3,0,1,2,4,5), [-1,-1,1,1,1,1])`, which are `C4` and `C4inv`, matching Prediction 1).
- **Slips / limits:** Exhaustive centraliser scan is in Python (`18,240` elements); Lean proves the exact characterization within `ord4A3` (`W(A3)`) and the 256-order Gram theorem (`(30,24,22,24)` for `(inducedC3(ord), b_ord)` in `256/256`, vs rank 3 in `64/256` for fixed `C4`).
