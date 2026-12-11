# L4: The Third From The Triangle (Machine side, E8 only)

- **Searched first:** `run 1908` (`E3` section), `run 1909` (`Storeys` section).
- **Tested:** Decomposition of `W(E3)` (`12` elements, `A2 × A1`) into `3` cosets of `W(E2)` (both right cosets `W(E2) R₃^k` and left cosets `R₃^k W(E2)` where `R₃ = s₁ s₃` has order `3`), and rank of `W(E_n) ⋅ dayVec` for `n = 1..8`.
- **Predictions (before running):**
  1. Three frames of 4, each rank 3, together rank 4 (`164` distinct 12-tuples); `R₃` cycles the 3 cosets.
  2. In right cosets `W(E2) R₃^k`, `x + y = q c₂` (`q = ⟨α, α₂⟩`) is identical across all 3 frames because `R₃` fixes `α₂`.
  3. Rank of `W(E_n) ⋅ dayVec` is `n + 1` for `n = 1..6` (`2..7`) and caps at `8` for `n = 7, 8`.
- **Results:** All three held (`sizes: 2, 4, 12, 120, 960, 8640, 60480, 483840`, `ranks: 2, 3, 4, 5, 6, 7, 8, 8`). Note `W(E2)` is NOT normal in `W(E3)` (`s₃` does not normalize `{1, s₁, s₂, s₁s₂}`), so right cosets keep `q = ⟨α, α₂⟩` fixed across the 3 frames while left cosets conjugate `dayVec` by `R₃^k`.
- **Slips & limits:** Both left and right cosets give `164` distinct 12-tuples and rank `4`, and neither of the two non-identity cosets is singled out over the other without fixing a direction of `R₃`.
