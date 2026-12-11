# L7: The Frame As One Step (Machine side, E8 only)

- **Searched first:** `run 1908`, `TickIsThreeClocks.lean` (`W^30 = 1`).
- **Tested:** The operator `U_frame = s₂ W³⁰ s₁ W³⁰ s₂ W³⁰ s₁ W³⁰` (four 30-tick days with latch flips between) and interleaved `s₂ W^k s₁ W^k s₂ W^k s₁ W^k` for `k | 30`.
- **Predictions (before running):**
  1. `U_frame = I₈` because `W³⁰ = I₈` and `s₁, s₂` are commuting involutions.
  2. Interleaved `k = 1` (`s₂ W s₁ W s₂ W s₁ W`) is nontrivial (not `I₈`).
- **Results:** Both held: `U_frame = I₈` (a closed loop whose only output is the four day sums); interleaved orders for `k ∈ {1, 2, 3, 5, 6, 10, 15, 30}` are `15, 12, 9, 2, 6, 2, 1, 1`.
- **Slips & limits:** None.
