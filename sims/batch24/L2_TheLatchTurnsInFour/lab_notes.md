# L2: The Latch Turns in Four (Machine side, E8 only)

- **Searched first:** `run 1908` (`CRY-1435`), `TickIsThreeClocks.lean` (`W`, `b`, `theta`), `TheHalfInTheTick.lean` (`g`, `gFast`).
- **Tested:** Latch group `W(E2) = {1, s₁, s₁s₂, s₂}` (cycle of one flip at a time), conjugated towers `g W g⁻¹`, fixed vectors `g dayVec` (where `dayVec = -TickIsThreeClocks.b = (3,6,8,15,10,6,3,1)`), frame formula `(F, F - p c₁, F - p c₁ - q c₂, F - q c₂) = (A+x, A+y, A-x, A-y)`, rank `3`, `60` perpendicular roots, and all `256` acyclic orientations of the affine E8 tree.
- **Predictions (before running):**
  1. `c₁ = -2, c₂ = -3`; Gram matrix of `(b, s₁ b, s₁ s₂ b, s₂ b)` has rows `(30, 26, 17, 21)`, squared length `30` each (`120` total).
  2. Over the 240 roots: rank `3`, `91` distinct `(A, x, y)`, `60` perpendicular roots with `x = y = 0`.
  3. All 256 reflection orientations give order `30`, `⟨b, b⟩ = 30`, rank `3`, `60` equal-four roots, with `(c₁, c₂) ∈ {(±2, ±3)}` (`64` each).
- **Results:** All three predictions held identically across all 240 roots and all 256 orientations.
- **Slips & limits:** Note sign convention: `TickIsThreeClocks.b = (-3,-6,-8,-15,-10,-6,-3,-1)` is `-dayVec`, so forward day sums `∑_{t=1}^{30} ⟨W^t α, θ⟩` equal `⟨α, dayVec⟩` with `dayVec = -b`. Lean verification in `TheLatchTurnsInFour.lean`.
