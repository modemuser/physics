# L5: the framework Hundred And Twenty (Machine side, E8 only)

- **Searched first:** `CRY-246`, `CRY-256`, `CRY-259`, `run 1906`, `run 1908`.
- **Tested:** Three candidates for `120`: (i) `4 × 30` from `L2`; (ii) `|W(E4)| = 120` (Hamiltonian cycle changing by one simple reflection each step; distinct conjugated towers `g W g⁻¹`); (iii) squared marks of affine E8 `(1, 2, 3, 4, 6, 5, 4, 3, 2)` and sum of squared bits.
- **Predictions (before running):**
  1. Hamiltonian cycle of length `120` changing by one simple reflection of `E4` (`nodes 1,3,4,2`) exists via Steinhaus–Johnson–Trotter.
  2. All `120` conjugated towers `g W g⁻¹` (`g ∈ W(E4)`) are distinct (`120` distinct `g dayVec`).
  3. Squared marks sum to `120`, and `∑_{α ∈ 240} g(α)² = 120`, while 4-day `∑ g²` for a single root varies (`24..90`) and is not `120`.
- **Results:** All three held (`120` distinct towers, `120` distinct `g dayVec`, explicit 120-step Hamiltonian cycle verified returning to `I₈`; 4-day `∑ g²` per root ranges from `24` to `90`).
- **Slips & limits:** `W(E4)`'s Hamiltonian cycle depends on choosing a cyclic path on the Cayley graph (SJT uses one ordering); the three occurrences of `120` are three distinct algebraic quantities sharing the number `120`.
