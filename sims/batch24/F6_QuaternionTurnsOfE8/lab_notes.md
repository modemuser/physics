# F6: Quaternion Turns of E8 (Machine side, E8 only)

- **Searched first:** `registry.py find "quaternion"`, `"E7 order four"`; `seen.py "quaternion"`, `"perpendicular"`, `"triple"`.
- **Tested:** Explicit `8×8` integer matrices `I, J, K` in Bourbaki simple-root coordinates induced by left quaternion multiplication `(L_i, L_i)`, `(L_j, L_j)`, `(L_k, L_k)` on `E8 ⊂ ℝ⁸ = ℍ ⊕ ℍ`.
- **Predictions (before running):**
  1. `I, J, K` are exact integer matrices preserving `C_E8` (`Mᵀ C M = C`) and mapping the `240` roots bijectively to themselves.
  2. `I² = J² = K² = -I₈`, `I J = K`, and for all `240` roots `χ`, the quadruple `(χ, I χ, J χ, K χ)` is mutually perpendicular, partitioning the `240` roots into `30` unordered octets `{±χ, ±I χ, ±J χ, ±K χ}`.
  3. `dayVec, I dayVec, J dayVec, K dayVec` are mutually perpendicular of squared length `30` each (sum `120`), and for every `χ`, the four day sums `(f(χ), f(I χ), f(J χ), f(K χ))` equal `(⟨χ, dayVec⟩, -⟨χ, I dayVec⟩, -⟨χ, J dayVec⟩, -⟨χ, K dayVec⟩)`.
- **Results:** All three predictions held identically (`out.txt`: `30` octets, diagonal `G4 = diag(30, 30, 30, 30)`, sum `120`, exact integer matrices `I, J, K` saved in `results.json`).
- **Slips & limits:** Note sign `f(I χ) = -⟨χ, I b⟩` because `Iᵀ = -I` (`I` is skew-symmetric for `C_E8`). `W` is checked against `I, J, K` in `F7`.
