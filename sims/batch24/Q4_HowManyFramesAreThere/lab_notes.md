# Q4: How Many Frames Are There (Machine side, E8 only)

- **Searched first:** `registry.py find "ring of frames"`, `"closed triple"`; `seen.py "ring of frames"`, `"closed triple"`.
- **Tested:** Under `latchFrame` (`L2`), over all `240` roots:
  1. Distinct frames count (`91`, plus unordered opposite pairs `45` + `(0,0,0,0)`).
  2. Exact sublattice `Λ_frame ⊂ ℤ⁴` spanned by `{latchFrame α : α ∈ rl}` inside the hyperplane `H = {(f₀, f₁, f₂, f₃) ∈ ℤ⁴ : f₀ + f₂ = f₁ + f₃} ≅ ℤ³`, via Hermite Normal Form / Smith Normal Form and `ℤ`-linear basis of `3` root images.
  3. Exact parity/congruence characterization of which quadruples `(f₀, f₁, f₂, f₃) ∈ ℤ⁴` lie in `Λ_frame` vs which actually occur among the `240` roots.
- **Predictions (before running):**
  1. `91` distinct frames (`(0,0,0,0)` on `2` or `4` roots + `45` opposite pairs).
  2. Since `f₁ - f₀ = 2 p` and `f₃ - f₀ = 3 q`, if `(F, p, q) = (⟨α, dayVec⟩, ⟨α, α₀⟩, ⟨α, α₁⟩)` spans all of `ℤ³`, then `Λ_frame` has index `2 × 3 = 6` in `H ≅ ℤ³` (`f₁ ≡ f₀ mod 2`, `f₃ ≡ f₀ mod 3`, `f₀ + f₂ = f₁ + f₃`).
  3. Not every lattice point occurs on `rl`, because roots have Cartan norm² = `2`, bounding `(2/47) A² + (p² + q²)/2 ≤ 2` (`|F| ≤ 6`, `p, q ∈ {-2..2}` with `p² + q² ≤ 4`).
- **Results (verified):**
  - `distinct_frames_240 = 91`: `4` roots map to `(0,0,0,0)` and `45` opposite nonzero pairs (`multiplicity_hist = {1:30, 2:26, 3:8, 4:13, 5:10, 8:4}`).
  - `(F, p, q)` spans ALL of `ℤ³` (`fpq_index_in_Z3 = 1`, witnessed by roots `[0,0,0,0,1,0,0,0]`, `[0,0,1,0,0,0,0,0]`, `[0,1,0,1,0,0,0,0]`).
  - `Λ_frame` has exact index `6` inside `H = {(f₀, f₁, f₂, f₃) ∈ ℤ⁴ : f₀ + f₂ = f₁ + f₃}`, with HNF basis `[[6,0,-6,0], [3,1,-2,0], [4,0,-3,1]]` and congruence characterization `f₀ + f₂ = f₁ + f₃, f₁ ≡ f₀ (mod 2), f₃ ≡ f₀ (mod 3)`.
- **Slips & limits:** None after `int(...)` JSON fix (`F0 ∈ [-6, 6]`; `91` points in `rl` are a bounded subset of `Λ_frame`).
