# F9: Turns About a χ (Machine side, E8 only)

- **Searched first:** `registry.py find "E7 order four"`; `seen.py "perpendicular"`; `TheStoreysClocksOnTheRing.lean` (`W7_8`); `sims/run1907/run.py`.
- **Tested:** Stabilizer `W(E7) = Stab_{W(E8)}(θ) = ⟨s₀..s₆⟩` (`θ = [2,3,4,6,5,4,3,2]`), its order-4 conjugacy classes (characteristic polynomials & cycle types on `240`), and specifically `g = W7_8^3` (from `Batch14.TheStoreysClocksOnTheRing`: `W7_8 = refl(θ₇) s₆ s₅ s₀ s₄ s₂ s₁ s₃` of order `12`):
  - Does `g` stabilize `θ` and have order `4`?
  - Action on `dayVec`: mutual inner products of `b, g b, g² b, g³ b` and lengths (`30`).
  - Does `g² = -1` on `b_⊥ = dayVec - (⟨dayVec, θ⟩/2) θ` (or even on all `θ^⊥`)?
  - Orders of `g^k W g⁻ᵏ` and rank/pattern of the 4 day sums over `240` roots.
- **Predictions (before running):**
  1. `θ` is perpendicular to `α₀..α₆` (`E7`) and `θ₇ = [2,2,3,4,3,2,1,0]`, so `W7_8 ∈ W(E7)` stabilizes `θ` and `g = W7_8^3` has order `4`.
  2. Unlike the regular order-4 class in `W(E7)` (eigenvalue `i` of multiplicity `2`, `4`-space where `g² = -1` on `θ^⊥`? Actually `dim(θ^⊥) = 7`, so `g² = -1` can hold on at most `6` dims unless `g` has `+1` on a `3`-dim subspace and `-1` on a `4`-dim subspace!), we check whether `g² b_⊥ = -b_⊥` (`-b_⊥` iff `g² b = 2A_θ θ - b`? Let's test!) and whether `W7_8^3` gives `(A+a, A+b, A-a, A-b)` or breaks it!
  3. All four towers `g^k W g⁻ᵏ` have order `30` (`W` conjugated by `g^k ∈ Aut(E8)`).
- **Results:**
  - P1 confirmed (`out.txt`): `W7_8` has order `12`, `W7_8^3` has order `4` and fixes `θ = [2,3,4,6,5,4,3,2]`.
  - P2 (explicit answer!): `g = W7_8^3` has eigenvalues `+1` (`×4`), `-1` (`×2`), `±i` (`×1` each). Its Gram matrix on `(b, g b, g² b, g³ b)` is `[[30,27,26,27],[27,30,27,26],[26,27,30,27],[27,26,27,30]]`. Crucially `g² ≠ -1` on `b_⊥` (`g2_eq_neg1_on_b_perp = False`) and it does NOT yield `(A+a, A+b, A-a, A-b)`: `q₀ + q₂ ≠ q₁ + q₃`, rank over `240` is `4` (`117` distinct quadruples).
  - P3 confirmed: all four towers `g^k W g⁻ᵏ` have order `30`.
  - Across `W(E7) = Stab(θ)`, sampling found `9` order-4 conjugacy classes (`0` of which have `g² = -1` on `b_⊥`; only `E7_class_7` with `mult(1,-1,i)=(4,0,2)` obeys `q₀ + q₂ = q₁ + q₃` via `4`-dim `+1`-eigenspace of `g²`, rank `3`, `171` distinct quadruples).
- **Slips & limits:** Order-4 conjugacy classes in `W(E7)` were found by random words + root products; exhaustive check of signed Carter types can be verified if needed. `W7_8^3` does NOT match the `(A+a, A+b, A-a, A-b)` square ansatz.
