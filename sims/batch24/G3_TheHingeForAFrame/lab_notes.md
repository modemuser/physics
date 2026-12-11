# G3: The Hinge For A Frame (Observer side, a reading)

- **Searched first:** `registry.py find "four null directions"`, `"hinge"`; `seen.py "four null"`, `"hinge"` (`CRY-1160`, `CRY-1194`, `CRY-1324`, `CRY-1368`, and `Physics/Counts/ThreeCoordinates.lean`).
- **Tested (all labelled as observer-side Hinge readings of `L2` Latch frames):**
  1. For each of the `240` roots χ across the 4 Latch settings `(W₀ = W, W₁ = s₀ W s₀, W₂ = s₀ s₁ W s₁ s₀, W₃ = s₁ W s₁)` with reading roots `(θ₀ = θ, θ₁ = s₀ θ, θ₂ = s₀ s₁ θ, θ₃ = s₁ θ)`: count in `30` ticks how many ticks are empty (`g = ⟨W_k^t χ, θ_k⟩ = 0`) vs bit-carrying (`g ≠ 0`). Notice `s₀ θ = θ` and `s₁ θ = θ` (`θ` is orthogonal to `α₀..α₆`!).
  2. Set `α_k = n_empty(k) / 30` and `ω_k = n_bit(k) / 30` (for roots where `0 < α_k, ω_k < 1`, i.e., both counts ≥ 1), and compute via Batch 20's `Hinge` definitions (`ThreeCoordinates.lean`):
     - `u_k = ω_k - α_k`
     - `θ_k = arcsin(u_k)`
     - `φ_k = (1/2) ln(ω_k / α_k)`
     - observer clock `N_k = α_k / ω_k`
  3. Also check how many of `240` roots have all four `(α_k, ω_k)` interior (`∈ (0, 1)`), whether the four heights `φ_k` differ across `k = 0..3`, and compare with the two alternative count pairs: `(A vs |x|+|y|)` and `(positive vs negative day-sum terms)`.
- **Predictions (before running):**
  1. In `L2` (`run1909` / `CRY-1465` seen earlier), the number of bit-carrying ticks in a day depends on the Latch setting for `240 - 76 = 164` roots (`76` constant across all 4 settings), because `s₀` and `s₁` permute roots across the `30` ticks when `p = ⟨χ, α₀⟩ ≠ 0` or `q = ⟨χ, α₁⟩ ≠ 0` (whenever `p = q = 0`, `s₀ χ = s₁ χ = χ`, wait `60` roots have `p = q = 0`, plus `16` others happen to preserve count!).
  2. Wait: for `f = ±6`, say `χ = ±[1,2,2,4,3,2,1,0]`? No, let's check if ANY root hits `α_k = 0` or `ω_k = 0` (`4` zero-frame roots? Wait: do any roots have `g = 0` on ALL 30 ticks? `F2` proved **NO** root has all 30 bits = 0! And what about `0` empty ticks (`ω_k = 1`)? Possible or not — `run.py` checks!).
  3. Where `(α_k, ω_k)` varies across `k = 0..3` (`≤ 164` roots), the four Hinge heights `φ₀, φ₁, φ₂, φ₃` and observer clocks `N₀, N₁, N₂, N₃` differ across the 4 days of a frame!
- **Results (verified):** (`sims/batch24/G3_TheHingeForAFrame/out.txt`):
  - `same_counts_all4 = 76`, `differing_heights_across_4 = 164` (`42` distinct 4-day bit-count patterns).
  - `boundary_roots = 4`: `4` roots hit `n_empty = 0, n_bit = 30` (`α_k = 0`) on two of their four days (`bits = [15, 15, 30, 30]` x2 and `[30, 30, 15, 15]` x2), leaving `Hinge` undefined (`φ → +∞, N = 0`) on those boundary days; `0` roots hit `n_bit = 0` (matching `F2`).
  - Exactly `7` distinct `(empty, bit)` levels occur across all `240 × 4 = 960` root-days: `(0,30)` boundary (`x8`), `(10,20)` `N=1/2` (`x24`), `(14,16)` `N=7/8` (`x240`), `(15,15)` `N=1` (`x208`), `(16,14)` `N=8/7` (`x240`), `(18,12)` `N=3/2` (`x200`), `(24,6)` `N=4` (`x40`).
- **Slips & limits:** Using `α = n_empty/30, ω = n_bit/30` per `Hinge` (`Batch20.ThreeCoordinates`); reversing `α ↔ ω` negates `u, θ, φ` and inverts `N ↦ 1/N`.
