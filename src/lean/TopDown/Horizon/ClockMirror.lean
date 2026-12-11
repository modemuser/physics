import TopDown.Horizon.PlaceShows
import TopDown.Body.MassAngleKnot

/-!
# A place whose clock goes to nothing, seen from outside (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-140
**Shows:**
- `line_place_through`, `line_place_back`: on a line (`q = 2` links a place) a place with turn `a` lets through the share `cos² a` and sends back `sin² a`.
- `band_top`, `band_top_reached`, `no_wave_above`: the two-angle law `sin² E = S² cos² k + c² sin² k` (`MassAngleKnot.lawSq`) is never above `max (S², c²)` and reaches it; no wave number `k` gives a value above it (`no_wave_above`).
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- After a hostile second read (25 Nov), which redid the numbers. The jump's law is by hand and computed to 4e-5; it is the same identity as WAL-136's, for the slab's own wave.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.ClockMirror

open Real Matrix Finset

/-! ## One place on a line -/

/-- On a line one place with turn `a` lets through `cos² a` of what arrives. -/
theorem line_place_through (c : ℝ) : (2 - 1) * (2 * c / 2) ^ 2 = c ^ 2 := by
  rw [TopDown.Horizon.PlaceShows.share_through 2 c (by norm_num)]; ring

/-- On a line one place with turn `a` sends back `sin² a`. -/
theorem line_place_back (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    (2 * c / 2 - c) ^ 2 + s ^ 2 = s ^ 2 := by
  rw [TopDown.Horizon.PlaceShows.share_back 2 c s (by norm_num) h]; ring

/-- Light's two angles `θ` and `−θ` let through alike: both have the cosine `N/L`. -/
theorem two_angles_pass_alike (θ : ℝ) : Real.cos (-θ) = Real.cos θ := Real.cos_neg θ

/-! ## The band top -/

/-- The two-angle law is never above `max (S², c²)`. -/
theorem band_top (S c k : ℝ) : TopDown.Body.MassAngleKnot.lawSq S c k ≤ max (S ^ 2) (c ^ 2) := by
  unfold TopDown.Body.MassAngleKnot.lawSq
  have h1 := Real.sin_sq_add_cos_sq k
  have hS : S ^ 2 ≤ max (S ^ 2) (c ^ 2) := le_max_left _ _
  have hc : c ^ 2 ≤ max (S ^ 2) (c ^ 2) := le_max_right _ _
  have hk1 : 0 ≤ Real.cos k ^ 2 := sq_nonneg _
  have hk2 : 0 ≤ Real.sin k ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hS hk1, mul_le_mul_of_nonneg_right hc hk2]

/-- The top is reached: at `k = 0` the law is `S²`, at `k = π/2` it is `c²`. -/
theorem band_top_reached (S c : ℝ) :
    TopDown.Body.MassAngleKnot.lawSq S c 0 = S ^ 2 ∧
      TopDown.Body.MassAngleKnot.lawSq S c (π / 2) = c ^ 2 := by
  unfold TopDown.Body.MassAngleKnot.lawSq
  simp

/-- **Nothing of a phase above the top runs there**: no wave number gives it. -/
theorem no_wave_above (S c X : ℝ) (hX : max (S ^ 2) (c ^ 2) < X) (k : ℝ) :
    TopDown.Body.MassAngleKnot.lawSq S c k ≠ X := by
  have := band_top S c k
  intro h; rw [h] at this; exact absurd this (not_le.mpr hX)

/-- For light (`S = 0`) the top is `c²`: no wave with `sin² E > (N/L)²`. -/
theorem light_no_wave_above (c X : ℝ) (hX : c ^ 2 < X) (k : ℝ) :
    TopDown.Body.MassAngleKnot.lawSq 0 c k ≠ X := by
  apply no_wave_above
  have : max ((0 : ℝ) ^ 2) (c ^ 2) = c ^ 2 := by
    apply max_eq_right; simp [sq_nonneg]
  rw [this]; exact hX

/-! ## The sum law, finite form -/

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- What `t` ticks starting at tick `s` do to the inner links: `T (s+t−1) ⋯ T s`. -/
def run (T : ℕ → Matrix ι ι ℂ) (s : ℕ) : ℕ → Matrix ι ι ℂ
  | 0 => 1
  | t + 1 => T (s + t) * run T s t

/-- One tick more, from one tick earlier. -/
theorem run_shift (T : ℕ → Matrix ι ι ℂ) (s t : ℕ) :
    run T (s + 1) t * T s = run T s (t + 1) := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    show T (s + 1 + t) * run T (s + 1) t * T s = T (s + (t + 1)) * run T s (t + 1)
    rw [Matrix.mul_assoc, ih]
    congr 2; omega

/-- Ticks that repeat with period `P` give runs that repeat. -/
theorem run_periodic (T : ℕ → Matrix ι ι ℂ) (P : ℕ) (hP : ∀ k, T (k + P) = T k) (s t : ℕ) :
    run T (s + P) t = run T s t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show T (s + P + t) * run T (s + P) t = T (s + t) * run T s t
    rw [ih, show s + P + t = (s + t) + P by omega, hP]

/-- Squares on the inner links after a run: `trace (X Xᴴ)`. -/
noncomputable def sqs (X : Matrix ι ι ℂ) : ℂ := trace (X * Xᴴ)

/-- One arrival at tick `s`, held `t` ticks: squares inside, added over all links in. -/
theorem held_one (T : ℕ → Matrix ι ι ℂ) (B : ℕ → Matrix ι κ ℂ)
    (hU : ∀ s, T s * (T s)ᴴ + B s * (B s)ᴴ = 1) (s t : ℕ) :
    trace (run T (s + 1) t * B s * (run T (s + 1) t * B s)ᴴ) =
      sqs (run T (s + 1) t) - sqs (run T s (t + 1)) := by
  have hB : B s * (B s)ᴴ = 1 - T s * (T s)ᴴ := by rw [← hU s]; abel
  unfold sqs
  rw [← run_shift, conjTranspose_mul, conjTranspose_mul]
  have e1 : run T (s + 1) t * B s * ((B s)ᴴ * (run T (s + 1) t)ᴴ) =
      run T (s + 1) t * (B s * (B s)ᴴ) * (run T (s + 1) t)ᴴ := by
    simp only [Matrix.mul_assoc]
  have e2 : run T (s + 1) t * T s * ((T s)ᴴ * (run T (s + 1) t)ᴴ) =
      run T (s + 1) t * (T s * (T s)ᴴ) * (run T (s + 1) t)ᴴ := by
    simp only [Matrix.mul_assoc]
  rw [e1, e2, hB, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, trace_sub]

/-- **The sum law, finite form.** One unit on each link in at each phase `s < P`, held for the
first `N` ticks: the squares inside, added up, are `P · (inner links)` less what is still inside
after `N` ticks. -/
theorem held_sum (T : ℕ → Matrix ι ι ℂ) (B : ℕ → Matrix ι κ ℂ)
    (hU : ∀ s, T s * (T s)ᴴ + B s * (B s)ᴴ = 1)
    (P : ℕ) (hP : ∀ k, T (k + P) = T k) (N : ℕ) :
    ∑ s ∈ range P, ∑ t ∈ range N,
        trace (run T (s + 1) t * B s * (run T (s + 1) t * B s)ᴴ) =
      (P : ℂ) * (Fintype.card ι : ℂ) - ∑ s ∈ range P, sqs (run T s N) := by
  simp_rw [held_one T B hU]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_sub_distrib]
  -- shift the phase: the sum over `s < P` of `run T (s+1) t` is the sum of `run T s t`
  have shift : ∀ t, ∑ s ∈ range P, sqs (run T (s + 1) t) = ∑ s ∈ range P, sqs (run T s t) := by
    intro t
    have h := Finset.sum_range_succ (fun s => sqs (run T s t)) P
    have h' := Finset.sum_range_succ' (fun s => sqs (run T s t)) P
    have hp : sqs (run T P t) = sqs (run T 0 t) := by
      rw [show P = 0 + P by omega, run_periodic T P hP]
    rw [hp] at h
    linear_combination h - h'
  simp_rw [shift]
  rw [← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun t => ∑ s ∈ range P, sqs (run T s t)) N]
  simp [run, sqs, trace_one]

end TopDown.Horizon.ClockMirror
