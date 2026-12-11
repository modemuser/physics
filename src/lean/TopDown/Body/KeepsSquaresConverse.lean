import TopDown.Body.KeepsSquares

/-!
# The converse: three conditions give keeping squares on a line (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-004
**Shows:**
- `conditions_give_line_keeps`: those three conditions give `LineKeeps a b c`. The proof expands `|a·f x + b·f (x−1) + c·f (x+1)|²` into nine terms, and moves the sums of the shifted terms back by one place (`sum_shift`; fine because the amount is nothing outside the stretch).
- `line_keeps_iff`: `LineKeeps a b c` if and only if the three conditions.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Body.KeepsSquaresConverse
open TopDown.Body.KeepsSquares

open Complex

/-- Shifting the places by one (either way) does not change a sum, for an amount that is nothing
outside the stretch `|x| ≤ N`, the sums running over the stretch one place wider each side. -/
theorem sum_shift (N : ℕ) (g : ℤ → ℂ) (hg : ∀ x : ℤ, (N : ℤ) < |x| → g x = 0) (s : ℤ)
    (hs : |s| ≤ 1) :
    ∑ x ∈ Finset.Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1), g (x + s) =
      ∑ x ∈ Finset.Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1), g x := by
  have base : ∀ p q : ℤ, p ≤ -(N : ℤ) → (N : ℤ) ≤ q →
      ∑ y ∈ Finset.Icc p q, g y = ∑ y ∈ Finset.Icc (-(N : ℤ)) N, g y := by
    intro p q hp hq
    symm
    apply Finset.sum_subset
    · intro y hy
      rw [Finset.mem_Icc] at hy ⊢
      omega
    · intro y hy hn
      apply hg
      rw [Finset.mem_Icc] at hy hn
      rw [lt_abs]
      omega
  have h1 : ∑ x ∈ Finset.Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1), g (x + s) =
      ∑ y ∈ Finset.Icc (-((N : ℤ) + 1) + s) ((N : ℤ) + 1 + s), g y := by
    rw [← Finset.map_add_right_Icc, Finset.sum_map]
    rfl
  rw [h1, base _ _ (by rw [abs_le] at hs; omega) (by rw [abs_le] at hs; omega)]
  exact (base _ _ (by omega) (by omega)).symm

/-- **Three conditions give keeping squares for all amounts on a line.** -/
theorem conditions_give_line_keeps (a b c : ℂ) (h1 : normSq a + normSq b + normSq c = 1)
    (h2 : a * (starRingEnd ℂ) b + c * (starRingEnd ℂ) a = 0)
    (h3 : c * (starRingEnd ℂ) b = 0) : LineKeeps a b c := by
  intro N f hf
  apply Complex.ofReal_injective
  set S := Finset.Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1) with hS
  have hcb : b * (starRingEnd ℂ) c = 0 := by
    have := congrArg (starRingEnd ℂ) h3
    simp only [map_mul, map_zero, Complex.conj_conj] at this
    linear_combination this
  have h2' : b * (starRingEnd ℂ) a + a * (starRingEnd ℂ) c = 0 := by
    have := congrArg (starRingEnd ℂ) h2
    simp only [map_add, map_mul, Complex.conj_conj, map_zero] at this
    linear_combination this
  -- the pieces
  set P : ℤ → ℂ := fun x => f x * (starRingEnd ℂ) (f x) with hP
  set R : ℤ → ℂ := fun x => f x * (starRingEnd ℂ) (f (x - 1)) with hR
  set Q : ℤ → ℂ := fun x => f (x - 1) * (starRingEnd ℂ) (f x) with hQ
  have hs0 : ∀ x : ℤ, (N : ℤ) < |x| → f x = 0 := hf
  have supP : ∀ x : ℤ, (N : ℤ) < |x| → P x = 0 := by
    intro x hx; simp [hP, hs0 x hx]
  have supR : ∀ x : ℤ, (N : ℤ) < |x| → R x = 0 := by
    intro x hx; simp [hR, hs0 x hx]
  have supQ : ∀ x : ℤ, (N : ℤ) < |x| → Q x = 0 := by
    intro x hx
    have : f x = 0 := hs0 x hx
    simp [hQ, this]
  have sP1 := sum_shift N P supP 1 (by simp)
  have sPm := sum_shift N P supP (-1) (by simp)
  have sR1 := sum_shift N R supR 1 (by simp)
  have sQ1 := sum_shift N Q supQ 1 (by simp)
  have pt : ∀ x : ℤ, ((normSq (lineStep a b c f x) : ℝ) : ℂ) =
      (normSq a : ℂ) * P x + (normSq b : ℂ) * P (x + -1) + (normSq c : ℂ) * P (x + 1) +
        ((a * (starRingEnd ℂ) b) * R x + (c * (starRingEnd ℂ) a) * R (x + 1) +
          ((b * (starRingEnd ℂ) a) * Q x + (a * (starRingEnd ℂ) c) * Q (x + 1))) := by
    intro x
    have e1 : ((normSq (lineStep a b c f x) : ℝ) : ℂ) =
        lineStep a b c f x * (starRingEnd ℂ) (lineStep a b c f x) := (Complex.mul_conj _).symm
    rw [e1]
    simp only [lineStep, hP, hR, hQ, map_add, map_mul, ← Complex.mul_conj, add_sub_cancel_right]
    simp only [show x + -1 = x - 1 by ring]
    have e2 : c * (starRingEnd ℂ) b = 0 := h3
    linear_combination (f (x - 1) * (starRingEnd ℂ) (f (x + 1))) * hcb +
      (f (x + 1) * (starRingEnd ℂ) (f (x - 1))) * h3
  have lhs : ((∑ x ∈ S, normSq (lineStep a b c f x) : ℝ) : ℂ) =
      (normSq a : ℂ) * ∑ x ∈ S, P x + (normSq b : ℂ) * ∑ x ∈ S, P (x + -1) +
        (normSq c : ℂ) * ∑ x ∈ S, P (x + 1) +
        ((a * (starRingEnd ℂ) b + c * (starRingEnd ℂ) a) * ∑ x ∈ S, R x +
          (b * (starRingEnd ℂ) a + a * (starRingEnd ℂ) c) * ∑ x ∈ S, Q x) := by
    rw [Complex.ofReal_sum]
    simp only [pt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have : ∑ x ∈ S, R (x + 1) = ∑ x ∈ S, R x := sR1
    have : ∑ x ∈ S, Q (x + 1) = ∑ x ∈ S, Q x := sQ1
    rw [sR1, sQ1]
    ring
  have rhs : ((∑ x ∈ S, normSq (f x) : ℝ) : ℂ) = ∑ x ∈ S, P x := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro x _
    exact (Complex.mul_conj _).symm
  rw [lhs, rhs, sP1, sPm, h2, h2']
  have : (normSq a : ℂ) + (normSq b : ℂ) + (normSq c : ℂ) = 1 := by exact_mod_cast h1
  linear_combination (∑ x ∈ S, P x) * this

/-- **Keeping squares for all amounts on a line, if and only if the three conditions.** -/
theorem line_keeps_iff (a b c : ℂ) :
    LineKeeps a b c ↔
      (normSq a + normSq b + normSq c = 1 ∧
        a * (starRingEnd ℂ) b + c * (starRingEnd ℂ) a = 0 ∧
        c * (starRingEnd ℂ) b = 0) :=
  ⟨line_keeps_gives_conditions a b c, fun ⟨h1, h2, h3⟩ => conditions_give_line_keeps a b c h1 h2 h3⟩

end TopDown.Body.KeepsSquaresConverse
