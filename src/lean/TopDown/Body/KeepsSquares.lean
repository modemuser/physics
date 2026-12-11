import Mathlib
import TopDown.Body.TurnFromBounce

/-!
# Keeping squares for all amounts gives the conditions of `one_amount_stays_or_travels` (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-004
**Shows:**
- `keeps squares iff columns orthonormal`: a step on two amounts, a 2×2 table `[p q; r s]`, keeps the sum of the two squares for ALL pairs of amounts if and only if its columns are orthonormal: `|p|²+|r|² = 1`, `|q|²+|s|² = 1`, `conj p · q + conj r · s = 0`.
- `alike_keeps_squares_iff`: for the alike step `[a b; b a]` that is exactly `‖a+b‖ = 1` and `‖a−b‖ = 1` (the converse of the parent's `unit_sizes_keep_squares`).
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Body.KeepsSquares

open Complex TopDown.Body.TurnFromBounce

/-- A step on two amounts, a 2×2 table of numbers, keeps the sum of squares for all pairs. -/
def KeepsPair (p q r s : ℂ) : Prop :=
  ∀ f g : ℂ, normSq (p * f + q * g) + normSq (r * f + s * g) = normSq f + normSq g

/-- **Keeping squares for all amounts is the same as orthonormal columns.** -/
theorem keeps_squares_iff_columns_orthonormal (p q r s : ℂ) :
    KeepsPair p q r s ↔
      (normSq p + normSq r = 1 ∧ normSq q + normSq s = 1 ∧
        (starRingEnd ℂ) p * q + (starRingEnd ℂ) r * s = 0) := by
  constructor
  · intro h
    have h1 := h 1 0
    have h2 := h 0 1
    have h3 := h 1 1
    have h4 := h 1 Complex.I
    simp only [normSq_apply, add_re, add_im, mul_re, mul_im, I_re, I_im,
      one_re, one_im, zero_re, zero_im] at h4 h3 h1 h2 ⊢
    refine ⟨?_, ?_, ?_⟩
    · linarith [h1]
    · linarith [h2]
    · apply Complex.ext
      · simp only [mul_re, add_re, conj_re, conj_im, mul_im, zero_re]
        linarith [h1, h2, h3, h4]
      · simp only [mul_re, add_re, conj_re, conj_im, mul_im, add_im, zero_im]
        linarith [h1, h2, h3, h4]
  · rintro ⟨h1, h2, h3⟩ f g
    have hr := congrArg Complex.re h3
    have hi := congrArg Complex.im h3
    simp only [mul_re, add_re, conj_re, conj_im, mul_im, add_im, zero_re, zero_im] at hr hi
    simp only [normSq_apply, add_re, add_im, mul_re, mul_im] at h1 h2 ⊢
    linear_combination (f.re ^ 2 + f.im ^ 2) * h1 + (g.re ^ 2 + g.im ^ 2) * h2 +
      2 * (f.re * g.re + f.im * g.im) * hr + - 2 * (f.re * g.im - f.im * g.re) * hi

/-- **The alike step keeps squares for all amounts exactly when both sizes are one.** -/
theorem alike_keeps_squares_iff (a b : ℂ) :
    KeepsPair a b b a ↔ ‖a + b‖ = 1 ∧ ‖a - b‖ = 1 := by
  constructor
  · intro h
    have h1 := h 1 1
    have h2 := h 1 (-1)
    have e1 := squares_after_step a b 1 1
    have e2 := squares_after_step a b 1 (-1)
    simp only [mul_one, mul_neg] at h1 h2 e1 e2
    have n1 : normSq (a + b) = 1 := by
      have : normSq (1 + 1 : ℂ) = 4 := by
        simp [normSq_apply]; norm_num
      simp only [sub_self, normSq_zero, mul_zero, add_zero, this] at e1
      norm_num at h1 e1
      linarith
    have n2 : normSq (a - b) = 1 := by
      have : normSq (1 - -1 : ℂ) = 4 := by
        simp [normSq_apply]; norm_num
      have e2' : normSq (a + -b) + normSq (b + -a) =
          (normSq (a + b) * normSq (1 + -1) + normSq (a - b) * normSq (1 - -1)) / 2 := e2
      simp only [add_neg_cancel, normSq_zero, mul_zero, zero_add, this] at e2'
      norm_num at h2 e2'
      linarith
    constructor
    · have := n1; rw [normSq_eq_norm_sq] at this
      nlinarith [norm_nonneg (a + b)]
    · have := n2; rw [normSq_eq_norm_sq] at this
      nlinarith [norm_nonneg (a - b)]
  · rintro ⟨h1, h2⟩ f g
    exact unit_sizes_keep_squares a b f g h1 h2

/-! ## One amount a place on a line -/

/-- The step on a line: the new amount at `x` is `a` times the old one there, `b` times the
one from the left, `c` times the one from the right. -/
def lineStep (a b c : ℂ) (f : ℤ → ℂ) : ℤ → ℂ :=
  fun x => a * f x + b * f (x - 1) + c * f (x + 1)

/-- The line step keeps the sum of squares for every amount that is nothing outside some
stretch of places (`|x| ≤ N`); the sums run over a stretch one place wider each side. -/
def LineKeeps (a b c : ℂ) : Prop :=
  ∀ (N : ℕ) (f : ℤ → ℂ), (∀ x : ℤ, (N : ℤ) < |x| → f x = 0) →
    ∑ x ∈ Finset.Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1), normSq (lineStep a b c f x) =
      ∑ x ∈ Finset.Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1), normSq (f x)

/-- Two places `0` and `k` (`k = 1` or `2`) hold `u` and `v`. -/
private def two (k : ℤ) (u v : ℂ) : ℤ → ℂ := fun x => if x = 0 then u else if x = k then v else 0

private theorem two_support (k : ℤ) (hk : k = 1 ∨ k = 2) (u v : ℂ) :
    ∀ x : ℤ, ((2 : ℕ) : ℤ) < |x| → two k u v x = 0 := by
  intro x hx
  have h0 : x ≠ 0 := by rintro rfl; simp at hx
  have h1 : x ≠ k := by
    rintro rfl
    rcases hk with rfl | rfl <;> simp at hx
  simp [two, h0, h1]

private theorem Icc3 : Finset.Icc (-(((2 : ℕ) : ℤ) + 1)) (((2 : ℕ) : ℤ) + 1) =
    {-3, -2, -1, 0, 1, 2, 3} := by decide

/-- Two neighbours. -/
private theorem keep_adjacent {a b c : ℂ} (h : LineKeeps a b c) (u v : ℂ) :
    normSq (c * u) + normSq (a * u + c * v) + normSq (a * v + b * u) + normSq (b * v) =
      normSq u + normSq v := by
  have := h 2 (two 1 u v) (two_support 1 (Or.inl rfl) u v)
  rw [Icc3] at this
  simp [Finset.sum_insert, lineStep, two, normSq_mul] at this
  norm_num at this
  simp only [normSq_mul]
  linarith

/-- Two places two apart. -/
private theorem keep_apart {a b c : ℂ} (h : LineKeeps a b c) (u v : ℂ) :
    normSq (c * u) + normSq (a * u) + normSq (b * u + c * v) + normSq (a * v) + normSq (b * v) =
      normSq u + normSq v := by
  have := h 2 (two 2 u v) (two_support 2 (Or.inr rfl) u v)
  rw [Icc3] at this
  simp [Finset.sum_insert, lineStep, two, normSq_mul] at this
  norm_num at this
  simp only [normSq_mul]
  linarith

/-- **Keeping squares for all amounts on a line gives the three conditions.** -/
theorem line_keeps_gives_conditions (a b c : ℂ) (h : LineKeeps a b c) :
    normSq a + normSq b + normSq c = 1 ∧
      a * (starRingEnd ℂ) b + c * (starRingEnd ℂ) a = 0 ∧
      c * (starRingEnd ℂ) b = 0 := by
  have z := keep_adjacent h 1 0
  have a1 := keep_adjacent h 1 1
  have a2 := keep_adjacent h 1 Complex.I
  have p1 := keep_apart h 1 1
  have p2 := keep_apart h 1 Complex.I
  simp only [normSq_apply, add_re, add_im, mul_re, mul_im, one_re, one_im, I_re, I_im, zero_re,
    zero_im] at z a1 a2 p1 p2
  refine ⟨?_, ?_, ?_⟩
  · simp only [normSq_apply]; linarith [z]
  · apply Complex.ext
    · simp only [mul_re, add_re, conj_re, conj_im, zero_re]
      linarith [z, a1, a2, p1, p2]
    · simp only [mul_im, add_im, mul_re, conj_re, conj_im, zero_im]
      linarith [z, a1, a2, p1, p2]
  · apply Complex.ext
    · simp only [mul_re, conj_re, conj_im, zero_re]
      linarith [z, a1, a2, p1, p2]
    · simp only [mul_im, mul_re, conj_re, conj_im, zero_im]
      linarith [z, a1, a2, p1, p2]

/-- **One amount a place, keeping squares for all amounts: it stays for ever, or only
travels one way.** The parent's theorem with the premise it was meant to have. -/
theorem one_amount_stays_or_travels_of_keeps (a b c : ℂ) (h : LineKeeps a b c) :
    (b = 0 ∧ c = 0) ∨ (a = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 0) := by
  obtain ⟨-, h1, h2⟩ := line_keeps_gives_conditions a b c h
  exact one_amount_stays_or_travels a b c h1 h2

end TopDown.Body.KeepsSquares
