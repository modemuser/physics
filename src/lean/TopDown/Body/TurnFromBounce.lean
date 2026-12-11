import Mathlib

/-!
# Why a body's amounts turn: a bounce split into equal steps (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-004, BOD-005, BOD-006, BOD-007, BOD-008, BOD-009, BOD-010, BOT-092, QUA-002
**Shows:**
- Formalises top-down statements including pow_alike, split_gives_roots, no_plain_split_even, plain_split_odd, split_has_unit_sizes, squares_after_step.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Body.TurnFromBounce

open Matrix

/-- A step that treats forward and back alike. -/
def alike {K : Type*} (a b : K) : Matrix (Fin 2) (Fin 2) K := !![a, b; b, a]

/-- The bounce: forward and back swap. -/
def bounce {K : Type*} [Zero K] [One K] : Matrix (Fin 2) (Fin 2) K := !![0, 1; 1, 0]

/-- **`n` alike steps are an alike step.** -/
theorem pow_alike {K : Type*} [Field K] [NeZero (2 : K)] (a b : K) (n : ℕ) :
    alike a b ^ n =
      alike (((a + b) ^ n + (a - b) ^ n) / 2) (((a + b) ^ n - (a - b) ^ n) / 2) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  induction n with
  | zero =>
    rw [pow_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [alike]
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [alike, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> ring

/-- **When `n` alike steps make a bounce.** -/
theorem split_gives_roots {K : Type*} [Field K] [NeZero (2 : K)] (a b : K) (n : ℕ)
    (h : alike a b ^ n = bounce) : (a + b) ^ n = 1 ∧ (a - b) ^ n = -1 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  rw [pow_alike] at h
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  simp [alike, bounce] at h00 h01
  have e1 : (a + b) ^ n + (a - b) ^ n = 0 := by
    rcases h00 with h | h
    · exact h
    · exact absurd h h2
  have e2 : (a + b) ^ n - (a - b) ^ n = 2 := by
    field_simp at h01
    linear_combination h01
  constructor
  · have : 2 * (a + b) ^ n = 2 := by linear_combination e1 + e2
    exact mul_left_cancel₀ h2 (by rw [this, mul_one])
  · have : 2 * (a - b) ^ n = 2 * (-1) := by linear_combination e1 - e2
    exact mul_left_cancel₀ h2 this

/-- **No plain split into an even number of steps.** -/
theorem no_plain_split_even (a b : ℝ) (n : ℕ) (hn : Even n) : alike a b ^ n ≠ bounce := by
  intro h
  have := (split_gives_roots a b n h).2
  have h0 : 0 ≤ (a - b) ^ n := hn.pow_nonneg _
  linarith

/-- **The only plain split into an odd number of steps is a full bounce every step.** -/
theorem plain_split_odd (a b : ℝ) (n : ℕ) (hn : Odd n) (h : alike a b ^ n = bounce) :
    a = 0 ∧ b = 1 := by
  obtain ⟨h1, h2⟩ := split_gives_roots a b n h
  have e1 : a + b = 1 := by
    have : (a + b) ^ n = (1 : ℝ) ^ n := by rw [h1, one_pow]
    exact hn.strictMono_pow.injective this
  have e2 : a - b = -1 := by
    have : (a - b) ^ n = (-1 : ℝ) ^ n := by rw [h2, hn.neg_one_pow]
    exact hn.strictMono_pow.injective this
  constructor <;> linarith

/-- **With numbers that turn, the two sizes are one.** -/
theorem split_has_unit_sizes (a b : ℂ) (n : ℕ) (hn : n ≠ 0) (h : alike a b ^ n = bounce) :
    ‖a + b‖ = 1 ∧ ‖a - b‖ = 1 := by
  obtain ⟨h1, h2⟩ := split_gives_roots a b n h
  constructor
  · have : ‖a + b‖ ^ n = 1 := by rw [← norm_pow, h1, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).mp this
  · have : ‖a - b‖ ^ n = 1 := by rw [← norm_pow, h2, norm_neg, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).mp this

/-- The sum of the two squares after an alike step, for any numbers. -/
theorem squares_after_step (a b f g : ℂ) :
    Complex.normSq (a * f + b * g) + Complex.normSq (b * f + a * g) =
      (Complex.normSq (a + b) * Complex.normSq (f + g) +
        Complex.normSq (a - b) * Complex.normSq (f - g)) / 2 := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im]
  ring

/-- **Then the step keeps the sum of the two squares.** -/
theorem unit_sizes_keep_squares (a b f g : ℂ) (h1 : ‖a + b‖ = 1) (h2 : ‖a - b‖ = 1) :
    Complex.normSq (a * f + b * g) + Complex.normSq (b * f + a * g) =
      Complex.normSq f + Complex.normSq g := by
  have e1 : Complex.normSq (a + b) = 1 := by rw [Complex.normSq_eq_norm_sq, h1, one_pow]
  have e2 : Complex.normSq (a - b) = 1 := by rw [Complex.normSq_eq_norm_sq, h2, one_pow]
  rw [squares_after_step, e1, e2]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

/-- **The body's coin, taken `n` times at a quarter turn over `n`, is the bounce**, times a
turn that is the same for both amounts. -/
theorem coin_splits_the_bounce (n : ℕ) (hn : n ≠ 0) :
    alike (Complex.cos (Real.pi / (2 * n))) (-(Complex.I * Complex.sin (Real.pi / (2 * n)))) ^ n =
      (-Complex.I) • (bounce : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  set θ : ℂ := Real.pi / (2 * n) with hθ
  have ep : (Complex.cos θ + -(Complex.I * Complex.sin θ)) ^ n = -Complex.I := by
    have : Complex.cos θ + -(Complex.I * Complex.sin θ) = Complex.exp (-(θ * Complex.I)) := by
      rw [show -(θ * Complex.I) = (-θ) * Complex.I by ring, Complex.exp_mul_I, Complex.cos_neg,
        Complex.sin_neg]
      ring
    rw [this, ← Complex.exp_nat_mul]
    have : (n : ℂ) * -(θ * Complex.I) = -(Real.pi / 2 * Complex.I) := by
      rw [hθ]
      field_simp
    rw [this, Complex.exp_neg, Complex.exp_mul_I]
    simp
  have em : (Complex.cos θ - -(Complex.I * Complex.sin θ)) ^ n = Complex.I := by
    have : Complex.cos θ - -(Complex.I * Complex.sin θ) = Complex.exp (θ * Complex.I) := by
      rw [Complex.exp_mul_I]
      ring
    rw [this, ← Complex.exp_nat_mul]
    have : (n : ℂ) * (θ * Complex.I) = Real.pi / 2 * Complex.I := by
      rw [hθ]
      field_simp
    rw [this, Complex.exp_mul_I]
    simp
  rw [pow_alike, ep, em]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [alike, bounce] <;> ring

/-! ## The same step read as ticking in place

It is the same step. Take the sum of the two amounts (the
part at rest) and their difference (the part that moves). -/

/-- **The part at rest ticks in place**: the sum of the two amounts is only multiplied, by
`a + b`. -/
theorem rest_part_ticks_in_place {K : Type*} [CommRing K] (a b f g : K) :
    (a * f + b * g) + (b * f + a * g) = (a + b) * (f + g) := by
  ring

/-- **The part that moves ticks in place too**: the difference is only multiplied, by `a − b`. -/
theorem moving_part_ticks_in_place {K : Type*} [CommRing K] (a b f g : K) :
    (a * f + b * g) - (b * f + a * g) = (a - b) * (f - g) := by
  ring

/-- **They tick alike exactly when forward and back do not mix**: what only travels. -/
theorem tick_alike_iff_no_mixing {K : Type*} [Field K] [NeZero (2 : K)] (a b : K) :
    a + b = a - b ↔ b = 0 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  constructor
  · intro h
    have : 2 * b = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left h2
  · intro h
    rw [h, add_zero, sub_zero]

/-- **For the body's coin the two tick opposite ways**: the part at rest by `e^{−iθ}`, the part
that moves by `e^{+iθ}`. What is the same for both cannot be seen; their difference, `2θ` a
tick, is the mass. -/
theorem coin_ticks (θ : ℂ) :
    Complex.cos θ + -(Complex.I * Complex.sin θ) = Complex.exp (-(θ * Complex.I)) ∧
      Complex.cos θ - -(Complex.I * Complex.sin θ) = Complex.exp (θ * Complex.I) := by
  constructor
  · rw [show -(θ * Complex.I) = (-θ) * Complex.I by ring, Complex.exp_mul_I, Complex.cos_neg,
      Complex.sin_neg]
    ring
  · rw [Complex.exp_mul_I]
    ring

/-! ## Why two amounts: one amount a place can stay or travel, never both

On a line, one amount at each place, a step alike at every place: the new amount at a place is
`a` times the old one there, `b` times the one from the left, `c` times the one from the right.
The step keeps the sum of squares exactly when `|a|² + |b|² + |c|² = 1`,
`a·conj b + c·conj a = 0` and `c·conj b = 0` (by hand: one place alone, two neighbours, two
places two apart). -/

/-- **One amount a place: it stays for ever, or only travels one way.** Of the three numbers at
most one is not nothing. -/
theorem one_amount_stays_or_travels (a b c : ℂ)
    (h1 : a * (starRingEnd ℂ) b + c * (starRingEnd ℂ) a = 0) (h2 : c * (starRingEnd ℂ) b = 0) :
    (b = 0 ∧ c = 0) ∨ (a = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 0) := by
  rcases mul_eq_zero.mp h2 with hc | hb
  · rw [hc, zero_mul, add_zero] at h1
    rcases mul_eq_zero.mp h1 with ha | hb
    · exact Or.inr (Or.inl ⟨ha, hc⟩)
    · exact Or.inl ⟨(map_eq_zero _).mp hb, hc⟩
  · have hb' : b = 0 := (map_eq_zero _).mp hb
    rw [hb', map_zero, mul_zero, zero_add] at h1
    rcases mul_eq_zero.mp h1 with hc | ha
    · exact Or.inl ⟨hb', hc⟩
    · exact Or.inr (Or.inr ⟨(map_eq_zero _).mp ha, hb'⟩)

end TopDown.Body.TurnFromBounce
