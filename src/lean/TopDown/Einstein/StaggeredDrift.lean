import TopDown.Dynamics.Field.Tick

/-!
# The staggered mode of the field's rule grows linearly (EIN-114) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-115
**Shows:**
- Formalises top-down statements including mode_solves, stagAmp_rec, cos_stagger_sign, stagger_solves, stagger_solves_sign, stagger_abs.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.StaggeredDrift

open TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Green.GreenFunction TopDown.Dynamics.Field.LazyWave TopDown.Dynamics.Field.Tick TopDown.Statics.Bodies.PotentialOnMatter

noncomputable section

/-! ## A mode solves the rule exactly when its amplitude obeys the recursion -/

/-- **A mode solves the rule.** If `A(t+2) = 2·csym q·A(t+1) − A(t)`, then `A(t)·cos(q·x + φ)` solves
the rule in empty space. -/
theorem mode_solves (q : Fin 3 → ℝ) (φ : ℝ) (A : ℕ → ℝ)
    (hA : ∀ t, A (t + 2) = 2 * csym q * A (t + 1) - A t) (t : ℕ) :
    tickStep 0 (fun x => A (t + 1) * Real.cos (dot q x + φ))
        (fun x => A t * Real.cos (dot q x + φ)) =
      fun x => A (t + 2) * Real.cos (dot q x + φ) := by
  rw [TopDown.Dynamics.Field.Tick.mode_step, hA t]

/-! ## The staggered mode -/

/-- The staggered amplitude `(−1)^t · t`. -/
def stagAmp (t : ℕ) : ℝ := (-1) ^ t * (t : ℝ)

lemma stagAmp_rec (t : ℕ) : stagAmp (t + 2) = 2 * (-1) * stagAmp (t + 1) - stagAmp t := by
  unfold stagAmp
  push_cast
  rw [pow_add, pow_add]
  have h : ((-1 : ℝ) ^ 2) = 1 := by norm_num
  rw [pow_one, h]
  ring

/-- `cos(π x₀) = (−1)^(x₀)`: the staggered sign. -/
theorem cos_stagger_sign (x : Z3) : Real.cos (dot (axisVec Real.pi) x) = (-1 : ℝ) ^ (x 0) := by
  have h : dot (axisVec Real.pi) x = ((x 0 : ℤ) : ℝ) * Real.pi := by
    simp [dot, axisVec, Fin.sum_univ_three]
    ring
  rw [h, Real.cos_int_mul_pi]

/-- **(1) The staggered field solves the rule.** `u(t, x) = (−1)^t · t · cos(π x₀)` with matter
nothing, for every tick and every site. -/
theorem stagger_solves (t : ℕ) :
    tickStep 0 (fun x => stagAmp (t + 1) * Real.cos (dot (axisVec Real.pi) x + 0))
        (fun x => stagAmp t * Real.cos (dot (axisVec Real.pi) x + 0)) =
      fun x => stagAmp (t + 2) * Real.cos (dot (axisVec Real.pi) x + 0) := by
  have hc : csym (axisVec Real.pi) = -1 := by rw [csym_axis, Real.cos_pi]
  exact mode_solves (axisVec Real.pi) 0 stagAmp
    (fun t => by rw [hc]; exact stagAmp_rec t) t

/-- The same with the sign written out: `u(t, x) = (−1)^t · t · (−1)^(x₀)`. -/
theorem stagger_solves_sign (t : ℕ) :
    tickStep 0 (fun x => (-1 : ℝ) ^ (t + 1) * ((t + 1 : ℕ) : ℝ) * (-1 : ℝ) ^ (x 0))
        (fun x => (-1 : ℝ) ^ t * (t : ℝ) * (-1 : ℝ) ^ (x 0)) =
      fun x => (-1 : ℝ) ^ (t + 2) * ((t + 2 : ℕ) : ℝ) * (-1 : ℝ) ^ (x 0) := by
  have h := stagger_solves t
  simp only [add_zero, cos_stagger_sign, stagAmp] at h
  exact h

/-- **(2) It is unbounded**: `|u(t, x)| = t` at every site. -/
theorem stagger_abs (t : ℕ) (x : Z3) :
    |stagAmp t * Real.cos (dot (axisVec Real.pi) x + 0)| = t := by
  rw [add_zero, cos_stagger_sign, abs_mul, stagAmp, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_zpow, abs_neg, abs_one, one_zpow, mul_one]
  exact abs_of_nonneg (Nat.cast_nonneg t)

theorem stagger_unbounded (B : ℝ) :
    ∃ t : ℕ, ∀ x : Z3, B < |stagAmp t * Real.cos (dot (axisVec Real.pi) x + 0)| := by
  obtain ⟨t, ht⟩ := exists_nat_gt B
  exact ⟨t, fun x => by rw [stagger_abs]; exact ht⟩

/-! ## The boundary cases of the amplitude recursion -/

/-- At `c = 1` the amplitude `t` obeys the recursion. -/
theorem lin_one (t : ℕ) : ((t + 2 : ℕ) : ℝ) = 2 * 1 * ((t + 1 : ℕ) : ℝ) - (t : ℝ) := by
  push_cast; ring

/-- At `c = −1` the amplitude `(−1)^t · t` obeys the recursion. -/
theorem lin_minus_one (t : ℕ) : stagAmp (t + 2) = 2 * (-1) * stagAmp (t + 1) - stagAmp t :=
  stagAmp_rec t

theorem lin_one_unbounded (B : ℝ) : ∃ t : ℕ, B < |(t : ℝ)| := by
  obtain ⟨t, ht⟩ := exists_nat_gt B
  exact ⟨t, by rw [abs_of_nonneg (Nat.cast_nonneg t)]; exact ht⟩

theorem lin_minus_one_unbounded (B : ℝ) : ∃ t : ℕ, B < |stagAmp t| := by
  obtain ⟨t, ht⟩ := exists_nat_gt B
  refine ⟨t, ?_⟩
  unfold stagAmp
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg t)]
  exact ht

/-- **(3) The list is complete.** Every mode is of the bounded kind (`|csym q| < 1`, whose bound is
`Tick.tick_mode_bounded`) or has `csym q = 1` or `csym q = −1`; `|csym q| > 1` never arises. -/
theorem csym_cases (q : Fin 3 → ℝ) : |csym q| < 1 ∨ csym q = 1 ∨ csym q = -1 := by
  have h := abs_csym_le q
  rcases lt_or_eq_of_le h with h | h
  · exact Or.inl h
  · right
    rcases abs_cases (csym q) with ⟨h1, _⟩ | ⟨h1, _⟩
    · left; rw [h1] at h; exact h
    · right; rw [h1] at h; linarith

/-! ## The staggered momenta -/

lemma csym_of_int (q : Fin 3 → ℝ) (n : Fin 3 → ℤ) (hq : ∀ j, q j = n j * Real.pi) :
    csym q = (-1 : ℝ) ^ (n 0 + n 1 + n 2) := by
  unfold csym
  rw [Fin.prod_univ_three, hq 0, hq 1, hq 2, Real.cos_int_mul_pi, Real.cos_int_mul_pi,
    Real.cos_int_mul_pi, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]

lemma int_of_abs_cos_one (x : ℝ) (h : |Real.cos x| = 1) : ∃ n : ℤ, x = n * Real.pi := by
  have h2 : Real.cos x ^ 2 = 1 := by
    have := sq_abs (Real.cos x)
    rw [h] at this
    linarith
  have hs : Real.sin x = 0 := by
    have := Real.sin_sq_add_cos_sq x
    have : Real.sin x ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hs
  exact ⟨n, hn.symm⟩

/-- **(4) The staggered momenta.** `csym q = −1` exactly when every `q_j` is a whole multiple `n_j·π`
and `n₀ + n₁ + n₂` is odd. -/
theorem csym_eq_neg_one_iff (q : Fin 3 → ℝ) :
    csym q = -1 ↔ ∃ n : Fin 3 → ℤ, (∀ j, q j = n j * Real.pi) ∧ Odd (n 0 + n 1 + n 2) := by
  constructor
  · intro h
    have habs : |Real.cos (q 0)| * |Real.cos (q 1)| * |Real.cos (q 2)| = 1 := by
      have := congrArg abs h
      unfold csym at this
      rw [Finset.abs_prod, Fin.prod_univ_three] at this
      simpa using this
    have a0 := Real.abs_cos_le_one (q 0)
    have a1 := Real.abs_cos_le_one (q 1)
    have a2 := Real.abs_cos_le_one (q 2)
    have b0 := abs_nonneg (Real.cos (q 0))
    have b1 := abs_nonneg (Real.cos (q 1))
    have b2 := abs_nonneg (Real.cos (q 2))
    have p12 : |Real.cos (q 1)| * |Real.cos (q 2)| ≤ 1 := by nlinarith
    have p02 : |Real.cos (q 0)| * |Real.cos (q 2)| ≤ 1 := by nlinarith
    have p01 : |Real.cos (q 0)| * |Real.cos (q 1)| ≤ 1 := by nlinarith
    have e0 : |Real.cos (q 0)| = 1 := by
      nlinarith [mul_nonneg b0 (sub_nonneg.2 p12), mul_nonneg b1 b2]
    have e1 : |Real.cos (q 1)| = 1 := by
      nlinarith [mul_nonneg b1 (sub_nonneg.2 p02), mul_nonneg b0 b2]
    have e2 : |Real.cos (q 2)| = 1 := by
      nlinarith [mul_nonneg b2 (sub_nonneg.2 p01), mul_nonneg b0 b1]
    obtain ⟨n0, h0⟩ := int_of_abs_cos_one _ e0
    obtain ⟨n1, h1⟩ := int_of_abs_cos_one _ e1
    obtain ⟨n2, h2⟩ := int_of_abs_cos_one _ e2
    let n : Fin 3 → ℤ := ![n0, n1, n2]
    have hq : ∀ j, q j = n j * Real.pi := by
      intro j; fin_cases j <;> simp [n, h0, h1, h2]
    refine ⟨n, hq, ?_⟩
    rw [csym_of_int q n hq] at h
    rcases Int.even_or_odd (n 0 + n 1 + n 2) with he | ho
    · rw [he.neg_one_zpow] at h; norm_num at h
    · exact ho
  · rintro ⟨n, hq, ho⟩
    rw [csym_of_int q n hq, ho.neg_one_zpow]

end

end TopDown.Einstein.StaggeredDrift
