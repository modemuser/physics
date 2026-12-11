import TopDown.Statics.Bodies.ManyBodiesUnique
import Mathlib

/-!
# Two bodies at rest: unique inside the horizon range (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-077
**Shows:**
- Formalises top-down statements including range_iff, field_zero, field_one, strict_poly, two_fixed_unique, two_bodies_unique_in_range.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

open Finset

namespace TopDown.Statics.Bodies.TwoBodiesInRange
open TopDown.Statics.Bodies.ManyBodiesUnique TopDown.Statics.Bodies.ManyBodiesOwnRate

/-- **The range.** For a field `u ≥ 0`, with the total kept (`T + (1 + u) = 2`): the ticks share
`T` is not below nothing, the clock `T/(1 + u)` is not below nothing, and `u ≤ 1` are the same. -/
theorem range_iff (u T : ℝ) (hu : 0 ≤ u) (hT : T + (1 + u) = 2) :
    (0 ≤ T ↔ u ≤ 1) ∧ (0 ≤ T / (1 + u) ↔ u ≤ 1) := by
  have hpos : 0 < 1 + u := by linarith
  have hT' : T = 1 - u := by linarith
  refine ⟨by rw [hT']; constructor <;> intro h <;> linarith, ?_⟩
  rw [hT', div_nonneg_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · linarith
    · linarith
  · intro h; exact Or.inl ⟨by linarith, hpos.le⟩

theorem field_zero (G : Fin 2 → Fin 2 → ℝ) (w : Fin 2 → ℝ) :
    field G w 0 = G 0 1 * w 1 := by
  simp [field, Fin.sum_univ_two, Finset.sum_erase_eq_sub]

theorem field_one (G : Fin 2 → Fin 2 → ℝ) (w : Fin 2 → ℝ) :
    field G w 1 = G 1 0 * w 0 := by
  simp [field, Fin.sum_univ_two, Finset.sum_erase_eq_sub]

/-- **The gap of the slope bound.** -/
theorem strict_poly (x x' : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hx0' : 0 ≤ x') (hx1' : x' ≤ 1)
    (hne : x ≠ x') : x * x' * (2 + x + x') ^ 2 < (1 + x) ^ 2 * (1 + x') ^ 2 := by
  have e : (1 + x) ^ 2 * (1 + x') ^ 2 - x * x' * (2 + x + x') ^ 2
      = (1 - x * x') * ((1 - x) ^ 2 + (1 - x) * (1 - x') + (1 - x') ^ 2
          - 5 * (2 - x - x') + 8) := by ring
  have hQ : 1 ≤ (1 - x) ^ 2 + (1 - x) * (1 - x') + (1 - x') ^ 2 - 5 * (2 - x - x') + 8 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hx1'), mul_nonneg hx0 hx0',
      mul_nonneg hx0 (sub_nonneg.2 hx1), mul_nonneg hx0' (sub_nonneg.2 hx1')]
  have hP : 0 < 1 - x * x' := by
    by_contra hh
    have h1 : x * x' ≥ 1 := by linarith [not_lt.mp hh]
    have : x = 1 := by nlinarith [mul_nonneg hx0 (sub_nonneg.2 hx1')]
    have : x' = 1 := by nlinarith [mul_nonneg hx0' (sub_nonneg.2 hx1)]
    exact hne (by linarith)
  nlinarith [mul_pos hP (by linarith : (0 : ℝ) < (1 - x) ^ 2 + (1 - x) * (1 - x') + (1 - x') ^ 2
          - 5 * (2 - x - x') + 8)]

/-- **Two numbers.** Two pairs in `[0, 1]²` with the same `a = y (1 + x)²`, `b = x (1 + y)²` are
the same pair. -/
theorem two_fixed_unique (a b x y x' y' : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hx0' : 0 ≤ x') (hx1' : x' ≤ 1) (hy0' : 0 ≤ y') (hy1' : y' ≤ 1)
    (h1 : y * (1 + x) ^ 2 = a) (h2 : x * (1 + y) ^ 2 = b)
    (h3 : y' * (1 + x') ^ 2 = a) (h4 : x' * (1 + y') ^ 2 = b) : x = x' ∧ y = y' := by
  have e1 : (y - y') * (1 + x') ^ 2 = -(y * (x - x') * (2 + x + x')) := by
    linear_combination h1 - h3
  have e2 : (y - y') * (1 + x) ^ 2 = -(y' * (x - x') * (2 + x + x')) := by
    linear_combination h1 - h3
  have e3 : (x - x') * (1 + y') ^ 2 = -(x * (y - y') * (2 + y + y')) := by
    linear_combination h2 - h4
  have e4 : (x - x') * (1 + y) ^ 2 = -(x' * (y - y') * (2 + y + y')) := by
    linear_combination h2 - h4
  by_cases hxx : x = x'
  · subst hxx
    refine ⟨rfl, ?_⟩
    have hp : 0 < (1 + x) ^ 2 := by positivity
    have : (y - y') * (1 + x) ^ 2 = 0 := by rw [e2]; ring
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hp.ne'
  · exfalso
    have hyy : y ≠ y' := by
      intro hy
      have : (x - x') * (1 + y') ^ 2 = 0 := by rw [e3, hy]; ring
      rcases mul_eq_zero.mp this with h | h
      · exact hxx (by linarith)
      · have : 0 < (1 + y') ^ 2 := by positivity
        linarith
    have hD : 0 < (x - x') ^ 2 := by positivity
    have hE : 0 < (y - y') ^ 2 := by
      have : y - y' ≠ 0 := sub_ne_zero.2 hyy
      positivity
    set U := (1 + x) ^ 2 * (1 + x') ^ 2 with hU
    set V := (1 + y) ^ 2 * (1 + y') ^ 2 with hV
    have P1 : (y - y') ^ 2 * U = y * y' * (2 + x + x') ^ 2 * (x - x') ^ 2 := by
      have : ((y - y') * (1 + x') ^ 2) * ((y - y') * (1 + x) ^ 2)
          = (-(y * (x - x') * (2 + x + x'))) * (-(y' * (x - x') * (2 + x + x'))) := by rw [e1, e2]
      rw [hU]; linear_combination this
    have P2 : (x - x') ^ 2 * V = x * x' * (2 + y + y') ^ 2 * (y - y') ^ 2 := by
      have : ((x - x') * (1 + y') ^ 2) * ((x - x') * (1 + y) ^ 2)
          = (-(x * (y - y') * (2 + y + y'))) * (-(x' * (y - y') * (2 + y + y'))) := by rw [e3, e4]
      rw [hV]; linear_combination this
    set X := x * x' * (2 + x + x') ^ 2 with hX
    set Y := y * y' * (2 + y + y') ^ 2 with hY
    have hXU : X < U := strict_poly x x' hx0 hx1 hx0' hx1' hxx
    have hYV : Y ≤ V := by
      by_cases hyy' : y = y'
      · exact absurd hyy' hyy
      · exact (strict_poly y y' hy0 hy1 hy0' hy1' hyy').le
    have hX0 : 0 ≤ X := by positivity
    have hV0 : 0 < V := by positivity
    -- (E·U)(D·V) = (Y-ish)(X-ish)·D·E : both sides equal X·Y·D·E
    have key : ((y - y') ^ 2 * (x - x') ^ 2) * (U * V) = ((y - y') ^ 2 * (x - x') ^ 2) * (X * Y) := by
      have : ((y - y') ^ 2 * U) * ((x - x') ^ 2 * V)
          = (y * y' * (2 + x + x') ^ 2 * (x - x') ^ 2) * (x * x' * (2 + y + y') ^ 2 * (y - y') ^ 2) := by
        rw [P1, P2]
      rw [hX, hY]
      linear_combination this
    have hDE : 0 < (y - y') ^ 2 * (x - x') ^ 2 := mul_pos hE hD
    have : U * V = X * Y := mul_left_cancel₀ hDE.ne' key
    have s1 : X * Y ≤ X * V := mul_le_mul_of_nonneg_left hYV hX0
    have s2 : X * V < U * V := mul_lt_mul_of_pos_right hXU hV0
    linarith

/-- **Two bodies, any rates, any table: unique inside the range.** -/
theorem two_bodies_unique_in_range (G : Fin 2 → Fin 2 → ℝ) (hG : ∀ i j, 0 ≤ G i j)
    (μ : Fin 2 → ℝ) (hμ : ∀ i, 0 < μ i) (w w' : Fin 2 → ℝ)
    (h : Writes G μ w) (h' : Writes G μ w')
    (hu : ∀ i, field G w i ≤ 1) (hu' : ∀ i, field G w' i ≤ 1) : w = w' := by
  have hb := writes_no_more_than_alone G hG μ w hμ h
  have hb' := writes_no_more_than_alone G hG μ w' hμ h'
  have a0 := h 0
  have a1 := h 1
  have b0 := h' 0
  have b1 := h' 1
  have ex := field_zero G w
  have ey := field_one G w
  have ex' := field_zero G w'
  have ey' := field_one G w'
  -- x = field at body 0 (= g·w 1), y = field at body 1 (= h·w 0)
  have := two_fixed_unique (G 1 0 * μ 0) (G 0 1 * μ 1)
    (field G w 0) (field G w 1) (field G w' 0) (field G w' 1)
    (hb 0).2.2 (hu 0) (hb 1).2.2 (hu 1) (hb' 0).2.2 (hu' 0) (hb' 1).2.2 (hu' 1)
    (by rw [ey, ← a0]; ring) (by rw [ex, ← a1]; ring)
    (by rw [ey', ← b0]; ring) (by rw [ex', ← b1]; ring)
  obtain ⟨hx, hy⟩ := this
  have hw1 : w 0 = w' 0 := by
    have p0 := a0
    have q0 := b0
    rw [hx] at p0
    have hp : 0 < (1 + field G w' 0) ^ 2 := by nlinarith [(hb' 0).2.2]
    have : (w 0 - w' 0) * (1 + field G w' 0) ^ 2 = 0 := by linear_combination p0 - q0
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · exact absurd h0 hp.ne'
  have hw2 : w 1 = w' 1 := by
    have p1 := a1
    have q1 := b1
    rw [hy] at p1
    have hp : 0 < (1 + field G w' 1) ^ 2 := by nlinarith [(hb' 1).2.2]
    have : (w 1 - w' 1) * (1 + field G w' 1) ^ 2 = 0 := by linear_combination p1 - q1
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · exact absurd h0 hp.ne'
  funext i; fin_cases i
  · exact hw1
  · exact hw2

/-- **The corner.** Both fields equal to one is a solution exactly when `h μ₀ = 4` and
`g μ₁ = 4`; then, by `two_bodies_unique_in_range`, it is the only one in range. -/
theorem corner_iff (a b : ℝ) :
    (∃ x y : ℝ, x = 1 ∧ y = 1 ∧ y * (1 + x) ^ 2 = a ∧ x * (1 + y) ^ 2 = b) ↔ a = 4 ∧ b = 4 := by
  constructor
  · rintro ⟨x, y, rfl, rfl, h1, h2⟩; constructor <;> linarith
  · rintro ⟨rfl, rfl⟩; exact ⟨1, 1, rfl, rfl, by norm_num, by norm_num⟩

/-- **Necessary for a solution in range**: `h μ₀ ≤ 4` and `g μ₁ ≤ 4`. -/
theorem rate_le_four (G : Fin 2 → Fin 2 → ℝ) (hG : ∀ i j, 0 ≤ G i j)
    (μ : Fin 2 → ℝ) (hμ : ∀ i, 0 < μ i) (w : Fin 2 → ℝ) (h : Writes G μ w)
    (hu : ∀ i, field G w i ≤ 1) : G 1 0 * μ 0 ≤ 4 ∧ G 0 1 * μ 1 ≤ 4 := by
  have hb := writes_no_more_than_alone G hG μ w hμ h
  have a0 := h 0
  have a1 := h 1
  have ex := field_zero G w
  have ey := field_one G w
  have h0 := (hb 0).2.2
  have h1 := (hb 1).2.2
  have u0 := hu 0
  have u1 := hu 1
  constructor
  · have : G 1 0 * μ 0 = field G w 1 * (1 + field G w 0) ^ 2 := by rw [ey, ← a0]; ring
    rw [this]; nlinarith [(hb 1).2.2, mul_nonneg h1 (sub_nonneg.2 u0), mul_nonneg h0 h1]
  · have : G 0 1 * μ 1 = field G w 0 * (1 + field G w 1) ^ 2 := by rw [ex, ← a1]; ring
    rw [this]; nlinarith [mul_nonneg h1 h0, mul_nonneg h0 (sub_nonneg.2 u1)]

/-- **Each field is at most `G` times the other body's own rate.** -/
theorem field_le_rate (G : Fin 2 → Fin 2 → ℝ) (hG : ∀ i j, 0 ≤ G i j)
    (μ : Fin 2 → ℝ) (hμ : ∀ i, 0 < μ i) (w : Fin 2 → ℝ) (h : Writes G μ w) :
    field G w 0 ≤ G 0 1 * μ 1 ∧ field G w 1 ≤ G 1 0 * μ 0 := by
  have hb := writes_no_more_than_alone G hG μ w hμ h
  rw [field_zero, field_one]
  exact ⟨mul_le_mul_of_nonneg_left (hb 1).2.1 (hG 0 1),
    mul_le_mul_of_nonneg_left (hb 0).2.1 (hG 1 0)⟩

/-- **Weak coupling is in range**: if `g μ₁ ≤ 1` and `h μ₀ ≤ 1`, the solution (which exists, by
`exists_writings`) has both fields at most 1. -/
theorem in_range_of_weak (G : Fin 2 → Fin 2 → ℝ) (hG : ∀ i j, 0 ≤ G i j)
    (hsymm : ∀ i j, G i j = G j i) (μ : Fin 2 → ℝ) (hμ : ∀ i, 0 < μ i)
    (h0 : G 0 1 * μ 1 ≤ 1) (h1 : G 1 0 * μ 0 ≤ 1) :
    ∃ w, Writes G μ w ∧ ∀ i, field G w i ≤ 1 := by
  obtain ⟨w, hw⟩ := exists_writings G hG hsymm μ hμ
  refine ⟨w, hw, fun i => ?_⟩
  have := field_le_rate G hG μ hμ w hw
  fin_cases i
  · exact this.1.trans h0
  · exact this.2.trans h1

/-- **Equal bodies: the threshold is `k μ = 4`.** Two bodies of the same rate `μ`, field `k`
each way: a solution with both fields at most 1 exists if and only if `k μ ≤ 4`. -/
theorem equal_bodies_threshold (k μ : ℝ) (hk : 0 < k) (hμ : 0 < μ) :
    (∃ w : Fin 2 → ℝ, Writes (fun _ _ => k) (fun _ => μ) w ∧
        ∀ i, field (fun _ _ => k) w i ≤ 1) ↔ k * μ ≤ 4 := by
  constructor
  · rintro ⟨w, hw, hu⟩
    have := rate_le_four (fun _ _ => k) (fun _ _ => hk.le) (fun _ => μ) (fun _ => hμ) w hw hu
    exact this.1
  · intro hkm
    -- the even solution: x with x (1 + x)^2 = k μ, 0 ≤ x ≤ 1, by the intermediate value theorem
    have hcont : ContinuousOn (fun x : ℝ => x * (1 + x) ^ 2) (Set.Icc 0 1) := by fun_prop
    have hmem : k * μ ∈ Set.Icc ((fun x : ℝ => x * (1 + x) ^ 2) 0)
        ((fun x : ℝ => x * (1 + x) ^ 2) 1) := by
      simp only; constructor <;> norm_num <;> nlinarith [mul_pos hk hμ]
    obtain ⟨x, ⟨hx0, hx1⟩, hx⟩ := intermediate_value_Icc (by norm_num) hcont hmem
    simp only at hx
    refine ⟨fun _ => μ / (1 + x) ^ 2, ?_, ?_⟩
    · have hp : (1 + x) ≠ 0 := by linarith
      have hf : field (fun _ _ : Fin 2 => k) (fun _ : Fin 2 => μ / (1 + x) ^ 2) = fun _ => x := by
        refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
        · rw [field_zero]
          show k * (μ / (1 + x) ^ 2) = x
          field_simp; linarith
        · rw [field_one]
          show k * (μ / (1 + x) ^ 2) = x
          field_simp; linarith
      intro i
      rw [hf]
      field_simp
    · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · rw [field_zero]
        show k * (μ / (1 + x) ^ 2) ≤ 1
        have hp : (1 + x) ≠ 0 := by linarith
        have : k * (μ / (1 + x) ^ 2) = x := by field_simp; linarith
        linarith
      · rw [field_one]
        show k * (μ / (1 + x) ^ 2) ≤ 1
        have hp : (1 + x) ≠ 0 := by linarith
        have : k * (μ / (1 + x) ^ 2) = x := by field_simp; linarith
        linarith

/-- **The old counterexample, in these terms**: both of its solutions have a field above 1. -/
theorem second_solutions_beyond_horizon :
    let G : Fin 2 → Fin 2 → ℝ := fun _ _ => 1 / 2
    (¬ ∀ i, field G ![1, 4] i ≤ 1) ∧ (¬ ∀ i, field G ![4, 1] i ≤ 1) := by
  intro G
  constructor
  · intro h
    have := h 0
    simp [G, field_zero] at this
    norm_num at this
  · intro h
    have := h 1
    simp [G, field_one] at this
    norm_num at this

end TopDown.Statics.Bodies.TwoBodiesInRange
