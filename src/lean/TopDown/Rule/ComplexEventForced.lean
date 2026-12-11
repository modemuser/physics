import Mathlib
import TopDown.Rule.FourLinks

/-!
# The event for turning (complex) amounts (BOT-014) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-014
**Shows:**
- `U_eq_conj_self`: unitary plus involution gives `Uᴴ = U` (Hermitian), for any square matrix.
- `complex_event_forced`: the correct classification. Every such `U` is `eventC w` or `-eventC w` for one `w` with `|w| = 1`, where `eventC w = (1/√2)[[1, conj w],[w, -1]]`.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Proven (TopDown/Rule/ComplexEventForced): the forced form for turning amounts is eventC w or its negative, |w|=1; w is a gauge (D H D^-1, D = diag(1,w)); w=1 is the real event (FourLinks.meet over sqrt2); the first-worded brief (without.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Rule.ComplexEventForced

open Matrix Complex

/-- The forced complex event with its free phase `w`: `(1/√2) [[1, conj w], [w, -1]]`. -/
noncomputable def eventC (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • !![1, star w; w, -1]

private lemma s_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)

private lemma k_sq : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 1 / 2 := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h' : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast h
  have h0 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast s_pos.ne'
  field_simp
  linear_combination (-1) * h'

private lemma w_conj (w : ℂ) (hw : ‖w‖ = 1) : w * (starRingEnd ℂ) w = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; simp

/-- Unitary plus involution gives Hermitian. -/
theorem U_eq_conj_self {n : Type} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (hu : Uᴴ * U = 1) (hi : U * U = 1) : Uᴴ = U := by
  calc Uᴴ = Uᴴ * (U * U) := by rw [hi, Matrix.mul_one]
    _ = (Uᴴ * U) * U := by rw [Matrix.mul_assoc]
    _ = U := by rw [hu, Matrix.one_mul]

/-- The converse: `eventC w` (for `|w| = 1`) is unitary, an involution, of trace zero, with all
entries of modulus `1/√2`. -/
theorem eventC_ok (w : ℂ) (hw : ‖w‖ = 1) :
    (eventC w)ᴴ * eventC w = 1 ∧ eventC w * eventC w = 1 ∧ (eventC w).trace = 0 ∧
      ∀ i j, ‖eventC w i j‖ = 1 / Real.sqrt 2 := by
  have hk := k_sq
  have hww := w_conj w hw
  have hww' : (starRingEnd ℂ) w * w = 1 := by rw [mul_comm]; exact hww
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [eventC, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
      first | ring1 | linear_combination 2 * hk + (((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹) * hww
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [eventC, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | ring1 | linear_combination 2 * hk + (((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹) * hww
  · simp [eventC, Matrix.trace, Fin.sum_univ_two]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [eventC, hw, Real.sqrt_nonneg]

private lemma k_mul : ((Real.sqrt 2 : ℂ))⁻¹ * (Real.sqrt 2 : ℂ) = 1 := by
  have h0 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast s_pos.ne'
  field_simp

/-- A real number whose square is `1/2` is `±1/√2`. -/
private lemma re_pm (x : ℝ) (hx : x ^ 2 = 1 / 2) : x = 1 / Real.sqrt 2 ∨ x = -(1 / Real.sqrt 2) := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2 : x ^ 2 = (1 / Real.sqrt 2) ^ 2 := by rw [hx, div_pow, h]; norm_num
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h2

/-- **The forced complex event.** A 2x2 complex matrix that is unitary, an involution, of trace
zero and with all entries of modulus `1/√2` is `eventC w` or `-eventC w` for some `|w| = 1`. -/
theorem complex_event_forced (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hu : Uᴴ * U = 1) (hi : U * U = 1) (ht : U.trace = 0)
    (hm : ∀ i j, ‖U i j‖ = 1 / Real.sqrt 2) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ (U = eventC w ∨ U = -eventC w) := by
  have hH := U_eq_conj_self U hu hi
  have h00 : star (U 0 0) = U 0 0 := by
    have := congrFun (congrFun hH 0) 0; simpa [Matrix.conjTranspose_apply] using this
  have h01 : star (U 1 0) = U 0 1 := by
    have := congrFun (congrFun hH 0) 1; simpa [Matrix.conjTranspose_apply] using this
  have h10 : star (U 0 1) = U 1 0 := by
    have := congrFun (congrFun hH 1) 0; simpa [Matrix.conjTranspose_apply] using this
  have htr : U 0 0 + U 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using ht
  have hs0 : Real.sqrt 2 ≠ 0 := s_pos.ne'
  have hk1 := k_mul
  have hnorm : ‖(Real.sqrt 2 : ℂ)‖ = Real.sqrt 2 := by simp
  -- the (0,0) entry is real
  have hre : U 0 0 = ((U 0 0).re : ℂ) := by
    apply Complex.ext
    · simp
    · have := congrArg Complex.im h00
      simp at this; simp; linarith
  have hsq : (U 0 0).re ^ 2 = 1 / 2 := by
    have h1 := hm 0 0
    have h2 : ‖U 0 0‖ ^ 2 = 1 / 2 := by
      rw [h1, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [Complex.sq_norm, Complex.normSq_apply] at h2
    have : (U 0 0).im = 0 := by
      have := congrArg Complex.im h00
      simp at this; linarith
    rw [this] at h2; nlinarith
  have hc : ‖U 1 0‖ = 1 / Real.sqrt 2 := hm 1 0
  have hwn : ‖(Real.sqrt 2 : ℂ) * U 1 0‖ = 1 := by
    rw [norm_mul, hnorm, hc]; field_simp
  rcases re_pm _ hsq with hp | hn
  · refine ⟨(Real.sqrt 2 : ℂ) * U 1 0, hwn, Or.inl ?_⟩
    have ha : U 0 0 = ((Real.sqrt 2 : ℂ))⁻¹ := by rw [hre, hp]; simp
    have hd : U 1 1 = -((Real.sqrt 2 : ℂ))⁻¹ := by linear_combination htr - ha
    have hb : U 0 1 = star (U 1 0) := h01.symm
    ext i j; fin_cases i <;> fin_cases j <;> simp [eventC]
    · exact ha
    · exact hb
    · exact hd
  · refine ⟨-((Real.sqrt 2 : ℂ) * U 1 0), by rw [norm_neg]; exact hwn, Or.inr ?_⟩
    have ha : U 0 0 = -((Real.sqrt 2 : ℂ))⁻¹ := by rw [hre, hn]; simp
    have hd : U 1 1 = ((Real.sqrt 2 : ℂ))⁻¹ := by linear_combination htr - ha
    have hb : U 0 1 = star (U 1 0) := h01.symm
    ext i j; fin_cases i <;> fin_cases j <;> simp [eventC]
    · exact ha
    · exact hb
    · exact hd

/-- The free phase is a gauge: `eventC w = D H D⁻¹` with `D = diag(1, w)`, `H` the real event. -/
theorem eventC_eq_gauge (w : ℂ) (hw : ‖w‖ = 1) :
    eventC w = !![1, 0; 0, w] * eventC 1 * !![1, 0; 0, star w] := by
  have hww := w_conj w hw
  ext i j; fin_cases i <;> fin_cases j <;> simp [eventC, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals first | ring1 | linear_combination (-((Real.sqrt 2 : ℂ))⁻¹) * hww

/-- The real case: `w = 1` is `FourLinks.meet` over `√2`. -/
theorem eventC_one_is_meet (x y : ℝ) :
    (eventC 1 *ᵥ ![(x : ℂ), (y : ℂ)]) 0 = (((FourLinks.meet (x, y)).1 / Real.sqrt 2 : ℝ) : ℂ) ∧
    (eventC 1 *ᵥ ![(x : ℂ), (y : ℂ)]) 1 = (((FourLinks.meet (x, y)).2 / Real.sqrt 2 : ℝ) : ℂ) := by
  simp [eventC, FourLinks.meet, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  constructor <;> ring

/-- **The brief's wording is false.** `-H` meets all the conditions but is not of the form
`D H D⁻¹`: a diagonal conjugation leaves the diagonal entries alone, and `-H` has `-1/√2` where
`H` has `1/√2`. -/
theorem minus_H_not_gauged :
    ∀ w : ℂ, ‖w‖ = 1 → -eventC 1 ≠ !![1, 0; 0, w] * eventC 1 * !![1, 0; 0, star w] := by
  intro w hw h
  have := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, eventC] at this
  have hk0 : ((Real.sqrt 2 : ℂ))⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast s_pos.ne')
  exact hk0 (by linear_combination (-1 / 2 : ℂ) * this)

end TopDown.Rule.ComplexEventForced
