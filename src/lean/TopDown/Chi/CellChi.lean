import TopDown.Cosmos.SwellingWorld

/-!
# A cell is a χ (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-068, PRJ-004, STA-013
**Shows:**
- Formalises top-down statements including chi_det, chi_eigen, chi_trace, chi_boost, chi_clock, ruler_is_two_chi.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Chi.CellChi

open Matrix TopDown.Cosmos.SwellingWorld

/-- A cell's χ: bits on the diagonal, ticks off it. -/
def chi (τ η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![η, τ; τ, η]

/-- The kept number. -/
theorem chi_det (τ η : ℝ) : (chi τ η).det = η ^ 2 - τ ^ 2 := by
  simp [chi, det_fin_two]; ring

/-- The two own values: the budget and the field's count. -/
theorem chi_eigen (τ η : ℝ) :
    (chi τ η).mulVec ![1, 1] = (η + τ) • ![1, 1] ∧ (chi τ η).mulVec ![1, -1] = (η - τ) • ![1, -1] := by
  constructor <;> ext i <;> fin_cases i <;> simp [chi, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- The trace is twice the bits. -/
theorem chi_trace (τ η : ℝ) : (chi τ η).trace = 2 * η := by
  simp [chi, trace, Fin.sum_univ_two]; ring

/-- The swelling's boost is a multiplication. -/
theorem chi_boost (φ τ η : ℝ) :
    chi (Real.sinh φ) (Real.cosh φ) * chi τ η = chi (boostT φ τ η) (boostE φ τ η) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [chi, boostT, boostE, mul_apply, Fin.sum_univ_two] <;> ring

/-- The clock: off the diagonal over on it. -/
theorem chi_clock (τ η : ℝ) : chi τ η 0 1 / chi τ η 0 0 = τ / η := by simp [chi]

/-- **The ruler is two χ meeting.** -/
theorem ruler_is_two_chi (α ω : ℝ) :
    (kroneckerMap (· * ·) (chi α ω) (chi α ω)).trace = (2 * ω) ^ 2 := by
  rw [trace_kronecker, chi_trace]; ring

/-- **The ruler along a link** between two cells. -/
theorem link_ruler (τ₁ η₁ τ₂ η₂ : ℝ) :
    (kroneckerMap (· * ·) (chi τ₁ η₁) (chi τ₂ η₂)).trace = 4 * η₁ * η₂ := by
  rw [trace_kronecker, chi_trace, chi_trace]; ring

/-- **Heat is two χ.** -/
theorem heat_is_two_chi (τ η μτ μη : ℝ) :
    chi τ η * (chi μτ μη).adjugate = chi (τ * μη - η * μτ) (η * μη - τ * μτ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [chi, adjugate_fin_two, mul_apply, Fin.sum_univ_two] <;> ring

/-! ## Two tables, an eighth of a turn apart -/

/-- The turn by an eighth, with its stretch by `√2` left in (so that no root is needed):
`turn8 * turn8ᵀ` is twice the unit table. -/
def turn8 : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 1, 1]

/-- It is a turn (with the stretch): its product with its transpose is twice the unit table. -/
theorem turn8_is_turn : turn8 * turn8.transpose = !![2, 0; 0, 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [turn8, mul_apply, Fin.sum_univ_two, transpose_apply] <;> norm_num

/-- The table of the shares, turned by an eighth: the budget on the diagonal, the field off it. -/
theorem turned_shares (α ω : ℝ) :
    turn8 * !![α, 0; 0, ω] * turn8.transpose
      = !![α + ω, α - ω; α - ω, α + ω] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [turn8, mul_apply, Fin.sum_univ_two, transpose_apply] <;> ring

/-- The table of the budget and the field, turned by an eighth, is twice the cell's χ. -/
theorem turned_budget_field (τ η : ℝ) :
    turn8 * !![η + τ, 0; 0, η - τ] * turn8.transpose = (2 : ℝ) • chi τ η := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [turn8, chi, mul_apply, Fin.sum_univ_two, transpose_apply] <;> ring

/-- Each pair is the other's in-between. -/
theorem sum_diff_twice (τ η : ℝ) :
    (η + τ) + (η - τ) = 2 * η ∧ (η + τ) - (η - τ) = 2 * τ := by constructor <;> ring

/-- The determinant of each is the difference of squares of the other. -/
theorem det_dual (τ η : ℝ) :
    τ * η = ((η + τ) ^ 2 - (η - τ) ^ 2) / 4 ∧ (η + τ) * (η - τ) = η ^ 2 - τ ^ 2 := by
  constructor <;> ring

/-! ## A cell's chronon and its dual

The older papers (the dynamic and the reading paper, `ChiAlgebra.chronon_det`) write a chronon as
`χ = t·1 + x⃗·σ⃗`, and a cell's shares as its two own values, `t − x` and `t + x`. The table
`chi` above is its dual: what is a part of the one is an own value of the other. -/

/-- The cell's chronon has `t` half the budget and `x` half the field; its own values are the
ticks and the bits. -/
theorem chronon_of_cell (τ η : ℝ) :
    (τ + η) / 2 - (η - τ) / 2 = τ ∧ (τ + η) / 2 + (η - τ) / 2 = η := by constructor <;> ring

/-- **Dual:** the parts of `chi` are the own values of the cell's chronon, and its own values are
twice the chronon's parts. -/
theorem dual_parts (τ η : ℝ) :
    η + τ = 2 * ((τ + η) / 2) ∧ η - τ = 2 * ((η - τ) / 2) := by constructor <;> ring

/-- The determinant of each is four times, or a quarter of, the product of the other's parts. -/
theorem dual_det (τ η : ℝ) :
    ((τ + η) / 2) ^ 2 - ((η - τ) / 2) ^ 2 = τ * η ∧
      η ^ 2 - τ ^ 2 = 4 * (((τ + η) / 2) * ((η - τ) / 2)) := by constructor <;> ring

/-- **The coherence is the chronon's other two directions.** With the coherence `c = cr + i ci`
off the diagonal, the determinant `α ω − |c|²` is `t² − |x⃗|²` with `x⃗ = (cr, ci, (ω − α)/2)`. -/
theorem coherence_three (α ω cr ci : ℝ) :
    α * ω - (cr ^ 2 + ci ^ 2) = ((α + ω) / 2) ^ 2 - (cr ^ 2 + ci ^ 2 + ((ω - α) / 2) ^ 2) := by ring

/-- **The mirror between the two hands** swaps ticks and bits: the chronon keeps `t` and its
direction is reversed; the determinant of the dual changes sign. -/
theorem mirror_reverses (τ η : ℝ) :
    (η + τ) / 2 = (τ + η) / 2 ∧ (τ - η) / 2 = -((η - τ) / 2) ∧ τ ^ 2 - η ^ 2 = -(η ^ 2 - τ ^ 2) := by
  refine ⟨by ring, by ring, by ring⟩

/-! ## The same in three dresses

With the
budget one, write `u` for the field: `α = (1 − u)/2`, `ω = (1 + u)/2`. -/

/-- Clock, ruler and their product in the field `u`. -/
theorem dress_clock_ruler (u : ℝ) (h : 1 + u ≠ 0) :
    ((1 - u) / 2) / ((1 + u) / 2) = (1 - u) / (1 + u) ∧ (2 * ((1 + u) / 2)) ^ 2 = (1 + u) ^ 2 ∧
      4 * ((1 - u) / 2) * ((1 + u) / 2) = 1 - u ^ 2 ∧
      (1 - u) / (1 + u) * (1 + u) ^ 2 = 1 - u ^ 2 := by
  refine ⟨by field_simp, by ring, by ring, by field_simp; ring⟩

/-- The steps light needs for a cell, ruler over clock. -/
theorem dress_light (u : ℝ) (h : 1 + u ≠ 0) (h' : 1 - u ≠ 0) :
    (1 + u) ^ 2 / ((1 - u) / (1 + u)) = (1 + u) ^ 3 / (1 - u) := by
  field_simp

/-- The entropy of a cell in the field `u`. -/
theorem dress_entropy (u : ℝ) :
    Real.log (2 * ((1 + u) / 2)) - (1 + u) / 2 + 1 / 2 = Real.log (1 + u) - u / 2 := by
  have : 2 * ((1 + u) / 2) = 1 + u := by ring
  rw [this]; ring

/-- Back from Einstein's clock to the field. -/
theorem dress_back (u N : ℝ) (h : 1 + u ≠ 0) (hN : N = (1 - u) / (1 + u)) :
    u = (1 - N) / (1 + N) := by
  have h2 : 1 + N = 2 / (1 + u) := by rw [hN]; field_simp; ring
  have h3 : 1 - N = 2 * u / (1 + u) := by rw [hN]; field_simp; ring
  rw [h2, h3]; field_simp

/-- The pull in the field `u`: `dω = du/2`. -/
theorem dress_pull (u du : ℝ) (h1 : 1 - u ≠ 0) (h2 : 1 + u ≠ 0) :
    du / 2 / ((1 - u) / 2 * ((1 + u) / 2)) = 2 * du / (1 - u ^ 2) := by
  have h3 : 1 - u ^ 2 ≠ 0 := by
    have : 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
    rw [this]; exact mul_ne_zero h1 h2
  field_simp
  ring

/-! ## Three directions -/

/-- **A boost along `n` keeps `η² − τ⃗·τ⃗`.** `a = n·τ⃗`, `T = τ⃗·τ⃗`, `n·n = 1`. The bits become
`cosh φ η + sinh φ a`; the ticks gain `c n` with `c = (cosh φ − 1) a + sinh φ η`, so
`τ⃗'·τ⃗' = T + 2 c a + c²`. -/
theorem boost3_det (φ η a T : ℝ) :
    (Real.cosh φ * η + Real.sinh φ * a) ^ 2
        - (T + 2 * ((Real.cosh φ - 1) * a + Real.sinh φ * η) * a
            + ((Real.cosh φ - 1) * a + Real.sinh φ * η) ^ 2)
      = η ^ 2 - T := by
  linear_combination (η ^ 2 - a ^ 2) * Real.cosh_sq φ

/-- If the ticks point along `n` (`a = t`), it is the cell's boost. -/
theorem boost3_along (φ t η : ℝ) :
    Real.cosh φ * η + Real.sinh φ * t = boostE φ t η ∧
      t + ((Real.cosh φ - 1) * t + Real.sinh φ * η) = boostT φ t η := by
  unfold boostT boostE; constructor <;> ring

/-- Ticks along the boost: the budget grows by `e^φ`. -/
theorem front_link (φ t η : ℝ) :
    (Real.cosh φ * η + Real.sinh φ * t) + (t + ((Real.cosh φ - 1) * t + Real.sinh φ * η))
      = Real.exp φ * (η + t) := by
  rw [← Real.cosh_add_sinh]; ring

/-- Ticks against the boost (`a = −t`): the budget shrinks by `e^{−φ}`. The ticks left are
`cosh φ t − sinh φ η` against `n`. -/
theorem back_link (φ t η : ℝ) :
    (Real.cosh φ * η + Real.sinh φ * (-t)) + (Real.cosh φ * t - Real.sinh φ * η)
      = Real.exp (-φ) * (η + t) := by
  rw [← Real.cosh_sub_sinh]; ring

/-- The swelling: every link boosted along itself. -/
theorem swelling_is_even (φ B : ℝ) : (Real.exp φ * B + Real.exp φ * B) / 2 = Real.exp φ * B := by ring

/-- **Motion:** four links forward, four back. Their mean and the drift. -/
theorem motion_is_odd (φ : ℝ) :
    (4 * Real.exp φ + 4 * Real.exp (-φ)) / 8 = Real.cosh φ ∧
      (4 * Real.exp φ * 1 + 4 * Real.exp (-φ) * (-1)) / (4 * Real.exp φ + 4 * Real.exp (-φ))
        = Real.tanh φ := by
  have hc : Real.cosh φ ≠ 0 := (Real.cosh_pos φ).ne'
  constructor
  · rw [Real.cosh_eq]; ring
  · rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have h2 : Real.exp φ + Real.exp (-φ) ≠ 0 := by positivity
    field_simp
    ring

/-- **More arrives from the front.** -/
theorem more_from_the_front (φ : ℝ) :
    (1 + Real.tanh φ) / (1 - Real.tanh φ) = Real.exp (2 * φ) := by
  have hc : Real.cosh φ ≠ 0 := (Real.cosh_pos φ).ne'
  have hm : Real.cosh φ - Real.sinh φ ≠ 0 := by
    rw [Real.cosh_sub_sinh]; exact (Real.exp_pos _).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  have e : (1 + Real.sinh φ / Real.cosh φ) / (1 - Real.sinh φ / Real.cosh φ)
      = (Real.cosh φ + Real.sinh φ) / (Real.cosh φ - Real.sinh φ) := by
    field_simp
  rw [e, Real.cosh_add_sinh, Real.cosh_sub_sinh, ← Real.exp_sub]
  congr 1; ring

/-! ## Without a lattice -/

section Net

variable {ι : Type*} (S : Finset ι) (η : ι → ℝ) (v : ι → Fin 3 → ℝ) (n : Fin 3 → ℝ) (φ : ℝ)

/-- Bits after a boost along `n`, link by link, add to the boost of the sum. -/
theorem net_boost_bits :
    ∑ i ∈ S, (Real.cosh φ * η i + Real.sinh φ * (n ⬝ᵥ v i))
      = Real.cosh φ * ∑ i ∈ S, η i + Real.sinh φ * (n ⬝ᵥ ∑ i ∈ S, v i) := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, dotProduct_sum]

/-- Ticks after a boost along `n`, link by link, add to the boost of the sum. -/
theorem net_boost_ticks :
    ∑ i ∈ S, (v i + ((Real.cosh φ - 1) * (n ⬝ᵥ v i) + Real.sinh φ * η i) • n)
      = ∑ i ∈ S, v i
        + ((Real.cosh φ - 1) * (n ⬝ᵥ ∑ i ∈ S, v i) + Real.sinh φ * ∑ i ∈ S, η i) • n := by
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, dotProduct_sum]

/-- **From rest to motion, for any links.** -/
theorem net_rest_to_motion (hrest : ∑ i ∈ S, v i = 0) :
    ∑ i ∈ S, (Real.cosh φ * η i + Real.sinh φ * (n ⬝ᵥ v i)) = Real.cosh φ * ∑ i ∈ S, η i ∧
      ∑ i ∈ S, (v i + ((Real.cosh φ - 1) * (n ⬝ᵥ v i) + Real.sinh φ * η i) • n)
        = (Real.sinh φ * ∑ i ∈ S, η i) • n := by
  rw [net_boost_bits, net_boost_ticks, hrest]
  simp

end Net

/-- A far link at the cosine `c` to the boost: bits and ticks alike (`t`), `a = c t`, `T = t²`.
The ticks squared after the boost are the bits squared after it, so the budget is twice the bits:
`(cosh φ + c sinh φ)` times what it was. -/
theorem net_link_far (φ t c : ℝ) :
    t ^ 2 + 2 * ((Real.cosh φ - 1) * (c * t) + Real.sinh φ * t) * (c * t)
        + ((Real.cosh φ - 1) * (c * t) + Real.sinh φ * t) ^ 2
      = (Real.cosh φ * t + Real.sinh φ * (c * t)) ^ 2 ∧
      2 * (Real.cosh φ * t + Real.sinh φ * (c * t)) = (Real.cosh φ + c * Real.sinh φ) * (2 * t) := by
  refine ⟨?_, by ring⟩
  have := boost3_det φ t (c * t) (t ^ 2)
  linarith

/-! ## What moves a body -/

/-- The two imbalances add to the slope of the bits over the product of the shares. -/
theorem pull_two_imbalances (α ω dα dω : ℝ) (hα : α ≠ 0) (hω : ω ≠ 0) (hb : α + ω = 1)
    (hd : dα = -dω) : -dα / α + dω / ω = dω / (α * ω) := by
  rw [hd]; field_simp
  rw [add_comm ω α, hb, mul_one]

/-- The ticks' part over the bits' part. -/
theorem pull_halves (α ω dα dω : ℝ) (hα : α ≠ 0) (hω : ω ≠ 0) (hdω : dω ≠ 0) (hd : dα = -dω) :
    (-dα / α) / (dω / ω) = ω / α := by
  rw [hd]; field_simp

/-- **Newton's pull.** With `u = M/2r` the slope of the bits is `M/(4r²)`. -/
theorem pull_one_body (M r u : ℝ) (hr : r ≠ 0) (h1 : 1 - u ≠ 0) (h2 : 1 + u ≠ 0) :
    M / (4 * r ^ 2) / ((1 - u) / 2 * ((1 + u) / 2)) = M / (r ^ 2 * (1 - u ^ 2)) := by
  have h3 : 1 - u ^ 2 ≠ 0 := by
    have : 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
    rw [this]; exact mul_ne_zero h1 h2
  field_simp
  ring

/-- Kepler's third law for a circle. -/
theorem kepler_turn (M r v T : ℝ) (hM : M ≠ 0) (hr : r ≠ 0) (_hv : v ≠ 0) (h1 : v ^ 2 = M / r)
    (h2 : T = 2 * Real.pi * r / v) : T ^ 2 = 4 * Real.pi ^ 2 * r ^ 3 / M := by
  rw [h2, div_pow, h1]
  field_simp
  ring

end TopDown.Chi.CellChi
