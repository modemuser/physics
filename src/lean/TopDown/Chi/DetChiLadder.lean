import Mathlib
import TopDown.Chi.CellChi
import TopDown.Chi.ManyChi
import TopDown.Chi.ChiAlgebra
import TopDown.Body.MovingParts

/-!
# The ladder from χ to ρ, levels 1 and 2: the determinant `αω − |c|²` (BOT-153) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-340
**Shows:**
- `chiH_hermitian`, `det_chiH`: `chiH α ω c` is Hermitian and `det = αω − |c|²`.
- `det_interval`, `det_is_det4`: with `α = t − z`, `ω = t + z` (the map's convention, `CellChi`: `t = (α+ω)/2`, ticks `α` and bits `ω`) and `c = x + iy`, `det = t² − x² − y² − z²`, which is `ManyChi.det4 t ![x, y, z]`.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Chi.DetChiLadder

open Matrix Complex TopDown.Body.MovingParts TopDown.Horizon.WallSendsBack

/-- `[[α, c], [c*, ω]]`: the shares on the diagonal, how the parts hang together off it. -/
noncomputable def chiH (α ω : ℝ) (c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(α : ℂ), c; star c, (ω : ℂ)]

theorem chiH_hermitian (α ω : ℝ) (c : ℂ) : (chiH α ω c).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  fin_cases i <;> fin_cases j <;> simp [chiH, Matrix.conjTranspose_apply]

/-- **Level 1:** `det χ = αω − |c|²`. -/
theorem det_chiH (α ω : ℝ) (c : ℂ) :
    (chiH α ω c).det = ((α * ω - normSq c : ℝ) : ℂ) := by
  rw [chiH, Matrix.det_fin_two_of, Complex.star_def, Complex.mul_conj]
  push_cast; ring

/-- **The interval:** `α = t − z`, `ω = t + z`, `c = x + iy` gives `t² − x² − y² − z²`. -/
theorem det_interval (t x y z : ℝ) :
    (chiH (t - z) (t + z) ⟨x, y⟩).det = ((t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 : ℝ) : ℂ) := by
  rw [det_chiH, Complex.normSq_mk]; congr 1; ring

/-- the same as the map's `ManyChi.det4` -/
theorem det_is_det4 (t x y z : ℝ) :
    (chiH (t - z) (t + z) ⟨x, y⟩).det = ((TopDown.Chi.ManyChi.det4 t ![x, y, z] : ℝ) : ℂ) := by
  rw [det_interval]
  simp [TopDown.Chi.ManyChi.det4, TopDown.Chi.ManyChi.dot, Fin.sum_univ_three]
  ring

/-! ### Level 1 for the plane wave of `MovingParts` -/

/-- the χ of a pair of parts `(F, G)`: shares on the diagonal, half the meeting off it -/
noncomputable def waveChi (F G : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  chiH (fShare F G) (bShare F G) ((starRingEnd ℂ) F * G / ((normSq F + normSq G : ℝ) : ℂ))

theorem wave_det_zero (F G : ℂ) (hne : F ≠ 0 ∨ G ≠ 0) : (waveChi F G).det = 0 := by
  have hT := (tot_pos F G hne).ne'
  unfold waveChi
  rw [det_chiH]
  have : fShare F G * bShare F G - normSq ((starRingEnd ℂ) F * G / ((normSq F + normSq G : ℝ) : ℂ)) = 0 := by
    rw [map_div₀, map_mul, Complex.normSq_conj, Complex.normSq_ofReal]
    unfold fShare bShare
    field_simp
    ring
  rw [this]; simp

section wave
variable {m k : ℝ}

/-- for the plane wave: diagonal `(1 ± v)/2`, off-diagonal `(sin m/(2 sin E)) e^{ik}` -/
theorem wave_parts (hm0 : 0 < m) (hm1 : m < Real.pi / 2) (F G : ℂ)
    (h : Stationary m k (energy m k) F G) (hne : F ≠ 0 ∨ G ≠ 0) :
    fShare F G = (1 + speed m k) / 2 ∧ bShare F G = (1 - speed m k) / 2 ∧
    (starRingEnd ℂ) F * G / ((normSq F + normSq G : ℝ) : ℂ)
      = ((Real.sin m / Real.sin (energy m k) / 2 : ℝ) : ℂ) * cexp ((k : ℂ) * I) := by
  refine ⟨f_eq hm0 hm1 F G h hne, b_eq hm0 hm1 F G h hne, ?_⟩
  have h2 := meeting_is_phase hm0 hm1 F G h hne
  have hT : ((normSq F + normSq G : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (tot_pos F G hne).ne'
  rw [div_eq_iff hT]
  rw [div_eq_iff hT] at h2
  push_cast at h2 ⊢
  linear_combination (1 / 2 : ℂ) * h2

/-- the four-vector is light-like: `t² = x² + y² + z²` with `t = 1/2`, `z = (b − f)/2 = −v/2`,
`x = (sin m/2 sin E) cos k`, `y = (sin m/2 sin E) sin k` -/
theorem wave_lightlike (hm0 : 0 < m) (hm1 : m < Real.pi / 2) :
    (1 / 2 : ℝ) ^ 2 = ((Real.sin m / Real.sin (energy m k) / 2) * Real.cos k) ^ 2
      + ((Real.sin m / Real.sin (energy m k) / 2) * Real.sin k) ^ 2 + (speed m k / 2) ^ 2 := by
  have h := one_sub_v_sq (k := k) hm0 hm1
  have hs := (sinE_pos hm0 hm1 (k := k)).ne'
  have hsc := Real.sin_sq_add_cos_sq k
  have : (Real.sin m / Real.sin (energy m k) / 2) ^ 2 = (1 - speed m k ^ 2) / 4 := by
    rw [h]; field_simp; ring
  nlinarith [this, hsc]

/-- the sideways part is what the diagonal's `αω = (1 − v²)/4` is short of: `fb = |c|²` -/
theorem wave_sideways_fills (hm0 : 0 < m) (hm1 : m < Real.pi / 2) (F G : ℂ)
    (h : Stationary m k (energy m k) F G) (hne : F ≠ 0 ∨ G ≠ 0) :
    fShare F G * bShare F G = (Real.sin m / Real.sin (energy m k) / 2) ^ 2 := by
  have := two_sqrt_fb_eq_sin hm0 hm1 F G h hne
  have hT := tot_pos F G hne
  have hp : 0 ≤ fShare F G * bShare F G :=
    mul_nonneg (div_nonneg (normSq_nonneg _) hT.le) (div_nonneg (normSq_nonneg _) hT.le)
  have h2 := Real.sq_sqrt hp
  have hs : √(fShare F G * bShare F G) = Real.sin m / Real.sin (energy m k) / 2 := by linarith
  rw [← hs]; exact h2.symm

/-- reading the whole meeting (twice the off-diagonal above) as `c`: `fb − 4fb = −3fb`, not nothing -/
theorem full_meeting_det (F G : ℂ) (hne : F ≠ 0 ∨ G ≠ 0) :
    (chiH (fShare F G) (bShare F G)
      (2 * ((starRingEnd ℂ) F * G / ((normSq F + normSq G : ℝ) : ℂ)))).det
      = ((-3 * (fShare F G * bShare F G) : ℝ) : ℂ) := by
  rw [det_chiH, map_mul]
  have h0 := wave_det_zero F G hne
  unfold waveChi at h0
  rw [det_chiH] at h0
  have h1 : fShare F G * bShare F G
      - normSq ((starRingEnd ℂ) F * G / ((normSq F + normSq G : ℝ) : ℂ)) = 0 := by
    exact_mod_cast h0
  have : normSq (2 : ℂ) = 4 := by simp [Complex.normSq_apply]; norm_num
  rw [this]; congr 1; linarith

end wave

/-! ### Level 2: two horizons, one grid -/

/-- what one side sees of the grid `M` -/
def gridChi (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ := M * Mᵀ

/-- **`det χ_A = (det M)²`** (the map's `ChiAlgebra.grid_det`). -/
theorem gridChi_det (M : Matrix (Fin 2) (Fin 2) ℝ) : (gridChi M).det = M.det ^ 2 :=
  TopDown.Chi.ChiAlgebra.grid_det M

/-- the trace is the sum of the squares of the four cells -/
theorem gridChi_trace (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (gridChi M).trace = M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2 := by
  simp [gridChi, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- the entries: `α = M00² + M01²`, `ω = M10² + M11²`, `c = M00 M10 + M01 M11`, and
`αω − c² = (det M)²` (level 1's determinant, on level 2's entries) -/
theorem gridChi_entries (M : Matrix (Fin 2) (Fin 2) ℝ) :
    gridChi M = !![M 0 0 ^ 2 + M 0 1 ^ 2, M 0 0 * M 1 0 + M 0 1 * M 1 1;
                   M 0 0 * M 1 0 + M 0 1 * M 1 1, M 1 0 ^ 2 + M 1 1 ^ 2] ∧
    (M 0 0 ^ 2 + M 0 1 ^ 2) * (M 1 0 ^ 2 + M 1 1 ^ 2) - (M 0 0 * M 1 0 + M 0 1 * M 1 1) ^ 2
      = M.det ^ 2 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [gridChi, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · rw [Matrix.det_fin_two]; ring

/-- the other horizon sees `Mᵀ·M`: same determinant, same trace -/
theorem gridChi_det_other (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (Mᵀ * M).det = (gridChi M).det ∧ (Mᵀ * M).trace = (gridChi M).trace := by
  constructor
  · rw [gridChi_det, Matrix.det_mul, Matrix.det_transpose]; ring
  · simp [gridChi, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    ring

/-- Bell's grid (QUA-028): cells `½cos²δ, ½sin²δ, ½sin²δ, ½cos²δ`, `δ = b − a` -/
noncomputable def bellGrid (δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos δ ^ 2 / 2, Real.sin δ ^ 2 / 2; Real.sin δ ^ 2 / 2, Real.cos δ ^ 2 / 2]

theorem bell_gridChi_det (δ : ℝ) :
    (gridChi (bellGrid δ)).det = (Real.cos (2 * δ) / 4) ^ 2 := by
  rw [gridChi_det, bellGrid, Matrix.det_fin_two_of, Real.cos_two_mul, Real.sin_sq]
  ring

theorem bell_gridChi_trace (δ : ℝ) :
    (gridChi (bellGrid δ)).trace = (1 + Real.cos (2 * δ) ^ 2) / 4 := by
  rw [gridChi_trace]
  simp only [bellGrid, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [Real.cos_two_mul, Real.sin_sq]
  ring

theorem bell_gridChi_c (δ : ℝ) :
    bellGrid δ 0 0 * bellGrid δ 1 0 + bellGrid δ 0 1 * bellGrid δ 1 1
      = Real.sin (2 * δ) ^ 2 / 8 := by
  simp only [bellGrid, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [Real.sin_two_mul]
  have := Real.sin_sq_add_cos_sq δ
  nlinarith [this]

end TopDown.Chi.DetChiLadder
