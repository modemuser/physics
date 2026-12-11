import TopDown.Horizon.HorizonShows
import TopDown.Horizon.WrittenOnWires

/-!
# What is the same from outside (WAL-122) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-132
**Shows:**
- Formalises top-down statements including same_outside_invertible, toE_mul, toE_one, inner_adjoint, same_outside_iff_turned, turn_both_ways.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.SameFromOutside

open Matrix TopDown.Body.TurnFromBounce

/-! ## A. The same from outside -/

/-- **An invertible table: the same view exactly when turned, and the turn is `M₁⁻¹·M₂`.** -/
theorem same_outside_invertible {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℂ)
    (h₁ : IsUnit M₁.det) (h : M₁ * M₁ᴴ = M₂ * M₂ᴴ) :
    M₂ = M₁ * (M₁⁻¹ * M₂) ∧ (M₁⁻¹ * M₂) * (M₁⁻¹ * M₂)ᴴ = 1 := by
  refine ⟨by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h₁, Matrix.one_mul], ?_⟩
  have hH : IsUnit M₁ᴴ.det := by rw [Matrix.det_conjTranspose]; exact h₁.star
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, Matrix.mul_assoc,
    ← Matrix.mul_assoc M₂, ← h]
  simp only [Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv _ hH, Matrix.mul_one, Matrix.nonsing_inv_mul _ h₁]

/-- A table times a table is the one map after the other. -/
private theorem toE_mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℂ) (B : Matrix (Fin m) (Fin n) ℂ) :
    toEuclideanLin (A * B) = toEuclideanLin A ∘ₗ toEuclideanLin B := by
  simp only [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_mul _ _ _ A B

private theorem toE_one {n : ℕ} :
    toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℂ) = LinearMap.id := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]

/-- Sizes of what a table sends back are fixed by `M·Mᴴ`. -/
private theorem inner_adjoint {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin m)) :
    inner ℂ (toEuclideanLin Mᴴ x) (toEuclideanLin Mᴴ x) =
      inner ℂ x (toEuclideanLin (M * Mᴴ) x) := by
  rw [toE_mul, LinearMap.comp_apply, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_left]

/-- **From outside, the same exactly when turned**, for tables of any shape. -/
theorem same_outside_iff_turned {m n : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin n) ℂ) :
    M₁ * M₁ᴴ = M₂ * M₂ᴴ ↔ ∃ U : Matrix (Fin n) (Fin n) ℂ, U * Uᴴ = 1 ∧ M₂ = M₁ * U := by
  constructor
  · intro h
    set A := toEuclideanLin M₁ᴴ
    set B := toEuclideanLin M₂ᴴ
    have hn : ∀ x, ‖B x‖ = ‖A x‖ := by
      intro x
      have e : inner ℂ (A x) (A x) = inner ℂ (B x) (B x) := by
        simp only [A, B, inner_adjoint, h]
      have e2 : ‖A x‖ ^ 2 = ‖B x‖ ^ 2 := by
        rw [@norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ, e]
      exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e2).symm
    have hker : LinearMap.ker A ≤ LinearMap.ker B := by
      intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      rw [← norm_eq_zero, hn, hx, norm_zero]
    let q := (LinearMap.ker A).liftQ B hker
    let e := A.quotKerEquivRange
    let L₀ : LinearMap.range A →ₗ[ℂ] EuclideanSpace ℂ (Fin n) := q ∘ₗ e.symm.toLinearMap
    have hL₀ : ∀ x, L₀ ⟨A x, LinearMap.mem_range_self A x⟩ = B x := by
      intro x
      have : e.symm ⟨A x, LinearMap.mem_range_self A x⟩ = Submodule.Quotient.mk x := by
        rw [LinearEquiv.symm_apply_eq]; rfl
      simp only [L₀, LinearMap.comp_apply, LinearEquiv.coe_coe, this, q,
        Submodule.liftQ_apply]
    let L : LinearMap.range A →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
      { toLinearMap := L₀
        norm_map' := by
          rintro ⟨s, x, rfl⟩
          rw [hL₀, hn]
          rfl }
    let W := L.extend
    have hW : ∀ x, W (A x) = B x := by
      intro x
      have := L.extend_apply ⟨A x, LinearMap.mem_range_self A x⟩
      rw [this]; exact hL₀ x
    let V : Matrix (Fin n) (Fin n) ℂ :=
      (Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin n) (n := Fin n)).symm W.toLinearMap
    have hV : toEuclideanLin V = W.toLinearMap := by simp [V]
    -- `V·M₁ᴴ = M₂ᴴ`
    have hVM : V * M₁ᴴ = M₂ᴴ := by
      apply toEuclideanLin.injective
      rw [toE_mul, hV]
      ext1 x
      simp only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap]
      exact hW x
    -- `Vᴴ·V = 1`
    have hVV : Vᴴ * V = 1 := by
      apply toEuclideanLin.injective
      rw [toE_mul, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hV, toE_one]
      ext1 x
      apply ext_inner_left ℂ
      intro y
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, LinearMap.id_apply]
      simp only [LinearIsometry.coe_toLinearMap, LinearIsometry.inner_map_map]
    refine ⟨Vᴴ, by rw [Matrix.conjTranspose_conjTranspose]; exact hVV, ?_⟩
    have := congrArg Matrix.conjTranspose hVM
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose] at this
    exact this.symm
  · rintro ⟨U, hU, rfl⟩
    exact (TopDown.Horizon.HorizonShows.inside_turn_unseen M₁ U hU).symm

/-- A turn on one side is a turn on the other. -/
theorem turn_both_ways {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) : U * Uᴴ = 1 ↔ Uᴴ * U = 1 :=
  mul_eq_one_comm

/-! ## B. What stays the same at every step of a bounce -/

/-- **A Hermitian reading of two amounts**: `p·|f|² + r·|g|² + 2·Re(z·f̄·g)`. -/
def reading (p r : ℝ) (z : ℂ) (f g : ℂ) : ℝ :=
  p * Complex.normSq f + r * Complex.normSq g + 2 * (z * (starRingEnd ℂ) f * g).re

/-- **Every Hermitian 2×2 table gives a reading**, and its value is that of `reading`. -/
theorem reading_is_hermitian_form (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.IsHermitian)
    (v : Fin 2 → ℂ) :
    star v ⬝ᵥ (A *ᵥ v) = (reading (A 0 0).re (A 1 1).re (A 0 1) (v 0) (v 1) : ℂ) := by
  have h00 : A 0 0 = ((A 0 0).re : ℂ) := by
    have := congrFun (congrFun hA 0) 0
    simp only [Matrix.conjTranspose_apply] at this
    exact (Complex.conj_eq_iff_re.mp this).symm
  have h11 : A 1 1 = ((A 1 1).re : ℂ) := by
    have := congrFun (congrFun hA 1) 1
    simp only [Matrix.conjTranspose_apply] at this
    exact (Complex.conj_eq_iff_re.mp this).symm
  have h10 : A 1 0 = (starRingEnd ℂ) (A 0 1) := by
    have := congrFun (congrFun hA 1) 0
    simp only [Matrix.conjTranspose_apply] at this
    exact this.symm
  simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, reading]
  rw [h10]
  conv_lhs => rw [h00, h11]
  apply Complex.ext <;>
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring

/-- The body's step, `j` times, on forward `f` and back `g`. -/
noncomputable def afterSteps (θ : ℝ) (j : ℕ) (f g : ℂ) : Fin 2 → ℂ :=
  (alike (Complex.cos θ) (-(Complex.I * Complex.sin θ)) ^ j) *ᵥ ![f, g]

theorem afterSteps_eq (θ : ℝ) (j : ℕ) (f g : ℂ) :
    afterSteps θ j f g =
      ![(Real.cos (j * θ) : ℂ) * f + -(Complex.I * (Real.sin (j * θ) : ℂ)) * g,
        -(Complex.I * (Real.sin (j * θ) : ℂ)) * f + (Real.cos (j * θ) : ℂ) * g] := by
  rw [afterSteps, TopDown.Horizon.MarkFromReading.turned_after_steps]
  ext i
  fin_cases i <;> simp [alike, mulVec, dotProduct, Fin.sum_univ_two]

/-- A reading after a turn by `c, s` (`c² + s² = 1`), in the real parts. -/
private theorem reading_turned (p r : ℝ) (z f g : ℂ) (c s : ℝ) :
    reading p r z ((c : ℂ) * f + -(Complex.I * (s : ℂ)) * g)
        (-(Complex.I * (s : ℂ)) * f + (c : ℂ) * g) =
      p * ((c * f.re + s * g.im) ^ 2 + (c * f.im - s * g.re) ^ 2) +
        r * ((s * f.im + c * g.re) ^ 2 + (-(s * f.re) + c * g.im) ^ 2) +
        2 * (z.re * ((c * f.re + s * g.im) * (s * f.im + c * g.re) +
                (c * f.im - s * g.re) * (-(s * f.re) + c * g.im)) -
             z.im * ((c * f.re + s * g.im) * (-(s * f.re) + c * g.im) -
                (c * f.im - s * g.re) * (s * f.im + c * g.re))) := by
  simp only [reading, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

theorem reading_apply (p r : ℝ) (z f g : ℂ) :
    reading p r z f g =
      p * (f.re ^ 2 + f.im ^ 2) + r * (g.re ^ 2 + g.im ^ 2) +
        2 * (z.re * (f.re * g.re + f.im * g.im) - z.im * (f.re * g.im - f.im * g.re)) := by
  simp only [reading, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- **The readings kept at every step of a bounce**: exactly those with `p = r` and `z` a plain
number, `p·(|f|² + |g|²) + q·2·Re(f̄·g)`. -/
theorem kept_readings_iff (θ : ℝ) (hs : Real.sin θ ≠ 0) (p r : ℝ) (z : ℂ) :
    (∀ j : ℕ, ∀ f g : ℂ,
        reading p r z (afterSteps θ j f g 0) (afterSteps θ j f g 1) = reading p r z f g) ↔
      p = r ∧ z.im = 0 := by
  have hcs := Real.sin_sq_add_cos_sq θ
  constructor
  · intro h
    have h1 := h 1 1 0
    have h2 := h 1 1 Complex.I
    simp only [afterSteps_eq, Nat.cast_one, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    rw [reading_turned, reading_apply] at h1 h2
    simp only [Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re,
      Complex.I_im] at h1 h2
    set c := Real.cos θ
    set s := Real.sin θ
    -- h1: s·((r − p)·s + 2c·y) = 0 ; h2: s·(c·(p − r) + 2s·y) = 0
    have e1 : (r - p) * s + 2 * c * z.im = 0 := by
      have : s * ((r - p) * s + 2 * c * z.im) = 0 := by linear_combination h1 - p * hcs
      exact (mul_eq_zero.mp this).resolve_left hs
    have e2 : c * (p - r) + 2 * s * z.im = 0 := by
      have : s * (c * (p - r) + 2 * s * z.im) = 0 := by
        linear_combination (1 / 2 : ℝ) * h2 + (z.im - (p + r) / 2) * hcs
      exact (mul_eq_zero.mp this).resolve_left hs
    have hpr : p = r := by linear_combination (-s) * e1 + c * e2 - (p - r) * hcs
    refine ⟨hpr, ?_⟩
    linear_combination (c / 2) * e1 + (s / 2) * e2 - z.im * hcs
  · rintro ⟨rfl, hz⟩ j f g
    simp only [afterSteps_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [reading_turned, reading_apply, hz]
    have h := Real.sin_sq_add_cos_sq (j * θ)
    linear_combination (p * (f.re ^ 2 + f.im ^ 2 + g.re ^ 2 + g.im ^ 2) +
      2 * z.re * (f.re * g.re + f.im * g.im)) * h

/-- **The meeting of forward and back is kept at every step.** -/
theorem meeting_is_kept (θ : ℝ) (j : ℕ) (f g : ℂ) :
    reading 0 0 1 (afterSteps θ j f g 0) (afterSteps θ j f g 1) = reading 0 0 1 f g := by
  by_cases hs : Real.sin θ = 0
  · -- the step is plus or minus the identity's turn; prove directly
    simp only [afterSteps_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [reading_turned, reading_apply]
    have h := Real.sin_sq_add_cos_sq (j * θ)
    simp only [Complex.one_re, Complex.one_im]
    linear_combination (2 * (f.re * g.re + f.im * g.im)) * h
  · exact ((kept_readings_iff θ hs 0 0 1).mpr ⟨rfl, by simp⟩) j f g

/-- The meeting is twice `Re(f̄·g)`: half of what `WrittenOnWires` says a body writes. -/
theorem meeting_is_written (f g : ℂ) :
    2 * reading 0 0 1 f g = Complex.normSq (f + g) - Complex.normSq (f - g) := by
  rw [TopDown.Horizon.WrittenOnWires.written_on_a_line_turning, reading_apply]
  simp; ring

/-- **The meeting is no multiple of the sum of squares.** -/
theorem meeting_is_not_squares :
    ¬ ∃ k : ℝ, ∀ f g : ℂ, reading 0 0 1 f g = k * reading 1 1 0 f g := by
  rintro ⟨k, hk⟩
  have a := hk 1 0
  have b := hk 1 1
  simp [reading_apply] at a b
  rw [← a] at b
  norm_num at b

/-- The squares of the part at rest and of the part that moves are readings. -/
theorem rest_and_moving_are_readings (f g : ℂ) :
    Complex.normSq (f + g) = reading 1 1 1 f g ∧ Complex.normSq (f - g) = reading 1 1 (-1) f g := by
  constructor <;>
  · rw [reading_apply]
    simp [Complex.normSq_apply]
    ring

/-- **The body's angle is not a whole number of half turns.** -/
theorem body_angle_turns (n : ℕ) (hn : n ≠ 0) : Real.sin (Real.pi / (2 * n)) ≠ 0 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  apply ne_of_gt
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

/-- **The squares of the part at rest and of the part that moves are each kept at every step.** -/
theorem rest_and_moving_kept (θ : ℝ) (hs : Real.sin θ ≠ 0) (j : ℕ) (f g : ℂ) :
    Complex.normSq (afterSteps θ j f g 0 + afterSteps θ j f g 1) = Complex.normSq (f + g) ∧
      Complex.normSq (afterSteps θ j f g 0 - afterSteps θ j f g 1) = Complex.normSq (f - g) := by
  rw [(rest_and_moving_are_readings _ _).1, (rest_and_moving_are_readings _ _).1,
    (rest_and_moving_are_readings _ _).2, (rest_and_moving_are_readings _ _).2]
  exact ⟨(kept_readings_iff θ hs 1 1 1).mpr ⟨rfl, by simp⟩ j f g,
    (kept_readings_iff θ hs 1 1 (-1)).mpr ⟨rfl, by simp⟩ j f g⟩

/-- **Not Hermitian, still kept**: `f² − g²`, the part at rest times the part that moves. -/
theorem square_difference_kept (θ : ℝ) (j : ℕ) (f g : ℂ) :
    afterSteps θ j f g 0 ^ 2 - afterSteps θ j f g 1 ^ 2 = f ^ 2 - g ^ 2 := by
  simp only [afterSteps_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h := Real.sin_sq_add_cos_sq (j * θ)
  have h' : ((Real.sin (j * θ) : ℂ)) ^ 2 + ((Real.cos (j * θ) : ℂ)) ^ 2 = 1 := by
    exact_mod_cast h
  linear_combination (f ^ 2 - g ^ 2) * h' - (Real.sin (j * θ) : ℂ) ^ 2 * (f ^ 2 - g ^ 2) *
    Complex.I_sq

end TopDown.Horizon.SameFromOutside
