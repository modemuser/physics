import Mathlib
import Physics.E8.Basic

/-!
# The event of two, a NOT, and a quarter turn; the shared grid; the meeting as an adjugate (runs 1695, 1696)

**Records:** CRY-678
**Shows:**
- Convention. `s = 1/√2`; `E = s • [[1,1],[1,-1]]` is the event of two; `Z = diag(1,-1)` is the NOT on signed counts (BOT-310); `J = [[0,-1],[1,0]]` is the quarter turn by `+90°` (`J e₀ = e₁`); the product `E * Z` is a rotation by `+45°` (the notes: "EZ = rotation by +45 deg, ZE by -45 deg").
- `E_sq`, `Z_sq`, `EZ_eq` (`E Z = s (1 + J)`), `EZ_sq` (`(E Z)² = J`), `J_sq` (`J² = -1`), `EZ_pow4` (`(E Z)⁴ = -1`), `EZ_pow8` (`(E Z)⁸ = 1`), `J_eq_EZEZ` (`J = E Z E Z`), `EZE_eq` (`E Z E` is the swap `[[0,1],[1,0]]`).
- `rot_mul`: in any real algebra, for `J * J = -1`: `(cos a + sin a J)(cos b + sin b J) = cos (a+b) + sin (a+b) J`; `phi_mul`, `phi_add`, `phi_one`: `x + i y ↦ x + y J` is multiplicative, additive and unital `ℂ → A`.
- `HR_symm`, `HR_sq`: on `ℝ² ⊗ ℝ²` (Kronecker), `H^ℝ(c,s) = s₀ (σ_z ⊗ 1 + c σ_x ⊗ 1 + s J ⊗ J)` with `s₀ = 1/√2` and `c² + s² = 1` is symmetric and squares to `1` (the phase term `J ⊗ J` is a product of two quarter turns, symmetric, squaring to `+1`; it anticommutes with `σ_z ⊗ 1` and `σ_x ⊗ 1`).
- `chiL_herm`, `chiR_herm`, `tr_chiL_chiR`, `det_chiL`, `det_chiR`, `det_chiL_eq_zero_iff`: for `Ψ ∈ M₂(ℂ)`, `χ_L = Ψ Ψᴴ`, `χ_R = Ψᴴ Ψ` are Hermitian, have the same trace, determinant `det Ψ * conj (det Ψ)` (`= norm Sq (det Ψ)`), and `det χ_L = 0 ↔ det Ψ = 0`; `det_herm`: `det [[α, c],[conj c, ω]] = α ω - norm Sq c`.
**Does not show:**
- That the family phase is such a turn, that the walk contains a commuting `J` (run 1695 did NOT find a `J` inside the walk: the real commutant of the free tick is `ℝ`), that the family event is this `H^ℝ`, that the meeting of the walk is the map of item 5 on the symmetric sector (run 1696, numerical), anything about.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.EventTurns

open Matrix

/-- `s = 1/√2`. -/
noncomputable def s : ℝ := (Real.sqrt 2)⁻¹

theorem s_sq : s * s = 1 / 2 := by
  unfold s
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The event of two. -/
noncomputable def E : Matrix (Fin 2) (Fin 2) ℝ := !![s, s; s, -s]
/-- The NOT on signed counts. -/
def Z : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
/-- The quarter turn. -/
def J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
/-- The swap. -/
def X : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

theorem E_sq : E * E = 1 := by
  have := s_sq
  ext i j; fin_cases i <;> fin_cases j <;> simp [E, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith
theorem Z_sq : Z * Z = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Z, Matrix.mul_apply, Fin.sum_univ_two]
theorem J_sq : J * J = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
theorem EZ_eq : E * Z = s • (1 + J) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [E, Z, J, Matrix.mul_apply, Fin.sum_univ_two]
theorem EZ_sq : (E * Z) * (E * Z) = J := by
  have := s_sq
  rw [EZ_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith
theorem EZ_pow4 : (E * Z) ^ 4 = -1 := by
  have h : (E * Z) ^ 4 = ((E * Z) * (E * Z)) * ((E * Z) * (E * Z)) := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [h, EZ_sq, J_sq]
theorem EZ_pow8 : (E * Z) ^ 8 = 1 := by
  have h : (E * Z) ^ 8 = (E * Z) ^ 4 * (E * Z) ^ 4 := by rw [← pow_add]
  rw [h, EZ_pow4]; simp
theorem J_eq_EZEZ : J = E * Z * E * Z := by
  have := EZ_sq
  rw [← this]
  simp only [mul_assoc]
theorem EZE_eq : E * Z * E = X := by
  have := s_sq
  ext i j; fin_cases i <;> fin_cases j <;> simp [E, Z, X, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

/-! ### A real square root of minus one acts as `i` -/

section Turn
variable {A : Type*} [Ring A] [Algebra ℝ A]

theorem rot_mul (J : A) (hJ : J * J = -1) (a b : ℝ) :
    (Real.cos a • (1 : A) + Real.sin a • J) * (Real.cos b • (1 : A) + Real.sin b • J) =
      Real.cos (a + b) • (1 : A) + Real.sin (a + b) • J := by
  rw [Real.cos_add, Real.sin_add]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hJ]
  module

/-- The map `x + i y ↦ x • 1 + y • J`. -/
def phi (J : A) (z : ℂ) : A := z.re • (1 : A) + z.im • J

theorem phi_one (J : A) : phi J 1 = 1 := by simp [phi]
theorem phi_add (J : A) (z w : ℂ) : phi J (z + w) = phi J z + phi J w := by
  simp [phi, add_smul]; abel
theorem phi_mul (J : A) (hJ : J * J = -1) (z w : ℂ) : phi J (z * w) = phi J z * phi J w := by
  simp only [phi, Complex.mul_re, Complex.mul_im, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul,
    mul_one, hJ]
  module
end Turn

/-! ### The real form of the family event -/

section Real
open Matrix Kronecker

def sz : Matrix (Fin 2) (Fin 2) ℝ := Z
def sx : Matrix (Fin 2) (Fin 2) ℝ := X

/-- `H^ℝ(c, s') = (1/√2)(σ_z ⊗ 1 + c σ_x ⊗ 1 + s' J ⊗ J)` on `ℝ² ⊗ ℝ²`. -/
noncomputable def HR (c s' : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  s • (Z ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) + c • (X ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) + s' • (J ⊗ₖ J))

theorem HR_symm (c s' : ℝ) : (HR c s')ᵀ = HR c s' := by
  ext ⟨i, i'⟩ ⟨j, j'⟩
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
    simp [HR, Z, X, J, Matrix.kroneckerMap_apply]

theorem HR_sq (c s' : ℝ) (h : c ^ 2 + s' ^ 2 = 1) : HR c s' * HR c s' = 1 := by
  have hs := s_sq
  ext ⟨i, i'⟩ ⟨j, j'⟩
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
    simp [HR, Z, X, J, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two] <;> nlinarith
end Real

/-! ### The shared grid -/

section Grid
open Matrix ComplexConjugate

variable (Ψ : Matrix (Fin 2) (Fin 2) ℂ)

theorem chiL_herm : (Ψ * Ψᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self Ψ
theorem chiR_herm : (Ψᴴ * Ψ).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self Ψ

theorem tr_chiL_chiR : (Ψ * Ψᴴ).trace = (Ψᴴ * Ψ).trace := Matrix.trace_mul_comm _ _

theorem det_chiL : (Ψ * Ψᴴ).det = Ψ.det * conj Ψ.det := by
  rw [Matrix.det_mul, Matrix.det_conjTranspose]; simp

theorem det_chiR : (Ψᴴ * Ψ).det = Ψ.det * conj Ψ.det := by
  rw [Matrix.det_mul, Matrix.det_conjTranspose]; simp [mul_comm]

theorem det_chiL_eq_normSq : (Ψ * Ψᴴ).det = (Complex.normSq Ψ.det : ℂ) := by
  rw [det_chiL, Complex.mul_conj]

theorem det_chiL_eq_zero_iff : (Ψ * Ψᴴ).det = 0 ↔ Ψ.det = 0 := by
  rw [det_chiL]; simp

theorem det_herm (α ω : ℝ) (c : ℂ) :
    (!![(α : ℂ), c; conj c, (ω : ℂ)]).det = ((α * ω - Complex.normSq c : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two_of, Complex.mul_conj]; push_cast; ring
end Grid

/-! ### The meeting as an adjugate -/

section Meet
open Matrix

theorem adj_two {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M.adjugate = M.trace • (1 : Matrix (Fin 2) (Fin 2) R) - M := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two]

theorem add_adj_two {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M + M.adjugate = M.trace • (1 : Matrix (Fin 2) (Fin 2) R) := by
  rw [adj_two]; abel

/-- The unit quaternion `w = (1 + e_x + e_y + e_z)/2` with `e_a = -i σ_a`. -/
noncomputable def w : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • !![1 - Complex.I, -1 - Complex.I; 1 - Complex.I, 1 + Complex.I]

theorem w_unitary : w * wᴴ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [w, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.ext_iff] <;> norm_num

theorem tr_wHw : (wᴴ * w).trace = 2 := by
  simp [w, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Complex.ext_iff]
  norm_num

/-- The meeting at `π` on the symmetric sector: `Ψ ↦ tr(wᴴ Ψ) w - Ψ`. -/
noncomputable def meet (Ψ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (wᴴ * Ψ).trace • w - Ψ

theorem meet_eq_adj (Ψ : Matrix (Fin 2) (Fin 2) ℂ) : meet Ψ = w * (wᴴ * Ψ).adjugate := by
  rw [adj_two, mul_sub, mul_smul_comm, mul_one, ← mul_assoc, w_unitary, one_mul]
  rfl

theorem meet_invol (Ψ : Matrix (Fin 2) (Fin 2) ℂ) : meet (meet Ψ) = Ψ := by
  have h2 := tr_wHw
  have : (wᴴ * meet Ψ).trace = (wᴴ * Ψ).trace := by
    simp only [meet, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, h2,
      smul_eq_mul]
    ring
  simp only [meet] at this ⊢
  rw [this]; abel
end Meet

end Physics.SpaceTime.EventTurns
