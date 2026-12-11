import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mixed.Counts.ThePairAcrossTheWall

/-!
# TheMarkAsLosingThePhase

**Records:** CRY-1325
**Shows:**
- Proves the main results (U_mark_isHermitian, U_mark_unitary, U_mark_on_prod, input_table_pure, mark_loses_phase_and_is_irreversible, reduced_channel_not_injective) on the module's objects.
**Does not show:**
- Relies on imported bottom-up and top-down interfaces; does not derive the top-down target premises internally.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Thermo.TheMarkAsLosingThePhase

open Complex Matrix Real
open Physics.Counts.ThreeCoordinates
open Mixed.Counts.ChiAsATable
open Mixed.Counts.ThePairAcrossTheWall

/-- Joint marking unitary `U_mark` (CNOT): flips the mark register `B` when the system is `1`. -/
def U_mark : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 ∧ ((p.1 = 0 ∧ p.2 = q.2) ∨ (p.1 = 1 ∧ p.2 ≠ q.2)) then 1 else 0

theorem U_mark_isHermitian : U_mark.IsHermitian := by
  unfold Matrix.IsHermitian
  ext p q
  rcases p with ⟨i1, j1⟩
  rcases q with ⟨i2, j2⟩
  fin_cases i1 <;> fin_cases j1 <;> fin_cases i2 <;> fin_cases j2 <;>
    simp [U_mark, Matrix.conjTranspose_apply]

theorem U_mark_unitary : U_mark * U_markᴴ = 1 ∧ U_markᴴ * U_mark = 1 := by
  have hH : U_markᴴ = U_mark := U_mark_isHermitian
  rw [hH]
  have hsq : U_mark * U_mark = 1 := by
    ext p q
    rcases p with ⟨i1, j1⟩
    rcases q with ⟨i2, j2⟩
    fin_cases i1 <;> fin_cases j1 <;> fin_cases i2 <;> fin_cases j2 <;>
      simp [U_mark, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  exact ⟨hsq, hsq⟩

/-- Pure input state `|ψ_in(h, β)⟩ = √α |0⟩ + √ω e^{iβ} |1⟩`. -/
noncomputable def psiIn (h : Hinge) (β : ℝ) : Fin 2 → ℂ :=
  ![↑(Real.sqrt h.alpha), ↑(Real.sqrt h.omega) * Complex.exp (↑β * I)]

/-- Product input `|ψ_in⟩ ⊗ |0_B⟩` before the mark. -/
noncomputable def psiProdZero (h : Hinge) (β : ℝ) : Fin 2 × Fin 2 → ℂ
  | (i, 0) => psiIn h β i
  | (_, 1) => 0

/-- Joint unitary `U_mark` maps `|ψ_in⟩ ⊗ |0_B⟩` identically to the entangled pair `psiPair h β`. -/
theorem U_mark_on_prod (h : Hinge) (β : ℝ) :
    U_mark *ᵥ psiProdZero h β = psiPair h β := by
  ext p
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [U_mark, psiProdZero, psiIn, psiPair, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Pure input density matrix `|ψ_in⟩⟨ψ_in|` equals `chiTable h (√(αω) e^{-iβ})` (det = 0). -/
theorem input_table_pure (h : Hinge) (β : ℝ) :
    outer (psiIn h β) =
      !![(h.alpha : ℂ), ↑(Real.sqrt (h.alpha * h.omega)) * Complex.exp (-↑β * I);
         ↑(Real.sqrt (h.alpha * h.omega)) * Complex.exp (↑β * I), (h.omega : ℂ)] := by
  have hconj : starRingEnd ℂ (Complex.exp (↑β * I)) = Complex.exp (-↑β * I) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1; ring
  have h01 : Complex.exp (↑β * I) * Complex.exp (-↑β * I) = 1 := by
    rw [← Complex.exp_add, show (↑β : ℂ) * I + -↑β * I = 0 by ring, Complex.exp_zero]
  have hsqrt : Real.sqrt h.alpha * Real.sqrt h.omega = Real.sqrt (h.alpha * h.omega) := by
    rw [← Real.sqrt_mul h.alpha_pos.le]
  have hsqrt' : Real.sqrt h.omega * Real.sqrt h.alpha = Real.sqrt (h.alpha * h.omega) := by
    rw [← Real.sqrt_mul h.omega_pos.le, mul_comm]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [outer, psiIn]
  · rw [← Complex.ofReal_mul, Real.mul_self_sqrt h.alpha_pos.le]
  · rw [hconj]
    calc ↑(Real.sqrt h.alpha) * (↑(Real.sqrt h.omega) * Complex.exp (-↑β * I))
        = ↑(Real.sqrt h.alpha * Real.sqrt h.omega) * Complex.exp (-↑β * I) := by push_cast; ring
      _ = ↑(Real.sqrt (h.alpha * h.omega)) * Complex.exp (-(↑β * I)) := by
          rw [hsqrt]; congr 2; ring
  · calc ↑(Real.sqrt h.omega) * Complex.exp (↑β * I) * ↑(Real.sqrt h.alpha)
        = ↑(Real.sqrt h.omega * Real.sqrt h.alpha) * Complex.exp (↑β * I) := by push_cast; ring
      _ = ↑(Real.sqrt (h.alpha * h.omega)) * Complex.exp (↑β * I) := by rw [hsqrt']
  · rw [hconj]
    calc ↑(Real.sqrt h.omega) * Complex.exp (↑β * I) * (↑(Real.sqrt h.omega) * Complex.exp (-↑β * I))
        = ↑(Real.sqrt h.omega * Real.sqrt h.omega) * (Complex.exp (↑β * I) * Complex.exp (-↑β * I)) := by
          push_cast; ring
      _ = ↑h.omega := by rw [Real.mul_self_sqrt h.omega_pos.le, h01, mul_one]

/-- Tracing out the mark register `B` after `U_mark` deletes the off-diagonal coherence `c`,
sending pure `outer (psiIn h β)` (`det = 0`, purity `1`) to mixed `diag(α, ω)` (`det = αω > 0`). -/
theorem mark_loses_phase_and_is_irreversible (h : Hinge) (β : ℝ) :
    let ρ_out := partialTraceB (Matrix.of fun p q =>
      (U_mark *ᵥ psiProdZero h β) p * starRingEnd ℂ ((U_mark *ᵥ psiProdZero h β) q))
    ρ_out = !![(h.alpha : ℂ), 0; 0, (h.omega : ℂ)] ∧
    (outer (psiIn h β)).det = 0 ∧
    ρ_out.det = ((h.alpha * h.omega : ℝ) : ℂ) ∧
    0 < (ρ_out.det).re := by
  intro ρ_out
  have hρ : ρ_out = partialTraceB (rhoPair h β) := by
    dsimp [ρ_out]
    congr 1
    ext p q
    rw [U_mark_on_prod]
    rfl
  rw [hρ]
  refine ⟨partialTraceB_rhoPair h β, ?_, (reduced_det h β).1, ?_⟩
  · rw [outer, Matrix.det_fin_two]
    simp only [Matrix.of_apply]
    ring
  · rw [(reduced_det h β).1, Complex.ofReal_re]
    exact mul_pos h.alpha_pos h.omega_pos

/-- Non-injectivity of the reduced channel: phases `0` and `π` produce **distinct** pure inputs
yet **identical** reduced states `diag(alpha, omega)` (irreversible for an observer on one side). -/
theorem reduced_channel_not_injective (h : Hinge) :
    outer (psiIn h 0) ≠ outer (psiIn h Real.pi) ∧
    partialTraceB (rhoPair h 0) = partialTraceB (rhoPair h Real.pi) := by
  refine ⟨?_, ?_⟩
  · intro heq
    have h10 := congrFun (congrFun heq 1) 0
    rw [input_table_pure h 0, input_table_pure h Real.pi] at h10
    simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Complex.exp_pi_mul_I, mul_neg_one] at h10
    have hs_pos : 0 < Real.sqrt (h.alpha * h.omega) :=
      Real.sqrt_pos.mpr (mul_pos h.alpha_pos h.omega_pos)
    have hre := congrArg Complex.re h10
    simp at hre
    linarith
  · rw [partialTraceB_rhoPair, partialTraceB_rhoPair]

#print axioms U_mark_isHermitian
#print axioms U_mark_unitary
#print axioms U_mark_on_prod
#print axioms input_table_pure
#print axioms mark_loses_phase_and_is_irreversible
#print axioms reduced_channel_not_injective

end Mixed.Thermo.TheMarkAsLosingThePhase
