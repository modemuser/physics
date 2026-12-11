import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mixed.Counts.TheHinge
import Physics.Thermo.CrowdTemperature

/-!
# ThePairAcrossTheWall

**Records:** CRY-1324
**Shows:**
- Proves the main results (psi Pair norm Sq, rhoPair_isHermitian, rhoPair_trace_one, rhoPair_pure, partialTraceB_rhoPair, reduced_trace_one, reduced_det, reduced_purity) on the module's objects.
**Does not show:**
- Relies on imported bottom-up and top-down interfaces; does not derive the top-down target premises internally.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Counts.ThePairAcrossTheWall

open Complex Matrix Real
open Mixed.Counts.TheHinge
open Physics.Counts.ThreeCoordinates
open Physics.Thermo.CrowdTemperature

/-- Pure two-mode pair state across the wall: `√α |0,0⟩ + √ω e^{iβ} |1,1⟩`. -/
noncomputable def psiPair (h : Hinge) (β : ℝ) : Fin 2 × Fin 2 → ℂ
  | (0, 0) => ↑(Real.sqrt h.alpha)
  | (1, 1) => ↑(Real.sqrt h.omega) * Complex.exp (↑β * I)
  | (0, 1) => 0
  | (1, 0) => 0

theorem psiPair_normSq (h : Hinge) (β : ℝ) :
    ∑ p : Fin 2 × Fin 2, Complex.normSq (psiPair h β p) = 1 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, psiPair, map_zero, add_zero, zero_add]
  have h0 : Complex.normSq (↑(Real.sqrt h.alpha) : ℂ) = h.alpha := by
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt h.alpha_pos.le]
  have h1 : Complex.normSq (↑(Real.sqrt h.omega) * Complex.exp (↑β * I)) = h.omega := by
    rw [map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt h.omega_pos.le,
      Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    ring
  rw [h0, h1]
  exact h.sum_one

/-- `4×4` density matrix `|Ψ⟩⟨Ψ|` on `Fin 2 × Fin 2`. -/
noncomputable def rhoPair (h : Hinge) (β : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q => psiPair h β p * starRingEnd ℂ (psiPair h β q)

theorem rhoPair_isHermitian (h : Hinge) (β : ℝ) : (rhoPair h β).IsHermitian := by
  unfold Matrix.IsHermitian
  ext p q
  simp [rhoPair, Matrix.conjTranspose_apply, mul_comm]

theorem rhoPair_trace_one (h : Hinge) (β : ℝ) : Matrix.trace (rhoPair h β) = 1 := by
  simp only [Matrix.trace, Matrix.diag, rhoPair, Matrix.of_apply]
  have hsum : ∑ p : Fin 2 × Fin 2, psiPair h β p * starRingEnd ℂ (psiPair h β p) =
      ↑(∑ p : Fin 2 × Fin 2, Complex.normSq (psiPair h β p)) := by
    push_cast
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.mul_conj]
  rw [hsum, psiPair_normSq]
  simp

theorem rhoPair_pure (h : Hinge) (β : ℝ) : rhoPair h β * rhoPair h β = rhoPair h β := by
  ext p q
  simp only [Matrix.mul_apply, rhoPair, Matrix.of_apply]
  have hnorm : ∑ r : Fin 2 × Fin 2, starRingEnd ℂ (psiPair h β r) * psiPair h β r = 1 := by
    have h1 : ∑ r : Fin 2 × Fin 2, starRingEnd ℂ (psiPair h β r) * psiPair h β r =
        ∑ r : Fin 2 × Fin 2, psiPair h β r * starRingEnd ℂ (psiPair h β r) :=
      Finset.sum_congr rfl fun r _ => mul_comm _ _
    rw [h1]
    have h2 : ∑ r : Fin 2 × Fin 2, psiPair h β r * starRingEnd ℂ (psiPair h β r) =
        ↑(∑ r : Fin 2 × Fin 2, Complex.normSq (psiPair h β r)) := by
      push_cast
      refine Finset.sum_congr rfl fun r _ => Complex.mul_conj _
    rw [h2, psiPair_normSq]
    simp
  calc ∑ r : Fin 2 × Fin 2,
        psiPair h β p * starRingEnd ℂ (psiPair h β r) *
          (psiPair h β r * starRingEnd ℂ (psiPair h β q))
      = psiPair h β p * (∑ r : Fin 2 × Fin 2,
          starRingEnd ℂ (psiPair h β r) * psiPair h β r) * starRingEnd ℂ (psiPair h β q) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by ring
    _ = psiPair h β p * starRingEnd ℂ (psiPair h β q) := by rw [hnorm, mul_one]

/-- Partial trace over the second (far-side) subsystem `B : Fin 2`. -/
noncomputable def partialTraceB (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => ∑ k : Fin 2, M (i, k) (j, k)

theorem partialTraceB_rhoPair (h : Hinge) (β : ℝ) :
    partialTraceB (rhoPair h β) = !![(h.alpha : ℂ), 0; 0, (h.omega : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [partialTraceB, rhoPair, psiPair, Fin.sum_univ_two]
  · rw [← Complex.ofReal_mul, Real.mul_self_sqrt h.alpha_pos.le]
  · calc (↑(Real.sqrt h.omega) : ℂ) * Complex.exp (↑β * I) *
        (↑(Real.sqrt h.omega) * (starRingEnd ℂ) (Complex.exp (↑β * I)))
        = (↑(Real.sqrt h.omega * Real.sqrt h.omega) : ℂ) *
            (Complex.exp (↑β * I) * (starRingEnd ℂ) (Complex.exp (↑β * I))) := by
          push_cast; ring
      _ = (h.omega : ℂ) * 1 := by
          rw [Real.mul_self_sqrt h.omega_pos.le, Complex.mul_conj', Complex.norm_exp_ofReal_mul_I]
          simp
      _ = (h.omega : ℂ) := mul_one _

theorem reduced_trace_one (h : Hinge) (β : ℝ) :
    Matrix.trace (partialTraceB (rhoPair h β)) = 1 := by
  rw [partialTraceB_rhoPair]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Complex.ofReal_add, h.sum_one]
  simp

theorem reduced_det (h : Hinge) (β : ℝ) :
    (partialTraceB (rhoPair h β)).det = ((h.alpha * h.omega : ℝ) : ℂ) ∧
    (partialTraceB (rhoPair h β)).det = ((Real.cos h.theta ^ 2 / 4 : ℝ) : ℂ) := by
  refine ⟨?_, ?_⟩
  · rw [partialTraceB_rhoPair, Matrix.det_fin_two_of]; simp [Complex.ofReal_mul]
  · rw [partialTraceB_rhoPair, Matrix.det_fin_two_of, ← h.alpha_omega_eq_cos_sq_div_four]
    simp [Complex.ofReal_mul]

theorem reduced_purity (h : Hinge) (β : ℝ) :
    Matrix.trace (partialTraceB (rhoPair h β) * partialTraceB (rhoPair h β)) =
      ((1 - 2 * h.alpha * h.omega : ℝ) : ℂ) := by
  rw [partialTraceB_rhoPair]
  have hsum : h.alpha + h.omega = 1 := h.sum_one
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  have hid : h.alpha * h.alpha + h.omega * h.omega = 1 - 2 * h.alpha * h.omega := by
    calc h.alpha * h.alpha + h.omega * h.omega
        = (h.alpha + h.omega) ^ 2 - 2 * h.alpha * h.omega := by ring
      _ = 1 - 2 * h.alpha * h.omega := by rw [hsum]; ring
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, hid]
  push_cast
  ring

theorem omega_div_alpha_eq_exp_two_phi (h : Hinge) :
    h.omega / h.alpha = Real.exp (2 * h.phi) ∧
    h.omega / h.alpha = Real.tan h.lambda ^ 2 := by
  refine ⟨?_, ?_⟩
  · have hN := h.N_eq_exp_neg_two_phi
    unfold Hinge.N at hN
    have hinv : (h.alpha / h.omega)⁻¹ = (Real.exp (-2 * h.phi))⁻¹ := congrArg Inv.inv hN
    rw [inv_div, ← Real.exp_neg, show -(-2 * h.phi) = 2 * h.phi by ring] at hinv
    exact hinv
  · rw [← h.sin_sq_lambda, ← h.cos_sq_lambda, Real.tan_eq_sin_div_cos, div_pow]

/-- Reduced von Neumann entropy equals `CrowdTemperature.binaryEntropy h.omega`, with derivative
`log (h.alpha / h.omega) = -2 * h.phi`. -/
theorem reduced_entropy_eq_binaryEntropy (h : Hinge) :
    -(h.alpha * Real.log h.alpha + h.omega * Real.log h.omega) = binaryEntropy h.omega ∧
    HasDerivAt binaryEntropy (-2 * h.phi) h.omega := by
  refine ⟨?_, ?_⟩
  · unfold binaryEntropy
    have h1m : 1 - h.omega = h.alpha := by linarith [h.sum_one]
    rw [h1m]
    ring
  · have hd := hasDerivAt_binaryEntropy h.omega_pos h.omega_lt_one
    have h1m : 1 - h.omega = h.alpha := by linarith [h.sum_one]
    have hlog : Real.log ((1 - h.omega) / h.omega) = -2 * h.phi := by
      rw [h1m, show h.alpha / h.omega = h.N from rfl, h.N_eq_exp_neg_two_phi, Real.log_exp]
    rwa [hlog] at hd

/-- Fermionic Unruh/Rindler mode bridge: if `tan lambda_mode = exp(-π E / kappa)`, then
`phi_mode = -π E / kappa` and `omega = 1 / (exp(E / (kappa / (2 π))) + 1)` (exact Fermi factor). -/
theorem mode_hinge_fermi_factor (E κ : ℝ) (hκ : 0 < κ) :
    let φ_m := -Real.pi * E / κ
    let h_m := Hinge.ofPhi φ_m
    h_m.omega = 1 / (Real.exp (E / (κ / (2 * Real.pi))) + 1) := by
  intro φ_m h_m
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h_arg : E / (κ / (2 * Real.pi)) = -2 * φ_m := by
    dsimp [φ_m]
    field_simp [hκ.ne', hpi]
  have hN : h_m.N = Real.exp (-2 * φ_m) := by
    rw [h_m.N_eq_exp_neg_two_phi]
    have hp : h_m.phi = φ_m := Hinge.equivPhi.right_inv φ_m
    rw [hp]
  have ha_div : h_m.alpha / h_m.omega = Real.exp (-2 * φ_m) := hN
  rw [h_arg, ← ha_div]
  have ho_pos : 0 < h_m.omega := h_m.omega_pos
  have ha_pos : 0 < h_m.alpha := h_m.alpha_pos
  have hden : h_m.alpha / h_m.omega + 1 ≠ 0 := by positivity
  have h_sum : h_m.alpha + h_m.omega = 1 := h_m.sum_one
  field_simp [ho_pos.ne', hden]
  linarith [h_sum]

#print axioms psiPair_normSq
#print axioms rhoPair_isHermitian
#print axioms rhoPair_trace_one
#print axioms rhoPair_pure
#print axioms partialTraceB_rhoPair
#print axioms reduced_trace_one
#print axioms reduced_det
#print axioms reduced_purity
#print axioms omega_div_alpha_eq_exp_two_phi
#print axioms reduced_entropy_eq_binaryEntropy
#print axioms mode_hinge_fermi_factor

end Mixed.Counts.ThePairAcrossTheWall
