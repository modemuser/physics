import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Physics.Counts.TheSquareDoublesTheAngle
import Mixed.Counts.ChiIsTheFirstStorey
import TopDown.Chi.DetChiLadder

/-!
# ChiAsATable

**Records:** CRY-1317
**Shows:**
- Proves the main results (chiTable_isHermitian, chiTable_trace_one, chiTable_pauli_decomp, chiTable_det, chiTable_det_eq_bloch, chiTable_det_eq_det4, chiTable_quadForm_re, chiTable_posSemidef_iff) on the module's objects.
**Does not show:**
- Relies on imported bottom-up and top-down interfaces; does not derive the top-down target premises internally.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Counts.ChiAsATable

open Complex Matrix Real Quaternion
open Physics.Counts.ThreeCoordinates
open Mixed.Counts.ChiIsTheFirstStorey

/-- Two-by-two Hermitian table `[[omega, c], [conj c, alpha]]` with trace one. -/
noncomputable def chiTable (h : Hinge) (c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(h.omega : ℂ), c; starRingEnd ℂ c, (h.alpha : ℂ)]

noncomputable def σ₁ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
noncomputable def σ₂ : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; I, 0]
noncomputable def σ₃ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Bloch vector `(2 Re c, -2 Im c, omega - alpha)` matching standard `σ₂ = !![0, -I; I, 0]`. -/
noncomputable def blochX (c : ℂ) : ℝ := 2 * c.re
noncomputable def blochY (c : ℂ) : ℝ := -2 * c.im
noncomputable def blochZ (h : Hinge) : ℝ := h.omega - h.alpha

noncomputable def blochNormSq (h : Hinge) (c : ℂ) : ℝ :=
  blochX c ^ 2 + blochY c ^ 2 + blochZ h ^ 2

theorem chiTable_isHermitian (h : Hinge) (c : ℂ) : (chiTable h c).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  fin_cases i <;> fin_cases j <;> simp [chiTable, Matrix.conjTranspose_apply]

theorem chiTable_trace_one (h : Hinge) (c : ℂ) : Matrix.trace (chiTable h c) = 1 := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, chiTable, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [add_comm (h.omega : ℂ) (h.alpha : ℂ), ← Complex.ofReal_add, h.sum_one]
  simp

theorem chiTable_pauli_decomp (h : Hinge) (c : ℂ) :
    chiTable h c = (1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (blochX c : ℂ) • σ₁ + (blochY c : ℂ) • σ₂ + (blochZ h : ℂ) • σ₃) := by
  have hsum : h.alpha + h.omega = 1 := h.sum_one
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [chiTable, σ₁, σ₂, σ₃, blochX, blochY, blochZ] <;> linarith

theorem chiTable_det (h : Hinge) (c : ℂ) :
    (chiTable h c).det = ((h.alpha * h.omega - Complex.normSq c : ℝ) : ℂ) := by
  rw [chiTable, Matrix.det_fin_two_of]
  have hmul : c * starRingEnd ℂ c = (Complex.normSq c : ℂ) := Complex.mul_conj c
  rw [hmul]
  push_cast
  ring

theorem chiTable_det_eq_bloch (h : Hinge) (c : ℂ) :
    (chiTable h c).det = (((1 - blochNormSq h c) / 4 : ℝ) : ℂ) := by
  rw [chiTable_det]
  congr 1
  have hsum : h.alpha + h.omega = 1 := h.sum_one
  have hns : Complex.normSq c = c.re ^ 2 + c.im ^ 2 := by
    rw [Complex.normSq_apply]; ring
  unfold blochNormSq blochX blochY blochZ
  rw [hns]
  have h1 : (h.alpha + h.omega) ^ 2 = 1 := by rw [hsum]; norm_num
  linarith [h1]

/-- Connection to `Physics.ManyChi.det4` and `DetChiLadder`: setting `t = 1/2`, `z = (omega - alpha)/2`,
`x = Re c`, `y = -Im c`, `det(chiTable) = t^2 - x^2 - y^2 - z^2 = det4 t ![x, y, z]`. -/
theorem chiTable_det_eq_det4 (h : Hinge) (c : ℂ) :
    (chiTable h c).det =
      ((TopDown.Chi.ManyChi.det4 (1 / 2) ![c.re, -c.im, (h.omega - h.alpha) / 2] : ℝ) : ℂ) := by
  rw [chiTable_det_eq_bloch]
  congr 1
  simp only [TopDown.Chi.ManyChi.det4, TopDown.Chi.ManyChi.dot, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  unfold blochNormSq blochX blochY blochZ
  ring

theorem chiTable_quadForm_re (h : Hinge) (c : ℂ) (v : Fin 2 → ℂ) :
    (star v ⬝ᵥ (chiTable h c *ᵥ v)).re =
      h.omega * Complex.normSq (v 0) + h.alpha * Complex.normSq (v 1) +
        2 * (starRingEnd ℂ (v 0) * c * v 1).re := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, chiTable, Complex.normSq_apply]
  ring

theorem chiTable_posSemidef_iff (h : Hinge) (c : ℂ) :
    (∀ v : Fin 2 → ℂ, 0 ≤ (star v ⬝ᵥ (chiTable h c *ᵥ v)).re) ↔ blochNormSq h c ≤ 1 := by
  have hdet_eq : h.alpha * h.omega - Complex.normSq c = (1 - blochNormSq h c) / 4 := by
    have hsum : h.alpha + h.omega = 1 := h.sum_one
    have hns : Complex.normSq c = c.re ^ 2 + c.im ^ 2 := by rw [Complex.normSq_apply]; ring
    unfold blochNormSq blochX blochY blochZ
    rw [hns]
    have h1 : (h.alpha + h.omega) ^ 2 = 1 := by rw [hsum]; norm_num
    linarith [h1]
  constructor
  · intro hpos
    set v : Fin 2 → ℂ := ![-c, (h.omega : ℂ)]
    have hv := hpos v
    rw [chiTable_quadForm_re] at hv
    have hc1 : Complex.normSq (v 0) = Complex.normSq c := by
      change Complex.normSq (-c) = Complex.normSq c
      rw [Complex.normSq_neg]
    have hc2 : Complex.normSq (v 1) = h.omega ^ 2 := by
      change Complex.normSq (h.omega : ℂ) = h.omega ^ 2
      rw [Complex.normSq_ofReal, sq]
    have hc3 : (starRingEnd ℂ (v 0) * c * v 1).re = -h.omega * Complex.normSq c := by
      change (starRingEnd ℂ (-c) * c * (h.omega : ℂ)).re = -h.omega * Complex.normSq c
      rw [map_neg, neg_mul, neg_mul, mul_comm (starRingEnd ℂ c) c, Complex.mul_conj, Complex.neg_re]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]
      ring
    rw [hc1, hc2, hc3] at hv
    have hfac : h.omega * (h.alpha * h.omega - Complex.normSq c) ≥ 0 := by linarith
    have ho : 0 < h.omega := h.omega_pos
    have hsub : 0 ≤ h.alpha * h.omega - Complex.normSq c := by nlinarith
    linarith [hdet_eq]
  · intro hle v
    rw [chiTable_quadForm_re]
    have hdet : Complex.normSq c ≤ h.alpha * h.omega := by linarith [hdet_eq]
    have ho : 0 < h.omega := h.omega_pos
    have hid : h.omega * (h.omega * Complex.normSq (v 0) + h.alpha * Complex.normSq (v 1) +
        2 * (starRingEnd ℂ (v 0) * c * v 1).re) =
        Complex.normSq ((h.omega : ℂ) * v 0 + c * v 1) +
        (h.alpha * h.omega - Complex.normSq c) * Complex.normSq (v 1) := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      ring
    have hrhs : 0 ≤ Complex.normSq ((h.omega : ℂ) * v 0 + c * v 1) +
        (h.alpha * h.omega - Complex.normSq c) * Complex.normSq (v 1) :=
      add_nonneg (Complex.normSq_nonneg _) (mul_nonneg (by linarith) (Complex.normSq_nonneg _))
    rw [← hid] at hrhs
    nlinarith

theorem chiTable_det_zero_iff_sphere (h : Hinge) (c : ℂ) :
    (chiTable h c).det = 0 ↔ blochNormSq h c = 1 := by
  rw [chiTable_det_eq_bloch]
  constructor
  · intro hz
    have hre := congrArg Complex.re hz
    simp at hre
    linarith
  · intro hb
    rw [hb]; simp

/-- Rank-one outer product matrix `v v*`. -/
noncomputable def outer (v : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => v i * starRingEnd ℂ (v j)

/-- Pure spinor / membrane amplitude vector with relative phase `beta`:
`v(β) = (sqrt omega * e^{i β / 2}, sqrt alpha * e^{-i β / 2})`. -/
noncomputable def ampVec (h : Hinge) (β : ℝ) : Fin 2 → ℂ :=
  ![↑(Real.sqrt h.omega) * Complex.exp (↑(β / 2) * I),
    ↑(Real.sqrt h.alpha) * Complex.exp (-↑(β / 2) * I)]

theorem ampVec_unit (h : Hinge) (β : ℝ) :
    Complex.normSq (ampVec h β 0) + Complex.normSq (ampVec h β 1) = 1 := by
  have h0 : Complex.normSq (ampVec h β 0) = h.omega := by
    change Complex.normSq (↑(Real.sqrt h.omega) * Complex.exp (↑(β / 2) * I)) = h.omega
    rw [map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt h.omega_pos.le,
      Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    ring
  have h1 : Complex.normSq (ampVec h β 1) = h.alpha := by
    change Complex.normSq (↑(Real.sqrt h.alpha) * Complex.exp (-↑(β / 2) * I)) = h.alpha
    rw [map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt h.alpha_pos.le,
      Complex.normSq_eq_norm_sq, show -↑(β / 2) * I = ↑(-(β / 2)) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
    ring
  rw [h0, h1, add_comm]
  exact h.sum_one

theorem outer_ampVec_eq_chiTable (h : Hinge) (β : ℝ) :
    outer (ampVec h β) = chiTable h (↑(Real.sqrt (h.alpha * h.omega)) * Complex.exp (↑β * I)) := by
  have hexp_sq : Complex.exp (↑β / 2 * I) * starRingEnd ℂ (Complex.exp (-(↑β / 2 * I))) =
      Complex.exp (↑β * I) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    rw [map_neg, map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring
  have hexp0 : Complex.exp (↑β / 2 * I) * starRingEnd ℂ (Complex.exp (↑β / 2 * I)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,
      show ↑β / 2 * I = ↑(β / 2) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]; norm_num
  have hexp1 : Complex.exp (-(↑β / 2 * I)) * starRingEnd ℂ (Complex.exp (-(↑β / 2 * I))) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,
      show -(↑β / 2 * I) = ↑(-(β / 2)) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]; norm_num
  have hsqrt_mul : Real.sqrt h.omega * Real.sqrt h.alpha = Real.sqrt (h.alpha * h.omega) := by
    rw [← Real.sqrt_mul h.omega_pos.le, mul_comm]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [outer, ampVec, chiTable]
  · rw [show (↑(Real.sqrt h.omega) * Complex.exp (↑β / 2 * I)) *
        (↑(Real.sqrt h.omega) * starRingEnd ℂ (Complex.exp (↑β / 2 * I))) =
        ↑(Real.sqrt h.omega * Real.sqrt h.omega) *
          (Complex.exp (↑β / 2 * I) * starRingEnd ℂ (Complex.exp (↑β / 2 * I))) by
        push_cast; ring]
    rw [Real.mul_self_sqrt h.omega_pos.le, hexp0, mul_one]
  · rw [show (↑(Real.sqrt h.omega) * Complex.exp (↑β / 2 * I)) *
        (↑(Real.sqrt h.alpha) * starRingEnd ℂ (Complex.exp (-(↑β / 2 * I)))) =
        ↑(Real.sqrt h.omega * Real.sqrt h.alpha) *
          (Complex.exp (↑β / 2 * I) * starRingEnd ℂ (Complex.exp (-(↑β / 2 * I)))) by
        push_cast; ring]
    rw [hsqrt_mul, hexp_sq]
  · rw [show (↑(Real.sqrt h.alpha) * Complex.exp (-(↑β / 2 * I))) *
        (↑(Real.sqrt h.omega) * starRingEnd ℂ (Complex.exp (↑β / 2 * I))) =
        starRingEnd ℂ (↑(Real.sqrt h.omega * Real.sqrt h.alpha) *
          (Complex.exp (↑β / 2 * I) * starRingEnd ℂ (Complex.exp (-(↑β / 2 * I))))) by
        rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_conj]; push_cast; ring]
    rw [hsqrt_mul, hexp_sq, map_mul, Complex.conj_ofReal]
  · rw [show (↑(Real.sqrt h.alpha) * Complex.exp (-(↑β / 2 * I))) *
        (↑(Real.sqrt h.alpha) * starRingEnd ℂ (Complex.exp (-(↑β / 2 * I)))) =
        ↑(Real.sqrt h.alpha * Real.sqrt h.alpha) *
          (Complex.exp (-(↑β / 2 * I)) * starRingEnd ℂ (Complex.exp (-(↑β / 2 * I)))) by
        push_cast; ring]
    rw [Real.mul_self_sqrt h.alpha_pos.le, hexp1, mul_one]

theorem chiTable_det_zero_iff_outer (h : Hinge) (c : ℂ) :
    (chiTable h c).det = 0 ↔
      ∃ v : Fin 2 → ℂ, Complex.normSq (v 0) + Complex.normSq (v 1) = 1 ∧ chiTable h c = outer v := by
  constructor
  · intro hdet
    rw [chiTable_det] at hdet
    have hre := congrArg Complex.re hdet
    simp at hre
    have hns : Complex.normSq c = h.alpha * h.omega := by linarith
    have hc_norm : ‖c‖ = Real.sqrt (h.alpha * h.omega) := by
      rw [← Real.sqrt_sq (norm_nonneg c), ← Complex.normSq_eq_norm_sq, hns]
    set β : ℝ := Complex.arg c
    have hc_polar : c = ↑(Real.sqrt (h.alpha * h.omega)) * Complex.exp (↑β * I) := by
      have hpa := Complex.norm_mul_exp_arg_mul_I c
      rw [hc_norm] at hpa
      exact hpa.symm
    refine ⟨ampVec h β, ampVec_unit h β, ?_⟩
    rw [hc_polar, outer_ampVec_eq_chiTable]
  · rintro ⟨v, _, hv⟩
    rw [hv, outer, Matrix.det_fin_two]
    simp only [Matrix.of_apply]
    ring

/-! ## Connection and reconciliation with the model's quaternion `χ` (`ChiIsTheFirstStorey`) -/

theorem quat_normSq_z1_z2 (q : ℍ[ℝ]) :
    Complex.normSq (z1 q) + Complex.normSq (z2 q) = Quaternion.normSq q := by
  simp [z1, z2, Quaternion.normSq_def', Complex.normSq_apply]
  ring

theorem quat_outer_table (q : ℍ[ℝ]) (hq : q ∈ unitSphere)
    (hz1 : z1 q ≠ 0) (hz2 : z2 q ≠ 0) :
    let h : Hinge := ⟨Complex.normSq (z2 q), Complex.normSq (z1 q),
      Complex.normSq_pos.mpr hz2, Complex.normSq_pos.mpr hz1,
      by rw [add_comm, quat_normSq_z1_z2]; exact hq⟩
    outer ![z1 q, z2 q] = chiTable h (z1 q * starRingEnd ℂ (z2 q)) ∧
      (chiTable h (z1 q * starRingEnd ℂ (z2 q))).det = 0 := by
  intro h
  have hout : outer ![z1 q, z2 q] = chiTable h (z1 q * starRingEnd ℂ (z2 q)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [outer, chiTable, h]
    · exact Complex.mul_conj (z1 q)
    · rw [mul_comm]
    · exact Complex.mul_conj (z2 q)
  refine ⟨hout, ?_⟩
  rw [← hout, outer, Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  ring

/-- Reconciling `project rules` ("one χ's square is light-like and does not see its phase") with
the Bloch table: under `q ↦ q * cexp φ`, `z1 * z2` (the `i`-axis of `q i q̄`) is **phase-blind**,
whereas the Bloch table off-diagonal `z1 * conj z2` (the `(j, k)` adjoint plane) turns by `e^{2 i φ}`. -/
theorem quat_phase_reconciliation (q : ℍ[ℝ]) (φ : ℝ) :
    (z1 (q * TopDown.Dynamics.Body.DiracWalk.cexp φ) * z2 (q * TopDown.Dynamics.Body.DiracWalk.cexp φ) = z1 q * z2 q) ∧
    (z1 (q * TopDown.Dynamics.Body.DiracWalk.cexp φ) * starRingEnd ℂ (z2 (q * TopDown.Dynamics.Body.DiracWalk.cexp φ)) =
      Complex.exp (2 * ↑φ * I) * (z1 q * starRingEnd ℂ (z2 q))) ∧
    Quaternion.normSq (q * TopDown.Dynamics.Body.DiracWalk.cexp φ) = Quaternion.normSq q := by
  obtain ⟨h1, h2⟩ := phase_on_components q φ
  have hblind := (square_blind_to_phase q φ).1
  refine ⟨?_, ?_, hblind⟩
  · rw [h1, h2]
    have hmul : Complex.exp (↑φ * I) * Complex.exp (-(↑φ * I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    calc Complex.exp (↑φ * I) * z1 q * (Complex.exp (-(↑φ * I)) * z2 q)
        = (Complex.exp (↑φ * I) * Complex.exp (-(↑φ * I))) * (z1 q * z2 q) := by ring
      _ = z1 q * z2 q := by rw [hmul, one_mul]
  · rw [h1, h2, map_mul]
    have hconj : starRingEnd ℂ (Complex.exp (-(↑φ * I))) = Complex.exp (↑φ * I) := by
      rw [← Complex.exp_conj, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 1; ring
    rw [hconj]
    calc Complex.exp (↑φ * I) * z1 q * (Complex.exp (↑φ * I) * starRingEnd ℂ (z2 q))
        = (Complex.exp (↑φ * I) * Complex.exp (↑φ * I)) * (z1 q * starRingEnd ℂ (z2 q)) := by ring
      _ = Complex.exp (2 * ↑φ * I) * (z1 q * starRingEnd ℂ (z2 q)) := by
          rw [← Complex.exp_add]
          congr 2; ring

#print axioms chiTable_isHermitian
#print axioms chiTable_trace_one
#print axioms chiTable_pauli_decomp
#print axioms chiTable_det
#print axioms chiTable_det_eq_bloch
#print axioms chiTable_det_eq_det4
#print axioms chiTable_posSemidef_iff
#print axioms chiTable_det_zero_iff_sphere
#print axioms ampVec_unit
#print axioms outer_ampVec_eq_chiTable
#print axioms chiTable_det_zero_iff_outer
#print axioms quat_outer_table
#print axioms quat_phase_reconciliation

end Mixed.Counts.ChiAsATable
