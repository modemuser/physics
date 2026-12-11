import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mixed.Counts.ChiAsATable
import Physics.Counts.TheMirrorIsAQuarter

/-!
# TheMirrorOnTheTable

**Records:** CRY-1318
**Shows:**
- Proves the main results (hingeFlip_involutive, hingeFlip_coords, equatorMirror_chiTable, equatorMirror_involutive, equatorMirror_bloch, equatorMirror_det, equatorMirror_posSemidef_iff, unitaryFlip_chiTable) on the module's objects.
**Does not show:**
- Relies on imported bottom-up and top-down interfaces; does not derive the top-down target premises internally.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Counts.TheMirrorOnTheTable

open Complex Matrix Real
open Physics.Counts.ThreeCoordinates
open Mixed.Counts.ChiAsATable
open Physics.Counts.TheMirrorIsAQuarter

/-- Swap `alpha` and `omega` on `Hinge` (equator reflection `u ↦ -u`). -/
def hingeFlip (h : Hinge) : Hinge where
  alpha := h.omega
  omega := h.alpha
  alpha_pos := h.omega_pos
  omega_pos := h.alpha_pos
  sum_one := by rw [add_comm]; exact h.sum_one

theorem hingeFlip_involutive (h : Hinge) : hingeFlip (hingeFlip h) = h := by
  ext <;> rfl

theorem hingeFlip_coords (h : Hinge) :
    (hingeFlip h).u = -h.u ∧
    (hingeFlip h).N = h.N⁻¹ ∧
    (hingeFlip h).phi = -h.phi ∧
    (hingeFlip h).theta = -h.theta ∧
    (hingeFlip h).lambda = Real.pi / 2 - h.lambda := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Hinge.u hingeFlip; ring
  · unfold Hinge.N hingeFlip; rw [inv_div]
  · unfold Hinge.phi hingeFlip
    have ha : 0 < h.alpha := h.alpha_pos
    have ho : 0 < h.omega := h.omega_pos
    rw [show h.alpha / h.omega = (h.omega / h.alpha)⁻¹ by rw [inv_div], Real.log_inv]
    ring
  · unfold Hinge.theta Hinge.u hingeFlip
    rw [show h.alpha - h.omega = -(h.omega - h.alpha) by ring, Real.arcsin_neg]
  · have h1 := h.theta_eq_two_lambda_sub_pi_div_two
    have h2 := (hingeFlip h).theta_eq_two_lambda_sub_pi_div_two
    have hth : (hingeFlip h).theta = -h.theta := by
      unfold Hinge.theta Hinge.u hingeFlip
      rw [show h.alpha - h.omega = -(h.omega - h.alpha) by ring, Real.arcsin_neg]
    linarith

/-- Antiunitary equator reflection `X ↦ σ₁ * conj(X) * σ₁` (keeps `c`, swaps diagonal). -/
noncomputable def equatorMirror (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  σ₁ * X.map (starRingEnd ℂ) * σ₁

/-- Unitary `σ₁ * X * σ₁` (conjugates `c`, swaps diagonal). -/
noncomputable def unitaryFlip (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  σ₁ * X * σ₁

/-- Antiunitary Wigner spin-flip `σ₂ * conj(X) * σ₂` (negates Bloch vector `n ↦ -n`). -/
noncomputable def wignerFlip (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  σ₂ * X.map (starRingEnd ℂ) * σ₂

theorem equatorMirror_chiTable (h : Hinge) (c : ℂ) :
    equatorMirror (chiTable h c) = chiTable (hingeFlip h) c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [equatorMirror, σ₁, chiTable, hingeFlip, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

theorem equatorMirror_involutive (h : Hinge) (c : ℂ) :
    equatorMirror (equatorMirror (chiTable h c)) = chiTable h c := by
  rw [equatorMirror_chiTable, equatorMirror_chiTable, hingeFlip_involutive]

theorem equatorMirror_bloch (h : Hinge) (c : ℂ) :
    blochX c = blochX c ∧
    blochY c = blochY c ∧
    blochZ (hingeFlip h) = -blochZ h := by
  refine ⟨rfl, rfl, ?_⟩
  unfold blochZ hingeFlip
  ring

theorem equatorMirror_det (h : Hinge) (c : ℂ) :
    (equatorMirror (chiTable h c)).det = (chiTable h c).det := by
  rw [equatorMirror_chiTable, chiTable_det, chiTable_det]
  congr 1
  unfold hingeFlip
  ring

theorem equatorMirror_posSemidef_iff (h : Hinge) (c : ℂ) :
    (∀ v : Fin 2 → ℂ, 0 ≤ (star v ⬝ᵥ (equatorMirror (chiTable h c) *ᵥ v)).re) ↔
      (∀ v : Fin 2 → ℂ, 0 ≤ (star v ⬝ᵥ (chiTable h c *ᵥ v)).re) := by
  rw [equatorMirror_chiTable, chiTable_posSemidef_iff, chiTable_posSemidef_iff]
  unfold blochNormSq blochZ hingeFlip
  have hsq : (h.alpha - h.omega) ^ 2 = (h.omega - h.alpha) ^ 2 := by ring
  rw [hsq]

theorem unitaryFlip_chiTable (h : Hinge) (c : ℂ) :
    unitaryFlip (chiTable h c) = chiTable (hingeFlip h) (starRingEnd ℂ c) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unitaryFlip, σ₁, chiTable, hingeFlip, Matrix.mul_apply, Fin.sum_univ_two]

theorem wignerFlip_chiTable (h : Hinge) (c : ℂ) :
    wignerFlip (chiTable h c) = chiTable (hingeFlip h) (-c) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [wignerFlip, σ₂, chiTable, hingeFlip, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two] <;>
    ring_nf <;>
    simp [Complex.I_sq]

/-! ## Contrast with limit-sphere quarter-turn inversion (`u ↦ 1/u`, `N ↦ -N`) -/

/-- Under limit-sphere inversion `u ↦ 1/u` (`Batch19.TheMirrorIsAQuarter`), for any hinge point
with `0 < u < 1` (`alpha < omega`), the inverted diagonal `(omega', alpha')` satisfies
`alpha' < 0 < 1 < omega'`, `N' = -N`, and any trace-1 Hermitian matrix with diagonal
`(omega', alpha')` has `det < 0` and is **NOT** positive semidefinite. -/
theorem limit_inversion_leaves_bloch_ball (h : Hinge) (hu : 0 < h.u) (c : ℂ) :
    let u' := h.u⁻¹
    let α' := Physics.Counts.TheMirrorIsAQuarter.alpha u'
    let ω' := Physics.Counts.TheMirrorIsAQuarter.omega u'
    let X' : Matrix (Fin 2) (Fin 2) ℂ := !![(ω' : ℂ), c; starRingEnd ℂ c, (α' : ℂ)]
    α' = -h.alpha / h.u ∧
    ω' = h.omega / h.u ∧
    α' + ω' = 1 ∧
    Physics.Counts.TheMirrorIsAQuarter.N u' = -h.N ∧
    α' < 0 ∧
    1 < ω' ∧
    (X'.det).re < 0 ∧
    ¬ (∀ v : Fin 2 → ℂ, 0 ≤ (star v ⬝ᵥ (X' *ᵥ v)).re) := by
  intro u' α' ω' X'
  have hu_ne : h.u ≠ 0 := hu.ne'
  have h1pu : 1 + h.u ≠ 0 := by linarith [h.u_mem_Ioo.1]
  have hα_eq : h.alpha = Physics.Counts.TheMirrorIsAQuarter.alpha h.u := by
    unfold Physics.Counts.TheMirrorIsAQuarter.alpha
    exact h.alpha_eq_of_u
  have hω_eq : h.omega = Physics.Counts.TheMirrorIsAQuarter.omega h.u := by
    unfold Physics.Counts.TheMirrorIsAQuarter.omega
    exact h.omega_eq_of_u
  have hN_eq : h.N = Physics.Counts.TheMirrorIsAQuarter.N h.u := by
    unfold Physics.Counts.TheMirrorIsAQuarter.N Hinge.N
    rw [← hα_eq, ← hω_eq]
  have hα' : α' = -h.alpha / h.u := by
    dsimp [α', u']
    rw [inv_alpha h.u hu_ne, ← hα_eq]
  have hω' : ω' = h.omega / h.u := by
    dsimp [ω', u']
    rw [inv_omega h.u hu_ne, ← hω_eq]
  have hsum' : α' + ω' = 1 := inv_shares_sum h.u hu_ne
  have hN' : Physics.Counts.TheMirrorIsAQuarter.N u' = -h.N := by
    rw [hN_eq]; exact inv_N h.u hu_ne h1pu
  have hα_neg : α' < 0 := by
    rw [hα']
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr h.alpha_pos) hu
  have hω_gt : 1 < ω' := by
    rw [hω', one_lt_div hu]
    unfold Hinge.u at hu ⊢
    linarith [h.sum_one, h.alpha_pos]
  have hdet_neg : (X'.det).re < 0 := by
    have hdet : X'.det = ((α' * ω' - Complex.normSq c : ℝ) : ℂ) := by
      dsimp [X']
      rw [Matrix.det_fin_two_of, Complex.mul_conj]
      push_cast; ring
    rw [hdet, Complex.ofReal_re]
    have hmul_neg : α' * ω' < 0 := mul_neg_of_neg_of_pos hα_neg (by linarith)
    linarith [Complex.normSq_nonneg c]
  have hnot_psd : ¬ (∀ v : Fin 2 → ℂ, 0 ≤ (star v ⬝ᵥ (X' *ᵥ v)).re) := by
    intro hpos
    have h1 := hpos ![0, 1]
    have hval : (star ![0, (1 : ℂ)] ⬝ᵥ (X' *ᵥ ![0, 1])).re = α' := by
      simp [X', dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [hval] at h1
    linarith
  exact ⟨hα', hω', hsum', hN', hα_neg, hω_gt, hdet_neg, hnot_psd⟩

#print axioms hingeFlip_involutive
#print axioms hingeFlip_coords
#print axioms equatorMirror_chiTable
#print axioms equatorMirror_involutive
#print axioms equatorMirror_bloch
#print axioms equatorMirror_det
#print axioms equatorMirror_posSemidef_iff
#print axioms unitaryFlip_chiTable
#print axioms wignerFlip_chiTable
#print axioms limit_inversion_leaves_bloch_ball

end Mixed.Counts.TheMirrorOnTheTable
