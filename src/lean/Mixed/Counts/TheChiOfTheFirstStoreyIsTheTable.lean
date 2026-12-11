import Mathlib
import Physics.Counts.Chi
import Mixed.Counts.ChiIsTheFirstStorey
import TopDown.Chi.ChiFromQuaternion
import Mixed.Counts.ChiAsATable
import Physics.Counts.ThreeCoordinates

/-!
# The χ of the first storey is the table

**Records:** CRY-1349
**Shows:**
- Proves the main results (chiTableOfQuat_lightlike_and_null, chiTable_torus_phase, lattice chi and quaternion doublet) on the module's objects.
**Does not show:**
- Relies on imported bottom-up and top-down interfaces; does not derive the top-down target premises internally.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Counts.TheChiOfTheFirstStoreyIsTheTable

open Complex Matrix Real Quaternion
open Physics.E8.Ground
open Physics.Counts.Chi
open Mixed.Counts.ChiIsTheFirstStorey
open TopDown.Chi.ChiFromQuaternion
open Physics.Counts.ThreeCoordinates
open Mixed.Counts.ChiAsATable

/-- Hinge point attached to a unit quaternion `q ∈ unitSphere` with nonzero components `z1 q`, `z2 q`:
`alpha := |z2 q|²`, `omega := |z1 q|²`. -/
noncomputable def chiHinge (q : ℍ[ℝ]) (hq : q ∈ unitSphere)
    (hz1 : z1 q ≠ 0) (hz2 : z2 q ≠ 0) : Hinge where
  alpha := Complex.normSq (z2 q)
  omega := Complex.normSq (z1 q)
  alpha_pos := Complex.normSq_pos.mpr hz2
  omega_pos := Complex.normSq_pos.mpr hz1
  sum_one := by
    rw [add_comm, quat_normSq_z1_z2]
    exact hq

/-- The `2 × 2` Hermitian trace-1 table associated to `q ∈ unitSphere`. -/
noncomputable def chiTableOfQuat (q : ℍ[ℝ]) (hq : q ∈ unitSphere)
    (hz1 : z1 q ≠ 0) (hz2 : z2 q ≠ 0) : Matrix (Fin 2) (Fin 2) ℂ :=
  chiTable (chiHinge q hq hz1 hz2) (z1 q * starRingEnd ℂ (z2 q))

theorem chiTableOfQuat_lightlike_and_null (q : ℍ[ℝ]) (hq : q ∈ unitSphere)
    (hz1 : z1 q ≠ 0) (hz2 : z2 q ≠ 0) :
    let h := chiHinge q hq hz1 hz2
    let T := chiTableOfQuat q hq hz1 hz2
    T = outer ![z1 q, z2 q] ∧
    T.IsHermitian ∧
    Matrix.trace T = 1 ∧
    T.det = 0 ∧
    blochNormSq h (z1 q * starRingEnd ℂ (z2 q)) = 1 ∧
    TopDown.Chi.ManyChi.det4 (Quaternion.normSq q) (dirOf q) = 0 := by
  have hqot := quat_outer_table q hq hz1 hz2
  refine ⟨hqot.1.symm, chiTable_isHermitian _ _, chiTable_trace_one _ _, hqot.2, ?_,
    one_hand_null q⟩
  exact (chiTable_det_zero_iff_sphere _ _).mp hqot.2

/-- Under the E1 torus phase `q ↦ q * cexp φ`:
1. Both diagonal shares `(omega, alpha)` are invariant (`chiHinge` is preserved).
2. `q` remains in `unitSphere`.
3. `q i q̄` and `z1 * z2` are phase-blind (`square_blind_to_phase`).
4. The off-diagonal `c = z1 * conj z2` rotates by `exp(2 i φ)`, matching `adjoint_charges`. -/
theorem chiTable_torus_phase (q : ℍ[ℝ]) (hq : q ∈ unitSphere)
    (hz1 : z1 q ≠ 0) (hz2 : z2 q ≠ 0) (φ : ℝ) :
    let q' := q * TopDown.Dynamics.Body.DiracWalk.cexp φ
    have hq' : q' ∈ unitSphere := unitSphere.mul_mem hq (cexp_mem φ)
    have hz1' : z1 q' ≠ 0 := by
      rw [(phase_on_components q φ).1]
      exact mul_ne_zero (Complex.exp_ne_zero _) hz1
    have hz2' : z2 q' ≠ 0 := by
      rw [(phase_on_components q φ).2]
      exact mul_ne_zero (Complex.exp_ne_zero _) hz2
    chiHinge q' hq' hz1' hz2' = chiHinge q hq hz1 hz2 ∧
    (z1 q' * starRingEnd ℂ (z2 q') =
      Complex.exp (2 * ↑φ * I) * (z1 q * starRingEnd ℂ (z2 q))) ∧
    (z1 q' * z2 q' = z1 q * z2 q) ∧
    (q' * TopDown.Dynamics.Body.DiracWalk.Iq * star q' = q * TopDown.Dynamics.Body.DiracWalk.Iq * star q) ∧
    charge 1 = 2 := by
  intro q' hq' hz1' hz2'
  have hrec := quat_phase_reconciliation q φ
  have hdiag : chiHinge q' hq' hz1' hz2' = chiHinge q hq hz1 hz2 := by
    obtain ⟨hp1, hp2⟩ := phase_on_components q φ
    ext
    · change Complex.normSq (z2 q') = Complex.normSq (z2 q)
      rw [hp2, map_mul, Complex.normSq_eq_norm_sq,
        show -(↑φ * I) = ↑(-φ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      simp [Complex.normSq_eq_norm_sq]
    · change Complex.normSq (z1 q') = Complex.normSq (z1 q)
      rw [hp1, map_mul, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
      simp [Complex.normSq_eq_norm_sq]
  exact ⟨hdiag, hrec.2.1, hrec.1, (square_blind_to_phase q φ).2.1, adjoint_charges.2.1⟩

/-- Crystal `χ` in `Storeys.Chi` (`{v, -v}`) vs quaternion `χ` in `ChiIsTheFirstStorey` (`unitSphere ≃* SU(2)`):
every root pair of `Storeys.Chi` is in the Weyl orbit of `chiRoot`, has discrete size `2` (`{chiRoot, -chiRoot}`),
and `Storeys.Chi.first_storey` is `A1` matching `ChiIsTheFirstStorey.first_storey_is_A1` (`120` pairs). -/
theorem crystal_chi_and_quaternion_doublet :
    Storey 1 = {chiRoot, -chiRoot} ∧
    IsChi {chiRoot, -chiRoot} ∧
    pair chiRoot (-chiRoot) = -2 ∧
    Function.Bijective toSU2 ∧
    (∀ q ∈ unitSphere, ∀ hz1 : z1 q ≠ 0, ∀ hz2 : z2 q ≠ 0,
      ∀ hq : q ∈ unitSphere,
      (chiTableOfQuat q hq hz1 hz2).det = 0 ∧
      TopDown.Chi.ManyChi.det4 (Quaternion.normSq q) (dirOf q) = 0) := by
  refine ⟨storey_one, ⟨chiRoot, Physics.E8.Storeys.IsRoot.simple 0, rfl⟩, pair_chiRoot_neg,
    ⟨toSU2_injective, toSU2_surjective⟩, ?_⟩
  intro q _ hz1 hz2 hq
  exact ⟨(chiTableOfQuat_lightlike_and_null q hq hz1 hz2).2.2.2.1, one_hand_null q⟩

end Mixed.Counts.TheChiOfTheFirstStoreyIsTheTable

#print axioms Mixed.Counts.TheChiOfTheFirstStoreyIsTheTable.chiHinge
#print axioms Mixed.Counts.TheChiOfTheFirstStoreyIsTheTable.chiTableOfQuat_lightlike_and_null
#print axioms Mixed.Counts.TheChiOfTheFirstStoreyIsTheTable.chiTable_torus_phase
#print axioms Mixed.Counts.TheChiOfTheFirstStoreyIsTheTable.crystal_chi_and_quaternion_doublet