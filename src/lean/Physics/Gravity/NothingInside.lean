import Mathlib
import Physics.Gravity.PerihelionFromTheShares

/-!
# Nothing Inside the Horizon (`NothingInside`)

**Records:** CRY-1593
**Shows:**
- Proves the main results (counts_bound_u_le_one, nothing_inside_horizon) on the module's objects.
**Does not show:**
- Does not derive from the discrete dynamics whether a dynamic marking net stops before `α = 0` or hits `Q = B` in finite steps (see `CRY-739`, `CRY-1269`).
**Rests on:** ClockAndRulerRules, CountsNonNegative, HarmonicShares
-/

namespace Physics.Gravity.NothingInside

open Physics.Gravity.TwoRulesGiveSchwarzschild (alpha omega N psi C horizon)
open Physics.Gravity.PerihelionFromTheShares (arealR)

/-- Isotropic inversion map `ρ ↦ M^2 / (4 * ρ)` across the sphere `ρ = M / 2`. -/
noncomputable def isoInv (M ρ : ℝ) : ℝ := M ^ 2 / (4 * ρ)

/-- Non-negative counts `E ≥ 0, Q > 0` yield `u = (Q - E)/(Q + E) ≤ 1`, whereas `u > 1` forces
    negative share `alpha (2 * u) = (1 - u)/2 < 0`. -/
theorem counts_bound_u_le_one :
    (∀ E Q : ℕ, 0 < Q →
      0 ≤ (E : ℝ) / ((E : ℝ) + (Q : ℝ)) ∧
      ((Q : ℝ) - (E : ℝ)) / ((E : ℝ) + (Q : ℝ)) ≤ 1) ∧
    (∀ u : ℝ, 1 < u → (1 - u) / 2 < 0 ∧ alpha (2 * u) < 0) := by
  refine ⟨?_, ?_⟩
  · intro E Q hQ
    have hE : (0 : ℝ) ≤ (E : ℝ) := Nat.cast_nonneg E
    have hQp : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
    have hden : 0 < (E : ℝ) + (Q : ℝ) := by linarith
    refine ⟨div_nonneg hE hden.le, (div_le_one hden).mpr (by linarith)⟩
  · intro u hu
    have h1 : (1 - u) / 2 < 0 := by linarith
    have ha : alpha (2 * u) = (1 - u) / 2 := by unfold alpha; ring
    exact ⟨h1, ha ▸ h1⟩

/-- **Areal radius minimum (`2 M` at `ρ = M / 2`) and isotropic inversion (`r(M²/4ρ) = r(ρ)`):**
    the interior `0 < ρ < M/2` of the isotropic chart is the exterior `M/2 < ρ'` again. -/
theorem nothing_inside_horizon {M : ℝ} (hM : 0 < M) :
    (alpha 2 = 0 ∧ psi 2 ^ 2 = 4 ∧ N 2 * omega 2 = alpha 2 ∧ C 2 = 0) ∧
    (arealR M (M / 2) = 2 * M) ∧
    (∀ ρ : ℝ, 0 < ρ →
      2 * M ≤ arealR M ρ ∧
      (arealR M ρ = 2 * M ↔ ρ = M / 2) ∧
      arealR M (isoInv M ρ) = arealR M ρ ∧
      isoInv M (isoInv M ρ) = ρ ∧
      (ρ < M / 2 ↔ M / 2 < isoInv M ρ)) := by
  refine ⟨horizon, ?_, ?_⟩
  · simp only [arealR, psi, omega]
    have hM0 : M ≠ 0 := hM.ne'
    field_simp [hM0]
    ring
  · intro ρ hρ
    have hmin_eq : arealR M ρ - 2 * M = (ρ - M / 2) ^ 2 / ρ := by
      simp only [arealR, psi, omega]
      field_simp [hρ.ne']
      ring
    have hge : 2 * M ≤ arealR M ρ := by
      have hsq : 0 ≤ (ρ - M / 2) ^ 2 / ρ := div_nonneg (sq_nonneg _) hρ.le
      linarith [hmin_eq]
    have heq_iff : arealR M ρ = 2 * M ↔ ρ = M / 2 := by
      constructor
      · intro h
        have hz : (ρ - M / 2) ^ 2 / ρ = 0 := by linarith [hmin_eq]
        rw [div_eq_zero_iff] at hz
        rcases hz with hsq | hρ0
        · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        · exact absurd hρ0 hρ.ne'
      · intro h; rw [h]; simp only [arealR, psi, omega]; field_simp [hM.ne']; ring
    have hinv_eq : arealR M (isoInv M ρ) = arealR M ρ := by
      simp only [arealR, isoInv, psi, omega]
      field_simp [hρ.ne', hM.ne']
      ring
    have hinv_inv : isoInv M (isoInv M ρ) = ρ := by
      simp only [isoInv]
      field_simp [hρ.ne', hM.ne']
    have hswap : ρ < M / 2 ↔ M / 2 < isoInv M ρ := by
      simp only [isoInv]
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * ρ)]
      constructor
      · intro h
        nlinarith
      · intro h
        nlinarith
    exact ⟨hge, heq_iff, hinv_eq, hinv_inv, hswap⟩

end Physics.Gravity.NothingInside
