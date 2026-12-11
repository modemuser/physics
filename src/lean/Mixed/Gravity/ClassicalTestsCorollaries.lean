import Mathlib
import Mixed.Gravity.LightBendingFromTheRay
import Physics.Gravity.GravityTests
import Physics.Gravity.PerihelionFromTheShares
import Mixed.Gravity.PhotonSphereAndLastOrbit
import Mixed.Gravity.CircularOrbitsFromTheMotion

/-!
# Classical Tests Collected Under Light Speed `N / ψ²` (`ClassicalTestsCorollaries`)

**Records:** CRY-1597
**Shows:**
- Proves the main results (light_speed_formula, classical_tests_collected) on the module's objects.
**Does not show:**
- That `C = N / ψ²` is light's speed (`CRY-640`, rule 2) and `U = M / ρ` (`CRY-775`).
- `bending_from_the_ray` takes Fermat's principle of index `1/C`.
- `shapiro_delay` integrates the first-order index `1 + 2M/r` along a straight segment `[x₁, x₂]`.
- `perihelion_from_the_shares` takes `Is chain Geodesic` (`G2` derives this from `geodesicEq4`).
**Rests on:** none (mathematics only)
-/

namespace Mixed.Gravity.ClassicalTestsCorollaries

open Physics.Gravity.TwoRulesGiveSchwarzschild (N psi C C_eq_N_div)
open Mixed.Gravity.LightBendingFromTheRay (rayU0 rayDeflection bending_from_the_ray)
open Physics.Gravity.GravityTests (index_bound shapiro_delay)
open Physics.Gravity.PerihelionFromTheShares (arealR apsidalAngle perihelion_from_the_shares)
open Physics.Gravity.EpicyclicPrecessionFromTheShares (V_iso)
open Mixed.Gravity.PhotonSphereAndLastOrbit (V_null_iso photon_sphere_iff)
open Mixed.Gravity.CircularOrbitsFromTheMotion (IsCircularMotion circle_in_the_motion_iff)
open Mixed.Gravity.GeodesicWithAngles (angMom4)

/-- **Coordinate light speed in `u = U / 2 = M / (2 ρ)`:**
    `C (2 * u) = (1 - u) / (1 + u)³ = N (2 * u) / ψ(2 * u)²`. -/
theorem light_speed_formula (u : ℝ) (hu1 : -1 < u) (hu2 : u < 1) :
    C (2 * u) = N (2 * u) / psi (2 * u) ^ 2 ∧
    C (2 * u) = (1 - u) / (1 + u) ^ 3 := by
  have h1 : -2 < 2 * u := by linarith
  have h2 : 2 * u < 2 := by linarith
  refine ⟨C_eq_N_div h1 h2, ?_⟩
  rw [C_eq_N_div h1 h2]
  simp only [N, psi, Physics.Gravity.TwoRulesGiveSchwarzschild.alpha,
    Physics.Gravity.TwoRulesGiveSchwarzschild.omega]
  have hpos : 0 < 1 + u := by linarith
  field_simp [hpos.ne']

/-- **All classical gravity tests collected with explicit hypotheses (cited, none redone):**
    1. Light speed formula `C(2u) = N/ψ² = (1 - u)/(1 + u)³`.
    2. Exact light bending `Δφ = 4M/b + O(M²/b²)` from Fermat ray (`bending_from_the_ray`).
    3. Pointwise first-order index bound `|1/C(U) - (1 + 2U)| ≤ 4 U²` (`index_bound`) and
       straight-path delay integral `∫_{x₁}^{x₂} (1 + 2M/√(x²+b²)) = ... + 2M ln(...)` (`shapiro_delay`).
    4. Perihelion advance `Δφ = 6π M / p + O((M/p)²)` (`perihelion_from_the_shares`).
    5. Photon sphere at `arealR = 3M` (`photon_sphere_iff`) and circular massive motions for
       `R > 3M` with stability `↔ R > 6M` (`circle_in_the_motion_iff`). -/
theorem classical_tests_collected :
    (∀ u : ℝ, -1 < u → u < 1 →
      C (2 * u) = N (2 * u) / psi (2 * u) ^ 2 ∧ C (2 * u) = (1 - u) / (1 + u) ^ 3) ∧
    (∀ M b : ℝ, 0 < M → 0 < b → 27 * M ^ 2 < b ^ 2 →
      let Δφ := rayDeflection (M * rayU0 M b)
      0 ≤ Δφ - 4 * M / b ∧
      (6 * M ≤ b → |Δφ - 4 * M / b| ≤ (36 * Real.pi + 16) * (M / b) ^ 2)) ∧
    (∀ U : ℝ, 0 ≤ U → U ≤ 1 → |1 / C U - (1 + 2 * U)| ≤ 4 * U ^ 2) ∧
    (∀ M b x₁ x₂ : ℝ, 0 < b →
      ∫ x in x₁..x₂, (1 + 2 * M / Real.sqrt (x ^ 2 + b ^ 2)) =
        (x₂ - x₁) + 2 * M * Real.log ((x₂ + Real.sqrt (x₂ ^ 2 + b ^ 2)) /
          (x₁ + Real.sqrt (x₁ ^ 2 + b ^ 2)))) ∧
    (∀ M p e : ℝ, 0 < M → 0 ≤ e → e < 1 → (6 + 2 * e) * M < p →
      let Δφ := apsidalAngle M p e - 2 * Real.pi
      0 ≤ Δφ - 6 * Real.pi * M / p ∧
      (9 * M ≤ p → |Δφ - 6 * Real.pi * M / p| ≤ 384 * Real.pi * (M / p) ^ 2)) ∧
    (∀ M L ρ₀ : ℝ, 0 < M → M / 2 < ρ₀ → L ≠ 0 →
      (deriv (V_null_iso M L) ρ₀ = 0 ↔ arealR M ρ₀ = 3 * M)) ∧
    (∀ M ρ₀ m : ℝ, 0 < M → M / 2 < ρ₀ → 0 < m →
      ((∃ X X' X'' : ℝ → Fin 4 → ℝ, IsCircularMotion M m ρ₀ X X' X'') ↔ 3 * M < arealR M ρ₀) ∧
      (∀ X X' X'' : ℝ → Fin 4 → ℝ, IsCircularMotion M m ρ₀ X X' X'' →
        (0 < deriv (deriv (V_iso M (angMom4 M (X 0) (X' 0) 0 1))) ρ₀ ↔ 6 * M < arealR M ρ₀))) := by
  refine ⟨light_speed_formula, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M b hM hb_pos hb
    obtain ⟨Δφ, hdef, _, _, _, _, _, hrem⟩ := bending_from_the_ray M b hM hb_pos hb
    subst hdef
    exact ⟨hrem.2.1, fun h6 => (hrem.2.2.2 h6).1⟩
  · exact fun U h0 h1 => index_bound h0 h1
  · intro M b x₁ x₂ hb
    simpa [mul_assoc] using shapiro_delay 2 M b x₁ x₂ hb
  · intro M p e hM he0 he1 hp
    obtain ⟨Δφ, hdef, _, _, _, hrem⟩ := perihelion_from_the_shares M p e hM ⟨he0, he1⟩ hp
    subst hdef
    exact ⟨hrem.1, hrem.2.2⟩
  · intro M L ρ₀ hM hρ₀ hL
    exact (photon_sphere_iff M L ρ₀ hM hρ₀ hL).1
  · intro M ρ₀ m hM hρ₀ hm
    have hc := circle_in_the_motion_iff M ρ₀ m hM hρ₀ hm
    exact ⟨hc.1, fun X X' X'' h => (hc.2 X X' X'' h).2.2.2.2.2⟩

end Mixed.Gravity.ClassicalTestsCorollaries
