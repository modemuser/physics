import Mathlib
import Mixed.Gravity.TheTestsForTheSlopesMetric
import Physics.Gravity.NothingInsideOneStatement

/-!
# From a Field of Counts `(E(ρ), Q(ρ))` to the Slope `U = 2u` and All Tests (`CountsToTheSlope`)

**Records:** CRY-1687
**Shows:**
- Proves the main results (shares_and_u_from_counts, u_le_one_of_nat_counts, radial_harmonic_u_iff_U, counts_to_the_slope) on the module's objects.
**Does not show:**
- Does not derive the radial harmonic equation for `uOfCounts cf` from the discrete `E_8` tick rule (`HarmonicOnTheNet`, `G4`); that remains an explicit READING hypothesis here. No `sorry`, no `axiom`, no `native_decide`.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Gravity.CountsToTheSlope

open Filter Topology
open Physics.Gravity.TwoRulesGiveSchwarzschild (N psi C)
open Mixed.Gravity.EinsteinAtRestFromTheShares (r3 space4 ricci4 einstein4 gShares4)
open Physics.Gravity.PerihelionFromTheShares (arealR apsidalAngle orbitE_sq orbitL_sq)
open Mixed.Gravity.LightBendingFromTheRay (n_tower rayU0 rayDeflection)
open Mixed.Gravity.TheSlopeIntoTheMetric (gFromSlope gFromSlopeInv)
open Physics.Gravity.NothingInside (isoInv)
open Physics.Gravity.NothingInsideOneStatement
  (alphaU omegaU psiU NU arealRU paper_dict_eq arealRU_eq_arealR nothing_inside_one_statement)
open Mixed.Gravity.TheTestsForTheSlopesMetric
  (N_of_g psi_sq_of_g C_of_g n_of_g arealR_of_g V_null_of_g V_iso_of_g
   geodesicEq_of_g metricNorm_of_g E_killing_of_g angMom_of_g IsCircularMotion_of_g
   tests_for_the_slopes_metric)

noncomputable section

/-- A radial field of positive natural counts `(E(ρ), Q(ρ))`. -/
structure CountField where
  E : ℝ → ℕ
  Q : ℝ → ℕ
  E_pos : ∀ ρ > 0, 0 < E ρ
  Q_pos : ∀ ρ > 0, 0 < Q ρ

/-- Empty share `α(ρ) = E(ρ) / (E(ρ) + Q(ρ))`. -/
def alphaOf (cf : CountField) (ρ : ℝ) : ℝ :=
  (cf.E ρ : ℝ) / ((cf.E ρ : ℝ) + (cf.Q ρ : ℝ))

/-- Carry share `ω(ρ) = Q(ρ) / (E(ρ) + Q(ρ))`. -/
def omegaOf (cf : CountField) (ρ : ℝ) : ℝ :=
  (cf.Q ρ : ℝ) / ((cf.E ρ : ℝ) + (cf.Q ρ : ℝ))

/-- Hinge parameter `u(ρ) = (Q(ρ) - E(ρ)) / (E(ρ) + Q(ρ))`. -/
def uOfCounts (cf : CountField) (ρ : ℝ) : ℝ :=
  ((cf.Q ρ : ℝ) - (cf.E ρ : ℝ)) / ((cf.E ρ : ℝ) + (cf.Q ρ : ℝ))

/-- Metric slope `U(ρ) = 2 * u(ρ)`. -/
def UOfCounts (cf : CountField) (ρ : ℝ) : ℝ :=
  2 * uOfCounts cf ρ

/-- Unconditionally from the counts: shares sum to `1`, lie in `(0, 1)`, and `u ≤ 1` (`-1 < u < 1`). -/
theorem shares_and_u_from_counts (cf : CountField) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < alphaOf cf ρ ∧ alphaOf cf ρ < 1 ∧
    0 < omegaOf cf ρ ∧ omegaOf cf ρ < 1 ∧
    alphaOf cf ρ + omegaOf cf ρ = 1 ∧
    omegaOf cf ρ - alphaOf cf ρ = uOfCounts cf ρ ∧
    -1 < uOfCounts cf ρ ∧ uOfCounts cf ρ < 1 ∧ uOfCounts cf ρ ≤ 1 := by
  have hEp : (0 : ℝ) < cf.E ρ := Nat.cast_pos.mpr (cf.E_pos ρ hρ)
  have hQp : (0 : ℝ) < cf.Q ρ := Nat.cast_pos.mpr (cf.Q_pos ρ hρ)
  have hSp : (0 : ℝ) < (cf.E ρ : ℝ) + (cf.Q ρ : ℝ) := by linarith
  refine ⟨div_pos hEp hSp, (div_lt_one hSp).2 (by linarith),
    div_pos hQp hSp, (div_lt_one hSp).2 (by linarith), ?_, ?_, ?_, ?_, ?_⟩
  · unfold alphaOf omegaOf; field_simp [hSp.ne']
  · unfold alphaOf omegaOf uOfCounts; field_simp [hSp.ne']
  · unfold uOfCounts; rw [lt_div_iff₀ hSp]; linarith
  · unfold uOfCounts; rw [div_lt_one hSp]; linarith
  · exact ((div_lt_one hSp).2 (by linarith)).le

/-- General bound `u ≤ 1` even if only `0 < E + Q` (nonnegative natural counts). -/
theorem u_le_one_of_nat_counts (E Q : ℕ) (hpos : 0 < E + Q) :
    ((Q : ℝ) - (E : ℝ)) / ((E : ℝ) + (Q : ℝ)) ≤ 1 := by
  have hE : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have hSp : (0 : ℝ) < (E : ℝ) + (Q : ℝ) := by exact_mod_cast hpos
  rw [div_le_one hSp]; linarith

/-- Explicit READING predicate: `UOfCounts cf` is radial harmonic on `(0, ∞)`, vanishes at `∞`,
    and has Gauss flux `4πM` (`0 < M`). -/
def IsRadialHarmonicWithFlux (U : ℝ → ℝ) (M : ℝ) : Prop :=
  (∀ ρ > 0, HasDerivAt (fun r => deriv U r) (-(2 / ρ) * deriv U ρ) ρ ∧
    DifferentiableAt ℝ U ρ) ∧
  Tendsto U atTop (𝓝 0) ∧
  0 < M ∧
  (∃ ρ₀ > 0, -4 * Real.pi * ρ₀ ^ 2 * deriv U ρ₀ = 4 * Real.pi * M)

/-- Equivalence between `U = 2u` being radial harmonic with flux `4πM` and `u` being radial
    harmonic with flux `4π(M/2)`. -/
theorem radial_harmonic_u_iff_U (cf : CountField) (M : ℝ) :
    IsRadialHarmonicWithFlux (UOfCounts cf) M ↔ IsRadialHarmonicWithFlux (uOfCounts cf) (M / 2) := by
  have hUu : UOfCounts cf = fun ρ => 2 * uOfCounts cf ρ := rfl
  constructor
  · rintro ⟨hODE, hTop, hM, ⟨ρ₀, hρ₀, hFlux⟩⟩
    have hu_fun : uOfCounts cf = fun ρ => (1 / 2 : ℝ) * UOfCounts cf ρ := by
      ext ρ; unfold UOfCounts; ring
    refine ⟨fun ρ hρ => ?_, ?_, by linarith, ⟨ρ₀, hρ₀, ?_⟩⟩
    · have hU := hODE ρ hρ
      have hdiff : DifferentiableAt ℝ (uOfCounts cf) ρ := by
        rw [hu_fun]; exact hU.2.const_mul (1 / 2)
      have hdu : (fun r => deriv (uOfCounts cf) r) = fun r => (1 / 2 : ℝ) * deriv (UOfCounts cf) r := by
        ext r; rw [hu_fun, deriv_const_mul_field]
      have hduρ : deriv (uOfCounts cf) ρ = (1 / 2 : ℝ) * deriv (UOfCounts cf) ρ := congrFun hdu ρ
      refine ⟨?_, hdiff⟩
      rw [hdu, hduρ]
      have h1 := hU.1.const_mul (1 / 2 : ℝ)
      have heq : (1 / 2 : ℝ) * (-(2 / ρ) * deriv (UOfCounts cf) ρ) =
          -(2 / ρ) * ((1 / 2 : ℝ) * deriv (UOfCounts cf) ρ) := by ring
      rwa [heq] at h1
    · rw [hu_fun]
      have := hTop.const_mul (1 / 2 : ℝ)
      simpa using this
    · have hdu : deriv (uOfCounts cf) ρ₀ = (1 / 2 : ℝ) * deriv (UOfCounts cf) ρ₀ := by
        rw [hu_fun, deriv_const_mul_field]
      rw [hdu]
      linear_combination (1 / 2 : ℝ) * hFlux
  · rintro ⟨hODE, hTop, hM, ⟨ρ₀, hρ₀, hFlux⟩⟩
    refine ⟨fun ρ hρ => ?_, ?_, by linarith, ⟨ρ₀, hρ₀, ?_⟩⟩
    · have hu := hODE ρ hρ
      have hdiff : DifferentiableAt ℝ (UOfCounts cf) ρ := by
        rw [hUu]; exact hu.2.const_mul 2
      have hdU : (fun r => deriv (UOfCounts cf) r) = fun r => 2 * deriv (uOfCounts cf) r := by
        ext r; rw [hUu, deriv_const_mul_field]
      have hdUρ : deriv (UOfCounts cf) ρ = 2 * deriv (uOfCounts cf) ρ := congrFun hdU ρ
      refine ⟨?_, hdiff⟩
      rw [hdU, hdUρ]
      have h1 := hu.1.const_mul (2 : ℝ)
      have heq : (2 : ℝ) * (-(2 / ρ) * deriv (uOfCounts cf) ρ) =
          -(2 / ρ) * (2 * deriv (uOfCounts cf) ρ) := by ring
      rwa [heq] at h1
    · rw [hUu]
      have := hTop.const_mul (2 : ℝ)
      simpa using this
    · have hdU : deriv (UOfCounts cf) ρ₀ = 2 * deriv (uOfCounts cf) ρ₀ := by
        rw [hUu, deriv_const_mul_field]
      rw [hdU]
      linear_combination (2 : ℝ) * hFlux

/-- **Main theorem (`G2`, Queue `G2`):**
    Given a `CountField` `cf` and the single explicit READING hypothesis `IsRadialHarmonicWithFlux (UOfCounts cf) M`:
    1. Purely from `cf`, `uOfCounts cf ρ ≤ 1` (`< 1`), which together with `u = M/(2ρ)` forces
       `M / 2 < ρ` and `2 * M < arealR M ρ` everywhere the positive counts live.
    2. Every classical test of `G1` holds for `(gFromSlope (UOfCounts cf), gFromSlopeInv (UOfCounts cf))`.
    3. The boundary statement `NothingInsideOneStatement.nothing_inside_one_statement` holds and
       connects `u ≤ 1` from the counts directly to the barrier `arealRU M ρ ≥ 2 * M`. -/
theorem counts_to_the_slope (cf : CountField) (M : ℝ)
    (hHarm : IsRadialHarmonicWithFlux (UOfCounts cf) M) :
    -- (A) Exact formula u(ρ) = M / (2ρ) and strict count bound M / 2 < ρ via u ≤ 1 from counts
    (∀ ρ > 0,
      uOfCounts cf ρ = M / (2 * ρ) ∧
      uOfCounts cf ρ ≤ 1 ∧
      M / 2 < ρ ∧
      alphaOf cf ρ = alphaU (uOfCounts cf ρ) ∧
      omegaOf cf ρ = omegaU (uOfCounts cf ρ) ∧
      2 * M < arealR M ρ) ∧
    -- (B) All of G1's classical GR tests for gFromSlope (UOfCounts cf)
    (((∀ ρ > 0, UOfCounts cf ρ = M / ρ) ∧
      (∀ X : Fin 4 → ℝ, M < 2 * r3 (space4 X) →
        (gFromSlope (UOfCounts cf) =ᶠ[𝓝 X] gShares4 M) ∧
        gFromSlope (UOfCounts cf) X * gFromSlopeInv (UOfCounts cf) X = 1 ∧
        ∀ μ ν : Fin 4,
          ricci4 (gFromSlope (UOfCounts cf)) (gFromSlopeInv (UOfCounts cf)) X μ ν = 0 ∧
          einstein4 (gFromSlope (UOfCounts cf)) (gFromSlopeInv (UOfCounts cf)) X μ ν = 0)) ∧
     ((∀ ρ : ℝ, M / 2 < ρ →
        N_of_g (gFromSlope (UOfCounts cf)) ![0, ρ, 0, 0] = (1 - M / (2 * ρ)) / (1 + M / (2 * ρ)) ∧
        psi_sq_of_g (gFromSlope (UOfCounts cf)) ![0, ρ, 0, 0] = (1 + M / (2 * ρ)) ^ 2 ∧
        C_of_g (gFromSlope (UOfCounts cf)) ![0, ρ, 0, 0] = (1 - M / (2 * ρ)) / (1 + M / (2 * ρ)) ^ 3 ∧
        n_of_g (gFromSlope (UOfCounts cf)) ![0, ρ, 0, 0] = n_tower M ρ ∧
        arealR_of_g (gFromSlope (UOfCounts cf)) ρ = arealR M ρ) ∧
      (∀ b : ℝ, 0 < b → 27 * M ^ 2 < b ^ 2 →
        let Δφ := rayDeflection (M * rayU0 M b)
        0 ≤ Δφ - 4 * M / b ∧
        (6 * M ≤ b → |Δφ - 4 * M / b| ≤ (36 * Real.pi + 16) * (M / b) ^ 2)) ∧
      (∀ b x₁ x₂ : ℝ, 0 < b →
        ∫ x in x₁..x₂, (1 + 2 * M / Real.sqrt (x ^ 2 + b ^ 2)) =
          (x₂ - x₁) + 2 * M * Real.log ((x₂ + Real.sqrt (x₂ ^ 2 + b ^ 2)) /
            (x₁ + Real.sqrt (x₁ ^ 2 + b ^ 2))))) ∧
     (∀ L ρ₀ : ℝ, M / 2 < ρ₀ → L ≠ 0 →
       (deriv (V_null_of_g (gFromSlope (UOfCounts cf)) L) ρ₀ = 0 ↔
         arealR_of_g (gFromSlope (UOfCounts cf)) ρ₀ = 3 * M) ∧
       (arealR_of_g (gFromSlope (UOfCounts cf)) ρ₀ = 3 * M →
         deriv (deriv (V_null_of_g (gFromSlope (UOfCounts cf)) L)) ρ₀ < 0)) ∧
     (∀ ρ₀ m : ℝ, M / 2 < ρ₀ → 0 < m →
       ((∃ X X' X'' : ℝ → Fin 4 → ℝ,
           IsCircularMotion_of_g (gFromSlope (UOfCounts cf)) (gFromSlopeInv (UOfCounts cf)) ρ₀ X X' X'') ↔
         3 * M < arealR_of_g (gFromSlope (UOfCounts cf)) ρ₀) ∧
       (∀ X X' X'' : ℝ → Fin 4 → ℝ,
         IsCircularMotion_of_g (gFromSlope (UOfCounts cf)) (gFromSlopeInv (UOfCounts cf)) ρ₀ X X' X'' →
         (0 < deriv (deriv (V_iso_of_g (gFromSlope (UOfCounts cf))
            (angMom_of_g (gFromSlope (UOfCounts cf)) (X 0) (X' 0) 0 1))) ρ₀ ↔
           6 * M < arealR_of_g (gFromSlope (UOfCounts cf)) ρ₀))) ∧
     (∀ p e : ℝ, 0 ≤ e → e < 1 → (6 + 2 * e) * M < p →
       let Δφ := apsidalAngle M p e - 2 * Real.pi
       (0 ≤ Δφ - 6 * Real.pi * M / p ∧
         (9 * M ≤ p → |Δφ - 6 * Real.pi * M / p| ≤ 384 * Real.pi * (M / p) ^ 2)) ∧
       ∃ X X' X'' : ℝ → Fin 4 → ℝ, ∃ ρ φ : ℝ → ℝ, ∃ τ₁ τ₂ : ℝ,
         0 < τ₁ ∧ τ₁ < τ₂ ∧
         (∀ τ μ, HasDerivAt (fun s => X s μ) (X' τ μ) τ ∧ HasDerivAt (fun s => X' s μ) (X'' τ μ) τ) ∧
         (∀ τ κ, geodesicEq_of_g (gFromSlope (UOfCounts cf)) (gFromSlopeInv (UOfCounts cf)) X X' X'' τ κ) ∧
         (∀ τ, M < 2 * r3 (space4 (X τ))) ∧
         metricNorm_of_g (gFromSlope (UOfCounts cf)) (X 0) (X' 0) = -1 ∧
         E_killing_of_g (gFromSlope (UOfCounts cf)) X X' 0 = Real.sqrt (orbitE_sq M p e) ∧
         angMom_of_g (gFromSlope (UOfCounts cf)) (X 0) (X' 0) 0 1 = Real.sqrt (orbitL_sq M p e) ∧
         arealR_of_g (gFromSlope (UOfCounts cf)) (ρ 0) = p / (1 - e) ∧
         arealR_of_g (gFromSlope (UOfCounts cf)) (ρ τ₁) = p / (1 + e) ∧
         arealR_of_g (gFromSlope (UOfCounts cf)) (ρ τ₂) = p / (1 - e) ∧
         φ τ₂ - φ 0 = apsidalAngle M p e)) ∧
    -- (C) Boundary theorem NothingInsideOneStatement (using u ≤ 1 from counts)
    ((∀ u : ℝ, 1 < u → alphaU u < 0) ∧
      (alphaU 1 = 0 ∧ NU 1 = 0 ∧ psiU 1 ^ 2 = 4 ∧ arealRU M (M / 2) = 2 * M) ∧
      (∀ ρ : ℝ, 0 < ρ →
        2 * M ≤ arealRU M ρ ∧
        (arealRU M ρ = 2 * M ↔ ρ = M / 2) ∧
        arealRU M (isoInv M ρ) = arealRU M ρ ∧
        isoInv M (isoInv M ρ) = ρ ∧
        (ρ < M / 2 ↔ M / 2 < isoInv M ρ))) := by
  have hG1 := tests_for_the_slopes_metric (UOfCounts cf) hHarm.1 hHarm.2.1 M hHarm.2.2.1 hHarm.2.2.2
  have hU : ∀ ρ > 0, UOfCounts cf ρ = M / ρ := hG1.1.1
  obtain ⟨_, hb1, hb2, hb3⟩ := nothing_inside_one_statement hHarm.2.2.1
  refine ⟨?_, hG1, ⟨hb1, hb2, hb3⟩⟩
  intro ρ hρ
  rcases shares_and_u_from_counts cf hρ with ⟨_, _, _, _, hsum, hdiff, _, hu_lt, hu_le⟩
  have hu : uOfCounts cf ρ = M / (2 * ρ) := by
    have h1 : 2 * uOfCounts cf ρ = M / ρ := hU ρ hρ
    linarith [show M / (2 * ρ) = (M / ρ) / 2 by ring]
  have hMρ : M / 2 < ρ := by
    have hlt1 : M / (2 * ρ) < 1 := by rw [← hu]; exact hu_lt
    have h2ρ : 0 < 2 * ρ := by positivity
    rw [div_lt_one h2ρ] at hlt1
    linarith
  have ha : alphaOf cf ρ = alphaU (uOfCounts cf ρ) := by
    unfold alphaU
    linarith
  have ho : omegaOf cf ρ = omegaU (uOfCounts cf ρ) := by
    unfold omegaU
    linarith
  have hRge := (hb3 ρ hρ).1
  have hReq := (hb3 ρ hρ).2.1
  have hRgt : 2 * M < arealR M ρ := by
    rw [← arealRU_eq_arealR]
    rcases lt_or_eq_of_le hRge with h | h
    · exact h
    · exfalso
      have hhalf : ρ = M / 2 := hReq.mp h.symm
      linarith
  exact ⟨hu, hu_le, hMρ, ha, ho, hRgt⟩

end
end Mixed.Gravity.CountsToTheSlope
