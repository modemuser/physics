import Mathlib
import Mixed.Gravity.NewtonsForceFromTheStress

/-!
# Newton's force for unequal masses on arbitrary and gradient-balance planes

**Records:** CRY-833
**Shows:**
- (a) `planeZ_weighted_stress_eq_Jst` and `planeZ_stress_unequal_masses`: for `-A < z₀ < A` and sub-horizon `M₁/(A+z₀) + M₂/(A-z₀) < 2` (in particular whenever `M₁ + M₂ < 2(A - |z₀|)`), at every point `X` with `space4 X = ![x, y, z₀]`: `N(U₂) ψ(U₂)² G₃₃(X) = Jst U₂ dU₂ ddU₂ (space4 X) 2 2 = JzzRad M₁ M₂ A z₀ ρ` (`ρ² =.
- (b) Mid-plane `z₀ = 0`: `N(U₂) ψ(U₂)² G₃₃ = 4 A² M₁ M₂ / (ρ² + A²)³` and `(1/8π) ∫_{ℝ²} N(U₂) ψ(U₂)² G₃₃ dA = M₁ M₂ / (2A)²`.
- (c) Arbitrary separating plane `-A < z₀ < A`: exact polynomial-over-radical antiderivative `Frad M₁ M₂ A z₀ ρ` satisfying `HasDerivAt (Frad M₁ M₂ A z₀) (¼ ρ JzzRad M₁ M₂ A z₀ ρ) ρ`, `Frad(0) = -M₁ M₂ / (2A)²`, `Frad(ρ) → 0` as `ρ → ∞`, and hence `(1/8π) ∫_{ℝ²} N(U₂) ψ(U₂)² G₃₃(x, y, z₀) dA = M₁ M₂ / (2A)²`.
- (d) Gradient-balance plane `z_bal = A (√M₁ - √M₂) / (√M₁ + √M₂)`: `-A < z_bal < A`, `M₁/(z_bal + A)² = M₂/(A - z_bal)²`, `dU₂(0, 0, z_bal) = 0`, and under `(√M₁ + √M₂)² < 4A` (or `M₁ + M₂ < 2A`), the flux through `z = z_bal` equals `M₁ M₂ / (2A)²`.
- (e) Collecting theorem `newtons_force_unequal_masses`. Units: `G = c = 1`.
**Does not show:**
- Relies on imported bottom-up and top-down interfaces; does not derive the top-down target premises internally.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Gravity.NewtonsForceUnequalMasses

open Real Filter Topology Finset MeasureTheory Set
open Physics.Gravity.TwoRulesGiveSchwarzschild
open Mixed.Gravity.EinsteinAtRestFromTheShares
open Mixed.Gravity.EinsteinAtRestWithSource
open Mixed.Gravity.StressOfTwoBodiesAtRest
open Mixed.Gravity.NewtonsForceFromTheStress

/-! ## §1. Arbitrary separating plane `z = z₀` geometry and sub-horizon domain -/

/-- The plane point `(p₀, p₁, z₀)` as a spacetime point (time coordinate `0`). -/
def planePointZ (z0 : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ := ![0, p 0, p 1, z0]

lemma space4_planePointZ (z0 : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    space4 (planePointZ z0 p) = ![p 0, p 1, z0] := by
  ext i; fin_cases i <;> simp [space4, planePointZ]

lemma planePointZ_zero (p : EuclideanSpace ℝ (Fin 2)) :
    planePointZ 0 p = planePoint p := rfl

lemma planeZ_geometry {A z0 x y : ℝ} (hzlo : -A < z0) (hzhi : z0 < A)
    {X : Fin 4 → ℝ} (hX : space4 X = ![x, y, z0]) :
    r3 (space4 X - botBody A) ^ 2 = x ^ 2 + y ^ 2 + (z0 + A) ^ 2 ∧
    r3 (space4 X - topBody A) ^ 2 = x ^ 2 + y ^ 2 + (z0 - A) ^ 2 ∧
    0 < A + z0 ∧ A + z0 ≤ r3 (space4 X - botBody A) ∧
    0 < A - z0 ∧ A - z0 ≤ r3 (space4 X - topBody A) ∧
    space4 X ≠ botBody A ∧ space4 X ≠ topBody A := by
  have h1 : r3 (space4 X - botBody A) ^ 2 = x ^ 2 + y ^ 2 + (z0 + A) ^ 2 := by
    rw [r3_sq]; simp [hX, botBody]
  have h2 : r3 (space4 X - topBody A) ^ 2 = x ^ 2 + y ^ 2 + (z0 - A) ^ 2 := by
    rw [r3_sq]; simp [hX, topBody]
  have haz : 0 < A + z0 := by linarith
  have hza : 0 < A - z0 := by linarith
  have p1 : 0 ≤ r3 (space4 X - botBody A) := by unfold r3; exact Real.sqrt_nonneg _
  have p2 : 0 ≤ r3 (space4 X - topBody A) := by unfold r3; exact Real.sqrt_nonneg _
  refine ⟨h1, h2, haz, ?_, hza, ?_, ?_, ?_⟩
  · apply le_of_sq_le_sq _ p1
    rw [h1]; nlinarith [sq_nonneg x, sq_nonneg y]
  · apply le_of_sq_le_sq _ p2
    rw [h2]; nlinarith [sq_nonneg x, sq_nonneg y]
  · intro h; have := congrFun h 2; simp [hX, botBody] at this; linarith
  · intro h; have := congrFun h 2; simp [hX, topBody] at this; linarith

lemma planeZ_mem_W2 {A z0 M1 M2 x y : ℝ} (hzlo : -A < z0) (hzhi : z0 < A)
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hU : M1 / (A + z0) + M2 / (A - z0) < 2)
    {X : Fin 4 → ℝ} (hX : space4 X = ![x, y, z0]) :
    space4 X ∈ W2 M1 M2 (botBody A) (topBody A) := by
  obtain ⟨_, _, haz, hr1, hza, hr2, hne1, hne2⟩ := planeZ_geometry hzlo hzhi hX
  have h1le : M1 / r3 (space4 X - botBody A) ≤ M1 / (A + z0) :=
    div_le_div_of_nonneg_left hM1 haz hr1
  have h2le : M2 / r3 (space4 X - topBody A) ≤ M2 / (A - z0) :=
    div_le_div_of_nonneg_left hM2 hza hr2
  have hU0 : 0 ≤ U2 M1 M2 (botBody A) (topBody A) (space4 X) := by
    unfold U2
    have p1 : 0 ≤ r3 (space4 X - botBody A) := by unfold r3; exact Real.sqrt_nonneg _
    have p2 : 0 ≤ r3 (space4 X - topBody A) := by unfold r3; exact Real.sqrt_nonneg _
    positivity
  refine ⟨hne1, hne2, by linarith, ?_⟩
  unfold U2
  linarith

lemma subhorizon_of_sum_lt {A z0 M1 M2 : ℝ} (hzlo : -A < z0) (hzhi : z0 < A)
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hsum : M1 + M2 < 2 * (A - |z0|)) :
    M1 / (A + z0) + M2 / (A - z0) < 2 := by
  have hd : 0 < A - |z0| := by
    rw [sub_pos, abs_lt]; exact ⟨hzlo, hzhi⟩
  have h1 : A - |z0| ≤ A + z0 := by
    linarith [neg_abs_le z0]
  have h2 : A - |z0| ≤ A - z0 := by
    linarith [le_abs_self z0]
  have d1 : M1 / (A + z0) ≤ M1 / (A - |z0|) := div_le_div_of_nonneg_left hM1 hd h1
  have d2 : M2 / (A - z0) ≤ M2 / (A - |z0|) := div_le_div_of_nonneg_left hM2 hd h2
  have hdiv : (M1 + M2) / (A - |z0|) < 2 := (div_lt_iff₀ hd).2 hsum
  linarith [show (M1 + M2) / (A - |z0|) = M1 / (A - |z0|) + M2 / (A - |z0|) by ring]

/-! ## §2. Exact weighted stress `N ψ² G₃₃ = J_zz` for unequal masses -/

/-- Radial integrand `J_zz(ρ)` on the plane `z = z₀` for masses `M₁, M₂` at `(0,0,∓A)`. -/
noncomputable def JzzRad (M1 M2 A z0 ρ : ℝ) : ℝ :=
  4 * A ^ 2 * M1 * M2 *
    (A ^ 4 + 2 * A ^ 2 * ρ ^ 2 - 2 * A ^ 2 * z0 ^ 2 +
      ρ ^ 4 - 4 * ρ ^ 2 * z0 ^ 2 + z0 ^ 4) /
    (Real.sqrt (ρ ^ 2 + (z0 + A) ^ 2) ^ 5 * Real.sqrt (ρ ^ 2 + (z0 - A) ^ 2) ^ 5)

/-- **(a.1)** On any sub-horizon plane point `space4 X = ![x, y, z₀]`, `N ψ² G₃₃ = Jst 2 2`. -/
theorem planeZ_weighted_stress_eq_Jst {A z0 M1 M2 x y : ℝ} (hzlo : -A < z0) (hzhi : z0 < A)
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hU : M1 / (A + z0) + M2 / (A - z0) < 2)
    {X : Fin 4 → ℝ} (hX : space4 X = ![x, y, z0]) :
    N (U2 M1 M2 (botBody A) (topBody A) (space4 X)) *
        psi (U2 M1 M2 (botBody A) (topBody A) (space4 X)) ^ 2 *
        einstein4 (g4 (U2 M1 M2 (botBody A) (topBody A)))
          (g4i (U2 M1 M2 (botBody A) (topBody A))) X (2 : Fin 3).succ (2 : Fin 3).succ =
      Jst (U2 M1 M2 (botBody A) (topBody A)) (dU2 M1 M2 (botBody A) (topBody A))
        (ddU2 M1 M2 (botBody A) (topBody A)) (space4 X) 2 2 := by
  have hm := planeZ_mem_W2 hzlo hzhi hM1 hM2 hU hX
  exact weighted_stress_is_polynomial (excess_U2 M1 M2 (botBody A) (topBody A)) hm
    (ddU2_symm M1 M2 (botBody A) (topBody A) (space4 X)) 2 2

/-- **(a.2)** Pointwise formula on `z = z₀`:
`N(U₂) ψ(U₂)² G₃₃ = JzzRad M₁ M₂ A z₀ √(x² + y²)`. -/
theorem planeZ_stress_unequal_masses {A z0 M1 M2 x y : ℝ} (hzlo : -A < z0) (hzhi : z0 < A)
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hU : M1 / (A + z0) + M2 / (A - z0) < 2)
    {X : Fin 4 → ℝ} (hX : space4 X = ![x, y, z0]) :
    N (U2 M1 M2 (botBody A) (topBody A) (space4 X)) *
        psi (U2 M1 M2 (botBody A) (topBody A) (space4 X)) ^ 2 *
        einstein4 (g4 (U2 M1 M2 (botBody A) (topBody A)))
          (g4i (U2 M1 M2 (botBody A) (topBody A))) X (2 : Fin 3).succ (2 : Fin 3).succ =
      JzzRad M1 M2 A z0 (Real.sqrt (x ^ 2 + y ^ 2)) := by
  have hm := planeZ_mem_W2 hzlo hzhi hM1 hM2 hU hX
  rw [einstein4_ij_U2_cross hm 2 2]
  have hr := (excess_U2 M1 M2 (botBody A) (topBody A)).range _ hm
  have h4 : 4 - U2 M1 M2 (botBody A) (topBody A) (space4 X) ^ 2 ≠ 0 := by
    nlinarith [hr.1, hr.2]
  rw [N_form hr.1, psi_form]
  have hB : 2 + U2 M1 M2 (botBody A) (topBody A) (space4 X) ≠ 0 := by
    intro h; linarith [hr.1]
  have hNpsi :
      ((2 - U2 M1 M2 (botBody A) (topBody A) (space4 X)) /
          (2 + U2 M1 M2 (botBody A) (topBody A) (space4 X))) *
        (1 + U2 M1 M2 (botBody A) (topBody A) (space4 X) / 2) ^ 2 *
        (2 * M1 * M2 * crossKernel (botBody A) (topBody A) (space4 X) 2 2 /
          (4 - U2 M1 M2 (botBody A) (topBody A) (space4 X) ^ 2)) =
      (1 / 2) * M1 * M2 * crossKernel (botBody A) (topBody A) (space4 X) 2 2 := by
    field_simp
    ring
  rw [hNpsi]
  obtain ⟨h1sq, h2sq, _, hr1_le, _, hr2_le, _, _⟩ := planeZ_geometry hzlo hzhi hX
  have hr1_pos : 0 < r3 (space4 X - botBody A) := by linarith
  have hr2_pos : 0 < r3 (space4 X - topBody A) := by linarith
  have hr1_eq : r3 (space4 X - botBody A) =
      Real.sqrt (Real.sqrt (x ^ 2 + y ^ 2) ^ 2 + (z0 + A) ^ 2) := by
    rw [Real.sq_sqrt (by positivity)]
    have p1 : 0 ≤ r3 (space4 X - botBody A) := hr1_pos.le
    have p2 : 0 ≤ Real.sqrt (x ^ 2 + y ^ 2 + (z0 + A) ^ 2) := Real.sqrt_nonneg _
    exact (sq_eq_sq₀ p1 p2).1 (by rw [h1sq, Real.sq_sqrt (by positivity)])
  have hr2_eq : r3 (space4 X - topBody A) =
      Real.sqrt (Real.sqrt (x ^ 2 + y ^ 2) ^ 2 + (z0 - A) ^ 2) := by
    rw [Real.sq_sqrt (by positivity)]
    have p1 : 0 ≤ r3 (space4 X - topBody A) := hr2_pos.le
    have p2 : 0 ≤ Real.sqrt (x ^ 2 + y ^ 2 + (z0 - A) ^ 2) := Real.sqrt_nonneg _
    exact (sq_eq_sq₀ p1 p2).1 (by rw [h2sq, Real.sq_sqrt (by positivity)])
  have c0 : space4 X 0 = x := by simp [hX]
  have c1 : space4 X 1 = y := by simp [hX]
  have c2 : space4 X 2 = z0 := by simp [hX]
  have b0 : botBody A 0 = 0 := by simp [botBody]
  have b1 : botBody A 1 = 0 := by simp [botBody]
  have b2 : botBody A 2 = -A := by simp [botBody]
  have t0 : topBody A 0 = 0 := by simp [topBody]
  have t1 : topBody A 1 = 0 := by simp [topBody]
  have t2 : topBody A 2 = A := by simp [topBody]
  unfold crossKernel JzzRad
  dsimp only
  simp only [Pi.sub_apply, ite_true, c0, c1, c2, b0, b1, b2, t0, t1, t2]
  rw [← hr1_eq, ← hr2_eq]
  have hr1_ne : r3 (space4 X - botBody A) ≠ 0 := hr1_pos.ne'
  have hr2_ne : r3 (space4 X - topBody A) ≠ 0 := hr2_pos.ne'
  have hrho : Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 :=
    Real.sq_sqrt (by positivity)
  generalize r3 (space4 X - botBody A) = r1 at h1sq hr1_ne ⊢
  generalize r3 (space4 X - topBody A) = r2 at h2sq hr2_ne ⊢
  rw [hrho]
  field_simp [hr1_ne, hr2_ne]
  have h1p4 : r1 ^ 4 = (x ^ 2 + y ^ 2 + (z0 + A) ^ 2) ^ 2 := by
    rw [show r1 ^ 4 = (r1 ^ 2) ^ 2 by ring, h1sq]
  have h2p4 : r2 ^ 4 = (x ^ 2 + y ^ 2 + (z0 - A) ^ 2) ^ 2 := by
    rw [show r2 ^ 4 = (r2 ^ 2) ^ 2 by ring, h2sq]
  have hrho4 : Real.sqrt (x ^ 2 + y ^ 2) ^ 4 = (x ^ 2 + y ^ 2) ^ 2 := by
    rw [show Real.sqrt (x ^ 2 + y ^ 2) ^ 4 = (Real.sqrt (x ^ 2 + y ^ 2) ^ 2) ^ 2 by ring, hrho]
  rw [h1p4, h2p4, h1sq, h2sq, hrho4]
  ring

/-! ## §3. Mid-plane `z₀ = 0` exact integrand and flux -/

lemma JzzRad_midplane (M1 M2 A ρ : ℝ) (hA : 0 < A) :
    JzzRad M1 M2 A 0 ρ = 4 * A ^ 2 * M1 * M2 / (ρ ^ 2 + A ^ 2) ^ 3 := by
  unfold JzzRad
  have hpos : 0 < ρ ^ 2 + A ^ 2 := by positivity
  have hr : Real.sqrt (ρ ^ 2 + (0 + A) ^ 2) = Real.sqrt (ρ ^ 2 + A ^ 2) := by
    congr 1; ring
  have hr' : Real.sqrt (ρ ^ 2 + (0 - A) ^ 2) = Real.sqrt (ρ ^ 2 + A ^ 2) := by
    congr 1; ring
  rw [hr, hr']
  have hsq : Real.sqrt (ρ ^ 2 + A ^ 2) ^ 2 = ρ ^ 2 + A ^ 2 := Real.sq_sqrt hpos.le
  have hpow : Real.sqrt (ρ ^ 2 + A ^ 2) ^ 5 * Real.sqrt (ρ ^ 2 + A ^ 2) ^ 5 =
      (ρ ^ 2 + A ^ 2) ^ 5 := by
    rw [show Real.sqrt (ρ ^ 2 + A ^ 2) ^ 5 * Real.sqrt (ρ ^ 2 + A ^ 2) ^ 5 =
      (Real.sqrt (ρ ^ 2 + A ^ 2) ^ 2) ^ 5 by ring, hsq]
  rw [hpow]
  field_simp [hpos.ne']
  ring

/-- **(b.1)** On the mid-plane `z = 0`, `N(U₂) ψ(U₂)² G₃₃ = 4 A² M₁ M₂ / (x² + y² + A²)³`. -/
theorem midplane_stress_unequal_masses {A M1 M2 x y : ℝ} (hA : 0 < A)
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hMA : M1 + M2 < 2 * A)
    {X : Fin 4 → ℝ} (hX : space4 X = ![x, y, 0]) :
    N (U2 M1 M2 (botBody A) (topBody A) (space4 X)) *
        psi (U2 M1 M2 (botBody A) (topBody A) (space4 X)) ^ 2 *
        einstein4 (g4 (U2 M1 M2 (botBody A) (topBody A)))
          (g4i (U2 M1 M2 (botBody A) (topBody A))) X (2 : Fin 3).succ (2 : Fin 3).succ =
      4 * A ^ 2 * M1 * M2 / ((x ^ 2 + y ^ 2) + A ^ 2) ^ 3 := by
  have hU : M1 / (A + 0) + M2 / (A - 0) < 2 := by
    rw [add_zero, sub_zero, ← add_div, div_lt_iff₀ hA]
    linarith
  rw [planeZ_stress_unequal_masses (by linarith) hA hM1 hM2 hU hX,
    JzzRad_midplane M1 M2 A (Real.sqrt (x ^ 2 + y ^ 2)) hA]
  rw [Real.sq_sqrt (by positivity)]

/-- **(b.2)** On the mid-plane `z = 0`, `(1/8π) ∫_{ℝ²} N(U₂) ψ(U₂)² G₃₃ dA = M₁ M₂ / (2A)²`. -/
theorem midplane_flux_unequal_masses {A M1 M2 : ℝ} (hA : 0 < A)
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hMA : M1 + M2 < 2 * A) :
    (1 / (8 * π)) * ∫ p : EuclideanSpace ℝ (Fin 2),
        N (U2 M1 M2 (botBody A) (topBody A) (space4 (planePoint p))) *
          psi (U2 M1 M2 (botBody A) (topBody A) (space4 (planePoint p))) ^ 2 *
          einstein4 (g4 (U2 M1 M2 (botBody A) (topBody A)))
            (g4i (U2 M1 M2 (botBody A) (topBody A))) (planePoint p)
            (2 : Fin 3).succ (2 : Fin 3).succ =
      M1 * M2 / (2 * A) ^ 2 := by
  have hpt : ∀ p : EuclideanSpace ℝ (Fin 2),
      N (U2 M1 M2 (botBody A) (topBody A) (space4 (planePoint p))) *
          psi (U2 M1 M2 (botBody A) (topBody A) (space4 (planePoint p))) ^ 2 *
          einstein4 (g4 (U2 M1 M2 (botBody A) (topBody A)))
            (g4i (U2 M1 M2 (botBody A) (topBody A))) (planePoint p)
            (2 : Fin 3).succ (2 : Fin 3).succ =
        (fun r : ℝ => 4 * A ^ 2 * M1 * M2 / (r ^ 2 + A ^ 2) ^ 3) ‖p‖ := by
    intro p
    rw [midplane_stress_unequal_masses hA hM1 hM2 hMA (space4_planePoint p)]
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt (by positivity)]
  simp_rw [hpt]
  rw [integral_fun_norm_addHaar volume (fun r : ℝ => 4 * A ^ 2 * M1 * M2 / (r ^ 2 + A ^ 2) ^ 3)]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul, nsmul_eq_mul]
  have hvol : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = π := by
    simp [Measure.real, Real.pi_pos.le]
  rw [hvol]
  have hrad : ∫ y in Ioi (0 : ℝ), y * (4 * A ^ 2 * M1 * M2 / (y ^ 2 + A ^ 2) ^ 3) =
      M1 * M2 / A ^ 2 := by
    have hmul : ∀ ρ : ℝ, ρ * (4 * A ^ 2 * M1 * M2 / (ρ ^ 2 + A ^ 2) ^ 3) =
        (4 * A ^ 2 * M1 * M2) * (ρ / (ρ ^ 2 + A ^ 2) ^ 3) := by intro ρ; ring
    simp_rw [hmul]
    rw [integral_const_mul, Physics.Gravity.ForceFromTheStress.radial_integral A hA]
    field_simp [hA.ne']
  norm_num at hrad ⊢
  rw [hrad]
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi, hA.ne']
  ring

/-! ## §4. Arbitrary separating plane `-A < z₀ < A`: radial FTC and 2D flux -/

/-- Inner degree-6 polynomial in `ρ` appearing in the radial antiderivative `Frad`. -/
noncomputable def Qinner (A z0 ρ : ℝ) : ℝ :=
  -A ^ 6 + A ^ 4 * ρ ^ 2 + 3 * A ^ 4 * z0 ^ 2 + 3 * A ^ 2 * ρ ^ 4 -
    3 * A ^ 2 * z0 ^ 4 + ρ ^ 6 + 3 * ρ ^ 4 * z0 ^ 2 + 3 * ρ ^ 2 * z0 ^ 4 + z0 ^ 6

/-- Exact radial antiderivative of `(1 / 4) * ρ * JzzRad M₁ M₂ A z₀ ρ` on any plane `z = z₀`
with `-A < z₀ < A`. -/
noncomputable def Frad (M1 M2 A z0 ρ : ℝ) : ℝ :=
  (M1 * M2 / (8 * A ^ 2)) *
    (Qinner A z0 ρ /
      (Real.sqrt (ρ ^ 2 + (z0 + A) ^ 2) ^ 3 * Real.sqrt (ρ ^ 2 + (z0 - A) ^ 2) ^ 3) - 1)

lemma Frad_zero {A z0 M1 M2 : ℝ} (hA : 0 < A) (hzlo : -A < z0) (hzhi : z0 < A) :
    Frad M1 M2 A z0 0 = -(M1 * M2 / (2 * A) ^ 2) := by
  unfold Frad Qinner
  have haz : 0 < z0 + A := by linarith
  have hza : 0 < A - z0 := by linarith
  have hr1 : Real.sqrt (0 ^ 2 + (z0 + A) ^ 2) = z0 + A := by
    rw [zero_pow (by norm_num), zero_add, Real.sqrt_sq haz.le]
  have hr2 : Real.sqrt (0 ^ 2 + (z0 - A) ^ 2) = A - z0 := by
    rw [zero_pow (by norm_num), zero_add, show (z0 - A) ^ 2 = (A - z0) ^ 2 by ring,
      Real.sqrt_sq hza.le]
  rw [hr1, hr2]
  have hne1 : z0 + A ≠ 0 := haz.ne'
  have hne2 : A - z0 ≠ 0 := hza.ne'
  have hQ : -A ^ 6 + A ^ 4 * 0 ^ 2 + 3 * A ^ 4 * z0 ^ 2 + 3 * A ^ 2 * 0 ^ 4 -
      3 * A ^ 2 * z0 ^ 4 + 0 ^ 6 + 3 * 0 ^ 4 * z0 ^ 2 + 3 * 0 ^ 2 * z0 ^ 4 + z0 ^ 6 =
      -((z0 + A) ^ 3 * (A - z0) ^ 3) := by ring
  rw [hQ]
  field_simp [hA.ne', hne1, hne2]
  ring

lemma continuous_Frad {A z0 M1 M2 : ℝ} (hzlo : -A < z0) (hzhi : z0 < A) :
    Continuous (Frad M1 M2 A z0) := by
  unfold Frad Qinner
  have haz : 0 < (z0 + A) ^ 2 := sq_pos_of_ne_zero (by linarith)
  have hza : 0 < (z0 - A) ^ 2 := sq_pos_of_ne_zero (by linarith)
  have hne : ∀ ρ : ℝ,
      Real.sqrt (ρ ^ 2 + (z0 + A) ^ 2) ^ 3 * Real.sqrt (ρ ^ 2 + (z0 - A) ^ 2) ^ 3 ≠ 0 := by
    intro ρ
    have h1 : 0 < ρ ^ 2 + (z0 + A) ^ 2 := by positivity
    have h2 : 0 < ρ ^ 2 + (z0 - A) ^ 2 := by positivity
    exact mul_ne_zero (pow_ne_zero 3 (Real.sqrt_pos.2 h1).ne')
      (pow_ne_zero 3 (Real.sqrt_pos.2 h2).ne')
  refine continuous_const.mul ((Continuous.div ?_ ?_ hne).sub continuous_const)
  · continuity
  · continuity

lemma tendsto_Frad_atTop (M1 M2 A z0 : ℝ) :
    Tendsto (Frad M1 M2 A z0) atTop (𝓝 0) := by
  have hQ_lim : Tendsto (fun ρ : ℝ => Qinner A z0 ρ / ρ ^ 6) atTop (𝓝 1) := by
    have hev : (fun ρ : ℝ => Qinner A z0 ρ / ρ ^ 6) =ᶠ[atTop]
        (fun ρ : ℝ =>
          1 + (3 * A ^ 2 + 3 * z0 ^ 2) / ρ ^ 2 + (A ^ 4 + 3 * z0 ^ 4) / ρ ^ 4 +
            (-A ^ 6 + 3 * A ^ 4 * z0 ^ 2 - 3 * A ^ 2 * z0 ^ 4 + z0 ^ 6) / ρ ^ 6) := by
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with ρ hρ
      have hρ0 : ρ ≠ 0 := hρ.ne'
      unfold Qinner
      field_simp [hρ0]
      ring
    refine Tendsto.congr' hev.symm ?_
    have hp2 : Tendsto (fun ρ : ℝ => ρ ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
    have hp4 : Tendsto (fun ρ : ℝ => ρ ^ 4) atTop atTop := tendsto_pow_atTop (by norm_num)
    have hp6 : Tendsto (fun ρ : ℝ => ρ ^ 6) atTop atTop := tendsto_pow_atTop (by norm_num)
    have t2 := tendsto_const_nhds.div_atTop hp2 (a := 3 * A ^ 2 + 3 * z0 ^ 2)
    have t4 := tendsto_const_nhds.div_atTop hp4 (a := A ^ 4 + 3 * z0 ^ 4)
    have t6 := tendsto_const_nhds.div_atTop hp6
      (a := -A ^ 6 + 3 * A ^ 4 * z0 ^ 2 - 3 * A ^ 2 * z0 ^ 4 + z0 ^ 6)
    simpa using ((tendsto_const_nhds.add t2).add t4).add t6
  have hr_lim : ∀ c : ℝ,
      Tendsto (fun ρ : ℝ => Real.sqrt (ρ ^ 2 + c ^ 2) / ρ) atTop (𝓝 1) := by
    intro c
    have hev : (fun ρ : ℝ => Real.sqrt (ρ ^ 2 + c ^ 2) / ρ) =ᶠ[atTop]
        (fun ρ : ℝ => Real.sqrt (1 + c ^ 2 / ρ ^ 2)) := by
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with ρ hρ
      have hρ0 : 0 < ρ := hρ
      refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
      rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hρ0.ne']
    refine Tendsto.congr' hev.symm ?_
    have hp2 : Tendsto (fun ρ : ℝ => ρ ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
    have hlim : Tendsto (fun ρ : ℝ => 1 + c ^ 2 / ρ ^ 2) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hp2 (a := c ^ 2))
    have hcomp : Tendsto (fun ρ : ℝ => Real.sqrt (1 + c ^ 2 / ρ ^ 2)) atTop (𝓝 (Real.sqrt 1)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hlim
    rwa [Real.sqrt_one] at hcomp
  have hr1 := (hr_lim (z0 + A)).pow 3
  have hr2 := (hr_lim (z0 - A)).pow 3
  have hden : Tendsto (fun ρ : ℝ =>
      (Real.sqrt (ρ ^ 2 + (z0 + A) ^ 2) / ρ) ^ 3 *
      (Real.sqrt (ρ ^ 2 + (z0 - A) ^ 2) / ρ) ^ 3) atTop (𝓝 1) := by
    have hmul := hr1.mul hr2
    norm_num at hmul
    exact hmul
  have hratio : Tendsto (fun ρ : ℝ => Qinner A z0 ρ /
      (Real.sqrt (ρ ^ 2 + (z0 + A) ^ 2) ^ 3 * Real.sqrt (ρ ^ 2 + (z0 - A) ^ 2) ^ 3))
      atTop (𝓝 1) := by
    have hev : (fun ρ : ℝ => Qinner A z0 ρ /
        (Real.sqrt (ρ ^ 2 + (z0 + A) ^ 2) ^ 3 * Real.sqrt (ρ ^ 2 + (z0 - A) ^ 2) ^ 3)) =ᶠ[atTop]
        (fun ρ : ℝ => (Qinner A z0 ρ / ρ ^ 6) /
          ((Real.sqrt (ρ ^ 2 + (z0 + A) ^ 2) / ρ) ^ 3 *
           (Real.sqrt (ρ ^ 2 + (z0 - A) ^ 2) / ρ) ^ 3)) := by
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with ρ hρ
      have hρ0 : ρ ≠ 0 := hρ.ne'
      field_simp [hρ0]
    refine Tendsto.congr' hev.symm ?_
    have hdiv := hQ_lim.div hden one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  have hF : Tendsto (Frad M1 M2 A z0) atTop (𝓝 ((M1 * M2 / (8 * A ^ 2)) * (1 - 1))) :=
    tendsto_const_nhds.mul (hratio.sub tendsto_const_nhds)
  simpa using hF

lemma hasDerivAt_Frad {A z0 M1 M2 : ℝ} (hA : 0 < A) (hzlo : -A < z0) (hzhi : z0 < A)
    (ρ : ℝ) :
    HasDerivAt (Frad M1 M2 A z0) ((1 / 4) * ρ * JzzRad M1 M2 A z0 ρ) ρ := by
  have haz : (z0 + A) ^ 2 > 0 := sq_pos_of_ne_zero (by linarith)
  have hza : (z0 - A) ^ 2 > 0 := sq_pos_of_ne_zero (by linarith)
  have hpos1 : 0 < ρ ^ 2 + (z0 + A) ^ 2 := by positivity
  have hpos2 : 0 < ρ ^ 2 + (z0 - A) ^ 2 := by positivity
  have hs1 : HasDerivAt (fun t : ℝ => t ^ 2 + (z0 + A) ^ 2) (2 * ρ) ρ := by
    simpa using ((hasDerivAt_id ρ).fun_pow 2).add_const ((z0 + A) ^ 2)
  have hs2 : HasDerivAt (fun t : ℝ => t ^ 2 + (z0 - A) ^ 2) (2 * ρ) ρ := by
    simpa using ((hasDerivAt_id ρ).fun_pow 2).add_const ((z0 - A) ^ 2)
  have hr1 : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + (z0 + A) ^ 2))
      (ρ / Real.sqrt (ρ ^ 2 + (z0 + A) ^ 2)) ρ := by
    convert hs1.sqrt hpos1.ne' using 1
    field_simp [(Real.sqrt_pos.2 hpos1).ne']
  have hr2 : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + (z0 - A) ^ 2))
      (ρ / Real.sqrt (ρ ^ 2 + (z0 - A) ^ 2)) ρ := by
    convert hs2.sqrt hpos2.ne' using 1
    field_simp [(Real.sqrt_pos.2 hpos2).ne']
  have hr1_3 : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + (z0 + A) ^ 2) ^ 3)
      (3 * Real.sqrt (ρ ^ 2 + (z0 + A) ^ 2) ^ 2 * (ρ / Real.sqrt (ρ ^ 2 + (z0 + A) ^ 2))) ρ := by
    simpa using hr1.fun_pow 3
  have hr2_3 : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + (z0 - A) ^ 2) ^ 3)
      (3 * Real.sqrt (ρ ^ 2 + (z0 - A) ^ 2) ^ 2 * (ρ / Real.sqrt (ρ ^ 2 + (z0 - A) ^ 2))) ρ := by
    simpa using hr2.fun_pow 3
  have hden := hr1_3.fun_mul hr2_3
  have hQ : HasDerivAt (Qinner A z0)
      (2 * A ^ 4 * ρ + 12 * A ^ 2 * ρ ^ 3 + 6 * ρ ^ 5 + 12 * ρ ^ 3 * z0 ^ 2 + 6 * ρ * z0 ^ 4) ρ := by
    have hp2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * ρ) ρ := by
      simpa using (hasDerivAt_id ρ).fun_pow 2
    have hp4 : HasDerivAt (fun t : ℝ => t ^ 4) (4 * ρ ^ 3) ρ := by
      simpa using (hasDerivAt_id ρ).fun_pow 4
    have hp6 : HasDerivAt (fun t : ℝ => t ^ 6) (6 * ρ ^ 5) ρ := by
      simpa using (hasDerivAt_id ρ).fun_pow 6
    have h0 : HasDerivAt (fun _ : ℝ => -A ^ 6) 0 ρ := hasDerivAt_const ρ _
    have h1 : HasDerivAt (fun t : ℝ => A ^ 4 * t ^ 2) (A ^ 4 * (2 * ρ)) ρ := hp2.const_mul (A ^ 4)
    have h2 : HasDerivAt (fun _ : ℝ => 3 * A ^ 4 * z0 ^ 2) 0 ρ := hasDerivAt_const ρ _
    have h3 : HasDerivAt (fun t : ℝ => 3 * A ^ 2 * t ^ 4) (3 * A ^ 2 * (4 * ρ ^ 3)) ρ :=
      hp4.const_mul (3 * A ^ 2)
    have h4 : HasDerivAt (fun _ : ℝ => 3 * A ^ 2 * z0 ^ 4) 0 ρ := hasDerivAt_const ρ _
    have h6 : HasDerivAt (fun t : ℝ => 3 * t ^ 4 * z0 ^ 2) (3 * (4 * ρ ^ 3) * z0 ^ 2) ρ :=
      (hp4.const_mul 3).mul_const (z0 ^ 2)
    have h7 : HasDerivAt (fun t : ℝ => 3 * t ^ 2 * z0 ^ 4) (3 * (2 * ρ) * z0 ^ 4) ρ :=
      (hp2.const_mul 3).mul_const (z0 ^ 4)
    have h8 : HasDerivAt (fun _ : ℝ => z0 ^ 6) 0 ρ := hasDerivAt_const ρ _
    have hsum := (((((((h0.add h1).add h2).add h3).sub h4).add hp6).add h6).add h7).add h8
    refine hsum.congr_deriv ?_
    ring
  have hden_ne : Real.sqrt (ρ ^ 2 + (z0 + A) ^ 2) ^ 3 * Real.sqrt (ρ ^ 2 + (z0 - A) ^ 2) ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 (Real.sqrt_pos.2 hpos1).ne')
      (pow_ne_zero 3 (Real.sqrt_pos.2 hpos2).ne')
  have hF := ((hQ.fun_div hden hden_ne).sub_const 1).const_mul (M1 * M2 / (8 * A ^ 2))
  refine hF.congr_deriv ?_
  unfold JzzRad Qinner
  have h1sq : Real.sqrt (ρ ^ 2 + (z0 + A) ^ 2) ^ 2 = ρ ^ 2 + (z0 + A) ^ 2 :=
    Real.sq_sqrt hpos1.le
  have h2sq : Real.sqrt (ρ ^ 2 + (z0 - A) ^ 2) ^ 2 = ρ ^ 2 + (z0 - A) ^ 2 :=
    Real.sq_sqrt hpos2.le
  have hne1 : Real.sqrt (ρ ^ 2 + (z0 + A) ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos1).ne'
  have hne2 : Real.sqrt (ρ ^ 2 + (z0 - A) ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos2).ne'
  generalize Real.sqrt (ρ ^ 2 + (z0 + A) ^ 2) = r1 at h1sq hne1 ⊢
  generalize Real.sqrt (ρ ^ 2 + (z0 - A) ^ 2) = r2 at h2sq hne2 ⊢
  have hA0 : A ≠ 0 := hA.ne'
  field_simp [hA0, hne1, hne2]
  rw [h1sq, h2sq]
  ring

lemma integrableOn_JzzRad {A z0 M1 M2 : ℝ} (hA : 0 < A) (hzlo : -A < z0) (hzhi : z0 < A)
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) :
    IntegrableOn (fun ρ : ℝ => (1 / 4) * ρ * JzzRad M1 M2 A z0 ρ) (Ioi 0) := by
  let c : ℝ := A - |z0|
  have hc : 0 < c := by dsimp [c]; rw [sub_pos, abs_lt]; exact ⟨hzlo, hzhi⟩
  have hcA : c ≤ A := by dsimp [c]; linarith [abs_nonneg z0]
  have hc2A2 : c ^ 2 ≤ A ^ 2 := by nlinarith
  have haz : 0 < (z0 + A) ^ 2 := sq_pos_of_ne_zero (by linarith)
  have hza : 0 < (z0 - A) ^ 2 := sq_pos_of_ne_zero (by linarith)
  let C : ℝ := 4 * A ^ 2 * M1 * M2 * (A / c) ^ 4
  have hC : 0 ≤ C := by positivity
  have hbase : IntegrableOn (fun ρ : ℝ => ρ / (ρ ^ 2 + c ^ 2) ^ 3) (Ioi 0) := by
    have hderiv : ∀ ρ ∈ Ioi (0 : ℝ),
        HasDerivAt (fun t : ℝ => -(1 / (4 * (t ^ 2 + c ^ 2) ^ 2)))
          (ρ / (ρ ^ 2 + c ^ 2) ^ 3) ρ := by
      intro ρ _
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + c ^ 2) (2 * ρ) ρ := by
        simpa using ((hasDerivAt_id ρ).fun_pow 2).add_const (c ^ 2)
      have h2 : HasDerivAt (fun t : ℝ => (t ^ 2 + c ^ 2) ^ 2)
          (2 * (ρ ^ 2 + c ^ 2) * (2 * ρ)) ρ := by
        convert h1.fun_pow 2 using 1; simp
      have hne : (4 : ℝ) * (ρ ^ 2 + c ^ 2) ^ 2 ≠ 0 := by positivity
      have h3 := ((h2.const_mul 4).inv hne).neg
      convert h3 using 1
      · ext t; simp [one_div]
      · field_simp; ring
    have hcont : ContinuousWithinAt (fun t : ℝ => -(1 / (4 * (t ^ 2 + c ^ 2) ^ 2))) (Ici 0) 0 := by
      apply Continuous.continuousWithinAt
      have : ∀ t : ℝ, 4 * (t ^ 2 + c ^ 2) ^ 2 ≠ 0 := fun t => by positivity
      fun_prop (disch := exact this _)
    have hlim : Tendsto (fun t : ℝ => -(1 / (4 * (t ^ 2 + c ^ 2) ^ 2))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ => t ^ 2 + c ^ 2) atTop atTop :=
        tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop (by norm_num))
      have h : Tendsto (fun t : ℝ => 4 * (t ^ 2 + c ^ 2) ^ 2) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num) ((tendsto_pow_atTop (by norm_num)).comp h0)
      simpa using (tendsto_inv_atTop_zero.comp h).neg
    have hnn : ∀ ρ ∈ Ioi (0 : ℝ), 0 ≤ ρ / (ρ ^ 2 + c ^ 2) ^ 3 := fun ρ hρ => by
      have : (0 : ℝ) < ρ := hρ; positivity
    exact integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnn hlim
  have hmaj : IntegrableOn (fun ρ : ℝ => C * (ρ / (ρ ^ 2 + c ^ 2) ^ 3)) (Ioi 0) :=
    hbase.const_mul C
  have hcont_f : Continuous (fun ρ : ℝ => (1 / 4) * ρ * JzzRad M1 M2 A z0 ρ) := by
    unfold JzzRad
    have hne : ∀ ρ : ℝ,
        Real.sqrt (ρ ^ 2 + (z0 + A) ^ 2) ^ 5 * Real.sqrt (ρ ^ 2 + (z0 - A) ^ 2) ^ 5 ≠ 0 := by
      intro ρ
      have h1 : 0 < ρ ^ 2 + (z0 + A) ^ 2 := by positivity
      have h2 : 0 < ρ ^ 2 + (z0 - A) ^ 2 := by positivity
      exact mul_ne_zero (pow_ne_zero 5 (Real.sqrt_pos.2 h1).ne')
        (pow_ne_zero 5 (Real.sqrt_pos.2 h2).ne')
    refine (continuous_const.mul continuous_id).mul (Continuous.div ?_ ?_ hne)
    · fun_prop
    · fun_prop
  refine hmaj.mono' hcont_f.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
  have hρpos : 0 < ρ := hρ
  rw [Real.norm_eq_abs]
  unfold JzzRad
  have hc1 : c ≤ A + z0 := by dsimp [c]; linarith [neg_abs_le z0]
  have hc2 : c ≤ A - z0 := by dsimp [c]; linarith [le_abs_self z0]
  have h1sq : ρ ^ 2 + c ^ 2 ≤ ρ ^ 2 + (z0 + A) ^ 2 := by nlinarith
  have h2sq : ρ ^ 2 + c ^ 2 ≤ ρ ^ 2 + (z0 - A) ^ 2 := by nlinarith
  have hr1 : Real.sqrt (ρ ^ 2 + c ^ 2) ≤ Real.sqrt (ρ ^ 2 + (z0 + A) ^ 2) :=
    Real.sqrt_le_sqrt h1sq
  have hr2 : Real.sqrt (ρ ^ 2 + c ^ 2) ≤ Real.sqrt (ρ ^ 2 + (z0 - A) ^ 2) :=
    Real.sqrt_le_sqrt h2sq
  have hden_le : (ρ ^ 2 + c ^ 2) ^ 5 ≤
      Real.sqrt (ρ ^ 2 + (z0 + A) ^ 2) ^ 5 * Real.sqrt (ρ ^ 2 + (z0 - A) ^ 2) ^ 5 := by
    have h0 : 0 ≤ Real.sqrt (ρ ^ 2 + c ^ 2) := Real.sqrt_nonneg _
    have hmul := mul_le_mul (pow_le_pow_left₀ h0 hr1 5) (pow_le_pow_left₀ h0 hr2 5)
      (by positivity) (by positivity)
    have hlhs : Real.sqrt (ρ ^ 2 + c ^ 2) ^ 5 * Real.sqrt (ρ ^ 2 + c ^ 2) ^ 5 =
        (ρ ^ 2 + c ^ 2) ^ 5 := by
      rw [show Real.sqrt (ρ ^ 2 + c ^ 2) ^ 5 * Real.sqrt (ρ ^ 2 + c ^ 2) ^ 5 =
        (Real.sqrt (ρ ^ 2 + c ^ 2) ^ 2) ^ 5 by ring, Real.sq_sqrt (by positivity)]
    linarith
  have hzsq : z0 ^ 2 ≤ A ^ 2 := by
    nlinarith [abs_lt.1 (show |z0| < A by rw [abs_lt]; exact ⟨hzlo, hzhi⟩)]
  have hAz : A ^ 2 * z0 ^ 2 ≤ A ^ 4 := by
    rw [show A ^ 4 = A ^ 2 * A ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left hzsq (sq_nonneg A)
  have hrz : ρ ^ 2 * z0 ^ 2 ≤ ρ ^ 2 * A ^ 2 :=
    mul_le_mul_of_nonneg_left hzsq (sq_nonneg ρ)
  have hz4 : z0 ^ 4 ≤ A ^ 4 := by
    have := pow_le_pow_left₀ (sq_nonneg z0) hzsq 2
    simpa [← pow_mul] using this
  have hP_abs : |A ^ 4 + 2 * A ^ 2 * ρ ^ 2 - 2 * A ^ 2 * z0 ^ 2 +
      ρ ^ 4 - 4 * ρ ^ 2 * z0 ^ 2 + z0 ^ 4| ≤ 4 * (ρ ^ 2 + A ^ 2) ^ 2 := by
    have h4exp : 4 * (ρ ^ 2 + A ^ 2) ^ 2 = 4 * ρ ^ 4 + 8 * ρ ^ 2 * A ^ 2 + 4 * A ^ 4 := by ring
    rw [h4exp, abs_le]
    have hA4 : 0 ≤ A ^ 4 := by positivity
    have hr4 : 0 ≤ ρ ^ 4 := by positivity
    have hr2A2 : 0 ≤ ρ ^ 2 * A ^ 2 := by positivity
    have hAz0 : 0 ≤ A ^ 2 * z0 ^ 2 := by positivity
    have hrz0 : 0 ≤ ρ ^ 2 * z0 ^ 2 := by positivity
    have hz40 : 0 ≤ z0 ^ 4 := by positivity
    constructor <;> linarith
  have hAc : ρ ^ 2 + A ^ 2 ≤ (A / c) ^ 2 * (ρ ^ 2 + c ^ 2) := by
    have hmul : (ρ ^ 2 + A ^ 2) * c ^ 2 ≤ A ^ 2 * (ρ ^ 2 + c ^ 2) := by
      nlinarith [sq_nonneg ρ, hc2A2]
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hc)]
    linarith
  have hAc2 : (ρ ^ 2 + A ^ 2) ^ 2 ≤ (A / c) ^ 4 * (ρ ^ 2 + c ^ 2) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hAc 2
    simpa [mul_pow, ← pow_mul] using hsq
  have hnum_abs : |1 / 4 * ρ * (4 * A ^ 2 * M1 * M2 *
      (A ^ 4 + 2 * A ^ 2 * ρ ^ 2 - 2 * A ^ 2 * z0 ^ 2 +
        ρ ^ 4 - 4 * ρ ^ 2 * z0 ^ 2 + z0 ^ 4))| ≤
      C * ρ * (ρ ^ 2 + c ^ 2) ^ 2 := by
    have hrew : 1 / 4 * ρ * (4 * A ^ 2 * M1 * M2 *
        (A ^ 4 + 2 * A ^ 2 * ρ ^ 2 - 2 * A ^ 2 * z0 ^ 2 +
          ρ ^ 4 - 4 * ρ ^ 2 * z0 ^ 2 + z0 ^ 4)) =
        (A ^ 2 * M1 * M2 * ρ) *
          (A ^ 4 + 2 * A ^ 2 * ρ ^ 2 - 2 * A ^ 2 * z0 ^ 2 +
            ρ ^ 4 - 4 * ρ ^ 2 * z0 ^ 2 + z0 ^ 4) := by ring
    rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hP_abs (by positivity : 0 ≤ A ^ 2 * M1 * M2 * ρ)
    have h2 : A ^ 2 * M1 * M2 * ρ * (4 * (ρ ^ 2 + A ^ 2) ^ 2) ≤
        A ^ 2 * M1 * M2 * ρ * (4 * ((A / c) ^ 4 * (ρ ^ 2 + c ^ 2) ^ 2)) := by
      gcongr
    dsimp [C]
    linarith
  have hden_pos : 0 < (ρ ^ 2 + c ^ 2) ^ 5 := by positivity
  have hden_pos' : 0 < Real.sqrt (ρ ^ 2 + (z0 + A) ^ 2) ^ 5 *
      Real.sqrt (ρ ^ 2 + (z0 - A) ^ 2) ^ 5 := by positivity
  have hrew2 : 1 / 4 * ρ *
      (4 * A ^ 2 * M1 * M2 *
        (A ^ 4 + 2 * A ^ 2 * ρ ^ 2 - 2 * A ^ 2 * z0 ^ 2 +
          ρ ^ 4 - 4 * ρ ^ 2 * z0 ^ 2 + z0 ^ 4) /
        (Real.sqrt (ρ ^ 2 + (z0 + A) ^ 2) ^ 5 * Real.sqrt (ρ ^ 2 + (z0 - A) ^ 2) ^ 5)) =
      (1 / 4 * ρ * (4 * A ^ 2 * M1 * M2 *
        (A ^ 4 + 2 * A ^ 2 * ρ ^ 2 - 2 * A ^ 2 * z0 ^ 2 +
          ρ ^ 4 - 4 * ρ ^ 2 * z0 ^ 2 + z0 ^ 4))) /
      (Real.sqrt (ρ ^ 2 + (z0 + A) ^ 2) ^ 5 * Real.sqrt (ρ ^ 2 + (z0 - A) ^ 2) ^ 5) := by ring
  rw [hrew2, abs_div, abs_of_pos hden_pos']
  calc
    |1 / 4 * ρ * (4 * A ^ 2 * M1 * M2 *
        (A ^ 4 + 2 * A ^ 2 * ρ ^ 2 - 2 * A ^ 2 * z0 ^ 2 +
          ρ ^ 4 - 4 * ρ ^ 2 * z0 ^ 2 + z0 ^ 4))| /
        (Real.sqrt (ρ ^ 2 + (z0 + A) ^ 2) ^ 5 * Real.sqrt (ρ ^ 2 + (z0 - A) ^ 2) ^ 5)
      ≤ (C * ρ * (ρ ^ 2 + c ^ 2) ^ 2) / (ρ ^ 2 + c ^ 2) ^ 5 :=
        div_le_div₀ (by positivity) hnum_abs hden_pos hden_le
    _ = C * (ρ / (ρ ^ 2 + c ^ 2) ^ 3) := by
        field_simp [(by positivity : ρ ^ 2 + c ^ 2 ≠ 0)]

/-- Radial integral on any separating plane `-A < z₀ < A`:
`(1/4) ∫₀^∞ ρ JzzRad M₁ M₂ A z₀ ρ dρ = M₁ M₂ / (2A)²`. -/
theorem planeZ_polar_flux {A z0 M1 M2 : ℝ} (hA : 0 < A) (hzlo : -A < z0) (hzhi : z0 < A)
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) :
    (1 / 4 : ℝ) * ∫ ρ in Ioi (0 : ℝ), ρ * JzzRad M1 M2 A z0 ρ = M1 * M2 / (2 * A) ^ 2 := by
  have hint := integrableOn_JzzRad (M1 := M1) (M2 := M2) hA hzlo hzhi hM1 hM2
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto
    (continuous_Frad (M1 := M1) (M2 := M2) hzlo hzhi).continuousWithinAt
    (fun ρ _ => hasDerivAt_Frad (M1 := M1) (M2 := M2) hA hzlo hzhi ρ)
    hint (tendsto_Frad_atTop M1 M2 A z0)
  rw [Frad_zero hA hzlo hzhi, zero_sub, neg_neg] at hftc
  have hmul : (fun ρ : ℝ => (1 / 4) * ρ * JzzRad M1 M2 A z0 ρ) =
      fun ρ : ℝ => (1 / 4) * (ρ * JzzRad M1 M2 A z0 ρ) := by
    ext ρ; ring
  rw [hmul, integral_const_mul] at hftc
  exact hftc

/-- **(c)** On ANY separating plane `z = z₀` (`-A < z₀ < A`) where the two-body field stays
sub-horizon (`M₁/(A+z₀) + M₂/(A-z₀) < 2`), the flux of the weighted stress `N ψ² G₃₃`
equals Newton's force `M₁ M₂ / (2A)²`. -/
theorem planeZ_flux_unequal_masses {A z0 M1 M2 : ℝ} (hA : 0 < A) (hzlo : -A < z0) (hzhi : z0 < A)
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hU : M1 / (A + z0) + M2 / (A - z0) < 2) :
    (1 / (8 * π)) * ∫ p : EuclideanSpace ℝ (Fin 2),
        N (U2 M1 M2 (botBody A) (topBody A) (space4 (planePointZ z0 p))) *
          psi (U2 M1 M2 (botBody A) (topBody A) (space4 (planePointZ z0 p))) ^ 2 *
          einstein4 (g4 (U2 M1 M2 (botBody A) (topBody A)))
            (g4i (U2 M1 M2 (botBody A) (topBody A))) (planePointZ z0 p)
            (2 : Fin 3).succ (2 : Fin 3).succ =
      M1 * M2 / (2 * A) ^ 2 := by
  have hpt : ∀ p : EuclideanSpace ℝ (Fin 2),
      N (U2 M1 M2 (botBody A) (topBody A) (space4 (planePointZ z0 p))) *
          psi (U2 M1 M2 (botBody A) (topBody A) (space4 (planePointZ z0 p))) ^ 2 *
          einstein4 (g4 (U2 M1 M2 (botBody A) (topBody A)))
            (g4i (U2 M1 M2 (botBody A) (topBody A))) (planePointZ z0 p)
            (2 : Fin 3).succ (2 : Fin 3).succ =
        (JzzRad M1 M2 A z0) ‖p‖ := by
    intro p
    rw [planeZ_stress_unequal_masses hzlo hzhi hM1 hM2 hU (space4_planePointZ z0 p)]
    congr 1
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  simp_rw [hpt]
  rw [integral_fun_norm_addHaar volume (JzzRad M1 M2 A z0)]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul, nsmul_eq_mul]
  have hvol : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = π := by
    simp [Measure.real, Real.pi_pos.le]
  rw [hvol]
  push_cast
  simp only [pow_one]
  have hpol := planeZ_polar_flux (M1 := M1) (M2 := M2) hA hzlo hzhi hM1 hM2
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  rw [show (1 / (8 * π)) * (2 * (π * ∫ y in Ioi (0 : ℝ), y * JzzRad M1 M2 A z0 y)) =
      (1 / 4) * ∫ y in Ioi (0 : ℝ), y * JzzRad M1 M2 A z0 y by field_simp [hpi]; ring]
  exact hpol

/-! ## §5. Gradient-balance plane `z_bal = A (√M₁ - √M₂) / (√M₁ + √M₂)` -/

/-- The z-coordinate of the saddle / gradient-balance point between `(0,0,-A)` and `(0,0,A)`
for masses `M₁, M₂ > 0`. -/
noncomputable def zBal (A M1 M2 : ℝ) : ℝ :=
  A * (Real.sqrt M1 - Real.sqrt M2) / (Real.sqrt M1 + Real.sqrt M2)

lemma zBal_bounds {A M1 M2 : ℝ} (hA : 0 < A) (hM1 : 0 < M1) (hM2 : 0 < M2) :
    -A < zBal A M1 M2 ∧ zBal A M1 M2 < A := by
  have hs1 : 0 < Real.sqrt M1 := Real.sqrt_pos.2 hM1
  have hs2 : 0 < Real.sqrt M2 := Real.sqrt_pos.2 hM2
  have hsum : 0 < Real.sqrt M1 + Real.sqrt M2 := by linarith
  unfold zBal
  constructor
  · rw [lt_div_iff₀ hsum]; nlinarith
  · rw [div_lt_iff₀ hsum]; nlinarith

lemma zBal_distances {A M1 M2 : ℝ} (hM1 : 0 < M1) (hM2 : 0 < M2) :
    A + zBal A M1 M2 = 2 * A * Real.sqrt M1 / (Real.sqrt M1 + Real.sqrt M2) ∧
    A - zBal A M1 M2 = 2 * A * Real.sqrt M2 / (Real.sqrt M1 + Real.sqrt M2) := by
  have hsum : Real.sqrt M1 + Real.sqrt M2 ≠ 0 :=
    (add_pos (Real.sqrt_pos.2 hM1) (Real.sqrt_pos.2 hM2)).ne'
  unfold zBal
  constructor <;> (field_simp [hsum]; ring)

/-- At `(0, 0, z_bal)`, the two single-body gradient magnitudes balance:
`M₁ / (z_bal + A)² = M₂ / (A - z_bal)²`, and `∇U₂(0, 0, z_bal) = 0`. -/
theorem zBal_gradients_balance {A M1 M2 : ℝ} (hA : 0 < A) (hM1 : 0 < M1) (hM2 : 0 < M2) :
    M1 / (zBal A M1 M2 + A) ^ 2 = M2 / (A - zBal A M1 M2) ^ 2 ∧
    ∀ i : Fin 3, dU2 M1 M2 (botBody A) (topBody A) ![0, 0, zBal A M1 M2] i = 0 := by
  obtain ⟨h1, h2⟩ := zBal_distances (A := A) hM1 hM2
  have hb := zBal_bounds hA hM1 hM2
  have haz : 0 < A + zBal A M1 M2 := by linarith
  have hza : 0 < A - zBal A M1 M2 := by linarith
  have hs1 : 0 < Real.sqrt M1 := Real.sqrt_pos.2 hM1
  have hs2 : 0 < Real.sqrt M2 := Real.sqrt_pos.2 hM2
  have hsum : Real.sqrt M1 + Real.sqrt M2 ≠ 0 := by linarith
  have heq : M1 / (zBal A M1 M2 + A) ^ 2 = M2 / (A - zBal A M1 M2) ^ 2 := by
    rw [show zBal A M1 M2 + A = A + zBal A M1 M2 by ring, h1, h2]
    have hm1 : Real.sqrt M1 ^ 2 = M1 := Real.sq_sqrt hM1.le
    have hm2 : Real.sqrt M2 ^ 2 = M2 := Real.sq_sqrt hM2.le
    field_simp [hA.ne', hs1.ne', hs2.ne', hsum]
    rw [hm1, hm2]
  refine ⟨heq, fun i => ?_⟩
  have hz0 : (![0, 0, zBal A M1 M2] : Fin 3 → ℝ) 0 = 0 := rfl
  have hz1 : (![0, 0, zBal A M1 M2] : Fin 3 → ℝ) 1 = 0 := rfl
  have hz2 : (![0, 0, zBal A M1 M2] : Fin 3 → ℝ) 2 = zBal A M1 M2 := rfl
  have hb0 : botBody A 0 = 0 := rfl
  have hb1 : botBody A 1 = 0 := rfl
  have hb2 : botBody A 2 = -A := rfl
  have ht0 : topBody A 0 = 0 := rfl
  have ht1 : topBody A 1 = 0 := rfl
  have ht2 : topBody A 2 = A := rfl
  have hr1 : r3 (![0, 0, zBal A M1 M2] - botBody A) = zBal A M1 M2 + A := by
    unfold r3
    simp only [Pi.sub_apply, hz0, hz1, hz2, hb0, hb1, hb2, sub_zero,
      zero_pow (by norm_num : 2 ≠ 0), zero_add]
    rw [show (zBal A M1 M2 - -A) ^ 2 = (zBal A M1 M2 + A) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith)
  have hr2 : r3 (![0, 0, zBal A M1 M2] - topBody A) = A - zBal A M1 M2 := by
    unfold r3
    simp only [Pi.sub_apply, hz0, hz1, hz2, ht0, ht1, ht2, sub_zero,
      zero_pow (by norm_num : 2 ≠ 0), zero_add]
    rw [show (zBal A M1 M2 - A) ^ 2 = (A - zBal A M1 M2) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith)
  fin_cases i
  · unfold dU2 du1; simp [hz0, hb0, ht0]
  · unfold dU2 du1; simp [hz1, hb1, ht1]
  · unfold dU2 du1
    rw [hr1, hr2]
    change -(M1 * ((![0, 0, zBal A M1 M2] : Fin 3 → ℝ) 2 - botBody A 2)) /
        (zBal A M1 M2 + A) ^ 3 +
        -(M2 * ((![0, 0, zBal A M1 M2] : Fin 3 → ℝ) 2 - topBody A 2)) /
        (A - zBal A M1 M2) ^ 3 = 0
    rw [hz2, hb2, ht2]
    have hne1 : zBal A M1 M2 + A ≠ 0 := by linarith
    have hne2 : A - zBal A M1 M2 ≠ 0 := by linarith
    have hmul : M1 * (A - zBal A M1 M2) ^ 2 = M2 * (zBal A M1 M2 + A) ^ 2 := by
      have h' := congrArg (fun t => t * ((zBal A M1 M2 + A) ^ 2 * (A - zBal A M1 M2) ^ 2)) heq
      field_simp [hne1, hne2] at h'
      linarith
    field_simp [hne1, hne2]
    linear_combination -(A - zBal A M1 M2) * (zBal A M1 M2 + A) * hmul

lemma zBal_subhorizon_iff {A M1 M2 : ℝ} (hA : 0 < A) (hM1 : 0 < M1) (hM2 : 0 < M2) :
    M1 / (A + zBal A M1 M2) + M2 / (A - zBal A M1 M2) =
      (Real.sqrt M1 + Real.sqrt M2) ^ 2 / (2 * A) := by
  obtain ⟨h1, h2⟩ := zBal_distances (A := A) hM1 hM2
  have hs1 : 0 < Real.sqrt M1 := Real.sqrt_pos.2 hM1
  have hs2 : 0 < Real.sqrt M2 := Real.sqrt_pos.2 hM2
  have hsum : Real.sqrt M1 + Real.sqrt M2 ≠ 0 := by linarith
  rw [h1, h2]
  have hm1 : Real.sqrt M1 ^ 2 = M1 := Real.sq_sqrt hM1.le
  have hm2 : Real.sqrt M2 ^ 2 = M2 := Real.sq_sqrt hM2.le
  field_simp [hA.ne', hs1.ne', hs2.ne', hsum]
  rw [show Real.sqrt M1 * Real.sqrt M2 * (Real.sqrt M1 + Real.sqrt M2) =
    Real.sqrt M1 ^ 2 * Real.sqrt M2 + Real.sqrt M1 * Real.sqrt M2 ^ 2 by ring, hm1, hm2]

/-- **(d)** On the gradient-balance plane `z = z_bal`, under `(√M₁ + √M₂)² < 4A`, the flux of
`N(U₂) ψ(U₂)² G₃₃` equals Newton's force `M₁ M₂ / (2A)²`. -/
theorem balance_plane_flux_unequal_masses {A M1 M2 : ℝ} (hA : 0 < A) (hM1 : 0 < M1) (hM2 : 0 < M2)
    (hsub : (Real.sqrt M1 + Real.sqrt M2) ^ 2 < 4 * A) :
    (1 / (8 * π)) * ∫ p : EuclideanSpace ℝ (Fin 2),
        N (U2 M1 M2 (botBody A) (topBody A) (space4 (planePointZ (zBal A M1 M2) p))) *
          psi (U2 M1 M2 (botBody A) (topBody A) (space4 (planePointZ (zBal A M1 M2) p))) ^ 2 *
          einstein4 (g4 (U2 M1 M2 (botBody A) (topBody A)))
            (g4i (U2 M1 M2 (botBody A) (topBody A))) (planePointZ (zBal A M1 M2) p)
            (2 : Fin 3).succ (2 : Fin 3).succ =
      M1 * M2 / (2 * A) ^ 2 := by
  obtain ⟨hzlo, hzhi⟩ := zBal_bounds hA hM1 hM2
  have hU : M1 / (A + zBal A M1 M2) + M2 / (A - zBal A M1 M2) < 2 := by
    rw [zBal_subhorizon_iff hA hM1 hM2, div_lt_iff₀ (by linarith)]
    linarith
  exact planeZ_flux_unequal_masses hA hzlo hzhi hM1.le hM2.le hU

/-! ## §6. Collecting theorem -/

/-- **Collecting theorem.** For two unequal positive masses `M₁, M₂` at `(0, 0, -A)` and
`(0, 0, A)`:
1. On every sub-horizon separating plane `z = z₀` (`-A < z₀ < A`, `M₁/(A+z₀) + M₂/(A-z₀) < 2`),
   `N ψ² G₃₃ = Jst 2 2 = JzzRad M₁ M₂ A z₀ ρ` and the flux `(1/8π) ∫_{ℝ²} N ψ² G₃₃ dA = M₁ M₂ / (2A)²`.
2. On the mid-plane `z₀ = 0` (`M₁ + M₂ < 2A`), `N ψ² G₃₃ = 4 A² M₁ M₂ / (x² + y² + A²)³` and
   the flux is `M₁ M₂ / (2A)²`.
3. On the gradient-balance plane `z_bal = A(√M₁ - √M₂)/(√M₁ + √M₂)`, `-A < z_bal < A`, the two
   single-body gradients balance (`M₁/(z_bal+A)² = M₂/(A-z_bal)²`, `∇U₂(0, 0, z_bal) = 0`), and
   under `(√M₁ + √M₂)² < 4A` the flux through `z = z_bal` is `M₁ M₂ / (2A)²`. -/
theorem newtons_force_unequal_masses {A M1 M2 : ℝ} (hA : 0 < A) (hM1 : 0 < M1) (hM2 : 0 < M2) :
    -- 1. Arbitrary separating plane z = z₀
    (∀ z0 : ℝ, -A < z0 → z0 < A → M1 / (A + z0) + M2 / (A - z0) < 2 →
      (∀ x y : ℝ, ∀ X : Fin 4 → ℝ, space4 X = ![x, y, z0] →
        N (U2 M1 M2 (botBody A) (topBody A) (space4 X)) *
            psi (U2 M1 M2 (botBody A) (topBody A) (space4 X)) ^ 2 *
            einstein4 (g4 (U2 M1 M2 (botBody A) (topBody A)))
              (g4i (U2 M1 M2 (botBody A) (topBody A))) X (2 : Fin 3).succ (2 : Fin 3).succ =
          Jst (U2 M1 M2 (botBody A) (topBody A)) (dU2 M1 M2 (botBody A) (topBody A))
            (ddU2 M1 M2 (botBody A) (topBody A)) (space4 X) 2 2 ∧
        N (U2 M1 M2 (botBody A) (topBody A) (space4 X)) *
            psi (U2 M1 M2 (botBody A) (topBody A) (space4 X)) ^ 2 *
            einstein4 (g4 (U2 M1 M2 (botBody A) (topBody A)))
              (g4i (U2 M1 M2 (botBody A) (topBody A))) X (2 : Fin 3).succ (2 : Fin 3).succ =
          JzzRad M1 M2 A z0 (Real.sqrt (x ^ 2 + y ^ 2))) ∧
      (1 / (8 * π)) * ∫ p : EuclideanSpace ℝ (Fin 2),
          N (U2 M1 M2 (botBody A) (topBody A) (space4 (planePointZ z0 p))) *
            psi (U2 M1 M2 (botBody A) (topBody A) (space4 (planePointZ z0 p))) ^ 2 *
            einstein4 (g4 (U2 M1 M2 (botBody A) (topBody A)))
              (g4i (U2 M1 M2 (botBody A) (topBody A))) (planePointZ z0 p)
              (2 : Fin 3).succ (2 : Fin 3).succ =
        M1 * M2 / (2 * A) ^ 2) ∧
    -- 2. Mid-plane z₀ = 0
    (M1 + M2 < 2 * A →
      (∀ x y : ℝ, ∀ X : Fin 4 → ℝ, space4 X = ![x, y, 0] →
        N (U2 M1 M2 (botBody A) (topBody A) (space4 X)) *
            psi (U2 M1 M2 (botBody A) (topBody A) (space4 X)) ^ 2 *
            einstein4 (g4 (U2 M1 M2 (botBody A) (topBody A)))
              (g4i (U2 M1 M2 (botBody A) (topBody A))) X (2 : Fin 3).succ (2 : Fin 3).succ =
          4 * A ^ 2 * M1 * M2 / ((x ^ 2 + y ^ 2) + A ^ 2) ^ 3) ∧
      (1 / (8 * π)) * ∫ p : EuclideanSpace ℝ (Fin 2),
          N (U2 M1 M2 (botBody A) (topBody A) (space4 (planePoint p))) *
            psi (U2 M1 M2 (botBody A) (topBody A) (space4 (planePoint p))) ^ 2 *
            einstein4 (g4 (U2 M1 M2 (botBody A) (topBody A)))
              (g4i (U2 M1 M2 (botBody A) (topBody A))) (planePoint p)
              (2 : Fin 3).succ (2 : Fin 3).succ =
        M1 * M2 / (2 * A) ^ 2) ∧
    -- 3. Gradient-balance plane z = z_bal
    ((-A < zBal A M1 M2 ∧ zBal A M1 M2 < A) ∧
      M1 / (zBal A M1 M2 + A) ^ 2 = M2 / (A - zBal A M1 M2) ^ 2 ∧
      (∀ i : Fin 3, dU2 M1 M2 (botBody A) (topBody A) ![0, 0, zBal A M1 M2] i = 0) ∧
      ((Real.sqrt M1 + Real.sqrt M2) ^ 2 < 4 * A →
        (1 / (8 * π)) * ∫ p : EuclideanSpace ℝ (Fin 2),
            N (U2 M1 M2 (botBody A) (topBody A) (space4 (planePointZ (zBal A M1 M2) p))) *
              psi (U2 M1 M2 (botBody A) (topBody A) (space4 (planePointZ (zBal A M1 M2) p))) ^ 2 *
              einstein4 (g4 (U2 M1 M2 (botBody A) (topBody A)))
                (g4i (U2 M1 M2 (botBody A) (topBody A))) (planePointZ (zBal A M1 M2) p)
                (2 : Fin 3).succ (2 : Fin 3).succ =
          M1 * M2 / (2 * A) ^ 2)) :=
  ⟨fun _ hzlo hzhi hU =>
    ⟨fun _ _ _ hX =>
      ⟨planeZ_weighted_stress_eq_Jst hzlo hzhi hM1.le hM2.le hU hX,
        planeZ_stress_unequal_masses hzlo hzhi hM1.le hM2.le hU hX⟩,
      planeZ_flux_unequal_masses hA hzlo hzhi hM1.le hM2.le hU⟩,
    fun hMA =>
      ⟨fun _ _ _ hX => midplane_stress_unequal_masses hA hM1.le hM2.le hMA hX,
        midplane_flux_unequal_masses hA hM1.le hM2.le hMA⟩,
    ⟨zBal_bounds hA hM1 hM2,
      (zBal_gradients_balance hA hM1 hM2).1,
      (zBal_gradients_balance hA hM1 hM2).2,
      fun hsub => balance_plane_flux_unequal_masses hA hM1 hM2 hsub⟩⟩

end Mixed.Gravity.NewtonsForceUnequalMasses

#print axioms Mixed.Gravity.NewtonsForceUnequalMasses.newtons_force_unequal_masses
