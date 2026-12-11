import Mathlib
import Physics.Gravity.ForceFromTheStress
import Mixed.Gravity.EinsteinAtRestWithSource
import Mixed.Gravity.StressOfTwoBodiesAtRest

/-!
# Newton's force from the stress the shares ask for

**Records:** CRY-822
**Shows:**
- (a) `weighted_stress_is_polynomial`: on `W` open, `-2 < U < 2`, `U_ij` symmetric at the point, `N(U) ψ(U)² · G_ij = J_ij` where `G_ij` is the spatial Einstein tensor of `g4 Uf` from `einstein4_ij` (not recomputed). No harmonicity is needed for this identity.
- (b) `weighted_stress_divergence_free`: if `U` has derivative witnesses to third order on an open set `W` (`Smooth3`: `HasDerivAt` of `U, U_i, U_ij` along coordinates, symmetric `U_ij`, `U_ijk` symmetric in all index orders, `ΔU = 0` on `W`), then `Σ_i ∂_i J_ij = 0` at every `y ∈ W`.
- (c) `midplane_stress_two_equal_bodies`: for `0 < A`, `0 ≤ M < A`, bodies of mass `M` at `(0,0,-A)`, `(0,0,A)`, at `(x,y,0)`: `N ψ² G_zz = 4A²M²/(ρ²+A²)³`, `ρ² = x²+y²` (via (a) and the file's `ddU2_symm`, `lapU_ddU2`, `du1`, `ddu1`).
- (d) `newtons_force_from_the_stress`: with Lebesgue measure on the plane `ℝ² = EuclideanSpace ℝ (Fin 2)` (polar reduction proven by Mathlib's `integral fun norm add Haar`, `volume ball = π`): `(1/8π) ∫_{ℝ²} N ψ² G_zz dA = M²/(2A)² = M₁M₂/d²`.
**Does not show:**
- Plane or sphere independence of the flux for planes other than the mid plane (it follows from (b) by the divergence theorem, which is not in Lean here); unequal masses; that the divergence-free `J` has flux exactly `M₁M₂/d²` through every plane; that `U₂` is smooth to third order with the `Smooth3` witnesses (not.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Gravity.NewtonsForceFromTheStress

open Real Filter Topology Finset
open Physics.Gravity.TwoRulesGiveSchwarzschild
open Mixed.Gravity.EinsteinAtRestFromTheShares
open Mixed.Gravity.EinsteinAtRestWithSource
open Mixed.Gravity.StressOfTwoBodiesAtRest

/-- Kronecker delta as a real number. -/
def dl (i j : Fin 3) : ℝ := if i = j then 1 else 0

/-- The weighted stress `J_ij = ½ [ U (U_ij - δ_ij ΔU) - 3 U_i U_j + δ_ij |∇U|² ]`. -/
noncomputable def Jst (Uf : (Fin 3 → ℝ) → ℝ) (dU : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (ddU : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ) (x : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  (1 / 2) * (Uf x * (ddU x i j - dl i j * lapU ddU x) - 3 * dU x i * dU x j
    + dl i j * gradSqU dU x)

section
variable {Uf : (Fin 3 → ℝ) → ℝ} {dU : (Fin 3 → ℝ) → Fin 3 → ℝ}
  {ddU : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ} {W : Set (Fin 3 → ℝ)}

/-- **(a)** `N ψ² G_ij = J_ij`, from the Lean's own `einstein4_ij`. -/
theorem weighted_stress_is_polynomial (hE : Excess Uf dU ddU W) {X : Fin 4 → ℝ}
    (hx : space4 X ∈ W)
    (hsym : ∀ a b : Fin 3, ddU (space4 X) a b = ddU (space4 X) b a) (i j : Fin 3) :
    N (Uf (space4 X)) * psi (Uf (space4 X)) ^ 2 *
        einstein4 (g4 Uf) (g4i Uf) X i.succ j.succ =
      Jst Uf dU ddU (space4 X) i j := by
  rw [einstein4_ij hE hx hsym i j]
  have hr := hE.range _ hx
  have h4 : 4 - Uf (space4 X) ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
  rw [N_form hr.1, psi_form]
  have hB : 2 + Uf (space4 X) ≠ 0 := by intro h; linarith [hr.1]
  unfold Jst dl
  by_cases hij : i = j
  · simp only [hij, ite_true, one_mul]
    field_simp
    ring
  · simp only [hij, ite_false, zero_mul, add_zero, sub_zero]
    field_simp
    ring

/-- Trace: `Σ_i J_ii = - U ΔU` (zero for harmonic `U`). -/
theorem weighted_stress_trace (x : Fin 3 → ℝ) :
    Jst Uf dU ddU x 0 0 + Jst Uf dU ddU x 1 1 + Jst Uf dU ddU x 2 2 =
      -(Uf x * lapU ddU x) := by
  unfold Jst gradSqU lapU dl
  simp only [ite_true]
  ring

theorem weighted_stress_trace_free (x : Fin 3 → ℝ) (hharm : lapU ddU x = 0) :
    Jst Uf dU ddU x 0 0 + Jst Uf dU ddU x 1 1 + Jst Uf dU ddU x 2 2 = 0 := by
  rw [weighted_stress_trace, hharm]; ring

/-- Derivative witnesses for the third derivatives, symmetry, harmonicity on `W`. -/
structure Smooth3 (Uf : (Fin 3 → ℝ) → ℝ) (dU : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (ddU : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (dddU : (Fin 3 → ℝ) → Fin 3 → Fin 3 → Fin 3 → ℝ) (W : Set (Fin 3 → ℝ)) : Prop where
  ex : Excess Uf dU ddU W
  d3 : ∀ y ∈ W, ∀ a b c : Fin 3,
    HasDerivAt (fun s => ddU (update3 y a s) b c) (dddU y a b c) (y a)
  sym2 : ∀ y ∈ W, ∀ a b : Fin 3, ddU y a b = ddU y b a
  sym3a : ∀ y ∈ W, ∀ a b c : Fin 3, dddU y a b c = dddU y b a c
  sym3b : ∀ y ∈ W, ∀ a b c : Fin 3, dddU y a b c = dddU y a c b
  harm : ∀ y ∈ W, lapU ddU y = 0

/-- The derivative of `J_aj` in direction `a`, explicitly. -/
noncomputable def divTerm (Uf : (Fin 3 → ℝ) → ℝ) (dU : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (ddU : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (dddU : (Fin 3 → ℝ) → Fin 3 → Fin 3 → Fin 3 → ℝ) (y : Fin 3 → ℝ) (a j : Fin 3) : ℝ :=
  (1 / 2) * (dU y a * (ddU y a j - dl a j * lapU ddU y)
    + Uf y * (dddU y a a j - dl a j * (dddU y a 0 0 + dddU y a 1 1 + dddU y a 2 2))
    - 3 * (ddU y a a * dU y j + dU y a * ddU y a j)
    + dl a j * (2 * (dU y 0 * ddU y a 0 + dU y 1 * ddU y a 1 + dU y 2 * ddU y a 2)))

variable {dddU : (Fin 3 → ℝ) → Fin 3 → Fin 3 → Fin 3 → ℝ}

lemma J_hasDerivAt (hS : Smooth3 Uf dU ddU dddU W) {y : Fin 3 → ℝ} (hy : y ∈ W) (a j : Fin 3) :
    HasDerivAt (fun s => Jst Uf dU ddU (update3 y a s) a j) (divTerm Uf dU ddU dddU y a j) (y a) := by
  have hU := hS.ex.d1 y hy a
  have hdU : ∀ k, HasDerivAt (fun s => dU (update3 y a s) k) (ddU y a k) (y a) :=
    fun k => hS.ex.d2 y hy a k
  have hddU : ∀ k l, HasDerivAt (fun s => ddU (update3 y a s) k l) (dddU y a k l) (y a) :=
    fun k l => hS.d3 y hy a k l
  have hlap : HasDerivAt (fun s => lapU ddU (update3 y a s))
      (dddU y a 0 0 + dddU y a 1 1 + dddU y a 2 2) (y a) := by
    unfold lapU
    exact ((hddU 0 0).add (hddU 1 1)).add (hddU 2 2)
  have hgs : HasDerivAt (fun s => gradSqU dU (update3 y a s))
      (2 * (dU y 0 * ddU y a 0 + dU y 1 * ddU y a 1 + dU y 2 * ddU y a 2)) (y a) := by
    unfold gradSqU
    have h0 := (hdU 0).fun_pow 2
    have h1 := (hdU 1).fun_pow 2
    have h2 := (hdU 2).fun_pow 2
    convert (h0.add h1).add h2 using 1
    simp only [update3_eq_self]
    ring
  have hJ := (((hU.mul ((hddU a j).sub (hlap.const_mul (dl a j)))).sub
      (((hdU a).const_mul 3).mul (hdU j))).add (hgs.const_mul (dl a j))).const_mul (1 / 2)
  unfold Jst
  refine hJ.congr_deriv ?_
  simp only [update3_eq_self, divTerm, Pi.sub_apply]
  ring

/-- **(b)** The flat divergence of `J_ij` vanishes for harmonic `U`:
`Σ_i ∂_i J_ij = 0`. -/
theorem weighted_stress_divergence_free (hS : Smooth3 Uf dU ddU dddU W) {y : Fin 3 → ℝ}
    (hy : y ∈ W) (j : Fin 3) :
    ∑ i : Fin 3, deriv (fun s => Jst Uf dU ddU (update3 y i s) i j) (y i) = 0 := by
  simp_rw [(J_hasDerivAt hS hy _ j).deriv]
  have hL : ddU y 0 0 + ddU y 1 1 + ddU y 2 2 = 0 := hS.harm y hy
  have e10 : ddU y 1 0 = ddU y 0 1 := hS.sym2 y hy 1 0
  have e20 : ddU y 2 0 = ddU y 0 2 := hS.sym2 y hy 2 0
  have e21 : ddU y 2 1 = ddU y 1 2 := hS.sym2 y hy 2 1
  have t : ∀ a b : Fin 3, dddU y a a b = dddU y b a a := fun a b => by
    rw [hS.sym3b y hy a a b, hS.sym3a y hy a b a]
  have t110 := t 1 0
  have t220 := t 2 0
  have t001 := t 0 1
  have t221 := t 2 1
  have t002 := t 0 2
  have t112 := t 1 2
  simp only [Fin.sum_univ_three, divTerm, lapU, dl]
  fin_cases j <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ite_true,
      ite_false, Fin.reduceEq, one_mul, zero_mul, sub_zero, add_zero, t110, t220, t001, t221, t002,
      t112, e10, e20, e21]) <;> [linear_combination (-2 * dU y 0) * hL; linear_combination (-2 * dU y 1) * hL; linear_combination (-2 * dU y 2) * hL]

/-! ## Mid plane of two equal bodies -/

/-- Bodies at `(0,0,-A)` and `(0,0,A)`. -/
def botBody (A : ℝ) : Fin 3 → ℝ := ![0, 0, -A]
def topBody (A : ℝ) : Fin 3 → ℝ := ![0, 0, A]

lemma midplane_geometry {A x y : ℝ} (_hA : 0 < A) {X : Fin 4 → ℝ}
    (hX : space4 X = ![x, y, 0]) :
    r3 (space4 X - botBody A) = r3 (space4 X - topBody A) ∧
    r3 (space4 X - botBody A) ^ 2 = x ^ 2 + y ^ 2 + A ^ 2 ∧ A ≤ r3 (space4 X - botBody A) := by
  have h2 : r3 (space4 X - botBody A) ^ 2 = x ^ 2 + y ^ 2 + A ^ 2 := by
    rw [r3_sq]; simp [hX, botBody]
  have h3 : r3 (space4 X - topBody A) ^ 2 = x ^ 2 + y ^ 2 + A ^ 2 := by
    rw [r3_sq]; simp [hX, topBody]
  have p2 : 0 ≤ r3 (space4 X - botBody A) := by unfold r3; exact Real.sqrt_nonneg _
  have p3 : 0 ≤ r3 (space4 X - topBody A) := by unfold r3; exact Real.sqrt_nonneg _
  refine ⟨?_, h2, ?_⟩
  · exact (sq_eq_sq₀ p2 p3).1 (h2.trans h3.symm)
  · apply le_of_sq_le_sq _ p2
    rw [h2]; nlinarith [sq_nonneg x, sq_nonneg y]

lemma midplane_mem {A M x y : ℝ} (hA : 0 < A) (hM0 : 0 ≤ M) (hMA : M < A) {X : Fin 4 → ℝ}
    (hX : space4 X = ![x, y, 0]) : space4 X ∈ W2 M M (botBody A) (topBody A) := by
  obtain ⟨h1, h2, h3⟩ := midplane_geometry hA hX
  have hs : 0 < r3 (space4 X - botBody A) := by linarith
  have hU : U2 M M (botBody A) (topBody A) (space4 X) = 2 * M / r3 (space4 X - botBody A) := by
    unfold U2; rw [← h1]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; have := congrFun h 2; simp [hX, botBody] at this; linarith
  · intro h; have := congrFun h 2; simp [hX, topBody] at this; linarith
  · rw [hU]; have : 0 ≤ 2 * M / r3 (space4 X - botBody A) := by positivity
    linarith
  · rw [hU, div_lt_iff₀ hs]; linarith

/-- **(c)** On the mid plane, `N ψ² G_zz = 4 A² M² / (ρ² + A²)³`, `ρ² = x² + y²`. -/
theorem midplane_stress_two_equal_bodies {A M x y : ℝ} (hA : 0 < A) (hM0 : 0 ≤ M) (hMA : M < A)
    {X : Fin 4 → ℝ} (hX : space4 X = ![x, y, 0]) :
    N (U2 M M (botBody A) (topBody A) (space4 X)) *
        psi (U2 M M (botBody A) (topBody A) (space4 X)) ^ 2 *
        einstein4 (g4 (U2 M M (botBody A) (topBody A))) (g4i (U2 M M (botBody A) (topBody A)))
          X (2 : Fin 3).succ (2 : Fin 3).succ =
      4 * A ^ 2 * M ^ 2 / ((x ^ 2 + y ^ 2) + A ^ 2) ^ 3 := by
  have hm := midplane_mem hA hM0 hMA hX
  rw [weighted_stress_is_polynomial (excess_U2 M M (botBody A) (topBody A)) hm
    (ddU2_symm M M (botBody A) (topBody A) (space4 X)) 2 2]
  obtain ⟨h1, h2, h3⟩ := midplane_geometry hA hX
  have hs : 0 < r3 (space4 X - botBody A) := by linarith
  have hs' : r3 (space4 X - topBody A) = r3 (space4 X - botBody A) := h1.symm
  have hlap := lapU_ddU2 M M (botBody A) (topBody A) hm.1 hm.2.1
  unfold Jst
  rw [hlap]
  have c0 : space4 X 0 = x := by simp [hX]
  have c1 : space4 X 1 = y := by simp [hX]
  have c2 : space4 X 2 = 0 := by simp [hX]
  have b0 : botBody A 0 = 0 := by simp [botBody]
  have b1 : botBody A 1 = 0 := by simp [botBody]
  have b2 : botBody A 2 = -A := by simp [botBody]
  have t0 : topBody A 0 = 0 := by simp [topBody]
  have t1 : topBody A 1 = 0 := by simp [topBody]
  have t2 : topBody A 2 = A := by simp [topBody]
  simp only [U2, dU2, ddU2, du1, ddu1, gradSqU, hs', dl, ite_true, mul_zero, sub_zero,
    c0, c1, c2, b0, b1, b2, t0, t1, t2, Fin.isValue]
  generalize r3 (space4 X - botBody A) = s at *
  have hne : x ^ 2 + y ^ 2 + A ^ 2 ≠ 0 := by positivity
  have hs0 : s ≠ 0 := hs.ne'
  rw [← h2]
  field_simp
  linear_combination (-4 * M ^ 2) * h2

/-! ## The flux through the mid plane -/

open MeasureTheory Set

/-- Polar form of the profile: `∫₀^∞ ρ · 4A²M²/(ρ²+A²)³ dρ = M²/A²`. -/
lemma polar_integral {A M : ℝ} (hA : 0 < A) :
    ∫ ρ in Ioi (0:ℝ), ρ * (4 * A ^ 2 * M ^ 2 / (ρ ^ 2 + A ^ 2) ^ 3) = M ^ 2 / A ^ 2 := by
  have : ∀ ρ : ℝ, ρ * (4 * A ^ 2 * M ^ 2 / (ρ ^ 2 + A ^ 2) ^ 3) =
      (4 * A ^ 2 * M ^ 2) * (ρ / (ρ ^ 2 + A ^ 2) ^ 3) := by intro ρ; ring
  simp_rw [this]
  rw [integral_const_mul, Physics.Gravity.ForceFromTheStress.radial_integral A hA]
  field_simp

/-- **(d), polar form.** `(1/8π) · 2π · ∫₀^∞ ρ J_zz(ρ) dρ = M²/(2A)² = M₁M₂/d²`. -/
theorem newtons_force_from_the_stress_polar {A M : ℝ} (hA : 0 < A) :
    (1 / (8 * π)) * (2 * π * ∫ ρ in Ioi (0:ℝ), ρ * (4 * A ^ 2 * M ^ 2 / (ρ ^ 2 + A ^ 2) ^ 3)) =
      M ^ 2 / (2 * A) ^ 2 := by
  rw [polar_integral hA]
  have := Real.pi_pos.ne'
  field_simp
  ring

/-- The plane point `(p₀, p₁, 0)` as a spacetime point (time coordinate `0`). -/
def planePoint (p : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ := ![0, p 0, p 1, 0]

lemma space4_planePoint (p : EuclideanSpace ℝ (Fin 2)) :
    space4 (planePoint p) = ![p 0, p 1, 0] := by
  ext i; fin_cases i <;> simp [space4, planePoint]

/-- **(d)** The flux of the weighted stress `N ψ² G_zz` through the mid plane of two equal bodies
`M` at `(0,0,∓A)`, with `dA` the flat Lebesgue measure on the plane `ℝ²`:
`(1/8π) ∫_{ℝ²} N ψ² G_zz dA = M²/(2A)²`. Newton's force `M₁M₂/d²`. -/
theorem newtons_force_from_the_stress {A M : ℝ} (hA : 0 < A) (hM0 : 0 ≤ M) (hMA : M < A) :
    (1 / (8 * π)) * ∫ p : EuclideanSpace ℝ (Fin 2),
        N (U2 M M (botBody A) (topBody A) (space4 (planePoint p))) *
          psi (U2 M M (botBody A) (topBody A) (space4 (planePoint p))) ^ 2 *
          einstein4 (g4 (U2 M M (botBody A) (topBody A))) (g4i (U2 M M (botBody A) (topBody A)))
            (planePoint p) (2 : Fin 3).succ (2 : Fin 3).succ =
      M ^ 2 / (2 * A) ^ 2 := by
  have hpt : ∀ p : EuclideanSpace ℝ (Fin 2),
      N (U2 M M (botBody A) (topBody A) (space4 (planePoint p))) *
          psi (U2 M M (botBody A) (topBody A) (space4 (planePoint p))) ^ 2 *
          einstein4 (g4 (U2 M M (botBody A) (topBody A))) (g4i (U2 M M (botBody A) (topBody A)))
            (planePoint p) (2 : Fin 3).succ (2 : Fin 3).succ =
        (fun r : ℝ => 4 * A ^ 2 * M ^ 2 / (r ^ 2 + A ^ 2) ^ 3) ‖p‖ := by
    intro p
    rw [midplane_stress_two_equal_bodies hA hM0 hMA (space4_planePoint p)]
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt (by positivity)]
  simp_rw [hpt]
  rw [integral_fun_norm_addHaar volume (fun r : ℝ => 4 * A ^ 2 * M ^ 2 / (r ^ 2 + A ^ 2) ^ 3)]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul, nsmul_eq_mul]
  have hvol : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = π := by
    simp [Measure.real, Real.pi_pos.le]
  rw [hvol]
  have := polar_integral (M := M) hA
  have h2 : (∫ y in Ioi (0:ℝ), y * (4 * A ^ 2 * M ^ 2 / (y ^ 2 + A ^ 2) ^ 3)) = M ^ 2 / A ^ 2 := this
  norm_num at h2 ⊢
  rw [h2]
  have := Real.pi_pos.ne'
  field_simp
  ring

/-- **Collecting theorem (c)+(d).** -/
theorem newtons_force_collected {A M : ℝ} (hA : 0 < A) (hM0 : 0 ≤ M) (hMA : M < A) :
    (∀ x y : ℝ, ∀ X : Fin 4 → ℝ, space4 X = ![x, y, 0] →
      N (U2 M M (botBody A) (topBody A) (space4 X)) *
        psi (U2 M M (botBody A) (topBody A) (space4 X)) ^ 2 *
        einstein4 (g4 (U2 M M (botBody A) (topBody A))) (g4i (U2 M M (botBody A) (topBody A)))
          X (2 : Fin 3).succ (2 : Fin 3).succ = 4 * A ^ 2 * M ^ 2 / ((x ^ 2 + y ^ 2) + A ^ 2) ^ 3) ∧
    (1 / (8 * π)) * ∫ p : EuclideanSpace ℝ (Fin 2),
        N (U2 M M (botBody A) (topBody A) (space4 (planePoint p))) *
          psi (U2 M M (botBody A) (topBody A) (space4 (planePoint p))) ^ 2 *
          einstein4 (g4 (U2 M M (botBody A) (topBody A))) (g4i (U2 M M (botBody A) (topBody A)))
            (planePoint p) (2 : Fin 3).succ (2 : Fin 3).succ = M ^ 2 / (2 * A) ^ 2 :=
  ⟨fun _ _ _ hX => midplane_stress_two_equal_bodies hA hM0 hMA hX,
    newtons_force_from_the_stress hA hM0 hMA⟩

end

end Mixed.Gravity.NewtonsForceFromTheStress

#print axioms Mixed.Gravity.NewtonsForceFromTheStress.newtons_force_collected
#print axioms Mixed.Gravity.NewtonsForceFromTheStress.weighted_stress_divergence_free
