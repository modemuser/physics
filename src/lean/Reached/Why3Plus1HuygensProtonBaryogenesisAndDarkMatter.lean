import Mathlib
import Reached.Why3Plus1SpinStatisticsAndEverettLoopholes
import Physics.Particles.KKProtonStabilitySpin8PeriodicityAndBianchi
import Reached.NonDegenerateDTFlavorNoGoAndUnitaryPageCurve
import Reached.Z5AnarchyDW45EscapeAndBlochHorizonNoGo
import Physics.SpaceTime.E11E12ShiftAndDynamicalOrbifoldLeptogenesis
import Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP
import Reached.DiscreteCosmology

/-!
# Why 3+1 Spacetime (`CRY-130`), Proton Stability (`CRY-460`), CP Violation & Matter Excess (`CRY-138`), and Dark Matter

**Records:** CRY-130, CRY-135, CRY-138, CRY-460, CRY-494
**Shows:**
- **`Why3Plus1_LaplaceGauss_HuygensSharpPropagation_GravitonDOF_CRY130` (`CRY-130`):**
- Directly solves the `d`-dimensional radial Laplace/Gauss PDE `Delta_d f = f'' + ((d - 1)/r) f' = 0` via `HasDerivAt` for `f_1(r) = k r`, `f_2(r) = k log r`, and `f_d(r) = -k / r^(d - 2)` (`d >= 3`), and derives `vEffFromLaplace` from `Delta_d V_d = 0` (proving `d = 1` linear confinement, `d = 2` global minimum at `L /.
- Proves the exact `d`-dimensional distortionless single-power spherical wave residual via `HasDerivAt`: `(partial_t^2 - Delta_d)(r^(-(d-1)/2) F(r - t)) = ((d-1)(d-3)/4) r^(-(d+3)/2) F(r - t)`, vanishing for nonzero `F(r - t)` **if and only if** `d = 1` or `d = 3`, alongside the `d = 5` Darboux derivative-distorted.
- Derives massless spin-`2` graviton DOF `gravitonDOF D = D*(D+1)/2 - 2*D = D*(D-3)/2` (`D >= 3`), universal odd-`D` Clifford chirality obstruction (plus `D = 2` vs `D = 4` explicit chiral splitting), unique `(d = 3, D = 4)` selection across all `d : N`, and wires directly to `Why3Plus1SpinStatisticsAndEverettLoopholes`.
- **`ProtonStability_E8BaryonLeptonVertices_Z6Z7AllOrders_And_Dim6Scaling_CRY460` (`CRY-460`):**
**Does not show:**
- `CRY-130`: `E_{12}` (`n = 12`) is isolated among `E_{10}..E_{14}` by the PDE + graviton-DOF + stability + chirality filter; dynamical action selection of `n = 12` over `n = 10, 11, 13, 14` remains open (recall `E_{10}` level `0` is `S_{10}`-invariant).
- `CRY-460`: Dynamical orbifold selection of `W9_Z7` / `W` over unbroken `D_5` (`1`-loop Casimir) and absolute values of `M_c, M_X` remain open.
- `CRY-138`: Absolute `M_R` scale and quantitative `eta_B` comparison remain open.
- `CRY-135`: Dynamical scales `(f_a, Lambda_{SU(5)'}, m_{alpha_9})` and quantitative `Omega_DM` remain open.
**Rests on:** none (mathematics only)
-/

namespace Reached.Why3Plus1HuygensProtonBaryogenesisAndDarkMatter

open Physics.Particles Physics.SpaceTime Physics.Gravity

open Matrix BigOperators Filter Topology MeasureTheory Set intervalIntegral
open scoped Kronecker Topology
open Physics.E8.Storeys Physics.Billiard Physics.E8 Physics.Particles Physics.Tick Physics.Stack Physics.SpaceTime
open Physics.E8.Ground Physics.E8.Roof Physics.Billiard.Ten
open Physics.Billiard.WebMotion
open Physics.Particles.GaugeAnomaliesAndChirality
open Physics.Particles.E10126AndE11E12GravityLine
open Physics.SpaceTime.E12ParityAndS1WaveBridge
open Physics.SpaceTime.Core
open Physics.Particles.StandardModelBase
open Physics.Particles.ThreeGenerations
open Physics.Particles.WeinbergAngle
open Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP
open Reached.DiscreteCosmology


/-! ## §0 Shared Private Helpers -/

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma hasDerivAt_comp_val {f g : ℝ → ℝ} {x0 y0 f' g' : ℝ}
    (hf : HasDerivAt f f' y0) (hg : HasDerivAt g g' x0) (hgy : g x0 = y0) :
    HasDerivAt (fun s => f (g s)) (f' * g') x0 := by
  have hf' : HasDerivAt f f' (g x0) := by rw [hgy]; exact hf
  exact hf'.comp x0 hg

private lemma isConst_on_Icc_of_hasDerivAt_zero {a b : ℝ} {f : ℝ → ℝ}
    (hf : ∀ s ∈ Set.Icc a b, HasDerivAt f 0 s) {z : ℝ} (hz : z ∈ Set.Icc a b) :
    f z = f a := by
  have hcont : ContinuousOn f (Set.Icc a b) := fun s hs =>
    (hf s hs).continuousAt.continuousWithinAt
  exact constant_of_has_deriv_right_zero hcont
    (fun s hs => (hf s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) z hz


/-! ## §1 `CRY-130`: `d`-Dimensional Laplace/Gauss, Huygens Wave PDE, Graviton DOF, & Odd-`D` Chirality -/

/-- `d`-dimensional radial Laplacian `Delta_d f(r) = f''(r) + ((d - 1) / r) * f'(r)`. -/
noncomputable def radialLaplacian (d : ℕ) (_f f' f'' : ℝ → ℝ) (r : ℝ) : ℝ :=
  f'' r + ((d : ℝ) - 1) / r * f' r

/-- Harmonic (Newtonian) radial potential `V_d(r)` solving `Delta_d V_d = 0`:
`k r` (`d = 1`), `k log r` (`d = 2`), `-k / r^(d - 2)` (`d >= 3`). -/
noncomputable def newtonPotential (d : ℕ) (k r : ℝ) : ℝ :=
  if d = 1 then k * r
  else if d = 2 then k * Real.log r
  else -k / r ^ (d - 2)

/-- Effective central-force potential derived directly from `Delta_d V_d = 0`:
`V_eff,d(r) = V_d(r) + L^2 / (2 r^2)`. -/
noncomputable def vEffFromLaplace (d : ℕ) (k L r : ℝ) : ℝ :=
  newtonPotential d k r + L ^ 2 / (2 * r ^ 2)

/-- `d`-dimensional spherical wave single-power ansatz `u(r, t) = r^(-(d - 1) / 2) * F(r - t)`. -/
noncomputable def sphWaveAnsatz (d : ℕ) (F : ℝ → ℝ) (r t : ℝ) : ℝ :=
  r ^ (-(((d : ℝ) - 1) / 2)) * F (r - t)

/-- Exact first radial derivative `partial_r (sphWaveAnsatz d F r t)`. -/
noncomputable def sphWaveFirstR (d : ℕ) (F F' : ℝ → ℝ) (r t : ℝ) : ℝ :=
  -(((d : ℝ) - 1) / 2) * r ^ (-(((d : ℝ) + 1) / 2)) * F (r - t) +
    r ^ (-(((d : ℝ) - 1) / 2)) * F' (r - t)

/-- Exact second radial derivative `partial_r^2 (sphWaveAnsatz d F r t)`. -/
noncomputable def sphWaveSecondR (d : ℕ) (F F' F'' : ℝ → ℝ) (r t : ℝ) : ℝ :=
  (((d : ℝ) - 1) / 2) * (((d : ℝ) + 1) / 2) * r ^ (-(((d : ℝ) + 3) / 2)) * F (r - t) -
    ((d : ℝ) - 1) * r ^ (-(((d : ℝ) + 1) / 2)) * F' (r - t) +
    r ^ (-(((d : ℝ) - 1) / 2)) * F'' (r - t)

/-- Exact `d = 5` Darboux Cauchy shell `u_5(r, t) = F(r - t) / r^3 - F'(r - t) / r^2`. -/
noncomputable def darbouxD5Wave (F F' : ℝ → ℝ) (r t : ℝ) : ℝ :=
  F (r - t) / r ^ 3 - F' (r - t) / r ^ 2

/-- First radial derivative of `darbouxD5Wave`. -/
noncomputable def darbouxD5FirstR (F F' F'' : ℝ → ℝ) (r t : ℝ) : ℝ :=
  -3 * F (r - t) / r ^ 4 + 3 * F' (r - t) / r ^ 3 - F'' (r - t) / r ^ 2

/-- Second radial derivative of `darbouxD5Wave`. -/
noncomputable def darbouxD5SecondR (F F' F'' F''' : ℝ → ℝ) (r t : ℝ) : ℝ :=
  12 * F (r - t) / r ^ 5 - 12 * F' (r - t) / r ^ 4 +
    5 * F'' (r - t) / r ^ 3 - F''' (r - t) / r ^ 2

/-- Massless spin-`2` graviton helicity degrees of freedom in `D` spacetime dimensions:
`D (D + 1) / 2` symmetric components minus `2 D` de Donder and harmonic gauge conditions
(`0` for `D <= 2`, `D (D - 3) / 2` for `D >= 3`). -/
def gravitonDOF (D : ℕ) : ℤ :=
  if D ≤ 2 then 0 else ((D : ℤ) * ((D : ℤ) + 1)) / 2 - 2 * (D : ℤ)

/-- Explicit `2 x 2` `Cl(1, 1)` (`D = 2`) gamma matrices (`gamma_0^2 = 1`, `gamma_1^2 = -1`). -/
def gamma2D : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => !![0, 1; 1, 0]
  | ⟨1, _⟩ => !![0, -1; 1, 0]

/-- Explicit `2 x 2` chiral grading `sigma_3` for `Cl(1, 1)` (`D = 2`). -/
def chiral2D : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Ordered Clifford volume element `prod_{mu = 0}^{D - 1} gamma_mu`. -/
def oddDimCliffordVolume {D : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (γ : Fin D → Matrix n n ℂ) : Matrix n n ℂ :=
  (List.finRange D).foldr (fun μ acc => γ μ * acc) 1

private lemma newtonPotential_solves_laplace (k r : ℝ) (hr : 0 < r) :
    (HasDerivAt (newtonPotential 1 k) k r ∧
      HasDerivAt (fun _ : ℝ => k) 0 r ∧
      radialLaplacian 1 (newtonPotential 1 k) (fun _ : ℝ => k) (fun _ : ℝ => 0) r = 0) ∧
    (HasDerivAt (newtonPotential 2 k) (k / r) r ∧
      HasDerivAt (fun s : ℝ => k / s) (-k / r ^ 2) r ∧
      radialLaplacian 2 (newtonPotential 2 k) (fun s : ℝ => k / s) (fun s : ℝ => -k / s ^ 2) r = 0) ∧
    (∀ d : ℕ, 3 ≤ d →
      HasDerivAt (newtonPotential d k) (((d : ℝ) - 2) * k / r ^ (d - 1)) r ∧
      HasDerivAt (fun s : ℝ => ((d : ℝ) - 2) * k / s ^ (d - 1))
        (-((d : ℝ) - 2) * ((d : ℝ) - 1) * k / r ^ d) r ∧
      radialLaplacian d (newtonPotential d k)
        (fun s : ℝ => ((d : ℝ) - 2) * k / s ^ (d - 1))
        (fun s : ℝ => -((d : ℝ) - 2) * ((d : ℝ) - 1) * k / s ^ d) r = 0) := by
  have hid := hasDerivAt_id r
  refine ⟨⟨?_, hasDerivAt_const r k, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · have hfn : newtonPotential 1 k = fun s : ℝ => k * s := by
      ext s; simp [newtonPotential]
    rw [hfn]
    refine (hid.const_mul k).congr_deriv ?_; simp
  · simp [radialLaplacian]
  · have hfn : newtonPotential 2 k = fun s : ℝ => k * Real.log s := by
      ext s; simp [newtonPotential]
    rw [hfn]
    refine ((hid.log hr.ne').const_mul k).congr_deriv ?_
    simp [div_eq_mul_inv]
  · refine ((hasDerivAt_const r k).fun_div hid hr.ne').congr_deriv ?_
    simp
  · simp [radialLaplacian]; field_simp [hr.ne']; ring
  · intro d hd
    have hd1 : d ≠ 1 := by omega
    have hd2 : d ≠ 2 := by omega
    have hfn : newtonPotential d k = fun s : ℝ => -k / s ^ (d - 2) := by
      ext s; simp [newtonPotential, hd1, hd2]
    have hpow_sq1 : (r ^ (d - 2)) ^ 2 = r ^ (d - 3) * r ^ (d - 1) := by
      rw [← pow_add, ← pow_mul]; congr 1; omega
    have hpow_sq2 : (r ^ (d - 1)) ^ 2 = r ^ (d - 2) * r ^ d := by
      rw [← pow_add, ← pow_mul]; congr 1; omega
    have hcast2 : (((d - 2 : ℕ) : ℝ)) = (d : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have hcast1 : (((d - 1 : ℕ) : ℝ)) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have hd1_sub : HasDerivAt (newtonPotential d k) (((d : ℝ) - 2) * k / r ^ (d - 1)) r := by
      rw [hfn]
      have hdiv := (hasDerivAt_const r (-k)).fun_div (hid.fun_pow (d - 2))
        (pow_ne_zero (d - 2) hr.ne')
      refine hdiv.congr_deriv ?_
      simp only [id]
      rw [show d - 2 - 1 = d - 3 by omega, hpow_sq1, hcast2]
      field_simp [hr.ne']
      ring
    have hd2_sub : HasDerivAt (fun s : ℝ => ((d : ℝ) - 2) * k / s ^ (d - 1))
        (-((d : ℝ) - 2) * ((d : ℝ) - 1) * k / r ^ d) r := by
      have hdiv := (hasDerivAt_const r (((d : ℝ) - 2) * k)).fun_div (hid.fun_pow (d - 1))
        (pow_ne_zero (d - 1) hr.ne')
      refine hdiv.congr_deriv ?_
      simp only [id]
      rw [show d - 1 - 1 = d - 2 by omega, hpow_sq2, hcast1]
      field_simp [hr.ne']
      ring
    have hlap : radialLaplacian d (newtonPotential d k)
        (fun s : ℝ => ((d : ℝ) - 2) * k / s ^ (d - 1))
        (fun s : ℝ => -((d : ℝ) - 2) * ((d : ℝ) - 1) * k / s ^ d) r = 0 := by
      have hrpow_rel : r ^ d = r * r ^ (d - 1) := by
        calc r ^ d = r ^ (d - 1 + 1) := by congr 1; omega
          _ = r ^ (d - 1) * r := pow_succ _ _
          _ = r * r ^ (d - 1) := mul_comm _ _
      unfold radialLaplacian
      dsimp only
      rw [hrpow_rel, div_mul_div_comm, ← add_div]
      refine div_eq_zero_iff.mpr (Or.inl ?_)
      ring
    exact ⟨hd1_sub, hd2_sub, hlap⟩

private lemma vEffFromLaplace_d2_laws (k L : ℝ) (hk : 0 < k) (hL : 0 < L) :
    let r0 := L / Real.sqrt k
    0 < r0 ∧
    HasDerivAt (vEffFromLaplace 2 k L) 0 r0 ∧
    HasDerivAt (fun r : ℝ => k / r - L ^ 2 / r ^ 3) (2 * k ^ 2 / L ^ 2) r0 ∧
    0 < 2 * k ^ 2 / L ^ 2 ∧
    (∀ r : ℝ, 0 < r → vEffFromLaplace 2 k L r0 ≤ vEffFromLaplace 2 k L r) ∧
    Tendsto (vEffFromLaplace 2 k L) atTop atTop := by
  intro r0
  have hk_sq : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have hr0_pos : 0 < r0 := div_pos hL hk_sq
  have hr0_sq : r0 ^ 2 = L ^ 2 / k := by
    dsimp [r0]; rw [div_pow, Real.sq_sqrt hk.le]
  have hfn2 : vEffFromLaplace 2 k L = fun s : ℝ => k * Real.log s + L ^ 2 / (2 * s ^ 2) := by
    ext s; simp [vEffFromLaplace, newtonPotential]
  have hder1 : HasDerivAt (vEffFromLaplace 2 k L) 0 r0 := by
    rw [hfn2]
    have hid := hasDerivAt_id r0
    have h1 := (hid.log hr0_pos.ne').const_mul k
    have h2 := (hasDerivAt_const r0 (L ^ 2)).fun_div ((hid.fun_pow 2).const_mul 2)
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hr0_pos.ne'))
    refine (h1.fun_add h2).congr_deriv ?_
    simp only [id]
    have hk_eq : k = L ^ 2 / r0 ^ 2 := by rw [hr0_sq]; field_simp [hk.ne']
    rw [hk_eq]
    field_simp [hr0_pos.ne']
    ring
  have hder2 : HasDerivAt (fun r : ℝ => k / r - L ^ 2 / r ^ 3) (2 * k ^ 2 / L ^ 2) r0 := by
    have hid := hasDerivAt_id r0
    have h1 := (hasDerivAt_const r0 k).fun_div hid hr0_pos.ne'
    have h2 := (hasDerivAt_const r0 (L ^ 2)).fun_div (hid.fun_pow 3)
      (pow_ne_zero 3 hr0_pos.ne')
    refine (h1.fun_sub h2).congr_deriv ?_
    have hsimp : -k / r0 ^ 2 + 3 * L ^ 2 / r0 ^ 4 = 2 * k ^ 2 / L ^ 2 := by
      have hr0_4 : r0 ^ 4 = L ^ 4 / k ^ 2 := by
        calc r0 ^ 4 = (r0 ^ 2) ^ 2 := by ring
          _ = (L ^ 2 / k) ^ 2 := by rw [hr0_sq]
          _ = L ^ 4 / k ^ 2 := by ring
      rw [hr0_sq] at *
      calc -k / (L ^ 2 / k) + 3 * L ^ 2 / r0 ^ 4
          = -k / (L ^ 2 / k) + 3 * L ^ 2 / (L ^ 4 / k ^ 2) := by rw [hr0_4]
        _ = 2 * k ^ 2 / L ^ 2 := by field_simp [hk.ne', hL.ne']; ring
    rw [← hsimp]
    simp only [id]
    norm_num
    field_simp [hr0_pos.ne']
    ring
  have hmin : ∀ r : ℝ, 0 < r → vEffFromLaplace 2 k L r0 ≤ vEffFromLaplace 2 k L r := by
    intro r hr
    let x : ℝ := r0 ^ 2 / r ^ 2
    have hx_pos : 0 < x := by positivity
    have hlog_eq : 2 * (Real.log r - Real.log r0) = -Real.log x := by
      have hsq : x = (r0 / r) * (r0 / r) := by dsimp [x]; ring
      rw [hsq, Real.log_mul (div_pos hr0_pos hr).ne' (div_pos hr0_pos hr).ne',
        Real.log_div hr0_pos.ne' hr.ne']
      ring
    have hlog_ineq : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx_pos
    have hdiff : vEffFromLaplace 2 k L r - vEffFromLaplace 2 k L r0 =
        (k / 2) * (x - 1 - Real.log x) := by
      rw [hfn2]
      have h1 : Real.log r - Real.log r0 = -(1 / 2 : ℝ) * Real.log x := by linarith
      have h2 : L ^ 2 / (2 * r ^ 2) - L ^ 2 / (2 * r0 ^ 2) = (k / 2) * (x - 1) := by
        dsimp [x]
        rw [hr0_sq]
        field_simp [hk.ne', hL.ne', hr.ne']
      calc k * Real.log r + L ^ 2 / (2 * r ^ 2) - (k * Real.log r0 + L ^ 2 / (2 * r0 ^ 2))
          = k * (Real.log r - Real.log r0) + (L ^ 2 / (2 * r ^ 2) - L ^ 2 / (2 * r0 ^ 2)) := by ring
        _ = k * (-(1 / 2 : ℝ) * Real.log x) + (k / 2) * (x - 1) := by rw [h1, h2]
        _ = (k / 2) * (x - 1 - Real.log x) := by ring
    have hnonneg : 0 ≤ (k / 2) * (x - 1 - Real.log x) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  have htop : Tendsto (vEffFromLaplace 2 k L) atTop atTop := by
    have hlog_top : Tendsto (fun r : ℝ => k * Real.log r) atTop atTop :=
      Real.tendsto_log_atTop.const_mul_atTop hk
    refine Filter.tendsto_atTop_mono (fun r => ?_) hlog_top
    rw [hfn2]
    have hnn : 0 ≤ L ^ 2 / (2 * r ^ 2) := by positivity
    linarith
  exact ⟨hr0_pos, hder1, hder2, by positivity, hmin, htop⟩

private lemma vEffFromLaplace_d3_and_d4_and_d5 (k L : ℝ) (hk : 0 < k) :
    (0 < L →
      let r0 := L ^ 2 / k
      0 < r0 ∧
      HasDerivAt (vEffFromLaplace 3 k L) 0 r0 ∧
      HasDerivAt (fun r : ℝ => k / r ^ 2 - L ^ 2 / r ^ 3) (k ^ 4 / L ^ 6) r0 ∧
      0 < k ^ 4 / L ^ 6 ∧
      (∀ r : ℝ, 0 < r → vEffFromLaplace 3 k L r0 ≤ vEffFromLaplace 3 k L r) ∧
      Tendsto (vEffFromLaplace 3 k L) atTop (𝓝 0)) ∧
    (L ^ 2 ≠ 2 * k → ∀ r : ℝ, 0 < r →
      HasDerivAt (vEffFromLaplace 4 k L) ((2 * k - L ^ 2) / r ^ 3) r ∧
      (2 * k - L ^ 2) / r ^ 3 ≠ 0) ∧
    (∀ d : ℕ, 5 ≤ d →
      (0 < L →
        ∃ r0 : ℝ, 0 < r0 ∧
          HasDerivAt (vEffFromLaplace d k L) 0 r0 ∧
          HasDerivAt (fun r : ℝ => ((d : ℝ) - 2) * k / r ^ (d - 1) - L ^ 2 / r ^ 3)
            (-((d : ℝ) - 2) * ((d : ℝ) - 4) * k / r0 ^ d) r0 ∧
          -((d : ℝ) - 2) * ((d : ℝ) - 4) * k / r0 ^ d < 0) ∧
      Tendsto (vEffFromLaplace d k L) (𝓝[>] 0) atBot) := by
  have hv_eq : ∀ d : ℕ, 3 ≤ d →
      vEffFromLaplace d k L = Why3Plus1SpinStatisticsAndEverettLoopholes.vEff d k L := by
    intro d hd
    ext r
    have hd1 : d ≠ 1 := by omega
    have hd2 : d ≠ 2 := by omega
    simp [vEffFromLaplace, newtonPotential, Why3Plus1SpinStatisticsAndEverettLoopholes.vEff,
      hd1, hd2]
  have hup := Why3Plus1SpinStatisticsAndEverettLoopholes.Why3Plus1_E8ToE14Signatures_E8PerpTower_D4Uniqueness_And_E10KasnerSymmetry
  obtain ⟨_, _, ⟨_, _, ⟨_, _, _, hv3_up, hv4_up, hv5_up, _⟩⟩, _⟩ := hup
  refine ⟨?_, ?_, ?_⟩
  · intro hL
    have hd3 := hv3_up k L hk hL
    rw [← hv_eq 3 (by decide)] at hd3
    have hesc : Tendsto (vEffFromLaplace 3 k L) atTop (𝓝 0) := by
      rw [hv_eq 3 (by decide)]
      have h1 : Tendsto (fun r : ℝ => -k * r⁻¹) atTop (𝓝 (-k * 0)) :=
        tendsto_const_nhds.mul tendsto_inv_atTop_zero
      have h2 : Tendsto (fun r : ℝ => (L ^ 2 / 2) * (r⁻¹) ^ 2) atTop (𝓝 ((L ^ 2 / 2) * (0 : ℝ) ^ 2)) :=
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.pow 2)
      have hsum := h1.add h2
      rw [mul_zero, zero_pow (by decide), mul_zero, add_zero] at hsum
      refine hsum.congr fun r => ?_
      simp [Why3Plus1SpinStatisticsAndEverettLoopholes.vEff]
      ring
    exact ⟨hd3.1, hd3.2.1, hd3.2.2.1, hd3.2.2.2.1, hd3.2.2.2.2, hesc⟩
  · intro hne r hr
    have hd4 := hv4_up k L hk hne r hr
    rw [← hv_eq 4 (by decide)] at hd4
    exact hd4
  · intro d hd
    refine ⟨?_, ?_⟩
    · intro hL
      have hd_ge3 : 3 ≤ d := by omega
      have hdm4_pos : (0 : ℝ) < (d : ℝ) - 4 := by
        have : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have hdm2_pos : (0 : ℝ) < (d : ℝ) - 2 := by linarith
      set r0 : ℝ := (((d : ℝ) - 2) * k / L ^ 2) ^ (1 / ((d : ℝ) - 4))
      have hbase_pos : 0 < ((d : ℝ) - 2) * k / L ^ 2 := by positivity
      have hr0_pos : 0 < r0 := Real.rpow_pos_of_pos hbase_pos _
      have hr0_pow : r0 ^ (d - 4) = ((d : ℝ) - 2) * k / L ^ 2 := by
        have hc : ((d - 4 : ℕ) : ℝ) = (d : ℝ) - 4 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        dsimp [r0]
        rw [← Real.rpow_natCast, hc, ← Real.rpow_mul hbase_pos.le,
          one_div_mul_cancel hdm4_pos.ne', Real.rpow_one]
      have hL2_eq : L ^ 2 = ((d : ℝ) - 2) * k / r0 ^ (d - 4) := by
        rw [hr0_pow]; field_simp [hdm2_pos.ne', hk.ne', hL.ne']
      have hid := hasDerivAt_id r0
      have hpot := (newtonPotential_solves_laplace k r0 hr0_pos).2.2 d hd_ge3
      have hcent : HasDerivAt (fun r : ℝ => L ^ 2 / (2 * r ^ 2)) (-L ^ 2 / r0 ^ 3) r0 := by
        have h := (hasDerivAt_const r0 (L ^ 2)).fun_div ((hid.fun_pow 2).const_mul 2)
          (mul_ne_zero (by norm_num) (pow_ne_zero 2 hr0_pos.ne'))
        refine h.congr_deriv ?_
        simp only [id]; field_simp [hr0_pos.ne']; ring
      have hv_d1 : HasDerivAt (vEffFromLaplace d k L) 0 r0 := by
        have hfn_sum : vEffFromLaplace d k L =
            fun r : ℝ => newtonPotential d k r + L ^ 2 / (2 * r ^ 2) := rfl
        rw [hfn_sum]
        refine (hpot.1.fun_add hcent).congr_deriv ?_
        rw [hL2_eq]
        have hr_rel : r0 ^ (d - 1) = r0 ^ (d - 4) * r0 ^ 3 := by
          rw [← pow_add]; congr 1; omega
        rw [hr_rel]
        field_simp [hr0_pos.ne']
        ring
      have hcent_d2 : HasDerivAt (fun r : ℝ => L ^ 2 / r ^ 3) (-3 * L ^ 2 / r0 ^ 4) r0 := by
        have h := (hasDerivAt_const r0 (L ^ 2)).fun_div (hid.fun_pow 3) (pow_ne_zero 3 hr0_pos.ne')
        refine h.congr_deriv ?_
        simp only [id]; field_simp [hr0_pos.ne']; ring
      have hv_d2 : HasDerivAt (fun r : ℝ => ((d : ℝ) - 2) * k / r ^ (d - 1) - L ^ 2 / r ^ 3)
          (-((d : ℝ) - 2) * ((d : ℝ) - 4) * k / r0 ^ d) r0 := by
        refine (hpot.2.1.fun_sub hcent_d2).congr_deriv ?_
        rw [hL2_eq]
        have hr_rel : r0 ^ d = r0 ^ (d - 4) * r0 ^ 4 := by
          rw [← pow_add]; congr 1; omega
        rw [hr_rel]
        field_simp [hr0_pos.ne']
        ring
      have hneg : -((d : ℝ) - 2) * ((d : ℝ) - 4) * k / r0 ^ d < 0 := by
        have hnum : 0 < ((d : ℝ) - 2) * ((d : ℝ) - 4) * k := by positivity
        have hden : 0 < r0 ^ d := pow_pos hr0_pos d
        have hdiv : 0 < ((d : ℝ) - 2) * ((d : ℝ) - 4) * k / r0 ^ d := div_pos hnum hden
        linarith [show -((d : ℝ) - 2) * ((d : ℝ) - 4) * k / r0 ^ d =
          -(((d : ℝ) - 2) * ((d : ℝ) - 4) * k / r0 ^ d) by ring]
      exact ⟨r0, hr0_pos, hv_d1, hv_d2, hneg⟩
    · rw [hv_eq d (by omega)]
      exact hv5_up d hd k L hk

private lemma huygens_spherical_wave_residual (d : ℕ) (F F' F'' : ℝ → ℝ) (r t : ℝ) (hr : 0 < r)
    (hF1 : ∀ s : ℝ, HasDerivAt F (F' s) s) (hF2 : ∀ s : ℝ, HasDerivAt F' (F'' s) s) :
    HasDerivAt (fun s => sphWaveAnsatz d F s t) (sphWaveFirstR d F F' r t) r ∧
    HasDerivAt (fun s => sphWaveFirstR d F F' s t) (sphWaveSecondR d F F' F'' r t) r ∧
    HasDerivAt (fun s => sphWaveAnsatz d F r s)
      (-r ^ (-(((d : ℝ) - 1) / 2)) * F' (r - t)) t ∧
    HasDerivAt (fun s => -r ^ (-(((d : ℝ) - 1) / 2)) * F' (r - s))
      (r ^ (-(((d : ℝ) - 1) / 2)) * F'' (r - t)) t ∧
    (r ^ (-(((d : ℝ) - 1) / 2)) * F'' (r - t)) -
        radialLaplacian d (fun s => sphWaveAnsatz d F s t)
          (fun s => sphWaveFirstR d F F' s t) (fun s => sphWaveSecondR d F F' F'' s t) r =
      (((d : ℝ) - 1) * ((d : ℝ) - 3) / 4) * r ^ (-(((d : ℝ) + 3) / 2)) * F (r - t) := by
  have hid_r := hasDerivAt_id r
  have hid_r' : HasDerivAt (fun s : ℝ => s) 1 r := hid_r
  have hid_t' : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
  have hsub_r : HasDerivAt (fun s : ℝ => s - t) 1 r :=
    (hid_r'.fun_sub (hasDerivAt_const r t)).congr_deriv (sub_zero 1)
  have hsub_t : HasDerivAt (fun s : ℝ => r - s) (-1) t :=
    ((hasDerivAt_const t r).fun_sub hid_t').congr_deriv (zero_sub 1)
  have hF_r : HasDerivAt (fun s : ℝ => F (s - t)) (F' (r - t)) r := by
    simpa using hasDerivAt_comp_val (hF1 (r - t)) hsub_r rfl
  have hF'_r : HasDerivAt (fun s : ℝ => F' (s - t)) (F'' (r - t)) r := by
    simpa using hasDerivAt_comp_val (hF2 (r - t)) hsub_r rfl
  have hpow0 : HasDerivAt (fun s : ℝ => s ^ (-(((d : ℝ) - 1) / 2)))
      ((-(((d : ℝ) - 1) / 2)) * r ^ (-(((d : ℝ) + 1) / 2))) r := by
    have h := hid_r.rpow_const (p := -(((d : ℝ) - 1) / 2)) (Or.inl hr.ne')
    refine h.congr_deriv ?_
    rw [show -(((d : ℝ) - 1) / 2) - 1 = -(((d : ℝ) + 1) / 2) by ring]
    simp
  have hpow1 : HasDerivAt (fun s : ℝ => s ^ (-(((d : ℝ) + 1) / 2)))
      ((-(((d : ℝ) + 1) / 2)) * r ^ (-(((d : ℝ) + 3) / 2))) r := by
    have h := hid_r.rpow_const (p := -(((d : ℝ) + 1) / 2)) (Or.inl hr.ne')
    refine h.congr_deriv ?_
    rw [show -(((d : ℝ) + 1) / 2) - 1 = -(((d : ℝ) + 3) / 2) by ring]
    simp
  have hr1 : HasDerivAt (fun s => sphWaveAnsatz d F s t) (sphWaveFirstR d F F' r t) r := by
    unfold sphWaveAnsatz sphWaveFirstR
    refine (hpow0.fun_mul hF_r).congr_deriv ?_
    ring
  have hr2 : HasDerivAt (fun s => sphWaveFirstR d F F' s t) (sphWaveSecondR d F F' F'' r t) r := by
    unfold sphWaveFirstR sphWaveSecondR
    have hA := ((hpow1.const_mul (-(((d : ℝ) - 1) / 2))).fun_mul hF_r)
    have hB := (hpow0.fun_mul hF'_r)
    refine (hA.fun_add hB).congr_deriv ?_
    ring
  have ht1 : HasDerivAt (fun s => sphWaveAnsatz d F r s)
      (-r ^ (-(((d : ℝ) - 1) / 2)) * F' (r - t)) t := by
    unfold sphWaveAnsatz
    have hF_t : HasDerivAt (fun s : ℝ => F (r - s)) (-F' (r - t)) t := by
      simpa using hasDerivAt_comp_val (hF1 (r - t)) hsub_t rfl
    refine (hF_t.const_mul (r ^ (-(((d : ℝ) - 1) / 2)))).congr_deriv ?_
    ring
  have ht2 : HasDerivAt (fun s => -r ^ (-(((d : ℝ) - 1) / 2)) * F' (r - s))
      (r ^ (-(((d : ℝ) - 1) / 2)) * F'' (r - t)) t := by
    have hF'_t : HasDerivAt (fun s : ℝ => F' (r - s)) (-F'' (r - t)) t := by
      simpa using hasDerivAt_comp_val (hF2 (r - t)) hsub_t rfl
    refine (hF'_t.const_mul (-r ^ (-(((d : ℝ) - 1) / 2)))).congr_deriv ?_
    ring
  have hres : (r ^ (-(((d : ℝ) - 1) / 2)) * F'' (r - t)) -
      radialLaplacian d (fun s => sphWaveAnsatz d F s t)
        (fun s => sphWaveFirstR d F F' s t) (fun s => sphWaveSecondR d F F' F'' s t) r =
      (((d : ℝ) - 1) * ((d : ℝ) - 3) / 4) * r ^ (-(((d : ℝ) + 3) / 2)) * F (r - t) := by
    have hrpow_a : r ^ (-(((d : ℝ) + 1) / 2)) / r = r ^ (-(((d : ℝ) + 3) / 2)) := by
      rw [show -(((d : ℝ) + 3) / 2) = -(((d : ℝ) + 1) / 2) - 1 by ring,
        Real.rpow_sub_one hr.ne']
    have hrpow_b : r ^ (-(((d : ℝ) - 1) / 2)) / r = r ^ (-(((d : ℝ) + 1) / 2)) := by
      rw [show -(((d : ℝ) + 1) / 2) = -(((d : ℝ) - 1) / 2) - 1 by ring,
        Real.rpow_sub_one hr.ne']
    unfold radialLaplacian sphWaveSecondR sphWaveFirstR
    calc (r ^ (-(((d : ℝ) - 1) / 2)) * F'' (r - t)) -
          (((((d : ℝ) - 1) / 2) * (((d : ℝ) + 1) / 2) * r ^ (-(((d : ℝ) + 3) / 2)) * F (r - t) -
            ((d : ℝ) - 1) * r ^ (-(((d : ℝ) + 1) / 2)) * F' (r - t) +
            r ^ (-(((d : ℝ) - 1) / 2)) * F'' (r - t)) +
            ((d : ℝ) - 1) / r * (-(((d : ℝ) - 1) / 2) * r ^ (-(((d : ℝ) + 1) / 2)) * F (r - t) +
              r ^ (-(((d : ℝ) - 1) / 2)) * F' (r - t)))
        = -((((d : ℝ) - 1) / 2) * (((d : ℝ) + 1) / 2)) * r ^ (-(((d : ℝ) + 3) / 2)) * F (r - t) +
            ((d : ℝ) - 1) * r ^ (-(((d : ℝ) + 1) / 2)) * F' (r - t) +
            (((d : ℝ) - 1) ^ 2 / 2) * (r ^ (-(((d : ℝ) + 1) / 2)) / r) * F (r - t) -
            ((d : ℝ) - 1) * (r ^ (-(((d : ℝ) - 1) / 2)) / r) * F' (r - t) := by
          field_simp [hr.ne']; ring
      _ = -((((d : ℝ) - 1) / 2) * (((d : ℝ) + 1) / 2)) * r ^ (-(((d : ℝ) + 3) / 2)) * F (r - t) +
            ((d : ℝ) - 1) * r ^ (-(((d : ℝ) + 1) / 2)) * F' (r - t) +
            (((d : ℝ) - 1) ^ 2 / 2) * r ^ (-(((d : ℝ) + 3) / 2)) * F (r - t) -
            ((d : ℝ) - 1) * r ^ (-(((d : ℝ) + 1) / 2)) * F' (r - t) := by
          rw [hrpow_a, hrpow_b]
      _ = (((d : ℝ) - 1) * ((d : ℝ) - 3) / 4) * r ^ (-(((d : ℝ) + 3) / 2)) * F (r - t) := by
          ring
  exact ⟨hr1, hr2, ht1, ht2, hres⟩

private lemma darbouxD5_solves_wave (F F' F'' F''' : ℝ → ℝ) (r t : ℝ) (hr : 0 < r)
    (hF1 : ∀ s : ℝ, HasDerivAt F (F' s) s)
    (hF2 : ∀ s : ℝ, HasDerivAt F' (F'' s) s)
    (hF3 : ∀ s : ℝ, HasDerivAt F'' (F''' s) s) :
    HasDerivAt (fun s => darbouxD5Wave F F' s t) (darbouxD5FirstR F F' F'' r t) r ∧
    HasDerivAt (fun s => darbouxD5FirstR F F' F'' s t) (darbouxD5SecondR F F' F'' F''' r t) r ∧
    HasDerivAt (fun s => darbouxD5Wave F F' r s) (-F' (r - t) / r ^ 3 + F'' (r - t) / r ^ 2) t ∧
    HasDerivAt (fun s => -F' (r - s) / r ^ 3 + F'' (r - s) / r ^ 2)
      (F'' (r - t) / r ^ 3 - F''' (r - t) / r ^ 2) t ∧
    (F'' (r - t) / r ^ 3 - F''' (r - t) / r ^ 2) -
      radialLaplacian 5 (fun s => darbouxD5Wave F F' s t)
        (fun s => darbouxD5FirstR F F' F'' s t)
        (fun s => darbouxD5SecondR F F' F'' F''' s t) r = 0 := by
  have hid_r := hasDerivAt_id r
  have hid_r' : HasDerivAt (fun s : ℝ => s) 1 r := hid_r
  have hid_t' : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
  have hsub_r : HasDerivAt (fun s : ℝ => s - t) 1 r :=
    (hid_r'.fun_sub (hasDerivAt_const r t)).congr_deriv (sub_zero 1)
  have hsub_t : HasDerivAt (fun s : ℝ => r - s) (-1) t :=
    ((hasDerivAt_const t r).fun_sub hid_t').congr_deriv (zero_sub 1)
  have hF_r : HasDerivAt (fun s : ℝ => F (s - t)) (F' (r - t)) r := by
    simpa using hasDerivAt_comp_val (hF1 (r - t)) hsub_r rfl
  have hF'_r : HasDerivAt (fun s : ℝ => F' (s - t)) (F'' (r - t)) r := by
    simpa using hasDerivAt_comp_val (hF2 (r - t)) hsub_r rfl
  have hF''_r : HasDerivAt (fun s : ℝ => F'' (s - t)) (F''' (r - t)) r := by
    simpa using hasDerivAt_comp_val (hF3 (r - t)) hsub_r rfl
  have hF'_t : HasDerivAt (fun s : ℝ => F' (r - s)) (-F'' (r - t)) t := by
    simpa using hasDerivAt_comp_val (hF2 (r - t)) hsub_t rfl
  have hF''_t : HasDerivAt (fun s : ℝ => F'' (r - s)) (-F''' (r - t)) t := by
    simpa using hasDerivAt_comp_val (hF3 (r - t)) hsub_t rfl
  have hr1 : HasDerivAt (fun s => darbouxD5Wave F F' s t) (darbouxD5FirstR F F' F'' r t) r := by
    unfold darbouxD5Wave darbouxD5FirstR
    have h1 := hF_r.fun_div (hid_r.fun_pow 3) (pow_ne_zero 3 hr.ne')
    have h2 := hF'_r.fun_div (hid_r.fun_pow 2) (pow_ne_zero 2 hr.ne')
    refine (h1.fun_sub h2).congr_deriv ?_
    simp only [id]; field_simp [hr.ne']; ring
  have hr2 : HasDerivAt (fun s => darbouxD5FirstR F F' F'' s t)
      (darbouxD5SecondR F F' F'' F''' r t) r := by
    unfold darbouxD5FirstR darbouxD5SecondR
    have h1 := (hF_r.const_mul (-3)).fun_div (hid_r.fun_pow 4) (pow_ne_zero 4 hr.ne')
    have h2 := (hF'_r.const_mul 3).fun_div (hid_r.fun_pow 3) (pow_ne_zero 3 hr.ne')
    have h3 := hF''_r.fun_div (hid_r.fun_pow 2) (pow_ne_zero 2 hr.ne')
    have hfn : (fun s : ℝ => -3 * F (s - t) / s ^ 4 + 3 * F' (s - t) / s ^ 3 - F'' (s - t) / s ^ 2) =
        (fun s : ℝ => (-3 * F (s - t)) / s ^ 4 + (3 * F' (s - t)) / s ^ 3 - F'' (s - t) / s ^ 2) := rfl
    rw [hfn]
    refine ((h1.fun_add h2).fun_sub h3).congr_deriv ?_
    simp only [id]; field_simp [hr.ne']; ring
  have ht1 : HasDerivAt (fun s => darbouxD5Wave F F' r s)
      (-F' (r - t) / r ^ 3 + F'' (r - t) / r ^ 2) t := by
    unfold darbouxD5Wave
    have hF_t : HasDerivAt (fun s : ℝ => F (r - s)) (-F' (r - t)) t := by
      simpa using hasDerivAt_comp_val (hF1 (r - t)) hsub_t rfl
    refine ((hF_t.div_const (r ^ 3)).fun_sub (hF'_t.div_const (r ^ 2))).congr_deriv ?_
    ring
  have ht2 : HasDerivAt (fun s => -F' (r - s) / r ^ 3 + F'' (r - s) / r ^ 2)
      (F'' (r - t) / r ^ 3 - F''' (r - t) / r ^ 2) t := by
    refine (((hF'_t.fun_neg).div_const (r ^ 3)).fun_add (hF''_t.div_const (r ^ 2))).congr_deriv ?_
    ring
  have hres : (F'' (r - t) / r ^ 3 - F''' (r - t) / r ^ 2) -
      radialLaplacian 5 (fun s => darbouxD5Wave F F' s t)
        (fun s => darbouxD5FirstR F F' F'' s t)
        (fun s => darbouxD5SecondR F F' F'' F''' s t) r = 0 := by
    unfold radialLaplacian darbouxD5SecondR darbouxD5FirstR
    field_simp [hr.ne']; ring
  exact ⟨hr1, hr2, ht1, ht2, hres⟩

private lemma odd_dim_clifford_chirality_aux {D : ℕ} (hOdd : Odd D)
    {n : Type*} [Fintype n] [DecidableEq n]
    (γ : Fin D → Matrix n n ℂ) (c : ℂ) (hc : c ≠ 0)
    (hvol : oddDimCliffordVolume γ = c • (1 : Matrix n n ℂ))
    (X : Matrix n n ℂ) (hX : ∀ μ : Fin D, X * γ μ + γ μ * X = 0) :
    X = 0 := by
  have hanti : ∀ μ : Fin D, X * γ μ = -(γ μ * X) := fun μ => eq_neg_of_add_eq_zero_left (hX μ)
  have hfold : ∀ L : List (Fin D),
      X * L.foldr (fun μ acc => γ μ * acc) 1 =
        ((-1 : ℂ) ^ L.length) • (L.foldr (fun μ acc => γ μ * acc) 1 * X) := by
    intro L
    induction L with
    | nil => simp
    | cons μ tail ih =>
      simp only [List.foldr_cons, List.length_cons]
      calc X * (γ μ * tail.foldr (fun ν acc => γ ν * acc) 1)
          = (X * γ μ) * tail.foldr (fun ν acc => γ ν * acc) 1 := (Matrix.mul_assoc _ _ _).symm
        _ = -(γ μ * (X * tail.foldr (fun ν acc => γ ν * acc) 1)) := by
            rw [hanti μ, Matrix.neg_mul, Matrix.mul_assoc]
        _ = -(γ μ * (((-1 : ℂ) ^ tail.length) • (tail.foldr (fun ν acc => γ ν * acc) 1 * X))) := by
            rw [ih]
        _ = (-1 : ℂ) ^ (tail.length + 1) • ((γ μ * tail.foldr (fun ν acc => γ ν * acc) 1) * X) := by
            rw [Matrix.mul_smul, ← neg_smul, pow_succ, mul_neg_one, Matrix.mul_assoc]
  have hfull := hfold (List.finRange D)
  rw [List.length_finRange, hOdd.neg_one_pow] at hfull
  change X * oddDimCliffordVolume γ = (-1 : ℂ) • (oddDimCliffordVolume γ * X) at hfull
  rw [hvol, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
    neg_one_smul] at hfull
  have hadd := eq_neg_iff_add_eq_zero.mp hfull
  have h2c : (2 * c) • X = 0 := by rw [two_mul, add_smul, hadd]
  exact (smul_eq_zero.mp h2c).resolve_left (mul_ne_zero (by norm_num) hc)

private lemma gamma2D_chiral_chk :
    (∀ μ ν : Fin 2, gamma2D μ * gamma2D ν + gamma2D ν * gamma2D μ =
      (if μ = ν then (if μ = 0 then (2 : ℂ) else -2) else 0) • 1) ∧
    chiral2D * chiral2D = 1 ∧
    (∀ μ : Fin 2, chiral2D * gamma2D μ + gamma2D μ * chiral2D = 0) ∧
    Matrix.trace ((1 / 2 : ℂ) • (1 - chiral2D)) = 1 ∧
    Matrix.trace ((1 / 2 : ℂ) • (1 + chiral2D)) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro μ ν
    rcases fin2_cases μ with rfl | rfl <;> rcases fin2_cases ν with rfl | rfl <;>
      (ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        (simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
         dsimp [gamma2D]; norm_num [Complex.I_sq]))
  · ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [chiral2D, Matrix.mul_apply, Fin.sum_univ_two]
  · intro μ; rcases fin2_cases μ with rfl | rfl <;>
      (ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        (rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
         dsimp [chiral2D, gamma2D]; simp))
  · simp [chiral2D, Matrix.trace, Fin.sum_univ_two]; norm_num
  · simp [chiral2D, Matrix.trace, Fin.sum_univ_two]; norm_num

private lemma gravitonDOF_laws :
    (∀ D : ℕ, 3 ≤ D → gravitonDOF D = ((D : ℤ) * ((D : ℤ) - 3)) / 2) ∧
    gravitonDOF 2 = 0 ∧ gravitonDOF 3 = 0 ∧ gravitonDOF 4 = 2 ∧
    gravitonDOF 5 = 5 ∧ gravitonDOF 6 = 9 ∧
    (∀ D : ℕ, 0 < gravitonDOF D ↔ 4 ≤ D) ∧
    (∀ D : ℕ, gravitonDOF D = 2 ↔ D = 4) := by
  have h3 : ∀ D : ℕ, 3 ≤ D → gravitonDOF D = ((D : ℤ) * ((D : ℤ) - 3)) / 2 := by
    intro D hD
    have hnot : ¬ D ≤ 2 := by omega
    simp only [gravitonDOF, hnot, ↓reduceIte]
    have heq : (D : ℤ) * ((D : ℤ) + 1) - 4 * (D : ℤ) = (D : ℤ) * ((D : ℤ) - 3) := by ring
    omega
  have hpos : ∀ D : ℕ, 0 < gravitonDOF D ↔ 4 ≤ D := by
    intro D
    constructor
    · intro h
      by_contra hlt
      have hle : D = 0 ∨ D = 1 ∨ D = 2 ∨ D = 3 := by omega
      rcases hle with rfl | rfl | rfl | rfl <;> simp [gravitonDOF] at h
    · intro h4
      rw [h3 D (by omega)]
      have hmul : (4 : ℤ) ≤ (D : ℤ) * ((D : ℤ) - 3) := by nlinarith
      omega
  have h2 : ∀ D : ℕ, gravitonDOF D = 2 ↔ D = 4 := by
    intro D
    constructor
    · intro h
      have h4 : 4 ≤ D := (hpos D).mp (by omega)
      rw [h3 D (by omega)] at h
      by_contra hne
      have h5 : (5 : ℤ) ≤ (D : ℤ) := by omega
      have hmul : (10 : ℤ) ≤ (D : ℤ) * ((D : ℤ) - 3) := by nlinarith
      omega
    · rintro rfl; decide
  exact ⟨h3, by decide, by decide, by decide, by decide, by decide, hpos, h2⟩

/-- **Headline Theorem 1 (`Why3Plus1_LaplaceGauss_HuygensSharpPropagation_GravitonDOF_CRY130`, `CRY-130`, `shape, not a result`):**
Closes Audit CQ's PDE, graviton-DOF, and chirality blockers (`second-read-green-boxes-cq.md`):
1. `d`-dimensional radial Laplace/Gauss solutions (`Delta_d V_d = 0` via `HasDerivAt`) and
   effective central-force stability trichotomy derived from `V_d`: linear confinement (`d = 1`),
   logarithmic confinement with no escape (`d = 2`), unique global minimum with escape (`d = 3`),
   marginal (`d = 4`), and unstable maximum + `r -> 0+` collapse (`d >= 5`).
2. `d`-dimensional distortionless single-power spherical wave residual `((d - 1)(d - 3) / 4) r^(-(d+3)/2) F(r - t)` via
   `HasDerivAt`, vanishing for nonzero `F(r - t)` **iff** `d = 1` or `d = 3` (with `d = 5` Darboux
   derivative-distorted sharp light-cone shell `F/r^3 - F'/r^2`).
3. Massless spin-`2` graviton DOF `gravitonDOF D = D(D + 1)/2 - 2 D = D(D - 3)/2`, universal
   odd-`D` Clifford chirality obstruction (`D = 2, 4` chiral vs odd `D` zero chiral anticommutant),
   unique `(d = 3, D = 4)` selection across all `d : N` (from distortionless single-power spherical
   waves `d in {1, 3}` and from the parity proxy `Odd d` for odd-`d` Darboux Huygens + stability/escape),
   and direct wiring to `E_8..E_{14}` (`E_{12} = E_8 perp (A_3 + 1 time)`, `E_1` `SU(2) -> SO(3)`,
   `SL(2, C)`, `Cl(1, 3)` vs `Cl(1, 4)`, and `E_{10}` `S_{10}` symmetry). -/
theorem Why3Plus1_LaplaceGauss_HuygensSharpPropagation_GravitonDOF_CRY130 :
    (∀ k r : ℝ, 0 < r →
      (HasDerivAt (newtonPotential 1 k) k r ∧
        radialLaplacian 1 (newtonPotential 1 k) (fun _ : ℝ => k) (fun _ : ℝ => 0) r = 0) ∧
      (HasDerivAt (newtonPotential 2 k) (k / r) r ∧
        HasDerivAt (fun s : ℝ => k / s) (-k / r ^ 2) r ∧
        radialLaplacian 2 (newtonPotential 2 k) (fun s : ℝ => k / s) (fun s : ℝ => -k / s ^ 2) r = 0) ∧
      (∀ d : ℕ, 3 ≤ d →
        HasDerivAt (newtonPotential d k) (((d : ℝ) - 2) * k / r ^ (d - 1)) r ∧
        HasDerivAt (fun s : ℝ => ((d : ℝ) - 2) * k / s ^ (d - 1))
          (-((d : ℝ) - 2) * ((d : ℝ) - 1) * k / r ^ d) r ∧
        radialLaplacian d (newtonPotential d k)
          (fun s : ℝ => ((d : ℝ) - 2) * k / s ^ (d - 1))
          (fun s : ℝ => -((d : ℝ) - 2) * ((d : ℝ) - 1) * k / s ^ d) r = 0)) ∧
    (∀ k L : ℝ, 0 < k →
      Tendsto (newtonPotential 1 k) atTop atTop ∧
      (0 < L →
        let r2 := L / Real.sqrt k
        0 < r2 ∧ HasDerivAt (vEffFromLaplace 2 k L) 0 r2 ∧
        0 < 2 * k ^ 2 / L ^ 2 ∧
        HasDerivAt (fun r : ℝ => k / r - L ^ 2 / r ^ 3) (2 * k ^ 2 / L ^ 2) r2 ∧
        (∀ r : ℝ, 0 < r → vEffFromLaplace 2 k L r2 ≤ vEffFromLaplace 2 k L r) ∧
        Tendsto (vEffFromLaplace 2 k L) atTop atTop) ∧
      (0 < L →
        let r3 := L ^ 2 / k
        0 < r3 ∧ HasDerivAt (vEffFromLaplace 3 k L) 0 r3 ∧
        0 < k ^ 4 / L ^ 6 ∧
        HasDerivAt (fun r : ℝ => k / r ^ 2 - L ^ 2 / r ^ 3) (k ^ 4 / L ^ 6) r3 ∧
        (∀ r : ℝ, 0 < r → vEffFromLaplace 3 k L r3 ≤ vEffFromLaplace 3 k L r) ∧
        Tendsto (vEffFromLaplace 3 k L) atTop (𝓝 0)) ∧
      (L ^ 2 ≠ 2 * k → ∀ r : ℝ, 0 < r →
        HasDerivAt (vEffFromLaplace 4 k L) ((2 * k - L ^ 2) / r ^ 3) r ∧
        (2 * k - L ^ 2) / r ^ 3 ≠ 0) ∧
      (∀ d : ℕ, 5 ≤ d →
        (0 < L →
          ∃ r0 : ℝ, 0 < r0 ∧
            HasDerivAt (vEffFromLaplace d k L) 0 r0 ∧
            HasDerivAt (fun r : ℝ => ((d : ℝ) - 2) * k / r ^ (d - 1) - L ^ 2 / r ^ 3)
              (-((d : ℝ) - 2) * ((d : ℝ) - 4) * k / r0 ^ d) r0 ∧
            -((d : ℝ) - 2) * ((d : ℝ) - 4) * k / r0 ^ d < 0) ∧
        Tendsto (vEffFromLaplace d k L) (𝓝[>] 0) atBot)) ∧
    ((∀ (d : ℕ) (F F' F'' : ℝ → ℝ) (r t : ℝ), 0 < r →
        (∀ s : ℝ, HasDerivAt F (F' s) s) → (∀ s : ℝ, HasDerivAt F' (F'' s) s) →
        HasDerivAt (fun s => sphWaveAnsatz d F s t) (sphWaveFirstR d F F' r t) r ∧
        HasDerivAt (fun s => sphWaveFirstR d F F' s t) (sphWaveSecondR d F F' F'' r t) r ∧
        HasDerivAt (fun s => sphWaveAnsatz d F r s)
          (-r ^ (-(((d : ℝ) - 1) / 2)) * F' (r - t)) t ∧
        HasDerivAt (fun s => -r ^ (-(((d : ℝ) - 1) / 2)) * F' (r - s))
          (r ^ (-(((d : ℝ) - 1) / 2)) * F'' (r - t)) t ∧
        (r ^ (-(((d : ℝ) - 1) / 2)) * F'' (r - t)) -
            radialLaplacian d (fun s => sphWaveAnsatz d F s t)
              (fun s => sphWaveFirstR d F F' s t) (fun s => sphWaveSecondR d F F' F'' s t) r =
          (((d : ℝ) - 1) * ((d : ℝ) - 3) / 4) * r ^ (-(((d : ℝ) + 3) / 2)) * F (r - t) ∧
        (F (r - t) ≠ 0 →
          ((r ^ (-(((d : ℝ) - 1) / 2)) * F'' (r - t)) -
            radialLaplacian d (fun s => sphWaveAnsatz d F s t)
              (fun s => sphWaveFirstR d F F' s t)
              (fun s => sphWaveSecondR d F F' F'' s t) r = 0 ↔ d = 1 ∨ d = 3))) ∧
      (∀ (F F' F'' F''' : ℝ → ℝ) (r t : ℝ), 0 < r →
        (∀ s : ℝ, HasDerivAt F (F' s) s) → (∀ s : ℝ, HasDerivAt F' (F'' s) s) →
        (∀ s : ℝ, HasDerivAt F'' (F''' s) s) →
        HasDerivAt (fun s => darbouxD5Wave F F' s t) (darbouxD5FirstR F F' F'' r t) r ∧
        HasDerivAt (fun s => darbouxD5FirstR F F' F'' s t) (darbouxD5SecondR F F' F'' F''' r t) r ∧
        (F'' (r - t) / r ^ 3 - F''' (r - t) / r ^ 2) -
          radialLaplacian 5 (fun s => darbouxD5Wave F F' s t)
            (fun s => darbouxD5FirstR F F' F'' s t)
            (fun s => darbouxD5SecondR F F' F'' F''' s t) r = 0)) ∧
    (((∀ D : ℕ, 3 ≤ D → gravitonDOF D = ((D : ℤ) * ((D : ℤ) - 3)) / 2) ∧
        gravitonDOF 2 = 0 ∧ gravitonDOF 3 = 0 ∧ gravitonDOF 4 = 2 ∧
        gravitonDOF 5 = 5 ∧ gravitonDOF 6 = 9 ∧
        (∀ D : ℕ, 0 < gravitonDOF D ↔ 4 ≤ D) ∧
        (∀ D : ℕ, gravitonDOF D = 2 ↔ D = 4)) ∧
      (∀ {D : ℕ}, Odd D → ∀ {n : Type} [Fintype n] [DecidableEq n]
        (γ : Fin D → Matrix n n ℂ) (c : ℂ), c ≠ 0 →
        oddDimCliffordVolume γ = c • (1 : Matrix n n ℂ) →
        ∀ X : Matrix n n ℂ, (∀ μ : Fin D, X * γ μ + γ μ * X = 0) → X = 0) ∧
      (chiral2D * chiral2D = 1 ∧
        (∀ μ : Fin 2, chiral2D * gamma2D μ + gamma2D μ * chiral2D = 0) ∧
        Matrix.trace ((1 / 2 : ℂ) • (1 - chiral2D)) = 1 ∧
        Matrix.trace ((1 / 2 : ℂ) • (1 + chiral2D)) = 1) ∧
      (∀ d : ℕ,
        ((0 < gravitonDOF (d + 1) ∧ (((d : ℝ) - 1) * ((d : ℝ) - 3) / 4 = 0)) ↔ d = 3) ∧
        ((0 < gravitonDOF (d + 1) ∧ Odd d ∧
          (∀ k L : ℝ, 0 < k → 0 < L →
            (∃ r0 : ℝ, 0 < r0 ∧ HasDerivAt (vEffFromLaplace d k L) 0 r0 ∧
              (∀ r : ℝ, 0 < r → vEffFromLaplace d k L r0 ≤ vEffFromLaplace d k L r)) ∧
            Tendsto (vEffFromLaplace d k L) atTop (𝓝 0))) ↔ d = 3)) ∧
      ((∀ n ∈ ([10, 11, 12, 13, 14] : List ℕ),
          (Why3Plus1SpinStatisticsAndEverettLoopholes.cartanE_gen n).det = 9 - (n : ℤ) ∧
          (Why3Plus1SpinStatisticsAndEverettLoopholes.gramPerpLor n).det = 9 - (n : ℤ) ∧
          nrmE n (Why3Plus1SpinStatisticsAndEverettLoopholes.wTime n) = -((n : ℤ) - 9) * ((n : ℤ) - 8)) ∧
        (Why3Plus1SpinStatisticsAndEverettLoopholes.cartanE_gen 12).submatrix
            (Why3Plus1SpinStatisticsAndEverettLoopholes.idxTailA 12)
            (Why3Plus1SpinStatisticsAndEverettLoopholes.idxTailA 12) = CartanMatrix.A 3 ∧
        Why3Plus1SpinStatisticsAndEverettLoopholes.wTime 12 = w_time ∧
        a3Roots12.length = 12 ∧
        (Why3Plus1SpinStatisticsAndEverettLoopholes.chiralProjL *
            Why3Plus1SpinStatisticsAndEverettLoopholes.chiralProjL =
          Why3Plus1SpinStatisticsAndEverettLoopholes.chiralProjL ∧
          Why3Plus1SpinStatisticsAndEverettLoopholes.chiralProjL +
            Why3Plus1SpinStatisticsAndEverettLoopholes.chiralProjR = 1 ∧
          Matrix.trace Why3Plus1SpinStatisticsAndEverettLoopholes.chiralProjL = 2 ∧
          Matrix.trace Why3Plus1SpinStatisticsAndEverettLoopholes.chiralProjR = 2) ∧
        (∀ X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
          (∀ μ : Fin 5,
            X * Why3Plus1SpinStatisticsAndEverettLoopholes.gamma5D μ +
            Why3Plus1SpinStatisticsAndEverettLoopholes.gamma5D μ * X = 0) → X = 0) ∧
        (∀ σ : Equiv.Perm (Fin 10),
          (Why3Plus1SpinStatisticsAndEverettLoopholes.permMat10 ℚ σ)ᵀ *
            E10KasnerBilliard.dewittG 10 *
            Why3Plus1SpinStatisticsAndEverettLoopholes.permMat10 ℚ σ =
          E10KasnerBilliard.dewittG 10))) := by
  have hup := Why3Plus1SpinStatisticsAndEverettLoopholes.Why3Plus1_E8ToE14Signatures_E8PerpTower_D4Uniqueness_And_E10KasnerSymmetry
  obtain ⟨⟨_, _, _, hLor⟩,
    ⟨hperp_all, _, _, _, hA3, _, _, hw12, ha3len⟩,
    ⟨_, ⟨⟨_, _, hPL2, _, _, hsum, htrL, htrR, _⟩, _, _, _, hnoAnti⟩, _⟩,
    ⟨hS10, _⟩⟩ := hup
  obtain ⟨_, _, _, hdof4, _, _, hdof_pos, _⟩ := gravitonDOF_laws
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨gravitonDOF_laws, ?_, ?_, ?_, ?_⟩⟩
  · intro k r hr
    have hl := newtonPotential_solves_laplace k r hr
    exact ⟨⟨hl.1.1, hl.1.2.2⟩, hl.2.1, hl.2.2⟩
  · intro k L hk
    have h1_top : Tendsto (newtonPotential 1 k) atTop atTop := by
      have hf : newtonPotential 1 k = fun r : ℝ => k * r := by ext r; simp [newtonPotential]
      rw [hf]
      exact tendsto_id.const_mul_atTop hk
    have h345 := vEffFromLaplace_d3_and_d4_and_d5 k L hk
    refine ⟨h1_top, ?_, ?_, h345.2.1, h345.2.2⟩
    · intro hL
      have h2 := vEffFromLaplace_d2_laws k L hk hL
      exact ⟨h2.1, h2.2.1, h2.2.2.2.1, h2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2⟩
    · intro hL
      have h3 := h345.1 hL
      exact ⟨h3.1, h3.2.1, h3.2.2.2.1, h3.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2⟩
  · intro d F F' F'' r t hr hF1 hF2
    have hw := huygens_spherical_wave_residual d F F' F'' r t hr hF1 hF2
    refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2, ?_⟩
    intro hFne
    rw [hw.2.2.2.2]
    have hrpow_pos : 0 < r ^ (-(((d : ℝ) + 3) / 2)) := Real.rpow_pos_of_pos hr _
    constructor
    · intro hzero
      have hmul : (((d : ℝ) - 1) * ((d : ℝ) - 3) / 4) = 0 := by
        by_contra hnz
        have : (((d : ℝ) - 1) * ((d : ℝ) - 3) / 4) * r ^ (-(((d : ℝ) + 3) / 2)) * F (r - t) ≠ 0 :=
          mul_ne_zero (mul_ne_zero hnz hrpow_pos.ne') hFne
        exact this hzero
      have hprod : ((d : ℝ) - 1) * ((d : ℝ) - 3) = 0 := by linarith
      rcases mul_eq_zero.mp hprod with hd1 | hd3
      · left; exact Nat.cast_injective (show (d : ℝ) = ((1 : ℕ) : ℝ) by rw [Nat.cast_one]; linarith)
      · right; exact Nat.cast_injective (show (d : ℝ) = ((3 : ℕ) : ℝ) by rw [Nat.cast_ofNat]; linarith)
    · rintro (rfl | rfl) <;> norm_num
  · intro F F' F'' F''' r t hr hF1 hF2 hF3
    have hd5 := darbouxD5_solves_wave F F' F'' F''' r t hr hF1 hF2 hF3
    exact ⟨hd5.1, hd5.2.1, hd5.2.2.2.2⟩
  · intro D hOdd n _ _ γ c hc hvol X hX
    exact odd_dim_clifford_chirality_aux hOdd γ c hc hvol X hX
  · exact ⟨gamma2D_chiral_chk.2.1, gamma2D_chiral_chk.2.2.1,
      gamma2D_chiral_chk.2.2.2.1, gamma2D_chiral_chk.2.2.2.2⟩
  · intro d
    refine ⟨?_, ?_⟩
    · constructor
      · rintro ⟨hg, hh⟩
        have hd3 : 3 ≤ d := by have := (hdof_pos (d + 1)).mp hg; omega
        have hprod : ((d : ℝ) - 1) * ((d : ℝ) - 3) = 0 := by linarith
        rcases mul_eq_zero.mp hprod with h1 | h3
        · have : d = 1 := Nat.cast_injective (show (d : ℝ) = ((1 : ℕ) : ℝ) by rw [Nat.cast_one]; linarith); omega
        · exact Nat.cast_injective (show (d : ℝ) = ((3 : ℕ) : ℝ) by rw [Nat.cast_ofNat]; linarith)
      · rintro rfl
        exact ⟨by rw [hdof4]; norm_num, by norm_num⟩
    · constructor
      · rintro ⟨hg, hOdd, hstab⟩
        have hd3 : 3 ≤ d := by have := (hdof_pos (d + 1)).mp hg; omega
        rcases lt_trichotomy d 3 with hlt | rfl | hgt
        · omega
        · rfl
        · by_cases hd4 : d = 4
          · subst hd4; exfalso; rcases hOdd with ⟨k, hk⟩; omega
          · have hd5 : 5 ≤ d := by omega
            obtain ⟨⟨r0, hr0_pos, _, hmin⟩, _⟩ := hstab 1 1 zero_lt_one zero_lt_one
            let r1 : ℝ := 1 / (2 * (|vEffFromLaplace d 1 1 r0| + 3))
            have hr1_pos : 0 < r1 := by dsimp [r1]; positivity
            have hr1_lt1 : r1 < 1 := by
              dsimp [r1]
              have hge : (2 : ℝ) ≤ 2 * (|vEffFromLaplace d 1 1 r0| + 3) := by
                have := abs_nonneg (vEffFromLaplace d 1 1 r0)
                linarith
              rw [div_lt_one (by linarith)]
              linarith
            have hd1 : d ≠ 1 := by omega
            have hd2 : d ≠ 2 := by omega
            have hr1_d4 : r1 ^ (d - 4) ≤ 1 := pow_le_one₀ hr1_pos.le hr1_lt1.le
            have hr1_d2 : r1 ^ (d - 2) ≤ r1 := by
              have h1 : r1 ^ (d - 3) ≤ 1 := pow_le_one₀ hr1_pos.le hr1_lt1.le
              calc r1 ^ (d - 2) = r1 ^ (d - 3 + 1) := by congr 1; omega
                _ = r1 ^ (d - 3) * r1 := pow_succ _ _
                _ ≤ 1 * r1 := mul_le_mul_of_nonneg_right h1 hr1_pos.le
                _ = r1 := one_mul r1
            have hr1_d2_pos : 0 < r1 ^ (d - 2) := pow_pos hr1_pos _
            have hveff_eq : vEffFromLaplace d 1 1 r1 = (r1 ^ (d - 4) / 2 - 1) / r1 ^ (d - 2) := by
              have hpow_rel : r1 ^ (d - 2) = r1 ^ (d - 4) * r1 ^ 2 := by
                rw [← pow_add]; congr 1; omega
              simp only [vEffFromLaplace, newtonPotential, hd1, hd2, ↓reduceIte, one_pow,
                hpow_rel]
              field_simp [hr1_pos.ne', (pow_ne_zero (d - 4) hr1_pos.ne')]
              ring
            have hnum_le : r1 ^ (d - 4) / 2 - 1 ≤ -(1 / 2 : ℝ) := by linarith
            have hv_le1 : vEffFromLaplace d 1 1 r1 ≤ -(1 / 2 : ℝ) / r1 ^ (d - 2) := by
              rw [hveff_eq]
              exact div_le_div_of_nonneg_right hnum_le hr1_d2_pos.le
            have hv_le2 : -(1 / 2 : ℝ) / r1 ^ (d - 2) ≤ -(1 / 2 : ℝ) / r1 := by
              have hdiv : (1 / 2 : ℝ) / r1 ≤ (1 / 2 : ℝ) / r1 ^ (d - 2) :=
                div_le_div_of_nonneg_left (by norm_num) hr1_d2_pos hr1_d2
              linarith [show -(1 / 2 : ℝ) / r1 ^ (d - 2) = -((1 / 2 : ℝ) / r1 ^ (d - 2)) by ring,
                show -(1 / 2 : ℝ) / r1 = -((1 / 2 : ℝ) / r1) by ring]
            have hval_r1 : -(1 / 2 : ℝ) / r1 = -(|vEffFromLaplace d 1 1 r0| + 3) := by
              dsimp [r1]; field_simp
            have hmin_r1 := hmin r1 hr1_pos
            have hlt_abs : -(|vEffFromLaplace d 1 1 r0| + 3) < vEffFromLaplace d 1 1 r0 := by
              have := neg_abs_le (vEffFromLaplace d 1 1 r0)
              linarith
            linarith
      · rintro rfl
        refine ⟨by rw [hdof4]; norm_num, ⟨1, by ring⟩, fun k L hk hL => ?_⟩
        obtain ⟨hr0, hd0, _, _, hmin, hesc⟩ := (vEffFromLaplace_d3_and_d4_and_d5 k L hk).1 hL
        exact ⟨⟨L ^ 2 / k, hr0, hd0, hmin⟩, hesc⟩
  · refine ⟨fun n hn => ?_, hA3, hw12, ha3len, ⟨hPL2, hsum, htrL, htrR⟩, hnoAnti,
      fun σ => (hS10 σ).1⟩
    obtain ⟨_, hperp_det, _, _, _, _, hperp_nrm, _⟩ := hperp_all n (List.mem_cons_of_mem 9 hn)
    exact ⟨(hLor n hn).1, hperp_det, hperp_nrm⟩


/-! ## §2 `CRY-460`: Exact `E_8` Baryon/Lepton Vertices, `Z_6 x Z_7` All-Orders Protection, `DW45`, & `dim-6` Scaling -/

/-- Rational baryon number `B` on `E_8` roots: `(pair8 threeBL r) / 3` on colored roots, `0` on color singlets. -/
def baryonNum (r : Fin 8 → ℤ) : ℚ :=
  if EdgeAxes.c1 r ≠ 0 ∨ EdgeAxes.c2 r ≠ 0 then
    (pair8 Z5AnarchyDW45EscapeAndBlochHorizonNoGo.threeBL r : ℚ) / 3
  else 0

/-- Rational lepton number `L` on `E_8` roots: `-(pair8 threeBL r) / 3` on color singlets, `0` on colored roots. -/
def leptonNum (r : Fin 8 → ℤ) : ℚ :=
  if EdgeAxes.c1 r = 0 ∧ EdgeAxes.c2 r = 0 then
    -((pair8 Z5AnarchyDW45EscapeAndBlochHorizonNoGo.threeBL r : ℚ) / 3)
  else 0

/-- Gauge transitions `(a, b, a - b)` among `copyList3` matter roots with `a - b` in `G`. -/
def gaugeTransitions (G : List (Fin 8 → ℤ)) : List ((Fin 8 → ℤ) × (Fin 8 → ℤ) × (Fin 8 → ℤ)) :=
  copyList3.flatMap fun a =>
    copyList3.filterMap fun b =>
      if (a - b) ∈ G then some (a, b, a - b) else none

/-- Yukawa vertices `(a, b, a + b)` among `copyList3` matter roots with `a + b` in `H`. -/
def yukawaVertices (H : List (Fin 8 → ℤ)) : List ((Fin 8 → ℤ) × (Fin 8 → ℤ) × (Fin 8 → ℤ)) :=
  copyList3.flatMap fun a =>
    copyList3.filterMap fun b =>
      if (a + b) ∈ H then some (a, b, a + b) else none

/-- Dimension-`6` gauge-mediated proton-lifetime scaling `tau_p^(6) = M_X^4 / (alpha_GUT^2 * m_p^5)` (`shape, not a result`). -/
noncomputable def tau_p_dim6 (M_X alpha_GUT m_p : ℝ) : ℝ :=
  M_X ^ 4 / (alpha_GUT ^ 2 * m_p ^ 5)

private def smGauge8Keys : List ℤ := smGauge8.map rootKey32
private def d5Leptoquark12Keys : List ℤ := d5Leptoquark12.map rootKey32
private def higgs24Keys : List ℤ := HiggsAndPhoton.higgs24.map rootKey32
private def coltrip36Keys : List ℤ := coltrip36.map rootKey32

private def gaugeTransitionsFast (K : List ℤ) : List ((Fin 8 → ℤ) × (Fin 8 → ℤ) × (Fin 8 → ℤ)) :=
  copyList3.flatMap fun a =>
    copyList3.filterMap fun b =>
      if rootKey32 (a - b) ∈ K then some (a, b, a - b) else none

private def yukawaVerticesFast (K : List ℤ) : List ((Fin 8 → ℤ) × (Fin 8 → ℤ) × (Fin 8 → ℤ)) :=
  copyList3.flatMap fun a =>
    copyList3.filterMap fun b =>
      if rootKey32 (a + b) ∈ K then some (a, b, a + b) else none

private lemma filterMap_congr_mem_loc {α β : Type*} (L : List α) (f g : α → Option β)
    (hfg : ∀ x ∈ L, f x = g x) : L.filterMap f = L.filterMap g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, hfg x (by simp)]
    rw [ih fun y hy => hfg y (by simp [hy])]

private lemma flatMap_congr_mem_loc {α β : Type*} (L : List α) (f g : α → List β)
    (hfg : ∀ x ∈ L, f x = g x) : L.flatMap f = L.flatMap g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, hfg x (by simp)]
    rw [ih fun y hy => hfg y (by simp [hy])]

private lemma list_bounds_mem_iff_key (L : List (Fin 8 → ℤ))
    (hL : ∀ r ∈ L, ∀ i : Fin 8, -16 ≤ r i ∧ r i < 16)
    {v : Fin 8 → ℤ} (hv : ∀ i : Fin 8, -16 ≤ v i ∧ v i < 16) :
    v ∈ L ↔ rootKey32 v ∈ L.map rootKey32 := by
  constructor
  · intro h; exact List.mem_map.2 ⟨v, h, rfl⟩
  · intro h
    rcases List.mem_map.1 h with ⟨r, hr, hkr⟩
    rw [← rootKey32_inj (hL r hr) hv hkr]
    exact hr

private lemma copyList3_bounds_chk :
    ∀ r ∈ copyList3, ∀ i : Fin 8, -6 ≤ r i ∧ r i ≤ 6 := by decide +kernel

private lemma target_bounds_chk :
    (∀ r ∈ smGauge8, ∀ i : Fin 8, -16 ≤ r i ∧ r i < 16) ∧
    (∀ r ∈ d5Leptoquark12, ∀ i : Fin 8, -16 ≤ r i ∧ r i < 16) ∧
    (∀ r ∈ HiggsAndPhoton.higgs24, ∀ i : Fin 8, -16 ≤ r i ∧ r i < 16) ∧
    (∀ r ∈ coltrip36, ∀ i : Fin 8, -16 ≤ r i ∧ r i < 16) := by decide +kernel

private lemma gaugeTransitions_fast_eq (L : List (Fin 8 → ℤ))
    (hL : ∀ r ∈ L, ∀ i : Fin 8, -16 ≤ r i ∧ r i < 16) :
    gaugeTransitions L = gaugeTransitionsFast (L.map rootKey32) := by
  unfold gaugeTransitions gaugeTransitionsFast
  refine flatMap_congr_mem_loc copyList3 _ _ fun a ha => ?_
  refine filterMap_congr_mem_loc copyList3 _ _ fun b hb => ?_
  have hba := copyList3_bounds_chk a ha
  have hbb := copyList3_bounds_chk b hb
  have hbd : ∀ i : Fin 8, -16 ≤ (a - b) i ∧ (a - b) i < 16 := fun i => by
    have ha1 := hba i; have hb1 := hbb i; simp; omega
  have hiff := list_bounds_mem_iff_key L hL hbd
  by_cases hm : (a - b) ∈ L
  · simp [hm, hiff.mp hm]
  · have hnm : rootKey32 (a - b) ∉ L.map rootKey32 := fun hk => hm (hiff.mpr hk)
    simp [hm, hnm]

private lemma yukawaVertices_fast_eq (L : List (Fin 8 → ℤ))
    (hL : ∀ r ∈ L, ∀ i : Fin 8, -16 ≤ r i ∧ r i < 16) :
    yukawaVertices L = yukawaVerticesFast (L.map rootKey32) := by
  unfold yukawaVertices yukawaVerticesFast
  refine flatMap_congr_mem_loc copyList3 _ _ fun a ha => ?_
  refine filterMap_congr_mem_loc copyList3 _ _ fun b hb => ?_
  have hba := copyList3_bounds_chk a ha
  have hbb := copyList3_bounds_chk b hb
  have hbd : ∀ i : Fin 8, -16 ≤ (a + b) i ∧ (a + b) i < 16 := fun i => by
    have ha1 := hba i; have hb1 := hbb i; simp; omega
  have hiff := list_bounds_mem_iff_key L hL hbd
  by_cases hm : (a + b) ∈ L
  · simp [hm, hiff.mp hm]
  · have hnm : rootKey32 (a + b) ∉ L.map rootKey32 := fun hk => hm (hiff.mpr hk)
    simp [hm, hnm]

private def threeBL_val (r : Fin 8 → ℤ) : ℤ :=
  pair8 Z5AnarchyDW45EscapeAndBlochHorizonNoGo.threeBL r

private lemma bl_species_roots_chk :
    (∀ r ∈ copyList3,
      (KKProtonStabilitySpin8PeriodicityAndBianchi.isQ r = true →
        (EdgeAxes.c1 r ≠ 0 ∨ EdgeAxes.c2 r ≠ 0) ∧ threeBL_val r = 1) ∧
      ((KKProtonStabilitySpin8PeriodicityAndBianchi.isUc r = true ∨
          KKProtonStabilitySpin8PeriodicityAndBianchi.isDc r = true) →
        (EdgeAxes.c1 r ≠ 0 ∨ EdgeAxes.c2 r ≠ 0) ∧ threeBL_val r = -1) ∧
      (KKProtonStabilitySpin8PeriodicityAndBianchi.isL r = true →
        EdgeAxes.c1 r = 0 ∧ EdgeAxes.c2 r = 0 ∧ threeBL_val r = -3) ∧
      ((KKProtonStabilitySpin8PeriodicityAndBianchi.isEc r = true ∨
          KKProtonStabilitySpin8PeriodicityAndBianchi.isNuc r = true) →
        EdgeAxes.c1 r = 0 ∧ EdgeAxes.c2 r = 0 ∧ threeBL_val r = 3)) ∧
    (∀ r ∈ smGauge8, threeBL_val r = 0) ∧
    (∀ r ∈ HiggsAndPhoton.higgs24, EdgeAxes.c1 r = 0 ∧ EdgeAxes.c2 r = 0 ∧ threeBL_val r = 0) ∧
    (∀ r ∈ d5Leptoquark12, threeBL_val r = 2 ∨ threeBL_val r = -2) ∧
    (∀ r ∈ coltrip36, threeBL_val r = 2 ∨ threeBL_val r = -2) ∧
    (∀ r ∈ d5Leptoquark12,
      (z6Grade r = 0 ∧ NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.wZ7Grade r = 1) ∨
      (z6Grade r = 0 ∧ NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.wZ7Grade r = 6)) := by
  decide +kernel

private def threeBInt (r : Fin 8 → ℤ) : ℤ :=
  if EdgeAxes.c1 r ≠ 0 ∨ EdgeAxes.c2 r ≠ 0 then
    pair8 Z5AnarchyDW45EscapeAndBlochHorizonNoGo.threeBL r
  else 0

private def threeLInt (r : Fin 8 → ℤ) : ℤ :=
  if EdgeAxes.c1 r = 0 ∧ EdgeAxes.c2 r = 0 then
    -(pair8 Z5AnarchyDW45EscapeAndBlochHorizonNoGo.threeBL r)
  else 0

private lemma baryonNum_eq_threeBInt (r : Fin 8 → ℤ) :
    baryonNum r = (threeBInt r : ℚ) / 3 := by
  unfold baryonNum threeBInt
  split_ifs <;> simp

private lemma leptonNum_eq_threeLInt (r : Fin 8 → ℤ) :
    leptonNum r = (threeLInt r : ℚ) / 3 := by
  unfold leptonNum threeLInt
  split_ifs
  · push_cast; ring
  · simp

private lemma vertices_bl_counts_chk :
    (gaugeTransitionsFast smGauge8Keys).length = 96 ∧
    ((gaugeTransitionsFast smGauge8Keys).all fun t =>
      decide (threeBInt t.1 - threeBInt t.2.1 = 0 ∧ threeLInt t.1 - threeLInt t.2.1 = 0)) = true ∧
    (yukawaVerticesFast higgs24Keys).length = 192 ∧
    ((yukawaVerticesFast higgs24Keys).all fun t =>
      decide (threeBInt t.1 + threeBInt t.2.1 = 0 ∧ threeLInt t.1 + threeLInt t.2.1 = 0)) = true ∧
    (gaugeTransitionsFast d5Leptoquark12Keys).length = 144 ∧
    ((gaugeTransitionsFast d5Leptoquark12Keys).all fun t =>
      decide (threeBInt t.1 - threeBInt t.2.1 ≠ 0)) = true ∧
    ((gaugeTransitionsFast d5Leptoquark12Keys).filter fun t =>
      decide ((threeBInt t.1 - threeBInt t.2.1 = 2 ∨ threeBInt t.1 - threeBInt t.2.1 = -2) ∧
        threeLInt t.1 - threeLInt t.2.1 = 0)).length = 72 ∧
    ((gaugeTransitionsFast d5Leptoquark12Keys).filter fun t =>
      decide ((threeBInt t.1 - threeBInt t.2.1 = 1 ∨ threeBInt t.1 - threeBInt t.2.1 = -1) ∧
        (threeLInt t.1 - threeLInt t.2.1 = 3 ∨ threeLInt t.1 - threeLInt t.2.1 = -3))).length = 72 ∧
    (yukawaVerticesFast coltrip36Keys).length = 288 ∧
    ((yukawaVerticesFast coltrip36Keys).all fun t =>
      decide (threeBInt t.1 + threeBInt t.2.1 ≠ 0)) = true ∧
    ((yukawaVerticesFast coltrip36Keys).filter fun t =>
      decide ((threeBInt t.1 + threeBInt t.2.1 = 2 ∨ threeBInt t.1 + threeBInt t.2.1 = -2) ∧
        threeLInt t.1 + threeLInt t.2.1 = 0)).length = 144 ∧
    ((yukawaVerticesFast coltrip36Keys).filter fun t =>
      decide ((threeBInt t.1 + threeBInt t.2.1 = 1 ∨ threeBInt t.1 + threeBInt t.2.1 = -1) ∧
        (threeLInt t.1 + threeLInt t.2.1 = 3 ∨ threeLInt t.1 + threeLInt t.2.1 = -3))).length = 144 := by
  decide +kernel

private lemma filter_congr_mem_loc {α : Type*} (L : List α) (p q : α → Bool)
    (hpq : ∀ x ∈ L, p x = q x) : L.filter p = L.filter q := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, hpq x (by simp), ih fun y hy => hpq y (by simp [hy])]

private lemma baryon_sub_lepton_eq_qBL (r : Fin 8 → ℤ) :
    baryonNum r - leptonNum r = (pair8 Z5AnarchyDW45EscapeAndBlochHorizonNoGo.threeBL r : ℚ) / 3 ∧
    baryonNum r - leptonNum r = qBL r := by
  have hsub : baryonNum r - leptonNum r =
      (pair8 Z5AnarchyDW45EscapeAndBlochHorizonNoGo.threeBL r : ℚ) / 3 := by
    unfold baryonNum leptonNum
    split_ifs <;> first | (exfalso; tauto) | ring
  have hqbl : (pair8 Z5AnarchyDW45EscapeAndBlochHorizonNoGo.threeBL r : ℚ) / 3 = qBL r := by
    have hdual := (EdgeAxes.dual_forms_eq r).2.2.2.2.2
    have hthree : Z5AnarchyDW45EscapeAndBlochHorizonNoGo.threeBL = EdgeAxes.wHML_3 := rfl
    rw [hthree, WebMotion.pair8_symm, hdual]
    unfold qBL
    exact (pairQ_charges_eq r).2.2.1.symm
  exact ⟨hsub, hsub.trans hqbl⟩

private lemma copyList3_bl_props :
    ∀ r ∈ copyList3,
      (KKProtonStabilitySpin8PeriodicityAndBianchi.isQ r = true →
        baryonNum r = 1 / 3 ∧ leptonNum r = 0) ∧
      ((KKProtonStabilitySpin8PeriodicityAndBianchi.isUc r = true ∨
          KKProtonStabilitySpin8PeriodicityAndBianchi.isDc r = true) →
        baryonNum r = -1 / 3 ∧ leptonNum r = 0) ∧
      (KKProtonStabilitySpin8PeriodicityAndBianchi.isL r = true →
        baryonNum r = 0 ∧ leptonNum r = 1) ∧
      ((KKProtonStabilitySpin8PeriodicityAndBianchi.isEc r = true ∨
          KKProtonStabilitySpin8PeriodicityAndBianchi.isNuc r = true) →
        baryonNum r = 0 ∧ leptonNum r = -1) := by
  have hcopy_bl := bl_species_roots_chk.1
  intro r hr
  rcases hcopy_bl r hr with ⟨hQ, hUD, hL, hEN⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases hQ h with ⟨hc, (h3 : pair8 Z5AnarchyDW45EscapeAndBlochHorizonNoGo.threeBL r = 1)⟩
    have hn : ¬(EdgeAxes.c1 r = 0 ∧ EdgeAxes.c2 r = 0) :=
      fun ⟨h1, h2⟩ => hc.elim (fun ha => ha h1) (fun hb => hb h2)
    rw [baryonNum_eq_threeBInt, leptonNum_eq_threeLInt]
    unfold threeBInt threeLInt
    simp only [hc, hn, ↓reduceIte, h3]
    norm_num
  · rcases hUD h with ⟨hc, (h3 : pair8 Z5AnarchyDW45EscapeAndBlochHorizonNoGo.threeBL r = -1)⟩
    have hn : ¬(EdgeAxes.c1 r = 0 ∧ EdgeAxes.c2 r = 0) :=
      fun ⟨h1, h2⟩ => hc.elim (fun ha => ha h1) (fun hb => hb h2)
    rw [baryonNum_eq_threeBInt, leptonNum_eq_threeLInt]
    unfold threeBInt threeLInt
    simp only [hc, hn, ↓reduceIte, h3]
    norm_num
  · rcases hL h with ⟨h1, h2, (h3 : pair8 Z5AnarchyDW45EscapeAndBlochHorizonNoGo.threeBL r = -3)⟩
    rw [baryonNum_eq_threeBInt, leptonNum_eq_threeLInt]
    unfold threeBInt threeLInt
    simp [h1, h2, h3]
  · rcases hEN h with ⟨h1, h2, (h3 : pair8 Z5AnarchyDW45EscapeAndBlochHorizonNoGo.threeBL r = 3)⟩
    rw [baryonNum_eq_threeBInt, leptonNum_eq_threeLInt]
    unfold threeBInt threeLInt
    simp [h1, h2, h3]

private lemma smGauge8_bl_props :
    ∀ r ∈ smGauge8, baryonNum r = 0 ∧ leptonNum r = 0 ∧ qBL r = 0 := by
  intro r hr
  have h3 : pair8 Z5AnarchyDW45EscapeAndBlochHorizonNoGo.threeBL r = 0 :=
    bl_species_roots_chk.2.1 r hr
  have hb : baryonNum r = 0 := by
    unfold baryonNum; rw [h3]; split_ifs <;> simp
  have hl : leptonNum r = 0 := by
    unfold leptonNum; rw [h3]; split_ifs <;> simp
  exact ⟨hb, hl, by rw [← (baryon_sub_lepton_eq_qBL r).2, hb, hl, sub_zero]⟩

private lemma higgs24_bl_props :
    ∀ r ∈ HiggsAndPhoton.higgs24, baryonNum r = 0 ∧ leptonNum r = 0 ∧ qBL r = 0 := by
  intro r hr
  have h3 : pair8 Z5AnarchyDW45EscapeAndBlochHorizonNoGo.threeBL r = 0 :=
    (bl_species_roots_chk.2.2.1 r hr).2.2
  have hb : baryonNum r = 0 := by
    unfold baryonNum; rw [h3]; split_ifs <;> simp
  have hl : leptonNum r = 0 := by
    unfold leptonNum; rw [h3]; split_ifs <;> simp
  exact ⟨hb, hl, by rw [← (baryon_sub_lepton_eq_qBL r).2, hb, hl, sub_zero]⟩

private lemma smGauge8_transitions_props :
    (gaugeTransitions smGauge8).length = 96 ∧
    ∀ t ∈ gaugeTransitions smGauge8,
      baryonNum t.1 - baryonNum t.2.1 = 0 ∧ leptonNum t.1 - leptonNum t.2.1 = 0 := by
  have hgt_sm : gaugeTransitions smGauge8 = gaugeTransitionsFast smGauge8Keys :=
    gaugeTransitions_fast_eq smGauge8 target_bounds_chk.1
  have hsm_len := vertices_bl_counts_chk.1
  have hsm_all := vertices_bl_counts_chk.2.1
  refine ⟨by rw [hgt_sm, hsm_len], fun t ht => ?_⟩
  rw [hgt_sm] at ht
  have hd := of_decide_eq_true ((List.all_eq_true.mp hsm_all) t ht)
  rw [baryonNum_eq_threeBInt, baryonNum_eq_threeBInt, leptonNum_eq_threeLInt, leptonNum_eq_threeLInt,
    ← sub_div, ← sub_div, ← Int.cast_sub, ← Int.cast_sub, hd.1, hd.2]
  norm_num

private lemma higgs24_yukawa_props :
    (yukawaVertices HiggsAndPhoton.higgs24).length = 192 ∧
    ∀ t ∈ yukawaVertices HiggsAndPhoton.higgs24,
      baryonNum t.1 + baryonNum t.2.1 = 0 ∧ leptonNum t.1 + leptonNum t.2.1 = 0 := by
  have hyk_h24 : yukawaVertices HiggsAndPhoton.higgs24 = yukawaVerticesFast higgs24Keys :=
    yukawaVertices_fast_eq HiggsAndPhoton.higgs24 target_bounds_chk.2.2.1
  have hh_len := vertices_bl_counts_chk.2.2.1
  have hh_all := vertices_bl_counts_chk.2.2.2.1
  refine ⟨by rw [hyk_h24, hh_len], fun t ht => ?_⟩
  rw [hyk_h24] at ht
  have hd := of_decide_eq_true ((List.all_eq_true.mp hh_all) t ht)
  rw [baryonNum_eq_threeBInt, baryonNum_eq_threeBInt, leptonNum_eq_threeLInt, leptonNum_eq_threeLInt,
    ← add_div, ← add_div, ← Int.cast_add, ← Int.cast_add, hd.1, hd.2]
  norm_num

private lemma qdiv3_23_iff (db dl : ℤ) :
    decide (|(db : ℚ) / 3| = 2 / 3 ∧ (dl : ℚ) / 3 = 0) =
      decide ((db = 2 ∨ db = -2) ∧ dl = 0) := by
  refine decide_eq_decide.mpr ⟨fun ⟨hB, hL⟩ => ?_, fun ⟨hB, hL⟩ => ?_⟩
  · have hL0 : dl = 0 := by exact_mod_cast (show (dl : ℚ) = 0 by linarith)
    have hB2 : |(db : ℚ)| = 2 := by
      rw [abs_div, show |(3 : ℚ)| = 3 by norm_num] at hB
      linarith
    rcases abs_eq (by norm_num : (0 : ℚ) ≤ 2) |>.mp hB2 with hp | hn
    · exact ⟨Or.inl (by exact_mod_cast hp), hL0⟩
    · exact ⟨Or.inr (by exact_mod_cast hn), hL0⟩
  · rcases hB with rfl | rfl <;> rw [hL] <;> constructor <;> norm_num

private lemma qdiv3_13_iff (db dl : ℤ) :
    decide (|(db : ℚ) / 3| = 1 / 3 ∧ |(dl : ℚ) / 3| = 1) =
      decide ((db = 1 ∨ db = -1) ∧ (dl = 3 ∨ dl = -3)) := by
  refine decide_eq_decide.mpr ⟨fun ⟨hB, hL⟩ => ?_, fun ⟨hB, hL⟩ => ?_⟩
  · have hB1 : |(db : ℚ)| = 1 := by
      rw [abs_div, show |(3 : ℚ)| = 3 by norm_num] at hB
      linarith
    have hL3 : |(dl : ℚ)| = 3 := by
      rw [abs_div, show |(3 : ℚ)| = 3 by norm_num] at hL
      linarith
    constructor
    · rcases abs_eq (by norm_num : (0 : ℚ) ≤ 1) |>.mp hB1 with hp | hn
      · left; exact_mod_cast hp
      · right; exact_mod_cast hn
    · rcases abs_eq (by norm_num : (0 : ℚ) ≤ 3) |>.mp hL3 with hp | hn
      · left; exact_mod_cast hp
      · right; exact_mod_cast hn
  · rcases hB with rfl | rfl <;> rcases hL with rfl | rfl <;> constructor <;> norm_num

private lemma d5Leptoquark12_transitions_props :
    (gaugeTransitions d5Leptoquark12).length = 144 ∧
    (∀ t ∈ gaugeTransitions d5Leptoquark12, baryonNum t.1 - baryonNum t.2.1 ≠ 0) ∧
    ((gaugeTransitions d5Leptoquark12).filter fun t =>
      decide (|baryonNum t.1 - baryonNum t.2.1| = 2 / 3 ∧
        leptonNum t.1 - leptonNum t.2.1 = 0)).length = 72 ∧
    ((gaugeTransitions d5Leptoquark12).filter fun t =>
      decide (|baryonNum t.1 - baryonNum t.2.1| = 1 / 3 ∧
        |leptonNum t.1 - leptonNum t.2.1| = 1)).length = 72 := by
  have hgt_lq : gaugeTransitions d5Leptoquark12 = gaugeTransitionsFast d5Leptoquark12Keys :=
    gaugeTransitions_fast_eq d5Leptoquark12 target_bounds_chk.2.1
  rcases vertices_bl_counts_chk.2.2.2.2 with ⟨hlq_len, hlq_all, hlq_72a, hlq_72b, _⟩
  refine ⟨by rw [hgt_lq, hlq_len], fun t ht => ?_, ?_, ?_⟩
  · rw [hgt_lq] at ht
    have hd := of_decide_eq_true ((List.all_eq_true.mp hlq_all) t ht)
    rw [baryonNum_eq_threeBInt, baryonNum_eq_threeBInt, ← sub_div, ← Int.cast_sub]
    intro h0
    apply hd
    have hm : ((threeBInt t.1 - threeBInt t.2.1 : ℤ) : ℚ) = 0 := by linarith
    exact_mod_cast hm
  · rw [hgt_lq, ← hlq_72a]
    refine congrArg List.length
      (filter_congr_mem_loc (gaugeTransitionsFast d5Leptoquark12Keys) _ _ fun t _ => ?_)
    rw [baryonNum_eq_threeBInt, baryonNum_eq_threeBInt, leptonNum_eq_threeLInt,
      leptonNum_eq_threeLInt, ← sub_div, ← sub_div, ← Int.cast_sub, ← Int.cast_sub]
    exact qdiv3_23_iff (threeBInt t.1 - threeBInt t.2.1) (threeLInt t.1 - threeLInt t.2.1)
  · rw [hgt_lq, ← hlq_72b]
    refine congrArg List.length
      (filter_congr_mem_loc (gaugeTransitionsFast d5Leptoquark12Keys) _ _ fun t _ => ?_)
    rw [baryonNum_eq_threeBInt, baryonNum_eq_threeBInt, leptonNum_eq_threeLInt,
      leptonNum_eq_threeLInt, ← sub_div, ← sub_div, ← Int.cast_sub, ← Int.cast_sub]
    exact qdiv3_13_iff (threeBInt t.1 - threeBInt t.2.1) (threeLInt t.1 - threeLInt t.2.1)

private lemma coltrip36_yukawa_props :
    (yukawaVertices coltrip36).length = 288 ∧
    (∀ t ∈ yukawaVertices coltrip36, baryonNum t.1 + baryonNum t.2.1 ≠ 0) ∧
    ((yukawaVertices coltrip36).filter fun t =>
      decide (|baryonNum t.1 + baryonNum t.2.1| = 2 / 3 ∧
        leptonNum t.1 + leptonNum t.2.1 = 0)).length = 144 ∧
    ((yukawaVertices coltrip36).filter fun t =>
      decide (|baryonNum t.1 + baryonNum t.2.1| = 1 / 3 ∧
        |leptonNum t.1 + leptonNum t.2.1| = 1)).length = 144 := by
  have hyk_ct : yukawaVertices coltrip36 = yukawaVerticesFast coltrip36Keys :=
    yukawaVertices_fast_eq coltrip36 target_bounds_chk.2.2.2
  rcases vertices_bl_counts_chk.2.2.2.2.2.2.2.2 with ⟨hct_len, hct_all, hct_144a, hct_144b⟩
  refine ⟨by rw [hyk_ct, hct_len], fun t ht => ?_, ?_, ?_⟩
  · rw [hyk_ct] at ht
    have hd := of_decide_eq_true ((List.all_eq_true.mp hct_all) t ht)
    rw [baryonNum_eq_threeBInt, baryonNum_eq_threeBInt, ← add_div, ← Int.cast_add]
    intro h0
    apply hd
    have hm : ((threeBInt t.1 + threeBInt t.2.1 : ℤ) : ℚ) = 0 := by linarith
    exact_mod_cast hm
  · rw [hyk_ct, ← hct_144a]
    refine congrArg List.length
      (filter_congr_mem_loc (yukawaVerticesFast coltrip36Keys) _ _ fun t _ => ?_)
    rw [baryonNum_eq_threeBInt, baryonNum_eq_threeBInt, leptonNum_eq_threeLInt,
      leptonNum_eq_threeLInt, ← add_div, ← add_div, ← Int.cast_add, ← Int.cast_add]
    exact qdiv3_23_iff (threeBInt t.1 + threeBInt t.2.1) (threeLInt t.1 + threeLInt t.2.1)
  · rw [hyk_ct, ← hct_144b]
    refine congrArg List.length
      (filter_congr_mem_loc (yukawaVerticesFast coltrip36Keys) _ _ fun t _ => ?_)
    rw [baryonNum_eq_threeBInt, baryonNum_eq_threeBInt, leptonNum_eq_threeLInt,
      leptonNum_eq_threeLInt, ← add_div, ← add_div, ← Int.cast_add, ← Int.cast_add]
    exact qdiv3_13_iff (threeBInt t.1 + threeBInt t.2.1) (threeLInt t.1 + threeLInt t.2.1)

private lemma dim6_lifetime_props (M_X alpha_GUT m_p c : ℝ)
    (hMX : 0 < M_X) (hA : 0 < alpha_GUT) (hm : 0 < m_p) :
    0 < tau_p_dim6 M_X alpha_GUT m_p ∧
    (1 < c → tau_p_dim6 M_X alpha_GUT m_p < tau_p_dim6 (c * M_X) alpha_GUT m_p) ∧
    tau_p_dim6 (c * M_X) alpha_GUT m_p = c ^ 4 * tau_p_dim6 M_X alpha_GUT m_p ∧
    tau_p_dim6 (2 * M_X) alpha_GUT m_p = 16 * tau_p_dim6 M_X alpha_GUT m_p := by
  refine ⟨by unfold tau_p_dim6; positivity, ?_, ?_, ?_⟩
  · intro hc1
    unfold tau_p_dim6
    have hden : 0 < alpha_GUT ^ 2 * m_p ^ 5 := by positivity
    refine div_lt_div_of_pos_right ?_ hden
    have hcM : M_X < c * M_X := (lt_mul_iff_one_lt_left hMX).mpr hc1
    exact pow_lt_pow_left₀ hcM hMX.le (by decide)
  · unfold tau_p_dim6; ring
  · unfold tau_p_dim6; ring

/-- **Headline Theorem 2 (`ProtonStability_E8BaryonLeptonVertices_Z6Z7AllOrders_And_Dim6Scaling_CRY460`, `CRY-460`, `shape, not a result`):**
Proves exact baryon/lepton vertex conservation vs violation across `E_8` and wires directly to
`Z_6 x Z_7` (`W9_Z7`) missing-partner KK stability, `Z_6 x Z_6` `P_F` RPV protection, `DW45`
`V_YM = 0` escape, and quartic `dim-6` lifetime scaling:
1. Exact `(B, L)` assignment on `E_8` (`baryonNum - leptonNum = qBL`), verifying SM `(B, L)` on
   all `48` `copyList3` matter roots and `(B, L) = (0, 0)` on `smGauge8` (`8`) and `higgs24` (`24`).
2. Complete vertex census across `copyList3 x copyList3` (`(Delta B, Delta L)` measured across `copyList3`
   fermion transitions/bilinears while `B - L = qBL` is the additive `E_8` root charge):
   - `96/96` `smGauge8` gauge transitions and `192/192` `higgs24` Yukawa couplings preserve
     `(Delta B, Delta L) = (0, 0)`.
   - `144/144` `d5Leptoquark12` gauge transitions violate `B` (`72` with `|Delta B| = 2/3, Delta L = 0`;
     `72` with `|Delta B| = 1/3, |Delta L| = 1`).
   - `288/288` ordered `coltrip36` Yukawa couplings violate `B` (`144` with `|B_a + B_b| = 2/3, L_a + L_b = 0`;
     `144` with `|B_a + B_b| = 1/3, |L_a + L_b| = 1`), alongside `180` directed triples
     (`72 + 18 + 36 + 36 + 18`).
3. Wires directly to `Z6xZ7_nondegenerate_dt_winner_and_kk_proton_stability` (`12/12` `d5Leptoquark12`
   and `20/20` `d5Slab5_20` projected out of `(0, 0)` with explicit `(0, 1)/(0, 6)` `W9_Z7` grades;
   `18/18` KK Dirac pairs; all-orders `<phiA2>` `z6Grade = 4 != 0` on `162/162` `dim-5` and `P_F = -1`
   on `84/84` `dim-4` RPV), `Z6xZ6_KK_ProtonStability_And_ThetaProtection`, and
   `DW45Escape_VYMZero_And_SteinbergWE8Centralizer` (`V_YM = 0`, `1 H_u + 1 H_d`).
4. Exact `dim-6` proton-decay lifetime scaling `tau_p_dim6 (c * M_X) = c^4 * tau_p_dim6 M_X` (`16x`
   under `M_X -> 2 M_X`). -/
theorem ProtonStability_E8BaryonLeptonVertices_Z6Z7AllOrders_And_Dim6Scaling_CRY460 :
    ((∀ r : Fin 8 → ℤ,
        baryonNum r - leptonNum r = (pair8 Z5AnarchyDW45EscapeAndBlochHorizonNoGo.threeBL r : ℚ) / 3 ∧
        baryonNum r - leptonNum r = qBL r) ∧
      (∀ r ∈ copyList3,
        (KKProtonStabilitySpin8PeriodicityAndBianchi.isQ r = true → baryonNum r = 1 / 3 ∧ leptonNum r = 0) ∧
        ((KKProtonStabilitySpin8PeriodicityAndBianchi.isUc r = true ∨
            KKProtonStabilitySpin8PeriodicityAndBianchi.isDc r = true) →
          baryonNum r = -1 / 3 ∧ leptonNum r = 0) ∧
        (KKProtonStabilitySpin8PeriodicityAndBianchi.isL r = true → baryonNum r = 0 ∧ leptonNum r = 1) ∧
        ((KKProtonStabilitySpin8PeriodicityAndBianchi.isEc r = true ∨
            KKProtonStabilitySpin8PeriodicityAndBianchi.isNuc r = true) →
          baryonNum r = 0 ∧ leptonNum r = -1)) ∧
      (∀ r ∈ smGauge8, baryonNum r = 0 ∧ leptonNum r = 0 ∧ qBL r = 0) ∧
      (∀ r ∈ HiggsAndPhoton.higgs24, baryonNum r = 0 ∧ leptonNum r = 0 ∧ qBL r = 0)) ∧
    (((gaugeTransitions smGauge8).length = 96 ∧
        ∀ t ∈ gaugeTransitions smGauge8, baryonNum t.1 - baryonNum t.2.1 = 0 ∧
          leptonNum t.1 - leptonNum t.2.1 = 0) ∧
      ((yukawaVertices HiggsAndPhoton.higgs24).length = 192 ∧
        ∀ t ∈ yukawaVertices HiggsAndPhoton.higgs24, baryonNum t.1 + baryonNum t.2.1 = 0 ∧
          leptonNum t.1 + leptonNum t.2.1 = 0) ∧
      ((gaugeTransitions d5Leptoquark12).length = 144 ∧
        (∀ t ∈ gaugeTransitions d5Leptoquark12, baryonNum t.1 - baryonNum t.2.1 ≠ 0) ∧
        ((gaugeTransitions d5Leptoquark12).filter fun t =>
          decide (|baryonNum t.1 - baryonNum t.2.1| = 2 / 3 ∧
            leptonNum t.1 - leptonNum t.2.1 = 0)).length = 72 ∧
        ((gaugeTransitions d5Leptoquark12).filter fun t =>
          decide (|baryonNum t.1 - baryonNum t.2.1| = 1 / 3 ∧
            |leptonNum t.1 - leptonNum t.2.1| = 1)).length = 72) ∧
      ((yukawaVertices coltrip36).length = 288 ∧
        (∀ t ∈ yukawaVertices coltrip36, baryonNum t.1 + baryonNum t.2.1 ≠ 0) ∧
        ((yukawaVertices coltrip36).filter fun t =>
          decide (|baryonNum t.1 + baryonNum t.2.1| = 2 / 3 ∧
            leptonNum t.1 + leptonNum t.2.1 = 0)).length = 144 ∧
        ((yukawaVertices coltrip36).filter fun t =>
          decide (|baryonNum t.1 + baryonNum t.2.1| = 1 / 3 ∧
            |leptonNum t.1 + leptonNum t.2.1| = 1)).length = 144) ∧
      (KKProtonStabilitySpin8PeriodicityAndBianchi.qqTriples72.length +
        KKProtonStabilitySpin8PeriodicityAndBianchi.euTriples18.length +
        KKProtonStabilitySpin8PeriodicityAndBianchi.qlTriples36.length +
        KKProtonStabilitySpin8PeriodicityAndBianchi.udTriples36.length +
        KKProtonStabilitySpin8PeriodicityAndBianchi.dnuTriples18.length = 180)) ∧
    ((∀ r ∈ d5Leptoquark12,
        (z6Grade r = 0 ∧ NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.wZ7Grade r = 1) ∨
        (z6Grade r = 0 ∧ NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.wZ7Grade r = 6)) ∧
      (∀ r ∈ d5Leptoquark12, r ∉ NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.z6x7Sector 0 0) ∧
      (∀ r ∈ d5Slab5_20, r ∉ NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.z6x7Sector 0 0) ∧
      (NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.kkPairs00
        (NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.T_m2 ++
          NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.T_p2)
        (NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Tbar_m2 ++
          NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Tbar_p2)).length = 18 ∧
      (NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.kkPairs00
        NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.T_m2
        NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Tbar_m2).length = 0 ∧
      (∀ r1 ∈ copyList3, ∀ r2 ∈ copyList3, ∀ r3 ∈ copyList3, ∀ r4 ∈ copyList3, ∀ p : ℤ,
        z6Grade (r1 + r2 + r3 + r4 + p • NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.phiA2) ≠ 0) ∧
      (∀ r1 ∈ copyList3, ∀ r2 ∈ copyList3, ∀ r3 ∈ copyList3, ∀ p : ℤ,
        (r1 + r2 + r3 + p • NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.phiA2) 5 % 2 = 1) ∧
      (∀ r1 ∈ copyList3,
        ∀ h ∈ (NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.z6x7Sector 4 0).filter
          (fun r => decide (r ∈ higgs24_TG ∧ EdgeAxes.sixY r = 3)), ∀ p : ℤ,
          (r1 + h + p • NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.phiA2) 5 % 2 = 1) ∧
      (∀ a ∈ copyList3, ∀ b ∈ copyList3, ∀ c ∈ copyList3, ∀ p q r s : ℤ,
        (a + b + c + p • KKProtonStabilitySpin8PeriodicityAndBianchi.theta8 +
          q • (-KKProtonStabilitySpin8PeriodicityAndBianchi.theta8) +
          r • huDT + s • hdDT) 5 % 2 ≠ 0) ∧
      (∀ g : ℝ, HiggsAndPhoton.V_YM_planes g
        [HiggsAndPhoton.e8Add Z5AnarchyDW45EscapeAndBlochHorizonNoGo.H_BL_elem
            Z5AnarchyDW45EscapeAndBlochHorizonNoGo.H_A3_elem,
          Z5AnarchyDW45EscapeAndBlochHorizonNoGo.X_nuc4_plus_elem] = 0) ∧
      (∀ r ∈ d5Leptoquark12, ¬ HiggsAndPhoton.E8Eq (HiggsAndPhoton.e8Bracket Z5AnarchyDW45EscapeAndBlochHorizonNoGo.Phi_Dflat
        (Z5AnarchyDW45EscapeAndBlochHorizonNoGo.E_root r)) HiggsAndPhoton.e8Zero) ∧
      (∀ r ∈ coltrip36, ¬ HiggsAndPhoton.E8Eq (HiggsAndPhoton.e8Bracket Z5AnarchyDW45EscapeAndBlochHorizonNoGo.Phi_Dflat
        (Z5AnarchyDW45EscapeAndBlochHorizonNoGo.E_root r)) HiggsAndPhoton.e8Zero) ∧
      Z5AnarchyDW45EscapeAndBlochHorizonNoGo.higgsDflat4.length = 4) ∧
    (∀ M_X alpha_GUT m_p c : ℝ, 0 < M_X → 0 < alpha_GUT → 0 < m_p →
      0 < tau_p_dim6 M_X alpha_GUT m_p ∧
      (1 < c → tau_p_dim6 M_X alpha_GUT m_p < tau_p_dim6 (c * M_X) alpha_GUT m_p) ∧
      tau_p_dim6 (c * M_X) alpha_GUT m_p = c ^ 4 * tau_p_dim6 M_X alpha_GUT m_p ∧
      tau_p_dim6 (2 * M_X) alpha_GUT m_p = 16 * tau_p_dim6 M_X alpha_GUT m_p) := by
  have hlq_z7 := bl_species_roots_chk.2.2.2.2.2
  obtain ⟨_, ⟨_, _, hnot_lq, hnot_sl, _⟩, _,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, hkk18_z7, _, _, hkk0_z7, _, _, _,
      ⟨_, hdim5_z7⟩, ⟨_, hdim4_tri_z7, hdim4_lh_z7⟩⟩⟩ :=
    NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Z6xZ7_nondegenerate_dt_winner_and_kk_proton_stability
  obtain ⟨_, _, ⟨_, hqq_len, heu_len, hql_len, hud_len, hdnu_len, _⟩,
    ⟨_, _, _, _, _, _, hrpv_kk, _⟩⟩ :=
    KKProtonStabilitySpin8PeriodicityAndBianchi.Z6xZ6_KK_ProtonStability_And_ThetaProtection
  obtain ⟨_, _, ⟨_, hvym_df, _, hdf_lq_br, hdf_ct_br, _, _, _, _, _, h4len_dw, _⟩, _⟩ :=
    Z5AnarchyDW45EscapeAndBlochHorizonNoGo.DW45Escape_VYMZero_And_SteinbergWE8Centralizer
  have htri_sum :
      KKProtonStabilitySpin8PeriodicityAndBianchi.qqTriples72.length +
      KKProtonStabilitySpin8PeriodicityAndBianchi.euTriples18.length +
      KKProtonStabilitySpin8PeriodicityAndBianchi.qlTriples36.length +
      KKProtonStabilitySpin8PeriodicityAndBianchi.udTriples36.length +
      KKProtonStabilitySpin8PeriodicityAndBianchi.dnuTriples18.length = 180 := by
    rw [hqq_len, heu_len, hql_len, hud_len, hdnu_len]
  exact ⟨⟨baryon_sub_lepton_eq_qBL, copyList3_bl_props, smGauge8_bl_props, higgs24_bl_props⟩,
    ⟨smGauge8_transitions_props, higgs24_yukawa_props,
      d5Leptoquark12_transitions_props, coltrip36_yukawa_props, htri_sum⟩,
    ⟨hlq_z7, hnot_lq, hnot_sl, hkk18_z7, hkk0_z7,
      fun r1 h1 r2 h2 r3 h3 r4 h4 p => (hdim5_z7 r1 h1 r2 h2 r3 h3 r4 h4 p).2,
      hdim4_tri_z7, hdim4_lh_z7,
      fun a ha b hb c hc p q r s => (hrpv_kk a ha b hb c hc p q r s).1,
      hvym_df, hdf_lq_br, hdf_ct_br, h4len_dw⟩,
    dim6_lifetime_props⟩


/-! ## §3 `CRY-138`: Sakharov's Three Necessary Conditions, `6 x 6` Sphaleron `28/79`, & `E_{10}` Leptogenesis -/

/-- Exact integrating factor `I(z) = exp(int_{z0}^z W(s) ds)` for the washout Boltzmann ODE. -/
noncomputable def boltzmannIntFactor (W : ℝ → ℝ) (z0 z : ℝ) : ℝ :=
  Real.exp (∫ s in z0..z, W s)

/-- `6 x 6` chemical-equilibrium system for `N_g` fermion generations and `N_H` complex Higgs doublets:
`SU(2)_L` sphaleron (`3 N_g mu_q + N_g mu_l = 0`), Yukawa equilibria (`u, d, e`), and `U(1)_Y` neutrality. -/
def SphaleronEq (Ng NH muq muu mud mul mue muphi : ℚ) : Prop :=
  3 * Ng * muq + Ng * mul = 0 ∧
  muu - muq - muphi = 0 ∧
  mud - muq + muphi = 0 ∧
  mue - mul + muphi = 0 ∧
  Ng * (muq + 2 * muu - mud - mul - mue) + 2 * NH * muphi = 0

/-- Baryon chemical density `B = N_g (2 mu_q + mu_u + mu_d)`. -/
def sphaleronB (Ng muq muu mud : ℚ) : ℚ :=
  Ng * (2 * muq + muu + mud)

/-- Lepton chemical density `L = N_g (2 mu_l + mu_e)`. -/
def sphaleronL (Ng mul mue : ℚ) : ℚ :=
  Ng * (2 * mul + mue)

private lemma boltzmannIntFactor_props (W : ℝ → ℝ) (hW : Continuous W) (z0 : ℝ) :
    (∀ z : ℝ, 0 < boltzmannIntFactor W z0 z) ∧
    boltzmannIntFactor W z0 z0 = 1 ∧
    ∀ z : ℝ, HasDerivAt (boltzmannIntFactor W z0) (W z * boltzmannIntFactor W z0 z) z := by
  refine ⟨fun z => Real.exp_pos _, ?_, fun z => ?_⟩
  · simp [boltzmannIntFactor]
  · have hint : HasDerivAt (fun s => ∫ u in z0..s, W u) (W z) z :=
      (hW.integral_hasStrictDerivAt z0 z).hasDerivAt
    have hexp := hint.exp
    refine hexp.congr_deriv ?_
    unfold boltzmannIntFactor
    ring

private lemma sakharov_boltzmann_necessity
    {z0 z1 deltaL eps_CP : ℝ} (hz : z0 ≤ z1)
    {Y_BL Y_BL' D W Y_N Y_Neq : ℝ → ℝ}
    (hW : Continuous W)
    (hY0 : Y_BL z0 = 0)
    (hYd : ∀ s ∈ Set.Icc z0 z1, HasDerivAt Y_BL (Y_BL' s) s)
    (hODE : ∀ s ∈ Set.Icc z0 z1,
      Y_BL' s + W s * Y_BL s = -deltaL * eps_CP * D s * (Y_N s - Y_Neq s)) :
    ((deltaL = 0 ∨ eps_CP = 0 ∨ (∀ s ∈ Set.Icc z0 z1, Y_N s = Y_Neq s)) →
      ∀ z ∈ Set.Icc z0 z1, Y_BL z = 0) ∧
    ((∀ s ∈ Set.Icc z0 z1, 0 < -deltaL * eps_CP * D s * (Y_N s - Y_Neq s)) →
      ∀ z ∈ Set.Ioc z0 z1, 0 < Y_BL z) := by
  let I := boltzmannIntFactor W z0
  have hI := boltzmannIntFactor_props W hW z0
  have hprod_d : ∀ s ∈ Set.Icc z0 z1,
      HasDerivAt (fun t => I t * Y_BL t)
        (I s * (-deltaL * eps_CP * D s * (Y_N s - Y_Neq s))) s := by
    intro s hs
    have hmul := (hI.2.2 s).fun_mul (hYd s hs)
    refine hmul.congr_deriv ?_
    have hode_s := hODE s hs
    calc W s * I s * Y_BL s + I s * Y_BL' s
        = I s * (Y_BL' s + W s * Y_BL s) := by ring
      _ = I s * (-deltaL * eps_CP * D s * (Y_N s - Y_Neq s)) := by rw [hode_s]
  refine ⟨?_, ?_⟩
  · intro hzero z hzz
    have hsrc0 : ∀ s ∈ Set.Icc z0 z1, -deltaL * eps_CP * D s * (Y_N s - Y_Neq s) = 0 := by
      intro s hs
      rcases hzero with rfl | rfl | hEq
      · ring
      · ring
      · rw [hEq s hs, sub_self, mul_zero]
    have hzd : ∀ s ∈ Set.Icc z0 z1, HasDerivAt (fun t => I t * Y_BL t) 0 s := by
      intro s hs
      have hd := hprod_d s hs
      rwa [hsrc0 s hs, mul_zero] at hd
    have hconst := isConst_on_Icc_of_hasDerivAt_zero hzd hzz
    simp only [hY0, mul_zero] at hconst
    exact (mul_eq_zero.mp hconst).resolve_left (hI.1 z).ne'
  · intro hpos z hzz
    have hcont : ContinuousOn (fun t => I t * Y_BL t) (Set.Icc z0 z1) := fun s hs =>
      (hprod_d s hs).continuousAt.continuousWithinAt
    have hmono : StrictMonoOn (fun t => I t * Y_BL t) (Set.Icc z0 z1) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc z0 z1) hcont
      intro s hs
      rw [interior_Icc] at hs
      have hs_icc : s ∈ Set.Icc z0 z1 := ⟨hs.1.le, hs.2.le⟩
      change 0 < deriv (fun t => I t * Y_BL t) s
      rw [(hprod_d s hs_icc).deriv]
      exact mul_pos (hI.1 s) (hpos s hs_icc)
    have hlt := hmono (Set.left_mem_Icc.mpr hz) ⟨hzz.1.le, hzz.2⟩ hzz.1
    simp only [hY0, mul_zero] at hlt
    exact (mul_pos_iff_of_pos_left (hI.1 z)).mp hlt

private lemma sphaleron_conversion_aux (Ng NH : ℚ) (hNg : 0 < Ng) (hNH : 0 < NH) :
    (∀ muq muu mud mul mue muphi : ℚ,
      SphaleronEq Ng NH muq muu mud mul mue muphi →
      sphaleronB Ng muq muu mud =
        ((8 * Ng + 4 * NH) / (22 * Ng + 13 * NH)) *
          (sphaleronB Ng muq muu mud - sphaleronL Ng mul mue)) ∧
    (∃ muq muu mud mul mue muphi : ℚ,
      SphaleronEq Ng NH muq muu mud mul mue muphi ∧
      sphaleronB Ng muq muu mud - sphaleronL Ng mul mue = 1 ∧
      sphaleronB Ng muq muu mud = (8 * Ng + 4 * NH) / (22 * Ng + 13 * NH) ∧
      sphaleronL Ng mul mue = -(14 * Ng + 9 * NH) / (22 * Ng + 13 * NH)) := by
  have hden1 : (2 * Ng + NH) ≠ 0 := by positivity
  have hden2 : (22 * Ng + 13 * NH) ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · intro muq muu mud mul mue muphi ⟨h1, h2, h3, h4, h5⟩
    have hmul : mul = -3 * muq := by
      apply mul_left_cancel₀ hNg.ne'
      linear_combination h1
    have hmuu : muu = muq + muphi := by linarith
    have hmud : mud = muq - muphi := by linarith
    have hmue : mue = -3 * muq - muphi := by linarith
    have hphi : (2 * Ng + NH) * muphi = -4 * Ng * muq := by
      rw [hmuu, hmud, hmul, hmue] at h5
      linarith
    have hB : sphaleronB Ng muq muu mud = 4 * Ng * muq := by
      unfold sphaleronB; rw [hmuu, hmud]; ring
    have hL : sphaleronL Ng mul mue = -9 * Ng * muq - Ng * muphi := by
      unfold sphaleronL; rw [hmul, hmue]; ring
    have hclear : (2 * Ng + NH) * (22 * Ng + 13 * NH) * sphaleronB Ng muq muu mud =
        (2 * Ng + NH) * (8 * Ng + 4 * NH) * (sphaleronB Ng muq muu mud - sphaleronL Ng mul mue) := by
      rw [hB, hL]
      calc (2 * Ng + NH) * (22 * Ng + 13 * NH) * (4 * Ng * muq)
          = (8 * Ng + 4 * NH) * (13 * Ng * (2 * Ng + NH) * muq + Ng * (-4 * Ng * muq)) := by ring
        _ = (8 * Ng + 4 * NH) * (13 * Ng * (2 * Ng + NH) * muq + Ng * ((2 * Ng + NH) * muphi)) := by
            rw [hphi]
        _ = (2 * Ng + NH) * (8 * Ng + 4 * NH) * (4 * Ng * muq - (-9 * Ng * muq - Ng * muphi)) := by
            ring
    have hmain : (22 * Ng + 13 * NH) * sphaleronB Ng muq muu mud =
        (8 * Ng + 4 * NH) * (sphaleronB Ng muq muu mud - sphaleronL Ng mul mue) := by
      apply mul_left_cancel₀ hden1
      calc (2 * Ng + NH) * ((22 * Ng + 13 * NH) * sphaleronB Ng muq muu mud)
          = (2 * Ng + NH) * (22 * Ng + 13 * NH) * sphaleronB Ng muq muu mud := by ring
        _ = (2 * Ng + NH) * (8 * Ng + 4 * NH) * (sphaleronB Ng muq muu mud - sphaleronL Ng mul mue) := hclear
        _ = (2 * Ng + NH) * ((8 * Ng + 4 * NH) * (sphaleronB Ng muq muu mud - sphaleronL Ng mul mue)) := by ring
    field_simp [hden2]
    linarith
  · let muq := (2 * Ng + NH) / (Ng * (22 * Ng + 13 * NH))
    let muphi := -4 * Ng * muq / (2 * Ng + NH)
    let mul := -3 * muq
    let muu := muq + muphi
    let mud := muq - muphi
    let mue := mul - muphi
    refine ⟨muq, muu, mud, mul, mue, muphi, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · dsimp [mul]; ring
    · dsimp [muu]; ring
    · dsimp [mud]; ring
    · dsimp [mue]; ring
    · dsimp [muu, mud, mul, mue, muphi]
      field_simp [hden1]; ring
    · unfold sphaleronB sphaleronL
      dsimp [muu, mud, mul, mue, muphi, muq]
      field_simp [hNg.ne', hden1, hden2]; ring
    · unfold sphaleronB
      dsimp [muu, mud, muq]
      field_simp [hNg.ne', hden2]; ring
    · unfold sphaleronL
      dsimp [mul, mue, muphi, muq]
      field_simp [hNg.ne', hden1, hden2]; ring

/-- **Headline Theorem 3 (`CPViolationAndBaryogenesis_SakharovNecessity_Sphaleron28Over79_And_E10Leptogenesis_CRY138`, `CRY-138`, `shape, not a result`):**
Proves Sakharov's Three Necessary Conditions, exact `SU(2)_L` sphaleron `B/(B - L)` conversion, and
wires directly to Crystal Nelson-Barr `w_0 * CP` (`theta_QCD = 0` + `J_CP != 0`) and `1+2`-step
`E_{10}`/`Z_{30}` leptogenesis:
1. **Sakharov Necessity Theorem (Boltzmann ODE):** On `[z0, z1]` with `Y_BL(z0) = 0` and
   `Y_BL' + W Y_BL = -deltaL * eps_CP * D * (Y_N - Y_Neq)`, setting ANY ONE of
   (i) `deltaL = 0`, (ii) `eps_CP = 0`, or (iii) `Y_N = Y_Neq` forces `Y_BL(z) = 0` identically,
   whereas strictly positive source (`-deltaL * eps_CP * D * (Y_N - Y_Neq) > 0`, as from
   `deltaL > 0, eps_CP < 0, D > 0, Y_N > Y_Neq`) forces `Y_BL(z) > 0` for all `z > z0`.
2. **Exact `6 x 6` Sphaleron Conversion:** Solves the `6 x 6` SM chemical-equilibrium linear system
   for `(N_g, N_H)`, proving `B = ((8 N_g + 4 N_H) / (22 N_g + 13 N_H)) (B - L)`:
   `28/79` (`(3, 1)` SM), `8/23` (`(3, 2)` `1 H_u + 1 H_d`), and `20/59` (`(3, 4)` `2 H_u + 2 H_d`).
3. **Crystal Nelson-Barr & `1+2`-Step Leptogenesis:** Wires `Z5Z6OrbifoldAndNelsonBarrCP`
   (`1`-step skew `J_CP = 0` no-go vs `w_0 * CP` `theta_QCD = 0` + `J_CP != 0` on `v_d_gauss`,
   `v_d_z5`, `v_d_z30`) and `E11E12ShiftAndDynamicalOrbifoldLeptogenesis` (`1`-step `crvEpsilon = 0`
   no-go vs `1+2`-step `crvEpsilon < 0`, `R6` `O(eps^4)` Davidson-Ibarra scaling, and exclusive
   `thetaDT` `copy2` `nu^c_4` decay). -/
theorem CPViolationAndBaryogenesis_SakharovNecessity_Sphaleron28Over79_And_E10Leptogenesis_CRY138 :
    (∀ {z0 z1 deltaL eps_CP : ℝ}, z0 ≤ z1 →
      ∀ {Y_BL Y_BL' D W Y_N Y_Neq : ℝ → ℝ},
        Continuous W →
        Y_BL z0 = 0 →
        (∀ s ∈ Set.Icc z0 z1, HasDerivAt Y_BL (Y_BL' s) s) →
        (∀ s ∈ Set.Icc z0 z1,
          Y_BL' s + W s * Y_BL s = -deltaL * eps_CP * D s * (Y_N s - Y_Neq s)) →
        (((deltaL = 0 ∨ eps_CP = 0 ∨ (∀ s ∈ Set.Icc z0 z1, Y_N s = Y_Neq s)) →
            ∀ z ∈ Set.Icc z0 z1, Y_BL z = 0) ∧
          ((0 < deltaL ∧ eps_CP < 0 ∧
            (∀ s ∈ Set.Icc z0 z1, 0 < D s ∧ Y_Neq s < Y_N s)) →
            ∀ z ∈ Set.Ioc z0 z1, 0 < Y_BL z))) ∧
    ((∀ Ng NH : ℚ, 0 < Ng → 0 < NH →
        (∀ muq muu mud mul mue muphi : ℚ,
          SphaleronEq Ng NH muq muu mud mul mue muphi →
          sphaleronB Ng muq muu mud =
            ((8 * Ng + 4 * NH) / (22 * Ng + 13 * NH)) *
              (sphaleronB Ng muq muu mud - sphaleronL Ng mul mue)) ∧
        (∃ muq muu mud mul mue muphi : ℚ,
          SphaleronEq Ng NH muq muu mud mul mue muphi ∧
          sphaleronB Ng muq muu mud - sphaleronL Ng mul mue = 1 ∧
          sphaleronB Ng muq muu mud = (8 * Ng + 4 * NH) / (22 * Ng + 13 * NH))) ∧
      ((8 * (3 : ℚ) + 4 * 1) / (22 * 3 + 13 * 1) = 28 / 79 ∧
       (8 * (3 : ℚ) + 4 * 2) / (22 * 3 + 13 * 2) = 8 / 23 ∧
       (8 * (3 : ℚ) + 4 * 4) / (22 * 3 + 13 * 4) = 20 / 59)) ∧
    ((∀ A B : Matrix (Fin 3) (Fin 3) ℂ, Aᵀ = -A → Bᵀ = -B →
        A.det = 0 ∧ B.det = 0 ∧ jarlskogTr A B = 0 ∧ jarlskogJ A B = 0) ∧
      (∀ (c1 c2 : ℝ) (v_u v_d : Fin 3 → ℂ),
        (∀ k : Fin 3, (v_u k).im = 0) → v_d 1 = star (v_d 0) → (v_d 2).im = 0 →
        let Yu := yukawaUpC c1 c2 v_u
        let Yd := yukawaDownC c1 c2 v_d
        (Yu * Yd).det.im = 0 ∧ Yd.det.im = 0) ∧
      (jarlskogJ (yukawaUpC 1 (1 / 2) v_u_witness) (yukawaDownC 1 (1 / 2) v_d_gauss) ≠ 0 ∧
       jarlskogJ (yukawaUpC 1 (1 / 2) v_u_witness) (yukawaDownC 1 (1 / 2) v_d_z5) ≠ 0 ∧
       jarlskogJ (yukawaUpC 1 (1 / 2) v_u_witness) (yukawaDownC 1 (1 / 2) v_d_z30) ≠ 0) ∧
      (∀ (c1 : ℝ) (v : Fin 3 → ℂ), v 1 = star (v 0) → (v 2).im = 0 →
        ∀ (U : Matrix (Fin 3) (Fin 3) ℂ) (s : Fin 3 → ℤ),
          (∀ i : Fin 3, s i = 1 ∨ s i = -1) →
          P_w0_C * U = U.map (starRingEnd ℂ) * Matrix.diagonal (fun i => ((s i : ℤ) : ℂ)) →
          ∀ (M : Fin 3 → ℝ) (i : Fin 3),
            E11E12ShiftAndDynamicalOrbifoldLeptogenesis.crvEpsilon
              (E11E12ShiftAndDynamicalOrbifoldLeptogenesis.yukawaNuC c1 0 v * U) M i = 0) ∧
      (E11E12ShiftAndDynamicalOrbifoldLeptogenesis.crvEpsilon
          (E11E12ShiftAndDynamicalOrbifoldLeptogenesis.yukawaNuC 1 (1 / 2) v_d_gauss *
            E11E12ShiftAndDynamicalOrbifoldLeptogenesis.U_R_w0CP)
          E11E12ShiftAndDynamicalOrbifoldLeptogenesis.M_R_w0CP_spec 0 < 0 ∧
       E11E12ShiftAndDynamicalOrbifoldLeptogenesis.crvEpsilon
          (E11E12ShiftAndDynamicalOrbifoldLeptogenesis.yukawaNuC 1 (1 / 2) v_d_z5 *
            E11E12ShiftAndDynamicalOrbifoldLeptogenesis.U_R_w0CP)
          E11E12ShiftAndDynamicalOrbifoldLeptogenesis.M_R_w0CP_spec 0 < 0 ∧
       E11E12ShiftAndDynamicalOrbifoldLeptogenesis.crvEpsilon
          (E11E12ShiftAndDynamicalOrbifoldLeptogenesis.yukawaNuC 1 (1 / 2) v_d_z30 *
            E11E12ShiftAndDynamicalOrbifoldLeptogenesis.U_R_w0CP)
          E11E12ShiftAndDynamicalOrbifoldLeptogenesis.M_R_w0CP_spec 0 < 0) ∧
      (∀ (h0 : Matrix (Fin 3) (Fin 3) ℂ) (M : Fin 3 → ℝ),
        0 < M 0 → 2 * M 0 ≤ M 1 → 2 * M 0 ≤ M 2 → 0 < ((h0ᴴ * h0) 0 0).re →
        ∀ eps : ℝ, 0 < eps → eps ≤ 1 →
          |E11E12ShiftAndDynamicalOrbifoldLeptogenesis.crvEpsilon
              (E11E12ShiftAndDynamicalOrbifoldLeptogenesis.r6Dirac h0 eps)
              (E11E12ShiftAndDynamicalOrbifoldLeptogenesis.r6Mass M eps) 0 -
            E11E12ShiftAndDynamicalOrbifoldLeptogenesis.davidsonIbarraCoeff (h0ᴴ * h0) M * eps ^ 4| ≤
          E11E12ShiftAndDynamicalOrbifoldLeptogenesis.davidsonIbarraErr (h0ᴴ * h0) M * eps ^ 8) ∧
      (∀ r ∈ copyAt 0, r + r_nu4 + huDT +
        E11E12ShiftAndDynamicalOrbifoldLeptogenesis.thetaDT ≠ 0) ∧
      (∀ r ∈ copyAt 2, r + r_nu4 + huDT +
        E11E12ShiftAndDynamicalOrbifoldLeptogenesis.thetaDT ≠ 0) ∧
      (∀ r ∈ copyAt 1,
        (r + r_nu4 + huDT + E11E12ShiftAndDynamicalOrbifoldLeptogenesis.thetaDT = 0 ↔
          r = E11E12ShiftAndDynamicalOrbifoldLeptogenesis.nu2_copy2))) := by
  obtain ⟨_, _, _, ⟨hskew, _, _, _, _, hcnb_thm,
    ⟨⟨_, _, _, _, hjG⟩, ⟨_, _, _, hj5⟩, ⟨_, _, _, hj30⟩⟩⟩⟩ :=
    Z5Z6OrbifoldAndNelsonBarrCP.Z5Z6Orbifold_DoubletTriplet_GSAxion_And_CrystalNelsonBarrCP.{0, 0}
  obtain ⟨_, _, h1step,
    ⟨⟨_, _, _, _, _, _, _, _, hgeps⟩,
     ⟨_, _, _, _, _, _, _, _, hz5eps⟩,
     ⟨_, _, _, _, _, _, _, _, hz30eps⟩⟩⟩ :=
    E11E12ShiftAndDynamicalOrbifoldLeptogenesis.w0CP_1step_nogo_and_12step_leptogenesis_survival
  obtain ⟨hr6_main, _⟩ := E11E12ShiftAndDynamicalOrbifoldLeptogenesis.R6_davidson_ibarra_quartic_scaling
  obtain ⟨_, _, ⟨h0_2, h2_2, h1_2, _⟩, _⟩ :=
    E11E12ShiftAndDynamicalOrbifoldLeptogenesis.Z6xZ6_thetaDT_exclusive_copy2_nu4_decay
  refine ⟨?_, ⟨fun Ng NH hNg hNH => ?_, ⟨by norm_num, by norm_num, by norm_num⟩⟩, ?_⟩
  · intro z0 z1 deltaL eps_CP hz Y_BL Y_BL' D W Y_N Y_Neq hW hY0 hYd hODE
    have hs := sakharov_boltzmann_necessity hz hW hY0 hYd hODE
    refine ⟨hs.1, fun ⟨hdL, heps, hDY⟩ z hzz => hs.2 (fun s hs_icc => ?_) z hzz⟩
    obtain ⟨hDs, hYs⟩ := hDY s hs_icc
    have h1 : 0 < -deltaL * eps_CP := by
      rw [show -deltaL * eps_CP = deltaL * (-eps_CP) by ring]
      exact mul_pos hdL (neg_pos.mpr heps)
    have h2 : 0 < D s * (Y_N s - Y_Neq s) := mul_pos hDs (sub_pos.mpr hYs)
    calc 0 < (-deltaL * eps_CP) * (D s * (Y_N s - Y_Neq s)) := mul_pos h1 h2
      _ = -deltaL * eps_CP * D s * (Y_N s - Y_Neq s) := by ring
  · have hsp := sphaleron_conversion_aux Ng NH hNg hNH
    refine ⟨hsp.1, ?_⟩
    obtain ⟨muq, muu, mud, mul, mue, muphi, heq, hbm, hb, _⟩ := hsp.2
    exact ⟨muq, muu, mud, mul, mue, muphi, heq, hbm, hb⟩
  · refine ⟨hskew, fun c1 c2 vu vd hvu hvd1 hvd2 => ?_,
      ⟨hjG, hj5, hj30⟩,
      fun c1 v hv1 hv2 U s hs hPU M i => (h1step c1 v hv1 hv2 U s hs hPU M i).2.2.2,
      ⟨hgeps, hz5eps, hz30eps⟩,
      fun h0 M hm0 hm1 hm2 hh0 eps heps0 heps1 => (hr6_main h0 M hm0 hm1 hm2 hh0 eps heps0 heps1).2.2,
      h0_2, h2_2, h1_2⟩
    have hcnb := hcnb_thm c1 c2 vu vd hvu hvd1 hvd2
    exact ⟨hcnb.2.2.2.2, hcnb.2.2.2.1⟩


/-! ## §4 `CRY-135`: Hidden-Sector Neutrality, Gravity Weight, Exact Axion Cold Scaling, Freeze-Out, & Flat Halo -/

/-- Exact radial `3D` Poisson ball potential `Phi(r) = (2/3) pi G rho r^2` solving `Delta_3 Phi = 4 pi G rho`. -/
noncomputable def newtonBallPhi (G rho r : ℝ) : ℝ :=
  (2 / 3 : ℝ) * Real.pi * G * rho * r ^ 2

/-- Scalar PQ axion homogeneous energy density `rho_a = (1/2) (phi')^2 + (1/2) m^2 phi^2`. -/
noncomputable def axionRho (m phi dphi : ℝ) : ℝ :=
  (1 / 2 : ℝ) * dphi ^ 2 + (1 / 2 : ℝ) * m ^ 2 * phi ^ 2

/-- Scalar PQ axion homogeneous pressure `P_a = (1/2) (phi')^2 - (1/2) m^2 phi^2`. -/
noncomputable def axionPress (m phi dphi : ℝ) : ℝ :=
  (1 / 2 : ℝ) * dphi ^ 2 - (1 / 2 : ℝ) * m ^ 2 * phi ^ 2

/-- Exact closed-form matter-domination misalignment oscillation `phi(t) = sin(m t) / (m t)`. -/
noncomputable def axionPhiMD (m t : ℝ) : ℝ :=
  Real.sin (m * t) / (m * t)

/-- First time derivative `phi'(t) = cos(m t) / t - sin(m t) / (m t^2)` of `axionPhiMD`. -/
noncomputable def axionPhiMD' (m t : ℝ) : ℝ :=
  Real.cos (m * t) / t - Real.sin (m * t) / (m * t ^ 2)

/-- Second time derivative `phi''(t)` of `axionPhiMD`. -/
noncomputable def axionPhiMD'' (m t : ℝ) : ℝ :=
  -m * Real.sin (m * t) / t - 2 * Real.cos (m * t) / t ^ 2 + 2 * Real.sin (m * t) / (m * t ^ 3)

/-- Exact post-decoupling Riccati freeze-out solution `Y(x) = Y_f / (1 + lambda Y_f (1/x_f - 1/x))`. -/
noncomputable def freezeOutSol (Yf xf lam x : ℝ) : ℝ :=
  Yf / (1 + lam * Yf * (1 / xf - 1 / x))

private lemma su5Hid_neutrality_chk :
    (∀ r ∈ KKProtonStabilitySpin8PeriodicityAndBianchi.su5Hid20,
      EdgeAxes.c1 r = 0 ∧ EdgeAxes.c2 r = 0 ∧
      EdgeAxes.twoT3 r = 0 ∧ EdgeAxes.sixY r = 0 ∧ r 4 % 5 = 0) ∧
    (∀ i : Fin 4,
      EdgeAxes.c1 (KKProtonStabilitySpin8PeriodicityAndBianchi.su5HidSimple i) = 0 ∧
      EdgeAxes.c2 (KKProtonStabilitySpin8PeriodicityAndBianchi.su5HidSimple i) = 0 ∧
      EdgeAxes.twoT3 (KKProtonStabilitySpin8PeriodicityAndBianchi.su5HidSimple i) = 0 ∧
      EdgeAxes.sixY (KKProtonStabilitySpin8PeriodicityAndBianchi.su5HidSimple i) = 0 ∧
      (KKProtonStabilitySpin8PeriodicityAndBianchi.su5HidSimple i) 4 % 5 = 0) := by
  decide +kernel

private lemma newtonBallPhi_poisson3 (G rho r : ℝ) (hr : 0 < r) :
    HasDerivAt (newtonBallPhi G rho) ((4 / 3 : ℝ) * Real.pi * G * rho * r) r ∧
    HasDerivAt (fun s : ℝ => (4 / 3 : ℝ) * Real.pi * G * rho * s)
      ((4 / 3 : ℝ) * Real.pi * G * rho) r ∧
    radialLaplacian 3 (newtonBallPhi G rho)
      (fun s : ℝ => (4 / 3 : ℝ) * Real.pi * G * rho * s)
      (fun _ : ℝ => (4 / 3 : ℝ) * Real.pi * G * rho) r = 4 * Real.pi * G * rho := by
  have hid := hasDerivAt_id r
  refine ⟨?_, ?_, ?_⟩
  · unfold newtonBallPhi
    refine ((hid.fun_pow 2).const_mul ((2 / 3 : ℝ) * Real.pi * G * rho)).congr_deriv ?_
    simp; ring
  · refine (hid.const_mul ((4 / 3 : ℝ) * Real.pi * G * rho)).congr_deriv ?_; simp
  · unfold radialLaplacian
    field_simp [hr.ne']; ring

private lemma axion_continuity_general (m H t : ℝ) (phi phi' phi'' : ℝ → ℝ)
    (h1 : HasDerivAt phi (phi' t) t) (h2 : HasDerivAt phi' (phi'' t) t) :
    HasDerivAt (fun s => axionRho m (phi s) (phi' s)) (phi' t * (phi'' t + m ^ 2 * phi t)) t ∧
    phi' t * (phi'' t + m ^ 2 * phi t) +
        3 * H * (axionRho m (phi t) (phi' t) + axionPress m (phi t) (phi' t)) =
      phi' t * (phi'' t + 3 * H * phi' t + m ^ 2 * phi t) := by
  have hd : HasDerivAt (fun s => axionRho m (phi s) (phi' s))
      (phi' t * (phi'' t + m ^ 2 * phi t)) t := by
    unfold axionRho
    have ha := ((h2.fun_pow 2).const_mul (1 / 2 : ℝ))
    have hb := ((h1.fun_pow 2).const_mul ((1 / 2 : ℝ) * m ^ 2))
    refine (ha.fun_add hb).congr_deriv ?_
    ring
  refine ⟨hd, ?_⟩
  unfold axionRho axionPress
  ring

private lemma axionPhiMD_laws (m t : ℝ) (hm : 0 < m) (ht : 0 < t) :
    HasDerivAt (axionPhiMD m) (axionPhiMD' m t) t ∧
    HasDerivAt (axionPhiMD' m) (axionPhiMD'' m t) t ∧
    axionPhiMD'' m t + (2 / t) * axionPhiMD' m t + m ^ 2 * axionPhiMD m t = 0 ∧
    t ^ 2 * axionRho m (axionPhiMD m t) (axionPhiMD' m t) - 1 / 2 =
      -(Real.sin (m * t) * Real.cos (m * t)) / (m * t) +
        Real.sin (m * t) ^ 2 / (2 * m ^ 2 * t ^ 2) ∧
    |t ^ 2 * axionRho m (axionPhiMD m t) (axionPhiMD' m t) - 1 / 2| ≤
      1 / (m * t) + 1 / (2 * m ^ 2 * t ^ 2) := by
  have hid := hasDerivAt_id t
  have hmt : HasDerivAt (fun s : ℝ => m * s) m t := by
    simpa using hid.const_mul m
  have hsin : HasDerivAt (fun s : ℝ => Real.sin (m * s)) (m * Real.cos (m * t)) t := by
    have h := hmt.sin
    refine h.congr_deriv ?_; ring
  have hcos : HasDerivAt (fun s : ℝ => Real.cos (m * s)) (-m * Real.sin (m * t)) t := by
    have h := hmt.cos
    refine h.congr_deriv ?_; ring
  have hd1 : HasDerivAt (axionPhiMD m) (axionPhiMD' m t) t := by
    unfold axionPhiMD axionPhiMD'
    refine (hsin.fun_div hmt (mul_pos hm ht).ne').congr_deriv ?_
    field_simp [hm.ne', ht.ne']
  have hd2 : HasDerivAt (axionPhiMD' m) (axionPhiMD'' m t) t := by
    unfold axionPhiMD' axionPhiMD''
    have ha := hcos.fun_div hid ht.ne'
    have hb := hsin.fun_div ((hid.fun_pow 2).const_mul m)
      (mul_ne_zero hm.ne' (pow_ne_zero 2 ht.ne'))
    refine (ha.fun_sub hb).congr_deriv ?_
    simp only [id]; field_simp [hm.ne', ht.ne']; ring
  have hode : axionPhiMD'' m t + (2 / t) * axionPhiMD' m t + m ^ 2 * axionPhiMD m t = 0 := by
    unfold axionPhiMD'' axionPhiMD' axionPhiMD
    field_simp [hm.ne', ht.ne']; ring
  have hrho_eq : t ^ 2 * axionRho m (axionPhiMD m t) (axionPhiMD' m t) - 1 / 2 =
      -(Real.sin (m * t) * Real.cos (m * t)) / (m * t) +
        Real.sin (m * t) ^ 2 / (2 * m ^ 2 * t ^ 2) := by
    unfold axionRho axionPhiMD axionPhiMD'
    have htrig := Real.sin_sq_add_cos_sq (m * t)
    have h1 : Real.cos (m * t) ^ 2 = 1 - Real.sin (m * t) ^ 2 := by linarith
    calc t ^ 2 * ((1 / 2 : ℝ) * (Real.cos (m * t) / t - Real.sin (m * t) / (m * t ^ 2)) ^ 2 +
          (1 / 2 : ℝ) * m ^ 2 * (Real.sin (m * t) / (m * t)) ^ 2) - 1 / 2
        = (1 / 2 : ℝ) * (Real.cos (m * t) ^ 2 + Real.sin (m * t) ^ 2) - 1 / 2 -
            (Real.sin (m * t) * Real.cos (m * t)) / (m * t) +
            Real.sin (m * t) ^ 2 / (2 * m ^ 2 * t ^ 2) := by
          field_simp [hm.ne', ht.ne']; ring
      _ = -(Real.sin (m * t) * Real.cos (m * t)) / (m * t) +
            Real.sin (m * t) ^ 2 / (2 * m ^ 2 * t ^ 2) := by
          rw [add_comm (Real.cos (m * t) ^ 2), htrig]; ring
  have hbound : |t ^ 2 * axionRho m (axionPhiMD m t) (axionPhiMD' m t) - 1 / 2| ≤
      1 / (m * t) + 1 / (2 * m ^ 2 * t ^ 2) := by
    rw [hrho_eq]
    have hs : |Real.sin (m * t)| ≤ 1 := Real.abs_sin_le_one _
    have hc : |Real.cos (m * t)| ≤ 1 := Real.abs_cos_le_one _
    have hsc : |Real.sin (m * t) * Real.cos (m * t)| ≤ 1 := by
      calc |Real.sin (m * t) * Real.cos (m * t)|
          = |Real.sin (m * t)| * |Real.cos (m * t)| := abs_mul _ _
        _ ≤ 1 * 1 := mul_le_mul hs hc (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hss : |Real.sin (m * t) ^ 2| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hs
    have hmt_pos : 0 < m * t := mul_pos hm ht
    have h2mt_pos : 0 < 2 * m ^ 2 * t ^ 2 := by positivity
    have ht1 : |-(Real.sin (m * t) * Real.cos (m * t)) / (m * t)| ≤ 1 / (m * t) := by
      rw [abs_div, abs_neg, abs_of_pos hmt_pos]
      exact div_le_div_of_nonneg_right hsc hmt_pos.le
    have ht2 : |Real.sin (m * t) ^ 2 / (2 * m ^ 2 * t ^ 2)| ≤ 1 / (2 * m ^ 2 * t ^ 2) := by
      rw [abs_div, abs_of_pos h2mt_pos]
      exact div_le_div_of_nonneg_right hss h2mt_pos.le
    exact le_trans (abs_add_le _ _) (add_le_add ht1 ht2)
  exact ⟨hd1, hd2, hode, hrho_eq, hbound⟩

private lemma axionPhiMD_tendsto_half (m t0 : ℝ) (hm : 0 < m) (ht0 : 0 < t0) :
    Tendsto (fun t => t ^ 2 * axionRho m (axionPhiMD m t) (axionPhiMD' m t)) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun t => a_dust t0 t ^ 3 * axionRho m (axionPhiMD m t) (axionPhiMD' m t))
      atTop (𝓝 ((1 / 2 : ℝ) / t0 ^ 2)) := by
  have h1 : Tendsto (fun t : ℝ => 1 / (m * t) + 1 / (2 * m ^ 2 * t ^ 2)) atTop (𝓝 0) := by
    have ha : Tendsto (fun t : ℝ => (1 / m) * t⁻¹) atTop (𝓝 ((1 / m) * 0)) :=
      tendsto_const_nhds.mul tendsto_inv_atTop_zero
    have hb : Tendsto (fun t : ℝ => (1 / (2 * m ^ 2)) * (t⁻¹) ^ 2) atTop
        (𝓝 ((1 / (2 * m ^ 2)) * (0 : ℝ) ^ 2)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.pow 2)
    have hsum := ha.add hb
    rw [mul_zero, zero_pow (by decide), mul_zero, add_zero] at hsum
    refine hsum.congr fun t => ?_
    ring
  have hlim1 : Tendsto (fun t => t ^ 2 * axionRho m (axionPhiMD m t) (axionPhiMD' m t))
      atTop (𝓝 (1 / 2)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h1) ε hε
    refine ⟨max N 1, fun t ht => ?_⟩
    have ht1 : 1 ≤ t := le_trans (le_max_right N 1) ht
    have ht_pos : 0 < t := by linarith
    have htn : N ≤ t := le_trans (le_max_left N 1) ht
    have hdist := hN t htn
    rw [Real.dist_eq, sub_zero] at hdist
    have hnn : 0 ≤ 1 / (m * t) + 1 / (2 * m ^ 2 * t ^ 2) := by positivity
    rw [abs_of_nonneg hnn] at hdist
    rw [Real.dist_eq]
    obtain ⟨_, _, _, _, hbound⟩ := axionPhiMD_laws m t hm ht_pos
    exact lt_of_le_of_lt hbound hdist
  have hlim2 : Tendsto (fun t => a_dust t0 t ^ 3 * axionRho m (axionPhiMD m t) (axionPhiMD' m t))
      atTop (𝓝 ((1 / 2 : ℝ) / t0 ^ 2)) := by
    have hmul : Tendsto (fun t => (1 / t0 ^ 2) * (t ^ 2 * axionRho m (axionPhiMD m t) (axionPhiMD' m t)))
        atTop (𝓝 ((1 / t0 ^ 2) * (1 / 2))) :=
      tendsto_const_nhds.mul hlim1
    rw [show (1 / t0 ^ 2) * (1 / 2 : ℝ) = (1 / 2 : ℝ) / t0 ^ 2 by ring] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht_pos : 0 < t := by linarith
    have ha3 : a_dust t0 t ^ 3 = t ^ 2 / t0 ^ 2 := by
      unfold a_dust
      rw [← Real.rpow_natCast ((t / t0) ^ ((2 : ℝ) / 3)) 3,
        ← Real.rpow_mul (div_pos ht_pos ht0).le,
        show ((2 : ℝ) / 3) * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      ring
    rw [ha3]; ring
  exact ⟨hlim1, hlim2⟩

private lemma freezeOutSol_laws (Yf xf lam : ℝ) (hYf : 0 < Yf) (hxf : 0 < xf) (hlam : 0 < lam) :
    freezeOutSol Yf xf lam xf = Yf ∧
    (∀ x : ℝ, xf ≤ x →
      0 < freezeOutSol Yf xf lam x ∧
      HasDerivAt (freezeOutSol Yf xf lam) (-(lam / x ^ 2) * (freezeOutSol Yf xf lam x) ^ 2) x) ∧
    (∀ x1 x2 : ℝ, xf ≤ x1 → x1 ≤ x2 →
      freezeOutSol Yf xf lam x2 ≤ freezeOutSol Yf xf lam x1) ∧
    (0 < Yf / (1 + lam * Yf / xf) ∧
      Tendsto (freezeOutSol Yf xf lam) atTop (𝓝 (Yf / (1 + lam * Yf / xf)))) := by
  have hden_pos : ∀ x : ℝ, xf ≤ x → 0 < 1 + lam * Yf * (1 / xf - 1 / x) := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hxf hx
    have hdiff : 0 ≤ 1 / xf - 1 / x := sub_nonneg.mpr (one_div_le_one_div_of_le hxf hx)
    have hmul : 0 ≤ lam * Yf * (1 / xf - 1 / x) := mul_nonneg (mul_pos hlam hYf).le hdiff
    linarith
  refine ⟨by simp [freezeOutSol], ?_, ?_, ?_⟩
  · intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hxf hx
    have hd := hden_pos x hx
    refine ⟨div_pos hYf hd, ?_⟩
    unfold freezeOutSol
    have hid := hasDerivAt_id x
    have hinv : HasDerivAt (fun s : ℝ => 1 + lam * Yf * (1 / xf - 1 / s))
        (lam * Yf / x ^ 2) x := by
      have hsub := (hasDerivAt_const x (1 / xf)).fun_sub ((hasDerivAt_const x (1 : ℝ)).fun_div hid hx_pos.ne')
      have hprod := ((hsub.const_mul (lam * Yf)).const_add 1)
      refine hprod.congr_deriv ?_
      simp only [id]; field_simp [hx_pos.ne']; ring
    refine ((hasDerivAt_const x Yf).fun_div hinv hd.ne').congr_deriv ?_
    field_simp [hx_pos.ne', hd.ne']; ring
  · intro x1 x2 hx1 hx12
    have hx1_pos : 0 < x1 := lt_of_lt_of_le hxf hx1
    have hd1 := hden_pos x1 hx1
    have hinv : 1 / x2 ≤ 1 / x1 := one_div_le_one_div_of_le hx1_pos hx12
    have hden_le : 1 + lam * Yf * (1 / xf - 1 / x1) ≤ 1 + lam * Yf * (1 / xf - 1 / x2) := by
      have hm : 0 ≤ lam * Yf := (mul_pos hlam hYf).le
      nlinarith
    exact div_le_div_of_nonneg_left hYf.le hd1 hden_le
  · have hlim_den : Tendsto (fun x : ℝ => 1 + lam * Yf * (1 / xf - 1 / x))
        atTop (𝓝 (1 + lam * Yf / xf)) := by
      have hinv0 : Tendsto (fun x : ℝ => (1 : ℝ) / x) atTop (𝓝 0) := by
        simpa [one_div] using tendsto_inv_atTop_zero
      have heq_lim : 1 + lam * Yf * (1 / xf - 0) = 1 + lam * Yf / xf := by ring
      rw [← heq_lim]
      exact (tendsto_const_nhds (x := (1 : ℝ))).add
        (((tendsto_const_nhds (x := 1 / xf)).sub hinv0).const_mul (lam * Yf))
    have hlim_pos : 0 < 1 + lam * Yf / xf := by positivity
    have hq := (tendsto_const_nhds (x := Yf)).div hlim_den hlim_pos.ne'
    exact ⟨div_pos hYf hlim_pos, hq⟩

private lemma flat_halo_equivalence (G r : ℝ) (M rho v2 v2' : ℝ → ℝ)
    (hG : 0 < G) (hr : 0 < r)
    (hM : HasDerivAt M (4 * Real.pi * r ^ 2 * rho r) r)
    (hv_eq : ∀ s : ℝ, v2 s = G * M s / s)
    (hv_d : HasDerivAt v2 (v2' r) r) :
    v2 r + r * v2' r = 4 * Real.pi * G * r ^ 2 * rho r ∧
    (v2' r = 0 ↔ rho r = v2 r / (4 * Real.pi * G * r ^ 2)) := by
  have hid := hasDerivAt_id r
  have hv_d2 : HasDerivAt v2 ((4 * Real.pi * G * r ^ 2 * rho r - v2 r) / r) r := by
    have hfn : v2 = fun s => G * M s / s := funext hv_eq
    rw [hfn]
    refine ((hM.const_mul G).fun_div hid hr.ne').congr_deriv ?_
    field_simp [hr.ne']; dsimp only [id]; ring
  have hder_eq : v2' r = (4 * Real.pi * G * r ^ 2 * rho r - v2 r) / r :=
    hv_d.unique hv_d2
  have hvir : v2 r + r * v2' r = 4 * Real.pi * G * r ^ 2 * rho r := by
    rw [hder_eq]; field_simp [hr.ne']; ring
  have hiff : v2' r = 0 ↔ rho r = v2 r / (4 * Real.pi * G * r ^ 2) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    constructor
    · intro h0
      rw [h0, mul_zero, add_zero] at hvir
      field_simp [hpi, hG.ne', hr.ne']
      linarith
    · intro hrho
      rw [hrho] at hvir
      have hcancel : 4 * Real.pi * G * r ^ 2 * (v2 r / (4 * Real.pi * G * r ^ 2)) = v2 r := by
        field_simp [hpi, hG.ne', hr.ne']
      rw [hcancel] at hvir
      have hrv : r * v2' r = 0 := by linarith
      exact (mul_eq_zero.mp hrv).resolve_left hr.ne'
  exact ⟨hvir, hiff⟩

private lemma su5Hid20_qEM_zero :
    ∀ r ∈ KKProtonStabilitySpin8PeriodicityAndBianchi.su5Hid20,
      qEM r = 0 ∧ qT3L r = 0 ∧ qY r = 0 ∧ EdgeAxes.c1 r = 0 ∧ EdgeAxes.c2 r = 0 ∧ r 4 % 5 = 0 := by
  intro r hr
  rcases su5Hid_neutrality_chk.1 r hr with ⟨hc1, hc2, ht3, hy, hr4⟩
  have hqt : qT3L r = 0 := by rw [qT3L_eq_EdgeAxes, ht3]; norm_num
  have hqy : qY r = 0 := by rw [qY_eq_EdgeAxes, hy]; norm_num
  have hqe : qEM r = 0 := by unfold qEM; rw [hqt, hqy]; ring
  exact ⟨hqe, hqt, hqy, hc1, hc2, hr4⟩

private lemma su5HidSimple_qEM_zero :
    ∀ i : Fin 4,
      let r := KKProtonStabilitySpin8PeriodicityAndBianchi.su5HidSimple i
      qEM r = 0 ∧ qT3L r = 0 ∧ qY r = 0 ∧ EdgeAxes.c1 r = 0 ∧ EdgeAxes.c2 r = 0 ∧ r 4 % 5 = 0 := by
  intro i
  rcases su5Hid_neutrality_chk.2 i with ⟨hc1, hc2, ht3, hy, hr4⟩
  have hqt : qT3L (KKProtonStabilitySpin8PeriodicityAndBianchi.su5HidSimple i) = 0 := by
    rw [qT3L_eq_EdgeAxes, ht3]; norm_num
  have hqy : qY (KKProtonStabilitySpin8PeriodicityAndBianchi.su5HidSimple i) = 0 := by
    rw [qY_eq_EdgeAxes, hy]; norm_num
  have hqe : qEM (KKProtonStabilitySpin8PeriodicityAndBianchi.su5HidSimple i) = 0 := by
    unfold qEM; rw [hqt, hqy]; ring
  exact ⟨hqe, hqt, hqy, hc1, hc2, hr4⟩

/-- **Headline Theorem 4 (`DarkMatter_E8E10HiddenNeutrality_GravityCoupling_AxionColdScaling_And_FlatHalo_CRY135`, `CRY-135`, `shape, not a result`):**
Answers `COS-007` (*"weights into the field yet is not seen by light"*):
1. **Zero Photon / Weak / Color Charge:** ALL `20/20` `su5Hid20` hidden roots and all `4/4`
   `su5HidSimple` Cartan generators satisfy `qEM = qT3L = qY = 0` and `c1 = c2 = 0` (`r 4 % 5 = 0`),
   wired to `E_{10}` `alpha_9` height-`1` stability and `240/240` `E_8` decoupling, `Z_5` hidden
   `SU(5)'` uniqueness and asymptotic freedom (`b_0 < 0`), and `Z_5` PQ axion universality (`E/N = 8/3`).
2. **Gravitational Weight Coupling:** `rho_DM > 0` enters `DiscreteCosmology` `T_FLRW4 a (rho_b + rho_DM) P_b`
   (`(a'/a)^2 = (8 pi G / 3)(rho_b + rho_DM)` strictly larger than `rho_DM = 0`) and the `3D` radial
   Poisson law `Delta_3 Phi = 4 pi G (rho_b + rho_DM)`.
3. **Cold Dust Scaling (`rho_DM ~ a^{-3}`), Exact Axion Misalignment, Freeze-Out, & Flat Rotation Curves:**
   - General axion continuity identity `rho_a' + 3 H (rho_a + P_a) = phi' (phi'' + 3 H phi' + m^2 phi)`.
   - Exact closed-form matter-domination misalignment witness `phi(t) = sin(m t)/(m t)` solving
     `phi'' + (2/t) phi' + m^2 phi = 0` (`3 H = 2 / t`), obeying
     `|t^2 rho_a(t) - 1/2| <= 1/(m t) + 1/(2 m^2 t^2)` and converging to `a_dust(t0, t)^3 * rho_a -> (1/2)/t0^2`.
   - Exact post-decoupling Riccati freeze-out solution `freezeOutSol` (`Y' = -(lambda / x^2) Y^2`)
     remaining strictly positive with relic plateau `Yf / (1 + lam * Yf / xf) > 0`.
   - Exact spherical halo flat-rotation-curve equivalence: `v2'(r) = 0 <-> rho(r) = v2(r) / (4 pi G r^2)`. -/
theorem DarkMatter_E8E10HiddenNeutrality_GravityCoupling_AxionColdScaling_And_FlatHalo_CRY135 :
    ((∀ r ∈ KKProtonStabilitySpin8PeriodicityAndBianchi.su5Hid20,
        qEM r = 0 ∧ qT3L r = 0 ∧ qY r = 0 ∧ EdgeAxes.c1 r = 0 ∧ EdgeAxes.c2 r = 0 ∧ r 4 % 5 = 0) ∧
      (∀ i : Fin 4,
        let s := KKProtonStabilitySpin8PeriodicityAndBianchi.su5HidSimple i
        qEM s = 0 ∧ qT3L s = 0 ∧ qY s = 0 ∧ EdgeAxes.c1 s = 0 ∧ EdgeAxes.c2 s = 0 ∧ s 4 % 5 = 0) ∧
      (∀ r ∈ e8Roots,
        pairE 10 alpha9_10 (embed10 r) = 0 ∧
        nrmE 10 (alpha9_10 + embed10 r) = 4 ∧
        nrmE 10 (alpha9_10 - embed10 r) = 4) ∧
      (∀ (k : ℕ), 2 ≤ k → ∀ v : Fin k → (Fin 10 → ℤ),
        (∀ j : Fin k, (∀ i : Fin 10, 0 ≤ v j i) ∧ v j ≠ 0) → ∑ j : Fin k, v j ≠ alpha9_10) ∧
      (∀ r ∈ e8Roots, KKProtonStabilitySpin8PeriodicityAndBianchi.isSMNeutral r = true ↔
        r ∈ KKProtonStabilitySpin8PeriodicityAndBianchi.su5Hid20) ∧
      (KKProtonStabilitySpin8PeriodicityAndBianchi.su5HidBeta0 [] [] [] = -55 / 3 ∧
       KKProtonStabilitySpin8PeriodicityAndBianchi.su5HidBeta0 []
         (KKProtonStabilitySpin8PeriodicityAndBianchi.su5Sector 1 ++
           KKProtonStabilitySpin8PeriodicityAndBianchi.su5Sector 2 ++
           KKProtonStabilitySpin8PeriodicityAndBianchi.su5Sector 3 ++
           KKProtonStabilitySpin8PeriodicityAndBianchi.su5Sector 4) [] = -5 / 3) ∧
      (v5Anomaly qEM (z5Sector 1) / v5Anomaly qT3c (z5Sector 1) = 8 / 3)) ∧
    ((∀ (G a a' a'' rho_b rho_DM P_b : ℝ), a ≠ 0 →
        let gam := gammaFLRW4 a a'
        let dgam := dgammaFLRW4 a a' a''
        let Rmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (ricciTensorFLRW4 gam dgam)
        let Rscal := ricciScalarFLRW4 (gFLRW4Inv a) Rmat
        let Gmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (einsteinTensorFLRW4 (gFLRW4 a) Rmat Rscal)
        (Gmat = (8 * Real.pi * G) • T_FLRW4 a (rho_b + rho_DM) P_b ↔
          (a' / a) ^ 2 = (8 * Real.pi * G / 3) * (rho_b + rho_DM) ∧
          a'' / a = -(4 * Real.pi * G / 3) * (rho_b + rho_DM + 3 * P_b)) ∧
        (0 < G → 0 < rho_DM →
          (8 * Real.pi * G / 3) * rho_b < (8 * Real.pi * G / 3) * (rho_b + rho_DM))) ∧
      (∀ G rho_b rho_DM r : ℝ, 0 < r →
        HasDerivAt (newtonBallPhi G (rho_b + rho_DM))
          ((4 / 3 : ℝ) * Real.pi * G * (rho_b + rho_DM) * r) r ∧
        radialLaplacian 3 (newtonBallPhi G (rho_b + rho_DM))
          (fun s => (4 / 3 : ℝ) * Real.pi * G * (rho_b + rho_DM) * s)
          (fun _ => (4 / 3 : ℝ) * Real.pi * G * (rho_b + rho_DM)) r =
          4 * Real.pi * G * (rho_b + rho_DM))) ∧
    ((∀ (m H t : ℝ) (phi phi' phi'' : ℝ → ℝ),
        HasDerivAt phi (phi' t) t → HasDerivAt phi' (phi'' t) t →
        HasDerivAt (fun s => axionRho m (phi s) (phi' s)) (phi' t * (phi'' t + m ^ 2 * phi t)) t ∧
        phi' t * (phi'' t + m ^ 2 * phi t) +
            3 * H * (axionRho m (phi t) (phi' t) + axionPress m (phi t) (phi' t)) =
          phi' t * (phi'' t + 3 * H * phi' t + m ^ 2 * phi t)) ∧
      (∀ m t0 t : ℝ, 0 < m → 0 < t0 →
        (0 < t →
          HasDerivAt (axionPhiMD m) (axionPhiMD' m t) t ∧
          HasDerivAt (axionPhiMD' m) (axionPhiMD'' m t) t ∧
          axionPhiMD'' m t + (2 / t) * axionPhiMD' m t + m ^ 2 * axionPhiMD m t = 0 ∧
          |t ^ 2 * axionRho m (axionPhiMD m t) (axionPhiMD' m t) - 1 / 2| ≤
            1 / (m * t) + 1 / (2 * m ^ 2 * t ^ 2)) ∧
        Tendsto (fun s => s ^ 2 * axionRho m (axionPhiMD m s) (axionPhiMD' m s)) atTop (𝓝 (1 / 2)) ∧
        Tendsto (fun s => a_dust t0 s ^ 3 * axionRho m (axionPhiMD m s) (axionPhiMD' m s))
          atTop (𝓝 ((1 / 2 : ℝ) / t0 ^ 2))) ∧
      (∀ Yf xf lam : ℝ, 0 < Yf → 0 < xf → 0 < lam →
        freezeOutSol Yf xf lam xf = Yf ∧
        (∀ x : ℝ, xf ≤ x →
          0 < freezeOutSol Yf xf lam x ∧
          HasDerivAt (freezeOutSol Yf xf lam) (-(lam / x ^ 2) * (freezeOutSol Yf xf lam x) ^ 2) x) ∧
        (∀ x1 x2 : ℝ, xf ≤ x1 → x1 ≤ x2 →
          freezeOutSol Yf xf lam x2 ≤ freezeOutSol Yf xf lam x1) ∧
        0 < Yf / (1 + lam * Yf / xf) ∧
        Tendsto (freezeOutSol Yf xf lam) atTop (𝓝 (Yf / (1 + lam * Yf / xf)))) ∧
      (∀ (G r : ℝ) (M rho v2 v2' : ℝ → ℝ), 0 < G → 0 < r →
        HasDerivAt M (4 * Real.pi * r ^ 2 * rho r) r →
        (∀ s : ℝ, v2 s = G * M s / s) →
        HasDerivAt v2 (v2' r) r →
        v2 r + r * v2' r = 4 * Real.pi * G * r ^ 2 * rho r ∧
        (v2' r = 0 ↔ rho r = v2 r / (4 * Real.pi * G * r ^ 2)))) := by
  obtain ⟨⟨_, he8_dec, _, ⟨_, _, hkfin, _⟩⟩, ⟨_, ⟨_, hsm_iff, _⟩⟩⟩ :=
    KKProtonStabilitySpin8PeriodicityAndBianchi.E10_Alpha9Stability_And_Z5HiddenSU5DarkSector
  obtain ⟨_, _, ⟨hb_pure, _, _, _, _, _, _, _, _, _, hb_200, _⟩⟩ :=
    KKProtonStabilitySpin8PeriodicityAndBianchi.Spin8_Mt30_PeriodicBC_And_OneLoopBetas
  obtain ⟨_, _, ⟨_, _, _, _, _, _, hz5_en⟩⟩ :=
    Z5Z6OrbifoldAndNelsonBarrCP.Z5_Z6_green_schwarz_axion_universality
  obtain ⟨_, _, heinst, _⟩ :=
    DiscreteCosmology.Friedmann_FCC12ZeroFlux_FLRWEinsteinTensor_And_ExactSolutions
  refine ⟨⟨su5Hid20_qEM_zero, su5HidSimple_qEM_zero, ?_, hkfin, hsm_iff, ⟨hb_pure, hb_200⟩, hz5_en⟩,
    ⟨?_, fun G rho_b rho_DM r hr => ⟨(newtonBallPhi_poisson3 G (rho_b + rho_DM) r hr).1,
      (newtonBallPhi_poisson3 G (rho_b + rho_DM) r hr).2.2⟩⟩,
    ⟨axion_continuity_general, ?_, ?_, flat_halo_equivalence⟩⟩
  · intro r hr
    have h := he8_dec r hr
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · intro G a a' a'' rho_b rho_DM P_b ha
    refine ⟨heinst G a a' a'' (rho_b + rho_DM) P_b ha, fun hG hDM => ?_⟩
    have hfac : 0 < 8 * Real.pi * G / 3 := by positivity
    exact mul_lt_mul_of_pos_left (lt_add_of_pos_right rho_b hDM) hfac
  · intro m t0 t hm ht0
    have hlim := axionPhiMD_tendsto_half m t0 hm ht0
    refine ⟨fun ht => ?_, hlim.1, hlim.2⟩
    have hl := axionPhiMD_laws m t hm ht
    exact ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.2⟩
  · intro Yf xf lam hYf hxf hlam
    have hfo := freezeOutSol_laws Yf xf lam hYf hxf hlam
    exact ⟨hfo.1, hfo.2.1, hfo.2.2.1, hfo.2.2.2.1, hfo.2.2.2.2⟩


/-! ## §5 Master Headline Theorem & Axiom Verification -/

/-- **Unified Clean-Crystal Master Headline Theorem (`CRY-130`, `CRY-460`, `CRY-138`, `CRY-135`, `shape, not a result`):**
Bundles the headline consequences from Theorems 1-4:
1. **`CRY-130` (`Why3+1`):** Exact `d`-dimensional Laplace/Gauss solutions and `vEffFromLaplace` stability
   trichotomy (`d = 3` unique stable minimum with escape `V_3 -> 0`), distortionless single-power spherical-wave
   residual vanishing iff `d = 1` or `d = 3` (plus `d = 5` Darboux derivative-distorted sharp shell), graviton DOF `gravitonDOF D = D(D-3)/2` (`D = 4 <-> 2`),
   universal odd-`D` chirality obstruction, unique `(d = 3, D = 4)` selection across all `d : N`, and
   `E_{12} = E_8 perp (A_3 + 1 time)`.
2. **`CRY-460` (Proton Stability & DT Splitting):** `96/96` `smGauge8` and `192/192` `higgs24` `(B, L)`
   conservation vs `144/144` `d5Leptoquark12` and `288/288` ordered `coltrip36` `B`-violation,
   `Z_6 x Z_7` (`W9_Z7`) `18/18` KK Dirac pairs and all-orders `<phiA2>` `dim-4`/`dim-5` protection,
   `DW45` `V_YM = 0`, and quartic `dim-6` lifetime scaling (`16x` under `M_X -> 2 M_X`).
3. **`CRY-138` (CP Violation & Matter Excess):** Sakharov's Three Necessary Conditions Boltzmann
   theorem (`deltaL = 0 \/ eps_CP = 0 \/ Y_N = Y_Neq -> Y_BL = 0` vs `eps_CP < 0, Y_N > Y_Neq -> Y_BL > 0`),
   exact `6 x 6` sphaleron `B/(B - L) = (8 N_g + 4 N_H)/(22 N_g + 13 N_H)` (`28/79` at `(3, 1)`),
   Crystal Nelson-Barr `theta_QCD = 0` + `J_CP != 0`, and `1+2`-step `E_{10}` leptogenesis `crvEpsilon < 0`.
4. **`CRY-135` (Dark Matter):** `20/20` `su5Hid20` + `4/4` `su5HidSimple` `qEM = 0` neutrality,
   `E_{10}` `alpha_9` decoupling, `FLRW` + `3D` Poisson gravitational sourcing (`rho_b + rho_DM`),
   exact matter-domination axion misalignment oscillation `sin(m t)/(m t)` (`a_dust^3 rho_a -> const`),
   post-decoupling Riccati freeze-out plateau `Y_infty > 0`, and flat-rotation-curve equivalence
   `v2'(r) = 0 <-> rho(r) = v2(r) / (4 pi G r^2)`. -/
theorem Why3Plus1_ProtonStability_Baryogenesis_And_DarkMatter_master :
    ((∀ k r : ℝ, 0 < r → ∀ d : ℕ, 3 ≤ d →
        radialLaplacian d (newtonPotential d k)
          (fun s : ℝ => ((d : ℝ) - 2) * k / s ^ (d - 1))
          (fun s : ℝ => -((d : ℝ) - 2) * ((d : ℝ) - 1) * k / s ^ d) r = 0) ∧
      (∀ (d : ℕ) (F F' F'' : ℝ → ℝ) (r t : ℝ), 0 < r →
        (∀ s : ℝ, HasDerivAt F (F' s) s) → (∀ s : ℝ, HasDerivAt F' (F'' s) s) →
        F (r - t) ≠ 0 →
        ((r ^ (-(((d : ℝ) - 1) / 2)) * F'' (r - t)) -
          radialLaplacian d (fun s => sphWaveAnsatz d F s t)
            (fun s => sphWaveFirstR d F F' s t)
            (fun s => sphWaveSecondR d F F' F'' s t) r = 0 ↔ d = 1 ∨ d = 3)) ∧
      (∀ D : ℕ, gravitonDOF D = 2 ↔ D = 4) ∧
      (∀ d : ℕ, (0 < gravitonDOF (d + 1) ∧ (((d : ℝ) - 1) * ((d : ℝ) - 3) / 4 = 0)) ↔ d = 3) ∧
      (Why3Plus1SpinStatisticsAndEverettLoopholes.cartanE_gen 12).submatrix
          (Why3Plus1SpinStatisticsAndEverettLoopholes.idxTailA 12)
          (Why3Plus1SpinStatisticsAndEverettLoopholes.idxTailA 12) = CartanMatrix.A 3) ∧
    ((∀ t ∈ gaugeTransitions smGauge8,
        baryonNum t.1 - baryonNum t.2.1 = 0 ∧ leptonNum t.1 - leptonNum t.2.1 = 0) ∧
      (∀ t ∈ yukawaVertices HiggsAndPhoton.higgs24,
        baryonNum t.1 + baryonNum t.2.1 = 0 ∧ leptonNum t.1 + leptonNum t.2.1 = 0) ∧
      (gaugeTransitions d5Leptoquark12).length = 144 ∧
      (∀ t ∈ gaugeTransitions d5Leptoquark12, baryonNum t.1 - baryonNum t.2.1 ≠ 0) ∧
      (yukawaVertices coltrip36).length = 288 ∧
      (∀ t ∈ yukawaVertices coltrip36, baryonNum t.1 + baryonNum t.2.1 ≠ 0) ∧
      (∀ r1 ∈ copyList3, ∀ r2 ∈ copyList3, ∀ r3 ∈ copyList3, ∀ r4 ∈ copyList3, ∀ p : ℤ,
        z6Grade (r1 + r2 + r3 + r4 + p • NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.phiA2) ≠ 0) ∧
      (∀ M_X alpha_GUT m_p : ℝ, 0 < M_X → 0 < alpha_GUT → 0 < m_p →
        tau_p_dim6 (2 * M_X) alpha_GUT m_p = 16 * tau_p_dim6 M_X alpha_GUT m_p)) ∧
    ((∀ {z0 z1 deltaL eps_CP : ℝ}, z0 ≤ z1 →
        ∀ {Y_BL Y_BL' D W Y_N Y_Neq : ℝ → ℝ},
          Continuous W → Y_BL z0 = 0 →
          (∀ s ∈ Set.Icc z0 z1, HasDerivAt Y_BL (Y_BL' s) s) →
          (∀ s ∈ Set.Icc z0 z1,
            Y_BL' s + W s * Y_BL s = -deltaL * eps_CP * D s * (Y_N s - Y_Neq s)) →
          (((deltaL = 0 ∨ eps_CP = 0 ∨ (∀ s ∈ Set.Icc z0 z1, Y_N s = Y_Neq s)) →
              ∀ z ∈ Set.Icc z0 z1, Y_BL z = 0) ∧
            ((0 < deltaL ∧ eps_CP < 0 ∧
              (∀ s ∈ Set.Icc z0 z1, 0 < D s ∧ Y_Neq s < Y_N s)) →
              ∀ z ∈ Set.Ioc z0 z1, 0 < Y_BL z))) ∧
      (8 * (3 : ℚ) + 4 * 1) / (22 * 3 + 13 * 1) = 28 / 79 ∧
      (∀ muq muu mud mul mue muphi : ℚ,
        SphaleronEq 3 1 muq muu mud mul mue muphi →
        sphaleronB 3 muq muu mud = (28 / 79 : ℚ) * (sphaleronB 3 muq muu mud - sphaleronL 3 mul mue)) ∧
      ((yukawaUpC 1 (1 / 2) v_u_witness * yukawaDownC 1 (1 / 2) v_d_z5).det.im = 0 ∧
       jarlskogJ (yukawaUpC 1 (1 / 2) v_u_witness) (yukawaDownC 1 (1 / 2) v_d_z5) ≠ 0 ∧
       E11E12ShiftAndDynamicalOrbifoldLeptogenesis.crvEpsilon
          (E11E12ShiftAndDynamicalOrbifoldLeptogenesis.yukawaNuC 1 (1 / 2) v_d_z5 *
            E11E12ShiftAndDynamicalOrbifoldLeptogenesis.U_R_w0CP)
          E11E12ShiftAndDynamicalOrbifoldLeptogenesis.M_R_w0CP_spec 0 < 0)) ∧
    ((∀ r ∈ KKProtonStabilitySpin8PeriodicityAndBianchi.su5Hid20,
        qEM r = 0 ∧ qT3L r = 0 ∧ qY r = 0 ∧ EdgeAxes.c1 r = 0 ∧ EdgeAxes.c2 r = 0) ∧
      (∀ r ∈ e8Roots, pairE 10 alpha9_10 (embed10 r) = 0) ∧
      (∀ G rho_b rho_DM r : ℝ, 0 < r →
        radialLaplacian 3 (newtonBallPhi G (rho_b + rho_DM))
          (fun s => (4 / 3 : ℝ) * Real.pi * G * (rho_b + rho_DM) * s)
          (fun _ => (4 / 3 : ℝ) * Real.pi * G * (rho_b + rho_DM)) r =
          4 * Real.pi * G * (rho_b + rho_DM)) ∧
      (∀ m t0 : ℝ, 0 < m → 0 < t0 →
        Tendsto (fun s => a_dust t0 s ^ 3 * axionRho m (axionPhiMD m s) (axionPhiMD' m s))
          atTop (𝓝 ((1 / 2 : ℝ) / t0 ^ 2))) ∧
      (∀ (G r : ℝ) (M rho v2 v2' : ℝ → ℝ), 0 < G → 0 < r →
        HasDerivAt M (4 * Real.pi * r ^ 2 * rho r) r →
        (∀ s : ℝ, v2 s = G * M s / s) → HasDerivAt v2 (v2' r) r →
        (v2' r = 0 ↔ rho r = v2 r / (4 * Real.pi * G * r ^ 2)))) := by
  obtain ⟨hlap1, _, ⟨hwav1, _⟩, ⟨⟨_, _, _, _, _, _, _, hdof_eq2⟩, _, _, huniq1, ⟨_, hA3_12, _⟩⟩⟩ :=
    Why3Plus1_LaplaceGauss_HuygensSharpPropagation_GravitonDOF_CRY130
  obtain ⟨_, ⟨⟨_, hsm_v⟩, ⟨_, hh24_v⟩, ⟨hlq_len, hlq_v, _⟩, ⟨hct_len, hct_v, _⟩, _⟩,
    ⟨_, _, _, _, _, hdim5_p, _⟩, hdim6_p⟩ :=
    ProtonStability_E8BaryonLeptonVertices_Z6Z7AllOrders_And_Dim6Scaling_CRY460
  obtain ⟨hsak, ⟨hsph_gen, ⟨hsph_2879, _⟩⟩, ⟨_, hcnb, ⟨_, hj5, _⟩, _, ⟨_, hz5_eps, _⟩, _⟩⟩ :=
    CPViolationAndBaryogenesis_SakharovNecessity_Sphaleron28Over79_And_E10Leptogenesis_CRY138
  obtain ⟨⟨hsu5_0, _, ha9_dec, _⟩, ⟨_, hpois3⟩, ⟨_, hax_lim, _, hhalo⟩⟩ :=
    DarkMatter_E8E10HiddenNeutrality_GravityCoupling_AxionColdScaling_And_FlatHalo_CRY135
  refine ⟨⟨fun k r hr d hd => (hlap1 k r hr).2.2 d hd |>.2.2,
      fun d F F' F'' r t hr hf1 hf2 hne => (hwav1 d F F' F'' r t hr hf1 hf2).2.2.2.2.2 hne,
      hdof_eq2, fun d => (huniq1 d).1, hA3_12⟩,
    ⟨hsm_v, hh24_v, hlq_len, hlq_v, hct_len, hct_v, hdim5_p,
      fun M_X alpha_GUT m_p hMX hA hm => (hdim6_p M_X alpha_GUT m_p 2 hMX hA hm).2.2.2⟩,
    ⟨hsak,
      hsph_2879,
      fun muq muu mud mul mue muphi heq => by
        have hs := (hsph_gen 3 1 (by norm_num) (by norm_num)).1 muq muu mud mul mue muphi heq
        rwa [hsph_2879] at hs,
      ⟨(hcnb 1 (1 / 2) v_u_witness v_d_z5
          (fun k => by fin_cases k <;> simp [v_u_witness])
          (by simp [v_d_z5]) (by simp [v_d_z5])).1,
        hj5, hz5_eps⟩⟩,
    ⟨fun r hr => ⟨(hsu5_0 r hr).1, (hsu5_0 r hr).2.1, (hsu5_0 r hr).2.2.1,
        (hsu5_0 r hr).2.2.2.1, (hsu5_0 r hr).2.2.2.2.1⟩,
      fun r hr => (ha9_dec r hr).1,
      fun G rho_b rho_DM r hr => (hpois3 G rho_b rho_DM r hr).2,
      fun m t0 hm ht0 => (hax_lim m t0 1 hm ht0).2.2,
      fun G r M rho v2 v2' hG hr hM hv hvd => (hhalo G r M rho v2 v2' hG hr hM hv hvd).2⟩⟩

/-! ## Axiom verification -/

#print axioms Why3Plus1_LaplaceGauss_HuygensSharpPropagation_GravitonDOF_CRY130
#print axioms ProtonStability_E8BaryonLeptonVertices_Z6Z7AllOrders_And_Dim6Scaling_CRY460
#print axioms CPViolationAndBaryogenesis_SakharovNecessity_Sphaleron28Over79_And_E10Leptogenesis_CRY138
#print axioms DarkMatter_E8E10HiddenNeutrality_GravityCoupling_AxionColdScaling_And_FlatHalo_CRY135
#print axioms Why3Plus1_ProtonStability_Baryogenesis_And_DarkMatter_master

end Reached.Why3Plus1HuygensProtonBaryogenesisAndDarkMatter
