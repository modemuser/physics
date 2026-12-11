import Mathlib
import Physics.SpaceTime.Core
import Physics.Particles.SpinorAndDirac
import Physics.SpaceTime.WebBoostAndDwell
import Reached.Photon
import Reached.FCCDiracWalk3D
import Reached.DoubleSlitAndSternGerlach
import Reached.GravitationalWaves
import Reached.Why3Plus1SpinStatisticsAndEverettLoopholes
import Reached.EquivalencePrincipleTurnRulesAndSpinStatistics
import Reached.DiscreteCosmology
import Physics.Gravity.E10KasnerBilliard
import Physics.SpaceTime.E11E12ShiftAndDynamicalOrbifoldLeptogenesis
import Reached.FCC12JeansDeuteronNucleusAndModuliInflation

/-!
# Clean-lattice Quantum Completion (`CRY-103`, `CRY-163`) and Moduli Inflation

**Records:** CRY-103, CRY-141, CRY-163, CRY-509
**Shows:**
- **Section 1 (`CRY-103`: `TurnRules_FixedVgNoGo_QUA136_And_FCCDirac3D_CRY103`):**
- Exact `HasDerivAt` semiclassical Hamilton-Jacobi fixed-`v_g` acceleration formula for `QUA-136`'s light-speed-varying dispersion `E_walk_qua136`: `a = -g N (1 - v g^2) accel Norm qua136(mu, alpha, beta, g c, v g)` with `c^2 = 1 - g_c U`.
- Constructive pole separation near `v_g = cos(mu_2)`: for ANY `mu_1 < mu_2` in `(0, pi/2)`, ANY turn rules `(alpha_1, beta_1), (alpha_2, beta_2)`, and ANY `g_c != 0`, fixed-`v_g` mass independence fails at an explicit `v_g in (0, cos mu_2)` realized by `k_1, k_2 in (0, pi/2)`.
- At `g_c = 0` (`c = 1`) with rest WEP (`alpha + beta = tan mu`), any `beta != 0` violates fixed-`v_g` universality (`2 x 2` rational determinant `-6 / 625 != 0` forces `beta = 0`).
- Exact contrast with `E_walk_ck` where linear `k`-rescaling cancels `mu` at `beta = 0, alpha = tan mu`.
**Does not show:**
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/EquivalencePrincipleTurnRulesAndSpinStatistics, Reached/Quantum Completion And Moduli Inflation] is a top-down target specification (continuum GR/QFT/thermo template or.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/FCC12JeansDeuteronNucleusAndModuliInflation, Reached/Quantum Completion And Moduli Inflation] is a top-down target specification (continuum GR/QFT/thermo template or put-in.
**Rests on:** none (mathematics only)
-/

namespace Reached.QuantumCompletionAndModuliInflation

open Matrix BigOperators Filter Topology Set intervalIntegral
open scoped Topology
open Physics.SpaceTime.Core
open Physics.Particles.SpinorAndDirac
open Reached.FCCDiracWalk3D
open Reached.Why3Plus1SpinStatisticsAndEverettLoopholes
open Reached.EquivalencePrincipleTurnRulesAndSpinStatistics
open Reached.DiscreteCosmology
open Physics.Gravity.E10KasnerBilliard
open Physics.SpaceTime.E11E12ShiftAndDynamicalOrbifoldLeptogenesis
open Reached.FCC12JeansDeuteronNucleusAndModuliInflation

/-! ## §0. Shared Algebraic, Trigonometric, and Calculus Helpers -/

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma hasDerivAt_comp_val {f g : ℝ → ℝ} {x0 y0 f' g' : ℝ}
    (hf : HasDerivAt f f' y0) (hg : HasDerivAt g g' x0) (hgy : g x0 = y0) :
    HasDerivAt (fun s => f (g s)) (f' * g') x0 := by
  have hf' : HasDerivAt f f' (g x0) := by rw [hgy]; exact hf
  exact hf'.comp x0 hg

private lemma cos_pos_and_lt_one_of_Ioo {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi / 2) :
    0 < Real.cos θ ∧ Real.cos θ < 1 := by
  have hcpos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hpi⟩
  have hclt : Real.cos θ < 1 := by
    simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) h0
  exact ⟨hcpos, hclt⟩

private lemma sin_pos_and_lt_one_of_Ioo {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi / 2) :
    0 < Real.sin θ ∧ Real.sin θ < 1 := by
  have hspos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hslt : Real.sin θ < 1 := by
    have hc := (cos_pos_and_lt_one_of_Ioo h0 hpi).1
    have hsq : Real.sin θ ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    nlinarith
  exact ⟨hspos, hslt⟩

private lemma abs_cos_mul_cos_lt_one_Ioo {θ k : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi / 2) :
    |Real.cos θ * Real.cos k| < 1 := by
  obtain ⟨hcpos, hclt⟩ := cos_pos_and_lt_one_of_Ioo h0 hpi
  rw [abs_mul, abs_of_pos hcpos]
  calc Real.cos θ * |Real.cos k| ≤ Real.cos θ * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one k) hcpos.le
    _ = Real.cos θ := mul_one _
    _ < 1 := hclt


/-! ## §1. `CRY-103` (`QUA-136`): Fixed-`v_g` Mass-Dependence No-Go & `3D` `FCCDiracWalk3D` -/

/-- `QUA-136` (`MassAngleKnot`) light-speed-varying walk dispersion:
`sin^2 (E - phi) = sin^2 theta * cos^2 k + c2 * sin^2 k`, where `c2 = c^2 = 1 - g * U`. -/
noncomputable def E_walk_qua136 (th phi c2 k : ℝ) : ℝ :=
  phi + Real.arcsin (Real.sqrt (Real.sin th ^ 2 * Real.cos k ^ 2 + c2 * Real.sin k ^ 2))

/-- Comparison `k`-rescaled walk `phi + arccos(cos theta * cos(c * k))` (contrast only). -/
noncomputable def E_walk_ck (th phi c k : ℝ) : ℝ :=
  phi + Real.arccos (Real.cos th * Real.cos (c * k))

/-- Normalized fixed-`v_g` acceleration coefficient `-a(mu, v_g) / g_N` divided by `(1 - v_g^2)`
for `QUA-136` at `N(x_0) = 1`, `c2(x_0) = 1`, `theta'(x_0) = alpha * g_N`, `phi'(x_0) = beta * g_N`,
`(c2)'(x_0) = g_c * g_N` (`N = 1 - U`, `c^2 = 1 - g_c * U`). -/
noncomputable def accelNorm_qua136 (mu alpha beta g_c vg : ℝ) : ℝ :=
  alpha / Real.tan mu +
    beta * Real.sqrt (Real.cos mu ^ 2 - vg ^ 2) / Real.sin mu -
    (g_c / 2) * vg ^ 2 / (Real.cos mu ^ 2 - vg ^ 2)

/-- `3D` `FCCDiracWalk3D` axial energy `fccEnergyW4 r4 meff ![k1, 0, 0]`. -/
noncomputable def fccAxisEnergyW4 (r4 meff k1 : ℝ) : ℝ :=
  fccEnergyW4 r4 meff ![k1, 0, 0]

/-- `3D` `FCCDiracWalk3D` axial group velocity `dE / dk1` at `k = (k1, 0, 0)`. -/
noncomputable def fccAxisVgW4 (r4 m k1 : ℝ) : ℝ :=
  (Real.sin k1 * Real.cos k1 +
    (m + 16 * r4 * (1 - Real.cos k1) ^ 2) * (32 * r4 * (1 - Real.cos k1) * Real.sin k1)) /
    fccAxisEnergyW4 r4 m k1

/-- `3D` `FCCDiracWalk3D` normalized axial acceleration `a / (-gN)` for `m_eff(x) = m * N(x)`
at `N(x_0) = 1`, `N'(x_0) = g_N`. -/
noncomputable def fccAxisAccelNormW4 (r4 m k1 : ℝ) : ℝ :=
  let w := m + 16 * r4 * (1 - Real.cos k1) ^ 2
  let w' := 32 * r4 * (1 - Real.cos k1) * Real.sin k1
  let w'' := 32 * r4 * (Real.cos k1 * (1 - Real.cos k1) + Real.sin k1 ^ 2)
  let E := fccAxisEnergyW4 r4 m k1
  let vg := fccAxisVgW4 r4 m k1
  (m * w * (Real.cos (2 * k1) + w * w'' + w' ^ 2) - m * w' * E * vg) / E ^ 2

private lemma E_walk_qua136_eq_E_walk_phi (th phi k : ℝ)
    (hth0 : 0 < th) (hthpi : th < Real.pi / 2)
    (hk0 : -Real.pi / 2 < k) (hkpi : k < Real.pi / 2) :
    E_walk_qua136 th phi 1 k = E_walk_phi th phi k := by
  have hc_th : 0 < Real.cos th := (cos_pos_and_lt_one_of_Ioo hth0 hthpi).1
  have hc_k : 0 < Real.cos k := Real.cos_pos_of_mem_Ioo ⟨by linarith, hkpi⟩
  have hprod : 0 ≤ Real.cos th * Real.cos k := (mul_pos hc_th hc_k).le
  have htrig : 1 - (Real.cos th * Real.cos k) ^ 2 =
      Real.sin th ^ 2 * Real.cos k ^ 2 + 1 * Real.sin k ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq th
    have h2 := Real.sin_sq_add_cos_sq k
    nlinarith
  unfold E_walk_qua136 E_walk_phi E_walk
  rw [Real.arccos_eq_arcsin hprod, htrig]

private lemma qua136_D_bounds (th c2 k : ℝ)
    (hD0 : 0 < Real.sin th ^ 2 * Real.cos k ^ 2 + c2 * Real.sin k ^ 2)
    (hD1 : Real.sin th ^ 2 * Real.cos k ^ 2 + c2 * Real.sin k ^ 2 < 1) :
    Real.sqrt (Real.sin th ^ 2 * Real.cos k ^ 2 + c2 * Real.sin k ^ 2) ≠ -1 ∧
    Real.sqrt (Real.sin th ^ 2 * Real.cos k ^ 2 + c2 * Real.sin k ^ 2) ≠ 1 := by
  have hpos : 0 < Real.sqrt (Real.sin th ^ 2 * Real.cos k ^ 2 + c2 * Real.sin k ^ 2) :=
    Real.sqrt_pos.mpr hD0
  have hlt : Real.sqrt (Real.sin th ^ 2 * Real.cos k ^ 2 + c2 * Real.sin k ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]; simpa using hD1
  exact ⟨by linarith, hlt.ne⟩

private lemma E_walk_qua136_hasDerivAt_k (th phi c2 k : ℝ)
    (hD0 : 0 < Real.sin th ^ 2 * Real.cos k ^ 2 + c2 * Real.sin k ^ 2)
    (hD1 : Real.sin th ^ 2 * Real.cos k ^ 2 + c2 * Real.sin k ^ 2 < 1) :
    HasDerivAt (fun q => E_walk_qua136 th phi c2 q)
      ((c2 - Real.sin th ^ 2) * Real.sin k * Real.cos k /
        Real.sqrt ((Real.sin th ^ 2 * Real.cos k ^ 2 + c2 * Real.sin k ^ 2) *
          (1 - (Real.sin th ^ 2 * Real.cos k ^ 2 + c2 * Real.sin k ^ 2)))) k := by
  set D := Real.sin th ^ 2 * Real.cos k ^ 2 + c2 * Real.sin k ^ 2
  have hD_der : HasDerivAt (fun q => Real.sin th ^ 2 * Real.cos q ^ 2 + c2 * Real.sin q ^ 2)
      (2 * (c2 - Real.sin th ^ 2) * Real.sin k * Real.cos k) k := by
    have hc := ((hasDerivAt_id' k).cos.fun_pow 2).const_mul (Real.sin th ^ 2)
    have hs := ((hasDerivAt_id' k).sin.fun_pow 2).const_mul c2
    refine (hc.fun_add hs).congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have hS_der : HasDerivAt (fun q => Real.sqrt (Real.sin th ^ 2 * Real.cos q ^ 2 + c2 * Real.sin q ^ 2))
      ((2 * (c2 - Real.sin th ^ 2) * Real.sin k * Real.cos k) / (2 * Real.sqrt D)) k :=
    hD_der.sqrt hD0.ne'
  obtain ⟨hne1, hne2⟩ := qua136_D_bounds th c2 k hD0 hD1
  have harc : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - Real.sqrt D ^ 2)) (Real.sqrt D) :=
    Real.hasDerivAt_arcsin hne1 hne2
  have hcomp := (hasDerivAt_comp_val harc hS_der rfl).const_add phi
  have hfun : (fun q => phi + Real.arcsin (Real.sqrt (Real.sin th ^ 2 * Real.cos q ^ 2 + c2 * Real.sin q ^ 2))) =
      fun q => E_walk_qua136 th phi c2 q := rfl
  rw [hfun] at hcomp
  refine hcomp.congr_deriv ?_
  have hD_sq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD0.le
  have hS_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD0
  have h1mD_pos : 0 < Real.sqrt (1 - D) := Real.sqrt_pos.mpr (sub_pos.mpr hD1)
  rw [hD_sq, Real.sqrt_mul hD0.le]
  field_simp [hS_pos.ne', h1mD_pos.ne']

private lemma E_walk_qua136_deriv_k_of_one (th k : ℝ)
    (hth0 : 0 < th) (hthpi : th < Real.pi / 2) :
    HasDerivAt (fun q => Real.cos th * Real.sin q / Real.sqrt (1 - (Real.cos th * Real.cos q) ^ 2))
      (Real.cos th * Real.cos k * Real.sin th ^ 2 /
        (Real.sqrt (1 - (Real.cos th * Real.cos k) ^ 2)) ^ 3) k := by
  have hrad_pos : 0 < 1 - (Real.cos th * Real.cos k) ^ 2 := by
    have ha := abs_lt.mp (abs_cos_mul_cos_lt_one_Ioo (k := k) hth0 hthpi)
    nlinarith
  set S : ℝ → ℝ := fun q => Real.sqrt (1 - (Real.cos th * Real.cos q) ^ 2)
  have hS_pos : 0 < S k := Real.sqrt_pos.mpr hrad_pos
  have hS_sq : S k ^ 2 = 1 - (Real.cos th * Real.cos k) ^ 2 := Real.sq_sqrt hrad_pos.le
  have hnum : HasDerivAt (fun q => Real.cos th * Real.sin q) (Real.cos th * Real.cos k) k :=
    ((hasDerivAt_id' k).sin.const_mul (Real.cos th)).congr_deriv (by ring)
  have hrad : HasDerivAt (fun q => 1 - (Real.cos th * Real.cos q) ^ 2)
      (2 * Real.cos th ^ 2 * Real.cos k * Real.sin k) k := by
    have hinner : HasDerivAt (fun q => Real.cos th * Real.cos q) (-(Real.cos th * Real.sin k)) k :=
      ((hasDerivAt_id' k).cos.const_mul (Real.cos th)).congr_deriv (by ring)
    refine ((hasDerivAt_const k (1 : ℝ)).fun_sub (hinner.fun_pow 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have hden : HasDerivAt S (Real.cos th ^ 2 * Real.cos k * Real.sin k / S k) k := by
    refine (hrad.sqrt hrad_pos.ne').congr_deriv ?_
    change (2 * Real.cos th ^ 2 * Real.cos k * Real.sin k) / (2 * S k) = _
    field_simp [hS_pos.ne']
  refine (hnum.fun_div hden hS_pos.ne').congr_deriv ?_
  have htrig : 1 - (Real.cos th * Real.cos k) ^ 2 - Real.cos th ^ 2 * Real.sin k ^ 2 =
      Real.sin th ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq th
    have h2 := Real.sin_sq_add_cos_sq k
    nlinarith
  change (Real.cos th * Real.cos k * S k -
      Real.cos th * Real.sin k * (Real.cos th ^ 2 * Real.cos k * Real.sin k / S k)) / S k ^ 2 =
    Real.cos th * Real.cos k * Real.sin th ^ 2 / S k ^ 3
  field_simp [hS_pos.ne']
  rw [hS_sq]
  linear_combination Real.cos th * Real.cos k * htrig

set_option maxHeartbeats 400000 in
private lemma E_walk_qua136_exact_accel_at_vg
    (th phi c2 : ℝ → ℝ) (x0 gN alpha beta g_c k : ℝ)
    (hth0 : 0 < th x0) (hthpi : th x0 < Real.pi / 2)
    (hc20 : c2 x0 = 1) (hk0 : -Real.pi / 2 < k) (hkpi : k < Real.pi / 2)
    (hthD : HasDerivAt th (alpha * gN) x0)
    (hphiD : HasDerivAt phi (beta * gN) x0)
    (hc2D : HasDerivAt c2 (g_c * gN) x0) :
    let mu := th x0
    let S := Real.sqrt (1 - (Real.cos mu * Real.cos k) ^ 2)
    let vg := Real.cos mu * Real.sin k / S
    vg ^ 2 < Real.cos mu ^ 2 ∧
    vg ^ 2 < 1 ∧
    (deriv (fun u => deriv (fun q => E_walk_qua136 (th u) (phi u) (c2 u) q) k) x0) *
      (deriv (fun q => E_walk_qua136 (th x0) (phi x0) (c2 x0) q) k) -
    (deriv (fun q => deriv (fun q' => E_walk_qua136 (th x0) (phi x0) (c2 x0) q') q) k) *
      (deriv (fun u => E_walk_qua136 (th u) (phi u) (c2 u) k) x0) =
      -gN * (1 - vg ^ 2) * accelNorm_qua136 mu alpha beta g_c vg := by
  intro mu S vg
  have hc_mu : 0 < Real.cos mu := (cos_pos_and_lt_one_of_Ioo hth0 hthpi).1
  have hs_mu : 0 < Real.sin mu := (sin_pos_and_lt_one_of_Ioo hth0 hthpi).1
  have hc_k : 0 < Real.cos k := Real.cos_pos_of_mem_Ioo ⟨by linarith, hkpi⟩
  have hS_sq_pos : 0 < 1 - (Real.cos mu * Real.cos k) ^ 2 := by
    have ha := abs_lt.mp (abs_cos_mul_cos_lt_one_Ioo (k := k) hth0 hthpi)
    nlinarith
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hS_sq_pos
  have hS_sq : S ^ 2 = 1 - (Real.cos mu * Real.cos k) ^ 2 := Real.sq_sqrt hS_sq_pos.le
  have hD_eq : Real.sin mu ^ 2 * Real.cos k ^ 2 + c2 x0 * Real.sin k ^ 2 = S ^ 2 := by
    rw [hc20, hS_sq]
    have h1 := Real.sin_sq_add_cos_sq mu
    have h2 := Real.sin_sq_add_cos_sq k
    nlinarith
  have hD0_pos : 0 < Real.sin mu ^ 2 * Real.cos k ^ 2 + c2 x0 * Real.sin k ^ 2 := by
    rw [hD_eq]; exact sq_pos_of_pos hS_pos
  have hD0_lt1 : Real.sin mu ^ 2 * Real.cos k ^ 2 + c2 x0 * Real.sin k ^ 2 < 1 := by
    rw [hD_eq, hS_sq]
    have hc_prod : 0 < (Real.cos mu * Real.cos k) ^ 2 := sq_pos_of_pos (mul_pos hc_mu hc_k)
    linarith
  have hC_eq : Real.sqrt (1 - (Real.sin mu ^ 2 * Real.cos k ^ 2 + c2 x0 * Real.sin k ^ 2)) =
      Real.cos mu * Real.cos k := by
    rw [hD_eq, hS_sq, sub_sub_cancel, Real.sqrt_sq (mul_pos hc_mu hc_k).le]
  have hd_k_val : deriv (fun q => E_walk_qua136 (th x0) (phi x0) (c2 x0) q) k = vg := by
    have hdk := E_walk_qua136_hasDerivAt_k (th x0) (phi x0) (c2 x0) k hD0_pos hD0_lt1
    rw [hdk.deriv, Real.sqrt_mul hD0_pos.le, hC_eq,
      show Real.sqrt (Real.sin mu ^ 2 * Real.cos k ^ 2 + c2 x0 * Real.sin k ^ 2) = S by
        rw [hD_eq, Real.sqrt_sq hS_pos.le], hc20]
    have h1m : 1 - Real.sin mu ^ 2 = Real.cos mu ^ 2 := by linarith [Real.sin_sq_add_cos_sq mu]
    rw [h1m]
    dsimp only [vg]
    field_simp [hc_mu.ne', hc_k.ne', hS_pos.ne']
  have hd_kk_val : deriv (fun q => deriv (fun q' => E_walk_qua136 (th x0) (phi x0) (c2 x0) q') q) k =
      Real.cos mu * Real.cos k * Real.sin mu ^ 2 / S ^ 3 := by
    have hev_fn : (fun q => deriv (fun q' => E_walk_qua136 (th x0) (phi x0) (c2 x0) q') q) =ᶠ[𝓝 k]
        (fun q => Real.cos mu * Real.sin q / Real.sqrt (1 - (Real.cos mu * Real.cos q) ^ 2)) := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds hk0 hkpi) fun q hq => ?_
      have hev_inner : (fun q' => E_walk_qua136 (th x0) (phi x0) (c2 x0) q') =ᶠ[𝓝 q]
          (fun q' => E_walk_phi mu (phi x0) q') := by
        refine Filter.eventually_of_mem (Ioo_mem_nhds hq.1 hq.2) fun q' hq' => ?_
        rw [hc20]
        exact E_walk_qua136_eq_E_walk_phi mu (phi x0) q' hth0 hthpi hq'.1 hq'.2
      have hderiv_eq := hev_inner.deriv_eq
      have hdq : HasDerivAt (fun q' => E_walk_phi mu (phi x0) q')
          (Real.cos mu * Real.sin q / Real.sqrt (1 - (Real.cos mu * Real.cos q) ^ 2)) q := by
        have harc : HasDerivAt Real.arccos
            (-(1 / Real.sqrt (1 - (Real.cos mu * Real.cos q) ^ 2))) (Real.cos mu * Real.cos q) := by
          have ha := abs_lt.mp (abs_cos_mul_cos_lt_one_Ioo (k := q) hth0 hthpi)
          exact Real.hasDerivAt_arccos (by linarith) (by linarith)
        have hcos : HasDerivAt (fun q' => Real.cos mu * Real.cos q') (-(Real.cos mu * Real.sin q)) q :=
          ((hasDerivAt_id' q).cos.const_mul (Real.cos mu)).congr_deriv (by ring)
        have hcomp := (hasDerivAt_comp_val harc hcos rfl).const_add (phi x0)
        refine hcomp.congr_deriv ?_
        ring
      dsimp only
      rw [hderiv_eq, hdq.deriv]
    exact ((E_walk_qua136_deriv_k_of_one mu k hth0 hthpi).congr_of_eventuallyEq hev_fn).deriv
  set D_u : ℝ → ℝ := fun u => Real.sin (th u) ^ 2 * Real.cos k ^ 2 + c2 u * Real.sin k ^ 2
  have hD_u_der : HasDerivAt D_u
      (2 * Real.sin mu * Real.cos mu * Real.cos k ^ 2 * (alpha * gN) + (g_c * gN) * Real.sin k ^ 2) x0 := by
    have hs1 : HasDerivAt (fun u => Real.sin (th u)) (Real.cos mu * (alpha * gN)) x0 :=
      (hthD.sin).congr_deriv (by ring)
    have hs2 := (hs1.fun_pow 2).mul_const (Real.cos k ^ 2)
    have hc2s := hc2D.mul_const (Real.sin k ^ 2)
    refine (hs2.fun_add hc2s).congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have hd_x_val : deriv (fun u => E_walk_qua136 (th u) (phi u) (c2 u) k) x0 =
      beta * gN + (2 * Real.sin mu * Real.cos mu * Real.cos k ^ 2 * (alpha * gN) +
        (g_c * gN) * Real.sin k ^ 2) / (2 * S * (Real.cos mu * Real.cos k)) := by
    have hS_der := hD_u_der.sqrt hD0_pos.ne'
    obtain ⟨hne1, hne2⟩ := qua136_D_bounds mu (c2 x0) k hD0_pos hD0_lt1
    have harc : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - Real.sqrt (D_u x0) ^ 2)) (Real.sqrt (D_u x0)) :=
      Real.hasDerivAt_arcsin hne1 hne2
    have htot := hphiD.fun_add (hasDerivAt_comp_val harc hS_der rfl)
    refine (htot.congr_deriv ?_).deriv
    have hD_sq : Real.sqrt (D_u x0) ^ 2 = D_u x0 := Real.sq_sqrt hD0_pos.le
    have hS_u0 : Real.sqrt (D_u x0) = S := by rw [show D_u x0 = S ^ 2 from hD_eq, Real.sqrt_sq hS_pos.le]
    rw [hD_sq, hC_eq, hS_u0]
    ring
  have hd_xk_val : deriv (fun u => deriv (fun q => E_walk_qua136 (th u) (phi u) (c2 u) q) k) x0 =
      ((g_c * gN - 2 * Real.sin mu * Real.cos mu * (alpha * gN)) * Real.sin k * Real.cos k * (S * (Real.cos mu * Real.cos k)) -
        (Real.cos mu ^ 2 * Real.sin k * Real.cos k) *
          ((1 - 2 * S ^ 2) * (2 * Real.sin mu * Real.cos mu * Real.cos k ^ 2 * (alpha * gN) +
            (g_c * gN) * Real.sin k ^ 2) / (2 * S * (Real.cos mu * Real.cos k)))) /
        (S * (Real.cos mu * Real.cos k)) ^ 2 := by
    have hev_u : (fun u => deriv (fun q => E_walk_qua136 (th u) (phi u) (c2 u) q) k) =ᶠ[𝓝 x0]
        (fun u => (c2 u - Real.sin (th u) ^ 2) * Real.sin k * Real.cos k /
          Real.sqrt (D_u u * (1 - D_u u))) := by
      have hcontD : ContinuousAt D_u x0 := hD_u_der.continuousAt
      have hmem : ∀ᶠ u in 𝓝 x0, D_u u ∈ Set.Ioo 0 1 :=
        hcontD.eventually (Ioo_mem_nhds hD0_pos hD0_lt1)
      exact hmem.mono fun u hu => (E_walk_qua136_hasDerivAt_k (th u) (phi u) (c2 u) k hu.1 hu.2).deriv
    have hnum : HasDerivAt (fun u => (c2 u - Real.sin (th u) ^ 2) * Real.sin k * Real.cos k)
        ((g_c * gN - 2 * Real.sin mu * Real.cos mu * (alpha * gN)) * Real.sin k * Real.cos k) x0 := by
      have hs1 : HasDerivAt (fun u => Real.sin (th u)) (Real.cos mu * (alpha * gN)) x0 :=
        (hthD.sin).congr_deriv (by ring)
      refine (((hc2D.fun_sub (hs1.fun_pow 2)).mul_const (Real.sin k)).mul_const (Real.cos k)).congr_deriv ?_
      simp only [Nat.cast_ofNat]
      ring
    have hP : HasDerivAt (fun u => D_u u * (1 - D_u u))
        ((1 - 2 * D_u x0) * (2 * Real.sin mu * Real.cos mu * Real.cos k ^ 2 * (alpha * gN) +
          (g_c * gN) * Real.sin k ^ 2)) x0 := by
      have h1m := (hasDerivAt_const x0 (1 : ℝ)).fun_sub hD_u_der
      refine (hD_u_der.fun_mul h1m).congr_deriv ?_
      ring
    have hP0_pos : 0 < D_u x0 * (1 - D_u x0) := mul_pos hD0_pos (sub_pos.mpr hD0_lt1)
    have hden := hP.sqrt hP0_pos.ne'
    have hq := (hnum.fun_div hden (Real.sqrt_pos.mpr hP0_pos).ne').congr_of_eventuallyEq hev_u
    refine (hq.congr_deriv ?_).deriv
    have hrtP0 : Real.sqrt (D_u x0 * (1 - D_u x0)) = S * (Real.cos mu * Real.cos k) := by
      dsimp only [D_u]
      rw [Real.sqrt_mul hD0_pos.le, hC_eq, hD_eq, Real.sqrt_sq hS_pos.le]
    have hN10 : c2 x0 - Real.sin mu ^ 2 = Real.cos mu ^ 2 := by
      rw [hc20]; linarith [Real.sin_sq_add_cos_sq mu]
    dsimp only [D_u] at hrtP0 ⊢
    rw [hrtP0, hN10, hD_eq]
    ring
  have h1mvg : 1 - vg ^ 2 = Real.sin mu ^ 2 / S ^ 2 := by
    dsimp only [vg]; rw [div_pow]; field_simp [hS_pos.ne']; rw [hS_sq]
    have h1 := Real.sin_sq_add_cos_sq mu; have h2 := Real.sin_sq_add_cos_sq k; nlinarith
  have hcmv_eq : Real.cos mu ^ 2 - vg ^ 2 = (Real.cos mu * Real.cos k * Real.sin mu / S) ^ 2 := by
    dsimp only [vg]; rw [div_pow, div_pow]; field_simp [hS_pos.ne']; rw [hS_sq]
    have h1 := Real.sin_sq_add_cos_sq mu; have h2 := Real.sin_sq_add_cos_sq k; nlinarith
  have hcmv_pos : 0 < Real.cos mu ^ 2 - vg ^ 2 := by
    rw [hcmv_eq]; exact sq_pos_of_pos (div_pos (mul_pos (mul_pos hc_mu hc_k) hs_mu) hS_pos)
  have h1mvg_pos : 0 < 1 - vg ^ 2 := by rw [h1mvg]; positivity
  refine ⟨by linarith, by linarith, ?_⟩
  have hrt_cmv : Real.sqrt (Real.cos mu ^ 2 - vg ^ 2) = Real.cos mu * Real.cos k * Real.sin mu / S := by
    rw [hcmv_eq, Real.sqrt_sq (div_pos (mul_pos (mul_pos hc_mu hc_k) hs_mu) hS_pos).le]
  have hRHS_eq : -gN * (1 - vg ^ 2) * accelNorm_qua136 mu alpha beta g_c vg =
      (-2 * gN * alpha * Real.cos mu * Real.sin mu * S ^ 2 * Real.cos k ^ 2 +
        gN * g_c * Real.sin k ^ 2 * S ^ 2) / (2 * S ^ 4 * Real.cos k ^ 2) +
        (-gN * beta * Real.cos mu * Real.cos k * Real.sin mu ^ 2 / S ^ 3) := by
    unfold accelNorm_qua136
    rw [h1mvg, hrt_cmv, hcmv_eq, Real.tan_eq_sin_div_cos]
    dsimp only [vg]
    field_simp [hS_pos.ne', hc_mu.ne', hc_k.ne', hs_mu.ne']
    ring
  have hnum_id :
      ((g_c * gN - 2 * Real.sin mu * Real.cos mu * (alpha * gN)) * Real.sin k ^ 2 * Real.cos k ^ 2 * (2 * S ^ 2) -
        Real.sin k ^ 2 * (1 - 2 * S ^ 2) *
          (2 * Real.sin mu * Real.cos mu * Real.cos k ^ 2 * (alpha * gN) + g_c * gN * Real.sin k ^ 2) -
        Real.sin mu ^ 2 * Real.cos k ^ 2 *
          (2 * Real.sin mu * Real.cos mu * Real.cos k ^ 2 * (alpha * gN) + g_c * gN * Real.sin k ^ 2)) =
      (-2 * gN * alpha * Real.cos mu * Real.sin mu * S ^ 2 * Real.cos k ^ 2 +
        gN * g_c * Real.sin k ^ 2 * S ^ 2) := by
    have h1 : Real.sin mu ^ 2 + Real.cos mu ^ 2 = 1 := Real.sin_sq_add_cos_sq mu
    have h2 : Real.sin k ^ 2 + Real.cos k ^ 2 = 1 := Real.sin_sq_add_cos_sq k
    rw [hS_sq]
    linear_combination
      (-(g_c * gN * Real.sin k ^ 2 * Real.cos k ^ 2) -
        2 * (alpha * gN * Real.sin mu * Real.cos mu * Real.cos k ^ 4)) * h1 +
      (g_c * gN * Real.sin k ^ 2 - 2 * (g_c * gN * Real.cos mu ^ 2 * Real.sin k ^ 2 * Real.cos k ^ 2) -
        2 * (alpha * gN * Real.sin mu * Real.cos mu * Real.cos k ^ 2)) * h2
  rw [hd_xk_val, hd_k_val, hd_kk_val, hd_x_val, hRHS_eq]
  dsimp only [vg]
  calc (((g_c * gN - 2 * Real.sin mu * Real.cos mu * (alpha * gN)) * Real.sin k * Real.cos k *
            (S * (Real.cos mu * Real.cos k)) -
          Real.cos mu ^ 2 * Real.sin k * Real.cos k *
            ((1 - 2 * S ^ 2) * (2 * Real.sin mu * Real.cos mu * Real.cos k ^ 2 * (alpha * gN) +
              g_c * gN * Real.sin k ^ 2) / (2 * S * (Real.cos mu * Real.cos k)))) /
          (S * (Real.cos mu * Real.cos k)) ^ 2 * (Real.cos mu * Real.sin k / S) -
        Real.cos mu * Real.cos k * Real.sin mu ^ 2 / S ^ 3 *
          (beta * gN + (2 * Real.sin mu * Real.cos mu * Real.cos k ^ 2 * (alpha * gN) +
            g_c * gN * Real.sin k ^ 2) / (2 * S * (Real.cos mu * Real.cos k))))
      = ((g_c * gN - 2 * Real.sin mu * Real.cos mu * (alpha * gN)) * Real.sin k ^ 2 * Real.cos k ^ 2 * (2 * S ^ 2) -
          Real.sin k ^ 2 * (1 - 2 * S ^ 2) *
            (2 * Real.sin mu * Real.cos mu * Real.cos k ^ 2 * (alpha * gN) + g_c * gN * Real.sin k ^ 2) -
          Real.sin mu ^ 2 * Real.cos k ^ 2 *
            (2 * Real.sin mu * Real.cos mu * Real.cos k ^ 2 * (alpha * gN) + g_c * gN * Real.sin k ^ 2)) /
          (2 * S ^ 4 * Real.cos k ^ 2) +
        (-gN * beta * Real.cos mu * Real.cos k * Real.sin mu ^ 2 / S ^ 3) := by
          field_simp [hS_pos.ne', hc_mu.ne', hc_k.ne']
          ring
    _ = _ := by rw [hnum_id]

private lemma qua136_vg_realized_by_k (mu vg : ℝ) (hmu0 : 0 < mu) (hmupi : mu < Real.pi / 2)
    (hvg0 : 0 < vg) (hvg_lt : vg < Real.cos mu) :
    ∃ k ∈ Set.Ioo 0 (Real.pi / 2),
      Real.cos mu * Real.sin k / Real.sqrt (1 - (Real.cos mu * Real.cos k) ^ 2) = vg := by
  have hc_mu : 0 < Real.cos mu := (cos_pos_and_lt_one_of_Ioo hmu0 hmupi).1
  have hs_mu : 0 < Real.sin mu := (sin_pos_and_lt_one_of_Ioo hmu0 hmupi).1
  have h1mv_pos : 0 < 1 - vg ^ 2 := by
    have hc_lt1 := (cos_pos_and_lt_one_of_Ioo hmu0 hmupi).2
    nlinarith
  have hden_pos : 0 < Real.cos mu * Real.sqrt (1 - vg ^ 2) :=
    mul_pos hc_mu (Real.sqrt_pos.mpr h1mv_pos)
  set s : ℝ := vg * Real.sin mu / (Real.cos mu * Real.sqrt (1 - vg ^ 2))
  have hs_pos : 0 < s := div_pos (mul_pos hvg0 hs_mu) hden_pos
  have hs_lt1 : s < 1 := by
    rw [div_lt_one hden_pos]
    have hsq : (vg * Real.sin mu) ^ 2 < (Real.cos mu * Real.sqrt (1 - vg ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt h1mv_pos.le]
      have h1 : Real.sin mu ^ 2 = 1 - Real.cos mu ^ 2 := by linarith [Real.sin_sq_add_cos_sq mu]
      rw [h1]
      nlinarith
    nlinarith
  refine ⟨Real.arcsin s, ⟨Real.arcsin_pos.mpr hs_pos, Real.arcsin_lt_pi_div_two.mpr hs_lt1⟩, ?_⟩
  have hsin_k : Real.sin (Real.arcsin s) = s := Real.sin_arcsin (by linarith) hs_lt1.le
  have hcos_k_sq : Real.cos (Real.arcsin s) ^ 2 = 1 - s ^ 2 := by
    have hsq := Real.sin_sq_add_cos_sq (Real.arcsin s)
    rw [hsin_k] at hsq
    linarith
  have hS_sq : 1 - (Real.cos mu * Real.cos (Real.arcsin s)) ^ 2 =
      (Real.sin mu / Real.sqrt (1 - vg ^ 2)) ^ 2 := by
    rw [mul_pow, hcos_k_sq]
    dsimp only [s]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt h1mv_pos.le, div_pow, Real.sq_sqrt h1mv_pos.le]
    field_simp [hc_mu.ne', h1mv_pos.ne']
    rw [show Real.sin mu ^ 2 = 1 - Real.cos mu ^ 2 by linarith [Real.sin_sq_add_cos_sq mu]]
    ring
  have hS_eq : Real.sqrt (1 - (Real.cos mu * Real.cos (Real.arcsin s)) ^ 2) =
      Real.sin mu / Real.sqrt (1 - vg ^ 2) := by
    rw [hS_sq, Real.sqrt_sq (div_pos hs_mu (Real.sqrt_pos.mpr h1mv_pos)).le]
  rw [hsin_k, hS_eq]
  dsimp only [s]
  field_simp [hc_mu.ne', hs_mu.ne', (Real.sqrt_pos.mpr h1mv_pos).ne']

private lemma qua136_rest_wep_and_fixed_vg_nogo_g_nonzero :
    (∀ mu alpha beta g_c : ℝ, 0 < mu → mu < Real.pi / 2 →
      (accelNorm_qua136 mu alpha beta g_c 0 = 1 ↔ alpha + beta = Real.tan mu)) ∧
    (∀ mu1 mu2 alpha1 beta1 alpha2 beta2 g_c : ℝ,
      0 < mu1 → mu1 < mu2 → mu2 < Real.pi / 2 → g_c ≠ 0 →
      ∃ vg ∈ Set.Ioo 0 (Real.cos mu2),
        (∃ k1 ∈ Set.Ioo 0 (Real.pi / 2),
          Real.cos mu1 * Real.sin k1 / Real.sqrt (1 - (Real.cos mu1 * Real.cos k1) ^ 2) = vg) ∧
        (∃ k2 ∈ Set.Ioo 0 (Real.pi / 2),
          Real.cos mu2 * Real.sin k2 / Real.sqrt (1 - (Real.cos mu2 * Real.cos k2) ^ 2) = vg) ∧
        accelNorm_qua136 mu1 alpha1 beta1 g_c vg ≠ accelNorm_qua136 mu2 alpha2 beta2 g_c vg) := by
  constructor
  · intro mu alpha beta g_c h0 hpi
    have hc := (cos_pos_and_lt_one_of_Ioo h0 hpi).1
    have hs := (sin_pos_and_lt_one_of_Ioo h0 hpi).1
    have ht : 0 < Real.tan mu := Real.tan_pos_of_pos_of_lt_pi_div_two h0 hpi
    unfold accelNorm_qua136
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_zero,
      zero_div, Real.sqrt_sq hc.le]
    rw [Real.tan_eq_sin_div_cos]
    have hsum : alpha / (Real.sin mu / Real.cos mu) + beta * Real.cos mu / Real.sin mu =
        (alpha + beta) / (Real.sin mu / Real.cos mu) := by
      field_simp [hs.ne', hc.ne']
    rw [hsum, div_eq_one_iff_eq (by rw [← Real.tan_eq_sin_div_cos]; exact ht.ne')]
  · intro mu1 mu2 alpha1 beta1 alpha2 beta2 g_c h1 h12 h2 hgc
    have hc1 : 0 < Real.cos mu1 := (cos_pos_and_lt_one_of_Ioo h1 (lt_trans h12 h2)).1
    have hc2 : 0 < Real.cos mu2 := (cos_pos_and_lt_one_of_Ioo (lt_trans h1 h12) h2).1
    have hc2_lt_c1 : Real.cos mu2 < Real.cos mu1 :=
      Real.cos_lt_cos_of_nonneg_of_le_pi h1.le (by linarith) h12
    have hdiff_pos : 0 < Real.cos mu1 ^ 2 - Real.cos mu2 ^ 2 := by nlinarith
    set B1 : ℝ := |alpha1 / Real.tan mu1| + |beta1 / Real.sin mu1| +
        (|g_c| / 2) / (Real.cos mu1 ^ 2 - Real.cos mu2 ^ 2)
    set M2 : ℝ := |alpha2 / Real.tan mu2| + |beta2 / Real.sin mu2|
    set D : ℝ := B1 + M2 + |g_c| / 2 + 1
    have hD_pos : 0 < D := by positivity
    have hgc2_pos : 0 < |g_c| / 2 := div_pos (abs_pos.mpr hgc) two_pos
    have hD_gt : |g_c| / 2 < D := by dsimp only [D]; linarith [show 0 ≤ B1 + M2 by positivity]
    set delta : ℝ := (|g_c| / 2 * Real.cos mu2 ^ 2) / D
    have hdelta_pos : 0 < delta := div_pos (mul_pos hgc2_pos (sq_pos_of_pos hc2)) hD_pos
    have hdelta_lt : delta < Real.cos mu2 ^ 2 := by
      dsimp only [delta]
      rw [div_lt_iff₀ hD_pos]
      nlinarith [sq_pos_of_pos hc2]
    set vg : ℝ := Real.sqrt (Real.cos mu2 ^ 2 - delta)
    have hvg_pos : 0 < vg := Real.sqrt_pos.mpr (sub_pos.mpr hdelta_lt)
    have hvg_sq : vg ^ 2 = Real.cos mu2 ^ 2 - delta := Real.sq_sqrt (sub_pos.mpr hdelta_lt).le
    have hvg_lt : vg < Real.cos mu2 := by
      have : vg ^ 2 < Real.cos mu2 ^ 2 := by linarith
      nlinarith
    have hvg_lt1 : vg < Real.cos mu1 := lt_trans hvg_lt hc2_lt_c1
    refine ⟨vg, ⟨hvg_pos, hvg_lt⟩,
      qua136_vg_realized_by_k mu1 vg h1 (lt_trans h12 h2) hvg_pos hvg_lt1,
      qua136_vg_realized_by_k mu2 vg (lt_trans h1 h12) h2 hvg_pos hvg_lt, ?_⟩
    have h1_bound : |accelNorm_qua136 mu1 alpha1 beta1 g_c vg| ≤ B1 := by
      unfold accelNorm_qua136
      have hc1v_ge : Real.cos mu1 ^ 2 - Real.cos mu2 ^ 2 ≤ Real.cos mu1 ^ 2 - vg ^ 2 := by
        nlinarith
      have hrt1_le : Real.sqrt (Real.cos mu1 ^ 2 - vg ^ 2) ≤ 1 := by
        have hc1_le : Real.cos mu1 ≤ 1 := Real.cos_le_one mu1
        rw [Real.sqrt_le_one]
        nlinarith [sq_nonneg vg]
      have hterm2 : |beta1 * Real.sqrt (Real.cos mu1 ^ 2 - vg ^ 2) / Real.sin mu1| ≤ |beta1 / Real.sin mu1| := by
        rw [show beta1 * Real.sqrt (Real.cos mu1 ^ 2 - vg ^ 2) / Real.sin mu1 =
            (beta1 / Real.sin mu1) * Real.sqrt (Real.cos mu1 ^ 2 - vg ^ 2) by ring,
          abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_of_le_one_right (abs_nonneg _) hrt1_le
      have hterm3 : |(g_c / 2) * vg ^ 2 / (Real.cos mu1 ^ 2 - vg ^ 2)| ≤
          (|g_c| / 2) / (Real.cos mu1 ^ 2 - Real.cos mu2 ^ 2) := by
        have hvg2_le : vg ^ 2 ≤ 1 := by nlinarith [(cos_pos_and_lt_one_of_Ioo (lt_trans h1 h12) h2).2]
        have hc1v_pos : 0 < Real.cos mu1 ^ 2 - vg ^ 2 := lt_of_lt_of_le hdiff_pos hc1v_ge
        rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg vg), abs_of_pos hc1v_pos,
          abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc (|g_c| / 2) * vg ^ 2 / (Real.cos mu1 ^ 2 - vg ^ 2)
            ≤ (|g_c| / 2) * 1 / (Real.cos mu1 ^ 2 - vg ^ 2) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvg2_le (by positivity)) hc1v_pos.le
          _ ≤ (|g_c| / 2) / (Real.cos mu1 ^ 2 - Real.cos mu2 ^ 2) := by
              rw [mul_one]
              exact div_le_div_of_nonneg_left (by positivity) hdiff_pos hc1v_ge
      calc |alpha1 / Real.tan mu1 + beta1 * Real.sqrt (Real.cos mu1 ^ 2 - vg ^ 2) / Real.sin mu1 -
              (g_c / 2) * vg ^ 2 / (Real.cos mu1 ^ 2 - vg ^ 2)|
          ≤ |alpha1 / Real.tan mu1 + beta1 * Real.sqrt (Real.cos mu1 ^ 2 - vg ^ 2) / Real.sin mu1| +
              |(g_c / 2) * vg ^ 2 / (Real.cos mu1 ^ 2 - vg ^ 2)| := abs_sub _ _
        _ ≤ |alpha1 / Real.tan mu1| + |beta1 * Real.sqrt (Real.cos mu1 ^ 2 - vg ^ 2) / Real.sin mu1| +
              |(g_c / 2) * vg ^ 2 / (Real.cos mu1 ^ 2 - vg ^ 2)| := by
              linarith [abs_add_le (alpha1 / Real.tan mu1)
                (beta1 * Real.sqrt (Real.cos mu1 ^ 2 - vg ^ 2) / Real.sin mu1)]
        _ ≤ B1 := by linarith
    have h2_bound : B1 + 1 ≤ |accelNorm_qua136 mu2 alpha2 beta2 g_c vg| := by
      unfold accelNorm_qua136
      have hc2v_eq : Real.cos mu2 ^ 2 - vg ^ 2 = delta := by linarith [hvg_sq]
      rw [hc2v_eq]
      have hrt2_le : Real.sqrt delta ≤ 1 := by
        have hc2_le : Real.cos mu2 ≤ 1 := Real.cos_le_one mu2
        rw [Real.sqrt_le_one]
        nlinarith [sq_nonneg vg]
      have hm2_le : |alpha2 / Real.tan mu2 + beta2 * Real.sqrt delta / Real.sin mu2| ≤ M2 := by
        have htb : |beta2 * Real.sqrt delta / Real.sin mu2| ≤ |beta2 / Real.sin mu2| := by
          rw [show beta2 * Real.sqrt delta / Real.sin mu2 = (beta2 / Real.sin mu2) * Real.sqrt delta by ring,
            abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact mul_le_of_le_one_right (abs_nonneg _) hrt2_le
        calc |alpha2 / Real.tan mu2 + beta2 * Real.sqrt delta / Real.sin mu2|
            ≤ |alpha2 / Real.tan mu2| + |beta2 * Real.sqrt delta / Real.sin mu2| := abs_add_le _ _
          _ ≤ M2 := by linarith
      have hpole : |(g_c / 2) * vg ^ 2 / delta| = B1 + M2 + 1 := by
        rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg vg), abs_of_pos hdelta_pos,
          abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), hvg_sq]
        have hD_sub : D - |g_c| / 2 = B1 + M2 + 1 := by dsimp only [D]; ring
        have hnum_eq : |g_c| / 2 * (Real.cos mu2 ^ 2 - delta) = delta * (D - |g_c| / 2) := by
          dsimp only [delta]
          field_simp [hD_pos.ne']
        rw [hnum_eq, hD_sub, mul_div_cancel_left₀ _ hdelta_pos.ne']
      have hrev : |(g_c / 2) * vg ^ 2 / delta| -
            |alpha2 / Real.tan mu2 + beta2 * Real.sqrt delta / Real.sin mu2| ≤
          |alpha2 / Real.tan mu2 + beta2 * Real.sqrt delta / Real.sin mu2 -
            (g_c / 2) * vg ^ 2 / delta| := by
        have htri := abs_add_le (alpha2 / Real.tan mu2 + beta2 * Real.sqrt delta / Real.sin mu2 -
            (g_c / 2) * vg ^ 2 / delta) (-(alpha2 / Real.tan mu2 + beta2 * Real.sqrt delta / Real.sin mu2))
        have hcancel : (alpha2 / Real.tan mu2 + beta2 * Real.sqrt delta / Real.sin mu2 -
              (g_c / 2) * vg ^ 2 / delta) +
            (-(alpha2 / Real.tan mu2 + beta2 * Real.sqrt delta / Real.sin mu2)) =
            -((g_c / 2) * vg ^ 2 / delta) := by ring
        rw [hcancel, abs_neg, abs_neg] at htri
        linarith
      linarith
    intro heq
    rw [heq] at h1_bound
    linarith

private lemma qua136_g_zero_beta_nonzero_nogo :
    (∀ mu beta vg : ℝ, 0 < mu → mu < Real.pi / 2 → vg ^ 2 ≤ Real.cos mu ^ 2 →
      accelNorm_qua136 mu (Real.tan mu - beta) beta 0 vg =
        1 + (beta / Real.sin mu) * (Real.sqrt (Real.cos mu ^ 2 - vg ^ 2) - Real.cos mu)) ∧
    (∀ mu beta vg : ℝ, 0 < mu → mu < Real.pi / 2 → vg ≠ 0 → vg ^ 2 ≤ Real.cos mu ^ 2 →
      beta ≠ 0 → accelNorm_qua136 mu (Real.tan mu - beta) beta 0 vg ≠ 1) ∧
    (let mu1 := Real.arccos (87 / 100)
     let mu2 := Real.arccos (65 / 100)
     mu1 ∈ Set.Ioo 0 (Real.pi / 2) ∧ mu2 ∈ Set.Ioo 0 (Real.pi / 2) ∧ mu1 < mu2 ∧
     ∀ b1 b2 : ℝ,
       accelNorm_qua136 mu1 (Real.tan mu1 - b1) b1 0 (3 / 5) =
         accelNorm_qua136 mu2 (Real.tan mu2 - b2) b2 0 (3 / 5) →
       accelNorm_qua136 mu1 (Real.tan mu1 - b1) b1 0 (63 / 100) =
         accelNorm_qua136 mu2 (Real.tan mu2 - b2) b2 0 (63 / 100) →
       b1 = 0 ∧ b2 = 0) := by
  have hform : ∀ mu beta vg : ℝ, 0 < mu → mu < Real.pi / 2 → vg ^ 2 ≤ Real.cos mu ^ 2 →
      accelNorm_qua136 mu (Real.tan mu - beta) beta 0 vg =
        1 + (beta / Real.sin mu) * (Real.sqrt (Real.cos mu ^ 2 - vg ^ 2) - Real.cos mu) := by
    intro mu beta vg h0 hpi _
    have hc := (cos_pos_and_lt_one_of_Ioo h0 hpi).1
    have hs := (sin_pos_and_lt_one_of_Ioo h0 hpi).1
    have htan_ne : Real.tan mu ≠ 0 := (Real.tan_pos_of_pos_of_lt_pi_div_two h0 hpi).ne'
    unfold accelNorm_qua136
    rw [zero_div, zero_mul, zero_div, sub_zero, sub_div, div_self htan_ne, Real.tan_eq_sin_div_cos]
    field_simp [hs.ne', hc.ne']
    ring
  refine ⟨hform, ?_, ?_⟩
  · intro mu beta vg h0 hpi hvg hvg_le hbeta heq
    rw [hform mu beta vg h0 hpi hvg_le] at heq
    have hs := (sin_pos_and_lt_one_of_Ioo h0 hpi).1
    have hprod : (beta / Real.sin mu) * (Real.sqrt (Real.cos mu ^ 2 - vg ^ 2) - Real.cos mu) = 0 := by
      linarith
    rcases mul_eq_zero.mp hprod with hb | hd
    · exact hbeta ((div_eq_zero_iff.mp hb).resolve_right hs.ne')
    · have hrt : Real.sqrt (Real.cos mu ^ 2 - vg ^ 2) = Real.cos mu := by linarith
      have hsq := congrArg (· ^ 2) hrt
      rw [Real.sq_sqrt (sub_nonneg.mpr hvg_le)] at hsq
      have hvg0 : vg ^ 2 = 0 := by linarith
      exact hvg (sq_eq_zero_iff.mp hvg0)
  · intro mu1 mu2
    have hmu1_mem : mu1 ∈ Set.Ioo 0 (Real.pi / 2) := by
      refine ⟨Real.arccos_pos.mpr (by norm_num), ?_⟩
      rw [← Real.arccos_zero]
      exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
    have hmu2_mem : mu2 ∈ Set.Ioo 0 (Real.pi / 2) := by
      refine ⟨Real.arccos_pos.mpr (by norm_num), ?_⟩
      rw [← Real.arccos_zero]
      exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
    have h12 : mu1 < mu2 :=
      Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
    refine ⟨hmu1_mem, hmu2_mem, h12, fun b1 b2 he1 he2 => ?_⟩
    have hc1 : Real.cos mu1 = 87 / 100 := Real.cos_arccos (by norm_num) (by norm_num)
    have hc2 : Real.cos mu2 = 65 / 100 := Real.cos_arccos (by norm_num) (by norm_num)
    have hs1 : 0 < Real.sin mu1 := (sin_pos_and_lt_one_of_Ioo hmu1_mem.1 hmu1_mem.2).1
    have hs2 : 0 < Real.sin mu2 := (sin_pos_and_lt_one_of_Ioo hmu2_mem.1 hmu2_mem.2).1
    rw [hform mu1 b1 (3 / 5) hmu1_mem.1 hmu1_mem.2 (by rw [hc1]; norm_num),
      hform mu2 b2 (3 / 5) hmu2_mem.1 hmu2_mem.2 (by rw [hc2]; norm_num)] at he1
    rw [hform mu1 b1 (63 / 100) hmu1_mem.1 hmu1_mem.2 (by rw [hc1]; norm_num),
      hform mu2 b2 (63 / 100) hmu2_mem.1 hmu2_mem.2 (by rw [hc2]; norm_num)] at he2
    rw [hc1, hc2] at he1 he2
    have hr11 : Real.sqrt ((87 / 100 : ℝ) ^ 2 - (3 / 5) ^ 2) = 63 / 100 := by
      rw [show (87 / 100 : ℝ) ^ 2 - (3 / 5) ^ 2 = (63 / 100) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hr21 : Real.sqrt ((65 / 100 : ℝ) ^ 2 - (3 / 5) ^ 2) = 1 / 4 := by
      rw [show (65 / 100 : ℝ) ^ 2 - (3 / 5) ^ 2 = (1 / 4) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hr12 : Real.sqrt ((87 / 100 : ℝ) ^ 2 - (63 / 100) ^ 2) = 3 / 5 := by
      rw [show (87 / 100 : ℝ) ^ 2 - (63 / 100) ^ 2 = (3 / 5) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hr22 : Real.sqrt ((65 / 100 : ℝ) ^ 2 - (63 / 100) ^ 2) = 4 / 25 := by
      rw [show (65 / 100 : ℝ) ^ 2 - (63 / 100) ^ 2 = (4 / 25) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hr11, hr21] at he1
    rw [hr12, hr22] at he2
    set x1 := b1 / Real.sin mu1
    set x2 := b2 / Real.sin mu2
    have hsys1 : (-24 / 100 : ℝ) * x1 + (40 / 100 : ℝ) * x2 = 0 := by
      change 1 + x1 * (63 / 100 - 87 / 100) = 1 + x2 * (1 / 4 - 65 / 100) at he1
      linarith
    have hsys2 : (-27 / 100 : ℝ) * x1 + (49 / 100 : ℝ) * x2 = 0 := by
      change 1 + x1 * (3 / 5 - 87 / 100) = 1 + x2 * (4 / 25 - 65 / 100) at he2
      linarith
    have hx1 : x1 = 0 := by
      have hdet : (-6 / 625 : ℝ) * x1 = 0 := by
        linear_combination (49 / 100 : ℝ) * hsys1 - (40 / 100 : ℝ) * hsys2
      exact (mul_eq_zero.mp hdet).resolve_left (by norm_num)
    have hx2 : x2 = 0 := by
      have hdet : (6 / 625 : ℝ) * x2 = 0 := by
        linear_combination (-27 / 100 : ℝ) * hsys1 - (-24 / 100 : ℝ) * hsys2
      exact (mul_eq_zero.mp hdet).resolve_left (by norm_num)
    exact ⟨(div_eq_zero_iff.mp hx1).resolve_right hs1.ne',
      (div_eq_zero_iff.mp hx2).resolve_right hs2.ne'⟩

private lemma fccDispSqW4_axis_eq (r4 meff k1 : ℝ) :
    fccDispSqW4 r4 meff ![k1, 0, 0] =
      Real.sin k1 ^ 2 + (meff + 16 * r4 * (1 - Real.cos k1) ^ 2) ^ 2 := by
  unfold fccDispSqW4 fccSinVec fccWilson4
  rw [fccLap_closed]
  have hsin_sq : ∑ j : Fin 3,
      ((1 / 4 : ℝ) * ∑ a : Fin 6, Real.sin (dot3R ![k1, 0, 0] (fccEdge6 a)) *
        fccEdge6 a j) ^ 2 = Real.sin k1 ^ 2 := by
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_six, dot3R, Fin.sum_univ_three, fccEdge6,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring_nf
    rw [Real.sin_zero]
    ring
  have hlap : (6 - 2 * (Real.cos ((![k1, 0, 0] : Fin 3 → ℝ) 0) *
        Real.cos ((![k1, 0, 0] : Fin 3 → ℝ) 1) +
      Real.cos ((![k1, 0, 0] : Fin 3 → ℝ) 0) *
        Real.cos ((![k1, 0, 0] : Fin 3 → ℝ) 2) +
      Real.cos ((![k1, 0, 0] : Fin 3 → ℝ) 1) *
        Real.cos ((![k1, 0, 0] : Fin 3 → ℝ) 2))) = 4 * (1 - Real.cos k1) := by
    simp; ring
  rw [hsin_sq, hlap]
  ring

private lemma fccAxisEnergyW4_pos (r4 m k1 : ℝ) (hr4 : 0 ≤ r4) (hm : 0 < m) :
    0 < fccAxisEnergyW4 r4 m k1 := by
  unfold fccAxisEnergyW4 fccEnergyW4
  rw [fccDispSqW4_axis_eq]
  have hw : 0 < m + 16 * r4 * (1 - Real.cos k1) ^ 2 := by positivity
  exact Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hw))

private lemma fccAxisEnergyW4_derivs
    (r4 m : ℝ) (hr4 : 0 ≤ r4) (hm : 0 < m) (N : ℝ → ℝ) (x0 gN k1 : ℝ)
    (hN1 : N x0 = 1) (hND : HasDerivAt N gN x0) :
    deriv (fun q => fccAxisEnergyW4 r4 (m * N x0) q) k1 = fccAxisVgW4 r4 m k1 ∧
    (deriv (fun u => deriv (fun q => fccAxisEnergyW4 r4 (m * N u) q) k1) x0) *
      (deriv (fun q => fccAxisEnergyW4 r4 (m * N x0) q) k1) -
    (deriv (fun q => deriv (fun q' => fccAxisEnergyW4 r4 (m * N x0) q') q) k1) *
      (deriv (fun u => fccAxisEnergyW4 r4 (m * N u) k1) x0) =
      -gN * fccAxisAccelNormW4 r4 m k1 := by
  have hfun_E : ∀ meff q : ℝ, fccAxisEnergyW4 r4 meff q =
      Real.sqrt (Real.sin q ^ 2 + (meff + 16 * r4 * (1 - Real.cos q) ^ 2) ^ 2) := fun meff q => by
    unfold fccAxisEnergyW4 fccEnergyW4; rw [fccDispSqW4_axis_eq]
  set f : ℝ → ℝ := fun q => 16 * r4 * (1 - Real.cos q) ^ 2
  set fp : ℝ → ℝ := fun q => 32 * r4 * (1 - Real.cos q) * Real.sin q
  set fpp : ℝ → ℝ := fun q => 32 * r4 * (Real.cos q * (1 - Real.cos q) + Real.sin q ^ 2)
  have hf_der : ∀ q : ℝ, HasDerivAt f (fp q) q := fun q => by
    have h1mc : HasDerivAt (fun t : ℝ => 1 - Real.cos t) (Real.sin q) q :=
      ((hasDerivAt_const q (1 : ℝ)).fun_sub (hasDerivAt_id' q).cos).congr_deriv (by simp)
    refine ((h1mc.fun_pow 2).const_mul (16 * r4)).congr_deriv ?_
    simp only [Nat.cast_ofNat, fp]; ring
  have hfp_der : ∀ q : ℝ, HasDerivAt fp (fpp q) q := fun q => by
    have h1mc : HasDerivAt (fun t : ℝ => 1 - Real.cos t) (Real.sin q) q :=
      ((hasDerivAt_const q (1 : ℝ)).fun_sub (hasDerivAt_id' q).cos).congr_deriv (by simp)
    refine (((h1mc.const_mul (32 * r4)).fun_mul (hasDerivAt_id' q).sin)).congr_deriv ?_
    simp only [fpp]; ring
  have hD_k_der : ∀ (meff : ℝ) (q : ℝ),
      HasDerivAt (fun t => Real.sin t ^ 2 + (meff + f t) ^ 2)
        (2 * (Real.sin q * Real.cos q + (meff + f q) * fp q)) q := fun meff q => by
    have hs2 := ((hasDerivAt_id' q).sin).fun_pow 2
    have hw2 := ((hf_der q).const_add meff).fun_pow 2
    refine (hs2.fun_add hw2).congr_deriv ?_
    simp only [Nat.cast_ofNat]; ring
  have hE_k_der : ∀ (meff : ℝ) (hmeff : 0 < meff) (q : ℝ),
      HasDerivAt (fun t => fccAxisEnergyW4 r4 meff t)
        ((Real.sin q * Real.cos q + (meff + f q) * fp q) / fccAxisEnergyW4 r4 meff q) q := fun meff hmeff q => by
    have heq : (fun t => fccAxisEnergyW4 r4 meff t) =
        fun t => Real.sqrt (Real.sin t ^ 2 + (meff + f t) ^ 2) := funext (hfun_E meff)
    rw [heq]
    have hpos : 0 < Real.sin q ^ 2 + (meff + f q) ^ 2 := by
      have hw : 0 < meff + f q := by dsimp [f]; positivity
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hw)
    refine ((hD_k_der meff q).sqrt hpos.ne').congr_deriv ?_
    rw [← hfun_E meff q]
    have hEpos := fccAxisEnergyW4_pos r4 meff q hr4 hmeff
    field_simp [hEpos.ne']
  have hE0_pos : 0 < fccAxisEnergyW4 r4 m k1 := fccAxisEnergyW4_pos r4 m k1 hr4 hm
  have hdk1 : deriv (fun q => fccAxisEnergyW4 r4 (m * N x0) q) k1 = fccAxisVgW4 r4 m k1 := by
    rw [hN1, mul_one, (hE_k_der m hm k1).deriv]
    rfl
  have hdkk : deriv (fun q => deriv (fun q' => fccAxisEnergyW4 r4 (m * N x0) q') q) k1 =
      (Real.cos (2 * k1) + (m + f k1) * fpp k1 + fp k1 ^ 2 - fccAxisVgW4 r4 m k1 ^ 2) /
        fccAxisEnergyW4 r4 m k1 := by
    have hfn : (fun q => deriv (fun q' => fccAxisEnergyW4 r4 (m * N x0) q') q) =
        fun q => (Real.sin q * Real.cos q + (m + f q) * fp q) / fccAxisEnergyW4 r4 m q := by
      funext q; rw [hN1, mul_one, (hE_k_der m hm q).deriv]
    rw [hfn]
    have hnum : HasDerivAt (fun q => Real.sin q * Real.cos q + (m + f q) * fp q)
        (Real.cos (2 * k1) + (m + f k1) * fpp k1 + fp k1 ^ 2) k1 := by
      have hsc := (hasDerivAt_id' k1).sin.fun_mul (hasDerivAt_id' k1).cos
      have hwfp := ((hf_der k1).const_add m).fun_mul (hfp_der k1)
      refine (hsc.fun_add hwfp).congr_deriv ?_
      rw [Real.cos_two_mul]
      linear_combination -(Real.sin_sq_add_cos_sq k1)
    have hq := hnum.fun_div (hE_k_der m hm k1) hE0_pos.ne'
    refine (hq.congr_deriv ?_).deriv
    change ((Real.cos (2 * k1) + (m + f k1) * fpp k1 + fp k1 ^ 2) * fccAxisEnergyW4 r4 m k1 -
        (Real.sin k1 * Real.cos k1 + (m + f k1) * fp k1) *
          ((Real.sin k1 * Real.cos k1 + (m + f k1) * fp k1) / fccAxisEnergyW4 r4 m k1)) /
        fccAxisEnergyW4 r4 m k1 ^ 2 =
      (Real.cos (2 * k1) + (m + f k1) * fpp k1 + fp k1 ^ 2 - fccAxisVgW4 r4 m k1 ^ 2) /
        fccAxisEnergyW4 r4 m k1
    unfold fccAxisVgW4
    dsimp only [f, fp]
    field_simp [hE0_pos.ne']
  have hEx_der : HasDerivAt (fun u => fccAxisEnergyW4 r4 (m * N u) k1)
      (m * gN * (m + f k1) / fccAxisEnergyW4 r4 m k1) x0 := by
    have heq : (fun u => fccAxisEnergyW4 r4 (m * N u) k1) =
        fun u => Real.sqrt (Real.sin k1 ^ 2 + (m * N u + f k1) ^ 2) := funext fun u => hfun_E (m * N u) k1
    rw [heq]
    have hmN : HasDerivAt (fun u => m * N u + f k1) (m * gN) x0 :=
      (hND.const_mul m).add_const (f k1)
    have hD : HasDerivAt (fun u => Real.sin k1 ^ 2 + (m * N u + f k1) ^ 2)
        (2 * (m + f k1) * (m * gN)) x0 := by
      refine ((hmN.fun_pow 2).const_add (Real.sin k1 ^ 2)).congr_deriv ?_
      simp only [Nat.cast_ofNat, hN1, mul_one]; ring
    have hpos : 0 < Real.sin k1 ^ 2 + (m * N x0 + f k1) ^ 2 := by
      rw [hN1, mul_one]; have : 0 < m + f k1 := by dsimp [f]; positivity
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos this)
    refine (hD.sqrt hpos.ne').congr_deriv ?_
    have hrt : Real.sqrt (Real.sin k1 ^ 2 + (m * N x0 + f k1) ^ 2) = fccAxisEnergyW4 r4 m k1 := by
      rw [hN1, mul_one, hfun_E m k1]
    rw [hrt]
    field_simp [hE0_pos.ne']
  have hExk_val : deriv (fun u => deriv (fun q => fccAxisEnergyW4 r4 (m * N u) q) k1) x0 =
      (m * gN * fp k1 * fccAxisEnergyW4 r4 m k1 -
        (m * gN * (m + f k1)) * fccAxisVgW4 r4 m k1) / fccAxisEnergyW4 r4 m k1 ^ 2 := by
    have hmem : ∀ᶠ u in 𝓝 x0, 0 < m * N u := by
      have hcont : ContinuousAt (fun u => m * N u) x0 := (hND.continuousAt.const_mul m)
      exact hcont.eventually (Ioi_mem_nhds (by dsimp only; rw [hN1, mul_one]; exact hm))
    have hev : (fun u => deriv (fun q => fccAxisEnergyW4 r4 (m * N u) q) k1) =ᶠ[𝓝 x0]
        (fun u => (Real.sin k1 * Real.cos k1 + (m * N u + f k1) * fp k1) /
          fccAxisEnergyW4 r4 (m * N u) k1) :=
      hmem.mono fun u hu => (hE_k_der (m * N u) hu k1).deriv
    have hnum : HasDerivAt (fun u => Real.sin k1 * Real.cos k1 + (m * N u + f k1) * fp k1)
        (m * gN * fp k1) x0 := by
      refine (((hND.const_mul m).add_const (f k1)).mul_const (fp k1)).const_add _ |>.congr_deriv ?_
      ring
    have hq := (hnum.fun_div hEx_der (by rw [hN1, mul_one]; exact hE0_pos.ne')).congr_of_eventuallyEq hev
    refine (hq.congr_deriv ?_).deriv
    rw [hN1, mul_one]
    unfold fccAxisVgW4
    dsimp only [f, fp]
    field_simp [hE0_pos.ne']
  refine ⟨hdk1, ?_⟩
  rw [hExk_val, hdk1, hdkk, hEx_der.deriv]
  unfold fccAxisAccelNormW4
  dsimp only [f, fp, fpp]
  field_simp [hE0_pos.ne']
  ring

private lemma tendsto_one_sub_cos_div_sq_nhdsNE :
    Tendsto (fun t : ℝ => (1 - Real.cos t) / t ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2 : ℝ)) := by
  have hdiv2 : Tendsto (fun t : ℝ => t / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto (fun t : ℝ => t / 2) (𝓝[≠] 0) (𝓝 ((0 : ℝ) / 2)) :=
        ((continuous_id.div_const 2).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      simpa using h0
    · exact Filter.eventually_of_mem self_mem_nhdsWithin fun _ ht => div_ne_zero ht two_ne_zero
  have hsin_half := Real.tendsto_sin_div_nhdsNE_zero.comp hdiv2
  have hlim : Tendsto (fun t : ℝ => (1 / 2 : ℝ) * (Real.sin (t / 2) / (t / 2)) ^ 2)
      (𝓝[≠] 0) (𝓝 (1 / 2 : ℝ)) := by
    simpa using (hsin_half.pow 2).const_mul (1 / 2 : ℝ)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  have hhalf : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
    have hc : Real.cos t = Real.cos (2 * (t / 2)) := by
      congr 1
      ring
    rw [hc, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (t / 2)]
  rw [hhalf]
  field_simp [ht]

private lemma fccAxisAccelNormW4_small_vg_tendsto (r4 m : ℝ) (hr4 : 0 ≤ r4) (hm : 0 < m) :
    Tendsto (fun k1 : ℝ => (fccAxisAccelNormW4 r4 m k1 - 1) / fccAxisVgW4 r4 m k1 ^ 2)
      (𝓝[≠] 0) (𝓝 (-1 - 2 * m ^ 2 + 48 * r4 * m ^ 3)) := by
  have hcos : Tendsto (fun k1 : ℝ => Real.cos k1) (𝓝[≠] 0) (𝓝 1) := by
    simpa using (Real.continuous_cos.continuousAt : ContinuousAt Real.cos 0).tendsto.mono_left
      nhdsWithin_le_nhds
  have h1mc : Tendsto (fun k1 : ℝ => 1 - Real.cos k1) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[≠] 0) (𝓝 1)).sub hcos
  have hcos2 : Tendsto (fun k1 : ℝ => Real.cos (2 * k1)) (𝓝[≠] 0) (𝓝 1) := by
    have hc : Continuous (fun k1 : ℝ => Real.cos (2 * k1)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have h0 : ContinuousAt (fun k1 : ℝ => Real.cos (2 * k1)) 0 := hc.continuousAt
    simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
  have hsinc : Tendsto (fun k1 : ℝ => Real.sin k1 / k1) (𝓝[≠] 0) (𝓝 1) :=
    Real.tendsto_sin_div_nhdsNE_zero
  have h1mc_sq := tendsto_one_sub_cos_div_sq_nhdsNE
  set f : ℝ → ℝ := fun k1 => 16 * r4 * (1 - Real.cos k1) ^ 2
  set fp : ℝ → ℝ := fun k1 => 32 * r4 * (1 - Real.cos k1) * Real.sin k1
  set fpp : ℝ → ℝ := fun k1 => 32 * r4 * (Real.cos k1 * (1 - Real.cos k1) + Real.sin k1 ^ 2)
  have hf0 : Tendsto f (𝓝[≠] 0) (𝓝 0) := by
    simpa [f] using ((h1mc.pow 2).const_mul (16 * r4))
  have hw_lim : Tendsto (fun k1 => m + f k1) (𝓝[≠] 0) (𝓝 m) := by
    simpa using tendsto_const_nhds.add hf0
  have hf_k2 : Tendsto (fun k1 => f k1 / k1 ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hprod := (h1mc_sq.const_mul (16 * r4)).mul h1mc
    rw [show 16 * r4 * (1 / 2 : ℝ) * 0 = 0 by ring] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k1 _
    dsimp only [f]; ring
  have hfp_k : Tendsto (fun k1 => fp k1 / k1) (𝓝[≠] 0) (𝓝 0) := by
    have hprod := (h1mc.const_mul (32 * r4)).mul hsinc
    rw [show 32 * r4 * 0 * 1 = 0 by ring] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k1 _
    dsimp only [fp]; ring
  have hfpp_k2 : Tendsto (fun k1 => fpp k1 / k1 ^ 2) (𝓝[≠] 0) (𝓝 (48 * r4)) := by
    have hsum := (hcos.mul h1mc_sq).add (hsinc.pow 2)
    have hlim := hsum.const_mul (32 * r4)
    rw [show 32 * r4 * (1 * (1 / 2 : ℝ) + 1 ^ 2) = 48 * r4 by ring] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k1 (hk : k1 ≠ 0)
    dsimp only [fpp]
    field_simp [hk]
  have hden_k : Tendsto (fun k1 => (Real.sin k1 * Real.cos k1 + (m + f k1) * fp k1) / k1)
      (𝓝[≠] 0) (𝓝 1) := by
    have hlim := (hsinc.mul hcos).add (hw_lim.mul hfp_k)
    rw [show 1 * 1 + m * 0 = 1 by ring] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k1 (hk : k1 ≠ 0)
    field_simp [hk]
  have hden_sq : Tendsto (fun k1 => ((Real.sin k1 * Real.cos k1 + (m + f k1) * fp k1) / k1) ^ 2)
      (𝓝[≠] 0) (𝓝 1) := by
    simpa using hden_k.pow 2
  have hnum_k2 : Tendsto (fun k1 =>
      (m * (m + f k1) * (Real.cos (2 * k1) + (m + f k1) * fpp k1 + fp k1 ^ 2) -
        m * fp k1 * (Real.sin k1 * Real.cos k1 + (m + f k1) * fp k1) -
        (Real.sin k1 ^ 2 + (m + f k1) ^ 2)) / k1 ^ 2)
      (𝓝[≠] 0) (𝓝 (-1 - 2 * m ^ 2 + 48 * r4 * m ^ 3)) := by
    have ht1 : Tendsto (fun k1 => m ^ 2 * (Real.cos (2 * k1) - 1) / k1 ^ 2) (𝓝[≠] 0) (𝓝 (-2 * m ^ 2)) := by
      have hlim := (hsinc.pow 2).const_mul (-2 * m ^ 2)
      rw [show -2 * m ^ 2 * 1 ^ 2 = -2 * m ^ 2 by ring] at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with k1 (hk : k1 ≠ 0)
      have hc2 : Real.cos (2 * k1) - 1 = -2 * Real.sin k1 ^ 2 := by
        rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq k1]
      rw [hc2]
      field_simp [hk]
    have ht2 : Tendsto (fun k1 => -(Real.sin k1 / k1) ^ 2) (𝓝[≠] 0) (𝓝 (-1 : ℝ)) := by
      simpa using (hsinc.pow 2).neg
    have ht3 : Tendsto (fun k1 => m * (m + f k1) ^ 2 * (fpp k1 / k1 ^ 2)) (𝓝[≠] 0) (𝓝 (48 * r4 * m ^ 3)) := by
      have hlim := ((hw_lim.pow 2).const_mul m).mul hfpp_k2
      rw [show m * m ^ 2 * (48 * r4) = 48 * r4 * m ^ 3 by ring] at hlim
      exact hlim
    have ht4 : Tendsto (fun k1 => (f k1 / k1 ^ 2) * (m * Real.cos (2 * k1) - 2 * m - f k1))
        (𝓝[≠] 0) (𝓝 0) := by
      have hlim := hf_k2.mul (((hcos2.const_mul m).sub_const (2 * m)).sub hf0)
      simpa using hlim
    have ht6 : Tendsto (fun k1 => m * (fp k1 / k1) * (Real.sin k1 / k1) * Real.cos k1) (𝓝[≠] 0) (𝓝 0) := by
      have hlim := (((hfp_k.const_mul m).mul hsinc).mul hcos)
      simpa using hlim
    have htot := (((ht1.add ht2).add ht3).add ht4).sub ht6
    rw [show -2 * m ^ 2 + -1 + 48 * r4 * m ^ 3 + 0 - 0 = -1 - 2 * m ^ 2 + 48 * r4 * m ^ 3 by ring] at htot
    refine htot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k1 (hk : k1 ≠ 0)
    field_simp [hk]
    ring
  have hdiv := hnum_k2.div hden_sq one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  have hne_den : ∀ᶠ k1 in 𝓝[≠] 0,
      ((Real.sin k1 * Real.cos k1 + (m + f k1) * fp k1) / k1) ^ 2 ≠ 0 := by
    exact hden_sq.eventually (eventually_ne_nhds one_ne_zero)
  filter_upwards [self_mem_nhdsWithin, hne_den] with k1 hk hdn
  have hEpos := fccAxisEnergyW4_pos r4 m k1 hr4 hm
  have hEsq : fccAxisEnergyW4 r4 m k1 ^ 2 = Real.sin k1 ^ 2 + (m + f k1) ^ 2 := by
    unfold fccAxisEnergyW4 fccEnergyW4
    rw [fccDispSqW4_axis_eq]
    have hw : 0 < m + f k1 := by dsimp [f]; positivity
    exact Real.sq_sqrt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hw)).le
  unfold fccAxisAccelNormW4 fccAxisVgW4
  have hf_eq : 16 * r4 * (1 - Real.cos k1) ^ 2 = f k1 := rfl
  have hfp_eq : 32 * r4 * (1 - Real.cos k1) * Real.sin k1 = fp k1 := rfl
  have hfpp_eq : 32 * r4 * (Real.cos k1 * (1 - Real.cos k1) + Real.sin k1 ^ 2) = fpp k1 := rfl
  dsimp only [Pi.div_apply]
  rw [hf_eq, hfp_eq, hfpp_eq]
  have hsc_ne : Real.sin k1 * Real.cos k1 + (m + f k1) * fp k1 ≠ 0 := by
    intro h0
    apply hdn
    rw [h0, zero_div, zero_pow two_ne_zero]
  have hk_ne : k1 ≠ 0 := hk
  field_simp [hk_ne, hEpos.ne', hsc_ne]
  rw [hEsq]

private lemma fccDiracWalk3D_fixed_vg_nogo :
    (∀ r4 m : ℝ, 0 ≤ r4 → 0 < m → ∀ N : ℝ → ℝ, ∀ x0 gN k1 : ℝ,
      N x0 = 1 → HasDerivAt N gN x0 →
      deriv (fun q => fccAxisEnergyW4 r4 (m * N x0) q) k1 = fccAxisVgW4 r4 m k1 ∧
      (deriv (fun u => deriv (fun q => fccAxisEnergyW4 r4 (m * N u) q) k1) x0) *
        (deriv (fun q => fccAxisEnergyW4 r4 (m * N x0) q) k1) -
      (deriv (fun q => deriv (fun q' => fccAxisEnergyW4 r4 (m * N x0) q') q) k1) *
        (deriv (fun u => fccAxisEnergyW4 r4 (m * N u) k1) x0) =
        -gN * fccAxisAccelNormW4 r4 m k1) ∧
    (∀ r4 m : ℝ, 0 < m → fccAxisAccelNormW4 r4 m 0 = 1) ∧
    (let m1 : ℝ := 4 / 5
     let k1 := Real.arcsin (3 / 5)
     let m2 : ℝ := 3 / 5
     let k2 := Real.arcsin (4 / 5)
     fccAxisVgW4 0 m1 k1 = 12 / 25 ∧
     fccAxisVgW4 0 m2 k2 = 12 / 25 ∧
     fccAxisAccelNormW4 0 m1 k1 = 112 / 625 ∧
     fccAxisAccelNormW4 0 m2 k2 = -63 / 625 ∧
     fccAxisAccelNormW4 0 m1 k1 ≠ fccAxisAccelNormW4 0 m2 k2) ∧
    (∀ r4 m : ℝ, 0 ≤ r4 → 0 < m →
      Tendsto (fun k1 => (fccAxisAccelNormW4 r4 m k1 - 1) / fccAxisVgW4 r4 m k1 ^ 2)
        (𝓝[≠] 0) (𝓝 (-1 - 2 * m ^ 2 + 48 * r4 * m ^ 3))) ∧
    (∀ r4 : ℝ, ¬ (-1 - 2 * (1 : ℝ) ^ 2 + 48 * r4 * 1 ^ 3 = -1 - 2 * 2 ^ 2 + 48 * r4 * 2 ^ 3 ∧
      -1 - 2 * (1 : ℝ) ^ 2 + 48 * r4 * 1 ^ 3 = -1 - 2 * 3 ^ 2 + 48 * r4 * 3 ^ 3)) := by
  refine ⟨fun r4 m hr4 hm N x0 gN k1 hN1 hND => fccAxisEnergyW4_derivs r4 m hr4 hm N x0 gN k1 hN1 hND,
    ?_, ?_, fun r4 m hr4 hm => fccAxisAccelNormW4_small_vg_tendsto r4 m hr4 hm, ?_⟩
  · intro r4 m hm
    have hE0 : fccAxisEnergyW4 r4 m 0 = m := by
      unfold fccAxisEnergyW4; exact fccEnergyW4_zero r4 m hm.le
    unfold fccAxisAccelNormW4 fccAxisVgW4
    rw [hE0]
    simp [Real.sin_zero, Real.cos_zero]
    field_simp [hm.ne']
  · intro m1 k1 m2 k2
    have hs1 : Real.sin k1 = 3 / 5 := Real.sin_arcsin (by norm_num) (by norm_num)
    have hc1 : Real.cos k1 = 4 / 5 := by
      rw [Real.cos_arcsin]
      rw [show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hs2 : Real.sin k2 = 4 / 5 := Real.sin_arcsin (by norm_num) (by norm_num)
    have hc2 : Real.cos k2 = 3 / 5 := by
      rw [Real.cos_arcsin]
      rw [show (1 : ℝ) - (4 / 5) ^ 2 = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hE1 : fccAxisEnergyW4 0 m1 k1 = 1 := by
      unfold fccAxisEnergyW4 fccEnergyW4
      rw [fccDispSqW4_axis_eq, hs1]
      dsimp only [m1]
      norm_num
    have hE2 : fccAxisEnergyW4 0 m2 k2 = 1 := by
      unfold fccAxisEnergyW4 fccEnergyW4
      rw [fccDispSqW4_axis_eq, hs2]
      dsimp only [m2]
      norm_num
    have hcos2_1 : Real.cos (2 * k1) = 7 / 25 := by
      rw [Real.cos_two_mul, hc1]; norm_num
    have hcos2_2 : Real.cos (2 * k2) = -7 / 25 := by
      rw [Real.cos_two_mul, hc2]; norm_num
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold fccAxisVgW4; rw [hE1, hs1, hc1]; norm_num
    · unfold fccAxisVgW4; rw [hE2, hs2, hc2]; norm_num
    · unfold fccAxisAccelNormW4; rw [hE1, hcos2_1]; dsimp only [m1]; norm_num
    · unfold fccAxisAccelNormW4; rw [hE2, hcos2_2]; dsimp only [m2]; norm_num
    · unfold fccAxisAccelNormW4; rw [hE1, hE2, hcos2_1, hcos2_2]; dsimp only [m1, m2]; norm_num
  · intro r4 ⟨h12, h13⟩
    linarith

private lemma E_walk_ck_contrast
    (th phi c : ℝ → ℝ) (x0 gN g_c k : ℝ)
    (hth0 : 0 < th x0) (hthpi : th x0 < Real.pi / 2)
    (hc0 : c x0 = 1) (_hk0 : -Real.pi / 2 < k) (_hkpi : k < Real.pi / 2)
    (hthD : HasDerivAt th (Real.tan (th x0) * gN) x0)
    (hphiD : HasDerivAt phi 0 x0)
    (hcD : HasDerivAt c ((g_c / 2) * gN) x0) :
    let vg := deriv (fun q => E_walk_ck (th x0) (phi x0) (c x0) q) k
    (deriv (fun u => deriv (fun q => E_walk_ck (th u) (phi u) (c u) q) k) x0) * vg -
    (deriv (fun q => deriv (fun q' => E_walk_ck (th x0) (phi x0) (c x0) q') q) k) *
      (deriv (fun u => E_walk_ck (th u) (phi u) (c u) k) x0) =
      -gN * (1 - (1 + g_c / 2) * vg ^ 2) := by
  intro vg
  set mu : ℝ := th x0
  have hc_mu : 0 < Real.cos mu := (cos_pos_and_lt_one_of_Ioo hth0 hthpi).1
  have hrad_pos : 0 < 1 - (Real.cos mu * Real.cos k) ^ 2 := by
    have ha := abs_lt.mp (abs_cos_mul_cos_lt_one_Ioo (k := k) hth0 hthpi)
    nlinarith
  set S : ℝ := Real.sqrt (1 - (Real.cos mu * Real.cos k) ^ 2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hrad_pos
  have hS_sq : S ^ 2 = 1 - (Real.cos mu * Real.cos k) ^ 2 := Real.sq_sqrt hrad_pos.le
  have hderiv_q_gen : ∀ (th_v phi_v c_v q : ℝ),
      |Real.cos th_v * Real.cos (c_v * q)| < 1 →
      HasDerivAt (fun q' => E_walk_ck th_v phi_v c_v q')
        (c_v * Real.cos th_v * Real.sin (c_v * q) /
          Real.sqrt (1 - (Real.cos th_v * Real.cos (c_v * q)) ^ 2)) q := by
    intro th_v phi_v c_v q habs
    have ha := abs_lt.mp habs
    have harc : HasDerivAt Real.arccos
        (-(1 / Real.sqrt (1 - (Real.cos th_v * Real.cos (c_v * q)) ^ 2)))
        (Real.cos th_v * Real.cos (c_v * q)) :=
      Real.hasDerivAt_arccos (by linarith) (by linarith)
    have hcos_cq : HasDerivAt (fun q' => Real.cos (c_v * q')) (-c_v * Real.sin (c_v * q)) q :=
      (((hasDerivAt_id' q).const_mul c_v).cos).congr_deriv (by ring)
    have hinner := hcos_cq.const_mul (Real.cos th_v)
    have hcomp := (hasDerivAt_comp_val harc hinner rfl).const_add phi_v
    refine hcomp.congr_deriv ?_
    ring
  have hvg_val : vg = Real.cos mu * Real.sin k / S := by
    dsimp only [vg]
    have hdk := hderiv_q_gen mu (phi x0) 1 k (by simpa using abs_cos_mul_cos_lt_one_Ioo (k := k) hth0 hthpi)
    rw [hc0]
    simpa [one_mul] using hdk.deriv
  have hdkk_val : deriv (fun q => deriv (fun q' => E_walk_ck (th x0) (phi x0) (c x0) q') q) k =
      Real.cos mu * Real.cos k * Real.sin mu ^ 2 / S ^ 3 := by
    have hfn : (fun q => deriv (fun q' => E_walk_ck (th x0) (phi x0) (c x0) q') q) =
        fun q => Real.cos mu * Real.sin q / Real.sqrt (1 - (Real.cos mu * Real.cos q) ^ 2) := by
      funext q
      rw [hc0]
      have hdk := hderiv_q_gen mu (phi x0) 1 q (by simpa using abs_cos_mul_cos_lt_one_Ioo (k := q) hth0 hthpi)
      simpa [one_mul] using hdk.deriv
    rw [hfn]
    exact (E_walk_qua136_deriv_k_of_one mu k hth0 hthpi).deriv
  have hcos_th : HasDerivAt (fun u => Real.cos (th u)) (-Real.sin mu * (Real.tan mu * gN)) x0 :=
    ((hthD.cos).congr_deriv (by ring))
  have hcos_ck : HasDerivAt (fun u => Real.cos (c u * k)) (-((g_c / 2) * gN * k) * Real.sin k) x0 :=
    ((hcD.mul_const k).cos).congr_deriv (by rw [hc0, one_mul]; ring)
  have hprod_der : HasDerivAt (fun u => Real.cos (th u) * Real.cos (c u * k))
      ((-Real.sin mu * (Real.tan mu * gN)) * Real.cos k +
        Real.cos mu * (-((g_c / 2) * gN * k) * Real.sin k)) x0 := by
    refine (hcos_th.fun_mul hcos_ck).congr_deriv ?_
    rw [hc0, one_mul]
  have hd_x_val : deriv (fun u => E_walk_ck (th u) (phi u) (c u) k) x0 =
      ((Real.sin mu * (Real.tan mu * gN)) * Real.cos k +
        Real.cos mu * (((g_c / 2) * gN * k) * Real.sin k)) / S := by
    have harc : HasDerivAt Real.arccos (-(1 / S)) (Real.cos mu * Real.cos k) := by
      have ha := abs_lt.mp (abs_cos_mul_cos_lt_one_Ioo (k := k) hth0 hthpi)
      exact Real.hasDerivAt_arccos (by linarith) (by linarith)
    have hcomp := hphiD.fun_add (hasDerivAt_comp_val harc hprod_der (by rw [hc0, one_mul]))
    refine (hcomp.congr_deriv ?_).deriv
    ring
  have hd_xk_val : deriv (fun u => deriv (fun q => E_walk_ck (th u) (phi u) (c u) q) k) x0 =
      ((((g_c / 2) * gN * Real.cos mu + (-Real.sin mu * (Real.tan mu * gN))) * Real.sin k +
          Real.cos mu * (((g_c / 2) * gN * k) * Real.cos k)) * S -
        (Real.cos mu * Real.sin k) *
          (-(Real.cos mu * Real.cos k) *
            ((-Real.sin mu * (Real.tan mu * gN)) * Real.cos k +
              Real.cos mu * (-((g_c / 2) * gN * k) * Real.sin k)) / S)) / S ^ 2 := by
    have hev : (fun u => deriv (fun q => E_walk_ck (th u) (phi u) (c u) q) k) =ᶠ[𝓝 x0]
        (fun u => c u * Real.cos (th u) * Real.sin (c u * k) /
          Real.sqrt (1 - (Real.cos (th u) * Real.cos (c u * k)) ^ 2)) := by
      have hcont : ContinuousAt (fun u => |Real.cos (th u) * Real.cos (c u * k)|) x0 :=
        hprod_der.continuousAt.abs
      have hmem : ∀ᶠ u in 𝓝 x0, |Real.cos (th u) * Real.cos (c u * k)| < 1 :=
        hcont.eventually (Iio_mem_nhds (by
          dsimp only; rw [hc0, one_mul]; exact abs_cos_mul_cos_lt_one_Ioo (k := k) hth0 hthpi))
      exact hmem.mono fun u hu => (hderiv_q_gen (th u) (phi u) (c u) k hu).deriv
    have hsin_ck : HasDerivAt (fun u => Real.sin (c u * k)) (((g_c / 2) * gN * k) * Real.cos k) x0 :=
      ((hcD.mul_const k).sin).congr_deriv (by rw [hc0, one_mul]; ring)
    have hnum : HasDerivAt (fun u => c u * Real.cos (th u) * Real.sin (c u * k))
        (((g_c / 2) * gN * Real.cos mu + (-Real.sin mu * (Real.tan mu * gN))) * Real.sin k +
          Real.cos mu * (((g_c / 2) * gN * k) * Real.cos k)) x0 := by
      refine ((hcD.fun_mul hcos_th).fun_mul hsin_ck).congr_deriv ?_
      dsimp only [mu]; simp only [hc0, one_mul]
    have hrad : HasDerivAt (fun u => 1 - (Real.cos (th u) * Real.cos (c u * k)) ^ 2)
        (-2 * (Real.cos mu * Real.cos k) *
          ((-Real.sin mu * (Real.tan mu * gN)) * Real.cos k +
            Real.cos mu * (-((g_c / 2) * gN * k) * Real.sin k))) x0 := by
      refine ((hasDerivAt_const x0 (1 : ℝ)).fun_sub (hprod_der.fun_pow 2)).congr_deriv ?_
      simp only [Nat.cast_ofNat, hc0, one_mul]; ring
    have hden : HasDerivAt (fun u => Real.sqrt (1 - (Real.cos (th u) * Real.cos (c u * k)) ^ 2))
        (-(Real.cos mu * Real.cos k) *
          ((-Real.sin mu * (Real.tan mu * gN)) * Real.cos k +
            Real.cos mu * (-((g_c / 2) * gN * k) * Real.sin k)) / S) x0 := by
      refine (hrad.sqrt (by rw [hc0, one_mul]; exact hrad_pos.ne')).congr_deriv ?_
      have hrt : Real.sqrt (1 - (Real.cos mu * Real.cos (c x0 * k)) ^ 2) = S := by
        rw [hc0, one_mul]
      rw [hrt]
      field_simp [hS_pos.ne']
    have hq := (hnum.fun_div hden (by rw [hc0, one_mul]; exact hS_pos.ne')).congr_of_eventuallyEq hev
    refine (hq.congr_deriv ?_).deriv
    dsimp only [S, mu]
    simp only [hc0, one_mul]
  rw [hd_xk_val, hd_x_val, hdkk_val, hvg_val, Real.tan_eq_sin_div_cos]
  field_simp [hS_pos.ne', hc_mu.ne']
  rw [hS_sq]
  have h1 : Real.sin mu ^ 2 + Real.cos mu ^ 2 = 1 := Real.sin_sq_add_cos_sq mu
  have h2 : Real.sin k ^ 2 + Real.cos k ^ 2 = 1 := Real.sin_sq_add_cos_sq k
  linear_combination
    (-2 * (gN * Real.cos k ^ 2) - 2 * (gN * Real.sin k ^ 2) +
      2 * (gN * Real.cos mu ^ 2 * Real.cos k ^ 2) - 2 * (gN * Real.sin mu ^ 2 * Real.cos k ^ 2) -
      gN * g_c * k * Real.cos mu ^ 2 * Real.sin k * Real.cos k) * h1 +
    (-2 * gN + 2 * (gN * Real.cos mu ^ 4 * Real.cos k ^ 2) -
      gN * g_c * k * Real.cos mu ^ 4 * Real.sin k * Real.cos k) * h2

/-- **Headline Theorem 1 (`TurnRules_FixedVgNoGo_QUA136_And_FCCDirac3D_CRY103`, `CRY-103`, `shape, not a result`):**
Closes ALL Audit `DA` blockers on `CRY-103` (`weight against inertia`, `QUA-136`):
1. `E_walk_qua136` agrees with `E_walk_phi` at `c^2 = 1` and satisfies the exact `HasDerivAt`
   fixed-`v_g` acceleration law `a = -g_N (1 - v_g^2) accelNorm_qua136(mu, alpha, beta, g_c, v_g)`.
2. At `g_c != 0` (`c^2 = 1 - g_c U`), for ANY `mu_1 < mu_2` in `(0, pi/2)` and ANY turn rules
   `(alpha_1, beta_1), (alpha_2, beta_2)`, fixed-`v_g` mass independence fails near `cos mu_2`.
3. At `g_c = 0` (`c = 1`) with rest WEP (`alpha + beta = tan mu`), any `beta != 0` breaks fixed-`v_g`
   universality (`2 x 2` rational determinant `-6/625 != 0` forces `beta_1 = beta_2 = 0`).
4. In `3D` `FCCDiracWalk3D` (`H_FCC_W4`), exact `HasDerivAt` axial acceleration gives rest WEP `= 1`,
   exact `r_4 = 0` rational counterexample (`v_g = 12/25`, `112/625 != -63/625`), and small-`v_g`
   curvature `-1 - 2 m^2 + 48 r_4 m^3` non-coincident on `m in {1, 2, 3}` for all `r_4 >= 0`.
5. Contrast with `E_walk_ck` where linear `k`-rescaling cancels `mu` at `beta = 0, alpha = tan mu`. -/
theorem TurnRules_FixedVgNoGo_QUA136_And_FCCDirac3D_CRY103 :
    ((∀ th phi k : ℝ, 0 < th → th < Real.pi / 2 → -Real.pi / 2 < k → k < Real.pi / 2 →
        E_walk_qua136 th phi 1 k = E_walk_phi th phi k) ∧
      (∀ (th phi c2 : ℝ → ℝ) (x0 gN alpha beta g_c k : ℝ),
        0 < th x0 → th x0 < Real.pi / 2 → c2 x0 = 1 →
        -Real.pi / 2 < k → k < Real.pi / 2 →
        HasDerivAt th (alpha * gN) x0 → HasDerivAt phi (beta * gN) x0 →
        HasDerivAt c2 (g_c * gN) x0 →
          let mu := th x0
          let S := Real.sqrt (1 - (Real.cos mu * Real.cos k) ^ 2)
          let vg := Real.cos mu * Real.sin k / S
          vg ^ 2 < Real.cos mu ^ 2 ∧ vg ^ 2 < 1 ∧
          (deriv (fun u => deriv (fun q => E_walk_qua136 (th u) (phi u) (c2 u) q) k) x0) *
            (deriv (fun q => E_walk_qua136 (th x0) (phi x0) (c2 x0) q) k) -
          (deriv (fun q => deriv (fun q' => E_walk_qua136 (th x0) (phi x0) (c2 x0) q') q) k) *
            (deriv (fun u => E_walk_qua136 (th u) (phi u) (c2 u) k) x0) =
            -gN * (1 - vg ^ 2) * accelNorm_qua136 mu alpha beta g_c vg)) ∧
    ((∀ mu alpha beta g_c : ℝ, 0 < mu → mu < Real.pi / 2 →
        (accelNorm_qua136 mu alpha beta g_c 0 = 1 ↔ alpha + beta = Real.tan mu)) ∧
      (∀ mu1 mu2 alpha1 beta1 alpha2 beta2 g_c : ℝ,
        0 < mu1 → mu1 < mu2 → mu2 < Real.pi / 2 → g_c ≠ 0 →
        ∃ vg ∈ Set.Ioo 0 (Real.cos mu2),
          (∃ k1 ∈ Set.Ioo 0 (Real.pi / 2),
            Real.cos mu1 * Real.sin k1 / Real.sqrt (1 - (Real.cos mu1 * Real.cos k1) ^ 2) = vg) ∧
          (∃ k2 ∈ Set.Ioo 0 (Real.pi / 2),
            Real.cos mu2 * Real.sin k2 / Real.sqrt (1 - (Real.cos mu2 * Real.cos k2) ^ 2) = vg) ∧
          accelNorm_qua136 mu1 alpha1 beta1 g_c vg ≠ accelNorm_qua136 mu2 alpha2 beta2 g_c vg)) ∧
    ((∀ mu beta vg : ℝ, 0 < mu → mu < Real.pi / 2 → vg ≠ 0 → vg ^ 2 ≤ Real.cos mu ^ 2 →
        beta ≠ 0 → accelNorm_qua136 mu (Real.tan mu - beta) beta 0 vg ≠ 1) ∧
      (let mu1 := Real.arccos (87 / 100)
       let mu2 := Real.arccos (65 / 100)
       mu1 ∈ Set.Ioo 0 (Real.pi / 2) ∧ mu2 ∈ Set.Ioo 0 (Real.pi / 2) ∧ mu1 < mu2 ∧
       ∀ b1 b2 : ℝ,
         accelNorm_qua136 mu1 (Real.tan mu1 - b1) b1 0 (3 / 5) =
           accelNorm_qua136 mu2 (Real.tan mu2 - b2) b2 0 (3 / 5) →
         accelNorm_qua136 mu1 (Real.tan mu1 - b1) b1 0 (63 / 100) =
           accelNorm_qua136 mu2 (Real.tan mu2 - b2) b2 0 (63 / 100) →
         b1 = 0 ∧ b2 = 0)) ∧
    ((∀ r4 m : ℝ, 0 ≤ r4 → 0 < m → ∀ N : ℝ → ℝ, ∀ x0 gN k1 : ℝ,
        N x0 = 1 → HasDerivAt N gN x0 →
        deriv (fun q => fccAxisEnergyW4 r4 (m * N x0) q) k1 = fccAxisVgW4 r4 m k1 ∧
        (deriv (fun u => deriv (fun q => fccAxisEnergyW4 r4 (m * N u) q) k1) x0) *
          (deriv (fun q => fccAxisEnergyW4 r4 (m * N x0) q) k1) -
        (deriv (fun q => deriv (fun q' => fccAxisEnergyW4 r4 (m * N x0) q') q) k1) *
          (deriv (fun u => fccAxisEnergyW4 r4 (m * N u) k1) x0) =
          -gN * fccAxisAccelNormW4 r4 m k1) ∧
      (∀ r4 m : ℝ, 0 < m → fccAxisAccelNormW4 r4 m 0 = 1) ∧
      (let m1 : ℝ := 4 / 5
       let k1 := Real.arcsin (3 / 5)
       let m2 : ℝ := 3 / 5
       let k2 := Real.arcsin (4 / 5)
       fccAxisVgW4 0 m1 k1 = 12 / 25 ∧
       fccAxisVgW4 0 m2 k2 = 12 / 25 ∧
       fccAxisAccelNormW4 0 m1 k1 = 112 / 625 ∧
       fccAxisAccelNormW4 0 m2 k2 = -63 / 625 ∧
       fccAxisAccelNormW4 0 m1 k1 ≠ fccAxisAccelNormW4 0 m2 k2) ∧
      (∀ r4 m : ℝ, 0 ≤ r4 → 0 < m →
        Tendsto (fun k1 => (fccAxisAccelNormW4 r4 m k1 - 1) / fccAxisVgW4 r4 m k1 ^ 2)
          (𝓝[≠] 0) (𝓝 (-1 - 2 * m ^ 2 + 48 * r4 * m ^ 3))) ∧
      (∀ r4 : ℝ, ¬ (-1 - 2 * (1 : ℝ) ^ 2 + 48 * r4 * 1 ^ 3 = -1 - 2 * 2 ^ 2 + 48 * r4 * 2 ^ 3 ∧
        -1 - 2 * (1 : ℝ) ^ 2 + 48 * r4 * 1 ^ 3 = -1 - 2 * 3 ^ 2 + 48 * r4 * 3 ^ 3))) ∧
    (∀ (th phi c : ℝ → ℝ) (x0 gN g_c k : ℝ),
      0 < th x0 → th x0 < Real.pi / 2 → c x0 = 1 →
      -Real.pi / 2 < k → k < Real.pi / 2 →
      HasDerivAt th (Real.tan (th x0) * gN) x0 →
      HasDerivAt phi 0 x0 →
      HasDerivAt c ((g_c / 2) * gN) x0 →
        let vg := deriv (fun q => E_walk_ck (th x0) (phi x0) (c x0) q) k
        (deriv (fun u => deriv (fun q => E_walk_ck (th u) (phi u) (c u) q) k) x0) * vg -
        (deriv (fun q => deriv (fun q' => E_walk_ck (th x0) (phi x0) (c x0) q') q) k) *
          (deriv (fun u => E_walk_ck (th u) (phi u) (c u) k) x0) =
          -gN * (1 - (1 + g_c / 2) * vg ^ 2)) :=
  ⟨⟨E_walk_qua136_eq_E_walk_phi, E_walk_qua136_exact_accel_at_vg⟩,
   qua136_rest_wep_and_fixed_vg_nogo_g_nonzero,
   ⟨qua136_g_zero_beta_nonzero_nogo.2.1, qua136_g_zero_beta_nonzero_nogo.2.2⟩,
   fccDiracWalk3D_fixed_vg_nogo,
   E_walk_ck_contrast⟩


/-! ## §2. `CRY-163` (`QUA-103`): Non-Circular `SL(2, C) x SL(2, C)` BHW & `FCC12` Spin-Statistics -/

/-- Complexified `2 x 2` Minkowski matrix `t I + x sigma_1 + y sigma_2 + z sigma_3`. -/
noncomputable def hermMinkC (t x y z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![t + z, x - Complex.I * y; x + Complex.I * y, t - z]

/-- Canonical `SL(2, C)` antisymmetric spinor metric `epsilon = [[0, 1], [-1, 0]]`. -/
def sl2cEps2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; -1, 0]

/-- Complexified `SL(2, C) x SL(2, C)` action `L * X * R^T` on `2 x 2` Minkowski matrices. -/
def sl2cMinkAction (L R X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  L * X * Rᵀ

/-- Continuous `det = 1` Bargmann-Hall-Wightman `PT` path on `(1/2, 0)` from `1` (`s = 0`) to `-1` (`s = 1`). -/
noncomputable def sl2cPTPathL (s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  sl2cBoostZ (Complex.I * s * Real.pi) * sl2cRotL (-s * Real.pi)

/-- Continuous `det = 1` Bargmann-Hall-Wightman `PT` path on `(0, 1/2)` from `1` (`s = 0`) to `1` (`s = 1`). -/
noncomputable def sl2cPTPathR (s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  sl2cRotR (-s * Real.pi) * sl2cBoostZ (Complex.I * s * Real.pi)

/-- `SL(2, C) x SL(2, C)`-invariant contraction `Tr(eps * A^T * eps^T * B)` on `(1, 1)` matrices
(equal to `2 (a · b)` on `hermMinkC`). -/
def pairEps (A B : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  Matrix.trace (sl2cEps2 * Aᵀ * sl2cEps2ᵀ * B)

/-- Explicit `SL(2, C)`-covariant `(0, 0)` scalar free two-point kernel at spacelike `X` (`det X != 0`). -/
noncomputable def wightmanScalar0 (X : Matrix (Fin 2) (Fin 2) ℂ)
    (u v : SpinorTensor 0 0) : ℂ :=
  (u (Fin.elim0, Fin.elim0) * v (Fin.elim0, Fin.elim0)) / (-X.det)

/-- Explicit `SL(2, C)`-covariant `(1, 0)` left-Weyl free two-point kernel at spacelike `X`. -/
noncomputable def wightmanWeylL (X : Matrix (Fin 2) (Fin 2) ℂ)
    (u : SpinorTensor 1 0) (v : SpinorTensor 0 1) : ℂ :=
  ((sl2cEps2 *ᵥ (fun a => u (fun _ => a, Fin.elim0))) ⬝ᵥ
    (X *ᵥ (sl2cEps2 *ᵥ (fun b => v (Fin.elim0, fun _ => b))))) / (-X.det) ^ 2

/-- Explicit `SL(2, C)`-covariant `(0, 1)` right-Weyl free two-point kernel at spacelike `X`. -/
noncomputable def wightmanWeylR (X : Matrix (Fin 2) (Fin 2) ℂ)
    (u : SpinorTensor 0 1) (v : SpinorTensor 1 0) : ℂ :=
  ((sl2cEps2 *ᵥ (fun a => u (Fin.elim0, fun _ => a))) ⬝ᵥ
    (Xᵀ *ᵥ (sl2cEps2 *ᵥ (fun b => v (fun _ => b, Fin.elim0))))) / (-X.det) ^ 2

/-- Explicit `SL(2, C)`-covariant `(1, 0) + (0, 1)` chiral diagonal Dirac free two-point kernel. -/
noncomputable def wightmanDiracDiag (X : Matrix (Fin 2) (Fin 2) ℂ)
    (u : SpinorTensor 1 0 × SpinorTensor 0 1) (v : SpinorTensor 0 1 × SpinorTensor 1 0) : ℂ :=
  wightmanWeylL X u.1 v.1 + wightmanWeylR X u.2 v.2

/-- Explicit `SL(2, C)`-covariant `(1, 1)` transverse vector free two-point kernel at spacelike `X`. -/
noncomputable def wightmanVec11 (X : Matrix (Fin 2) (Fin 2) ℂ)
    (u v : SpinorTensor 1 1) : ℂ :=
  let U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b => u (fun _ => a, fun _ => b)
  let V : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b => v (fun _ => a, fun _ => b)
  (-pairEps U V) / (2 * (-X.det)) +
    (pairEps U X * pairEps X V) / (4 * (-X.det) ^ 2)

/-- `twoS`-graded consistency predicate linking `SL(2, C)` BHW Wightman microcausality,
`E_{12}` `2 pi` spin-`1/2` phase, and `FCC12` `MultiFermiFock` `CAR` (vs `CCR` failure). -/
def fccDiracSpinStatsMatch (twoS : ℕ) (ε : ℂ) : Prop :=
  twoS = 1 ∧ (ε = 1 ∨ ε = -1) ∧
  (∀ (u : SpinorTensor 1 0 × SpinorTensor 0 1) (v : SpinorTensor 0 1 × SpinorTensor 1 0),
    wightmanDiracDiag (hermMink 0 1 0 0) u v -
      ε * wightmanDiracDiag (hermMink 0 (-1) 0 0) u v = 0) ∧
  (U64 10 * U64 11) ^ 3 = ((-1 : ℂ) ^ twoS) • (1 : Matrix (Fin 2 × Fin 16 × Fin 2) (Fin 2 × Fin 16 × Fin 2) ℂ) ∧
  (∀ (L : ℕ) (hL : 0 < L) (r4 m : ℝ), 0 ≤ r4 → 0 < m →
    ∀ (x y : Fin 3 → Fin L) (a b : Fin 2 × Fin 2) (ψ : MultiFermiFock (L * L * L * 8)),
    fccDiracField_CAR L hL r4 m x a (fccDiracFieldDag_CAR L hL r4 m y b ψ) +
      fccDiracFieldDag_CAR L hL r4 m y b (fccDiracField_CAR L hL r4 m x a ψ) =
    fccDirac_CAR_t0 L (x - y) a b • ψ) ∧
  (∀ (L : ℕ) (hL4 : 4 ≤ L), Even L → ∀ r4 m : ℝ, 0 ≤ r4 → 0 < m →
    fccDirac_CCR_t0 L r4 m ![⟨1, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] ≠ 0)

/-- `twoS`-graded consistency predicate linking `SL(2, C)` BHW `(1, 1)` vector microcausality,
`SO(3)` `2 pi` spin-`1` phase, and `FCC12` `MultiBosonFock` `CCR` (vs `CAR` failure). -/
def photonSpinStatsMatch (twoS : ℕ) (ε : ℂ) : Prop :=
  twoS = 2 ∧ (ε = 1 ∨ ε = -1) ∧
  (∀ u v : SpinorTensor 1 1,
    wightmanVec11 (hermMink 0 1 0 0) u v -
      ε * wightmanVec11 (hermMink 0 (-1) 0 0) u v = 0) ∧
  rotZ3 (2 * Real.pi) = 1 ∧
  (∀ (L : ℕ), 0 < L → ∀ (ω : (Fin 3 → Fin L) → ℝ), (∀ m, 0 ≤ ω m) →
    ∀ (x y : Fin 3 → ℝ) (i j : Fin 5) (ψ : MultiBosonFock ((Fin 3 → Fin L) × Fin 2)),
    photonField3D_CCR L ω x i (photonField3D_CCR L ω y j ψ) -
      photonField3D_CCR L ω y j (photonField3D_CCR L ω x i ψ) =
    photonCCR3 L ω (x - y) i j • ψ) ∧
  (∀ (L : ℕ), 4 ≤ L → Even L →
    photonCAR3 L (fun m => Photon.omegaFCC (kGrid3 L m 0) (kGrid3 L m 1) (kGrid3 L m 2))
      (intVec3R ![1, 1, 0]) 0 0 ≠ 0)

private lemma hermMinkC_real (t x y z : ℝ) :
    hermMinkC (t : ℂ) (x : ℂ) (y : ℂ) (z : ℂ) = hermMink t x y z := by
  ext i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp [hermMinkC, hermMink]

private lemma sl2cMinkAction_det (L R X : Matrix (Fin 2) (Fin 2) ℂ)
    (hL : L.det = 1) (hR : R.det = 1) :
    (sl2cMinkAction L R X).det = X.det := by
  unfold sl2cMinkAction
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL, hR, one_mul, mul_one]

private lemma sl2cPTPath_det_and_endpoints :
    (∀ s : ℂ, (sl2cPTPathL s).det = 1 ∧ (sl2cPTPathR s).det = 1) ∧
    (sl2cPTPathL 0 = 1 ∧ sl2cPTPathR 0 = 1) ∧
    (sl2cPTPathL 1 = sl2c_PT_L ∧ sl2cPTPathR 1 = sl2c_PT_R) ∧
    (∀ t x y z : ℂ,
      sl2cMinkAction sl2c_PT_L sl2c_PT_R (hermMinkC t x y z) = hermMinkC (-t) (-x) (-y) (-z)) := by
  have hSS := sl2c_spin_statistics_dichotomy.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    unfold sl2cPTPathL sl2cPTPathR
    simp only [Matrix.det_mul, hSS.1, (hSS.2.1 _).1, (hSS.2.1 _).2, mul_one, and_self]
  · constructor <;>
    · ext i j
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp [sl2cPTPathL, sl2cPTPathR, sl2cBoostZ, sl2cRotL, sl2cRotR, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨?_, ?_⟩
    · unfold sl2cPTPathL sl2c_PT_L; simp
    · unfold sl2cPTPathR sl2c_PT_R; simp
  · intro t x y z
    unfold sl2cMinkAction
    rw [hSS.2.2.1, hSS.2.2.2.1, Matrix.transpose_one, Matrix.mul_one, Matrix.neg_mul, Matrix.one_mul]
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [hermMinkC] <;> ring

private lemma actSL2C_diag_scalar_local (twoJL twoJR : ℕ) (cL cR : ℂ) (ψ : SpinorTensor twoJL twoJR) :
    actSL2C twoJL twoJR (cL • 1) (cR • 1) ψ = (cL ^ twoJL * cR ^ twoJR) • ψ := by
  ext idx
  unfold actSL2C
  rw [Finset.sum_eq_single idx]
  · simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Pi.smul_apply]
  · intro idx' _ hne
    by_cases h1 : idx.1 = idx'.1
    · have h2 : idx.2 ≠ idx'.2 := fun heq => hne (Prod.ext h1 heq).symm
      have hex : ∃ b : Fin twoJR, idx.2 b ≠ idx'.2 b := by
        by_contra hall; push Not at hall; exact h2 (funext hall)
      obtain ⟨b, hb⟩ := hex
      have hp : (∏ k : Fin twoJR, (cR • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (idx.2 k) (idx'.2 k)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hb])
      rw [hp, mul_zero, zero_mul]
    · have hex : ∃ a : Fin twoJL, idx.1 a ≠ idx'.1 a := by
        by_contra hall; push Not at hall; exact h1 (funext hall)
      obtain ⟨a, ha⟩ := hex
      have hp : (∏ k : Fin twoJL, (cL • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (idx.1 k) (idx'.1 k)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])
      rw [hp, zero_mul, zero_mul]
  · intro hnin; exact absurd (Finset.mem_univ idx) hnin

/-- **Complexified Bargmann-Hall-Wightman `PT` Parity Lemma (`sl2cPTPathL/R` endpoint `(-1, 1)`):**
Derives `W(-x, u, v) = (-1)^(twoJL + twoJR) * W(x, u, v)` purely from complexified
`SL(2, C) x SL(2, C)` covariance evaluated at endpoint `(-1, 1)` (connected to `(1, 1)` via
`(sl2cPTPathL, sl2cPTPathR)`) and complex bilinearity, with ZERO `PT`-parity assumption. -/
private lemma bhw_pt_parity_from_covariance (twoJL twoJR : ℕ)
    (W : Matrix (Fin 2) (Fin 2) ℂ → SpinorTensor twoJL twoJR → SpinorTensor twoJR twoJL → ℂ)
    (hSmulL : ∀ X (c : ℂ) u v, W X (c • u) v = c * W X u v)
    (hSmulR : ∀ X (c : ℂ) u v, W X u (c • v) = c * W X u v)
    (hCov : ∀ (L R : Matrix (Fin 2) (Fin 2) ℂ), L.det = 1 → R.det = 1 →
      ∀ X u v, W (sl2cMinkAction L R X) (actSL2C twoJL twoJR L R u) (actSL2C twoJR twoJL L R v) = W X u v)
    (t x y z : ℂ) (u : SpinorTensor twoJL twoJR) (v : SpinorTensor twoJR twoJL) :
    W (hermMinkC (-t) (-x) (-y) (-z)) u v =
      ((-1 : ℂ) ^ (twoJL + twoJR)) * W (hermMinkC t x y z) u v := by
  have hSS := sl2c_spin_statistics_dichotomy.1
  have hPT_act := sl2cPTPath_det_and_endpoints.2.2.2 t x y z
  have hcov_pt := hCov sl2c_PT_L sl2c_PT_R hSS.2.2.2.2.1 hSS.2.2.2.2.2.1 (hermMinkC t x y z) u v
  rw [hPT_act, hSS.2.2.1, hSS.2.2.2.1] at hcov_pt
  have hu : actSL2C twoJL twoJR (-1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) u =
      ((-1 : ℂ) ^ twoJL) • u := by
    simpa [neg_one_smul, one_smul, one_pow, mul_one] using
      actSL2C_diag_scalar_local twoJL twoJR (-1 : ℂ) (1 : ℂ) u
  have hv : actSL2C twoJR twoJL (-1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) v =
      ((-1 : ℂ) ^ twoJR) • v := by
    simpa [neg_one_smul, one_smul, one_pow, mul_one] using
      actSL2C_diag_scalar_local twoJR twoJL (-1 : ℂ) (1 : ℂ) v
  rw [hu, hv, hSmulL, hSmulR] at hcov_pt
  have hpow_sq : ((-1 : ℂ) ^ (twoJL + twoJR)) * ((-1 : ℂ) ^ (twoJL + twoJR)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hmul := congrArg (fun q => ((-1 : ℂ) ^ (twoJL + twoJR)) * q) hcov_pt
  calc W (hermMinkC (-t) (-x) (-y) (-z)) u v
      = (((-1 : ℂ) ^ (twoJL + twoJR)) * ((-1 : ℂ) ^ (twoJL + twoJR))) *
          W (hermMinkC (-t) (-x) (-y) (-z)) u v := by rw [hpow_sq, one_mul]
    _ = ((-1 : ℂ) ^ (twoJL + twoJR)) *
          ((-1 : ℂ) ^ twoJL * ((-1 : ℂ) ^ twoJR * W (hermMinkC (-t) (-x) (-y) (-z)) u v)) := by
          rw [pow_add]; ring
    _ = ((-1 : ℂ) ^ (twoJL + twoJR)) * W (hermMinkC t x y z) u v := hmul

private lemma sl2c_eps_intertwiner (L : Matrix (Fin 2) (Fin 2) ℂ) (hL : L.det = 1) :
    Lᵀ * sl2cEps2 * L = sl2cEps2 ∧ Lᵀ * sl2cEps2ᵀ * L = sl2cEps2ᵀ := by
  have hd : L 0 0 * L 1 1 - L 0 1 * L 1 0 = 1 := by
    rw [← Matrix.det_fin_two L]; exact hL
  have h1 : Lᵀ * sl2cEps2 * L = sl2cEps2 := by
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, sl2cEps2, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two]
    · ring
    · linear_combination hd
    · linear_combination -hd
    · ring
  have h2 : Lᵀ * sl2cEps2ᵀ * L = sl2cEps2ᵀ := by
    have ht : sl2cEps2ᵀ = -sl2cEps2 := by
      ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp [sl2cEps2]
    rw [ht, Matrix.mul_neg, Matrix.neg_mul, h1]
  exact ⟨h1, h2⟩

private lemma mulVec_dot_mulVec (M N : Matrix (Fin 2) (Fin 2) ℂ) (x y : Fin 2 → ℂ) :
    (M *ᵥ x) ⬝ᵥ (N *ᵥ y) = x ⬝ᵥ ((Mᵀ * N) *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec]

private lemma actSL2C_00 (L R : Matrix (Fin 2) (Fin 2) ℂ) (u : SpinorTensor 0 0) :
    actSL2C 0 0 L R u = u := by
  ext ⟨f1, f2⟩
  unfold actSL2C
  rw [Finset.sum_eq_single (f1, f2)]
  · simp
  · intro ⟨g1, g2⟩ _ hne
    exfalso; apply hne
    ext i <;> exact Fin.elim0 i
  · intro hnin; exact absurd (Finset.mem_univ _) hnin

private lemma actSL2C_10 (L R : Matrix (Fin 2) (Fin 2) ℂ) (u : SpinorTensor 1 0) :
    (fun a : Fin 2 => actSL2C 1 0 L R u (fun _ => a, Fin.elim0)) =
      L *ᵥ (fun b => u (fun _ => b, Fin.elim0)) := by
  let e : Fin 2 ≃ (Fin 1 → Fin 2) × (Fin 0 → Fin 2) :=
    { toFun := fun b => (fun _ => b, Fin.elim0)
      invFun := fun p => p.1 0
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext (funext fun i => by rw [Fin.eq_zero i]) (funext fun i => Fin.elim0 i) }
  ext a
  unfold actSL2C
  rw [← Fintype.sum_equiv e (fun b => L a b * u (fun _ => b, Fin.elim0))]
  · simp [Matrix.mulVec, dotProduct]
  · intro b
    simp [e]

private lemma actSL2C_01 (L R : Matrix (Fin 2) (Fin 2) ℂ) (v : SpinorTensor 0 1) :
    (fun a : Fin 2 => actSL2C 0 1 L R v (Fin.elim0, fun _ => a)) =
      R *ᵥ (fun b => v (Fin.elim0, fun _ => b)) := by
  let e : Fin 2 ≃ (Fin 0 → Fin 2) × (Fin 1 → Fin 2) :=
    { toFun := fun b => (Fin.elim0, fun _ => b)
      invFun := fun p => p.2 0
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext (funext fun i => Fin.elim0 i) (funext fun i => by rw [Fin.eq_zero i]) }
  ext a
  unfold actSL2C
  rw [← Fintype.sum_equiv e (fun b => R a b * v (Fin.elim0, fun _ => b))]
  · simp [Matrix.mulVec, dotProduct]
  · intro b
    simp [e]

private lemma actSL2C_11 (L R : Matrix (Fin 2) (Fin 2) ℂ) (u : SpinorTensor 1 1) :
    Matrix.of (fun a b => actSL2C 1 1 L R u (fun _ => a, fun _ => b)) =
      L * (Matrix.of fun a b => u (fun _ => a, fun _ => b)) * Rᵀ := by
  let e : Fin 2 × Fin 2 ≃ (Fin 1 → Fin 2) × (Fin 1 → Fin 2) :=
    { toFun := fun p => (fun _ => p.1, fun _ => p.2)
      invFun := fun q => (q.1 0, q.2 0)
      left_inv := fun _ => rfl
      right_inv := fun q => Prod.ext (funext fun i => by rw [Fin.eq_zero i])
        (funext fun i => by rw [Fin.eq_zero i]) }
  ext a b
  unfold actSL2C
  rw [Matrix.of_apply]
  rw [← Fintype.sum_equiv e (fun p => L a p.1 * R b p.2 * u (fun _ => p.1, fun _ => p.2))]
  · simp [Fintype.sum_prod_type, Matrix.mul_apply, Matrix.transpose_apply]
    ring
  · intro p
    simp [e]

private lemma pairEps_smul_left (c : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    pairEps (c • A) B = c * pairEps A B := by
  unfold pairEps
  rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul]

private lemma pairEps_smul_right (c : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    pairEps A (c • B) = c * pairEps A B := by
  unfold pairEps
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

private lemma wightmanWeylL_cov (L R X : Matrix (Fin 2) (Fin 2) ℂ)
    (hL : L.det = 1) (hR : R.det = 1) (u : SpinorTensor 1 0) (v : SpinorTensor 0 1) :
    wightmanWeylL (sl2cMinkAction L R X) (actSL2C 1 0 L R u) (actSL2C 0 1 L R v) =
      wightmanWeylL X u v := by
  have hL' := (sl2c_eps_intertwiner L hL).2
  have hR' := (sl2c_eps_intertwiner R hR).1
  have hmat : (sl2cEps2 * L)ᵀ * (sl2cMinkAction L R X * sl2cEps2 * R) =
      sl2cEps2ᵀ * X * sl2cEps2 := by
    unfold sl2cMinkAction
    rw [Matrix.transpose_mul]
    calc (Lᵀ * sl2cEps2ᵀ) * (L * X * Rᵀ * sl2cEps2 * R)
        = (Lᵀ * sl2cEps2ᵀ * L) * X * (Rᵀ * sl2cEps2 * R) := by simp only [Matrix.mul_assoc]
      _ = sl2cEps2ᵀ * X * sl2cEps2 := by rw [hL', hR']
  unfold wightmanWeylL
  rw [sl2cMinkAction_det L R X hL hR,
    show (fun a => actSL2C 1 0 L R u (fun _ => a, Fin.elim0)) =
      L *ᵥ (fun b => u (fun _ => b, Fin.elim0)) from actSL2C_10 L R u,
    show (fun b => actSL2C 0 1 L R v (Fin.elim0, fun _ => b)) =
      R *ᵥ (fun b => v (Fin.elim0, fun _ => b)) from actSL2C_01 L R v]
  congr 1
  calc (sl2cEps2 *ᵥ (L *ᵥ fun b => u (fun _ => b, Fin.elim0))) ⬝ᵥ
        (sl2cMinkAction L R X *ᵥ (sl2cEps2 *ᵥ (R *ᵥ fun b => v (Fin.elim0, fun _ => b))))
      = ((sl2cEps2 * L) *ᵥ fun b => u (fun _ => b, Fin.elim0)) ⬝ᵥ
          ((sl2cMinkAction L R X * sl2cEps2 * R) *ᵥ fun b => v (Fin.elim0, fun _ => b)) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = (fun b => u (fun _ => b, Fin.elim0)) ⬝ᵥ
          (((sl2cEps2 * L)ᵀ * (sl2cMinkAction L R X * sl2cEps2 * R)) *ᵥ
            fun b => v (Fin.elim0, fun _ => b)) := mulVec_dot_mulVec _ _ _ _
    _ = (fun b => u (fun _ => b, Fin.elim0)) ⬝ᵥ
          ((sl2cEps2ᵀ * X * sl2cEps2) *ᵥ fun b => v (Fin.elim0, fun _ => b)) := by rw [hmat]
    _ = (fun b => u (fun _ => b, Fin.elim0)) ⬝ᵥ
          ((sl2cEps2ᵀ * X) *ᵥ (sl2cEps2 *ᵥ fun b => v (Fin.elim0, fun _ => b))) := by
          rw [← Matrix.mulVec_mulVec]
    _ = (sl2cEps2 *ᵥ fun a => u (fun _ => a, Fin.elim0)) ⬝ᵥ
          (X *ᵥ (sl2cEps2 *ᵥ fun b => v (Fin.elim0, fun _ => b))) := by
          rw [← mulVec_dot_mulVec]

private lemma wightmanWeylR_cov (L R X : Matrix (Fin 2) (Fin 2) ℂ)
    (hL : L.det = 1) (hR : R.det = 1) (u : SpinorTensor 0 1) (v : SpinorTensor 1 0) :
    wightmanWeylR (sl2cMinkAction L R X) (actSL2C 0 1 L R u) (actSL2C 1 0 L R v) =
      wightmanWeylR X u v := by
  have hL' := (sl2c_eps_intertwiner L hL).1
  have hR' := (sl2c_eps_intertwiner R hR).2
  have hmat : (sl2cEps2 * R)ᵀ * ((sl2cMinkAction L R X)ᵀ * sl2cEps2 * L) =
      sl2cEps2ᵀ * Xᵀ * sl2cEps2 := by
    unfold sl2cMinkAction
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc _
        = (Rᵀ * sl2cEps2ᵀ * R) * Xᵀ * (Lᵀ * sl2cEps2 * L) := by simp only [Matrix.mul_assoc]
      _ = sl2cEps2ᵀ * Xᵀ * sl2cEps2 := by rw [hR', hL']
  have hu := actSL2C_01 L R u
  have hv := actSL2C_10 L R v
  unfold wightmanWeylR
  rw [sl2cMinkAction_det L R X hL hR, hu, hv]
  congr 1
  calc (sl2cEps2 *ᵥ (R *ᵥ fun b => u (Fin.elim0, fun _ => b))) ⬝ᵥ
        ((sl2cMinkAction L R X)ᵀ *ᵥ (sl2cEps2 *ᵥ (L *ᵥ fun b => v (fun _ => b, Fin.elim0))))
      = ((sl2cEps2 * R) *ᵥ fun b => u (Fin.elim0, fun _ => b)) ⬝ᵥ
          (((sl2cMinkAction L R X)ᵀ * sl2cEps2 * L) *ᵥ fun b => v (fun _ => b, Fin.elim0)) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = (fun b => u (Fin.elim0, fun _ => b)) ⬝ᵥ
          (((sl2cEps2 * R)ᵀ * ((sl2cMinkAction L R X)ᵀ * sl2cEps2 * L)) *ᵥ
            fun b => v (fun _ => b, Fin.elim0)) := mulVec_dot_mulVec _ _ _ _
    _ = (fun b => u (Fin.elim0, fun _ => b)) ⬝ᵥ
          ((sl2cEps2ᵀ * Xᵀ * sl2cEps2) *ᵥ fun b => v (fun _ => b, Fin.elim0)) := by rw [hmat]
    _ = (fun b => u (Fin.elim0, fun _ => b)) ⬝ᵥ
          ((sl2cEps2ᵀ * Xᵀ) *ᵥ (sl2cEps2 *ᵥ fun b => v (fun _ => b, Fin.elim0))) := by
          rw [← Matrix.mulVec_mulVec]
    _ = (sl2cEps2 *ᵥ fun a => u (Fin.elim0, fun _ => a)) ⬝ᵥ
          (Xᵀ *ᵥ (sl2cEps2 *ᵥ fun b => v (fun _ => b, Fin.elim0))) := by
          rw [← mulVec_dot_mulVec]

private lemma sl2c_pairEps_cov (L R A B : Matrix (Fin 2) (Fin 2) ℂ)
    (hL : L.det = 1) (hR : R.det = 1) :
    pairEps (L * A * Rᵀ) (L * B * Rᵀ) = pairEps A B := by
  have hL' := (sl2c_eps_intertwiner L hL).2
  have hR' := (sl2c_eps_intertwiner R hR).1
  unfold pairEps
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  calc _
      = Matrix.trace ((sl2cEps2 * (R * Aᵀ * Lᵀ) * sl2cEps2ᵀ * (L * B)) * Rᵀ) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace (Rᵀ * (sl2cEps2 * (R * Aᵀ * Lᵀ) * sl2cEps2ᵀ * (L * B))) :=
          Matrix.trace_mul_comm _ Rᵀ
    _ = Matrix.trace ((Rᵀ * sl2cEps2 * R) * Aᵀ * (Lᵀ * sl2cEps2ᵀ * L) * B) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace (sl2cEps2 * Aᵀ * sl2cEps2ᵀ * B) := by rw [hR', hL']

private lemma wightmanVec11_cov (L R X : Matrix (Fin 2) (Fin 2) ℂ)
    (hL : L.det = 1) (hR : R.det = 1) (u v : SpinorTensor 1 1) :
    wightmanVec11 (sl2cMinkAction L R X) (actSL2C 1 1 L R u) (actSL2C 1 1 L R v) =
      wightmanVec11 X u v := by
  have hx : sl2cMinkAction L R X = L * X * Rᵀ := rfl
  unfold wightmanVec11
  dsimp only
  rw [sl2cMinkAction_det L R X hL hR, actSL2C_11, actSL2C_11, hx,
    sl2c_pairEps_cov L R _ _ hL hR, sl2c_pairEps_cov L R _ _ hL hR,
    sl2c_pairEps_cov L R _ _ hL hR]

private lemma wightman_kernels_covariance_and_pt_jost :
    (∀ (L R : Matrix (Fin 2) (Fin 2) ℂ), L.det = 1 → R.det = 1 → ∀ X,
      (∀ u v : SpinorTensor 0 0,
        wightmanScalar0 (sl2cMinkAction L R X) (actSL2C 0 0 L R u) (actSL2C 0 0 L R v) =
          wightmanScalar0 X u v) ∧
      (∀ (u : SpinorTensor 1 0) (v : SpinorTensor 0 1),
        wightmanWeylL (sl2cMinkAction L R X) (actSL2C 1 0 L R u) (actSL2C 0 1 L R v) =
          wightmanWeylL X u v) ∧
      (∀ (u : SpinorTensor 0 1) (v : SpinorTensor 1 0),
        wightmanWeylR (sl2cMinkAction L R X) (actSL2C 0 1 L R u) (actSL2C 1 0 L R v) =
          wightmanWeylR X u v) ∧
      (∀ (u : SpinorTensor 1 0 × SpinorTensor 0 1) (v : SpinorTensor 0 1 × SpinorTensor 1 0),
        wightmanDiracDiag (sl2cMinkAction L R X) (actSL2C 1 0 L R u.1, actSL2C 0 1 L R u.2)
          (actSL2C 0 1 L R v.1, actSL2C 1 0 L R v.2) =
          wightmanDiracDiag X u v) ∧
      (∀ u v : SpinorTensor 1 1,
        wightmanVec11 (sl2cMinkAction L R X) (actSL2C 1 1 L R u) (actSL2C 1 1 L R v) =
          wightmanVec11 X u v)) ∧
    ((∀ (t x y z : ℝ) (u v : SpinorTensor 0 0),
        wightmanScalar0 (hermMink (-t) (-x) (-y) (-z)) u v = wightmanScalar0 (hermMink t x y z) u v) ∧
      (∀ (t x y z : ℝ) (u : SpinorTensor 1 0 × SpinorTensor 0 1) (v : SpinorTensor 0 1 × SpinorTensor 1 0),
        wightmanDiracDiag (hermMink (-t) (-x) (-y) (-z)) u v = -wightmanDiracDiag (hermMink t x y z) u v) ∧
      (∀ (t x y z : ℝ) (u v : SpinorTensor 1 1),
        wightmanVec11 (hermMink (-t) (-x) (-y) (-z)) u v = wightmanVec11 (hermMink t x y z) u v)) ∧
    ((∃ u0 v0 : SpinorTensor 0 0, wightmanScalar0 (hermMink 0 1 0 0) u0 v0 = 1) ∧
      (∃ (u0 : SpinorTensor 1 0 × SpinorTensor 0 1) (v0 : SpinorTensor 0 1 × SpinorTensor 1 0),
        wightmanDiracDiag (hermMink 0 1 0 0) u0 v0 = 2) ∧
      (∃ u0 : SpinorTensor 1 1, wightmanVec11 (hermMink 0 1 0 0) u0 u0 = 1)) := by
  have hcov0 : ∀ L R X (hL : L.det = 1) (hR : R.det = 1) (u v : SpinorTensor 0 0),
      wightmanScalar0 (sl2cMinkAction L R X) (actSL2C 0 0 L R u) (actSL2C 0 0 L R v) =
        wightmanScalar0 X u v := fun L R X hL hR u v => by
    unfold wightmanScalar0
    rw [actSL2C_00, actSL2C_00, sl2cMinkAction_det L R X hL hR]
  have hcovL := wightmanWeylL_cov
  have hcovR := wightmanWeylR_cov
  have hcov11 := wightmanVec11_cov
  refine ⟨fun L R hL hR X => ⟨hcov0 L R X hL hR, hcovL L R X hL hR, hcovR L R X hL hR,
      fun u v => by unfold wightmanDiracDiag; rw [hcovL L R X hL hR, hcovR L R X hL hR],
      hcov11 L R X hL hR⟩, ?_, ?_⟩
  · have hpt0 := bhw_pt_parity_from_covariance 0 0 wightmanScalar0
      (fun X c u v => by unfold wightmanScalar0; simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun X c u v => by unfold wightmanScalar0; simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun L R hL hR X u v => hcov0 L R X hL hR u v)
    have hptL := bhw_pt_parity_from_covariance 1 0 wightmanWeylL
      (fun X c u v => by
        unfold wightmanWeylL
        rw [show (fun a => (c • u) (fun _ => a, Fin.elim0)) =
            c • (fun a => u (fun _ => a, Fin.elim0)) from rfl,
          Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul]
        ring)
      (fun X c u v => by
        unfold wightmanWeylL
        rw [show (fun b => (c • v) (Fin.elim0, fun _ => b)) =
            c • (fun b => v (Fin.elim0, fun _ => b)) from rfl,
          Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
        ring)
      (fun L R hL hR X u v => hcovL L R X hL hR u v)
    have hptR := bhw_pt_parity_from_covariance 0 1 wightmanWeylR
      (fun X c u v => by
        unfold wightmanWeylR
        rw [show (fun a => (c • u) (Fin.elim0, fun _ => a)) =
            c • (fun a => u (Fin.elim0, fun _ => a)) from rfl,
          Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul]
        ring)
      (fun X c u v => by
        unfold wightmanWeylR
        rw [show (fun b => (c • v) (fun _ => b, Fin.elim0)) =
            c • (fun b => v (fun _ => b, Fin.elim0)) from rfl,
          Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
        ring)
      (fun L R hL hR X u v => hcovR L R X hL hR u v)
    have hpt11 := bhw_pt_parity_from_covariance 1 1 wightmanVec11
      (fun X c u v => by
        unfold wightmanVec11
        dsimp only
        rw [show (Matrix.of fun a b => (c • u) (fun _ => a, fun _ => b)) =
            c • (Matrix.of fun a b => u (fun _ => a, fun _ => b)) from rfl,
          pairEps_smul_left, pairEps_smul_left]
        ring)
      (fun X c u v => by
        unfold wightmanVec11
        dsimp only
        rw [show (Matrix.of fun a b => (c • v) (fun _ => a, fun _ => b)) =
            c • (Matrix.of fun a b => v (fun _ => a, fun _ => b)) from rfl,
          pairEps_smul_right, pairEps_smul_right]
        ring)
      (fun L R hL hR X u v => hcov11 L R X hL hR u v)
    refine ⟨fun t x y z u v => ?_, fun t x y z u v => ?_, fun t x y z u v => ?_⟩
    · have h := hpt0 (t : ℂ) (x : ℂ) (y : ℂ) (z : ℂ) u v
      simpa [← Complex.ofReal_neg, hermMinkC_real] using h
    · have hL := hptL (t : ℂ) (x : ℂ) (y : ℂ) (z : ℂ) u.1 v.1
      have hR := hptR (t : ℂ) (x : ℂ) (y : ℂ) (z : ℂ) u.2 v.2
      simp only [← Complex.ofReal_neg, hermMinkC_real, pow_one, add_zero, zero_add] at hL hR
      unfold wightmanDiracDiag
      rw [hL, hR]; ring
    · have h := hpt11 (t : ℂ) (x : ℂ) (y : ℂ) (z : ℂ) u v
      simpa [← Complex.ofReal_neg, hermMinkC_real] using h
  · have hdetX0 : (hermMink 0 1 0 0).det = -1 := by
      simp [hermMink, Matrix.det_fin_two_of]
    refine ⟨⟨fun _ => 1, fun _ => 1, ?_⟩,
        ⟨(fun p => if p.1 0 = 0 then 0 else -1, fun p => if p.2 0 = 0 then 0 else -1),
         (fun p => if p.2 0 = 0 then 1 else 0, fun p => if p.1 0 = 0 then 1 else 0), ?_⟩,
        ⟨fun p => hermMink 0 0 1 0 (p.1 0) (p.2 0), ?_⟩⟩
    · simp [wightmanScalar0, hdetX0]
    · unfold wightmanDiracDiag wightmanWeylL wightmanWeylR
      rw [hdetX0]
      simp [sl2cEps2, hermMink, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    · have h1 : pairEps (Matrix.of fun a b => hermMink 0 0 1 0 a b)
          (Matrix.of fun a b => hermMink 0 0 1 0 a b) = -2 := by
        unfold pairEps
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, sl2cEps2, hermMink, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        rw [Complex.ofReal_zero, Complex.ofReal_one]
        linear_combination (2 : ℂ) * Complex.I_sq
      have h2 : pairEps (Matrix.of fun a b => hermMink 0 0 1 0 a b) (hermMink 0 1 0 0) = 0 := by
        unfold pairEps
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, sl2cEps2, hermMink, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        rw [Complex.ofReal_zero, Complex.ofReal_one]
        ring
      have h3 : pairEps (hermMink 0 1 0 0)
          (Matrix.of fun a b => hermMink 0 0 1 0 a b) = 0 := by
        unfold pairEps
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, sl2cEps2, hermMink, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        rw [Complex.ofReal_zero, Complex.ofReal_one]
        ring
      unfold wightmanVec11
      rw [hdetX0]
      dsimp only
      rw [h1, h2, h3]
      norm_num

private lemma bhw_pauli_wightman_dichotomy (twoJL twoJR : ℕ)
    (W : Matrix (Fin 2) (Fin 2) ℂ → SpinorTensor twoJL twoJR → SpinorTensor twoJR twoJL → ℂ)
    (hSmulL : ∀ X (c : ℂ) u v, W X (c • u) v = c * W X u v)
    (hSmulR : ∀ X (c : ℂ) u v, W X u (c • v) = c * W X u v)
    (hCov : ∀ (L R : Matrix (Fin 2) (Fin 2) ℂ), L.det = 1 → R.det = 1 →
      ∀ X u v, W (sl2cMinkAction L R X) (actSL2C twoJL twoJR L R u) (actSL2C twoJR twoJL L R v) = W X u v)
    (t x y z : ℝ) (u : SpinorTensor twoJL twoJR) (v : SpinorTensor twoJR twoJL)
    (hWne : W (hermMink t x y z) u v ≠ 0) (ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
    W (hermMink t x y z) u v - ε * W (hermMink (-t) (-x) (-y) (-z)) u v = 0 ↔
      ε = (-1 : ℂ) ^ (twoJL + twoJR) := by
  have hPT := bhw_pt_parity_from_covariance twoJL twoJR W hSmulL hSmulR hCov t x y z u v
  simp only [← Complex.ofReal_neg, hermMinkC_real] at hPT
  exact (sl2c_spin_statistics_dichotomy.2.2.1 (twoJL + twoJR) ε
    (fun q => W (hermMink (q 0) (q 1) (q 2) (q 3)) u v) ![t, x, y, z] hε hWne
    (by simpa using hPT)).1

/-- **Headline Theorem 2 (`SpinStatistics_NonCircularBHW_SL2CCovariance_And_FCC12_CRY163`, `CRY-163`, `shape, not a result`):**
Closes Audit `CQ`/`DA` Blocker 3 non-circularly and links `SL(2, C)` BHW spin-statistics to
Gem #15's `MultiFermiFock`, `MultiBosonFock`, `Krein`, general-`L` lattice fields, and `E_{12}`:
1. Complexified BHW `PT` parity `bhw_pt_parity_from_covariance` evaluated at endpoint `(-1, 1)`
   along the continuous `det = 1` path `(sl2cPTPathL, sl2cPTPathR)` from `(1, 1)` to `(-1, 1)`
   + derived dichotomy `eps = (-1)^(2s)` without assuming `W(-x) = (-1)^(2s) W(x)`.
2. Explicit covariant free kernels `wightmanScalar0`, `wightmanWeylL`, `wightmanWeylR`,
   `wightmanDiracDiag`, `wightmanVec11` obeying unmodified `actSL2C` covariance, derived `PT` parity,
   positive Jost witnesses at `(0, 1, 0, 0)`, and forced `CAR`/`CCR`.
3. End-to-end linkage `fccDiracSpinStatsMatch 1 eps <-> eps = -1` (plus `E_{12}` `(U64 10 * U64 11)^3 = -1`,
   `R_SG_E12`, `MultiFermiFock` Pauli exclusion, `dirac1D_CCR_t0` `L >= 3`, `fccDirac_CCR_t0` even `L >= 4`,
   and `Krein` `ghostNorm (2k+1) < 0`).
4. End-to-end linkage `photonSpinStatsMatch 2 eps <-> eps = 1` (plus `rotZ3 (2 pi) = 1`,
   `MultiBosonFock` unbounded occupation, and `photonCAR3` even `L >= 4` at `[1, 1, 0]`). -/
theorem SpinStatistics_NonCircularBHW_SL2CCovariance_And_FCC12_CRY163 :
    ((∀ s : ℂ, (sl2cPTPathL s).det = 1 ∧ (sl2cPTPathR s).det = 1) ∧
      (sl2cPTPathL 0 = 1 ∧ sl2cPTPathR 0 = 1 ∧ sl2cPTPathL 1 = sl2c_PT_L ∧ sl2cPTPathR 1 = sl2c_PT_R) ∧
      (∀ (twoJL twoJR : ℕ)
        (W : Matrix (Fin 2) (Fin 2) ℂ → SpinorTensor twoJL twoJR → SpinorTensor twoJR twoJL → ℂ),
        (∀ X (c : ℂ) u v, W X (c • u) v = c * W X u v) →
        (∀ X (c : ℂ) u v, W X u (c • v) = c * W X u v) →
        (∀ (L R : Matrix (Fin 2) (Fin 2) ℂ), L.det = 1 → R.det = 1 →
          ∀ X u v, W (sl2cMinkAction L R X) (actSL2C twoJL twoJR L R u) (actSL2C twoJR twoJL L R v) = W X u v) →
        (∀ t x y z : ℝ, ∀ u v,
          W (hermMink (-t) (-x) (-y) (-z)) u v =
            ((-1 : ℂ) ^ (twoJL + twoJR)) * W (hermMink t x y z) u v) ∧
        (∀ t x y z : ℝ, ∀ u v, W (hermMink t x y z) u v ≠ 0 →
          ∀ ε : ℂ, (ε = 1 ∨ ε = -1) →
          (W (hermMink t x y z) u v - ε * W (hermMink (-t) (-x) (-y) (-z)) u v = 0 ↔
            ε = (-1 : ℂ) ^ (twoJL + twoJR))))) ∧
    ((∀ (L R : Matrix (Fin 2) (Fin 2) ℂ), L.det = 1 → R.det = 1 → ∀ X,
        (∀ u v : SpinorTensor 0 0,
          wightmanScalar0 (sl2cMinkAction L R X) (actSL2C 0 0 L R u) (actSL2C 0 0 L R v) =
            wightmanScalar0 X u v) ∧
        (∀ (u : SpinorTensor 1 0) (v : SpinorTensor 0 1),
          wightmanWeylL (sl2cMinkAction L R X) (actSL2C 1 0 L R u) (actSL2C 0 1 L R v) =
            wightmanWeylL X u v) ∧
        (∀ (u : SpinorTensor 0 1) (v : SpinorTensor 1 0),
          wightmanWeylR (sl2cMinkAction L R X) (actSL2C 0 1 L R u) (actSL2C 1 0 L R v) =
            wightmanWeylR X u v) ∧
        (∀ (u : SpinorTensor 1 0 × SpinorTensor 0 1) (v : SpinorTensor 0 1 × SpinorTensor 1 0),
          wightmanDiracDiag (sl2cMinkAction L R X) (actSL2C 1 0 L R u.1, actSL2C 0 1 L R u.2)
            (actSL2C 0 1 L R v.1, actSL2C 1 0 L R v.2) =
            wightmanDiracDiag X u v) ∧
        (∀ u v : SpinorTensor 1 1,
          wightmanVec11 (sl2cMinkAction L R X) (actSL2C 1 1 L R u) (actSL2C 1 1 L R v) =
            wightmanVec11 X u v)) ∧
      (∃ u0 v0 : SpinorTensor 0 0, wightmanScalar0 (hermMink 0 1 0 0) u0 v0 = 1) ∧
      (∃ (u0 : SpinorTensor 1 0 × SpinorTensor 0 1) (v0 : SpinorTensor 0 1 × SpinorTensor 1 0),
        wightmanDiracDiag (hermMink 0 1 0 0) u0 v0 = 2) ∧
      (∃ u0 : SpinorTensor 1 1, wightmanVec11 (hermMink 0 1 0 0) u0 u0 = 1)) ∧
    ((∀ ε : ℂ, (ε = 1 ∨ ε = -1) → (fccDiracSpinStatsMatch 1 ε ↔ ε = -1)) ∧
      fccDiracSpinStatsMatch 1 (-1) ∧ ¬ fccDiracSpinStatsMatch 1 1 ∧
      (∀ (L : ℕ) (hL : 3 ≤ L) (m : ℝ), dirac1D_CCR_t0 L m ⟨1, by omega⟩ ≠ 0) ∧
      (∀ k : ℕ, (kreinInner (2 * k + 1) (dKreinSharp^[2 * k + 1] (ketBose 0 0))
        (dKreinSharp^[2 * k + 1] (ketBose 0 0))).re < 0) ∧
      (∀ {N : ℕ} (m : Fin N) (ψ : MultiFermiFock N), fDagMulti m (fDagMulti m ψ) = 0)) ∧
    ((∀ ε : ℂ, (ε = 1 ∨ ε = -1) → (photonSpinStatsMatch 2 ε ↔ ε = 1)) ∧
      photonSpinStatsMatch 2 1 ∧ ¬ photonSpinStatsMatch 2 (-1) ∧
      (∀ {M : Type} [DecidableEq M] (m : M) (n : ℕ),
        (bDagMulti m)^[n] (ketMultiBoson (M := M) (fun _ => 0)) ≠ 0)) := by
  have hPT := sl2cPTPath_det_and_endpoints
  have hK := wightman_kernels_covariance_and_pt_jost
  have h2pi := CleanCrystal_SpinStatistics_FockPositivity_Microcausality_And_2PiPhase.2.2.2
  have hSS := sl2c_spin_statistics_dichotomy
  have hDirMatch : fccDiracSpinStatsMatch 1 (-1) := by
    refine ⟨rfl, Or.inr rfl, fun u v => ?_, ?_, ?_, ?_⟩
    · have hneg := hK.2.1.2.1 0 1 0 0 u v
      norm_num at hneg
      rw [hneg]; ring
    · rw [h2pi.1.1]; simp
    · intro L hL r4 m hr4 hm x y a b ψ
      exact (fccDiracField_derivations L hL r4 m hr4 hm x y a b).1 ψ
    · intro L hL4 hLe r4 m hr4 hm
      exact (fccDirac_CCR_t0_even_L L hL4 hLe r4 m hr4 hm).2
  have hPhMatch : photonSpinStatsMatch 2 1 := by
    refine ⟨rfl, Or.inl rfl, fun u v => ?_, h2pi.2.2.1, ?_, ?_⟩
    · have hneg := hK.2.1.2.2 0 1 0 0 u v
      norm_num at hneg
      rw [hneg]; ring
    · intro L hL ω hω x y i j ψ
      exact (photonField3D_derivations L hL ω hω x y i j).1 ψ
    · exact photonCAR3_even_L.2.2.1
  have hDirOnlyNeg : ∀ ε : ℂ, fccDiracSpinStatsMatch 1 ε → ε = -1 := fun ε hm => by
    obtain ⟨u0, v0, hw0⟩ := hK.2.2.2.1
    have hneg := hK.2.1.2.1 0 1 0 0 u0 v0
    norm_num at hneg
    have hmicro := hm.2.2.1 u0 v0
    rw [hneg, hw0] at hmicro
    rcases hm.2.1 with rfl | rfl
    · norm_num at hmicro
    · rfl
  have hPhOnlyPos : ∀ ε : ℂ, photonSpinStatsMatch 2 ε → ε = 1 := fun ε hm => by
    obtain ⟨u0, hw0⟩ := hK.2.2.2.2
    have hneg := hK.2.1.2.2 0 1 0 0 u0 u0
    norm_num at hneg
    have hmicro := hm.2.2.1 u0 u0
    rw [hneg, hw0] at hmicro
    rcases hm.2.1 with rfl | rfl
    · rfl
    · norm_num at hmicro
  refine ⟨⟨hPT.1, ⟨hPT.2.1.1, hPT.2.1.2, hPT.2.2.1.1, hPT.2.2.1.2⟩,
      fun twoJL twoJR W hL hR hCov => ⟨fun t x y z u v => ?_, fun t x y z u v hne ε hε => ?_⟩⟩,
    ⟨hK.1, hK.2.2.1, hK.2.2.2.1, hK.2.2.2.2⟩,
    ⟨fun ε _ => ?_, hDirMatch, ?_, fun L hL m => (dirac1D_CCR_t0_general_L L hL m).2,
      (krein_operator_closure 1).2.2.2.2.2.2,
      fun m ψ => (hSS.2.2.2.2.1 m m ψ).2⟩,
    ⟨fun ε _ => ?_, hPhMatch, ?_, fun m n => (hSS.2.2.2.2.2 m m (ketMultiBoson (fun _ => 0)) n).2⟩⟩
  · have h := bhw_pt_parity_from_covariance twoJL twoJR W hL hR hCov (t : ℂ) (x : ℂ) (y : ℂ) (z : ℂ) u v
    simpa [← Complex.ofReal_neg, hermMinkC_real] using h
  · exact bhw_pauli_wightman_dichotomy twoJL twoJR W hL hR hCov t x y z u v hne ε hε
  · exact ⟨hDirOnlyNeg ε, by rintro rfl; exact hDirMatch⟩
  · intro hbad
    have hcontra := hDirOnlyNeg 1 hbad
    norm_num at hcontra
  · exact ⟨hPhOnlyPos ε, by rintro rfl; exact hPhMatch⟩
  · intro hbad
    have hcontra := hPhOnlyPos (-1) hbad
    norm_num at hcontra


/-! ## §3. `CRY-141` (`COS-020`): `4 + d` Weyl Reduction, Coupled FLRW, `N_e >= 60`, & Exit -/

/-- `(4 + d)` Jordan-frame minisuperspace Einstein-Hilbert + internal curvature + matter Lagrangian
written in Einstein-frame variables (`H_E = aE' / aE`, `H_bE = b' / b`). -/
noncomputable def weyl4dRadionLagrangian (d aE aE' b b' rhoD kInt : ℝ) : ℝ :=
  let H_E := aE' / aE
  let H_bE := b' / b
  let H_J := b ^ (d / 2) * (H_E - (d / 2) * H_bE)
  let H_b := b ^ (d / 2) * H_bE
  aE ^ 3 * b ^ (-d) *
    ((-3 * H_J ^ 2 - 3 * d * H_J * H_b - (d * (d - 1) / 2) * H_b ^ 2) +
      (kInt / (2 * b ^ 2) - rhoD))

/-- `EscA` `(9, 18, 21)` Einstein-frame radion potential parameterized by `r in (3/7, 1)`. -/
noncomputable def escAPotential (r b : ℝ) : ℝ :=
  moduliPot3 1 ((9 + 21 * (3 * r)) / 18) (3 * r) 9 18 21 b

/-- Co-moving FLRW stress-energy tensor for a homogeneous canonical scalar field `(phi', V)`. -/
noncomputable def T_FLRW4_scalar (a phi' V : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  T_FLRW4 a ((1 / 2 : ℝ) * phi' ^ 2 + V) ((1 / 2 : ℝ) * phi' ^ 2 - V)

/-- First Hubble slow-roll parameter `eps_H = (phi'^2 / 2) / H^2` (`M_P = 1`). -/
noncomputable def epsH_scalar (H phi' : ℝ) : ℝ :=
  ((1 / 2 : ℝ) * phi' ^ 2) / H ^ 2

/-- Two-field hybrid waterfall potential coupling canonical radion `phi` to waterfall `chi`. -/
noncomputable def hybWaterfallPot (r phi chi : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (chi ^ 2 - 1) ^ 2 + (1 / 2 : ℝ) * (10 : ℝ) ^ 12 * phi ^ 2 * chi ^ 2 +
    (escAPotential r (Real.exp (phi / kappaRadion 7)) - escAPotential r 1)

/-- Partial `phi`-derivative of `hybWaterfallPot r phi chi`. -/
noncomputable def hybWaterfallPot_dPhi (r phi chi : ℝ) : ℝ :=
  (10 : ℝ) ^ 12 * phi * chi ^ 2 +
    (Real.exp (phi / kappaRadion 7) / kappaRadion 7) *
      moduliPot3_d1 1 ((9 + 21 * (3 * r)) / 18) (3 * r) 9 18 21 (Real.exp (phi / kappaRadion 7))

/-- Partial `chi`-derivative of `hybWaterfallPot r phi chi`. -/
noncomputable def hybWaterfallPot_dChi (phi chi : ℝ) : ℝ :=
  chi * (chi ^ 2 - 1) + (10 : ℝ) ^ 12 * phi ^ 2 * chi

/-- Exact quadratic-shifted scalar potential `(3/4) phi^2 - 1/2` admitting closed-form FLRW exit. -/
noncomputable def exactFLRWScalarV (phi : ℝ) : ℝ :=
  (3 / 4 : ℝ) * phi ^ 2 - (1 / 2 : ℝ)

private lemma weyl_reduction_4_plus_d (d aE aE' b b' rhoD kInt : ℝ)
    (hd : 0 < d) (hb : 0 < b) :
    weyl4dRadionLagrangian d aE aE' b b' rhoD kInt =
      aE ^ 3 * (-3 * (aE' / aE) ^ 2 + (1 / 2 : ℝ) * (kappaRadion d * (b' / b)) ^ 2 -
        b ^ (-d) * (rhoD - kInt / (2 * b ^ 2))) ∧
    kappaRadion 7 ^ 2 = 63 / 2 ∧
    (∀ Λ Qm cCas Qe : ℝ,
      b ^ (-7 : ℝ) * ((Λ + Qm ^ 2 / 2 * b ^ (-8 : ℝ) + cCas * b ^ (-11 : ℝ) +
          Qe ^ 2 / 2 * b ^ (-14 : ℝ)) - kInt / (2 * b ^ 2)) =
        Λ * b ^ (-7 : ℝ) - (kInt / 2) * b ^ (-9 : ℝ) + (Qm ^ 2 / 2) * b ^ (-15 : ℝ) +
          cCas * b ^ (-18 : ℝ) + (Qe ^ 2 / 2) * b ^ (-21 : ℝ)) := by
  have hkap_sq : kappaRadion d ^ 2 = d * (d + 2) / 2 := by
    unfold kappaRadion; exact Real.sq_sqrt (by positivity)
  have hkap7 : kappaRadion 7 ^ 2 = 63 / 2 := by
    unfold kappaRadion; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hb_mul : b ^ (d / 2) * b ^ (d / 2) = b ^ d := by
    rw [← Real.rpow_add hb]; congr 1; ring
  have hb_inv : b ^ (-d) * b ^ d = 1 := by
    rw [← Real.rpow_add hb, neg_add_cancel, Real.rpow_zero]
  have hred : weyl4dRadionLagrangian d aE aE' b b' rhoD kInt =
      aE ^ 3 * (-3 * (aE' / aE) ^ 2 + (1 / 2 : ℝ) * (kappaRadion d * (b' / b)) ^ 2 -
        b ^ (-d) * (rhoD - kInt / (2 * b ^ 2))) := by
    unfold weyl4dRadionLagrangian
    rw [mul_pow, hkap_sq]
    have hkin : b ^ (-d) * (-3 * (b ^ (d / 2) * (aE' / aE - d / 2 * (b' / b))) ^ 2 -
          3 * d * (b ^ (d / 2) * (aE' / aE - d / 2 * (b' / b))) * (b ^ (d / 2) * (b' / b)) -
          d * (d - 1) / 2 * (b ^ (d / 2) * (b' / b)) ^ 2) =
        -3 * (aE' / aE) ^ 2 + 1 / 2 * (d * (d + 2) / 2 * (b' / b) ^ 2) := by
      have hfac : (-3 * (b ^ (d / 2) * (aE' / aE - d / 2 * (b' / b))) ^ 2 -
            3 * d * (b ^ (d / 2) * (aE' / aE - d / 2 * (b' / b))) * (b ^ (d / 2) * (b' / b)) -
            d * (d - 1) / 2 * (b ^ (d / 2) * (b' / b)) ^ 2) =
          (b ^ (d / 2) * b ^ (d / 2)) *
            (-3 * (aE' / aE) ^ 2 + 1 / 2 * (d * (d + 2) / 2 * (b' / b) ^ 2)) := by
        ring
      rw [hfac, hb_mul, ← mul_assoc, hb_inv, one_mul]
    calc aE ^ 3 * b ^ (-d) * (-3 * (b ^ (d / 2) * (aE' / aE - d / 2 * (b' / b))) ^ 2 -
            3 * d * (b ^ (d / 2) * (aE' / aE - d / 2 * (b' / b))) * (b ^ (d / 2) * (b' / b)) -
            d * (d - 1) / 2 * (b ^ (d / 2) * (b' / b)) ^ 2 +
          (kInt / (2 * b ^ 2) - rhoD))
        = aE ^ 3 * (b ^ (-d) * (-3 * (b ^ (d / 2) * (aE' / aE - d / 2 * (b' / b))) ^ 2 -
              3 * d * (b ^ (d / 2) * (aE' / aE - d / 2 * (b' / b))) * (b ^ (d / 2) * (b' / b)) -
              d * (d - 1) / 2 * (b ^ (d / 2) * (b' / b)) ^ 2) -
            b ^ (-d) * (rhoD - kInt / (2 * b ^ 2))) := by ring
      _ = _ := by rw [hkin]
  refine ⟨hred, hkap7, fun Λ Qm cCas Qe => ?_⟩
  have hp9 : b ^ (-7 : ℝ) / b ^ 2 = b ^ (-9 : ℝ) := by
    rw [← Real.rpow_natCast b 2, ← Real.rpow_sub hb]; norm_num
  have hp15 : b ^ (-7 : ℝ) * b ^ (-8 : ℝ) = b ^ (-15 : ℝ) := by
    rw [← Real.rpow_add hb]; norm_num
  have hp18 : b ^ (-7 : ℝ) * b ^ (-11 : ℝ) = b ^ (-18 : ℝ) := by
    rw [← Real.rpow_add hb]; norm_num
  have hp21 : b ^ (-7 : ℝ) * b ^ (-14 : ℝ) = b ^ (-21 : ℝ) := by
    rw [← Real.rpow_add hb]; norm_num
  calc b ^ (-7 : ℝ) * ((Λ + Qm ^ 2 / 2 * b ^ (-8 : ℝ) + cCas * b ^ (-11 : ℝ) +
          Qe ^ 2 / 2 * b ^ (-14 : ℝ)) - kInt / (2 * b ^ 2))
      = Λ * b ^ (-7 : ℝ) - (kInt / 2) * (b ^ (-7 : ℝ) / b ^ 2) +
          (Qm ^ 2 / 2) * (b ^ (-7 : ℝ) * b ^ (-8 : ℝ)) +
          cCas * (b ^ (-7 : ℝ) * b ^ (-11 : ℝ)) +
          (Qe ^ 2 / 2) * (b ^ (-7 : ℝ) * b ^ (-14 : ℝ)) := by ring
    _ = _ := by rw [hp9, hp15, hp18, hp21]

private lemma tower_casimir_and_f4_sign_link :
    (orbifoldTotalCounts kacZ1 1 = [(0, 240)] ∧
      orbifoldCasimirPer kacZ1 = 8 ∧
      orbifoldCasimirPer kacZ3 = -328 / 9 ∧
      orbifoldCasimirAP kacZ1 = -232) ∧
    (alphaEl 10 ⬝ᵥ (dewittGInv 10 *ᵥ alphaEl 10) = 2 ∧
      ∀ d : ℕ, 3 ≤ d → (alphaEl d ⬝ᵥ (dewittGInv d *ᵥ alphaEl d) = 2 ↔ d = 10)) ∧
    ((∀ A1 A2 A3 n1 n2 n3 b0 : ℝ, 0 < A1 → 0 < A2 → 0 < A3 → 0 < n1 → n1 < n2 → n2 < n3 → 0 < b0 →
        let u1 := A1 * b0 ^ (-n1); let u2 := A2 * b0 ^ (-n2); let u3 := A3 * b0 ^ (-n3)
        (moduliPot3_d1 A1 A2 A3 n1 n2 n3 b0 = 0 ∧
         0 < moduliPot3 A1 A2 A3 n1 n2 n3 b0 ∧
         0 < moduliPot3_d2 A1 A2 A3 n1 n2 n3 b0) ↔
        (u2 = (n1 * u1 + n3 * u3) / n2 ∧
         (n1 / n3) * ((n2 - n1) / (n3 - n2)) < u3 / u1 ∧
         u3 / u1 < (n2 - n1) / (n3 - n2))) ∧
      (9 / 7 : ℝ) = (9 / 21 : ℝ) * ((18 - 9) / (21 - 18)) ∧
      (3 : ℝ) = (18 - 9) / (21 - 18)) := by
  have hE8 := E8_dynamical_orbifold_casimir_instability
  have hE10 := E10DeWitt_UniqueD10_And_WallEmbedding
  have hG18 := Inflation_MaldacenaNunezNoGo_DeSitterModuliWindows_And_SlowRollTradeoff_CRY141.{0, 0}
  refine ⟨⟨hE8.1.1, hE8.2.1.2.2.2.2.1, hE8.2.1.1, hE8.2.2.2.1⟩,
    ⟨by rw [(hE10.2.1 10 (by omega)).1]; norm_num, fun d hd => (hE10.2.1 d hd).2⟩,
    ⟨fun A1 A2 A3 n1 n2 n3 b0 hA1 hA2 hA3 hn1 h12 h23 hb0 =>
        (hG18.2.1.1 A1 A2 A3 n1 n2 n3 b0 hA1 hA2 hA3 hn1 h12 h23 hb0).2.2,
      hG18.2.1.2.1, hG18.2.1.2.2.1⟩⟩

private lemma einsteinFLRW4_scalar_coupling :
    (∀ (G a a' a'' phi' V : ℝ), a ≠ 0 →
      let gam := gammaFLRW4 a a'
      let dgam := dgammaFLRW4 a a' a''
      let Rmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (ricciTensorFLRW4 gam dgam)
      let Rscal := ricciScalarFLRW4 (gFLRW4Inv a) Rmat
      let Gmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (einsteinTensorFLRW4 (gFLRW4 a) Rmat Rscal)
      (Gmat = (8 * Real.pi * G) • T_FLRW4_scalar a phi' V ↔
        (a' / a) ^ 2 = (8 * Real.pi * G / 3) * ((1 / 2 : ℝ) * phi' ^ 2 + V) ∧
        a'' / a = (8 * Real.pi * G / 3) * (V - phi' ^ 2))) ∧
    (∀ (H a a'' phi' V : ℝ), 0 < a → 0 < H →
      3 * H ^ 2 = (1 / 2 : ℝ) * phi' ^ 2 + V →
      a'' / a = (1 / 3 : ℝ) * (V - phi' ^ 2) →
      a'' / a = H ^ 2 * (1 - epsH_scalar H phi') ∧
      (0 < a'' ↔ epsH_scalar H phi' < 1) ∧
      (a'' ≤ 0 ↔ 1 ≤ epsH_scalar H phi')) ∧
    (∀ (t : ℝ) (a a' a'' phi phi' phi'' V V_phi : ℝ → ℝ),
      0 < a t → a' t ≠ 0 → phi' t ≠ 0 →
      HasDerivAt a (a' t) t → HasDerivAt a' (a'' t) t →
      HasDerivAt phi (phi' t) t → HasDerivAt phi' (phi'' t) t →
      HasDerivAt V (V_phi (phi t)) (phi t) →
      (∀ s : ℝ, 3 * (a' s / a s) ^ 2 = (1 / 2 : ℝ) * phi' s ^ 2 + V (phi s)) →
      (a'' t / a t = (1 / 3 : ℝ) * (V (phi t) - phi' t ^ 2) ↔
        phi'' t + 3 * (a' t / a t) * phi' t + V_phi (phi t) = 0)) := by
  have hFr := Friedmann_FCC12ZeroFlux_FLRWEinsteinTensor_And_ExactSolutions
  refine ⟨fun G a a' a'' phi' V ha => ?_, fun H a a'' phi' V ha hH hF1 hF2 => ?_,
    fun t a a' a'' phi phi' phi'' V V_phi ha ha' hphi' haD ha'D hphiD hphi'D hVD hF1 => ?_⟩
  · have hiff := hFr.2.2.1 G a a' a'' ((1 / 2 : ℝ) * phi' ^ 2 + V) ((1 / 2 : ℝ) * phi' ^ 2 - V) ha
    dsimp only at hiff ⊢
    unfold T_FLRW4_scalar
    rw [hiff]
    refine and_congr Iff.rfl ?_
    constructor <;> intro h <;> linarith
  · have h_eq : a'' / a = H ^ 2 * (1 - epsH_scalar H phi') := by
      rw [hF2]
      unfold epsH_scalar
      have hV : V = 3 * H ^ 2 - (1 / 2 : ℝ) * phi' ^ 2 := by linarith
      rw [hV]
      field_simp [hH.ne']
      ring
    have ha''_eq : a'' = a * H ^ 2 * (1 - epsH_scalar H phi') := by
      have hm := congrArg (· * a) h_eq
      rw [div_mul_cancel₀ _ ha.ne'] at hm
      linarith
    have hcoeff : 0 < a * H ^ 2 := mul_pos ha (sq_pos_of_pos hH)
    refine ⟨h_eq, ?_, ?_⟩
    · rw [ha''_eq, mul_pos_iff_of_pos_left hcoeff, sub_pos]
    · rw [ha''_eq]
      constructor
      · intro h
        by_contra hlt
        have : 0 < a * H ^ 2 * (1 - epsH_scalar H phi') := mul_pos hcoeff (by linarith)
        linarith
      · intro h
        exact mul_nonpos_of_nonneg_of_nonpos hcoeff.le (by linarith)
  · set rho : ℝ → ℝ := fun s => (1 / 2 : ℝ) * phi' s ^ 2 + V (phi s)
    set P : ℝ → ℝ := fun s => (1 / 2 : ℝ) * phi' s ^ 2 - V (phi s)
    set G0 : ℝ := 1 / (8 * Real.pi)
    have hG0 : 8 * Real.pi * G0 = 1 := by
      dsimp only [G0]; field_simp [Real.pi_ne_zero]
    have hrhoD : HasDerivAt rho (phi' t * phi'' t + V_phi (phi t) * phi' t) t := by
      exact (((hphi'D.fun_pow 2).const_mul (1 / 2 : ℝ)).fun_add (hVD.comp t hphiD)).congr_deriv (by
        simp only [Nat.cast_ofNat]; ring)
    have hF1' : ∀ s : ℝ, (a' s / a s) ^ 2 = (8 * Real.pi * G0 / 3) * rho s := fun s => by
      rw [hG0]; dsimp only [rho]; linarith [hF1 s]
    have hcont := (hFr.2.2.2.1 G0 t a a' a'' rho (fun _ => phi' t * phi'' t + V_phi (phi t) * phi' t)
      P ha ha' haD ha'D hrhoD hF1').1
    have hLHS : -(4 * Real.pi * G0 / 3) * (rho t + 3 * P t) =
        (1 / 3 : ℝ) * (V (phi t) - phi' t ^ 2) := by
      rw [show 4 * Real.pi * G0 = (8 * Real.pi * G0) / 2 by ring, hG0]
      dsimp only [rho, P]; ring
    have hRHS : (phi' t * phi'' t + V_phi (phi t) * phi' t) + 3 * (a' t / a t) * (rho t + P t) =
        phi' t * (phi'' t + 3 * (a' t / a t) * phi' t + V_phi (phi t)) := by
      dsimp only [rho, P]; ring
    rw [hLHS, hRHS, mul_eq_zero] at hcont
    exact hcont.trans ⟨fun h => h.resolve_left hphi', fun h => Or.inr h⟩

private lemma one_sub_nat_mul_le_inv_pow (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    (1 - (n : ℝ) * x) * (1 + x) ^ n ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    by_cases hneg : 1 - ((k + 1 : ℕ) : ℝ) * x ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hneg (pow_nonneg (by linarith) _)).trans zero_le_one
    · push Not at hneg
      have hstep : (1 - ((k + 1 : ℕ) : ℝ) * x) * (1 + x) ≤ 1 - (k : ℝ) * x := by
        push_cast; nlinarith [sq_nonneg x]
      calc (1 - ((k + 1 : ℕ) : ℝ) * x) * (1 + x) ^ (k + 1)
          = ((1 - ((k + 1 : ℕ) : ℝ) * x) * (1 + x)) * (1 + x) ^ k := by rw [pow_succ]; ring
        _ ≤ (1 - (k : ℝ) * x) * (1 + x) ^ k :=
            mul_le_mul_of_nonneg_right hstep (pow_nonneg (by linarith) _)
        _ ≤ 1 := ih

private lemma bernoulli_neg_rpow_bounds (b : ℝ) (hb : 1 ≤ b) (n : ℕ) :
    1 - (n : ℝ) * (b - 1) ≤ b ^ (-(n : ℝ)) ∧ b ^ (-(n : ℝ)) ≤ 1 := by
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hpow : b ^ (-(n : ℝ)) = (b ^ n)⁻¹ := by
    rw [Real.rpow_neg hb0.le, Real.rpow_natCast]
  have hbn_pos : 0 < b ^ n := pow_pos hb0 n
  have hbn_ge1 : 1 ≤ b ^ n := one_le_pow₀ hb
  rw [hpow]
  refine ⟨?_, inv_le_one_of_one_le₀ hbn_ge1⟩
  have hmul := one_sub_nat_mul_le_inv_pow (b - 1) (sub_nonneg.mpr hb) n
  rw [show 1 + (b - 1) = b by ring] at hmul
  rw [inv_eq_one_div, le_div_iff₀ hbn_pos]
  linarith

private lemma escA_d1_factorization (r b : ℝ) (hb : 0 < b) :
    let A2 := (9 + 21 * (3 * r)) / 18
    let A3 := 3 * r
    moduliPot3_d1 1 A2 A3 9 18 21 b =
      -9 * (b ^ 3 - 1) * ((b ^ 3) ^ 3 + (b ^ 3) ^ 2 + b ^ 3 - 7 * r) / b ^ 22 := by
  intro A2 A3
  have hpow : ∀ k : ℕ, k + 1 ≤ 22 → b ^ (-(k : ℝ) - 1) = b ^ (22 - (k + 1) : ℕ) / b ^ (22 : ℕ) :=
    fun k hk => by
      have hb0 : b ≠ 0 := hb.ne'
      rw [show -(k : ℝ) - 1 = -((k + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg hb.le, Real.rpow_natCast]
      field_simp [hb0]
      rw [← pow_add]
      congr 1
      omega
  unfold moduliPot3_d1
  rw [show (-9 : ℝ) - 1 = -((9 : ℕ) : ℝ) - 1 by norm_num,
    show (-18 : ℝ) - 1 = -((18 : ℕ) : ℝ) - 1 by norm_num,
    show (-21 : ℝ) - 1 = -((21 : ℕ) : ℝ) - 1 by norm_num,
    hpow 9 (by omega), hpow 18 (by omega), hpow 21 (by omega)]
  dsimp only [A2, A3]
  field_simp [hb.ne']
  ring

private lemma escA_hilltop_and_efold_integral_ge_60 :
    let r : ℝ := 300007 / 700000
    let A2 : ℝ := (9 + 21 * (3 * r)) / 18
    let A3 : ℝ := 3 * r
    let b1 : ℝ := 1000001 / 1000000
    let b2 : ℝ := 1000003 / 1000000
    let b_hi : ℝ := 1000005 / 1000000
    let phi1 : ℝ := kappaRadion 7 * Real.log b1
    let phi2 : ℝ := kappaRadion 7 * Real.log b2
    (∃ b_top ∈ Set.Ioo b2 b_hi,
      moduliPot3_d1 1 A2 A3 9 18 21 b_top = 0 ∧
      etaVSlowRoll (escAPotential r b_top) (moduliPot3_d1 1 A2 A3 9 18 21 b_top)
        (moduliPot3_d2 1 A2 A3 9 18 21 b_top) (kappaRadion 7) b_top < 0) ∧
    (∀ b ∈ Set.Icc b1 b2,
      0 < escAPotential r 1 ∧ escAPotential r 1 ≤ escAPotential r b ∧
      0 < moduliPot3_d1 1 A2 A3 9 18 21 b ∧
      moduliPot3_d1 1 A2 A3 9 18 21 b ≤ 63 / 10 ^ 10 ∧
      epsVSlowRoll (escAPotential r b) (moduliPot3_d1 1 A2 A3 9 18 21 b) (kappaRadion 7) b < 1 / 100 ∧
      |etaVSlowRoll (escAPotential r b) (moduliPot3_d1 1 A2 A3 9 18 21 b)
        (moduliPot3_d2 1 A2 A3 9 18 21 b) (kappaRadion 7) b| < 1 / 100) ∧
    ((∫ b in b1..b2, (kappaRadion 7 ^ 2 * escAPotential r b) /
        (b ^ 2 * moduliPot3_d1 1 A2 A3 9 18 21 b)) =
      (∫ φ in phi1..phi2, (kappaRadion 7 * escAPotential r (Real.exp (φ / kappaRadion 7))) /
        (Real.exp (φ / kappaRadion 7) *
          moduliPot3_d1 1 A2 A3 9 18 21 (Real.exp (φ / kappaRadion 7)))) ∧
     (60 : ℝ) ≤ ∫ b in b1..b2, (kappaRadion 7 ^ 2 * escAPotential r b) /
        (b ^ 2 * moduliPot3_d1 1 A2 A3 9 18 21 b)) := by
  intro r A2 A3 b1 b2 b_hi phi1 phi2
  have hkap7_sq : kappaRadion 7 ^ 2 = 63 / 2 := (weyl_reduction_4_plus_d 7 1 0 1 0 0 0 (by norm_num) one_pos).2.1
  have hkap7_pos : 0 < kappaRadion 7 := Real.sqrt_pos.mpr (by norm_num)
  have hV1_val : escAPotential r 1 = 399993 / 1400000 := by
    unfold escAPotential moduliPot3; simp; dsimp only [r]; norm_num
  have hV1_pos : 0 < escAPotential r 1 := by rw [hV1_val]; norm_num
  let P : ℝ → ℝ := fun b => (b ^ 3) ^ 3 + (b ^ 3) ^ 2 + b ^ 3 - 7 * r
  have hP_b2 : P b2 < 0 := by dsimp only [P, b2, r]; norm_num
  have hP_bhi : 0 < P b_hi := by dsimp only [P, b_hi, r]; norm_num
  have hG18 := Inflation_MaldacenaNunezNoGo_DeSitterModuliWindows_And_SlowRollTradeoff_CRY141.{0, 0}.2.1.1
  have hderiv : ∀ b : ℝ, 0 < b →
      HasDerivAt (escAPotential r) (moduliPot3_d1 1 A2 A3 9 18 21 b) b ∧
      HasDerivAt (moduliPot3_d1 1 A2 A3 9 18 21) (moduliPot3_d2 1 A2 A3 9 18 21 b) b :=
    fun b hb =>
      ⟨(hG18 1 A2 A3 9 18 21 b one_pos (by dsimp [A2, r]; norm_num) (by dsimp [A3, r]; norm_num)
          (by norm_num) (by norm_num) (by norm_num) hb).1,
       (hG18 1 A2 A3 9 18 21 b one_pos (by dsimp [A2, r]; norm_num) (by dsimp [A3, r]; norm_num)
          (by norm_num) (by norm_num) (by norm_num) hb).2.1⟩
  have hhill : ∃ b_top ∈ Set.Ioo b2 b_hi,
      moduliPot3_d1 1 A2 A3 9 18 21 b_top = 0 ∧
      etaVSlowRoll (escAPotential r b_top) (moduliPot3_d1 1 A2 A3 9 18 21 b_top)
        (moduliPot3_d2 1 A2 A3 9 18 21 b_top) (kappaRadion 7) b_top < 0 := by
    have hcontP : ContinuousOn P (Set.Icc b2 b_hi) := by
      dsimp only [P]; fun_prop
    obtain ⟨b_top, hbt_icc, hbt_root⟩ := intermediate_value_Icc
      (by dsimp only [b2, b_hi]; norm_num) hcontP ⟨hP_b2.le, hP_bhi.le⟩
    have hbt_ne1 : b_top ≠ b2 := fun he => by rw [he] at hbt_root; linarith
    have hbt_ne2 : b_top ≠ b_hi := fun he => by rw [he] at hbt_root; linarith
    have hbt_ioo : b_top ∈ Set.Ioo b2 b_hi :=
      ⟨lt_of_le_of_ne hbt_icc.1 hbt_ne1.symm, lt_of_le_of_ne hbt_icc.2 hbt_ne2⟩
    have hbt_gt1 : 1 < b_top := lt_trans (by dsimp only [b2]; norm_num) hbt_ioo.1
    have hbt_pos : 0 < b_top := lt_trans zero_lt_one hbt_gt1
    have hd1_top : moduliPot3_d1 1 A2 A3 9 18 21 b_top = 0 := by
      dsimp only [P] at hbt_root
      rw [escA_d1_factorization r b_top hbt_pos, hbt_root, mul_zero, zero_div]
    have hmul_eq : ∀ b : ℝ, 0 < b → b ^ 22 * moduliPot3_d1 1 A2 A3 9 18 21 b =
        -9 * (b ^ 3 - 1) * P b := fun b hb => by
      rw [escA_d1_factorization r b hb]
      dsimp only [P]
      field_simp [hb.ne']
    have hL_der : HasDerivAt (fun b => b ^ 22 * moduliPot3_d1 1 A2 A3 9 18 21 b)
        (b_top ^ 22 * moduliPot3_d2 1 A2 A3 9 18 21 b_top) b_top := by
      have hp := (hasDerivAt_id' b_top).fun_pow 22
      refine (hp.fun_mul (hderiv b_top hbt_pos).2).congr_deriv ?_
      rw [hd1_top]; ring
    have hR_der : HasDerivAt (fun b => -9 * (b ^ 3 - 1) * P b)
        (-9 * (b_top ^ 3 - 1) * (9 * b_top ^ 8 + 6 * b_top ^ 5 + 3 * b_top ^ 2)) b_top := by
      have hf1 : HasDerivAt (fun b : ℝ => -9 * (b ^ 3 - 1)) (-27 * b_top ^ 2) b_top := by
        refine (((((hasDerivAt_id' b_top).fun_pow 3).sub_const 1).const_mul (-9))).congr_deriv ?_
        simp only [Nat.cast_ofNat]; ring
      have hf2 : HasDerivAt P (9 * b_top ^ 8 + 6 * b_top ^ 5 + 3 * b_top ^ 2) b_top := by
        dsimp only [P]
        have hp3 := (hasDerivAt_id' b_top).fun_pow 3
        have h9 : HasDerivAt (fun b : ℝ => (b ^ 3) ^ 3) (9 * b_top ^ 8) b_top := by
          refine (hp3.fun_pow 3).congr_deriv ?_; simp only [Nat.cast_ofNat]; ring
        have h6 : HasDerivAt (fun b : ℝ => (b ^ 3) ^ 2) (6 * b_top ^ 5) b_top := by
          refine (hp3.fun_pow 2).congr_deriv ?_; simp only [Nat.cast_ofNat]; ring
        refine (((h9.fun_add h6).fun_add hp3).sub_const (7 * r)).congr_deriv ?_
        simp only [Nat.cast_ofNat]; ring
      refine (hf1.fun_mul hf2).congr_deriv ?_
      rw [hbt_root]; ring
    have hev_mul : (fun b => b ^ 22 * moduliPot3_d1 1 A2 A3 9 18 21 b) =ᶠ[𝓝 b_top]
        (fun b => -9 * (b ^ 3 - 1) * P b) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hbt_pos) fun b hb => hmul_eq b hb
    have hder_eq := (hL_der.congr_of_eventuallyEq hev_mul.symm).unique hR_der
    have hd2_neg : moduliPot3_d2 1 A2 A3 9 18 21 b_top < 0 := by
      have hpos1 : 0 < b_top ^ 3 - 1 := by
        have : 1 < b_top ^ 3 := one_lt_pow₀ hbt_gt1 (by norm_num)
        linarith
      have hpos2 : 0 < 9 * b_top ^ 8 + 6 * b_top ^ 5 + 3 * b_top ^ 2 := by positivity
      have hrhs : -9 * (b_top ^ 3 - 1) * (9 * b_top ^ 8 + 6 * b_top ^ 5 + 3 * b_top ^ 2) < 0 := by
        nlinarith
      have hb22_pos : 0 < b_top ^ 22 := by positivity
      nlinarith
    have hV_top_pos : 0 < escAPotential r b_top := by
      have hmono : MonotoneOn (escAPotential r) (Set.Icc 1 b_top) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 1 b_top)
        · exact fun b hb => (hderiv b (lt_of_lt_of_le zero_lt_one hb.1)).1.continuousAt.continuousWithinAt
        · exact fun b hb => (hderiv b (lt_of_lt_of_le zero_lt_one (interior_subset hb).1)).1.differentiableAt.differentiableWithinAt
        · intro b hb
          rw [interior_Icc] at hb
          rw [(hderiv b (lt_of_lt_of_le zero_lt_one hb.1.le)).1.deriv,
            escA_d1_factorization r b (lt_of_lt_of_le zero_lt_one hb.1.le)]
          have hy1 : 1 < b ^ 3 := one_lt_pow₀ hb.1 (by norm_num)
          have hPle : P b < 0 := by
            have hb3 : b ^ 3 < b_top ^ 3 := pow_lt_pow_left₀ hb.2 (by linarith [hb.1]) (by norm_num)
            have hb3_pos : 0 < b ^ 3 := by linarith
            have hy2 : (b ^ 3) ^ 2 ≤ (b_top ^ 3) ^ 2 := pow_le_pow_left₀ hb3_pos.le hb3.le 2
            have hy3 : (b ^ 3) ^ 3 < (b_top ^ 3) ^ 3 := pow_lt_pow_left₀ hb3 hb3_pos.le (by norm_num)
            dsimp only [P] at hbt_root ⊢
            linarith
          rw [show -9 * (b ^ 3 - 1) * ((b ^ 3) ^ 3 + (b ^ 3) ^ 2 + b ^ 3 - 7 * r) =
              9 * (b ^ 3 - 1) * (-P b) by dsimp only [P]; ring]
          exact div_nonneg (mul_nonneg (by linarith) (neg_nonneg.mpr hPle.le)) (by positivity)
      exact lt_of_lt_of_le hV1_pos (hmono (Set.left_mem_Icc.mpr hbt_gt1.le)
        (Set.right_mem_Icc.mpr hbt_gt1.le) hbt_gt1.le)
    have heta_neg : etaVSlowRoll (escAPotential r b_top) (moduliPot3_d1 1 A2 A3 9 18 21 b_top)
        (moduliPot3_d2 1 A2 A3 9 18 21 b_top) (kappaRadion 7) b_top < 0 := by
      unfold etaVSlowRoll
      rw [hd1_top, mul_zero, add_zero, hkap7_sq]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos hbt_pos) hd2_neg)
        (mul_pos (by norm_num) hV_top_pos)
    exact ⟨b_top, hbt_ioo, hd1_top, heta_neg⟩
  have hmono_plat : ∀ b ∈ Set.Icc (1 : ℝ) b2, 0 ≤ moduliPot3_d1 1 A2 A3 9 18 21 b := by
    intro b hb
    have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb.1
    rw [escA_d1_factorization r b hb0]
    have hP_le : P b ≤ P b2 := by
      have hy : b ^ 3 ≤ b2 ^ 3 := pow_le_pow_left₀ hb0.le hb.2 3
      have hy_pos : 0 ≤ b ^ 3 := pow_nonneg hb0.le 3
      have hy2 : (b ^ 3) ^ 2 ≤ (b2 ^ 3) ^ 2 := pow_le_pow_left₀ hy_pos hy 2
      have hy3 : (b ^ 3) ^ 3 ≤ (b2 ^ 3) ^ 3 := pow_le_pow_left₀ hy_pos hy 3
      dsimp only [P]
      linarith
    have hP_neg : P b < 0 := lt_of_le_of_lt hP_le hP_b2
    have h1le : (1 : ℝ) ≤ b ^ 3 := one_le_pow₀ hb.1
    rw [show -9 * (b ^ 3 - 1) * ((b ^ 3) ^ 3 + (b ^ 3) ^ 2 + b ^ 3 - 7 * r) =
        9 * (b ^ 3 - 1) * (-P b) by dsimp only [P]; ring]
    exact div_nonneg (mul_nonneg (by linarith) (neg_nonneg.mpr hP_neg.le)) (by positivity)
  have hV_ge_V1 : ∀ b ∈ Set.Icc b1 b2, escAPotential r 1 ≤ escAPotential r b := by
    intro b hb
    have hmono : MonotoneOn (escAPotential r) (Set.Icc 1 b2) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 1 b2)
      · exact fun x hx => (hderiv x (lt_of_lt_of_le zero_lt_one hx.1)).1.continuousAt.continuousWithinAt
      · exact fun x hx => (hderiv x (lt_of_lt_of_le zero_lt_one (interior_subset hx).1)).1.differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hderiv x (lt_of_lt_of_le zero_lt_one hx.1.le)).1.deriv]
        exact hmono_plat x ⟨hx.1.le, hx.2.le⟩
    have hb1_gt1 : (1 : ℝ) ≤ b1 := by dsimp only [b1]; norm_num
    exact hmono (Set.left_mem_Icc.mpr (by dsimp only [b2]; norm_num)) ⟨le_trans hb1_gt1 hb.1, hb.2⟩
      (le_trans hb1_gt1 hb.1)
  have hplat : ∀ b ∈ Set.Icc b1 b2,
      0 < escAPotential r 1 ∧ escAPotential r 1 ≤ escAPotential r b ∧
      0 < moduliPot3_d1 1 A2 A3 9 18 21 b ∧
      moduliPot3_d1 1 A2 A3 9 18 21 b ≤ 63 / 10 ^ 10 ∧
      epsVSlowRoll (escAPotential r b) (moduliPot3_d1 1 A2 A3 9 18 21 b) (kappaRadion 7) b < 1 / 100 ∧
      |etaVSlowRoll (escAPotential r b) (moduliPot3_d1 1 A2 A3 9 18 21 b)
        (moduliPot3_d2 1 A2 A3 9 18 21 b) (kappaRadion 7) b| < 1 / 100 := by
    intro b hb
    have hb_gt1 : 1 < b := lt_of_lt_of_le (by dsimp only [b1]; norm_num) hb.1
    have hb_pos : 0 < b := lt_trans zero_lt_one hb_gt1
    have hV_ge := hV_ge_V1 b hb
    have hV_pos : 0 < escAPotential r b := lt_of_lt_of_le hV1_pos hV_ge
    have hd1_pos : 0 < moduliPot3_d1 1 A2 A3 9 18 21 b := by
      rw [escA_d1_factorization r b hb_pos]
      have hP_le : P b ≤ P b2 := by
        have hy : b ^ 3 ≤ b2 ^ 3 := pow_le_pow_left₀ hb_pos.le hb.2 3
        have hy_pos : 0 ≤ b ^ 3 := pow_nonneg hb_pos.le 3
        have hy2 : (b ^ 3) ^ 2 ≤ (b2 ^ 3) ^ 2 := pow_le_pow_left₀ hy_pos hy 2
        have hy3 : (b ^ 3) ^ 3 ≤ (b2 ^ 3) ^ 3 := pow_le_pow_left₀ hy_pos hy 3
        dsimp only [P]; linarith
      have hP_neg : P b < 0 := lt_of_le_of_lt hP_le hP_b2
      have hb3_gt1 : 1 < b ^ 3 := one_lt_pow₀ hb_gt1 (by norm_num)
      rw [show -9 * (b ^ 3 - 1) * ((b ^ 3) ^ 3 + (b ^ 3) ^ 2 + b ^ 3 - 7 * r) =
          9 * (b ^ 3 - 1) * (-P b) by dsimp only [P]; ring]
      exact div_pos (mul_pos (by linarith) (neg_pos.mpr hP_neg)) (by positivity)
    have hd1_le : moduliPot3_d1 1 A2 A3 9 18 21 b ≤ 63 / 10 ^ 10 := by
      rw [escA_d1_factorization r b hb_pos]
      have h1 : b ^ 3 - 1 ≤ b2 ^ 3 - 1 := by
        have hy : b ^ 3 ≤ b2 ^ 3 := pow_le_pow_left₀ hb_pos.le hb.2 3
        linarith
      have hy1 : (1 : ℝ) ≤ b ^ 3 := one_le_pow₀ hb_gt1.le
      have hy2 : (1 : ℝ) ≤ (b ^ 3) ^ 2 := one_le_pow₀ (by linarith)
      have hy3 : (1 : ℝ) ≤ (b ^ 3) ^ 3 := one_le_pow₀ (by linarith)
      have h2 : -P b ≤ 7 * r - 3 := by dsimp only [P]; linarith
      have h3 : (1 : ℝ) ≤ b ^ 22 := one_le_pow₀ hb_gt1.le
      have hp_nn : 0 ≤ -P b := by
        have hy : b ^ 3 ≤ b2 ^ 3 := pow_le_pow_left₀ hb_pos.le hb.2 3
        have hy_pos : 0 ≤ b ^ 3 := pow_nonneg hb_pos.le 3
        have hy2_b : (b ^ 3) ^ 2 ≤ (b2 ^ 3) ^ 2 := pow_le_pow_left₀ hy_pos hy 2
        have hy3_b : (b ^ 3) ^ 3 ≤ (b2 ^ 3) ^ 3 := pow_le_pow_left₀ hy_pos hy 3
        have hP_le : P b ≤ P b2 := by dsimp only [P]; linarith
        linarith [hP_b2]
      have hb2_ge1 : (1 : ℝ) ≤ b2 ^ 3 := one_le_pow₀ (by dsimp only [b2]; norm_num)
      have hnum : 9 * (b ^ 3 - 1) * (-P b) ≤ 9 * (b2 ^ 3 - 1) * (7 * r - 3) :=
        mul_le_mul (by linarith) h2 hp_nn (by linarith)
      have hdiv : 9 * (b2 ^ 3 - 1) * (7 * r - 3) ≤ 63 / 10 ^ 10 := by
        dsimp only [b2, r]; norm_num
      rw [show -9 * (b ^ 3 - 1) * ((b ^ 3) ^ 3 + (b ^ 3) ^ 2 + b ^ 3 - 7 * r) =
          9 * (b ^ 3 - 1) * (-P b) by dsimp only [P]; ring]
      calc 9 * (b ^ 3 - 1) * (-P b) / b ^ 22
          ≤ 9 * (b ^ 3 - 1) * (-P b) / 1 := div_le_div_of_nonneg_left
              (mul_nonneg (by linarith) hp_nn) one_pos h3
        _ ≤ 63 / 10 ^ 10 := by rw [div_one]; exact le_trans hnum hdiv
    have heps_lt : epsVSlowRoll (escAPotential r b) (moduliPot3_d1 1 A2 A3 9 18 21 b) (kappaRadion 7) b < 1 / 100 := by
      unfold epsVSlowRoll
      have hnum : (b * moduliPot3_d1 1 A2 A3 9 18 21 b) ^ 2 ≤ (b2 * (63 / 10 ^ 10)) ^ 2 := by
        have hbn : b * moduliPot3_d1 1 A2 A3 9 18 21 b ≤ b2 * (63 / 10 ^ 10) :=
          mul_le_mul hb.2 hd1_le hd1_pos.le (by dsimp [b2]; norm_num)
        exact pow_le_pow_left₀ (mul_pos hb_pos hd1_pos).le hbn 2
      have hden : (kappaRadion 7 * escAPotential r 1) ^ 2 ≤ (kappaRadion 7 * escAPotential r b) ^ 2 :=
        pow_le_pow_left₀ (mul_pos hkap7_pos hV1_pos).le (mul_le_mul_of_nonneg_left hV_ge hkap7_pos.le) 2
      have hd1_sq : 0 < (kappaRadion 7 * escAPotential r 1) ^ 2 := sq_pos_of_pos (mul_pos hkap7_pos hV1_pos)
      calc (1 / 2 : ℝ) * (b * moduliPot3_d1 1 A2 A3 9 18 21 b / (kappaRadion 7 * escAPotential r b)) ^ 2
          = (1 / 2 : ℝ) * ((b * moduliPot3_d1 1 A2 A3 9 18 21 b) ^ 2 / (kappaRadion 7 * escAPotential r b) ^ 2) := by
              rw [div_pow]
        _ ≤ (1 / 2 : ℝ) * ((b2 * (63 / 10 ^ 10)) ^ 2 / (kappaRadion 7 * escAPotential r 1) ^ 2) := by
              refine mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hnum hd1_sq hden) (by norm_num)
        _ < 1 / 100 := by
              rw [mul_pow (kappaRadion 7), hkap7_sq, hV1_val]
              dsimp only [b2]
              norm_num
    have heta_lt : |etaVSlowRoll (escAPotential r b) (moduliPot3_d1 1 A2 A3 9 18 21 b)
        (moduliPot3_d2 1 A2 A3 9 18 21 b) (kappaRadion 7) b| < 1 / 100 := by
      have hcomb : b ^ 2 * moduliPot3_d2 1 A2 A3 9 18 21 b + b * moduliPot3_d1 1 A2 A3 9 18 21 b =
          81 * b ^ (-9 : ℝ) - 324 * A2 * b ^ (-18 : ℝ) + 441 * A3 * b ^ (-21 : ℝ) := by
        have hp1 : ∀ n : ℝ, b * b ^ (-n - 1) = b ^ (-n) := fun n => by
          calc b * b ^ (-n - 1) = b ^ (1 : ℝ) * b ^ (-n - 1) := by rw [Real.rpow_one]
            _ = b ^ (1 + (-n - 1)) := (Real.rpow_add hb_pos _ _).symm
            _ = b ^ (-n) := by congr 1; ring
        have hp2 : ∀ n : ℝ, b ^ 2 * b ^ (-n - 2) = b ^ (-n) := fun n => by
          calc b ^ 2 * b ^ (-n - 2) = b ^ ((2 : ℕ) : ℝ) * b ^ (-n - 2) := by
                rw [Real.rpow_natCast]
            _ = b ^ (((2 : ℕ) : ℝ) + (-n - 2)) := (Real.rpow_add hb_pos _ _).symm
            _ = b ^ (-n) := by congr 1; norm_num
        unfold moduliPot3_d2 moduliPot3_d1
        calc b ^ 2 * (9 * (9 + 1) * 1 * b ^ (-9 - 2 : ℝ) - 18 * (18 + 1) * A2 * b ^ (-18 - 2 : ℝ) +
                21 * (21 + 1) * A3 * b ^ (-21 - 2 : ℝ)) +
              b * (-9 * 1 * b ^ (-9 - 1 : ℝ) + 18 * A2 * b ^ (-18 - 1 : ℝ) - 21 * A3 * b ^ (-21 - 1 : ℝ))
            = 90 * (b ^ 2 * b ^ (-9 - 2 : ℝ)) - 342 * A2 * (b ^ 2 * b ^ (-18 - 2 : ℝ)) +
                462 * A3 * (b ^ 2 * b ^ (-21 - 2 : ℝ)) - 9 * (b * b ^ (-9 - 1 : ℝ)) +
                18 * A2 * (b * b ^ (-18 - 1 : ℝ)) - 21 * A3 * (b * b ^ (-21 - 1 : ℝ)) := by ring
          _ = _ := by rw [hp2 9, hp2 18, hp2 21, hp1 9, hp1 18, hp1 21]; ring
      obtain ⟨h9_lo, h9_hi⟩ := bernoulli_neg_rpow_bounds b hb_gt1.le 9
      obtain ⟨h18_lo, h18_hi⟩ := bernoulli_neg_rpow_bounds b hb_gt1.le 18
      obtain ⟨h21_lo, h21_hi⟩ := bernoulli_neg_rpow_bounds b hb_gt1.le 21
      rw [show -((9 : ℕ) : ℝ) = -9 by norm_num] at h9_lo h9_hi
      rw [show ((9 : ℕ) : ℝ) = 9 by norm_num] at h9_lo
      rw [show -((18 : ℕ) : ℝ) = -18 by norm_num] at h18_lo h18_hi
      rw [show ((18 : ℕ) : ℝ) = 18 by norm_num] at h18_lo
      rw [show -((21 : ℕ) : ℝ) = -21 by norm_num] at h21_lo h21_hi
      rw [show ((21 : ℕ) : ℝ) = 21 by norm_num] at h21_lo
      have hA2_c : (324 : ℝ) * A2 = 32400567 / 50000 := by dsimp only [A2, r]; norm_num
      have hA3_c : (441 : ℝ) * A3 = 56701323 / 100000 := by dsimp only [A3, r]; norm_num
      have hbm1 : b - 1 ≤ 3 / 1000000 := by have := hb.2; dsimp only [b2] at this; linarith
      have hub : 81 * b ^ (-9 : ℝ) - 324 * A2 * b ^ (-18 : ℝ) + 441 * A3 * b ^ (-21 : ℝ) <
          (1 / 100) * ((63 / 2 : ℝ) * escAPotential r 1) := by
        have h18_lb : 1 - 18 * (3 / 1000000 : ℝ) ≤ b ^ (-18 : ℝ) := by linarith
        rw [show (1 / 100 : ℝ) * ((63 / 2 : ℝ) * escAPotential r 1) = 3599937 / 40000000 by
          rw [hV1_val]; norm_num, hA2_c, hA3_c]
        linarith
      have hlb : -(1 / 100 : ℝ) * ((63 / 2 : ℝ) * escAPotential r 1) <
          81 * b ^ (-9 : ℝ) - 324 * A2 * b ^ (-18 : ℝ) + 441 * A3 * b ^ (-21 : ℝ) := by
        have h9_lb : 1 - 9 * (3 / 1000000 : ℝ) ≤ b ^ (-9 : ℝ) := by linarith
        have h21_lb : 1 - 21 * (3 / 1000000 : ℝ) ≤ b ^ (-21 : ℝ) := by linarith
        rw [show -(1 / 100 : ℝ) * ((63 / 2 : ℝ) * escAPotential r 1) = -(3599937 / 40000000) by
          rw [hV1_val]; norm_num, hA2_c, hA3_c]
        linarith
      have hden_ge : (63 / 2 : ℝ) * escAPotential r 1 ≤ kappaRadion 7 ^ 2 * escAPotential r b := by
        rw [hkap7_sq]; exact mul_le_mul_of_nonneg_left hV_ge (by norm_num)
      have habs_num : |b ^ 2 * moduliPot3_d2 1 A2 A3 9 18 21 b + b * moduliPot3_d1 1 A2 A3 9 18 21 b| <
          (1 / 100 : ℝ) * ((63 / 2 : ℝ) * escAPotential r 1) := by
        rw [hcomb]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
      unfold etaVSlowRoll
      rw [abs_div, abs_of_pos (mul_pos (sq_pos_of_pos hkap7_pos) hV_pos), div_lt_iff₀
        (mul_pos (sq_pos_of_pos hkap7_pos) hV_pos)]
      nlinarith
    exact ⟨hV1_pos, hV_ge, hd1_pos, hd1_le, heps_lt, heta_lt⟩
  have hb12 : b1 ≤ b2 := by dsimp only [b1, b2]; norm_num
  have hcont_b : ContinuousOn
      (fun b => (kappaRadion 7 ^ 2 * escAPotential r b) / (b ^ 2 * moduliPot3_d1 1 A2 A3 9 18 21 b))
      (Set.Icc b1 b2) := by
    intro b hb
    have hb_pos : 0 < b := lt_of_lt_of_le (by dsimp only [b1]; norm_num) hb.1
    have hd1_ne : moduliPot3_d1 1 A2 A3 9 18 21 b ≠ 0 := (hplat b hb).2.2.1.ne'
    have hV_c : ContinuousWithinAt (escAPotential r) (Set.Icc b1 b2) b :=
      (hderiv b hb_pos).1.continuousAt.continuousWithinAt
    have hd1_c : ContinuousWithinAt (moduliPot3_d1 1 A2 A3 9 18 21) (Set.Icc b1 b2) b :=
      (hderiv b hb_pos).2.continuousAt.continuousWithinAt
    exact (continuousWithinAt_const.mul hV_c).div ((continuousWithinAt_id.pow 2).mul hd1_c)
      (mul_ne_zero (sq_pos_of_pos hb_pos).ne' hd1_ne)
  refine ⟨hhill, hplat, ?_, ?_⟩
  · set f : ℝ → ℝ := fun b => kappaRadion 7 * Real.log b
    set f' : ℝ → ℝ := fun b => kappaRadion 7 / b
    set g : ℝ → ℝ := fun φ => (kappaRadion 7 * escAPotential r (Real.exp (φ / kappaRadion 7))) /
        (Real.exp (φ / kappaRadion 7) *
          moduliPot3_d1 1 A2 A3 9 18 21 (Real.exp (φ / kappaRadion 7)))
    have hsub_uIcc : Set.uIcc b1 b2 = Set.Icc b1 b2 := Set.uIcc_of_le hb12
    have hf_der : ∀ b ∈ Set.uIcc b1 b2, HasDerivAt f (f' b) b := fun b hb => by
      rw [hsub_uIcc] at hb
      have hb_pos : 0 < b := lt_of_lt_of_le (by dsimp only [b1]; norm_num) hb.1
      refine ((Real.hasDerivAt_log hb_pos.ne').const_mul (kappaRadion 7)).congr_deriv ?_
      dsimp only [f']; ring
    have hf'_cont : ContinuousOn f' (Set.uIcc b1 b2) := by
      intro b hb
      rw [hsub_uIcc] at hb
      have hb_pos : 0 < b := lt_of_lt_of_le (by dsimp only [b1]; norm_num) hb.1
      exact continuousWithinAt_const.div continuousWithinAt_id hb_pos.ne'
    have hg_cont : ContinuousOn g (f '' Set.uIcc b1 b2) := by
      rintro φ ⟨b, hb, rfl⟩
      rw [hsub_uIcc] at hb
      have hb_pos : 0 < b := lt_of_lt_of_le (by dsimp only [b1]; norm_num) hb.1
      have hexp_eq : Real.exp (f b / kappaRadion 7) = b := by
        dsimp only [f]; rw [mul_div_cancel_left₀ _ hkap7_pos.ne', Real.exp_log hb_pos]
      have hd1_ne : moduliPot3_d1 1 A2 A3 9 18 21 b ≠ 0 := (hplat b hb).2.2.1.ne'
      have hexp_c : ContinuousAt (fun φ => Real.exp (φ / kappaRadion 7)) (f b) :=
        (Real.continuous_exp.comp (continuous_id.div_const (kappaRadion 7))).continuousAt
      have hV_c0 : ContinuousAt (escAPotential r) (Real.exp (f b / kappaRadion 7)) := by
        rw [hexp_eq]; exact (hderiv b hb_pos).1.continuousAt
      have hV_c : ContinuousAt (fun φ => escAPotential r (Real.exp (φ / kappaRadion 7))) (f b) :=
        ContinuousAt.comp (f := fun φ => Real.exp (φ / kappaRadion 7)) (g := escAPotential r)
          hV_c0 hexp_c
      have hd1_c0 : ContinuousAt (moduliPot3_d1 1 A2 A3 9 18 21) (Real.exp (f b / kappaRadion 7)) := by
        rw [hexp_eq]; exact (hderiv b hb_pos).2.continuousAt
      have hd1_c : ContinuousAt
          (fun φ => moduliPot3_d1 1 A2 A3 9 18 21 (Real.exp (φ / kappaRadion 7))) (f b) :=
        ContinuousAt.comp (f := fun φ => Real.exp (φ / kappaRadion 7))
          (g := moduliPot3_d1 1 A2 A3 9 18 21) hd1_c0 hexp_c
      exact ((continuousAt_const.mul hV_c).div (hexp_c.mul hd1_c) (by
        dsimp only [Pi.mul_apply]; rw [hexp_eq]; exact mul_ne_zero hb_pos.ne' hd1_ne)).continuousWithinAt
    have hcomp := intervalIntegral.integral_comp_mul_deriv' hf_der hf'_cont hg_cont
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun b hb => ?_
    rw [hsub_uIcc] at hb
    have hb_pos : 0 < b := lt_of_lt_of_le (by dsimp only [b1]; norm_num) hb.1
    have hexp_eq : Real.exp (f b / kappaRadion 7) = b := by
      dsimp only [f]; rw [mul_div_cancel_left₀ _ hkap7_pos.ne', Real.exp_log hb_pos]
    have hd1_ne : moduliPot3_d1 1 A2 A3 9 18 21 b ≠ 0 := (hplat b hb).2.2.1.ne'
    dsimp only [Function.comp_def, g, f']
    rw [hexp_eq]
    field_simp [hb_pos.ne', hd1_ne]
  · set c_lb : ℝ := (63 / 2 : ℝ) * (399993 / 1400000) / (b2 ^ 2 * (63 / 10 ^ 10))
    have hc_pt : ∀ b ∈ Set.Icc b1 b2, c_lb ≤
        (kappaRadion 7 ^ 2 * escAPotential r b) / (b ^ 2 * moduliPot3_d1 1 A2 A3 9 18 21 b) := by
      intro b hb
      obtain ⟨_, hV_ge, hd1_pos, hd1_le, _, _⟩ := hplat b hb
      have hb_pos : 0 < b := lt_of_lt_of_le (by dsimp only [b1]; norm_num) hb.1
      have hnum : (63 / 2 : ℝ) * (399993 / 1400000) ≤ kappaRadion 7 ^ 2 * escAPotential r b := by
        rw [hkap7_sq, ← hV1_val]; exact mul_le_mul_of_nonneg_left hV_ge (by norm_num)
      have hden : b ^ 2 * moduliPot3_d1 1 A2 A3 9 18 21 b ≤ b2 ^ 2 * (63 / 10 ^ 10) :=
        mul_le_mul (by nlinarith [hb_pos, hb.2]) hd1_le hd1_pos.le (by positivity)
      exact div_le_div₀ (by positivity) hnum (mul_pos (sq_pos_of_pos hb_pos) hd1_pos) hden
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hb12
      (intervalIntegrable_const) (hcont_b.intervalIntegrable_of_Icc hb12) hc_pt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hnum_ge : (60 : ℝ) ≤ (b2 - b1) * c_lb := by
      dsimp only [c_lb, b1, b2]; norm_num
    linarith

private lemma escA_exit_and_hybrid_waterfall :
    (let r_ex : ℝ := 99 / 100
     let A2_ex := (9 + 21 * (3 * r_ex)) / 18
     let A3_ex := 3 * r_ex
     1 ≤ epsVSlowRoll (escAPotential r_ex (101 / 100))
       (moduliPot3_d1 1 A2_ex A3_ex 9 18 21 (101 / 100)) (kappaRadion 7) (101 / 100) ∧
     1 ≤ epsVSlowRoll (escAPotential r_ex (3 / 2))
       (moduliPot3_d1 1 A2_ex A3_ex 9 18 21 (3 / 2)) (kappaRadion 7) (3 / 2)) ∧
    (let r : ℝ := 300007 / 700000
     let b1 : ℝ := 1000001 / 1000000
     let b2 : ℝ := 1000003 / 1000000
     let phi1 : ℝ := kappaRadion 7 * Real.log b1
     let phi2 : ℝ := kappaRadion 7 * Real.log b2
     (∀ phi chi : ℝ,
       HasDerivAt (fun x => hybWaterfallPot r x chi) (hybWaterfallPot_dPhi r phi chi) phi ∧
       HasDerivAt (fun y => hybWaterfallPot r phi y) (hybWaterfallPot_dChi phi chi) chi) ∧
     (∀ phi ∈ Set.Icc phi1 phi2,
       0 < (10 : ℝ) ^ 12 * phi ^ 2 - 1 ∧
       (1 / 4 : ℝ) ≤ hybWaterfallPot r phi 0 ∧
       epsVSlowRoll (hybWaterfallPot r phi 0) (hybWaterfallPot_dPhi r phi 0) 1 1 < 1 / 100 ∧
       |((Real.exp (phi / kappaRadion 7)) ^ 2 *
           moduliPot3_d2 1 ((9 + 21 * (3 * r)) / 18) (3 * r) 9 18 21 (Real.exp (phi / kappaRadion 7)) +
           Real.exp (phi / kappaRadion 7) *
             moduliPot3_d1 1 ((9 + 21 * (3 * r)) / 18) (3 * r) 9 18 21 (Real.exp (phi / kappaRadion 7))) /
           (kappaRadion 7 ^ 2 * hybWaterfallPot r phi 0)| < 1 / 100) ∧
     (60 : ℝ) ≤ ∫ phi in phi1..phi2, hybWaterfallPot r phi 0 / hybWaterfallPot_dPhi r phi 0 ∧
     (hybWaterfallPot_dPhi r 0 0 = 0 ∧ hybWaterfallPot_dChi 0 0 = 0 ∧
       3 * (0 : ℝ) ^ 2 - 1 + (10 : ℝ) ^ 12 * (0 : ℝ) ^ 2 < 0) ∧
     (hybWaterfallPot r 0 (1 / 2) = 9 / 64 ∧ hybWaterfallPot_dChi 0 (1 / 2) = -3 / 8 ∧
       (1 / 2 : ℝ) * (hybWaterfallPot_dChi 0 (1 / 2) / hybWaterfallPot r 0 (1 / 2)) ^ 2 = 32 / 9 ∧
       (1 : ℝ) ≤ 32 / 9) ∧
     (hybWaterfallPot r 0 1 = 0 ∧ hybWaterfallPot_dPhi r 0 1 = 0 ∧ hybWaterfallPot_dChi 0 1 = 0 ∧
       0 < 3 * (1 : ℝ) ^ 2 - 1 + (10 : ℝ) ^ 12 * (0 : ℝ) ^ 2 ∧
       0 < (10 : ℝ) ^ 12 * (1 : ℝ) ^ 2 +
         moduliPot3_d2 1 ((9 + 21 * (3 * r)) / 18) (3 * r) 9 18 21 1 / kappaRadion 7 ^ 2)) := by
  have hkap7_sq : kappaRadion 7 ^ 2 = 63 / 2 := (weyl_reduction_4_plus_d 7 1 0 1 0 0 0 (by norm_num) one_pos).2.1
  have hkap7_pos : 0 < kappaRadion 7 := Real.sqrt_pos.mpr (by norm_num)
  have hG18 := Inflation_MaldacenaNunezNoGo_DeSitterModuliWindows_And_SlowRollTradeoff_CRY141.{0, 0}.2.1.1
  refine ⟨?_, ?_⟩
  · intro r_ex A2_ex A3_ex
    have hp1 : (101 / 100 : ℝ) ^ (-9 : ℝ) = ((101 / 100 : ℝ) ^ 9)⁻¹ := by
      rw [show (-9 : ℝ) = -((9 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have hp2 : (101 / 100 : ℝ) ^ (-18 : ℝ) = ((101 / 100 : ℝ) ^ 18)⁻¹ := by
      rw [show (-18 : ℝ) = -((18 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have hp3 : (101 / 100 : ℝ) ^ (-21 : ℝ) = ((101 / 100 : ℝ) ^ 21)⁻¹ := by
      rw [show (-21 : ℝ) = -((21 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have hp1d : (101 / 100 : ℝ) ^ (-9 - 1 : ℝ) = ((101 / 100 : ℝ) ^ 10)⁻¹ := by
      rw [show (-9 - 1 : ℝ) = -((10 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have hp2d : (101 / 100 : ℝ) ^ (-18 - 1 : ℝ) = ((101 / 100 : ℝ) ^ 19)⁻¹ := by
      rw [show (-18 - 1 : ℝ) = -((19 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have hp3d : (101 / 100 : ℝ) ^ (-21 - 1 : ℝ) = ((101 / 100 : ℝ) ^ 22)⁻¹ := by
      rw [show (-21 - 1 : ℝ) = -((22 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have hq1 : (3 / 2 : ℝ) ^ (-9 : ℝ) = ((3 / 2 : ℝ) ^ 9)⁻¹ := by
      rw [show (-9 : ℝ) = -((9 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have hq2 : (3 / 2 : ℝ) ^ (-18 : ℝ) = ((3 / 2 : ℝ) ^ 18)⁻¹ := by
      rw [show (-18 : ℝ) = -((18 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have hq3 : (3 / 2 : ℝ) ^ (-21 : ℝ) = ((3 / 2 : ℝ) ^ 21)⁻¹ := by
      rw [show (-21 : ℝ) = -((21 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have hq1d : (3 / 2 : ℝ) ^ (-9 - 1 : ℝ) = ((3 / 2 : ℝ) ^ 10)⁻¹ := by
      rw [show (-9 - 1 : ℝ) = -((10 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have hq2d : (3 / 2 : ℝ) ^ (-18 - 1 : ℝ) = ((3 / 2 : ℝ) ^ 19)⁻¹ := by
      rw [show (-18 - 1 : ℝ) = -((19 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have hq3d : (3 / 2 : ℝ) ^ (-21 - 1 : ℝ) = ((3 / 2 : ℝ) ^ 22)⁻¹ := by
      rw [show (-21 - 1 : ℝ) = -((22 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    constructor
    · unfold epsVSlowRoll escAPotential moduliPot3 moduliPot3_d1
      rw [div_pow, mul_pow (kappaRadion 7), hkap7_sq, hp1, hp2, hp3, hp1d, hp2d, hp3d]
      dsimp only [A2_ex, A3_ex, r_ex]
      norm_num
    · unfold epsVSlowRoll escAPotential moduliPot3 moduliPot3_d1
      rw [div_pow, mul_pow (kappaRadion 7), hkap7_sq, hq1, hq2, hq3, hq1d, hq2d, hq3d]
      dsimp only [A2_ex, A3_ex, r_ex]
      norm_num
  · intro r b1 b2 phi1 phi2
    set A2 : ℝ := (9 + 21 * (3 * r)) / 18
    set A3 : ℝ := 3 * r
    have hder_V : ∀ b : ℝ, 0 < b →
        HasDerivAt (escAPotential r) (moduliPot3_d1 1 A2 A3 9 18 21 b) b := fun b hb =>
      (hG18 1 A2 A3 9 18 21 b one_pos (by dsimp [A2, r]; norm_num) (by dsimp [A3, r]; norm_num)
        (by norm_num) (by norm_num) (by norm_num) hb).1
    have hder_pair : ∀ phi chi : ℝ,
        HasDerivAt (fun x => hybWaterfallPot r x chi) (hybWaterfallPot_dPhi r phi chi) phi ∧
        HasDerivAt (fun y => hybWaterfallPot r phi y) (hybWaterfallPot_dChi phi chi) chi := by
      intro phi chi
      constructor
      · have h1 : HasDerivAt (fun x : ℝ => (1 / 4 : ℝ) * (chi ^ 2 - 1) ^ 2) 0 phi :=
          hasDerivAt_const phi _
        have h2 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * (10 : ℝ) ^ 12 * x ^ 2 * chi ^ 2)
            ((10 : ℝ) ^ 12 * phi * chi ^ 2) phi := by
          refine ((((hasDerivAt_id' phi).fun_pow 2).const_mul ((1 / 2 : ℝ) * (10 : ℝ) ^ 12)).mul_const
            (chi ^ 2)).congr_deriv ?_
          simp only [Nat.cast_ofNat]; ring
        have hexp : HasDerivAt (fun x : ℝ => Real.exp (x / kappaRadion 7))
            (Real.exp (phi / kappaRadion 7) / kappaRadion 7) phi := by
          refine (((hasDerivAt_id' phi).div_const (kappaRadion 7)).exp).congr_deriv ?_
          ring
        have hV := hasDerivAt_comp_val (hder_V (Real.exp (phi / kappaRadion 7)) (Real.exp_pos _))
          hexp rfl
        have h3 := hV.sub_const (escAPotential r 1)
        refine ((h1.fun_add h2).fun_add h3).congr_deriv ?_
        unfold hybWaterfallPot_dPhi
        ring
      · have h1 : HasDerivAt (fun y : ℝ => (1 / 4 : ℝ) * (y ^ 2 - 1) ^ 2)
            (chi * (chi ^ 2 - 1)) chi := by
          have hy2 := ((hasDerivAt_id' chi).fun_pow 2).sub_const 1
          refine ((hy2.fun_pow 2).const_mul (1 / 4 : ℝ)).congr_deriv ?_
          simp only [Nat.cast_ofNat]; ring
        have h2 : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * (10 : ℝ) ^ 12 * phi ^ 2 * y ^ 2)
            ((10 : ℝ) ^ 12 * phi ^ 2 * chi) chi := by
          refine (((hasDerivAt_id' chi).fun_pow 2).const_mul
            ((1 / 2 : ℝ) * (10 : ℝ) ^ 12 * phi ^ 2)).congr_deriv ?_
          simp only [Nat.cast_ofNat]; ring
        have h3 : HasDerivAt (fun _ : ℝ => escAPotential r (Real.exp (phi / kappaRadion 7)) -
            escAPotential r 1) 0 chi := hasDerivAt_const chi _
        refine ((h1.fun_add h2).fun_add h3).congr_deriv ?_
        unfold hybWaterfallPot_dChi; ring
    have hplat := escA_hilltop_and_efold_integral_ge_60
    dsimp only at hplat
    have hhyb_plat : ∀ phi ∈ Set.Icc phi1 phi2,
        0 < (10 : ℝ) ^ 12 * phi ^ 2 - 1 ∧
        (1 / 4 : ℝ) ≤ hybWaterfallPot r phi 0 ∧
        epsVSlowRoll (hybWaterfallPot r phi 0) (hybWaterfallPot_dPhi r phi 0) 1 1 < 1 / 100 ∧
        |((Real.exp (phi / kappaRadion 7)) ^ 2 *
            moduliPot3_d2 1 A2 A3 9 18 21 (Real.exp (phi / kappaRadion 7)) +
            Real.exp (phi / kappaRadion 7) *
              moduliPot3_d1 1 A2 A3 9 18 21 (Real.exp (phi / kappaRadion 7))) /
            (kappaRadion 7 ^ 2 * hybWaterfallPot r phi 0)| < 1 / 100 := by
      intro phi hphi
      have hb_mem : Real.exp (phi / kappaRadion 7) ∈ Set.Icc b1 b2 := by
        have h1 : Real.log b1 ≤ phi / kappaRadion 7 := by
          dsimp only [phi1] at hphi
          rw [le_div_iff₀ hkap7_pos]; linarith [hphi.1]
        have h2 : phi / kappaRadion 7 ≤ Real.log b2 := by
          dsimp only [phi2] at hphi
          rw [div_le_iff₀ hkap7_pos]; linarith [hphi.2]
        refine ⟨?_, ?_⟩
        · have hb1_pos : 0 < b1 := by dsimp only [b1]; norm_num
          simpa [Real.exp_log hb1_pos] using Real.exp_le_exp.mpr h1
        · have hb2_pos : 0 < b2 := by dsimp only [b2]; norm_num
          simpa [Real.exp_log hb2_pos] using Real.exp_le_exp.mpr h2
      obtain ⟨_, hV_ge, hd1_pos, hd1_le, _, heta_b⟩ := hplat.2.1 (Real.exp (phi / kappaRadion 7)) hb_mem
      have hV_hyb_eq : hybWaterfallPot r phi 0 =
          1 / 4 + (escAPotential r (Real.exp (phi / kappaRadion 7)) - escAPotential r 1) := by
        unfold hybWaterfallPot; ring
      have hhyb_ge : (1 / 4 : ℝ) ≤ hybWaterfallPot r phi 0 := by rw [hV_hyb_eq]; linarith
      have hkap7_gt5 : (5 : ℝ) < kappaRadion 7 := by
        have : (25 : ℝ) < kappaRadion 7 ^ 2 := by rw [hkap7_sq]; norm_num
        nlinarith [hkap7_pos]
      have hlog_ge : 1 / 1000001 ≤ Real.log b1 := by
        have h1 := Real.one_sub_inv_le_log_of_pos (by dsimp only [b1]; norm_num : 0 < b1)
        have hsub : 1 - b1⁻¹ = 1 / 1000001 := by dsimp only [b1]; norm_num
        linarith
      have hphi_gt : 5 / 1000001 < phi := by
        dsimp only [phi1] at hphi
        nlinarith [hphi.1]
      have hchi_stab : 0 < (10 : ℝ) ^ 12 * phi ^ 2 - 1 := by nlinarith
      have heps_hyb : epsVSlowRoll (hybWaterfallPot r phi 0) (hybWaterfallPot_dPhi r phi 0) 1 1 < 1 / 100 := by
        unfold epsVSlowRoll hybWaterfallPot_dPhi
        have hb_le : Real.exp (phi / kappaRadion 7) ≤ b2 := hb_mem.2
        have hnum_le : Real.exp (phi / kappaRadion 7) / kappaRadion 7 *
            moduliPot3_d1 1 A2 A3 9 18 21 (Real.exp (phi / kappaRadion 7)) ≤
            b2 / 5 * (63 / 10 ^ 10) := by
          have h1 : Real.exp (phi / kappaRadion 7) / kappaRadion 7 ≤ b2 / 5 :=
            div_le_div₀ (by dsimp [b2]; norm_num) hb_le (by norm_num) hkap7_gt5.le
          exact mul_le_mul h1 hd1_le hd1_pos.le (by dsimp [b2]; norm_num)
        have hnum_pos : 0 < Real.exp (phi / kappaRadion 7) / kappaRadion 7 *
            moduliPot3_d1 1 A2 A3 9 18 21 (Real.exp (phi / kappaRadion 7)) :=
          mul_pos (div_pos (Real.exp_pos _) hkap7_pos) hd1_pos
        have hsq_num : (1 * (0 + Real.exp (phi / kappaRadion 7) / kappaRadion 7 *
            moduliPot3_d1 1 A2 A3 9 18 21 (Real.exp (phi / kappaRadion 7)))) ^ 2 ≤
            (b2 / 5 * (63 / 10 ^ 10)) ^ 2 := by
          nlinarith
        have hsq_den : (1 * (1 / 4 : ℝ)) ^ 2 ≤ (1 * hybWaterfallPot r phi 0) ^ 2 := by
          nlinarith
        calc (1 / 2 : ℝ) * (1 * ((10 : ℝ) ^ 12 * phi * 0 ^ 2 +
                Real.exp (phi / kappaRadion 7) / kappaRadion 7 *
                  moduliPot3_d1 1 A2 A3 9 18 21 (Real.exp (phi / kappaRadion 7))) /
                (1 * hybWaterfallPot r phi 0)) ^ 2
            = (1 / 2 : ℝ) * ((1 * (0 + Real.exp (phi / kappaRadion 7) / kappaRadion 7 *
                  moduliPot3_d1 1 A2 A3 9 18 21 (Real.exp (phi / kappaRadion 7)))) ^ 2 /
                (1 * hybWaterfallPot r phi 0) ^ 2) := by
                rw [div_pow]; ring
          _ ≤ (1 / 2 : ℝ) * ((b2 / 5 * (63 / 10 ^ 10)) ^ 2 / (1 * (1 / 4 : ℝ)) ^ 2) :=
                mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hsq_num (by norm_num) hsq_den)
                  (by norm_num)
          _ < 1 / 100 := by dsimp only [b2]; norm_num
      have heta_hyb : |((Real.exp (phi / kappaRadion 7)) ^ 2 *
            moduliPot3_d2 1 A2 A3 9 18 21 (Real.exp (phi / kappaRadion 7)) +
            Real.exp (phi / kappaRadion 7) *
              moduliPot3_d1 1 A2 A3 9 18 21 (Real.exp (phi / kappaRadion 7))) /
            (kappaRadion 7 ^ 2 * hybWaterfallPot r phi 0)| < 1 / 100 := by
        set b := Real.exp (phi / kappaRadion 7)
        have hb_gt1 : 1 < b := lt_of_lt_of_le (by dsimp [b1]; norm_num) hb_mem.1
        have hcomb : b ^ 2 * moduliPot3_d2 1 A2 A3 9 18 21 b + b * moduliPot3_d1 1 A2 A3 9 18 21 b =
            81 * b ^ (-9 : ℝ) - 324 * A2 * b ^ (-18 : ℝ) + 441 * A3 * b ^ (-21 : ℝ) := by
          have hb_pos : 0 < b := lt_trans zero_lt_one hb_gt1
          have hp1 : ∀ n : ℝ, b * b ^ (-n - 1) = b ^ (-n) := fun n => by
            calc b * b ^ (-n - 1) = b ^ (1 : ℝ) * b ^ (-n - 1) := by rw [Real.rpow_one]
              _ = b ^ (1 + (-n - 1)) := (Real.rpow_add hb_pos _ _).symm
              _ = b ^ (-n) := by congr 1; ring
          have hp2 : ∀ n : ℝ, b ^ 2 * b ^ (-n - 2) = b ^ (-n) := fun n => by
            calc b ^ 2 * b ^ (-n - 2) = b ^ ((2 : ℕ) : ℝ) * b ^ (-n - 2) := by
                  rw [Real.rpow_natCast]
              _ = b ^ (((2 : ℕ) : ℝ) + (-n - 2)) := (Real.rpow_add hb_pos _ _).symm
              _ = b ^ (-n) := by congr 1; norm_num
          unfold moduliPot3_d2 moduliPot3_d1
          calc b ^ 2 * (9 * (9 + 1) * 1 * b ^ (-9 - 2 : ℝ) - 18 * (18 + 1) * A2 * b ^ (-18 - 2 : ℝ) +
                  21 * (21 + 1) * A3 * b ^ (-21 - 2 : ℝ)) +
                b * (-9 * 1 * b ^ (-9 - 1 : ℝ) + 18 * A2 * b ^ (-18 - 1 : ℝ) - 21 * A3 * b ^ (-21 - 1 : ℝ))
              = 90 * (b ^ 2 * b ^ (-9 - 2 : ℝ)) - 342 * A2 * (b ^ 2 * b ^ (-18 - 2 : ℝ)) +
                  462 * A3 * (b ^ 2 * b ^ (-21 - 2 : ℝ)) - 9 * (b * b ^ (-9 - 1 : ℝ)) +
                  18 * A2 * (b * b ^ (-18 - 1 : ℝ)) - 21 * A3 * (b * b ^ (-21 - 1 : ℝ)) := by ring
            _ = _ := by rw [hp2 9, hp2 18, hp2 21, hp1 9, hp1 18, hp1 21]; ring
        obtain ⟨h9_lo, h9_hi⟩ := bernoulli_neg_rpow_bounds b hb_gt1.le 9
        obtain ⟨h18_lo, h18_hi⟩ := bernoulli_neg_rpow_bounds b hb_gt1.le 18
        obtain ⟨h21_lo, h21_hi⟩ := bernoulli_neg_rpow_bounds b hb_gt1.le 21
        rw [show -((9 : ℕ) : ℝ) = -9 by norm_num] at h9_lo h9_hi
        rw [show ((9 : ℕ) : ℝ) = 9 by norm_num] at h9_lo
        rw [show -((18 : ℕ) : ℝ) = -18 by norm_num] at h18_lo h18_hi
        rw [show ((18 : ℕ) : ℝ) = 18 by norm_num] at h18_lo
        rw [show -((21 : ℕ) : ℝ) = -21 by norm_num] at h21_lo h21_hi
        rw [show ((21 : ℕ) : ℝ) = 21 by norm_num] at h21_lo
        have hA2_c : (324 : ℝ) * A2 = 32400567 / 50000 := by dsimp only [A2, r]; norm_num
        have hA3_c : (441 : ℝ) * A3 = 56701323 / 100000 := by dsimp only [A3, r]; norm_num
        have hbm1 : b - 1 ≤ 3 / 1000000 := by have := hb_mem.2; dsimp [b2] at this; linarith
        have hub : 81 * b ^ (-9 : ℝ) - 324 * A2 * b ^ (-18 : ℝ) + 441 * A3 * b ^ (-21 : ℝ) <
            (1 / 100) * ((63 / 2 : ℝ) * (1 / 4 : ℝ)) := by
          have h18_lb : 1 - 18 * (3 / 1000000 : ℝ) ≤ b ^ (-18 : ℝ) := by linarith
          rw [show (1 / 100 : ℝ) * ((63 / 2 : ℝ) * (1 / 4 : ℝ)) = 63 / 800 by norm_num, hA2_c, hA3_c]
          linarith
        have hlb : -(1 / 100 : ℝ) * ((63 / 2 : ℝ) * (1 / 4 : ℝ)) <
            81 * b ^ (-9 : ℝ) - 324 * A2 * b ^ (-18 : ℝ) + 441 * A3 * b ^ (-21 : ℝ) := by
          have h9_lb : 1 - 9 * (3 / 1000000 : ℝ) ≤ b ^ (-9 : ℝ) := by linarith
          have h21_lb : 1 - 21 * (3 / 1000000 : ℝ) ≤ b ^ (-21 : ℝ) := by linarith
          rw [show -(1 / 100 : ℝ) * ((63 / 2 : ℝ) * (1 / 4 : ℝ)) = -(63 / 800) by norm_num,
            hA2_c, hA3_c]
          linarith
        have hden_pos : 0 < kappaRadion 7 ^ 2 * hybWaterfallPot r phi 0 :=
          mul_pos (sq_pos_of_pos hkap7_pos) (by linarith)
        have hden_ge : (63 / 2 : ℝ) * (1 / 4 : ℝ) ≤ kappaRadion 7 ^ 2 * hybWaterfallPot r phi 0 := by
          rw [hkap7_sq]; exact mul_le_mul_of_nonneg_left hhyb_ge (by norm_num)
        rw [hcomb, abs_div, abs_of_pos hden_pos, div_lt_iff₀ hden_pos]
        have habs : |81 * b ^ (-9 : ℝ) - 324 * A2 * b ^ (-18 : ℝ) + 441 * A3 * b ^ (-21 : ℝ)| <
            (1 / 100 : ℝ) * ((63 / 2 : ℝ) * (1 / 4 : ℝ)) := abs_lt.mpr ⟨by linarith, by linarith⟩
        nlinarith [habs, hden_ge]
      exact ⟨hchi_stab, hhyb_ge, heps_hyb, heta_hyb⟩
    have hint_hyb : (60 : ℝ) ≤ ∫ phi in phi1..phi2, hybWaterfallPot r phi 0 / hybWaterfallPot_dPhi r phi 0 := by
      have hphi12 : phi1 ≤ phi2 := by
        dsimp only [phi1, phi2]
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (by dsimp [b1]; norm_num) (by dsimp [b1, b2]; norm_num))
          hkap7_pos.le
      have hphi_lb : ∀ phi ∈ Set.Icc phi1 phi2,
          ((1 / 4 : ℝ) / ((b2 / kappaRadion 7) * (63 / 10 ^ 10))) ≤
            hybWaterfallPot r phi 0 / hybWaterfallPot_dPhi r phi 0 := by
        intro phi hphi
        have h1 : Real.log b1 ≤ phi / kappaRadion 7 := by dsimp [phi1] at hphi; rw [le_div_iff₀ hkap7_pos]; linarith [hphi.1]
        have h2 : phi / kappaRadion 7 ≤ Real.log b2 := by dsimp [phi2] at hphi; rw [div_le_iff₀ hkap7_pos]; linarith [hphi.2]
        have hb_mem : Real.exp (phi / kappaRadion 7) ∈ Set.Icc b1 b2 :=
          ⟨by simpa [Real.exp_log (by dsimp [b1]; norm_num : 0 < b1)] using Real.exp_le_exp.mpr h1,
           by simpa [Real.exp_log (by dsimp [b2]; norm_num : 0 < b2)] using Real.exp_le_exp.mpr h2⟩
        obtain ⟨_, _, hd1_pos, hd1_le, _, _⟩ := hplat.2.1 (Real.exp (phi / kappaRadion 7)) hb_mem
        have hhyb_ge := (hhyb_plat phi hphi).2.1
        have hden_pos : 0 < hybWaterfallPot_dPhi r phi 0 := by
          unfold hybWaterfallPot_dPhi
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
          exact mul_pos (div_pos (Real.exp_pos _) hkap7_pos) hd1_pos
        have hden_le : hybWaterfallPot_dPhi r phi 0 ≤ (b2 / kappaRadion 7) * (63 / 10 ^ 10) := by
          unfold hybWaterfallPot_dPhi
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
          exact mul_le_mul (div_le_div_of_nonneg_right hb_mem.2 hkap7_pos.le) hd1_le hd1_pos.le (by dsimp [b2]; positivity)
        exact div_le_div₀ (by linarith) hhyb_ge hden_pos hden_le
      have hcont_phi : ContinuousOn (fun phi => hybWaterfallPot r phi 0 / hybWaterfallPot_dPhi r phi 0)
          (Set.Icc phi1 phi2) := by
        intro phi hphi
        have h1 : Real.log b1 ≤ phi / kappaRadion 7 := by dsimp [phi1] at hphi; rw [le_div_iff₀ hkap7_pos]; linarith [hphi.1]
        have h2 : phi / kappaRadion 7 ≤ Real.log b2 := by dsimp [phi2] at hphi; rw [div_le_iff₀ hkap7_pos]; linarith [hphi.2]
        have hb_mem : Real.exp (phi / kappaRadion 7) ∈ Set.Icc b1 b2 :=
          ⟨by simpa [Real.exp_log (by dsimp [b1]; norm_num : 0 < b1)] using Real.exp_le_exp.mpr h1,
           by simpa [Real.exp_log (by dsimp [b2]; norm_num : 0 < b2)] using Real.exp_le_exp.mpr h2⟩
        have hd1_ne : moduliPot3_d1 1 A2 A3 9 18 21 (Real.exp (phi / kappaRadion 7)) ≠ 0 :=
          (hplat.2.1 _ hb_mem).2.2.1.ne'
        have hexp_c : ContinuousAt (fun x => Real.exp (x / kappaRadion 7)) phi :=
          (Real.continuous_exp.comp (continuous_id.div_const _)).continuousAt
        have hnum_c : ContinuousAt (fun x => hybWaterfallPot r x 0) phi :=
          (hder_pair phi 0).1.continuousAt
        have hd1_c0 : ContinuousAt (moduliPot3_d1 1 A2 A3 9 18 21) (Real.exp (phi / kappaRadion 7)) :=
          (hG18 1 A2 A3 9 18 21 (Real.exp (phi / kappaRadion 7)) one_pos (by dsimp [A2, r]; norm_num)
            (by dsimp [A3, r]; norm_num) (by norm_num) (by norm_num) (by norm_num)
            (Real.exp_pos _)).2.1.continuousAt
        have hd1_c : ContinuousAt (fun x => moduliPot3_d1 1 A2 A3 9 18 21 (Real.exp (x / kappaRadion 7))) phi :=
          ContinuousAt.comp (f := fun x => Real.exp (x / kappaRadion 7))
            (g := moduliPot3_d1 1 A2 A3 9 18 21) hd1_c0 hexp_c
        have hden_c : ContinuousAt (fun x => hybWaterfallPot_dPhi r x 0) phi := by
          unfold hybWaterfallPot_dPhi
          exact (continuousAt_const.mul continuousAt_id |>.mul continuousAt_const).add
            ((hexp_c.div_const (kappaRadion 7)).mul hd1_c)
        have hden_ne : hybWaterfallPot_dPhi r phi 0 ≠ 0 := by
          unfold hybWaterfallPot_dPhi
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
          exact mul_ne_zero (div_ne_zero (Real.exp_ne_zero _) hkap7_pos.ne') hd1_ne
        exact (hnum_c.div hden_c hden_ne).continuousWithinAt
      have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hphi12
        intervalIntegrable_const (hcont_phi.intervalIntegrable_of_Icc hphi12) hphi_lb
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hdiff_log : Real.log b2 - Real.log b1 ≥ (b2 - b1) / b2 := by
        have hb2_pos : (0 : ℝ) < b2 := by dsimp only [b2]; norm_num
        have hb1_pos : (0 : ℝ) < b1 := by dsimp only [b1]; norm_num
        rw [← Real.log_div hb2_pos.ne' hb1_pos.ne']
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hb2_pos hb1_pos)
        have heq : 1 - (b2 / b1)⁻¹ = (b2 - b1) / b2 := by
          dsimp only [b1, b2]; norm_num
        linarith
      have hprod_ge : (60 : ℝ) ≤ (phi2 - phi1) * ((1 / 4 : ℝ) / ((b2 / kappaRadion 7) * (63 / 10 ^ 10))) := by
        have heq : (phi2 - phi1) * ((1 / 4 : ℝ) / ((b2 / kappaRadion 7) * (63 / 10 ^ 10))) =
            kappaRadion 7 ^ 2 * (Real.log b2 - Real.log b1) * ((1 / 4 : ℝ) / (b2 * (63 / 10 ^ 10))) := by
          dsimp only [phi1, phi2]
          field_simp [hkap7_pos.ne']
        rw [heq, hkap7_sq]
        have hbd_step : (63 / 2 : ℝ) * ((b2 - b1) / b2) * ((1 / 4 : ℝ) / (b2 * (63 / 10 ^ 10))) ≤
            (63 / 2 : ℝ) * (Real.log b2 - Real.log b1) * ((1 / 4 : ℝ) / (b2 * (63 / 10 ^ 10))) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff_log (by norm_num))
            (by dsimp [b2]; positivity)
        have hnum_eval : (60 : ℝ) ≤ (63 / 2 : ℝ) * ((b2 - b1) / b2) * ((1 / 4 : ℝ) / (b2 * (63 / 10 ^ 10))) := by
          dsimp only [b1, b2]; norm_num
        linarith
      linarith
    have hd1_at1 : moduliPot3_d1 1 A2 A3 9 18 21 1 = 0 := by
      unfold moduliPot3_d1; simp; dsimp only [A2, A3]; ring
    have hd2_at1 : 0 < moduliPot3_d2 1 A2 A3 9 18 21 1 := by
      unfold moduliPot3_d2; simp; dsimp only [A2, A3, r]; norm_num
    refine ⟨hder_pair, hhyb_plat, hint_hyb, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, by norm_num⟩
      · unfold hybWaterfallPot_dPhi
        rw [zero_div, Real.exp_zero, show (9 + 21 * (3 * r)) / 18 = A2 from rfl,
          show 3 * r = A3 from rfl, hd1_at1]
        ring
      · unfold hybWaterfallPot_dChi; norm_num
    · unfold hybWaterfallPot hybWaterfallPot_dChi
      norm_num
    · refine ⟨?_, ?_, ?_, by norm_num, ?_⟩
      · unfold hybWaterfallPot; norm_num
      · unfold hybWaterfallPot_dPhi
        rw [zero_div, Real.exp_zero, show (9 + 21 * (3 * r)) / 18 = A2 from rfl,
          show 3 * r = A3 from rfl, hd1_at1]
        ring
      · unfold hybWaterfallPot_dChi; norm_num
      · have hd2_div_pos : 0 < moduliPot3_d2 1 A2 A3 9 18 21 1 / kappaRadion 7 ^ 2 :=
          div_pos hd2_at1 (sq_pos_of_pos hkap7_pos)
        linarith [show (0 : ℝ) < (10 : ℝ) ^ 12 * 1 ^ 2 by norm_num]

private lemma coupled_einsteinFLRW4_rolling_and_exit_solution :
    let phi : ℝ → ℝ := fun t => 20 - t
    let phi' : ℝ → ℝ := fun _ => -1
    let phi'' : ℝ → ℝ := fun _ => 0
    let a : ℝ → ℝ := fun t => Real.exp (10 * t - t ^ 2 / 4)
    let a' : ℝ → ℝ := fun t => (10 - t / 2) * a t
    let a'' : ℝ → ℝ := fun t => ((10 - t / 2) ^ 2 - 1 / 2) * a t
    let V_phi : ℝ → ℝ := fun x => (3 / 2 : ℝ) * x
    let G0 : ℝ := 1 / (8 * Real.pi)
    let t_exit : ℝ := 20 - Real.sqrt 2
    0 < G0 ∧
    (∀ t : ℝ, 0 ≤ t → t < 20 →
      0 < a t ∧ 0 < a' t / a t ∧
      HasDerivAt a (a' t) t ∧ HasDerivAt a' (a'' t) t ∧
      HasDerivAt phi (phi' t) t ∧ HasDerivAt phi' (phi'' t) t ∧
      HasDerivAt exactFLRWScalarV (V_phi (phi t)) (phi t) ∧
      Matrix.of (einsteinTensorFLRW4 (gFLRW4 (a t))
        (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (a t) (a' t))
          (dgammaFLRW4 (a t) (a' t) (a'' t))))
        (ricciScalarFLRW4 (gFLRW4Inv (a t))
          (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (a t) (a' t))
            (dgammaFLRW4 (a t) (a' t) (a'' t)))))) =
        (8 * Real.pi * G0) • T_FLRW4_scalar (a t) (phi' t) (exactFLRWScalarV (phi t)) ∧
      phi'' t + 3 * (a' t / a t) * phi' t + V_phi (phi t) = 0) ∧
    (∀ t : ℝ, 0 ≤ t → t < t_exit →
      epsH_scalar (a' t / a t) (phi' t) < 1 ∧ 0 < a'' t) ∧
    (Real.log (a t_exit / a 0) = 199 / 2 ∧ (60 : ℝ) ≤ Real.log (a t_exit / a 0)) ∧
    (epsH_scalar (a' t_exit / a t_exit) (phi' t_exit) = 1 ∧ a'' t_exit = 0) ∧
    (epsH_scalar (a' 19 / a 19) (phi' 19) = 2 ∧ 1 < epsH_scalar (a' 19 / a 19) (phi' 19) ∧ a'' 19 < 0) := by
  intro phi phi' phi'' a a' a'' V_phi G0 t_exit
  have hG0_pos : 0 < G0 := div_pos one_pos (mul_pos (by norm_num) Real.pi_pos)
  have hG0_eq : 8 * Real.pi * G0 = 1 := by dsimp only [G0]; field_simp [Real.pi_ne_zero]
  have ha_pos : ∀ t : ℝ, 0 < a t := fun t => Real.exp_pos _
  have ha_der : ∀ t : ℝ, HasDerivAt a (a' t) t := fun t => by
    have hpoly : HasDerivAt (fun s : ℝ => 10 * s - s ^ 2 / 4) (10 - t / 2) t := by
      have h1 := (hasDerivAt_id' t).const_mul 10
      have h2 := ((hasDerivAt_id' t).fun_pow 2).div_const 4
      refine (h1.fun_sub h2).congr_deriv ?_
      simp only [Nat.cast_ofNat]; ring
    refine (hpoly.exp).congr_deriv ?_
    dsimp only [a', a]; ring
  have ha'_der : ∀ t : ℝ, HasDerivAt a' (a'' t) t := fun t => by
    have hlin : HasDerivAt (fun s : ℝ => 10 - s / 2) (-1 / 2) t := by
      refine ((hasDerivAt_const t (10 : ℝ)).fun_sub ((hasDerivAt_id' t).div_const 2)).congr_deriv ?_
      ring
    refine (hlin.fun_mul (ha_der t)).congr_deriv ?_
    dsimp only [a'', a']; ring
  have hphi_der : ∀ t : ℝ, HasDerivAt phi (phi' t) t := fun t => by
    refine ((hasDerivAt_const t (20 : ℝ)).fun_sub (hasDerivAt_id' t)).congr_deriv ?_
    simp [phi']
  have hphi'_der : ∀ t : ℝ, HasDerivAt phi' (phi'' t) t := fun t => hasDerivAt_const t _
  have hV_der : ∀ x : ℝ, HasDerivAt exactFLRWScalarV (V_phi x) x := fun x => by
    have h1 := ((hasDerivAt_id' x).fun_pow 2).const_mul (3 / 4 : ℝ)
    refine (h1.sub_const (1 / 2 : ℝ)).congr_deriv ?_
    simp only [Nat.cast_ofNat, V_phi]; ring
  have hH_eq : ∀ t : ℝ, a' t / a t = 10 - t / 2 := fun t => by
    dsimp only [a']; field_simp [(ha_pos t).ne']
  have ha''_div : ∀ t : ℝ, a'' t / a t = (10 - t / 2) ^ 2 - 1 / 2 := fun t => by
    dsimp only [a'']; field_simp [(ha_pos t).ne']
  have heps_eq : ∀ t : ℝ, t < 20 → epsH_scalar (a' t / a t) (phi' t) = 2 / (20 - t) ^ 2 := fun t ht => by
    unfold epsH_scalar
    rw [hH_eq t]
    dsimp only [phi']
    have ht_ne : 20 - t ≠ 0 := by linarith
    rw [show (10 - t / 2) ^ 2 = (20 - t) ^ 2 / 4 by ring]
    exact (div_eq_div_iff (div_ne_zero (pow_ne_zero 2 ht_ne) (by norm_num))
      (pow_ne_zero 2 ht_ne)).mpr (by ring)
  have hrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨hG0_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _ ht20
    have hH_pos : 0 < a' t / a t := by rw [hH_eq t]; linarith
    have hF1 : (a' t / a t) ^ 2 = (8 * Real.pi * G0 / 3) * ((1 / 2 : ℝ) * phi' t ^ 2 + exactFLRWScalarV (phi t)) := by
      rw [hG0_eq, hH_eq t]
      dsimp only [phi', phi, exactFLRWScalarV]
      ring
    have hF2 : a'' t / a t = (8 * Real.pi * G0 / 3) * (exactFLRWScalarV (phi t) - phi' t ^ 2) := by
      rw [hG0_eq, ha''_div t]
      dsimp only [phi', phi, exactFLRWScalarV]
      ring
    have hEin := (einsteinFLRW4_scalar_coupling.1 G0 (a t) (a' t) (a'' t) (phi' t)
      (exactFLRWScalarV (phi t)) (ha_pos t).ne').mpr ⟨hF1, hF2⟩
    have hKG : phi'' t + 3 * (a' t / a t) * phi' t + V_phi (phi t) = 0 := by
      rw [hH_eq t]
      dsimp only [phi'', phi', phi, V_phi]
      ring
    exact ⟨ha_pos t, hH_pos, ha_der t, ha'_der t, hphi_der t, hphi'_der t, hV_der (phi t), hEin, hKG⟩
  · intro t _ hlt
    have h20 : t < 20 := by dsimp only [t_exit] at hlt; linarith [hrt2_pos]
    have hdiff : Real.sqrt 2 < 20 - t := by dsimp only [t_exit] at hlt; linarith
    have hsq : 2 < (20 - t) ^ 2 := by nlinarith [hrt2, hrt2_pos]
    rw [heps_eq t h20]
    refine ⟨by rw [div_lt_one (by linarith : (0 : ℝ) < (20 - t) ^ 2)]; exact hsq, ?_⟩
    have hpos : 0 < (10 - t / 2) ^ 2 - 1 / 2 := by
      rw [show (10 - t / 2) ^ 2 - 1 / 2 = ((20 - t) ^ 2 - 2) / 4 by ring]
      linarith
    exact mul_pos hpos (ha_pos t)
  · have ha0 : a 0 = 1 := by simp [a]
    have hlog_eq : Real.log (a t_exit / a 0) = 199 / 2 := by
      rw [ha0, div_one]
      dsimp only [a]
      rw [Real.log_exp]
      dsimp only [t_exit]
      have hid : 10 * (20 - Real.sqrt 2) - (20 - Real.sqrt 2) ^ 2 / 4 = 100 - Real.sqrt 2 ^ 2 / 4 := by ring
      rw [hid, hrt2]
      norm_num
    exact ⟨hlog_eq, by rw [hlog_eq]; norm_num⟩
  · have hlt20 : t_exit < 20 := by dsimp only [t_exit]; linarith [hrt2_pos]
    rw [heps_eq t_exit hlt20]
    have hd : 20 - t_exit = Real.sqrt 2 := by dsimp only [t_exit]; ring
    rw [hd, hrt2, div_self two_ne_zero]
    refine ⟨rfl, ?_⟩
    dsimp only [a'']
    rw [show (10 - t_exit / 2) ^ 2 - 1 / 2 = ((20 - t_exit) ^ 2 - 2) / 4 by ring, hd, hrt2]
    simp
  · rw [heps_eq 19 (by norm_num)]
    have he2 : (2 : ℝ) / (20 - 19) ^ 2 = 2 := by norm_num
    rw [he2]
    refine ⟨rfl, by norm_num, ?_⟩
    dsimp only [a'']
    have hcoef : (10 - (19 : ℝ) / 2) ^ 2 - 1 / 2 = -1 / 4 := by norm_num
    rw [hcoef]
    nlinarith [ha_pos 19]

/-- **Headline Theorem 3 (`ModuliInflation_Weyl4PlusD_CoupledFLRW_Rolling60EFolds_And_Exit_CRY141`, `CRY-141`, `shape, not a result`):**
Closes ALL Audit `DG` blockers on `CRY-141` (`inflation`, `COS-020`):
1. Derives canonical radion `kappaRadion d = sqrt(d(d+2)/2)` (`kappaRadion 7 ^ 2 = 63/2`) and exact
   `d = 7` exponents `(7, 9, 15, 18, 21)` from `4 + d` Weyl reduction `weyl4dRadionLagrangian`,
   bundled alongside `E11E12ShiftAndDynamicalOrbifoldLeptogenesis` (`240` `e8Roots`, `+8` vs `-328/9` & `-232`)
   and `E10KasnerBilliard` (`alphaEl 10` norm^2 = `2`, unique `d = 10`) and `EscA`/`EscB` de Sitter windows
   (`d = 7` and `(1, A2, A3)` are put-in choices here, not algebraically derived from `kacZ1`/`alphaEl 10`).
2. Exact coupling of `DiscreteCosmology.einsteinTensorFLRW4` to `T_FLRW4_scalar`, deriving Friedmann
   scalar equations, `a''/a = H^2 (1 - epsH_scalar H phi')`, and Klein-Gordon via `friedmann_continuity_iff`.
3. `EscA (9, 18, 21)` hilltop `b_top > 1` (`eta_V < 0`), rolling slow-roll plateau `N_e >= 60` via
   Mathlib `intervalIntegral` (`eps_V < 1/100`, `|eta_V| < 1/100`, `integral_comp_mul_deriv'` to `phi`).
4. Single-field exit `eps_V >= 1` (`r = 99/100`) AND two-field hybrid waterfall `hybWaterfallPot`
   (`N_e >= 60`, stabilized plateau `chi = 0`, tachyonic trigger at `phi = 0`, `eps_V = 32/9 >= 1`,
   and stable Minkowski vacuum `(0, 1)` with `V = 0`).
5. Exact closed-form `HasDerivAt` coupled `einsteinTensorFLRW4` + Klein-Gordon rolling-and-exiting
   trajectory for the separate quadratic-shifted toy scalar potential `exactFLRWScalarV(phi) = (3/4) phi^2 - 1/2`
   (negative for `|phi| < sqrt(2/3)`, distinct from `escAPotential` / `hybWaterfallPot`;
   `N_e = 99.5 >= 60`, `eps_H(t_exit) = 1`, `eps_H(19) = 2 > 1`). -/
theorem ModuliInflation_Weyl4PlusD_CoupledFLRW_Rolling60EFolds_And_Exit_CRY141 :
    ((∀ d aE aE' b b' rhoD kInt : ℝ, 0 < d → 0 < b →
        weyl4dRadionLagrangian d aE aE' b b' rhoD kInt =
          aE ^ 3 * (-3 * (aE' / aE) ^ 2 + (1 / 2 : ℝ) * (kappaRadion d * (b' / b)) ^ 2 -
            b ^ (-d) * (rhoD - kInt / (2 * b ^ 2)))) ∧
      kappaRadion 7 ^ 2 = 63 / 2 ∧
      (∀ b Λ Qm cCas Qe kInt : ℝ, 0 < b →
        b ^ (-7 : ℝ) * ((Λ + Qm ^ 2 / 2 * b ^ (-8 : ℝ) + cCas * b ^ (-11 : ℝ) +
            Qe ^ 2 / 2 * b ^ (-14 : ℝ)) - kInt / (2 * b ^ 2)) =
          Λ * b ^ (-7 : ℝ) - (kInt / 2) * b ^ (-9 : ℝ) + (Qm ^ 2 / 2) * b ^ (-15 : ℝ) +
            cCas * b ^ (-18 : ℝ) + (Qe ^ 2 / 2) * b ^ (-21 : ℝ)) ∧
      ((orbifoldTotalCounts kacZ1 1 = [(0, 240)] ∧ orbifoldCasimirPer kacZ1 = 8 ∧
          orbifoldCasimirPer kacZ3 = -328 / 9 ∧ orbifoldCasimirAP kacZ1 = -232) ∧
        (alphaEl 10 ⬝ᵥ (dewittGInv 10 *ᵥ alphaEl 10) = 2 ∧
          ∀ d : ℕ, 3 ≤ d → (alphaEl d ⬝ᵥ (dewittGInv d *ᵥ alphaEl d) = 2 ↔ d = 10)))) ∧
    ((∀ (G a a' a'' phi' V : ℝ), a ≠ 0 →
        let gam := gammaFLRW4 a a'
        let dgam := dgammaFLRW4 a a' a''
        let Rmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (ricciTensorFLRW4 gam dgam)
        let Rscal := ricciScalarFLRW4 (gFLRW4Inv a) Rmat
        let Gmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (einsteinTensorFLRW4 (gFLRW4 a) Rmat Rscal)
        (Gmat = (8 * Real.pi * G) • T_FLRW4_scalar a phi' V ↔
          (a' / a) ^ 2 = (8 * Real.pi * G / 3) * ((1 / 2 : ℝ) * phi' ^ 2 + V) ∧
          a'' / a = (8 * Real.pi * G / 3) * (V - phi' ^ 2))) ∧
      (∀ (H a a'' phi' V : ℝ), 0 < a → 0 < H →
        3 * H ^ 2 = (1 / 2 : ℝ) * phi' ^ 2 + V →
        a'' / a = (1 / 3 : ℝ) * (V - phi' ^ 2) →
        a'' / a = H ^ 2 * (1 - epsH_scalar H phi') ∧
        (0 < a'' ↔ epsH_scalar H phi' < 1) ∧
        (a'' ≤ 0 ↔ 1 ≤ epsH_scalar H phi')) ∧
      (∀ (t : ℝ) (a a' a'' phi phi' phi'' V V_phi : ℝ → ℝ),
        0 < a t → a' t ≠ 0 → phi' t ≠ 0 →
        HasDerivAt a (a' t) t → HasDerivAt a' (a'' t) t →
        HasDerivAt phi (phi' t) t → HasDerivAt phi' (phi'' t) t →
        HasDerivAt V (V_phi (phi t)) (phi t) →
        (∀ s : ℝ, 3 * (a' s / a s) ^ 2 = (1 / 2 : ℝ) * phi' s ^ 2 + V (phi s)) →
        (a'' t / a t = (1 / 3 : ℝ) * (V (phi t) - phi' t ^ 2) ↔
          phi'' t + 3 * (a' t / a t) * phi' t + V_phi (phi t) = 0))) ∧
    (let r : ℝ := 300007 / 700000
     let A2 : ℝ := (9 + 21 * (3 * r)) / 18
     let A3 : ℝ := 3 * r
     let b1 : ℝ := 1000001 / 1000000
     let b2 : ℝ := 1000003 / 1000000
     let b_hi : ℝ := 1000005 / 1000000
     let phi1 : ℝ := kappaRadion 7 * Real.log b1
     let phi2 : ℝ := kappaRadion 7 * Real.log b2
     (∃ b_top ∈ Set.Ioo b2 b_hi,
       moduliPot3_d1 1 A2 A3 9 18 21 b_top = 0 ∧
       etaVSlowRoll (escAPotential r b_top) (moduliPot3_d1 1 A2 A3 9 18 21 b_top)
         (moduliPot3_d2 1 A2 A3 9 18 21 b_top) (kappaRadion 7) b_top < 0) ∧
     (∀ b ∈ Set.Icc b1 b2,
       0 < escAPotential r 1 ∧ escAPotential r 1 ≤ escAPotential r b ∧
       0 < moduliPot3_d1 1 A2 A3 9 18 21 b ∧
       moduliPot3_d1 1 A2 A3 9 18 21 b ≤ 63 / 10 ^ 10 ∧
       epsVSlowRoll (escAPotential r b) (moduliPot3_d1 1 A2 A3 9 18 21 b) (kappaRadion 7) b < 1 / 100 ∧
       |etaVSlowRoll (escAPotential r b) (moduliPot3_d1 1 A2 A3 9 18 21 b)
         (moduliPot3_d2 1 A2 A3 9 18 21 b) (kappaRadion 7) b| < 1 / 100) ∧
     ((∫ b in b1..b2, (kappaRadion 7 ^ 2 * escAPotential r b) /
         (b ^ 2 * moduliPot3_d1 1 A2 A3 9 18 21 b)) =
       (∫ φ in phi1..phi2, (kappaRadion 7 * escAPotential r (Real.exp (φ / kappaRadion 7))) /
         (Real.exp (φ / kappaRadion 7) *
           moduliPot3_d1 1 A2 A3 9 18 21 (Real.exp (φ / kappaRadion 7)))) ∧
      (60 : ℝ) ≤ ∫ b in b1..b2, (kappaRadion 7 ^ 2 * escAPotential r b) /
         (b ^ 2 * moduliPot3_d1 1 A2 A3 9 18 21 b))) ∧
    ((let r_ex : ℝ := 99 / 100
      let A2_ex := (9 + 21 * (3 * r_ex)) / 18
      let A3_ex := 3 * r_ex
      1 ≤ epsVSlowRoll (escAPotential r_ex (101 / 100))
        (moduliPot3_d1 1 A2_ex A3_ex 9 18 21 (101 / 100)) (kappaRadion 7) (101 / 100) ∧
      1 ≤ epsVSlowRoll (escAPotential r_ex (3 / 2))
        (moduliPot3_d1 1 A2_ex A3_ex 9 18 21 (3 / 2)) (kappaRadion 7) (3 / 2)) ∧
     (let r : ℝ := 300007 / 700000
      let b1 : ℝ := 1000001 / 1000000
      let b2 : ℝ := 1000003 / 1000000
      let phi1 : ℝ := kappaRadion 7 * Real.log b1
      let phi2 : ℝ := kappaRadion 7 * Real.log b2
      (∀ phi chi : ℝ,
        HasDerivAt (fun x => hybWaterfallPot r x chi) (hybWaterfallPot_dPhi r phi chi) phi ∧
        HasDerivAt (fun y => hybWaterfallPot r phi y) (hybWaterfallPot_dChi phi chi) chi) ∧
      (∀ phi ∈ Set.Icc phi1 phi2,
        0 < (10 : ℝ) ^ 12 * phi ^ 2 - 1 ∧
        (1 / 4 : ℝ) ≤ hybWaterfallPot r phi 0 ∧
        epsVSlowRoll (hybWaterfallPot r phi 0) (hybWaterfallPot_dPhi r phi 0) 1 1 < 1 / 100 ∧
        |((Real.exp (phi / kappaRadion 7)) ^ 2 *
            moduliPot3_d2 1 ((9 + 21 * (3 * r)) / 18) (3 * r) 9 18 21 (Real.exp (phi / kappaRadion 7)) +
            Real.exp (phi / kappaRadion 7) *
              moduliPot3_d1 1 ((9 + 21 * (3 * r)) / 18) (3 * r) 9 18 21 (Real.exp (phi / kappaRadion 7))) /
            (kappaRadion 7 ^ 2 * hybWaterfallPot r phi 0)| < 1 / 100) ∧
      (60 : ℝ) ≤ ∫ phi in phi1..phi2, hybWaterfallPot r phi 0 / hybWaterfallPot_dPhi r phi 0 ∧
      (hybWaterfallPot_dPhi r 0 0 = 0 ∧ hybWaterfallPot_dChi 0 0 = 0 ∧
        3 * (0 : ℝ) ^ 2 - 1 + (10 : ℝ) ^ 12 * (0 : ℝ) ^ 2 < 0) ∧
      (hybWaterfallPot r 0 (1 / 2) = 9 / 64 ∧ hybWaterfallPot_dChi 0 (1 / 2) = -3 / 8 ∧
        (1 / 2 : ℝ) * (hybWaterfallPot_dChi 0 (1 / 2) / hybWaterfallPot r 0 (1 / 2)) ^ 2 = 32 / 9 ∧
        (1 : ℝ) ≤ 32 / 9) ∧
      (hybWaterfallPot r 0 1 = 0 ∧ hybWaterfallPot_dPhi r 0 1 = 0 ∧ hybWaterfallPot_dChi 0 1 = 0 ∧
        0 < 3 * (1 : ℝ) ^ 2 - 1 + (10 : ℝ) ^ 12 * (0 : ℝ) ^ 2 ∧
        0 < (10 : ℝ) ^ 12 * (1 : ℝ) ^ 2 +
          moduliPot3_d2 1 ((9 + 21 * (3 * r)) / 18) (3 * r) 9 18 21 1 / kappaRadion 7 ^ 2))) ∧
    (let phi : ℝ → ℝ := fun t => 20 - t
     let phi' : ℝ → ℝ := fun _ => -1
     let phi'' : ℝ → ℝ := fun _ => 0
     let a : ℝ → ℝ := fun t => Real.exp (10 * t - t ^ 2 / 4)
     let a' : ℝ → ℝ := fun t => (10 - t / 2) * a t
     let a'' : ℝ → ℝ := fun t => ((10 - t / 2) ^ 2 - 1 / 2) * a t
     let V_phi : ℝ → ℝ := fun x => (3 / 2 : ℝ) * x
     let G0 : ℝ := 1 / (8 * Real.pi)
     let t_exit : ℝ := 20 - Real.sqrt 2
     (∀ t : ℝ, 0 ≤ t → t < 20 →
       0 < a t ∧ 0 < a' t / a t ∧
       HasDerivAt a (a' t) t ∧ HasDerivAt a' (a'' t) t ∧
       HasDerivAt phi (phi' t) t ∧ HasDerivAt phi' (phi'' t) t ∧
       HasDerivAt exactFLRWScalarV (V_phi (phi t)) (phi t) ∧
       Matrix.of (einsteinTensorFLRW4 (gFLRW4 (a t))
         (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (a t) (a' t))
           (dgammaFLRW4 (a t) (a' t) (a'' t))))
         (ricciScalarFLRW4 (gFLRW4Inv (a t))
           (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (a t) (a' t))
             (dgammaFLRW4 (a t) (a' t) (a'' t)))))) =
         (8 * Real.pi * G0) • T_FLRW4_scalar (a t) (phi' t) (exactFLRWScalarV (phi t)) ∧
       phi'' t + 3 * (a' t / a t) * phi' t + V_phi (phi t) = 0) ∧
     (∀ t : ℝ, 0 ≤ t → t < t_exit →
       epsH_scalar (a' t / a t) (phi' t) < 1 ∧ 0 < a'' t) ∧
     (Real.log (a t_exit / a 0) = 199 / 2 ∧ (60 : ℝ) ≤ Real.log (a t_exit / a 0)) ∧
     (epsH_scalar (a' t_exit / a t_exit) (phi' t_exit) = 1 ∧ a'' t_exit = 0) ∧
     (epsH_scalar (a' 19 / a 19) (phi' 19) = 2 ∧ 1 < epsH_scalar (a' 19 / a 19) (phi' 19) ∧ a'' 19 < 0)) := by
  have hWeyl : ∀ d aE aE' b b' rhoD kInt : ℝ, 0 < d → 0 < b →
      weyl4dRadionLagrangian d aE aE' b b' rhoD kInt =
        aE ^ 3 * (-3 * (aE' / aE) ^ 2 + (1 / 2 : ℝ) * (kappaRadion d * (b' / b)) ^ 2 -
          b ^ (-d) * (rhoD - kInt / (2 * b ^ 2))) := fun d aE aE' b b' rhoD kInt hd hb =>
    (weyl_reduction_4_plus_d d aE aE' b b' rhoD kInt hd hb).1
  have hkap7 : kappaRadion 7 ^ 2 = 63 / 2 :=
    (weyl_reduction_4_plus_d 7 1 0 1 0 0 0 (by norm_num) one_pos).2.1
  have hPow : ∀ b Λ Qm cCas Qe kInt : ℝ, 0 < b →
      b ^ (-7 : ℝ) * ((Λ + Qm ^ 2 / 2 * b ^ (-8 : ℝ) + cCas * b ^ (-11 : ℝ) +
          Qe ^ 2 / 2 * b ^ (-14 : ℝ)) - kInt / (2 * b ^ 2)) =
        Λ * b ^ (-7 : ℝ) - (kInt / 2) * b ^ (-9 : ℝ) + (Qm ^ 2 / 2) * b ^ (-15 : ℝ) +
          cCas * b ^ (-18 : ℝ) + (Qe ^ 2 / 2) * b ^ (-21 : ℝ) := fun b Λ Qm cCas Qe kInt hb =>
    (weyl_reduction_4_plus_d 7 1 0 b 0 0 kInt (by norm_num) hb).2.2 Λ Qm cCas Qe
  have hTw := tower_casimir_and_f4_sign_link
  have hSc := einsteinFLRW4_scalar_coupling
  have hHill := escA_hilltop_and_efold_integral_ge_60
  have hEx := escA_exit_and_hybrid_waterfall
  have hCoup := coupled_einsteinFLRW4_rolling_and_exit_solution
  refine ⟨⟨hWeyl, hkap7, hPow, ⟨hTw.1, hTw.2.1⟩⟩, hSc, hHill, hEx, hCoup.2⟩


/-! ## §4. Bundled Master Theorem & Standard-Axiom Audits -/

/-- **Combined Master Theorem (`QuantumCompletion_And_ModuliInflation_master`, `CRY-103`, `CRY-163`, `CRY-141`, `shape, not a result`):**
Bundles all three Audit `DA` / `DG` clean-crystal closure theorems into a single verified entry point. -/
theorem QuantumCompletion_And_ModuliInflation_master :
    (∀ mu1 mu2 alpha1 beta1 alpha2 beta2 g_c : ℝ,
      0 < mu1 → mu1 < mu2 → mu2 < Real.pi / 2 → g_c ≠ 0 →
      ∃ vg ∈ Set.Ioo 0 (Real.cos mu2),
        accelNorm_qua136 mu1 alpha1 beta1 g_c vg ≠ accelNorm_qua136 mu2 alpha2 beta2 g_c vg) ∧
    (let m1 : ℝ := 4 / 5
     let k1 := Real.arcsin (3 / 5)
     let m2 : ℝ := 3 / 5
     let k2 := Real.arcsin (4 / 5)
     fccAxisVgW4 0 m1 k1 = 12 / 25 ∧
     fccAxisVgW4 0 m2 k2 = 12 / 25 ∧
     fccAxisAccelNormW4 0 m1 k1 ≠ fccAxisAccelNormW4 0 m2 k2) ∧
    ((∀ (twoJL twoJR : ℕ)
        (W : Matrix (Fin 2) (Fin 2) ℂ → SpinorTensor twoJL twoJR → SpinorTensor twoJR twoJL → ℂ),
        (∀ X (c : ℂ) u v, W X (c • u) v = c * W X u v) →
        (∀ X (c : ℂ) u v, W X u (c • v) = c * W X u v) →
        (∀ (L R : Matrix (Fin 2) (Fin 2) ℂ), L.det = 1 → R.det = 1 →
          ∀ X u v, W (sl2cMinkAction L R X) (actSL2C twoJL twoJR L R u) (actSL2C twoJR twoJL L R v) = W X u v) →
        ∀ t x y z : ℝ, ∀ u v,
          W (hermMink (-t) (-x) (-y) (-z)) u v =
            ((-1 : ℂ) ^ (twoJL + twoJR)) * W (hermMink t x y z) u v) ∧
      fccDiracSpinStatsMatch 1 (-1) ∧ ¬ fccDiracSpinStatsMatch 1 1 ∧
      photonSpinStatsMatch 2 1 ∧ ¬ photonSpinStatsMatch 2 (-1)) ∧
    ((60 : ℝ) ≤ ∫ b in (1000001 / 1000000 : ℝ)..(1000003 / 1000000 : ℝ),
        (kappaRadion 7 ^ 2 * escAPotential (300007 / 700000) b) /
          (b ^ 2 * moduliPot3_d1 1 ((9 + 21 * (3 * (300007 / 700000))) / 18)
            (3 * (300007 / 700000)) 9 18 21 b) ∧
      (60 : ℝ) ≤ Real.log (Real.exp (10 * (20 - Real.sqrt 2) - (20 - Real.sqrt 2) ^ 2 / 4) /
        Real.exp (10 * 0 - 0 ^ 2 / 4)) ∧
      epsH_scalar (((10 - (19 : ℝ) / 2) * Real.exp (10 * 19 - 19 ^ 2 / 4)) /
        Real.exp (10 * 19 - 19 ^ 2 / 4)) (-1) = 2) := by
  have h103 := TurnRules_FixedVgNoGo_QUA136_And_FCCDirac3D_CRY103
  have h163 := SpinStatistics_NonCircularBHW_SL2CCovariance_And_FCC12_CRY163
  have h141 := ModuliInflation_Weyl4PlusD_CoupledFLRW_Rolling60EFolds_And_Exit_CRY141
  refine ⟨fun mu1 mu2 a1 b1 a2 b2 gc h1 h12 h2 hgc => ?_,
    ⟨h103.2.2.2.1.2.2.1.1, h103.2.2.2.1.2.2.1.2.1, h103.2.2.2.1.2.2.1.2.2.2.2⟩,
    ⟨fun twoJL twoJR W hL hR hCov => (h163.1.2.2 twoJL twoJR W hL hR hCov).1,
     h163.2.2.1.2.1, h163.2.2.1.2.2.1, h163.2.2.2.2.1, h163.2.2.2.2.2.1⟩,
    ⟨h141.2.2.1.2.2.2, h141.2.2.2.2.2.2.1.2, h141.2.2.2.2.2.2.2.2.1⟩⟩
  obtain ⟨vg, hvg, _, _, hne⟩ := h103.2.1.2 mu1 mu2 a1 b1 a2 b2 gc h1 h12 h2 hgc
  exact ⟨vg, hvg, hne⟩

#print axioms TurnRules_FixedVgNoGo_QUA136_And_FCCDirac3D_CRY103
#print axioms SpinStatistics_NonCircularBHW_SL2CCovariance_And_FCC12_CRY163
#print axioms ModuliInflation_Weyl4PlusD_CoupledFLRW_Rolling60EFolds_And_Exit_CRY141
#print axioms QuantumCompletion_And_ModuliInflation_master

end Reached.QuantumCompletionAndModuliInflation
