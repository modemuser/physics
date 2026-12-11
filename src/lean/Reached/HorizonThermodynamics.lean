import Mathlib
import Reached.SchwarzschildAndEinstein
import Reached.UnruhEffect
import Reached.MaxwellsDemonAndTolman
import Reached.PlancksLaw
import Reached.NewtonAndRedshift

/-!
# Horizon Thermodynamics (`CRY-082`, `CRY-112`, `CRY-114`, `CRY-182`): Near-Horizon Rindler Limit, Hawking Temperature, First Law, `S = A / (4 G)` Uniqueness, `FCC` Bond-Count Obstruction, and Bekenstein Bound

**Records:** CRY-082, CRY-112, CRY-114, CRY-182, CRY-451
**Shows:**
- **`RindlerLimit_UnruhTolman_ConicalRegularity_And_HawkingTemperature` (`CRY-082` / `STA-022`):**
- Exact isotropic proper radial distance `rhoIso G M r` from `horizonIso G M = G * M / 2` satisfying `rhoIso G M (horizonIso G M) = 0`, `HasDerivAt (rhoIso G M) (rulerIso G M r) r` (`r > 0`), strict positivity `0 < rhoIso G M r` (`r > horizonIso G M`), and exact near-horizon Rindler limit `lapseIso G M r / rhoIso G M r.
- Local static proper acceleration `aLocIso G M r` (`N'(r) / (B(r) * N(r))`) obeying `lapseIso G M r * aLocIso G M r -> surfaceGravitySchw G M` and Tolman-Unruh redshift limit `lapseIso G M r * UnruhEffect.tempUnruh (aLocIso G M r) -> tempHawking G M = 1 / (8 * pi * G * M)` with `betaHawking G M = 8 * pi * G * M`.
- Direct link to `Maxwells Demon And Tolman.T Schw Tolman` (`T_Schw_Tolman * lapseIso = tempHawking` and Planck occupation invariance), `UnruhEffect` KMS periodicity and `SU(1,1)` Bogoliubov squeezing at `a = surfaceGravitySchw G M`, Euclidean conical regularity `beta_E = betaHawking`, `PlancksLaw.nBose` Hawking.
- **`FirstLaw_Smarr_And_AreaTheorem` (`CRY-112` / `WAL-030`):**
**Does not show:**
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/HorizonThermodynamics] is a top-down target specification (continuum GR/QFT/thermo template or put-in FCC12/DwellFlip lattice model), NOT a bottom-up derivation from the.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/CasiniBekensteinSecondLawAndHolography, Reached/HorizonThermodynamics] is a top-down target specification (continuum GR/QFT/thermo template or put-in FCC12/DwellFlip lattice.
**Rests on:** none (mathematics only)
-/

namespace Reached.HorizonThermodynamics

open Filter Topology
open Reached.SchwarzschildAndEinstein
  (lapseIso confFactorIso rulerIso arealRadiusIso horizonIso horizonAreal
   surfaceGravitySchw horizonAreaSchw lapseIso_pos rulerIso_pos
   arealRadiusIso_at_horizon lapseIso_hasDerivAt
   lapseIso_deriv_over_ruler_at_horizon lapseIso_sq_eq_areal)

/-! ## §1. Exact Near-Horizon Rindler Limit, Unruh-Tolman Redshift, and Hawking Temperature (`CRY-082`) -/

/-- Exact isotropic proper radial distance `rho(r)` measured outward from the horizon
`r_H = horizonIso G M = G * M / 2`. -/
noncomputable def rhoIso (G M r : ℝ) : ℝ :=
  (r - horizonIso G M) + G * M * Real.log (r / horizonIso G M) -
    (horizonIso G M) ^ 2 * (1 / r - 1 / horizonIso G M)

/-- Local proper static 4-acceleration `a_loc(r) = N'(r) / (B(r) * N(r))` in isotropic
Schwarzschild coordinates. -/
noncomputable def aLocIso (G M r : ℝ) : ℝ :=
  (4 * G * M / (2 * r + G * M) ^ 2) / (rulerIso G M r * lapseIso G M r)

/-- Hawking temperature `T_H = T_Unruh(kappa) = kappa / (2 * pi) = 1 / (8 * pi * G * M)`. -/
noncomputable def tempHawking (G M : ℝ) : ℝ :=
  UnruhEffect.tempUnruh (surfaceGravitySchw G M)

/-- Hawking inverse temperature `beta_H = beta_Unruh(kappa) = 2 * pi / kappa = 8 * pi * G * M`. -/
noncomputable def betaHawking (G M : ℝ) : ℝ :=
  UnruhEffect.betaUnruh (surfaceGravitySchw G M)

/-- Cubic-mass evaporation curve `M(t) = (M_0^3 - 3 * C * t)^(1/3)` obeying `dM/dt = -C / M^2`
for an arbitrary put-in positive rate constant `C > 0` (not derived here from `(1/4) A_H uRad(T_H)`
or greybody factors). -/
noncomputable def M_evap (M₀ C t : ℝ) : ℝ :=
  (M₀ ^ 3 - 3 * C * t) ^ ((1 : ℝ) / 3)

private lemma rhoIso_at_horizon {G M : ℝ} (hG : 0 < G) (hM : 0 < M) :
    rhoIso G M (horizonIso G M) = 0 := by
  have hrH : horizonIso G M ≠ 0 := by
    simp only [horizonIso]
    positivity
  unfold rhoIso
  simp [div_self hrH]

private lemma lapseIso_at_horizon {G M : ℝ} (hG : 0 < G) (hM : 0 < M) :
    lapseIso G M (horizonIso G M) = 0 := by
  simp only [lapseIso, horizonIso]
  field_simp [hG.ne', hM.ne']
  ring

private lemma rhoIso_hasDerivAt {G M r : ℝ} (hG : 0 < G) (hM : 0 < M) (hr : 0 < r) :
    HasDerivAt (rhoIso G M) (rulerIso G M r) r := by
  let rH := horizonIso G M
  have hrH_pos : 0 < rH := by
    simp only [rH, horizonIso]
    positivity
  have hdiv_pos : 0 < r / rH := div_pos hr hrH_pos
  have hid : HasDerivAt (fun x : ℝ => x) 1 r := hasDerivAt_id r
  have h1 : HasDerivAt (fun x : ℝ => x - rH) 1 r := hid.sub_const rH
  have hdiv : HasDerivAt (fun x : ℝ => x / rH) (1 / rH) r := hid.div_const rH
  have hlog : HasDerivAt (fun x : ℝ => G * M * Real.log (x / rH))
      (G * M * ((1 / rH) / (r / rH))) r :=
    (hdiv.log hdiv_pos.ne').const_mul (G * M)
  have hinv_raw : HasDerivAt (fun x : ℝ => 1 / x) ((0 * r - 1 * 1) / r ^ 2) r :=
    (hasDerivAt_const r (1 : ℝ)).fun_div hid hr.ne'
  have hinv : HasDerivAt (fun x : ℝ => 1 / x) (-1 / r ^ 2) r :=
    hinv_raw.congr_deriv (by ring)
  have h3 : HasDerivAt (fun x : ℝ => rH ^ 2 * (1 / x - 1 / rH)) (rH ^ 2 * (-1 / r ^ 2)) r :=
    (hinv.sub_const (1 / rH)).const_mul (rH ^ 2)
  have htot : HasDerivAt (rhoIso G M)
      (1 + G * M * ((1 / rH) / (r / rH)) - rH ^ 2 * (-1 / r ^ 2)) r :=
    (h1.fun_add hlog).fun_sub h3
  refine htot.congr_deriv ?_
  simp only [rH, horizonIso, rulerIso]
  field_simp [hG.ne', hM.ne', hr.ne']
  ring

private lemma rhoIso_pos {G M r : ℝ} (hG : 0 < G) (hM : 0 < M) (hr : horizonIso G M < r) :
    0 < rhoIso G M r := by
  let rH := horizonIso G M
  have hrH_pos : 0 < rH := by
    simp only [rH, horizonIso]
    positivity
  have hmono : StrictMonoOn (rhoIso G M) (Set.Ici rH) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici rH)
    · intro x hx
      exact (rhoIso_hasDerivAt hG hM (lt_of_lt_of_le hrH_pos hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx_pos : 0 < x := lt_trans hrH_pos hx
      rw [(rhoIso_hasDerivAt hG hM hx_pos).deriv]
      exact rulerIso_pos hG hM hx_pos
  have hlt : rhoIso G M rH < rhoIso G M r :=
    hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr.le) hr
  rwa [rhoIso_at_horizon hG hM] at hlt

private lemma rindler_limit_lapse_over_rho {G M : ℝ} (hG : 0 < G) (hM : 0 < M) :
    Tendsto (fun r => lapseIso G M r / rhoIso G M r)
      (𝓝[>] (horizonIso G M)) (𝓝 (surfaceGravitySchw G M)) := by
  let rH := horizonIso G M
  have hrH_pos : 0 < rH := by
    simp only [rH, horizonIso]
    positivity
  have hd2 : 2 * rH + G * M ≠ 0 := by
    simp only [rH, horizonIso]
    positivity
  have hN_deriv : HasDerivAt (lapseIso G M) (4 * G * M / (2 * rH + G * M) ^ 2) rH :=
    lapseIso_hasDerivAt hrH_pos.ne' hd2
  have hN_slope : Tendsto (slope (lapseIso G M) rH) (𝓝[>] rH)
      (𝓝 (4 * G * M / (2 * rH + G * M) ^ 2)) :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hN_deriv).2
  have hrho_deriv : HasDerivAt (rhoIso G M) (rulerIso G M rH) rH :=
    rhoIso_hasDerivAt hG hM hrH_pos
  have hrho_slope : Tendsto (slope (rhoIso G M) rH) (𝓝[>] rH) (𝓝 (rulerIso G M rH)) :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hrho_deriv).2
  have hruler_ne : rulerIso G M rH ≠ 0 := (rulerIso_pos hG hM hrH_pos).ne'
  have hdiv : Tendsto (fun r => slope (lapseIso G M) rH r / slope (rhoIso G M) rH r) (𝓝[>] rH)
      (𝓝 ((4 * G * M / (2 * rH + G * M) ^ 2) / rulerIso G M rH)) :=
    hN_slope.div hrho_slope hruler_ne
  rw [lapseIso_deriv_over_ruler_at_horizon hG hM] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : rH < r)
  have hsub : r - rH ≠ 0 := sub_ne_zero.mpr hr.ne'
  rw [slope_def_field, slope_def_field, lapseIso_at_horizon hG hM, rhoIso_at_horizon hG hM,
    sub_zero, sub_zero, div_div_div_cancel_right₀ hsub]

private lemma tolman_acc_and_unruh_limits {G M : ℝ} (hG : 0 < G) (hM : 0 < M) :
    Tendsto (fun r => lapseIso G M r * aLocIso G M r)
      (𝓝[>] (horizonIso G M)) (𝓝 (surfaceGravitySchw G M)) ∧
    Tendsto (fun r => lapseIso G M r * UnruhEffect.tempUnruh (aLocIso G M r))
      (𝓝[>] (horizonIso G M)) (𝓝 (tempHawking G M)) := by
  let rH := horizonIso G M
  have hrH_pos : 0 < rH := by
    simp only [rH, horizonIso]
    positivity
  have hden_ne : 2 * rH + G * M ≠ 0 := by
    simp only [rH, horizonIso]
    positivity
  have h2rH_ne : 2 * rH ≠ 0 := by
    simp only [rH, horizonIso]
    positivity
  have hruler_ne : rulerIso G M rH ≠ 0 := (rulerIso_pos hG hM hrH_pos).ne'
  let g : ℝ → ℝ := fun r => (4 * G * M / (2 * r + G * M) ^ 2) / rulerIso G M r
  have hc1 : ContinuousAt (fun r : ℝ => 4 * G * M / (2 * r + G * M) ^ 2) rH :=
    continuousAt_const.div
      (((continuousAt_const.mul continuousAt_id).add continuousAt_const).pow 2)
      (pow_ne_zero 2 hden_ne)
  have hc2 : ContinuousAt (rulerIso G M) rH := by
    change ContinuousAt (fun r => (1 + G * M / (2 * r)) ^ 2) rH
    exact (continuousAt_const.add
      (continuousAt_const.div (continuousAt_const.mul continuousAt_id) h2rH_ne)).pow 2
  have hcg : ContinuousAt g rH := hc1.div hc2 hruler_ne
  have hg_tend : Tendsto g (𝓝[>] rH) (𝓝 (g rH)) :=
    hcg.tendsto.mono_left nhdsWithin_le_nhds
  have hg_val : g rH = surfaceGravitySchw G M :=
    lapseIso_deriv_over_ruler_at_horizon hG hM
  rw [hg_val] at hg_tend
  have hacc_tend : Tendsto (fun r => lapseIso G M r * aLocIso G M r)
      (𝓝[>] rH) (𝓝 (surfaceGravitySchw G M)) := by
    refine hg_tend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : rH < r)
    have hN_pos : 0 < lapseIso G M r :=
      lapseIso_pos hG hM (by dsimp only [rH, horizonIso] at hr; exact hr)
    have hr_pos : 0 < r := lt_trans hrH_pos hr
    have hB_ne : rulerIso G M r ≠ 0 := (rulerIso_pos hG hM hr_pos).ne'
    dsimp only [g]
    unfold aLocIso
    field_simp [hN_pos.ne', hB_ne]
  have htemp_tend : Tendsto (fun r => lapseIso G M r * UnruhEffect.tempUnruh (aLocIso G M r))
      (𝓝[>] rH) (𝓝 (tempHawking G M)) := by
    have hdiv := hacc_tend.div_const (2 * Real.pi)
    refine hdiv.congr fun r => ?_
    unfold UnruhEffect.tempUnruh
    ring
  exact ⟨hacc_tend, htemp_tend⟩

private lemma tempHawking_basic {G M : ℝ} (hG : 0 < G) (hM : 0 < M) :
    tempHawking G M = surfaceGravitySchw G M / (2 * Real.pi) ∧
    tempHawking G M = 1 / (8 * Real.pi * G * M) ∧
    betaHawking G M = 2 * Real.pi / surfaceGravitySchw G M ∧
    betaHawking G M = 8 * Real.pi * G * M ∧
    0 < tempHawking G M ∧
    0 < betaHawking G M ∧
    betaHawking G M * tempHawking G M = 1 := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hT_eq1 : tempHawking G M = surfaceGravitySchw G M / (2 * Real.pi) := rfl
  have hT_eq2 : tempHawking G M = 1 / (8 * Real.pi * G * M) := by
    unfold tempHawking UnruhEffect.tempUnruh
    simp only [surfaceGravitySchw]
    field_simp [hG.ne', hM.ne', hpi.ne']
    ring
  have hb_eq1 : betaHawking G M = 2 * Real.pi / surfaceGravitySchw G M := rfl
  have hb_eq2 : betaHawking G M = 8 * Real.pi * G * M := by
    unfold betaHawking UnruhEffect.betaUnruh
    simp only [surfaceGravitySchw]
    field_simp [hG.ne', hM.ne']
    ring
  have hT_pos : 0 < tempHawking G M := by rw [hT_eq2]; positivity
  have hb_pos : 0 < betaHawking G M := by rw [hb_eq2]; positivity
  have hprod : betaHawking G M * tempHawking G M = 1 := by
    rw [hb_eq2, hT_eq2]
    field_simp [hG.ne', hM.ne', hpi.ne']
  exact ⟨hT_eq1, hT_eq2, hb_eq1, hb_eq2, hT_pos, hb_pos, hprod⟩

private lemma hawking_evap_core {M₀ C t : ℝ} (hM₀ : 0 < M₀) (hC : 0 < C)
    (ht : t < M₀ ^ 3 / (3 * C)) :
    0 < M_evap M₀ C t ∧
    M_evap M₀ C t ^ 3 = M₀ ^ 3 - 3 * C * t ∧
    HasDerivAt (M_evap M₀ C) (-C / M_evap M₀ C t ^ 2) t ∧
    M_evap M₀ C 0 = M₀ ∧
    M_evap M₀ C (M₀ ^ 3 / (3 * C)) = 0 := by
  have h3C : 0 < 3 * C := by positivity
  have h1 : 3 * C * t < M₀ ^ 3 := by
    have hmul := (lt_div_iff₀ h3C).mp ht
    linarith
  have harg_pos : 0 < M₀ ^ 3 - 3 * C * t := by linarith
  have hMe_pos : 0 < M_evap M₀ C t := Real.rpow_pos_of_pos harg_pos _
  have hMe_cube : M_evap M₀ C t ^ 3 = M₀ ^ 3 - 3 * C * t := by
    unfold M_evap
    rw [← Real.rpow_natCast ((M₀ ^ 3 - 3 * C * t) ^ ((1 : ℝ) / 3)) 3,
      ← Real.rpow_mul harg_pos.le,
      show ((1 : ℝ) / 3) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have hderiv : HasDerivAt (M_evap M₀ C) (-C / M_evap M₀ C t ^ 2) t := by
    have hid : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    have hmul : HasDerivAt (fun s : ℝ => 3 * C * s) (3 * C) t := by
      simpa using hid.const_mul (3 * C)
    have hlin : HasDerivAt (fun s : ℝ => M₀ ^ 3 - 3 * C * s) (-3 * C) t :=
      ((hasDerivAt_const t (M₀ ^ 3)).fun_sub hmul).congr_deriv (by ring)
    have hrp := hlin.rpow_const (p := (1 : ℝ) / 3) (Or.inl harg_pos.ne')
    have hsub1 : (M₀ ^ 3 - 3 * C * t) ^ ((1 : ℝ) / 3 - 1) =
        M_evap M₀ C t / (M₀ ^ 3 - 3 * C * t) :=
      Real.rpow_sub_one harg_pos.ne' ((1 : ℝ) / 3)
    refine hrp.congr_deriv ?_
    rw [hsub1, ← hMe_cube]
    field_simp [hMe_pos.ne']
  have hM_zero : M_evap M₀ C 0 = M₀ := by
    unfold M_evap
    rw [mul_zero, sub_zero, ← Real.rpow_natCast M₀ 3, ← Real.rpow_mul hM₀.le,
      show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one]
  have hM_evap : M_evap M₀ C (M₀ ^ 3 / (3 * C)) = 0 := by
    unfold M_evap
    have hcancel : 3 * C * (M₀ ^ 3 / (3 * C)) = M₀ ^ 3 := by field_simp [hC.ne']
    rw [hcancel, sub_self, Real.zero_rpow (by norm_num)]
  exact ⟨hMe_pos, hMe_cube, hderiv, hM_zero, hM_evap⟩

/-- **Section Theorem 1 (`RindlerLimit_UnruhTolman_ConicalRegularity_And_HawkingTemperature`, `CRY-082`):**
1. Exact isotropic proper radial distance `rhoIso` (`rhoIso(r_H) = 0`, `rhoIso' = rulerIso`, `0 < rhoIso`
   for `r > r_H`), and exact near-horizon Rindler limit `lapseIso G M r / rhoIso G M r -> surfaceGravitySchw G M`.
2. Local proper static acceleration `aLocIso` (`lapseIso * aLocIso -> surfaceGravitySchw`), Tolman-Unruh
   redshift limit `lapseIso * tempUnruh aLocIso -> tempHawking = 1 / (8 * pi * G * M)`, and explicit
   links to `MaxwellsDemonAndTolman.T_Schw_Tolman`, `NewtonAndRedshift.lapseSchw`, and `UnruhEffect`
   KMS periodicity / `SU(1,1)` Bogoliubov squeezing at `a = surfaceGravitySchw G M`.
3. Euclidean conical regularity (`beta_E * kappa * rho = 2 * pi * rho <-> beta_E = betaHawking`),
   `PlancksLaw.nBose` thermal Hawking occupation, negative heat capacity `dT_H/dM < 0`, and
   cubic-mass evaporation scaling `M_evap M_0 C t = (M_0^3 - 3 * C * t)^(1/3)` obeying
   `dM/dt = -C / M^2` with lifetime `M_0^3 / (3 * C)` for an arbitrary put-in positive rate
   constant `C > 0` (not derived here from `(1/4) A_H uRad(T_H)` or greybody factors). -/
theorem RindlerLimit_UnruhTolman_ConicalRegularity_And_HawkingTemperature :
    (∀ G M : ℝ, 0 < G → 0 < M →
      rhoIso G M (horizonIso G M) = 0 ∧
      lapseIso G M (horizonIso G M) = 0 ∧
      (∀ r : ℝ, 0 < r → HasDerivAt (rhoIso G M) (rulerIso G M r) r) ∧
      StrictMonoOn (rhoIso G M) (Set.Ici (horizonIso G M)) ∧
      (∀ r : ℝ, horizonIso G M < r → 0 < rhoIso G M r) ∧
      Tendsto (fun r => lapseIso G M r / rhoIso G M r)
        (𝓝[>] (horizonIso G M)) (𝓝 (surfaceGravitySchw G M))) ∧
    (∀ G M : ℝ, 0 < G → 0 < M →
      tempHawking G M = surfaceGravitySchw G M / (2 * Real.pi) ∧
      tempHawking G M = 1 / (8 * Real.pi * G * M) ∧
      betaHawking G M = 2 * Real.pi / surfaceGravitySchw G M ∧
      betaHawking G M = 8 * Real.pi * G * M ∧
      0 < tempHawking G M ∧
      0 < betaHawking G M ∧
      betaHawking G M * tempHawking G M = 1 ∧
      Tendsto (fun r => lapseIso G M r * aLocIso G M r)
        (𝓝[>] (horizonIso G M)) (𝓝 (surfaceGravitySchw G M)) ∧
      Tendsto (fun r => lapseIso G M r * UnruhEffect.tempUnruh (aLocIso G M r))
        (𝓝[>] (horizonIso G M)) (𝓝 (tempHawking G M)) ∧
      (∀ r : ℝ, horizonIso G M < r →
        0 < aLocIso G M r ∧
        horizonAreal G M < arealRadiusIso G M r ∧
        NewtonAndRedshift.lapseSchw (horizonAreal G M) (arealRadiusIso G M r) = lapseIso G M r ∧
        MaxwellsDemonAndTolman.T_Schw_Tolman (tempHawking G M) (horizonAreal G M)
          (arealRadiusIso G M r) * lapseIso G M r = tempHawking G M ∧
        ∀ omega : ℝ, 0 < omega →
          PlancksLaw.nBose (1 / MaxwellsDemonAndTolman.T_Schw_Tolman (tempHawking G M)
            (horizonAreal G M) (arealRadiusIso G M r)) omega =
            PlancksLaw.nBose (betaHawking G M) (lapseIso G M r * omega)) ∧
      (∀ z : ℂ,
        UnruhEffect.wightmanDenom (surfaceGravitySchw G M)
          (z + ((betaHawking G M : ℝ) : ℂ) * Complex.I) =
          UnruhEffect.wightmanDenom (surfaceGravitySchw G M) z)) ∧
    (∀ G M : ℝ, 0 < G → 0 < M →
      (∀ rho beta_E : ℝ, 0 < rho →
        (beta_E * (surfaceGravitySchw G M * rho) = 2 * Real.pi * rho ↔
          beta_E = betaHawking G M)) ∧
      (∀ omega : ℝ, 0 < omega →
        0 < PlancksLaw.nBose (betaHawking G M) omega ∧
        PlancksLaw.nBose (betaHawking G M) omega = 1 / (Real.exp (betaHawking G M * omega) - 1) ∧
        Real.exp (-betaHawking G M * omega) =
          PlancksLaw.nBose (betaHawking G M) omega /
            (1 + PlancksLaw.nBose (betaHawking G M) omega) ∧
        Real.sinh (UnruhEffect.unruhSqueezeParam (surfaceGravitySchw G M) omega) ^ 2 =
          PlancksLaw.nBose (betaHawking G M) omega) ∧
      (HasDerivAt (fun m => tempHawking G m) (-1 / (8 * Real.pi * G * M ^ 2)) M ∧
        -1 / (8 * Real.pi * G * M ^ 2) < 0)) ∧
    (∀ M₀ C t : ℝ, 0 < M₀ → 0 < C → t < M₀ ^ 3 / (3 * C) →
      0 < M_evap M₀ C t ∧
      M_evap M₀ C t ^ 3 = M₀ ^ 3 - 3 * C * t ∧
      HasDerivAt (M_evap M₀ C) (-C / M_evap M₀ C t ^ 2) t ∧
      M_evap M₀ C 0 = M₀ ∧
      M_evap M₀ C (M₀ ^ 3 / (3 * C)) = 0) := by
  refine ⟨?_, ?_, ?_, fun _ _ _ hM₀ hC ht => hawking_evap_core hM₀ hC ht⟩
  · intro G M hG hM
    have hrH_pos : 0 < horizonIso G M := by
      simp only [horizonIso]
      positivity
    have hmono : StrictMonoOn (rhoIso G M) (Set.Ici (horizonIso G M)) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici (horizonIso G M))
      · intro x hx
        exact (rhoIso_hasDerivAt hG hM (lt_of_lt_of_le hrH_pos hx)).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        have hx_pos : 0 < x := lt_trans hrH_pos hx
        rw [(rhoIso_hasDerivAt hG hM hx_pos).deriv]
        exact rulerIso_pos hG hM hx_pos
    exact ⟨rhoIso_at_horizon hG hM, lapseIso_at_horizon hG hM,
      fun r hr => rhoIso_hasDerivAt hG hM hr, hmono,
      fun r hr => rhoIso_pos hG hM hr, rindler_limit_lapse_over_rho hG hM⟩
  · intro G M hG hM
    obtain ⟨hT1, hT2, hb1, hb2, hT_pos, hb_pos, hprod⟩ := tempHawking_basic hG hM
    obtain ⟨hacc, hunruh⟩ := tolman_acc_and_unruh_limits hG hM
    have hkappa : 0 < surfaceGravitySchw G M := by
      simp only [surfaceGravitySchw]
      positivity
    have hR := UnruhEffect.RindlerWorldline_BoostIsometry_KMSPeriodicity_And_UnruhTemperature
      (surfaceGravitySchw G M) hkappa
    obtain ⟨_, _, _, hk⟩ := hR
    obtain ⟨_, hper, _, _⟩ := hk
    have hMT := MaxwellsDemonAndTolman.TolmansLaw_RadiativeDetailedBalance_Clausius_E1Shares_And_FCC12
    refine ⟨hT1, hT2, hb1, hb2, hT_pos, hb_pos, hprod, hacc, hunruh, fun r hr => ?_, ?_⟩
    · have hrH_pos : 0 < horizonIso G M := by
        simp only [horizonIso]
        positivity
      have hr_pos : 0 < r := lt_trans hrH_pos hr
      have hN_pos : 0 < lapseIso G M r :=
        lapseIso_pos hG hM (by dsimp only [horizonIso] at hr; exact hr)
      have hB_pos : 0 < rulerIso G M r := rulerIso_pos hG hM hr_pos
      have ha_pos : 0 < aLocIso G M r := by
        unfold aLocIso
        have hnum : 0 < 4 * G * M / (2 * r + G * M) ^ 2 := by positivity
        exact div_pos hnum (mul_pos hB_pos hN_pos)
      have hR_gt : horizonAreal G M < arealRadiusIso G M r := by
        have hdiff : arealRadiusIso G M r - horizonAreal G M =
            (r - horizonIso G M) ^ 2 / r := by
          simp only [arealRadiusIso, horizonAreal, horizonIso]
          field_simp [hr_pos.ne']
          ring
        have hsub_pos : 0 < r - horizonIso G M := sub_pos.mpr hr
        have hpos_diff : 0 < (r - horizonIso G M) ^ 2 / r := div_pos (sq_pos_of_pos hsub_pos) hr_pos
        linarith
      have hlapse_eq :
          NewtonAndRedshift.lapseSchw (horizonAreal G M) (arealRadiusIso G M r) =
            lapseIso G M r := by
        unfold NewtonAndRedshift.lapseSchw
        have hsq := lapseIso_sq_eq_areal hG hM hr_pos
        simp only [horizonAreal]
        rw [← hsq, Real.sqrt_sq hN_pos.le]
      have hTol_eq :
          MaxwellsDemonAndTolman.T_Schw_Tolman (tempHawking G M) (horizonAreal G M)
            (arealRadiusIso G M r) * lapseIso G M r = tempHawking G M := by
        unfold MaxwellsDemonAndTolman.T_Schw_Tolman
        rw [hlapse_eq]
        exact div_mul_cancel₀ (tempHawking G M) hN_pos.ne'
      refine ⟨ha_pos, hR_gt, hlapse_eq, hTol_eq, fun omega homega => ?_⟩
      let T_loc := MaxwellsDemonAndTolman.T_Schw_Tolman (tempHawking G M) (horizonAreal G M)
        (arealRadiusIso G M r)
      have hTloc_pos : 0 < T_loc := by
        dsimp only [T_loc]
        unfold MaxwellsDemonAndTolman.T_Schw_Tolman
        rw [hlapse_eq]
        exact div_pos hT_pos hN_pos
      have hn_iff := (hMT.1.1 T_loc (tempHawking G M) (lapseIso G M r) 1 omega
        hTloc_pos hT_pos hN_pos one_pos homega).1
      have h1T : 1 / tempHawking G M = betaHawking G M := by
        rw [div_eq_iff hT_pos.ne', hprod]
      have hn_eq := hn_iff.mpr (by simpa [mul_one] using hTol_eq)
      dsimp only [T_loc] at hn_eq
      rw [h1T, div_one] at hn_eq
      exact hn_eq
    · intro z
      simpa [betaHawking, UnruhEffect.betaUnruh] using (hper z).1
  · intro G M hG hM
    obtain ⟨_, _, _, _, _, hb_pos, _⟩ := tempHawking_basic hG hM
    have hkappa : 0 < surfaceGravitySchw G M := by
      simp only [surfaceGravitySchw]
      positivity
    have hPL := PlancksLaw.BoseEinstein_SingleMode_And_TwoPol_Partition (betaHawking G M)
    obtain ⟨_, _, hPlanck, _, _⟩ :=
      UnruhEffect.Unruh_SU11BogoliubovSqueeze_PlanckSpectrum_And_E12DetectorDetailedBalance
    refine ⟨fun rho beta_E hrho => ?_, fun omega homega => ?_, ?_⟩
    · have hkr : 0 < surfaceGravitySchw G M * rho := mul_pos hkappa hrho
      constructor
      · intro hcirc
        have hdiv := (eq_div_iff hkr.ne').mpr hcirc
        rw [hdiv]
        unfold betaHawking UnruhEffect.betaUnruh
        field_simp [hkappa.ne', hrho.ne']
      · intro hbe
        rw [hbe]
        unfold betaHawking UnruhEffect.betaUnruh
        field_simp [hkappa.ne']
    · obtain ⟨_, _, _, hn_eq, _⟩ := hPL omega hb_pos homega
      have hexp_gt : 1 < Real.exp (betaHawking G M * omega) :=
        Real.one_lt_exp_iff.mpr (mul_pos hb_pos homega)
      have hden_pos : 0 < Real.exp (betaHawking G M * omega) - 1 := by linarith
      have hn_pos : 0 < PlancksLaw.nBose (betaHawking G M) omega := by
        rw [hn_eq]
        exact one_div_pos.mpr hden_pos
      have hratio : Real.exp (-betaHawking G M * omega) =
          PlancksLaw.nBose (betaHawking G M) omega /
            (1 + PlancksLaw.nBose (betaHawking G M) omega) := by
        rw [hn_eq, show -betaHawking G M * omega = -(betaHawking G M * omega) by ring, Real.exp_neg]
        have he_ne : Real.exp (betaHawking G M * omega) ≠ 0 := (Real.exp_pos _).ne'
        have h1n_ne : 1 + 1 / (Real.exp (betaHawking G M * omega) - 1) ≠ 0 := by positivity
        field_simp [he_ne, hden_pos.ne', h1n_ne]
        ring
      obtain ⟨_, _, hsqz, _⟩ := hPlanck (surfaceGravitySchw G M) omega hkappa homega
      exact ⟨hn_pos, hn_eq, hratio, hsqz⟩
    · have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
      have hid : HasDerivAt (fun m : ℝ => m) 1 M := hasDerivAt_id M
      have hdiv := (hasDerivAt_const M (1 / (8 * Real.pi * G))).fun_div hid hM.ne'
      have hfun : (fun m : ℝ => (1 / (8 * Real.pi * G)) / m) = (fun m : ℝ => tempHawking G m) := by
        ext m
        unfold tempHawking UnruhEffect.tempUnruh
        simp only [surfaceGravitySchw]
        by_cases hm : m = 0
        · simp [hm]
        · field_simp [hG.ne', hm, hpi.ne']
          ring
      rw [hfun] at hdiv
      refine ⟨hdiv.congr_deriv ?_, ?_⟩
      · field_simp [hG.ne', hM.ne', hpi.ne']
        ring
      · rw [div_lt_iff₀ (by positivity : 0 < 8 * Real.pi * G * M ^ 2)]
        norm_num


/-! ## §2. First Law of Horizon Mechanics, Smarr Relation, and Area Theorem (`CRY-112`) -/

/-- Bekenstein-Hawking horizon entropy `S_BH = A / (4 * G) = 4 * pi * G * M^2`. -/
noncomputable def entropyBH (G M : ℝ) : ℝ :=
  horizonAreaSchw G M / (4 * G)

private lemma entropyBH_eq_four_pi_G_M_sq {G : ℝ} (hG : G ≠ 0) (M : ℝ) :
    entropyBH G M = 4 * Real.pi * G * M ^ 2 := by
  simp only [entropyBH, horizonAreaSchw]
  field_simp [hG]
  ring

private lemma entropyBH_hasDerivAt {G : ℝ} (hG : G ≠ 0) (M : ℝ) :
    HasDerivAt (fun m => entropyBH G m) (8 * Real.pi * G * M) M := by
  have hfun : (fun m => entropyBH G m) = (fun m => (4 * Real.pi * G) * m ^ 2) := by
    ext m
    exact entropyBH_eq_four_pi_G_M_sq hG m
  have hpow : HasDerivAt (fun m : ℝ => m ^ 2) (2 * M) M := by
    simpa using (hasDerivAt_id M).fun_pow 2
  rw [hfun]
  exact (hpow.const_mul (4 * Real.pi * G)).congr_deriv (by ring)

/-- **Section Theorem 2 (`FirstLaw_Smarr_And_AreaTheorem`, `CRY-112`):**
1. Closed form `entropyBH G M = 4 * pi * G * M^2 > 0` and exact Smarr relations
   `M = (surfaceGravitySchw G M * horizonAreaSchw G M) / (4 * pi * G) = 2 * tempHawking G M * entropyBH G M`.
2. Exact geometric First Law `dA/dM = 8 * pi * G / kappa` (`(kappa / (8 * pi * G)) * dA/dM = 1`) and
   thermodynamic First Law `dS/dM = 1 / T_H` (`T_H * dS/dM = 1`) via `HasDerivAt`.
3. Hawking binary-merger area theorem `A_f >= A_1 + A_2 <-> M_f^2 >= M_1^2 + M_2^2`, with equal-mass
   saturation `M_f = sqrt 2 * M` and maximum radiated energy fraction `1 - 1 / sqrt 2`. -/
theorem FirstLaw_Smarr_And_AreaTheorem :
    (∀ G M : ℝ, 0 < G → 0 < M →
      entropyBH G M = 4 * Real.pi * G * M ^ 2 ∧
      0 < entropyBH G M ∧
      M = (surfaceGravitySchw G M * horizonAreaSchw G M) / (4 * Real.pi * G) ∧
      M = 2 * tempHawking G M * entropyBH G M ∧
      HasDerivAt (fun m => horizonAreaSchw G m) (8 * Real.pi * G / surfaceGravitySchw G M) M ∧
      (surfaceGravitySchw G M / (8 * Real.pi * G)) * (8 * Real.pi * G / surfaceGravitySchw G M) = 1 ∧
      HasDerivAt (fun m => entropyBH G m) (1 / tempHawking G M) M ∧
      tempHawking G M * (1 / tempHawking G M) = 1) ∧
    (∀ G M₁ M₂ Mf : ℝ, 0 < G → 0 < M₁ → 0 < M₂ → 0 < Mf →
      (horizonAreaSchw G Mf ≥ horizonAreaSchw G M₁ + horizonAreaSchw G M₂ ↔
        Mf ^ 2 ≥ M₁ ^ 2 + M₂ ^ 2) ∧
      (entropyBH G Mf ≥ entropyBH G M₁ + entropyBH G M₂ ↔ Mf ^ 2 ≥ M₁ ^ 2 + M₂ ^ 2)) ∧
    (∀ G M : ℝ, 0 < G → 0 < M →
      horizonAreaSchw G (Real.sqrt 2 * M) = horizonAreaSchw G M + horizonAreaSchw G M ∧
      (2 * M - Real.sqrt 2 * M) / (2 * M) = 1 - 1 / Real.sqrt 2 ∧
      ∀ Mf : ℝ, 0 < Mf →
        horizonAreaSchw G Mf ≥ horizonAreaSchw G M + horizonAreaSchw G M →
        (2 * M - Mf) / (2 * M) ≤ 1 - 1 / Real.sqrt 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G M hG hM
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hS_eq := entropyBH_eq_four_pi_G_M_sq hG.ne' M
    have hS_pos : 0 < entropyBH G M := by rw [hS_eq]; positivity
    have hSmarr_geom : M = (surfaceGravitySchw G M * horizonAreaSchw G M) / (4 * Real.pi * G) := by
      simp only [surfaceGravitySchw, horizonAreaSchw]
      field_simp [hG.ne', hM.ne', hpi.ne']
      ring
    have hSmarr_thermo : M = 2 * tempHawking G M * entropyBH G M := by
      obtain ⟨_, hT2, _⟩ := tempHawking_basic hG hM
      rw [hT2, hS_eq]
      field_simp [hG.ne', hM.ne', hpi.ne']
      ring
    have hpow : HasDerivAt (fun m : ℝ => m ^ 2) (2 * M) M := by
      simpa using (hasDerivAt_id M).fun_pow 2
    have hA_fun : (fun m => horizonAreaSchw G m) = (fun m => (16 * Real.pi * G ^ 2) * m ^ 2) := by
      ext m
      simp only [horizonAreaSchw]
    have hdA : HasDerivAt (fun m => horizonAreaSchw G m)
        (8 * Real.pi * G / surfaceGravitySchw G M) M := by
      rw [hA_fun]
      refine (hpow.const_mul (16 * Real.pi * G ^ 2)).congr_deriv ?_
      simp only [surfaceGravitySchw]
      field_simp [hG.ne', hM.ne']
      ring
    have hkappa_ne : surfaceGravitySchw G M ≠ 0 := by
      simp only [surfaceGravitySchw]
      positivity
    have hFirst_geom :
        (surfaceGravitySchw G M / (8 * Real.pi * G)) *
          (8 * Real.pi * G / surfaceGravitySchw G M) = 1 := by
      field_simp [hkappa_ne, hG.ne', hpi.ne']
    have hdS : HasDerivAt (fun m => entropyBH G m) (1 / tempHawking G M) M := by
      obtain ⟨_, hT2, _⟩ := tempHawking_basic hG hM
      refine (entropyBH_hasDerivAt hG.ne' M).congr_deriv ?_
      rw [hT2]
      field_simp [hG.ne', hM.ne', hpi.ne']
    obtain ⟨_, _, _, _, hT_pos, _⟩ := tempHawking_basic hG hM
    have hFirst_thermo : tempHawking G M * (1 / tempHawking G M) = 1 :=
      mul_one_div_cancel hT_pos.ne'
    exact ⟨hS_eq, hS_pos, hSmarr_geom, hSmarr_thermo, hdA, hFirst_geom, hdS, hFirst_thermo⟩
  · intro G M₁ M₂ Mf hG _ _ _
    have hcA : 0 < 16 * Real.pi * G ^ 2 := by positivity
    have hcS : 0 < 4 * Real.pi * G := by positivity
    have hA_iff : horizonAreaSchw G Mf ≥ horizonAreaSchw G M₁ + horizonAreaSchw G M₂ ↔
        Mf ^ 2 ≥ M₁ ^ 2 + M₂ ^ 2 := by
      simp only [horizonAreaSchw]
      have hfactor : 16 * Real.pi * G ^ 2 * Mf ^ 2 -
          (16 * Real.pi * G ^ 2 * M₁ ^ 2 + 16 * Real.pi * G ^ 2 * M₂ ^ 2) =
          (16 * Real.pi * G ^ 2) * (Mf ^ 2 - (M₁ ^ 2 + M₂ ^ 2)) := by ring
      constructor <;> intro h <;> nlinarith
    have hS_iff : entropyBH G Mf ≥ entropyBH G M₁ + entropyBH G M₂ ↔ Mf ^ 2 ≥ M₁ ^ 2 + M₂ ^ 2 := by
      rw [entropyBH_eq_four_pi_G_M_sq hG.ne' Mf,
        entropyBH_eq_four_pi_G_M_sq hG.ne' M₁,
        entropyBH_eq_four_pi_G_M_sq hG.ne' M₂]
      have hfactor : 4 * Real.pi * G * Mf ^ 2 -
          (4 * Real.pi * G * M₁ ^ 2 + 4 * Real.pi * G * M₂ ^ 2) =
          (4 * Real.pi * G) * (Mf ^ 2 - (M₁ ^ 2 + M₂ ^ 2)) := by ring
      constructor <;> intro h <;> nlinarith
    exact ⟨hA_iff, hS_iff⟩
  · intro G M hG hM
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsat : horizonAreaSchw G (Real.sqrt 2 * M) = horizonAreaSchw G M + horizonAreaSchw G M := by
      simp only [horizonAreaSchw]
      calc 16 * Real.pi * G ^ 2 * (Real.sqrt 2 * M) ^ 2
          = 16 * Real.pi * G ^ 2 * (Real.sqrt 2 ^ 2 * M ^ 2) := by ring
        _ = 16 * Real.pi * G ^ 2 * (2 * M ^ 2) := by rw [hs2]
        _ = 16 * Real.pi * G ^ 2 * M ^ 2 + 16 * Real.pi * G ^ 2 * M ^ 2 := by ring
    have hfrac : (2 * M - Real.sqrt 2 * M) / (2 * M) = 1 - 1 / Real.sqrt 2 := by
      have h1 : (2 * M - Real.sqrt 2 * M) / (2 * M) = 1 - Real.sqrt 2 / 2 := by
        field_simp [hM.ne']
      have h2 : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
        rw [div_eq_div_iff two_ne_zero hs2_pos.ne', one_mul, ← sq, hs2]
      rw [h1, h2]
    refine ⟨hsat, hfrac, fun Mf hMf harea => ?_⟩
    have hsq_ge : Mf ^ 2 ≥ M ^ 2 + M ^ 2 := by
      simp only [horizonAreaSchw] at harea
      have hc : 0 < 16 * Real.pi * G ^ 2 := by positivity
      nlinarith
    have hM_ge : Real.sqrt 2 * M ≤ Mf := by
      have hdiff : Mf ^ 2 - (Real.sqrt 2 * M) ^ 2 ≥ 0 := by
        rw [mul_pow, hs2]
        linarith
      have hsum_pos : 0 < Mf + Real.sqrt 2 * M := by positivity
      have hfac : (Mf - Real.sqrt 2 * M) * (Mf + Real.sqrt 2 * M) =
          Mf ^ 2 - (Real.sqrt 2 * M) ^ 2 := by ring
      nlinarith
    calc (2 * M - Mf) / (2 * M)
        ≤ (2 * M - Real.sqrt 2 * M) / (2 * M) := by
          apply div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 1 - 1 / Real.sqrt 2 := hfrac


/-! ## §3. Bekenstein-Hawking `S = A / (4 G)` Uniqueness & Honest `FCC` Bond-Count Obstruction (`CRY-114`) -/

/-- Continuum spherical `FCC` nearest-neighbor boundary link density in `Z^3` units:
`(1/2) * 12 * sqrt 2 * (1/4) = 3 / sqrt 2`. -/
noncomputable def c_FCC_Z3 : ℝ :=
  (1 / 2 : ℝ) * 12 * Real.sqrt 2 * (1 / 4)

/-- Continuum spherical `FCC` boundary link density in nearest-neighbor bond-length units: `3 * sqrt 2`. -/
noncomputable def c_FCC_nn : ℝ :=
  3 * Real.sqrt 2

/-- Continuum spherical `FCC` boundary link density in unit-site-volume units: `3 * 2^(1/6)`. -/
noncomputable def c_FCC_site : ℝ :=
  3 * (2 : ℝ) ^ ((1 : ℝ) / 6)

/-- Put-in UV lattice Newton constant `G_lat = 1 / (4 * c_FCC_Z3 * log 2)` needed to match
`1` bit per `FCC` boundary link to `A / (4 * G_lat)`. -/
noncomputable def G_lat_FCC : ℝ :=
  1 / (4 * c_FCC_Z3 * Real.log 2)

private lemma c_FCC_identities :
    c_FCC_Z3 = 3 / Real.sqrt 2 ∧
    c_FCC_Z3 ^ 2 = 9 / 2 ∧
    c_FCC_nn ^ 2 = 18 ∧
    c_FCC_site ^ 6 = 1458 ∧
    2 < c_FCC_Z3 ∧
    3 < c_FCC_site ∧
    c_FCC_Z3 ≠ 1 / 4 ∧
    c_FCC_nn ≠ 1 / 4 ∧
    c_FCC_site ≠ 1 / 4 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hcZ3_eq : c_FCC_Z3 = 3 / Real.sqrt 2 := by
    unfold c_FCC_Z3
    rw [eq_div_iff hs2_pos.ne']
    linear_combination (3 / 2 : ℝ) * hs2
  have hcZ3_sq : c_FCC_Z3 ^ 2 = 9 / 2 := by
    rw [hcZ3_eq, div_pow, hs2]
    norm_num
  have hcnn_sq : c_FCC_nn ^ 2 = 18 := by
    unfold c_FCC_nn
    rw [mul_pow, hs2]
    norm_num
  have hcsite_pow : c_FCC_site ^ 6 = 1458 := by
    unfold c_FCC_site
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 6)) 6,
      ← Real.rpow_mul (by norm_num),
      show ((1 : ℝ) / 6) * ((6 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    norm_num
  have hcZ3_pos : 0 < c_FCC_Z3 := by
    unfold c_FCC_Z3
    positivity
  have hcZ3_gt2 : 2 < c_FCC_Z3 := by
    nlinarith [hcZ3_pos, hcZ3_sq]
  have h2_rpow_gt1 : 1 < (2 : ℝ) ^ ((1 : ℝ) / 6) :=
    Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 6)
  have hcsite_gt3 : 3 < c_FCC_site := by
    unfold c_FCC_site
    linarith
  have hcZ3_ne : c_FCC_Z3 ≠ 1 / 4 := by linarith
  have hcnn_ne : c_FCC_nn ≠ 1 / 4 := by
    intro h
    rw [h] at hcnn_sq
    norm_num at hcnn_sq
  have hcsite_ne : c_FCC_site ≠ 1 / 4 := by linarith
  exact ⟨hcZ3_eq, hcZ3_sq, hcnn_sq, hcsite_pow, hcZ3_gt2, hcsite_gt3, hcZ3_ne, hcnn_ne, hcsite_ne⟩

/-- **Section Theorem 3 (`AreaOverFour_Uniqueness_And_FCCBoundaryObstruction`, `CRY-114`):**
1. **Thermodynamic Uniqueness (`S = A / (4 * G)`):** For `G > 0`, any function `S` continuous on
   `[0, +inf)` with `S 0 = 0` and Clausius derivative `HasDerivAt S (1 / tempHawking G M) M` for
   all `M > 0` equals `horizonAreaSchw G M / (4 * G)` for every `M >= 0`.
2. **Honest `FCC` Bond-Count Obstruction (Bridge B3):** In all natural lattice conventions
   (`c_FCC_Z3 = 3 / sqrt 2`, `c_FCC_nn = 3 * sqrt 2`, `c_FCC_site = 3 * 2^(1/6)`), the spherical
   link-to-area ratio differs strictly from `1 / 4`; matching `1` bit per `FCC` link to
   `A / (4 * G_lat)` uniquely selects the put-in UV renormalization `G_lat_FCC = sqrt 2 / (12 * log 2)`. -/
theorem AreaOverFour_Uniqueness_And_FCCBoundaryObstruction :
    (∀ G : ℝ, 0 < G →
      ∀ S : ℝ → ℝ,
        ContinuousOn S (Set.Ici 0) →
        S 0 = 0 →
        (∀ M : ℝ, 0 < M → HasDerivAt S (1 / tempHawking G M) M) →
        ∀ M : ℝ, 0 ≤ M → S M = horizonAreaSchw G M / (4 * G)) ∧
    (c_FCC_Z3 = 3 / Real.sqrt 2 ∧
      c_FCC_Z3 ^ 2 = 9 / 2 ∧
      c_FCC_nn ^ 2 = 18 ∧
      c_FCC_site ^ 6 = 1458 ∧
      2 < c_FCC_Z3 ∧
      3 < c_FCC_site ∧
      c_FCC_Z3 ≠ 1 / 4 ∧
      c_FCC_nn ≠ 1 / 4 ∧
      c_FCC_site ≠ 1 / 4 ∧
      0 < G_lat_FCC ∧
      G_lat_FCC = Real.sqrt 2 / (12 * Real.log 2) ∧
      ∀ G_lat : ℝ, c_FCC_Z3 * Real.log 2 = 1 / (4 * G_lat) ↔ G_lat = G_lat_FCC) := by
  refine ⟨?_, ?_⟩
  · intro G hG S hS_cont hS_zero hS_deriv M hM_nn
    rcases hM_nn.eq_or_lt with rfl | hM_pos
    · rw [hS_zero]
      simp only [horizonAreaSchw]
      ring
    · let D : ℝ → ℝ := fun m => S m - entropyBH G m
      have hD_zero : D 0 = 0 := by
        dsimp only [D]
        rw [hS_zero, entropyBH_eq_four_pi_G_M_sq hG.ne' 0]
        ring
      have hent_cont : ContinuousOn (entropyBH G) (Set.Icc 0 M) := by
        have hfun : entropyBH G = fun m => (4 * Real.pi * G) * m ^ 2 := by
          ext m
          exact entropyBH_eq_four_pi_G_M_sq hG.ne' m
        rw [hfun]
        exact (continuous_const.mul (continuous_pow 2)).continuousOn
      have hD_cont : ContinuousOn D (Set.Icc 0 M) :=
        (hS_cont.mono fun _ hx => hx.1).sub hent_cont
      have hD_deriv : ∀ m ∈ Set.Ioo 0 M, HasDerivAt D 0 m := by
        intro m hm
        have hm_pos : 0 < m := hm.1
        obtain ⟨_, hT2, _⟩ := tempHawking_basic hG hm_pos
        have hent_deriv : HasDerivAt (entropyBH G) (1 / tempHawking G m) m := by
          refine (entropyBH_hasDerivAt hG.ne' m).congr_deriv ?_
          rw [hT2]
          field_simp [hG.ne', hm_pos.ne', Real.pi_ne_zero]
        exact ((hS_deriv m hm_pos).fun_sub hent_deriv).congr_deriv (sub_self _)
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope D (fun _ => 0) hM_pos hD_cont hD_deriv
      have hDM0 : D M - D 0 = 0 :=
        (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hM_pos.ne')
      have hDM : D M = 0 := by linarith [hD_zero, hDM0]
      dsimp only [D] at hDM
      exact sub_eq_zero.mp hDM
  · obtain ⟨hcZ3_eq, hcZ3_sq, hcnn_sq, hcsite_pow, hcZ3_gt2, hcsite_gt3,
      hcZ3_ne, hcnn_ne, hcsite_ne⟩ := c_FCC_identities
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hcZ3_pos : 0 < c_FCC_Z3 := by linarith
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hGlat_pos : 0 < G_lat_FCC := by
      unfold G_lat_FCC
      positivity
    have hGlat_eq : G_lat_FCC = Real.sqrt 2 / (12 * Real.log 2) := by
      unfold G_lat_FCC
      rw [hcZ3_eq]
      field_simp [hlog2.ne', hs2_pos.ne']
      ring
    refine ⟨hcZ3_eq, hcZ3_sq, hcnn_sq, hcsite_pow, hcZ3_gt2, hcsite_gt3,
      hcZ3_ne, hcnn_ne, hcsite_ne, hGlat_pos, hGlat_eq, fun G_lat => ?_⟩
    have hprod_pos : 0 < c_FCC_Z3 * Real.log 2 := mul_pos hcZ3_pos hlog2
    have h4prod_ne : 4 * c_FCC_Z3 * Real.log 2 ≠ 0 := by positivity
    constructor
    · intro heq
      by_cases hG0 : G_lat = 0
      · rw [hG0, mul_zero, div_zero] at heq
        exact absurd heq hprod_pos.ne'
      · have hmul : 4 * G_lat * (c_FCC_Z3 * Real.log 2) = 1 := by
          calc 4 * G_lat * (c_FCC_Z3 * Real.log 2)
              = 4 * G_lat * (1 / (4 * G_lat)) := by rw [heq]
            _ = 1 := by field_simp [hG0]
        unfold G_lat_FCC
        field_simp [h4prod_ne]
        linarith
    · intro hGeq
      rw [hGeq]
      unfold G_lat_FCC
      field_simp [h4prod_ne, hcZ3_pos.ne', hlog2.ne']


/-! ## §4. Bekenstein Bound, Adiabatic Lowering, and Schwarzschild Saturation (`CRY-182`) -/

/-- Bekenstein entropy bound `S_Bekenstein(E, R) = 2 * pi * E * R` (`hbar = c = k_B = 1`). -/
noncomputable def bekensteinBound (E R : ℝ) : ℝ :=
  2 * Real.pi * E * R

/-- **Section Theorem 4 (`BekensteinBound_AdiabaticLowering_And_SchwarzschildSaturation`, `CRY-182`):**
1. **Bekenstein-Geroch Adiabatic Lowering Identity:** Lowering a box of energy `E` and proper
   radius `R` to near-horizon Rindler height `rho = R` (`N_Rindler = surfaceGravitySchw G M * R`)
   adds mass `dM_lower = surfaceGravitySchw G M * R * E`, producing horizon entropy increase
   `dM_lower / tempHawking G M = bekensteinBound E R` with `kappa` (and `G`, `M`) cancelling
   identically; hence the Generalized Second Law `0 <= dM_lower / T_H - S_box` is logically
   equivalent to `S_box <= bekensteinBound E R = 2 * pi * E * R`.
2. **Exact Schwarzschild Saturation:** For `E = M` inside `R = horizonAreal G M = 2 * G * M`,
   `entropyBH G M = bekensteinBound M (horizonAreal G M)`.
3. **Strict Interior Bound for Non-Collapsed Bodies:** For `0 < G, 0 < E, 0 < R`,
   `bekensteinBound E R <= (4 * pi * R^2) / (4 * G) <-> 2 * G * E <= R`, and every strictly
   non-collapsed body `R > 2 * G * E` satisfies `bekensteinBound E R < (4 * pi * R^2) / (4 * G)`. -/
theorem BekensteinBound_AdiabaticLowering_And_SchwarzschildSaturation :
    (∀ G M E R S_box : ℝ, 0 < G → 0 < M →
      let dM_lower := surfaceGravitySchw G M * R * E
      dM_lower / tempHawking G M = bekensteinBound E R ∧
      (0 ≤ dM_lower / tempHawking G M - S_box ↔ S_box ≤ bekensteinBound E R) ∧
      (0 < dM_lower / tempHawking G M - S_box ↔ S_box < bekensteinBound E R) ∧
      (dM_lower / tempHawking G M - S_box = 0 ↔ S_box = bekensteinBound E R)) ∧
    (∀ G M : ℝ, 0 < G → 0 < M →
      entropyBH G M = bekensteinBound M (horizonAreal G M) ∧
      horizonAreaSchw G M / (4 * G) = bekensteinBound M (horizonAreal G M)) ∧
    (∀ G E R : ℝ, 0 < G → 0 < E → 0 < R →
      (bekensteinBound E R ≤ (4 * Real.pi * R ^ 2) / (4 * G) ↔ 2 * G * E ≤ R) ∧
      (bekensteinBound E R = (4 * Real.pi * R ^ 2) / (4 * G) ↔ R = 2 * G * E) ∧
      (2 * G * E < R →
        0 < bekensteinBound E R ∧ bekensteinBound E R < (4 * Real.pi * R ^ 2) / (4 * G))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G M E R S_box hG hM dM_lower
    have hk_ne : surfaceGravitySchw G M ≠ 0 := by
      simp only [surfaceGravitySchw]
      positivity
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hcancel : dM_lower / tempHawking G M = bekensteinBound E R := by
      dsimp only [dM_lower]
      unfold tempHawking UnruhEffect.tempUnruh bekensteinBound
      field_simp [hk_ne, hpi_ne]
    rw [hcancel]
    exact ⟨rfl, sub_nonneg, sub_pos, sub_eq_zero.trans eq_comm⟩
  · intro G M hG hM
    have hsat : entropyBH G M = bekensteinBound M (horizonAreal G M) := by
      rw [entropyBH_eq_four_pi_G_M_sq hG.ne' M]
      simp only [bekensteinBound, horizonAreal]
      ring
    exact ⟨hsat, hsat⟩
  · intro G E R hG hE hR
    have hfac_pos : 0 < Real.pi * R / G := by positivity
    have hdiff : (4 * Real.pi * R ^ 2) / (4 * G) - bekensteinBound E R =
        (Real.pi * R / G) * (R - 2 * G * E) := by
      unfold bekensteinBound
      field_simp [hG.ne']
    have hle_iff : bekensteinBound E R ≤ (4 * Real.pi * R ^ 2) / (4 * G) ↔ 2 * G * E ≤ R := by
      constructor
      · intro h
        have hnn : 0 ≤ (Real.pi * R / G) * (R - 2 * G * E) := by linarith
        nlinarith
      · intro h
        have hnn : 0 ≤ (Real.pi * R / G) * (R - 2 * G * E) :=
          mul_nonneg hfac_pos.le (sub_nonneg.mpr h)
        linarith
    have heq_iff : bekensteinBound E R = (4 * Real.pi * R ^ 2) / (4 * G) ↔ R = 2 * G * E := by
      constructor
      · intro h
        have hz : (Real.pi * R / G) * (R - 2 * G * E) = 0 := by linarith
        have hr0 : R - 2 * G * E = 0 := (mul_eq_zero.mp hz).resolve_left hfac_pos.ne'
        linarith
      · intro h
        have hz : (Real.pi * R / G) * (R - 2 * G * E) = 0 := by rw [h, sub_self, mul_zero]
        linarith
    refine ⟨hle_iff, heq_iff, fun hlt => ?_⟩
    have hpos_bek : 0 < bekensteinBound E R := by
      unfold bekensteinBound
      positivity
    have hpos_diff : 0 < (Real.pi * R / G) * (R - 2 * G * E) :=
      mul_pos hfac_pos (sub_pos.mpr hlt)
    exact ⟨hpos_bek, by linarith⟩


/-! ## §5. Combined Clean-Crystal Headline Theorem (`CRY-082`, `CRY-112`, `CRY-114`, `CRY-182`) -/

/-- **Combined Headline Theorem (`HorizonThermodynamics_RindlerHawking_FirstLaw_AreaOverFour_And_BekensteinBound`, `CRY-082`, `CRY-112`, `CRY-114`, `CRY-182`):**
Unifies:
1. Exact near-horizon Rindler limit `lapseIso / rhoIso -> surfaceGravitySchw`, Tolman-Unruh
   redshift limit `lapseIso * tempUnruh aLocIso -> tempHawking = 1 / (8 * pi * G * M)`,
   `T_Schw_Tolman` invariance, Euclidean conical regularity `beta_E = 8 * pi * G * M`,
   `PlancksLaw.nBose` occupation, negative heat capacity, and cubic-mass evaporation scaling
   `M_evap M_0 C t = (M_0^3 - 3 * C * t)^(1/3)` (`dM/dt = -C / M^2`, lifetime `M_0^3 / (3 * C)`)
   for an arbitrary put-in positive rate constant `C > 0` (not derived here from
   `(1/4) A_H uRad(T_H)` or greybody factors);
2. Exact Smarr relations, geometric & thermodynamic First Law (`HasDerivAt`), and the equal-mass
   merger saturation identity `(2 * M - sqrt 2 * M) / (2 * M) = 1 - 1 / sqrt 2` (see
   `FirstLaw_Smarr_And_AreaTheorem` for the general binary-merger area equivalence
   `A_f >= A_1 + A_2 <-> M_f^2 >= M_1^2 + M_2^2` and upper bound
   `(2 * M - M_f) / (2 * M) <= 1 - 1 / sqrt 2`);
3. Thermodynamic uniqueness `S = horizonAreaSchw / (4 * G)` from continuity, `S 0 = 0`, and
   `dS/dM = 1 / tempHawking`, together with the honest `FCC` boundary-bond obstruction
   (`c_FCC_Z3 = 3 / sqrt 2 != 1 / 4`, `c_FCC_nn != 1 / 4`, `c_FCC_site != 1 / 4`) and
   UV lattice Newton-constant renormalization `G_lat_FCC`;
4. Bekenstein-Geroch adiabatic lowering identity (`dM_lower / tempHawking = 2 * pi * E * R`),
   exact Schwarzschild saturation, and strict holographic area bound for non-collapsed bodies. -/
theorem HorizonThermodynamics_RindlerHawking_FirstLaw_AreaOverFour_And_BekensteinBound :
    (∀ G M : ℝ, 0 < G → 0 < M →
      rhoIso G M (horizonIso G M) = 0 ∧
      (∀ r : ℝ, horizonIso G M < r → 0 < rhoIso G M r) ∧
      Tendsto (fun r => lapseIso G M r / rhoIso G M r)
        (𝓝[>] (horizonIso G M)) (𝓝 (surfaceGravitySchw G M)) ∧
      Tendsto (fun r => lapseIso G M r * UnruhEffect.tempUnruh (aLocIso G M r))
        (𝓝[>] (horizonIso G M)) (𝓝 (tempHawking G M)) ∧
      tempHawking G M = 1 / (8 * Real.pi * G * M) ∧
      betaHawking G M = 8 * Real.pi * G * M ∧
      (∀ r : ℝ, horizonIso G M < r →
        MaxwellsDemonAndTolman.T_Schw_Tolman (tempHawking G M) (horizonAreal G M)
          (arealRadiusIso G M r) * lapseIso G M r = tempHawking G M) ∧
      (∀ rho beta_E : ℝ, 0 < rho →
        (beta_E * (surfaceGravitySchw G M * rho) = 2 * Real.pi * rho ↔
          beta_E = betaHawking G M)) ∧
      (∀ omega : ℝ, 0 < omega →
        Real.exp (-betaHawking G M * omega) =
          PlancksLaw.nBose (betaHawking G M) omega /
            (1 + PlancksLaw.nBose (betaHawking G M) omega)) ∧
      HasDerivAt (fun m => tempHawking G m) (-1 / (8 * Real.pi * G * M ^ 2)) M) ∧
    (∀ M₀ C t : ℝ, 0 < M₀ → 0 < C → t < M₀ ^ 3 / (3 * C) →
      HasDerivAt (M_evap M₀ C) (-C / M_evap M₀ C t ^ 2) t ∧
      M_evap M₀ C (M₀ ^ 3 / (3 * C)) = 0) ∧
    (∀ G M : ℝ, 0 < G → 0 < M →
      M = (surfaceGravitySchw G M * horizonAreaSchw G M) / (4 * Real.pi * G) ∧
      M = 2 * tempHawking G M * entropyBH G M ∧
      HasDerivAt (fun m => horizonAreaSchw G m) (8 * Real.pi * G / surfaceGravitySchw G M) M ∧
      HasDerivAt (fun m => entropyBH G m) (1 / tempHawking G M) M ∧
      (2 * M - Real.sqrt 2 * M) / (2 * M) = 1 - 1 / Real.sqrt 2) ∧
    ((∀ G : ℝ, 0 < G →
        ∀ S : ℝ → ℝ,
          ContinuousOn S (Set.Ici 0) →
          S 0 = 0 →
          (∀ M : ℝ, 0 < M → HasDerivAt S (1 / tempHawking G M) M) →
          ∀ M : ℝ, 0 ≤ M → S M = horizonAreaSchw G M / (4 * G)) ∧
      (c_FCC_Z3 = 3 / Real.sqrt 2 ∧
        2 < c_FCC_Z3 ∧
        c_FCC_Z3 ≠ 1 / 4 ∧
        c_FCC_nn ≠ 1 / 4 ∧
        c_FCC_site ≠ 1 / 4 ∧
        ∀ G_lat : ℝ, c_FCC_Z3 * Real.log 2 = 1 / (4 * G_lat) ↔ G_lat = G_lat_FCC)) ∧
    ((∀ G M E R S_box : ℝ, 0 < G → 0 < M →
        let dM_lower := surfaceGravitySchw G M * R * E
        dM_lower / tempHawking G M = bekensteinBound E R ∧
        (0 ≤ dM_lower / tempHawking G M - S_box ↔ S_box ≤ bekensteinBound E R)) ∧
      (∀ G M : ℝ, 0 < G → 0 < M →
        entropyBH G M = bekensteinBound M (horizonAreal G M)) ∧
      (∀ G E R : ℝ, 0 < G → 0 < E → 2 * G * E < R →
        bekensteinBound E R < (4 * Real.pi * R ^ 2) / (4 * G))) := by
  obtain ⟨h1_rho, h1_temp, h1_eucl, h1_evap⟩ :=
    RindlerLimit_UnruhTolman_ConicalRegularity_And_HawkingTemperature
  obtain ⟨h2_law, _, h2_merg⟩ := FirstLaw_Smarr_And_AreaTheorem
  obtain ⟨h3_uniq, hcZ3, _, _, _, hcZ3gt2, _, hcZ3ne, hcnnNe, hcsiteNe, _, _, hGlatIff⟩ :=
    AreaOverFour_Uniqueness_And_FCCBoundaryObstruction
  obtain ⟨h4_bek, h4_sat, h4_int⟩ :=
    BekensteinBound_AdiabaticLowering_And_SchwarzschildSaturation
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G M hG hM
    obtain ⟨hrho0, _, _, _, hrhoPos, hRind⟩ := h1_rho G M hG hM
    obtain ⟨_, hT_eq, _, hb_eq, _, _, _, _, hTolLim, hTolMap, _⟩ := h1_temp G M hG hM
    obtain ⟨hCon, hOcc, hdT, _⟩ := h1_eucl G M hG hM
    refine ⟨hrho0, hrhoPos, hRind, hTolLim, hT_eq, hb_eq, fun r hr => ?_, hCon,
      fun omega homega => ?_, hdT⟩
    · obtain ⟨_, _, _, hTol, _⟩ := hTolMap r hr
      exact hTol
    · obtain ⟨_, _, hExp, _⟩ := hOcc omega homega
      exact hExp
  · intro M₀ C t hM₀ hC ht
    obtain ⟨_, _, hevD, _, hev0⟩ := h1_evap M₀ C t hM₀ hC ht
    exact ⟨hevD, hev0⟩
  · intro G M hG hM
    obtain ⟨_, _, hSmG, hSmT, hdA, _, hdS, _⟩ := h2_law G M hG hM
    obtain ⟨_, hFrac, _⟩ := h2_merg G M hG hM
    exact ⟨hSmG, hSmT, hdA, hdS, hFrac⟩
  · exact ⟨h3_uniq, hcZ3, hcZ3gt2, hcZ3ne, hcnnNe, hcsiteNe, hGlatIff⟩
  · refine ⟨?_, fun G M hG hM => (h4_sat G M hG hM).1, ?_⟩
    · intro G M E R S_box hG hM dM_lower
      obtain ⟨hcan, hgsl, _⟩ := h4_bek G M E R S_box hG hM
      exact ⟨hcan, hgsl⟩
    · intro G E R hG hE hlt
      have hR : 0 < R := lt_trans (by positivity) hlt
      obtain ⟨_, _, hstrict⟩ := h4_int G E R hG hE hR
      exact (hstrict hlt).2

#print axioms RindlerLimit_UnruhTolman_ConicalRegularity_And_HawkingTemperature
#print axioms FirstLaw_Smarr_And_AreaTheorem
#print axioms AreaOverFour_Uniqueness_And_FCCBoundaryObstruction
#print axioms BekensteinBound_AdiabaticLowering_And_SchwarzschildSaturation

end Reached.HorizonThermodynamics

#print axioms Reached.HorizonThermodynamics.HorizonThermodynamics_RindlerHawking_FirstLaw_AreaOverFour_And_BekensteinBound
