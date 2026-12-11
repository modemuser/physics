import Mathlib
import Physics.SpaceTime.Core
import Physics.Particles.StandardModelBase
import Physics.Particles.Copy1GaugeAlgebra
import Reached.DiscreteCosmology
import Reached.BigBangHeatDeathCMBAndArrowOfTime
import Reached.E10Symmetric126YukawaAndPetersonSupertrace
import Reached.Photon
import Reached.HiggsAndPhoton
import Physics.SpaceTime.E11E12ShiftAndDynamicalOrbifoldLeptogenesis
import Physics.Particles.ThreeGenerations
import Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP
import Reached.NonDegenerateDTFlavorNoGoAndUnitaryPageCurve
import Reached.Z5AnarchyDW45EscapeAndBlochHorizonNoGo
import Physics.Particles.WeinbergAngle
import Reached.Why3Plus1SpinStatisticsAndEverettLoopholes

/-!
# Dark Energy (`CRY-134`), Higgs Mechanism (`CRY-156`), Generations and Mixing (`CRY-157`), Quantum Darwinism & Wigner No-Go (`CRY-181`), and `E_8` EM Beta Screening

**Records:** CRY-134, CRY-156, CRY-157, CRY-506
**Shows:**
- **`DarkEnergy_FLRWAcceleration_UniqueVacuumEoS_DustLambdaTransition_And_UnimodularDecoupling_CRY134` (`CRY-134`):**
- Exact `4 x 4` FLRW acceleration equivalence (`0 < a'' <-> rho + 3 P < 0 <-> w < -1/3 <-> q < 0`, `q = (1 + 3 w) / 2`) wired to `DiscreteCosmology.einsteinTensorFLRW4`.
- Pointwise and open-interval unique vacuum equation-of-state theorem under covariant conservation: `rho(t) = const <-> w = -1` on `(t1, t2)`.
- Exact deceleration-to-acceleration transition on `BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda` at `t_acc = (2 / (3 H_dS)) * arsinh(1 / sqrt 2)` (`rho_m(t_acc) = 2 rho_Lambda`, `Omega_Lambda(t_acc) = 1/3`, `a''(t_acc) = 0`, `q(t_acc) = 0`, strict sign flip across `t_acc`), and unimodular trace-free Friedmann `G_tf =.
- **`Higgs_MexicanHatFull4x4Hessian_CovariantEWMasses_And_UniversalYukawaRatio_CRY156` (`CRY-156`):**
**Does not show:**
- **`CRY-134` (`open_class: "limit"`):** `CRY-356` (`Lambda * l_Pl^2`) leaves the sign and value of `Lambda_int` (and why `N_t >> 1`) unfixed; continuum FLRW is `shape, not a result`.
- **`CRY-156` (`open_class: "limit"`):** `CRY-353` (`v_EW / M_Pl, lambda_H`) leaves the dynamical EWSB trigger (`mu^2 > 0`), `n_H = 1`, `y_t != 0` running, and Yukawa couplings `y_f` open.
- **`CRY-157` (`open_class: "limit"`):** `CRY-346..351` (exact mass ratios and mixing angles/phases) and `CRY-358` (dynamical orbifold selection and dynamical `(2, 2)` `O(eps)` lift) remain open.
- **`CRY-181` (honestly `open`):** Decoherence, Born weights (`CRY-096`), and Quantum Darwinism are sealed, while linear calibrated unitarity forbids global single-click collapse (`det C != 0`), leaving single-click outcome actualization as an irreducible open fork.
**Rests on:** none (mathematics only)
-/

namespace Reached.DarkEnergyHiggsGenerationsAndQuantumDarwinism

open Matrix BigOperators Filter Topology
open scoped Kronecker
open Physics.E8.Storeys Physics.Billiard Physics.E8 Physics.Particles Physics.Tick Physics.Stack Physics.SpaceTime
open Physics.Particles Physics.SpaceTime Physics.Gravity

/-! ## §0 Local Case & Complex Conjugate Helpers -/

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

private lemma c_mul_conj_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

private lemma conj_mul_c_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

private lemma piFin_prod_sum_C_loc {α : Type} [Fintype α] :
    ∀ (N : ℕ) (g : Fin N → α → ℂ),
      ∑ ω : Fin N → α, ∏ t : Fin N, g t (ω t) =
        ∏ t : Fin N, ∑ a : α, g t a
  | 0, g => by simp
  | N + 1, g => by
      have hce : ∀ a (ω : Fin N → α),
          Fin.consEquiv (fun _ : Fin (N + 1) => α) (a, ω) = Fin.cons a ω :=
        fun _ _ => rfl
      rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => α)).sum_comp,
        Fintype.sum_prod_type]
      simp_rw [hce, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum]
      rw [piFin_prod_sum_C_loc N (fun t => g t.succ), ← Finset.sum_mul]


/-! ## §1 Dark Energy: FLRW Acceleration, Unique `w = -1`, Dust + `Λ` Transition, & Unimodular Decoupling (`CRY-134`) -/

/-- Dark-energy fraction `Omega_Lambda = rho_Lambda / (rho_m + rho_Lambda)` along flat dust + `Lambda` FLRW. -/
noncomputable def Omega_Lambda_dustLambda (G c H_dS t : ℝ) : ℝ :=
  BigBangHeatDeathCMBAndArrowOfTime.rho_Lambda G H_dS /
    (BigBangHeatDeathCMBAndArrowOfTime.rho_dustLambda G c H_dS t +
      BigBangHeatDeathCMBAndArrowOfTime.rho_Lambda G H_dS)

/-- Exact deceleration-to-acceleration transition time `t_acc = (2 / (3 H_dS)) * arsinh(1 / sqrt 2)`. -/
noncomputable def t_acc_dustLambda (H_dS : ℝ) : ℝ :=
  (2 / (3 * H_dS)) * Real.arsinh (1 / Real.sqrt 2)

private lemma hasDerivAt_rho_from_mul_a_cube (a a' rho : ℝ → ℝ) (w t : ℝ)
    (ha0 : a t ≠ 0) (ha : HasDerivAt a (a' t) t)
    (hprod : HasDerivAt (fun s => rho s * a s ^ 3) (-(w * rho t) * (3 * a t ^ 2 * a' t)) t) :
    HasDerivAt rho (-(3 * (a' t / a t) * (1 + w) * rho t)) t := by
  have ha_cont : ContinuousAt a t := ha.continuousAt
  have ha_nhds : ∀ᶠ s in 𝓝 t, a s ≠ 0 := ha_cont.eventually_ne ha0
  have hcongr : (fun s => (rho s * a s ^ 3) / a s ^ 3) =ᶠ[𝓝 t] rho :=
    ha_nhds.mono fun s hs => by
      have hs3 : a s ^ 3 ≠ 0 := pow_ne_zero 3 hs
      field_simp [hs3]
  have ha3 : HasDerivAt (fun s => a s ^ 3) (3 * a t ^ 2 * a' t) t := by
    refine (ha.fun_pow 3).congr_deriv ?_
    ring
  have ha3_ne : a t ^ 3 ≠ 0 := pow_ne_zero 3 ha0
  have hdiv := hprod.fun_div ha3 ha3_ne
  refine (hdiv.congr_of_eventuallyEq hcongr.symm).congr_deriv ?_
  field_simp [ha0]
  ring

private lemma flrw_acceleration_and_unique_vacuum_w_eq_neg_one :
    (∀ (G a a' a'' rho P : ℝ),
      0 < G → 0 < a →
      Matrix.of (DiscreteCosmology.einsteinTensorFLRW4 (DiscreteCosmology.gFLRW4 a)
        (Matrix.of (DiscreteCosmology.ricciTensorFLRW4
          (DiscreteCosmology.gammaFLRW4 a a') (DiscreteCosmology.dgammaFLRW4 a a' a'')))
        (DiscreteCosmology.ricciScalarFLRW4 (DiscreteCosmology.gFLRW4Inv a)
          (Matrix.of (DiscreteCosmology.ricciTensorFLRW4
            (DiscreteCosmology.gammaFLRW4 a a') (DiscreteCosmology.dgammaFLRW4 a a' a''))))) =
        (8 * Real.pi * G) • DiscreteCosmology.T_FLRW4 a rho P →
      ((0 < a'' ↔ rho + 3 * P < 0) ∧
       (∀ w : ℝ, P = w * rho → 0 < rho → (0 < a'' ↔ w < -(1 / 3 : ℝ))) ∧
       (a' ≠ 0 → (DiscreteCosmology.decelParam a a' a'' < 0 ↔ 0 < a'') ∧
         (∀ w : ℝ, P = w * rho → 0 < rho →
           DiscreteCosmology.decelParam a a' a'' = (1 + 3 * w) / 2)))) ∧
    (∀ (a a' rho rho' P : ℝ → ℝ) (t : ℝ),
      a t ≠ 0 → HasDerivAt a (a' t) t → HasDerivAt rho (rho' t) t →
      HasDerivAt (fun s => rho s * a s ^ 3) (-P t * (3 * a t ^ 2 * a' t)) t →
      rho' t = -3 * (a' t / a t) * (rho t + P t)) ∧
    (∀ (a a' rho rho' : ℝ → ℝ) (w t : ℝ),
      a t ≠ 0 → a' t ≠ 0 → rho t ≠ 0 →
      HasDerivAt a (a' t) t → HasDerivAt rho (rho' t) t →
      HasDerivAt (fun s => rho s * a s ^ 3) (-(w * rho t) * (3 * a t ^ 2 * a' t)) t →
      (rho' t = 0 ↔ w = -1)) ∧
    (∀ (a a' rho : ℝ → ℝ) (w t1 t2 : ℝ),
      t1 < t2 →
      (∀ t ∈ Set.Ioo t1 t2, a t ≠ 0 ∧ a' t ≠ 0 ∧ rho t ≠ 0 ∧
        HasDerivAt a (a' t) t ∧
        HasDerivAt (fun s => rho s * a s ^ 3) (-(w * rho t) * (3 * a t ^ 2 * a' t)) t) →
      ((∃ c0 : ℝ, ∀ t ∈ Set.Ioo t1 t2, rho t = c0) ↔ w = -1)) := by
  have h1 : ∀ (G a a' a'' rho P : ℝ),
      0 < G → 0 < a →
      Matrix.of (DiscreteCosmology.einsteinTensorFLRW4 (DiscreteCosmology.gFLRW4 a)
        (Matrix.of (DiscreteCosmology.ricciTensorFLRW4
          (DiscreteCosmology.gammaFLRW4 a a') (DiscreteCosmology.dgammaFLRW4 a a' a'')))
        (DiscreteCosmology.ricciScalarFLRW4 (DiscreteCosmology.gFLRW4Inv a)
          (Matrix.of (DiscreteCosmology.ricciTensorFLRW4
            (DiscreteCosmology.gammaFLRW4 a a') (DiscreteCosmology.dgammaFLRW4 a a' a''))))) =
        (8 * Real.pi * G) • DiscreteCosmology.T_FLRW4 a rho P →
      ((0 < a'' ↔ rho + 3 * P < 0) ∧
       (∀ w : ℝ, P = w * rho → 0 < rho → (0 < a'' ↔ w < -(1 / 3 : ℝ))) ∧
       (a' ≠ 0 → (DiscreteCosmology.decelParam a a' a'' < 0 ↔ 0 < a'') ∧
         (∀ w : ℝ, P = w * rho → 0 < rho →
           DiscreteCosmology.decelParam a a' a'' = (1 + 3 * w) / 2))) := by
    intro G a a' a'' rho P hG ha hE
    obtain ⟨hF1, hF2⟩ :=
      (DiscreteCosmology.Friedmann_FCC12ZeroFlux_FLRWEinsteinTensor_And_ExactSolutions.2.2.1
        G a a' a'' rho P ha.ne').mp hE
    have h4pi : 0 < 4 * Real.pi * G / 3 := by positivity
    have hacc : 0 < a'' ↔ rho + 3 * P < 0 := by
      have ha_div : 0 < a'' ↔ 0 < a'' / a := ⟨fun h => div_pos h ha, fun h => by
        calc a'' = (a'' / a) * a := by field_simp [ha.ne']
          _ > 0 := mul_pos h ha⟩
      rw [ha_div, hF2]
      constructor
      · intro h
        have hmul : (4 * Real.pi * G / 3) * (rho + 3 * P) < 0 := by linarith
        by_contra hge
        have hle : 0 ≤ rho + 3 * P := not_lt.mp hge
        linarith [mul_nonneg h4pi.le hle]
      · intro h
        have hmul : (4 * Real.pi * G / 3) * (rho + 3 * P) < 0 := mul_neg_of_pos_of_neg h4pi h
        linarith
    have hw_acc : ∀ w : ℝ, P = w * rho → 0 < rho → (0 < a'' ↔ w < -(1 / 3 : ℝ)) := by
      intro w hP hrho
      rw [hacc, hP]
      have hfac : rho + 3 * (w * rho) = rho * (1 + 3 * w) := by ring
      rw [hfac]
      constructor
      · intro hmul
        by_contra hge
        have hle : 0 ≤ 1 + 3 * w := by linarith
        linarith [mul_nonneg hrho.le hle]
      · intro hlt
        have hneg : 1 + 3 * w < 0 := by linarith
        exact mul_neg_of_pos_of_neg hrho hneg
    refine ⟨hacc, hw_acc, fun ha' => ?_⟩
    have ha'2 : 0 < a' ^ 2 := sq_pos_of_ne_zero ha'
    refine ⟨?_, ?_⟩
    · unfold DiscreteCosmology.decelParam
      rw [div_neg_iff]
      constructor
      · intro h
        rcases h with ⟨_, hden⟩ | ⟨hnum, _⟩
        · linarith
        · have hpos : 0 < a * a'' := by linarith
          exact (mul_pos_iff_of_pos_left ha).mp hpos
      · intro ha''
        right
        exact ⟨by nlinarith, ha'2⟩
    · intro w hP hrho
      exact DiscreteCosmology.HubblesLaw_FCC12Comoving_CopernicanInvariance_And_Deceleration.2.2.2.2.2.1
        G a a' a'' rho w ha ha' hG hF1 (by rw [hP] at hF2; exact hF2)
  have h2 : ∀ (a a' rho rho' P : ℝ → ℝ) (t : ℝ),
      a t ≠ 0 → HasDerivAt a (a' t) t → HasDerivAt rho (rho' t) t →
      HasDerivAt (fun s => rho s * a s ^ 3) (-P t * (3 * a t ^ 2 * a' t)) t →
      rho' t = -3 * (a' t / a t) * (rho t + P t) := by
    intro a a' rho rho' P t ha0 ha hrho hcont
    have hprod : HasDerivAt (fun s => rho s * a s ^ 3)
        (rho' t * a t ^ 3 + rho t * (3 * a t ^ 2 * a' t)) t := by
      refine (hrho.fun_mul (ha.fun_pow 3)).congr_deriv ?_
      ring
    have huniq := hprod.unique hcont
    have hm : a t ^ 3 * (rho' t + 3 * (a' t / a t) * (rho t + P t)) = 0 := by
      calc a t ^ 3 * (rho' t + 3 * (a' t / a t) * (rho t + P t))
          = rho' t * a t ^ 3 + rho t * (3 * a t ^ 2 * a' t) -
              (-P t * (3 * a t ^ 2 * a' t)) := by
            field_simp [ha0]; ring
        _ = 0 := sub_eq_zero.mpr huniq
    have hz := (mul_eq_zero.mp hm).resolve_left (pow_ne_zero 3 ha0)
    linarith
  have h3 : ∀ (a a' rho rho' : ℝ → ℝ) (w t : ℝ),
      a t ≠ 0 → a' t ≠ 0 → rho t ≠ 0 →
      HasDerivAt a (a' t) t → HasDerivAt rho (rho' t) t →
      HasDerivAt (fun s => rho s * a s ^ 3) (-(w * rho t) * (3 * a t ^ 2 * a' t)) t →
      (rho' t = 0 ↔ w = -1) := by
    intro a a' rho rho' w t ha0 ha'0 hrho0 ha hrho hcont
    have hpt := h2 a a' rho rho' (fun s => w * rho s) t ha0 ha hrho hcont
    rw [hpt]
    have hfac : -3 * (a' t / a t) * (rho t + w * rho t) =
        (-3 * a' t * rho t / a t) * (1 + w) := by
      field_simp [ha0]
    rw [hfac, mul_eq_zero]
    have hpre_ne : -3 * a' t * rho t / a t ≠ 0 := by
      apply div_ne_zero _ ha0
      exact mul_ne_zero (mul_ne_zero (by norm_num) ha'0) hrho0
    constructor
    · intro h
      have h1w := h.resolve_left hpre_ne
      linarith
    · intro hw
      right; linarith
  have h4 : ∀ (a a' rho : ℝ → ℝ) (w t1 t2 : ℝ),
      t1 < t2 →
      (∀ t ∈ Set.Ioo t1 t2, a t ≠ 0 ∧ a' t ≠ 0 ∧ rho t ≠ 0 ∧
        HasDerivAt a (a' t) t ∧
        HasDerivAt (fun s => rho s * a s ^ 3) (-(w * rho t) * (3 * a t ^ 2 * a' t)) t) →
      ((∃ c0 : ℝ, ∀ t ∈ Set.Ioo t1 t2, rho t = c0) ↔ w = -1) := by
    intro a a' rho w t1 t2 ht12 hint
    have hderiv_pt : ∀ t ∈ Set.Ioo t1 t2,
        HasDerivAt rho (-(3 * (a' t / a t) * (1 + w) * rho t)) t := by
      intro t ht
      obtain ⟨ha0, _, _, ha, hprod⟩ := hint t ht
      exact hasDerivAt_rho_from_mul_a_cube a a' rho w t ha0 ha hprod
    constructor
    · rintro ⟨c0, hc0⟩
      set t0 : ℝ := (t1 + t2) / 2
      have ht0_mem : t0 ∈ Set.Ioo t1 t2 := by
        dsimp only [t0]
        exact ⟨by linarith, by linarith⟩
      have hmem_nhds : Set.Ioo t1 t2 ∈ 𝓝 t0 := Ioo_mem_nhds ht0_mem.1 ht0_mem.2
      have hev : rho =ᶠ[𝓝 t0] fun _ => c0 := Filter.eventually_of_mem hmem_nhds hc0
      have hd0 : HasDerivAt rho 0 t0 := (hasDerivAt_const t0 c0).congr_of_eventuallyEq hev
      obtain ⟨ha0, ha'0, hrho0, ha, hprod⟩ := hint t0 ht0_mem
      have hdw := hderiv_pt t0 ht0_mem
      have heq0 : -(3 * (a' t0 / a t0) * (1 + w) * rho t0) = 0 := hdw.unique hd0
      exact (h3 a a' rho (fun _ => 0) w t0 ha0 ha'0 hrho0 ha hd0 hprod).mp rfl
    · intro hw
      have hzero : ∀ t ∈ Set.Ioo t1 t2, HasDerivAt rho 0 t := by
        intro t ht
        have hdt := hderiv_pt t ht
        rw [hw] at hdt
        simpa using hdt
      have hseg : ∀ p q : ℝ, p ∈ Set.Ioo t1 t2 → q ∈ Set.Ioo t1 t2 → p < q → rho p = rho q := by
        intro p q hp hq hpq
        have hcont : ContinuousOn rho (Set.Icc p q) := by
          intro x hx
          exact (hzero x ⟨lt_of_lt_of_le hp.1 hx.1, lt_of_le_of_lt hx.2 hq.2⟩).continuousAt.continuousWithinAt
        obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope rho (fun _ => 0) hpq hcont
          fun x hx => hzero x ⟨lt_of_lt_of_le hp.1 hx.1.le, lt_of_le_of_lt hx.2.le hq.2⟩
        have hdiff : rho q - rho p = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hpq.ne')
        linarith
      set t0 : ℝ := (t1 + t2) / 2
      have ht0_mem : t0 ∈ Set.Ioo t1 t2 := by
        dsimp only [t0]
        exact ⟨by linarith, by linarith⟩
      refine ⟨rho t0, fun t ht => ?_⟩
      rcases lt_trichotomy t t0 with hlt | rfl | hgt
      · exact hseg t t0 ht ht0_mem hlt
      · rfl
      · exact (hseg t0 t ht0_mem ht hgt).symm
  exact ⟨h1, h2, h3, h4⟩

private lemma dustLambda_ca3_and_pos {c H_dS t : ℝ} (hc : 0 < c) (hH : 0 < H_dS) (ht : 0 < t) :
    let x := (3 / 2 : ℝ) * H_dS * t
    0 < BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda c H_dS t ∧
    0 < BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda' c H_dS t ∧
    (c / BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda c H_dS t) ^ 3 = (Real.sinh x ^ 2)⁻¹ := by
  set x : ℝ := (3 / 2 : ℝ) * H_dS * t
  have hx_pos : 0 < x := by positivity
  have hs_pos : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx_pos
  have hc_pos : 0 < Real.cosh x := Real.cosh_pos x
  have ha_pos : 0 < BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda c H_dS t := by
    unfold BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda
    exact mul_pos hc (Real.rpow_pos_of_pos hs_pos _)
  have ha'_pos : 0 < BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda' c H_dS t := by
    unfold BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda'
    exact mul_pos (mul_pos (mul_pos hc hH) hc_pos) (Real.rpow_pos_of_pos hs_pos _)
  have hca3 : (c / BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda c H_dS t) ^ 3 =
      (Real.sinh x ^ 2)⁻¹ := by
    unfold BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda
    have hs23_ne : Real.sinh x ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hs_pos _).ne'
    have hpow3 : ((Real.sinh x ^ ((2 : ℝ) / 3))⁻¹) ^ (3 : ℕ) =
        (Real.sinh x ^ (-((2 : ℝ) / 3))) ^ (3 : ℝ) := by
      have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
      rw [Real.rpow_neg hs_pos.le, h3, Real.rpow_natCast]
    have hmul3 : Real.sinh x ^ (-((2 : ℝ) / 3) * 3) = (Real.sinh x ^ (2 : ℝ))⁻¹ := by
      have hm : -((2 : ℝ) / 3) * 3 = -(2 : ℝ) := by norm_num
      rw [hm, Real.rpow_neg hs_pos.le]
    have hpow2 : (Real.sinh x ^ (2 : ℝ))⁻¹ = (Real.sinh x ^ 2)⁻¹ := by
      have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
      rw [h2, Real.rpow_natCast]
    calc (c / (c * Real.sinh x ^ ((2 : ℝ) / 3))) ^ 3
        = ((Real.sinh x ^ ((2 : ℝ) / 3))⁻¹) ^ (3 : ℕ) := by field_simp [hc.ne', hs23_ne]
      _ = (Real.sinh x ^ (-((2 : ℝ) / 3))) ^ (3 : ℝ) := hpow3
      _ = Real.sinh x ^ (-((2 : ℝ) / 3) * 3) := (Real.rpow_mul hs_pos.le _ _).symm
      _ = (Real.sinh x ^ (2 : ℝ))⁻¹ := hmul3
      _ = (Real.sinh x ^ 2)⁻¹ := hpow2
  exact ⟨ha_pos, ha'_pos, hca3⟩

private lemma dustLambda_decel_to_accel_transition_and_unimodular_friedmann
    (c H_dS G : ℝ) (hc : 0 < c) (hH : 0 < H_dS) (hG : 0 < G) :
    let t_acc := t_acc_dustLambda H_dS
    0 < t_acc ∧
    Real.sinh ((3 / 2 : ℝ) * H_dS * t_acc) = 1 / Real.sqrt 2 ∧
    (c / BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda c H_dS t_acc) ^ 3 = 2 ∧
    BigBangHeatDeathCMBAndArrowOfTime.rho_dustLambda G c H_dS t_acc =
      2 * BigBangHeatDeathCMBAndArrowOfTime.rho_Lambda G H_dS ∧
    Omega_Lambda_dustLambda G c H_dS t_acc = 1 / 3 ∧
    BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda'' c H_dS t_acc = 0 ∧
    DiscreteCosmology.decelParam
      (BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda c H_dS t_acc)
      (BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda' c H_dS t_acc)
      (BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda'' c H_dS t_acc) = 0 ∧
    (∀ t : ℝ, 0 < t → t < t_acc →
      BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda'' c H_dS t < 0 ∧
      0 < DiscreteCosmology.decelParam
        (BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda c H_dS t)
        (BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda' c H_dS t)
        (BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda'' c H_dS t)) ∧
    (∀ t : ℝ, t_acc < t →
      0 < BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda'' c H_dS t ∧
      DiscreteCosmology.decelParam
        (BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda c H_dS t)
        (BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda' c H_dS t)
        (BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda'' c H_dS t) < 0) ∧
    (∀ t Delta : ℝ, 0 < t →
      let a := BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda c H_dS t
      let a' := BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda' c H_dS t
      let a'' := BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda'' c H_dS t
      let rho_m := BigBangHeatDeathCMBAndArrowOfTime.rho_dustLambda G c H_dS t
      let Rmat := Matrix.of (DiscreteCosmology.ricciTensorFLRW4
        (DiscreteCosmology.gammaFLRW4 a a') (DiscreteCosmology.dgammaFLRW4 a a' a''))
      let Rscal := DiscreteCosmology.ricciScalarFLRW4 (DiscreteCosmology.gFLRW4Inv a) Rmat
      E10Symmetric126YukawaAndPetersonSupertrace.G_tf (DiscreteCosmology.gFLRW4 a) Rmat Rscal =
        (8 * Real.pi * G) • E10Symmetric126YukawaAndPetersonSupertrace.T_tf
          (DiscreteCosmology.gFLRW4 a) (DiscreteCosmology.T_FLRW4 a (rho_m + Delta) (-Delta))
          (E10Symmetric126YukawaAndPetersonSupertrace.tensorTrace4
            (DiscreteCosmology.gFLRW4Inv a) (DiscreteCosmology.T_FLRW4 a (rho_m + Delta) (-Delta))) ∧
      3 * (a' / a) ^ 2 - 8 * Real.pi * G * (rho_m + Delta) =
        3 * H_dS ^ 2 - 8 * Real.pi * G * Delta ∧
      3 * (a' / a) ^ 2 = 8 * Real.pi * G * rho_m + 3 * H_dS ^ 2) := by
  set t_acc := t_acc_dustLambda H_dS
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have har_pos : 0 < Real.arsinh (1 / Real.sqrt 2) := by
    rw [← Real.sinh_pos_iff, Real.sinh_arsinh]
    positivity
  have ht_acc_pos : 0 < t_acc := by
    unfold t_acc t_acc_dustLambda
    positivity
  have hx_acc : (3 / 2 : ℝ) * H_dS * t_acc = Real.arsinh (1 / Real.sqrt 2) := by
    unfold t_acc t_acc_dustLambda
    field_simp [hH.ne']
  have hsinh_acc : Real.sinh ((3 / 2 : ℝ) * H_dS * t_acc) = 1 / Real.sqrt 2 := by
    rw [hx_acc, Real.sinh_arsinh]
  have hsinh2_acc : Real.sinh ((3 / 2 : ℝ) * H_dS * t_acc) ^ 2 = 1 / 2 := by
    rw [hsinh_acc, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  obtain ⟨ha_acc_pos, _, hca3_acc_raw⟩ := dustLambda_ca3_and_pos hc hH ht_acc_pos
  have hca3_acc : (c / BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda c H_dS t_acc) ^ 3 = 2 := by
    rw [hca3_acc_raw, hsinh2_acc]
    norm_num
  have hrho_acc : BigBangHeatDeathCMBAndArrowOfTime.rho_dustLambda G c H_dS t_acc =
      2 * BigBangHeatDeathCMBAndArrowOfTime.rho_Lambda G H_dS := by
    unfold BigBangHeatDeathCMBAndArrowOfTime.rho_dustLambda
      BigBangHeatDeathCMBAndArrowOfTime.rho_Lambda
    rw [hca3_acc]
    ring
  have hrhoL_pos : 0 < BigBangHeatDeathCMBAndArrowOfTime.rho_Lambda G H_dS := by
    unfold BigBangHeatDeathCMBAndArrowOfTime.rho_Lambda
    positivity
  have hOm_acc : Omega_Lambda_dustLambda G c H_dS t_acc = 1 / 3 := by
    unfold Omega_Lambda_dustLambda
    rw [hrho_acc]
    have h3 : 2 * BigBangHeatDeathCMBAndArrowOfTime.rho_Lambda G H_dS +
        BigBangHeatDeathCMBAndArrowOfTime.rho_Lambda G H_dS =
        3 * BigBangHeatDeathCMBAndArrowOfTime.rho_Lambda G H_dS := by ring
    rw [h3]
    field_simp [hrhoL_pos.ne']
  have ha''_acc : BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda'' c H_dS t_acc = 0 := by
    unfold BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda''
    rw [hca3_acc]
    ring
  have hq_acc : DiscreteCosmology.decelParam
      (BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda c H_dS t_acc)
      (BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda' c H_dS t_acc)
      (BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda'' c H_dS t_acc) = 0 := by
    unfold DiscreteCosmology.decelParam
    rw [ha''_acc]
    ring
  have hpre_lt : ∀ t : ℝ, 0 < t → t < t_acc →
      BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda'' c H_dS t < 0 ∧
      0 < DiscreteCosmology.decelParam
        (BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda c H_dS t)
        (BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda' c H_dS t)
        (BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda'' c H_dS t) := by
    intro t ht hlt
    obtain ⟨ha_pos, ha'_pos, hca3⟩ := dustLambda_ca3_and_pos hc hH ht
    have hx_lt : (3 / 2 : ℝ) * H_dS * t < (3 / 2 : ℝ) * H_dS * t_acc := by
      exact mul_lt_mul_of_pos_left hlt (by positivity)
    have hs_pos : 0 < Real.sinh ((3 / 2 : ℝ) * H_dS * t) :=
      Real.sinh_pos_iff.mpr (by positivity)
    have hs_lt : Real.sinh ((3 / 2 : ℝ) * H_dS * t) < 1 / Real.sqrt 2 := by
      rw [← hsinh_acc]
      exact Real.sinh_strictMono hx_lt
    have hs2_lt : Real.sinh ((3 / 2 : ℝ) * H_dS * t) ^ 2 < 1 / 2 := by
      calc Real.sinh ((3 / 2 : ℝ) * H_dS * t) ^ 2
          < (1 / Real.sqrt 2) ^ 2 := sq_lt_sq' (by linarith) hs_lt
        _ = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hca3_gt : 2 < (c / BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda c H_dS t) ^ 3 := by
      rw [hca3]
      have hs2_pos' : 0 < Real.sinh ((3 / 2 : ℝ) * H_dS * t) ^ 2 := sq_pos_of_pos hs_pos
      calc (2 : ℝ) = (1 / 2 : ℝ)⁻¹ := by norm_num
        _ < (Real.sinh ((3 / 2 : ℝ) * H_dS * t) ^ 2)⁻¹ := inv_strictAnti₀ hs2_pos' hs2_lt
    have ha''_neg : BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda'' c H_dS t < 0 := by
      unfold BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda''
      have hfac_neg : 1 - (1 / 2 : ℝ) *
          (c / BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda c H_dS t) ^ 3 < 0 := by linarith
      exact mul_neg_of_pos_of_neg (mul_pos ha_pos (sq_pos_of_pos hH)) hfac_neg
    refine ⟨ha''_neg, ?_⟩
    unfold DiscreteCosmology.decelParam
    exact div_pos (by nlinarith) (sq_pos_of_pos ha'_pos)
  have hpost_gt : ∀ t : ℝ, t_acc < t →
      0 < BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda'' c H_dS t ∧
      DiscreteCosmology.decelParam
        (BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda c H_dS t)
        (BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda' c H_dS t)
        (BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda'' c H_dS t) < 0 := by
    intro t hgt
    have ht : 0 < t := lt_trans ht_acc_pos hgt
    obtain ⟨ha_pos, ha'_pos, hca3⟩ := dustLambda_ca3_and_pos hc hH ht
    have hx_gt : (3 / 2 : ℝ) * H_dS * t_acc < (3 / 2 : ℝ) * H_dS * t :=
      mul_lt_mul_of_pos_left hgt (by positivity)
    have hs_gt : 1 / Real.sqrt 2 < Real.sinh ((3 / 2 : ℝ) * H_dS * t) := by
      rw [← hsinh_acc]
      exact Real.sinh_strictMono hx_gt
    have hs2_gt : 1 / 2 < Real.sinh ((3 / 2 : ℝ) * H_dS * t) ^ 2 := by
      have hs_pos' : 0 < Real.sinh ((3 / 2 : ℝ) * H_dS * t) := Real.sinh_pos_iff.mpr (by positivity)
      have hinv_pos : 0 < 1 / Real.sqrt 2 := by positivity
      calc (1 / 2 : ℝ) = (1 / Real.sqrt 2) ^ 2 := by
            rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        _ < Real.sinh ((3 / 2 : ℝ) * H_dS * t) ^ 2 := sq_lt_sq' (by linarith) hs_gt
    have hca3_lt : (c / BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda c H_dS t) ^ 3 < 2 := by
      rw [hca3]
      calc (Real.sinh ((3 / 2 : ℝ) * H_dS * t) ^ 2)⁻¹ < (1 / 2 : ℝ)⁻¹ :=
            inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 2) hs2_gt
        _ = 2 := by norm_num
    have ha''_pos : 0 < BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda'' c H_dS t := by
      unfold BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda''
      have hfac_pos : 0 < 1 - (1 / 2 : ℝ) *
          (c / BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda c H_dS t) ^ 3 := by linarith
      exact mul_pos (mul_pos ha_pos (sq_pos_of_pos hH)) hfac_pos
    refine ⟨ha''_pos, ?_⟩
    unfold DiscreteCosmology.decelParam
    exact div_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_pos ha'_pos)
  have hunim : ∀ t Delta : ℝ, 0 < t →
      let a := BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda c H_dS t
      let a' := BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda' c H_dS t
      let a'' := BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda'' c H_dS t
      let rho_m := BigBangHeatDeathCMBAndArrowOfTime.rho_dustLambda G c H_dS t
      let Rmat := Matrix.of (DiscreteCosmology.ricciTensorFLRW4
        (DiscreteCosmology.gammaFLRW4 a a') (DiscreteCosmology.dgammaFLRW4 a a' a''))
      let Rscal := DiscreteCosmology.ricciScalarFLRW4 (DiscreteCosmology.gFLRW4Inv a) Rmat
      E10Symmetric126YukawaAndPetersonSupertrace.G_tf (DiscreteCosmology.gFLRW4 a) Rmat Rscal =
        (8 * Real.pi * G) • E10Symmetric126YukawaAndPetersonSupertrace.T_tf
          (DiscreteCosmology.gFLRW4 a) (DiscreteCosmology.T_FLRW4 a (rho_m + Delta) (-Delta))
          (E10Symmetric126YukawaAndPetersonSupertrace.tensorTrace4
            (DiscreteCosmology.gFLRW4Inv a) (DiscreteCosmology.T_FLRW4 a (rho_m + Delta) (-Delta))) ∧
      3 * (a' / a) ^ 2 - 8 * Real.pi * G * (rho_m + Delta) =
        3 * H_dS ^ 2 - 8 * Real.pi * G * Delta ∧
      3 * (a' / a) ^ 2 = 8 * Real.pi * G * rho_m + 3 * H_dS ^ 2 := by
    intro t Delta ht a a' a'' rho_m Rmat Rscal
    have hflrw :=
      BigBangHeatDeathCMBAndArrowOfTime.HeatDeath_DustLambdaFLRW_StaticDeSitter16Comp_And_GibbonsHawking_CRY132.1
        c H_dS G t hc hH hG ht
    rcases hflrw with ⟨ha_pos, _, _, _, hF1_p, hF2_p, _⟩
    have htf_eq : a'' / a - (a' / a) ^ 2 = -4 * Real.pi * G * ((rho_m + Delta) + (-Delta)) := by
      dsimp only [a, a', a'', rho_m]
      rw [hF2_p, hF1_p]
      ring
    have htf_mat :=
      (E10Symmetric126YukawaAndPetersonSupertrace.traceFree_FLRW4_iff
        G a a' a'' (rho_m + Delta) (-Delta) ha_pos.ne').1.mpr htf_eq
    have hL : 8 * Real.pi * G * BigBangHeatDeathCMBAndArrowOfTime.rho_Lambda G H_dS = 3 * H_dS ^ 2 := by
      unfold BigBangHeatDeathCMBAndArrowOfTime.rho_Lambda
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi, hG.ne']
    have hF1_3 : 3 * (a' / a) ^ 2 = 8 * Real.pi * G * rho_m + 3 * H_dS ^ 2 := by
      calc 3 * (a' / a) ^ 2
          = 3 * ((8 * Real.pi * G / 3) * (rho_m + BigBangHeatDeathCMBAndArrowOfTime.rho_Lambda G H_dS)) := by rw [hF1_p]
        _ = 8 * Real.pi * G * rho_m + 8 * Real.pi * G * BigBangHeatDeathCMBAndArrowOfTime.rho_Lambda G H_dS := by ring
        _ = 8 * Real.pi * G * rho_m + 3 * H_dS ^ 2 := by rw [hL]
    refine ⟨htf_mat, ?_, hF1_3⟩
    linarith
  exact ⟨ht_acc_pos, hsinh_acc, hca3_acc, hrho_acc, hOm_acc, ha''_acc, hq_acc, hpre_lt, hpost_gt, hunim⟩

/-- **Headline Theorem 1 (`DarkEnergy_FLRWAcceleration_UniqueVacuumEoS_DustLambdaTransition_And_UnimodularDecoupling_CRY134`, `CRY-134`, `shape, not a result`):**
Bundles:
1. Exact `4 x 4` FLRW acceleration equivalence (`0 < a'' <-> rho + 3 P < 0 <-> w < -1/3 <-> q < 0`,
   `q = (1 + 3 w) / 2`) and unique `w = -1` constant-density theorem (`rho = const <-> w = -1` on `(t1, t2)`);
2. Exact deceleration-to-acceleration transition on `a_dustLambda` at `t_acc` (`rho_m = 2 rho_Lambda`,
   `Omega_Lambda = 1/3`, `a'' = 0`, `q = 0`, strict sign reversal) and unimodular `4 x 4` trace-free
   Friedmann `G_tf = 8 pi G T_tf` invariant under arbitrary vacuum shifts `Delta`, yielding `Lambda_int`;
3. Existing clean-crystal backbones: `E10Symmetric126YukawaAndPetersonSupertrace.UnimodularFLRW_BianchiLambdaInt_FCC12ZeroMean_And_E10SL10Traceless`
   (`det g_U = -1`, `T_tf` shift, Bianchi `Lambda_int`, `FCC12` zero-mean decoupling, `E_{10}` `SL(10)` tracelessness)
   and `BigBangHeatDeathCMBAndArrowOfTime.HeatDeath_DustLambdaFLRW_StaticDeSitter16Comp_And_GibbonsHawking_CRY132`.

Honest limit (`open_class: "limit"`): `CRY-356` (`Lambda l_Pl^2` value and sign of `Lambda_int`, plus why `N_t >> 1`) remains open; continuum FLRW is `shape, not a result`. -/
theorem DarkEnergy_FLRWAcceleration_UniqueVacuumEoS_DustLambdaTransition_And_UnimodularDecoupling_CRY134 :
    ((∀ (G a a' a'' rho P : ℝ),
        0 < G → 0 < a →
        Matrix.of (DiscreteCosmology.einsteinTensorFLRW4 (DiscreteCosmology.gFLRW4 a)
          (Matrix.of (DiscreteCosmology.ricciTensorFLRW4
            (DiscreteCosmology.gammaFLRW4 a a') (DiscreteCosmology.dgammaFLRW4 a a' a'')))
          (DiscreteCosmology.ricciScalarFLRW4 (DiscreteCosmology.gFLRW4Inv a)
            (Matrix.of (DiscreteCosmology.ricciTensorFLRW4
              (DiscreteCosmology.gammaFLRW4 a a') (DiscreteCosmology.dgammaFLRW4 a a' a''))))) =
          (8 * Real.pi * G) • DiscreteCosmology.T_FLRW4 a rho P →
        ((0 < a'' ↔ rho + 3 * P < 0) ∧
         (∀ w : ℝ, P = w * rho → 0 < rho → (0 < a'' ↔ w < -(1 / 3 : ℝ))) ∧
         (a' ≠ 0 → (DiscreteCosmology.decelParam a a' a'' < 0 ↔ 0 < a'') ∧
           (∀ w : ℝ, P = w * rho → 0 < rho →
             DiscreteCosmology.decelParam a a' a'' = (1 + 3 * w) / 2)))) ∧
      (∀ (a a' rho rho' P : ℝ → ℝ) (t : ℝ),
        a t ≠ 0 → HasDerivAt a (a' t) t → HasDerivAt rho (rho' t) t →
        HasDerivAt (fun s => rho s * a s ^ 3) (-P t * (3 * a t ^ 2 * a' t)) t →
        rho' t = -3 * (a' t / a t) * (rho t + P t)) ∧
      (∀ (a a' rho rho' : ℝ → ℝ) (w t : ℝ),
        a t ≠ 0 → a' t ≠ 0 → rho t ≠ 0 →
        HasDerivAt a (a' t) t → HasDerivAt rho (rho' t) t →
        HasDerivAt (fun s => rho s * a s ^ 3) (-(w * rho t) * (3 * a t ^ 2 * a' t)) t →
        (rho' t = 0 ↔ w = -1)) ∧
      (∀ (a a' rho : ℝ → ℝ) (w t1 t2 : ℝ),
        t1 < t2 →
        (∀ t ∈ Set.Ioo t1 t2, a t ≠ 0 ∧ a' t ≠ 0 ∧ rho t ≠ 0 ∧
          HasDerivAt a (a' t) t ∧
          HasDerivAt (fun s => rho s * a s ^ 3) (-(w * rho t) * (3 * a t ^ 2 * a' t)) t) →
        ((∃ c0 : ℝ, ∀ t ∈ Set.Ioo t1 t2, rho t = c0) ↔ w = -1))) ∧
    (∀ c H_dS G : ℝ, 0 < c → 0 < H_dS → 0 < G →
      let t_acc := t_acc_dustLambda H_dS
      0 < t_acc ∧
      Real.sinh ((3 / 2 : ℝ) * H_dS * t_acc) = 1 / Real.sqrt 2 ∧
      (c / BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda c H_dS t_acc) ^ 3 = 2 ∧
      BigBangHeatDeathCMBAndArrowOfTime.rho_dustLambda G c H_dS t_acc =
        2 * BigBangHeatDeathCMBAndArrowOfTime.rho_Lambda G H_dS ∧
      Omega_Lambda_dustLambda G c H_dS t_acc = 1 / 3 ∧
      BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda'' c H_dS t_acc = 0 ∧
      DiscreteCosmology.decelParam
        (BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda c H_dS t_acc)
        (BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda' c H_dS t_acc)
        (BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda'' c H_dS t_acc) = 0 ∧
      (∀ t : ℝ, 0 < t → t < t_acc →
        BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda'' c H_dS t < 0 ∧
        0 < DiscreteCosmology.decelParam
          (BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda c H_dS t)
          (BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda' c H_dS t)
          (BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda'' c H_dS t)) ∧
      (∀ t : ℝ, t_acc < t →
        0 < BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda'' c H_dS t ∧
        DiscreteCosmology.decelParam
          (BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda c H_dS t)
          (BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda' c H_dS t)
          (BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda'' c H_dS t) < 0) ∧
      (∀ t Delta : ℝ, 0 < t →
        let a := BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda c H_dS t
        let a' := BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda' c H_dS t
        let a'' := BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda'' c H_dS t
        let rho_m := BigBangHeatDeathCMBAndArrowOfTime.rho_dustLambda G c H_dS t
        let Rmat := Matrix.of (DiscreteCosmology.ricciTensorFLRW4
          (DiscreteCosmology.gammaFLRW4 a a') (DiscreteCosmology.dgammaFLRW4 a a' a''))
        let Rscal := DiscreteCosmology.ricciScalarFLRW4 (DiscreteCosmology.gFLRW4Inv a) Rmat
        E10Symmetric126YukawaAndPetersonSupertrace.G_tf (DiscreteCosmology.gFLRW4 a) Rmat Rscal =
          (8 * Real.pi * G) • E10Symmetric126YukawaAndPetersonSupertrace.T_tf
            (DiscreteCosmology.gFLRW4 a) (DiscreteCosmology.T_FLRW4 a (rho_m + Delta) (-Delta))
            (E10Symmetric126YukawaAndPetersonSupertrace.tensorTrace4
              (DiscreteCosmology.gFLRW4Inv a) (DiscreteCosmology.T_FLRW4 a (rho_m + Delta) (-Delta))) ∧
        3 * (a' / a) ^ 2 - 8 * Real.pi * G * (rho_m + Delta) =
          3 * H_dS ^ 2 - 8 * Real.pi * G * Delta ∧
        3 * (a' / a) ^ 2 = 8 * Real.pi * G * rho_m + 3 * H_dS ^ 2)) ∧
    ((∀ a : ℝ, a ≠ 0 →
        (E10Symmetric126YukawaAndPetersonSupertrace.gFLRW_U a).det = -1 ∧
        E10Symmetric126YukawaAndPetersonSupertrace.gFLRW_U a *
          E10Symmetric126YukawaAndPetersonSupertrace.gFLRW_UInv a = 1) ∧
      (Fintype.card E12ParityAndS1WaveBridge.FCC12 = 864 ∧
        (∀ (φ : E12ParityAndS1WaveBridge.FCC12 → ℝ) (c : ℝ),
          CoulombAndPeierls.lapFCC (fun x => φ x + c) = CoulombAndPeierls.lapFCC φ) ∧
        (∀ (ρ : E12ParityAndS1WaveBridge.FCC12 → ℝ) (c : ℝ) (x : E12ParityAndS1WaveBridge.FCC12),
          (ρ x + c) - E10Symmetric126YukawaAndPetersonSupertrace.meanFCC (fun y => ρ y + c) =
            ρ x - E10Symmetric126YukawaAndPetersonSupertrace.meanFCC ρ)) ∧
      (∀ c a0 H_dS G : ℝ, 0 < c → 0 < a0 → 0 < H_dS → 0 < G →
        Tendsto (BigBangHeatDeathCMBAndArrowOfTime.rho_dustLambda G c H_dS) atTop (𝓝 0) ∧
        Tendsto (fun t : ℝ => DiscreteCosmology.hubbleRate
          (BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda c H_dS t)
          (BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda' c H_dS t)) atTop (𝓝 H_dS))) := by
  have hU := E10Symmetric126YukawaAndPetersonSupertrace.UnimodularFLRW_BianchiLambdaInt_FCC12ZeroMean_And_E10SL10Traceless
  have hHD := BigBangHeatDeathCMBAndArrowOfTime.HeatDeath_DustLambdaFLRW_StaticDeSitter16Comp_And_GibbonsHawking_CRY132
  rcases hU with ⟨hU_det, _, _, _, _, hU_fcc, _⟩
  rcases hU_fcc with ⟨hcard, _, hlap, _, _, hmean⟩
  refine ⟨flrw_acceleration_and_unique_vacuum_w_eq_neg_one,
    dustLambda_decel_to_accel_transition_and_unimodular_friedmann,
    ⟨hU_det, ⟨hcard, hlap, hmean⟩,
      fun c a0 H_dS G hc ha0 hH hG =>
        ⟨(hHD.2.1 c a0 H_dS G 0 0 hc ha0 hH hG).2.1,
         (hHD.2.1 c a0 H_dS G 0 0 hc ha0 hH hG).2.2.2.1⟩⟩⟩


/-! ## §2 The Higgs: Full `4 x 4` Mexican-Hat Hessian, `|D_mu H|^2` Spectrum & Couplings, and Yukawa Ratio (`CRY-156`) -/

/-- Squared doublet norm `|H|^2 = ((y 0)^2 + (y 1)^2 + (y 2)^2 + (y 3)^2) / 2`. -/
noncomputable def doubletNormSq (y : Fin 4 → ℝ) : ℝ :=
  ((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2) / 2

/-- Mexican-hat scalar potential `V(H) = -mu^2 |H|^2 + lam |H|^4`. -/
noncomputable def V_mexHat (mu2 lam : ℝ) (y : Fin 4 → ℝ) : ℝ :=
  -mu2 * doubletNormSq y + lam * (doubletNormSq y) ^ 2

/-- Exact analytical gradient `dV / dy_j`. -/
noncomputable def grad_V_mexHat (mu2 lam : ℝ) (y : Fin 4 → ℝ) (j : Fin 4) : ℝ :=
  (-mu2 + 2 * lam * doubletNormSq y) * y j

/-- Exact analytical `4 x 4` Hessian `d^2 V / (dy_i dy_j)`. -/
noncomputable def hess_V_mexHat (mu2 lam : ℝ) (y : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  (if i = j then -mu2 + 2 * lam * doubletNormSq y else 0) + 2 * lam * y i * y j

/-- Unitary-gauge Higgs doublet `H(h) = (0, (v + h) / sqrt 2)^T`. -/
noncomputable def H_phys (v h : ℝ) : Fin 2 → ℂ :=
  ![0, (((v + h) / Real.sqrt 2 : ℝ) : ℂ)]

/-- Electroweak covariant gauge vector `(g W_a T_a + g' B Y) H_phys` on `ℂ^2`. -/
noncomputable def gaugeCovariantVec (g gp v h W1 W2 W3 B : ℝ) : Fin 2 → ℂ :=
  ((g * W1 : ℝ) : ℂ) • (HiggsAndPhoton.T_ew 0 *ᵥ H_phys v h) +
  ((g * W2 : ℝ) : ℂ) • (HiggsAndPhoton.T_ew 1 *ᵥ H_phys v h) +
  ((g * W3 : ℝ) : ℂ) • (HiggsAndPhoton.T_ew 2 *ᵥ H_phys v h) +
  ((gp * B : ℝ) : ℂ) • (HiggsAndPhoton.T_ew 3 *ᵥ H_phys v h)

/-- Squared norm `|(g W_a T_a + g' B Y) H_phys|^2`. -/
noncomputable def gaugeCovariantNormSq (g gp v h W1 W2 W3 B : ℝ) : ℝ :=
  let u := gaugeCovariantVec g gp v h W1 W2 W3 B
  Complex.normSq (u 0) + Complex.normSq (u 1)

/-- Real scalar Yukawa Lagrangian density `-y_f * ((v + h) / sqrt 2) * psibar psi`. -/
noncomputable def L_yukawa (y_f v h psiBarPsi : ℝ) : ℝ :=
  -y_f * ((v + h) / Real.sqrt 2) * psiBarPsi

/-- Yukawa-induced fermion mass `m_f = y_f v / sqrt 2`. -/
noncomputable def m_fermion (y_f v : ℝ) : ℝ :=
  y_f * v / Real.sqrt 2

/-- Physical Higgs-fermion Yukawa coupling `g_{hff} = y_f / sqrt 2`. -/
noncomputable def g_hff (y_f : ℝ) : ℝ :=
  y_f / Real.sqrt 2

private lemma doubletNormSq_update_eq (y : Fin 4 → ℝ) (j : Fin 4) (t : ℝ) :
    doubletNormSq (Function.update y j t) =
      (doubletNormSq y - (y j) ^ 2 / 2) + t ^ 2 / 2 := by
  fin_cases j
  · simp [doubletNormSq, Function.update]; ring
  · simp [doubletNormSq, Function.update]; ring
  · simp [doubletNormSq, Function.update]; ring
  · simp [doubletNormSq, Function.update]; ring

private lemma mexicanHat_globalMin_and_full_4x4_hessian
    (mu2 lam : ℝ) (hmu : 0 < mu2) (hlam : 0 < lam) :
    let v : ℝ := Real.sqrt (mu2 / lam)
    let y_vac : Fin 4 → ℝ := ![0, 0, v, 0]
    0 < v ∧
    mu2 = lam * v ^ 2 ∧
    doubletNormSq y_vac = v ^ 2 / 2 ∧
    v ^ 2 / 2 = mu2 / (2 * lam) ∧
    (∀ y : Fin 4 → ℝ,
      V_mexHat mu2 lam y - (-(mu2 ^ 2) / (4 * lam)) =
        lam * (doubletNormSq y - v ^ 2 / 2) ^ 2 ∧
      -(mu2 ^ 2) / (4 * lam) ≤ V_mexHat mu2 lam y ∧
      (V_mexHat mu2 lam y = -(mu2 ^ 2) / (4 * lam) ↔ doubletNormSq y = v ^ 2 / 2)) ∧
    V_mexHat mu2 lam y_vac = -(mu2 ^ 2) / (4 * lam) ∧
    (∀ i j : Fin 4, ∀ y : Fin 4 → ℝ, ∀ s : ℝ,
      HasDerivAt (fun t => V_mexHat mu2 lam (Function.update y j t))
        (grad_V_mexHat mu2 lam (Function.update y j s) j) s ∧
      HasDerivAt (fun t => grad_V_mexHat mu2 lam (Function.update y i t) j)
        (hess_V_mexHat mu2 lam (Function.update y i s) i j) s) ∧
    (∀ j : Fin 4, grad_V_mexHat mu2 lam y_vac j = 0) ∧
    Matrix.of (hess_V_mexHat mu2 lam y_vac) =
      Matrix.diagonal ![0, 0, 2 * lam * v ^ 2, 0] ∧
    2 * lam * v ^ 2 = 2 * mu2 ∧
    0 < 2 * lam * v ^ 2 := by
  intro v y_vac
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (div_pos hmu hlam)
  have hv_sq : v ^ 2 = mu2 / lam := Real.sq_sqrt (div_pos hmu hlam).le
  have hmu_eq : mu2 = lam * v ^ 2 := by
    rw [hv_sq]
    field_simp [hlam.ne']
  have hnorm_vac : doubletNormSq y_vac = v ^ 2 / 2 := by
    simp [doubletNormSq, y_vac]
  have hv2_eq : v ^ 2 / 2 = mu2 / (2 * lam) := by
    rw [hv_sq]; ring
  have hglob : ∀ y : Fin 4 → ℝ,
      V_mexHat mu2 lam y - (-(mu2 ^ 2) / (4 * lam)) =
        lam * (doubletNormSq y - v ^ 2 / 2) ^ 2 ∧
      -(mu2 ^ 2) / (4 * lam) ≤ V_mexHat mu2 lam y ∧
      (V_mexHat mu2 lam y = -(mu2 ^ 2) / (4 * lam) ↔ doubletNormSq y = v ^ 2 / 2) := by
    intro y
    have hdiff : V_mexHat mu2 lam y - (-(mu2 ^ 2) / (4 * lam)) =
        lam * (doubletNormSq y - v ^ 2 / 2) ^ 2 := by
      unfold V_mexHat
      rw [hmu_eq]
      field_simp [hlam.ne']
      ring
    have hle : -(mu2 ^ 2) / (4 * lam) ≤ V_mexHat mu2 lam y := by
      have hsq : 0 ≤ lam * (doubletNormSq y - v ^ 2 / 2) ^ 2 :=
        mul_nonneg hlam.le (sq_nonneg _)
      linarith
    refine ⟨hdiff, hle, ?_⟩
    constructor
    · intro heq
      have h0 : lam * (doubletNormSq y - v ^ 2 / 2) ^ 2 = 0 := by linarith
      have hsq0 : (doubletNormSq y - v ^ 2 / 2) ^ 2 = 0 :=
        (mul_eq_zero.mp h0).resolve_left hlam.ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    · intro heq
      rw [heq, sub_self] at hdiff
      linarith
  have hvac_val : V_mexHat mu2 lam y_vac = -(mu2 ^ 2) / (4 * lam) :=
    (hglob y_vac).2.2.mpr hnorm_vac
  have hderivs : ∀ i j : Fin 4, ∀ y : Fin 4 → ℝ, ∀ s : ℝ,
      HasDerivAt (fun t => V_mexHat mu2 lam (Function.update y j t))
        (grad_V_mexHat mu2 lam (Function.update y j s) j) s ∧
      HasDerivAt (fun t => grad_V_mexHat mu2 lam (Function.update y i t) j)
        (hess_V_mexHat mu2 lam (Function.update y i s) i j) s := by
    intro i j y s
    have hR : ∀ (k : Fin 4),
        HasDerivAt (fun t => doubletNormSq (Function.update y k t)) s s := by
      intro k
      have hfn : (fun t => doubletNormSq (Function.update y k t)) =
          fun t => (doubletNormSq y - (y k) ^ 2 / 2) + t ^ 2 / 2 :=
        funext fun t => doubletNormSq_update_eq y k t
      rw [hfn]
      have hd := (hasDerivAt_const s (doubletNormSq y - (y k) ^ 2 / 2)).add
        (((hasDerivAt_id' s).pow 2).div_const 2)
      refine hd.congr_deriv ?_
      ring
    have hV : HasDerivAt (fun t => V_mexHat mu2 lam (Function.update y j t))
        (grad_V_mexHat mu2 lam (Function.update y j s) j) s := by
      have hRj := hR j
      have hd : HasDerivAt (fun t => -mu2 * doubletNormSq (Function.update y j t) +
          lam * (doubletNormSq (Function.update y j t)) ^ 2)
          (-mu2 * s + lam * (2 * doubletNormSq (Function.update y j s) * s)) s := by
        refine (hRj.const_mul (-mu2)).add (((hRj.pow 2).const_mul lam).congr_deriv ?_)
        ring
      refine hd.congr_deriv ?_
      unfold grad_V_mexHat
      simp only [Function.update_self]
      ring
    have hG : HasDerivAt (fun t => grad_V_mexHat mu2 lam (Function.update y i t) j)
        (hess_V_mexHat mu2 lam (Function.update y i s) i j) s := by
      have hRi := hR i
      have hfac : HasDerivAt (fun t => -mu2 + 2 * lam * doubletNormSq (Function.update y i t))
          (2 * lam * s) s := by
        refine ((hasDerivAt_const s (-mu2)).add (hRi.const_mul (2 * lam))).congr_deriv ?_
        ring
      by_cases hij : i = j
      · subst hij
        have hfn : (fun t => grad_V_mexHat mu2 lam (Function.update y i t) i) =
            fun t => (-mu2 + 2 * lam * doubletNormSq (Function.update y i t)) * t := by
          ext t; simp [grad_V_mexHat]
        rw [hfn]
        refine (hfac.mul (hasDerivAt_id' s)).congr_deriv ?_
        unfold hess_V_mexHat
        simp only [↓reduceIte, Function.update_self]
        ring
      · have hne : j ≠ i := Ne.symm hij
        have hfn : (fun t => grad_V_mexHat mu2 lam (Function.update y i t) j) =
            fun t => (-mu2 + 2 * lam * doubletNormSq (Function.update y i t)) * y j := by
          ext t; simp [grad_V_mexHat, Function.update_of_ne hne]
        rw [hfn]
        refine (hfac.mul_const (y j)).congr_deriv ?_
        unfold hess_V_mexHat
        simp only [hij, ↓reduceIte, Function.update_self, Function.update_of_ne hne]
        ring
    exact ⟨hV, hG⟩
  have hgrad0 : ∀ j : Fin 4, grad_V_mexHat mu2 lam y_vac j = 0 := by
    intro j
    unfold grad_V_mexHat
    rw [hnorm_vac, hmu_eq]
    ring
  have hhess_vac : Matrix.of (hess_V_mexHat mu2 lam y_vac) =
      Matrix.diagonal ![0, 0, 2 * lam * v ^ 2, 0] := by
    ext i j
    (fin_cases i <;> fin_cases j <;> simp [hess_V_mexHat, y_vac, hnorm_vac, hmu_eq])
    all_goals ring
  have h2mu : 2 * lam * v ^ 2 = 2 * mu2 := by rw [hmu_eq]; ring
  have hm_pos : 0 < 2 * lam * v ^ 2 := by rw [h2mu]; linarith
  exact ⟨hv_pos, hmu_eq, hnorm_vac, hv2_eq, hglob, hvac_val, hderivs, hgrad0, hhess_vac, h2mu, hm_pos⟩

private lemma covariant_kinetic_ew_masses_and_higgs_gauge_couplings
    (g gp v h W1 W2 W3 B : ℝ) (hg : 0 < g) (hgp : 0 < gp) (hv : v ≠ 0) :
    let mW := g * v / 2
    let mZ := Real.sqrt (g ^ 2 + gp ^ 2) * v / 2
    let cos2W := g ^ 2 / (g ^ 2 + gp ^ 2)
    let Z := (g * W3 - gp * B) / Real.sqrt (g ^ 2 + gp ^ 2)
    let A := (gp * W3 + g * B) / Real.sqrt (g ^ 2 + gp ^ 2)
    let g_hWW := 2 * mW ^ 2 / v
    let g_hZZ := 2 * mZ ^ 2 / v
    gaugeCovariantVec g gp v h W1 W2 W3 B =
      ![(((v + h) / (2 * Real.sqrt 2) : ℝ) : ℂ) * ((W1 : ℂ) - Complex.I * (W2 : ℂ)) * (g : ℂ),
        -((((v + h) / (2 * Real.sqrt 2) : ℝ) : ℂ) * (((g * W3 - gp * B : ℝ) : ℂ)))] ∧
    gaugeCovariantNormSq g gp v h W1 W2 W3 B =
      ((1 / 2 : ℝ) * mW ^ 2 * (W1 ^ 2 + W2 ^ 2) + (1 / 2 : ℝ) * mZ ^ 2 * Z ^ 2) +
      h * ((1 / 2 : ℝ) * g_hWW * (W1 ^ 2 + W2 ^ 2) + (1 / 2 : ℝ) * g_hZZ * Z ^ 2) +
      h ^ 2 * ((1 / 8 : ℝ) * g ^ 2 * (W1 ^ 2 + W2 ^ 2) + (1 / 8 : ℝ) * (g ^ 2 + gp ^ 2) * Z ^ 2) ∧
    (∀ dA : ℝ,
      let W3' := (g * Z + gp * (A + dA)) / Real.sqrt (g ^ 2 + gp ^ 2)
      let B' := (-gp * Z + g * (A + dA)) / Real.sqrt (g ^ 2 + gp ^ 2)
      gaugeCovariantNormSq g gp v h W1 W2 W3' B' = gaugeCovariantNormSq g gp v h W1 W2 W3 B) ∧
    mW ^ 2 / (mZ ^ 2 * cos2W) = 1 ∧
    g_hWW = (1 / 2 : ℝ) * g ^ 2 * v ∧
    g_hZZ = (1 / 2 : ℝ) * (g ^ 2 + gp ^ 2) * v ∧
    g_hWW / (2 * mW ^ 2) = 1 / v ∧
    g_hZZ / (2 * mZ ^ 2) = 1 / v := by
  intro mW mZ cos2W Z A g_hWW g_hZZ
  have hsum_pos : 0 < g ^ 2 + gp ^ 2 := by positivity
  have hsum_ne : g ^ 2 + gp ^ 2 ≠ 0 := hsum_pos.ne'
  have hsq_pos : 0 < Real.sqrt (g ^ 2 + gp ^ 2) := Real.sqrt_pos.mpr hsum_pos
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hvec : gaugeCovariantVec g gp v h W1 W2 W3 B =
      ![(((v + h) / (2 * Real.sqrt 2) : ℝ) : ℂ) * ((W1 : ℂ) - Complex.I * (W2 : ℂ)) * (g : ℂ),
        -((((v + h) / (2 * Real.sqrt 2) : ℝ) : ℂ) * (((g * W3 - gp * B : ℝ) : ℂ)))] := by
    ext i
    rcases fin2_cases i with rfl | rfl
    · simp [gaugeCovariantVec, HiggsAndPhoton.T_ew, H_phys]
      ring
    · simp [gaugeCovariantVec, HiggsAndPhoton.T_ew, H_phys]
      ring
  have hnorm_of : ∀ W3_in B_in : ℝ,
      gaugeCovariantNormSq g gp v h W1 W2 W3_in B_in =
        ((v + h) ^ 2 / 8) * (g ^ 2 * (W1 ^ 2 + W2 ^ 2) + (g * W3_in - gp * B_in) ^ 2) := by
    intro W3_in B_in
    have hv_in : gaugeCovariantVec g gp v h W1 W2 W3_in B_in =
        ![(((v + h) / (2 * Real.sqrt 2) : ℝ) : ℂ) * ((W1 : ℂ) - Complex.I * (W2 : ℂ)) * (g : ℂ),
          -((((v + h) / (2 * Real.sqrt 2) : ℝ) : ℂ) * (((g * W3_in - gp * B_in : ℝ) : ℂ)))] := by
      ext i
      rcases fin2_cases i with rfl | rfl
      · simp [gaugeCovariantVec, HiggsAndPhoton.T_ew, H_phys]
        ring
      · simp [gaugeCovariantVec, HiggsAndPhoton.T_ew, H_phys]
        ring
    unfold gaugeCovariantNormSq
    rw [hv_in]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.normSq_neg,
      Complex.normSq_mul, Complex.normSq_ofReal]
    have hW12 : Complex.normSq ((W1 : ℂ) - Complex.I * (W2 : ℂ)) = W1 ^ 2 + W2 ^ 2 := by
      rw [Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.mul_im, one_mul]
      ring
    rw [hW12]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc ((v + h) / (2 * Real.sqrt 2)) * ((v + h) / (2 * Real.sqrt 2)) * (W1 ^ 2 + W2 ^ 2) *
          (g * g) +
          ((v + h) / (2 * Real.sqrt 2)) * ((v + h) / (2 * Real.sqrt 2)) *
          ((g * W3_in - gp * B_in) * (g * W3_in - gp * B_in))
        = ((v + h) ^ 2 / (4 * Real.sqrt 2 ^ 2)) *
            (g ^ 2 * (W1 ^ 2 + W2 ^ 2) + (g * W3_in - gp * B_in) ^ 2) := by ring
      _ = ((v + h) ^ 2 / 8) * (g ^ 2 * (W1 ^ 2 + W2 ^ 2) + (g * W3_in - gp * B_in) ^ 2) := by
            rw [hsq2]; ring
  have hZ_rel : (g * W3 - gp * B) ^ 2 = (g ^ 2 + gp ^ 2) * Z ^ 2 := by
    dsimp only [Z]
    rw [div_pow, Real.sq_sqrt hsum_pos.le]
    field_simp [hsum_ne]
  have hmW2 : mW ^ 2 = g ^ 2 * v ^ 2 / 4 := by
    dsimp only [mW]
    ring
  have hsq_mZ : mZ ^ 2 = (g ^ 2 + gp ^ 2) * v ^ 2 / 4 := by
    dsimp only [mZ]
    rw [div_pow, mul_pow, Real.sq_sqrt hsum_pos.le]
    ring
  have hnorm : gaugeCovariantNormSq g gp v h W1 W2 W3 B =
      ((1 / 2 : ℝ) * mW ^ 2 * (W1 ^ 2 + W2 ^ 2) + (1 / 2 : ℝ) * mZ ^ 2 * Z ^ 2) +
      h * ((1 / 2 : ℝ) * g_hWW * (W1 ^ 2 + W2 ^ 2) + (1 / 2 : ℝ) * g_hZZ * Z ^ 2) +
      h ^ 2 * ((1 / 8 : ℝ) * g ^ 2 * (W1 ^ 2 + W2 ^ 2) + (1 / 8 : ℝ) * (g ^ 2 + gp ^ 2) * Z ^ 2) := by
    rw [hnorm_of W3 B, hZ_rel]
    dsimp only [g_hWW, g_hZZ]
    rw [hmW2, hsq_mZ]
    field_simp [hv]
    all_goals ring
  have hphoton : ∀ dA : ℝ,
      let W3' := (g * Z + gp * (A + dA)) / Real.sqrt (g ^ 2 + gp ^ 2)
      let B' := (-gp * Z + g * (A + dA)) / Real.sqrt (g ^ 2 + gp ^ 2)
      gaugeCovariantNormSq g gp v h W1 W2 W3' B' = gaugeCovariantNormSq g gp v h W1 W2 W3 B := by
    intro dA W3' B'
    rw [hnorm_of W3' B', hnorm_of W3 B]
    have hdiff : g * W3' - gp * B' = g * W3 - gp * B := by
      dsimp only [W3', B', Z]
      calc g * ((g * ((g * W3 - gp * B) / Real.sqrt (g ^ 2 + gp ^ 2)) + gp * (A + dA)) /
              Real.sqrt (g ^ 2 + gp ^ 2)) -
            gp * ((-gp * ((g * W3 - gp * B) / Real.sqrt (g ^ 2 + gp ^ 2)) + g * (A + dA)) /
              Real.sqrt (g ^ 2 + gp ^ 2))
          = ((g ^ 2 + gp ^ 2) / Real.sqrt (g ^ 2 + gp ^ 2) ^ 2) * (g * W3 - gp * B) := by ring
        _ = g * W3 - gp * B := by
              rw [Real.sq_sqrt hsum_pos.le, div_self hsum_ne, one_mul]
    rw [hdiff]
  have hrho : mW ^ 2 / (mZ ^ 2 * cos2W) = 1 := by
    dsimp only [cos2W]
    rw [hmW2, hsq_mZ]
    field_simp [hsum_ne, hg.ne', hv]
  have hghWW : g_hWW = (1 / 2 : ℝ) * g ^ 2 * v := by
    dsimp only [g_hWW]
    rw [hmW2]
    field_simp [hv]
    all_goals ring
  have hghZZ : g_hZZ = (1 / 2 : ℝ) * (g ^ 2 + gp ^ 2) * v := by
    dsimp only [g_hZZ]
    rw [hsq_mZ]
    field_simp [hv]
    all_goals ring
  have hratW : g_hWW / (2 * mW ^ 2) = 1 / v := by
    dsimp only [g_hWW]
    have hmW_ne : mW ≠ 0 := by dsimp only [mW]; positivity
    field_simp [hv, hmW_ne]
  have hratZ : g_hZZ / (2 * mZ ^ 2) = 1 / v := by
    dsimp only [g_hZZ]
    have hmZ_ne : mZ ≠ 0 := by dsimp only [mZ]; positivity
    field_simp [hv, hmZ_ne]
  exact ⟨hvec, hnorm, hphoton, hrho, hghWW, hghZZ, hratW, hratZ⟩

private lemma yukawa_fermion_mass_and_universal_ratio (y_f v h psiBarPsi : ℝ) :
    L_yukawa y_f v h psiBarPsi =
      -(m_fermion y_f v * psiBarPsi) - g_hff y_f * h * psiBarPsi ∧
    (y_f ≠ 0 → v ≠ 0 → m_fermion y_f v ≠ 0 ∧ g_hff y_f / m_fermion y_f v = 1 / v) := by
  refine ⟨?_, fun hy hv => ?_⟩
  · unfold L_yukawa m_fermion g_hff
    ring
  · have hsq2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hm_ne : m_fermion y_f v ≠ 0 := by
      unfold m_fermion
      exact div_ne_zero (mul_ne_zero hy hv) hsq2
    refine ⟨hm_ne, ?_⟩
    unfold g_hff m_fermion
    field_simp [hy, hv, hsq2]

/-- **Headline Theorem 2 (`Higgs_MexicanHatFull4x4Hessian_CovariantEWMasses_And_UniversalYukawaRatio_CRY156`, `CRY-156`, `shape, not a result`):**
Bundles:
1. Exact Mexican-hat global minimum bound and full `16`-entry `HasDerivAt` gradient and `4 x 4`
   real Hessian `diag(0, 0, 2 lam v^2, 0)` (`3` Goldstones + `m_h^2 = 2 mu2 > 0`);
2. Explicit `|D_mu H|^2` electroweak expansion at `H_phys` giving `m_W, m_Z`, exact photon
   decoupling (`m_gamma = 0`), custodial `rho = 1`, and Higgs-gauge couplings `g_{hVV} = 2 m_V^2 / v`;
3. Yukawa fermion mass `m_f = y_f v / sqrt 2` and universal ratio `g_{hff} / m_f = 1 / v`;
4. Clean-crystal `E_8` backbones: `HiggsAndPhoton` (`40 = 24 + 16`, `higgs24Pos6`, `V_YM >= 0`,
   `4/5 + 6/5 = 2`, `36 = 24 + 6 + 6` 2HDM & flavon portal), `Photon` (`M2_E8_adj = M2_EW`),
   `Z_{30}` Hosotani (`m_W / M_c = 3/8`), `Z_6 x Z_7` (`1 H_u + 1 H_d`), and `DW45` (`V_YM = 0`).

Honest limit (`open_class: "limit"`): `CRY-353` (`v_EW / M_Pl, lambda_H`) leaves the dynamical
EWSB trigger (`mu^2 > 0`), `n_H = 1`, `y_t != 0` running, and Yukawa couplings `y_f` open. -/
theorem Higgs_MexicanHatFull4x4Hessian_CovariantEWMasses_And_UniversalYukawaRatio_CRY156 :
    (∀ mu2 lam : ℝ, 0 < mu2 → 0 < lam →
      let v : ℝ := Real.sqrt (mu2 / lam)
      let y_vac : Fin 4 → ℝ := ![0, 0, v, 0]
      0 < v ∧ mu2 = lam * v ^ 2 ∧ doubletNormSq y_vac = v ^ 2 / 2 ∧ v ^ 2 / 2 = mu2 / (2 * lam) ∧
      (∀ y : Fin 4 → ℝ,
        V_mexHat mu2 lam y - (-(mu2 ^ 2) / (4 * lam)) = lam * (doubletNormSq y - v ^ 2 / 2) ^ 2 ∧
        -(mu2 ^ 2) / (4 * lam) ≤ V_mexHat mu2 lam y ∧
        (V_mexHat mu2 lam y = -(mu2 ^ 2) / (4 * lam) ↔ doubletNormSq y = v ^ 2 / 2)) ∧
      V_mexHat mu2 lam y_vac = -(mu2 ^ 2) / (4 * lam) ∧
      (∀ i j : Fin 4, ∀ y : Fin 4 → ℝ, ∀ s : ℝ,
        HasDerivAt (fun t => V_mexHat mu2 lam (Function.update y j t))
          (grad_V_mexHat mu2 lam (Function.update y j s) j) s ∧
        HasDerivAt (fun t => grad_V_mexHat mu2 lam (Function.update y i t) j)
          (hess_V_mexHat mu2 lam (Function.update y i s) i j) s) ∧
      (∀ j : Fin 4, grad_V_mexHat mu2 lam y_vac j = 0) ∧
      Matrix.of (hess_V_mexHat mu2 lam y_vac) = Matrix.diagonal ![0, 0, 2 * lam * v ^ 2, 0] ∧
      2 * lam * v ^ 2 = 2 * mu2 ∧ 0 < 2 * lam * v ^ 2) ∧
    (∀ (g gp v h W1 W2 W3 B : ℝ), 0 < g → 0 < gp → v ≠ 0 →
      let mW := g * v / 2
      let mZ := Real.sqrt (g ^ 2 + gp ^ 2) * v / 2
      let cos2W := g ^ 2 / (g ^ 2 + gp ^ 2)
      let Z := (g * W3 - gp * B) / Real.sqrt (g ^ 2 + gp ^ 2)
      let A := (gp * W3 + g * B) / Real.sqrt (g ^ 2 + gp ^ 2)
      let g_hWW := 2 * mW ^ 2 / v
      let g_hZZ := 2 * mZ ^ 2 / v
      gaugeCovariantVec g gp v h W1 W2 W3 B =
        ![(((v + h) / (2 * Real.sqrt 2) : ℝ) : ℂ) * ((W1 : ℂ) - Complex.I * (W2 : ℂ)) * (g : ℂ),
          -((((v + h) / (2 * Real.sqrt 2) : ℝ) : ℂ) * (((g * W3 - gp * B : ℝ) : ℂ)))] ∧
      gaugeCovariantNormSq g gp v h W1 W2 W3 B =
        ((1 / 2 : ℝ) * mW ^ 2 * (W1 ^ 2 + W2 ^ 2) + (1 / 2 : ℝ) * mZ ^ 2 * Z ^ 2) +
        h * ((1 / 2 : ℝ) * g_hWW * (W1 ^ 2 + W2 ^ 2) + (1 / 2 : ℝ) * g_hZZ * Z ^ 2) +
        h ^ 2 * ((1 / 8 : ℝ) * g ^ 2 * (W1 ^ 2 + W2 ^ 2) + (1 / 8 : ℝ) * (g ^ 2 + gp ^ 2) * Z ^ 2) ∧
      (∀ dA : ℝ,
        let W3' := (g * Z + gp * (A + dA)) / Real.sqrt (g ^ 2 + gp ^ 2)
        let B' := (-gp * Z + g * (A + dA)) / Real.sqrt (g ^ 2 + gp ^ 2)
        gaugeCovariantNormSq g gp v h W1 W2 W3' B' = gaugeCovariantNormSq g gp v h W1 W2 W3 B) ∧
      mW ^ 2 / (mZ ^ 2 * cos2W) = 1 ∧
      g_hWW = (1 / 2 : ℝ) * g ^ 2 * v ∧
      g_hZZ = (1 / 2 : ℝ) * (g ^ 2 + gp ^ 2) * v ∧
      g_hWW / (2 * mW ^ 2) = 1 / v ∧
      g_hZZ / (2 * mZ ^ 2) = 1 / v) ∧
    (∀ y_f v h psiBarPsi : ℝ,
      L_yukawa y_f v h psiBarPsi =
        -(m_fermion y_f v * psiBarPsi) - g_hff y_f * h * psiBarPsi ∧
      (y_f ≠ 0 → v ≠ 0 → m_fermion y_f v ≠ 0 ∧ g_hff y_f / m_fermion y_f v = 1 / v)) ∧
    ((∀ r_up ∈ HiggsAndPhoton.higgs24Pos6, ∀ g gp v : ℝ,
        Photon.M2_E8_adj r_up g gp v = HiggsAndPhoton.M2_EW g gp v) ∧
      (∀ r_up ∈ HiggsAndPhoton.higgs24Pos6, ∀ g : ℝ, ∀ h_up h_dn : ℂ,
        HiggsAndPhoton.V_YM_1plane g (HiggsAndPhoton.higgsDoubletE8 r_up h_up h_dn) =
          (1 / 2 : ℝ) * g ^ 2 * (‖h_up‖ ^ 2 + ‖h_dn‖ ^ 2) ^ 2) ∧
      E11E12ShiftAndDynamicalOrbifoldLeptogenesis.mWOverMc (5 * Real.pi / 4) = 3 / 8 ∧
      ((NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.z6x7Sector 4 0).filter
        fun r => decide (r ∈ ThreeGenerations.higgs24_TG)).length = 4 ∧
      (∀ g c : ℝ,
        HiggsAndPhoton.V_YM_planes g
          [Z5AnarchyDW45EscapeAndBlochHorizonNoGo.Phi_tilt c,
            Z5AnarchyDW45EscapeAndBlochHorizonNoGo.X_nuc4_plus_elem] =
          g ^ 2 * (2 - c) ^ 2 / 2)) := by
  refine ⟨mexicanHat_globalMin_and_full_4x4_hessian,
    covariant_kinetic_ew_masses_and_higgs_gauge_couplings,
    yukawa_fermion_mass_and_universal_ratio,
    ⟨fun r_up hr g gp v => (Photon.E8_Chevalley_Adjoint_EWSB_On_Higgs24Pos6 r_up hr).2.2.2.2.2.2.2 g gp v,
     fun r_up hr g h_up h_dn =>
       HiggsAndPhoton.E8_Higgs_YM_Quartic_CartanSplit_And_TwoHiggsFlavonPortal.1 r_up hr g h_up h_dn |>.1,
     E11E12ShiftAndDynamicalOrbifoldLeptogenesis.E11E12_ShiftTraceObstruction_OrbifoldCasimir_And_W0CPLeptogenesis.2.1.2.2.2.2.1,
     NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Z6xZ7_nondegenerate_dt_winner_and_kk_proton_stability.2.1.2.2.2.2.2.2.2.2.1,
     Z5AnarchyDW45EscapeAndBlochHorizonNoGo.DW45Escape_VYMZero_And_SteinbergWE8Centralizer.2.1.1⟩⟩


/-! ## §3 Generations and Mixing: KM Count, `2 x 2` Zero CP, `9`-Quartet Jarlskog, & Type-I Seesaw (`CRY-157`) -/

/-- Total physical mixing parameters `(N - 1)^2` of an `N x N` unitary mixing matrix. -/
def kmTotalParams (N : ℕ) : ℕ := (N - 1) ^ 2

/-- Real rotation (Euler) angles `N(N - 1)/2`. -/
def kmEulerAngles (N : ℕ) : ℕ := N * (N - 1) / 2

/-- Physical CP-violating phases `(N - 1)(N - 2)/2`. -/
def kmCPPhases (N : ℕ) : ℕ := (N - 1) * (N - 2) / 2

/-- Left diagonal phase-rephasing vector removing phases from a `2 x 2` unitary matrix. -/
noncomputable def rephase2L (U : Matrix (Fin 2) (Fin 2) ℂ) : Fin 2 → ℂ :=
  let a := U 0 0; let b := U 0 1; let c := U 1 0; let d := U 1 1
  if _ha : a = 0 then ![1, -star c]
  else
    let v1 : ℂ := if b = 0 then 1 else star b / (‖b‖ : ℂ)
    ![1, star (d * v1) / (‖a‖ : ℂ)]

/-- Right diagonal phase-rephasing vector removing phases from a `2 x 2` unitary matrix. -/
noncomputable def rephase2R (U : Matrix (Fin 2) (Fin 2) ℂ) : Fin 2 → ℂ :=
  let a := U 0 0; let b := U 0 1
  if _ha : a = 0 then ![1, star b]
  else
    let v1 : ℂ := if b = 0 then 1 else star b / (‖b‖ : ℂ)
    ![star a / (‖a‖ : ℂ), v1]

/-- Cyclic successor `0 -> 1 -> 2 -> 0` on `Fin 3`. -/
def cycNext3 (i : Fin 3) : Fin 3 :=
  match i with
  | 0 => 1
  | 1 => 2
  | 2 => 0

/-- Jarlskog rephasing-invariant quartet `Im(V_{i a} V_{j b} V_{i b}^* V_{j a}^*)`. -/
noncomputable def quartetJ (V : Matrix (Fin 3) (Fin 3) ℂ) (i j a b : Fin 3) : ℝ :=
  (V i a * V j b * star (V i b) * star (V j a)).im

/-- Unitarity-triangle edge vector `V_{i a} V_{i b}^*`. -/
noncomputable def triEdge (V : Matrix (Fin 3) (Fin 3) ℂ) (a b i : Fin 3) : ℂ :=
  V i a * star (V i b)

/-- `2 x 2` Type-I seesaw neutrino mass matrix `[[0, m_D], [m_D, M_R]]`. -/
noncomputable def seesaw2 (mD MR : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, mD; mD, MR]

/-- Seesaw discriminant `sqrt(M_R^2 + 4 m_D^2)`. -/
noncomputable def seesawDisc (mD MR : ℝ) : ℝ :=
  Real.sqrt (MR ^ 2 + 4 * mD ^ 2)

/-- Heavy seesaw eigenvalue `(M_R + sqrt(M_R^2 + 4 m_D^2)) / 2`. -/
noncomputable def seesawEigPos (mD MR : ℝ) : ℝ :=
  (MR + seesawDisc mD MR) / 2

/-- Light seesaw eigenvalue `(M_R - sqrt(M_R^2 + 4 m_D^2)) / 2`. -/
noncomputable def seesawEigNeg (mD MR : ℝ) : ℝ :=
  (MR - seesawDisc mD MR) / 2

private lemma two_mul_div_two_mul_succ (m : ℕ) :
    2 * (m * (m + 1) / 2) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ n ih =>
    have heq : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
    rw [heq]
    omega

private lemma kobayashiMaskawa_parameter_counting :
    (∀ N : ℕ, 1 ≤ N →
      N ^ 2 - (2 * N - 1) = kmTotalParams N ∧
      kmTotalParams N = kmEulerAngles N + kmCPPhases N) ∧
    (kmTotalParams 1 = 0 ∧ kmEulerAngles 1 = 0 ∧ kmCPPhases 1 = 0) ∧
    (kmTotalParams 2 = 1 ∧ kmEulerAngles 2 = 1 ∧ kmCPPhases 2 = 0) ∧
    (kmTotalParams 3 = 4 ∧ kmEulerAngles 3 = 3 ∧ kmCPPhases 3 = 1) ∧
    (kmTotalParams 4 = 9 ∧ kmEulerAngles 4 = 6 ∧ kmCPPhases 4 = 3) := by
  refine ⟨fun N hN => ?_, by decide, by decide, by decide, by decide⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  refine ⟨?_, ?_⟩
  · unfold kmTotalParams
    have h1 : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
    have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have h3 : k + 1 - 1 = k := by omega
    rw [h1, h2, h3, Nat.add_assoc, Nat.add_sub_cancel]
  · cases k with
    | zero => decide
    | succ m =>
      have h_angles : kmEulerAngles (m + 1 + 1) = (m + 1) * (m + 2) / 2 := by
        unfold kmEulerAngles
        have he1 : m + 1 + 1 - 1 = m + 1 := by omega
        have he2 : (m + 1 + 1) * (m + 1) = (m + 1) * (m + 2) := by ring
        rw [he1, he2]
      have h_cp : kmCPPhases (m + 1 + 1) = m * (m + 1) / 2 := by
        unfold kmCPPhases
        have he1 : m + 1 + 1 - 1 = m + 1 := by omega
        have he2 : m + 1 + 1 - 2 = m := by omega
        rw [he1, he2, mul_comm (m + 1) m]
      have h_tot : kmTotalParams (m + 1 + 1) = (m + 1) ^ 2 := by
        unfold kmTotalParams
        have he : m + 1 + 1 - 1 = m + 1 := by omega
        rw [he]
      rw [h_tot, h_angles, h_cp]
      have ha := two_mul_div_two_mul_succ (m + 1)
      have hb := two_mul_div_two_mul_succ m
      have htot : 2 * (m + 1) ^ 2 = (m + 1) * (m + 2) + m * (m + 1) := by ring
      omega

private lemma diag_mul_diag_conjTranspose2 (d : Fin 2 → ℂ) (hd : ∀ i : Fin 2, ‖d i‖ = 1) :
    Matrix.diagonal d * (Matrix.diagonal d)ᴴ = 1 := by
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  simp only [Pi.star_apply]
  rw [c_mul_conj_eq_norm_sq, hd i, one_pow, Complex.ofReal_one]

private lemma unitary2x2_rephasing_to_SO2_and_zero_CP :
    (∀ U : Matrix (Fin 2) (Fin 2) ℂ, Uᴴ * U = 1 →
      let DL := Matrix.diagonal (rephase2L U)
      let DR := Matrix.diagonal (rephase2R U)
      let R := DL * U * DR
      ‖U 0 0‖ = ‖U 1 1‖ ∧ ‖U 0 1‖ = ‖U 1 0‖ ∧ ‖U 0 0‖ ^ 2 + ‖U 0 1‖ ^ 2 = 1 ∧
      (∀ i : Fin 2, ‖rephase2L U i‖ = 1 ∧ ‖rephase2R U i‖ = 1) ∧
      DL * DLᴴ = 1 ∧ DR * DRᴴ = 1 ∧
      R = !![(‖U 0 0‖ : ℂ), (‖U 0 1‖ : ℂ); -((‖U 0 1‖ : ℂ)), (‖U 0 0‖ : ℂ)] ∧
      (∀ i j : Fin 2, (R i j).im = 0) ∧
      Rᵀ * R = 1 ∧ R.det = 1 ∧
      U 0 0 * U 1 1 * star (U 0 1) * star (U 1 0) =
        -((‖U 0 0‖ ^ 2 * ‖U 0 1‖ ^ 2 : ℝ) : ℂ) ∧
      (U 0 0 * U 1 1 * star (U 0 1) * star (U 1 0)).im = 0) ∧
    (∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.trace ((A * B - B * A) ^ 3) = 0) ∧
    ((Z5AnarchyDW45EscapeAndBlochHorizonNoGo.U_PMNS_wit 0 1 *
        Z5AnarchyDW45EscapeAndBlochHorizonNoGo.U_PMNS_wit 1 2 *
        star (Z5AnarchyDW45EscapeAndBlochHorizonNoGo.U_PMNS_wit 0 2) *
        star (Z5AnarchyDW45EscapeAndBlochHorizonNoGo.U_PMNS_wit 1 1)).im = 16 / 225 ∧
      Z5Z6OrbifoldAndNelsonBarrCP.jarlskogJ
        (Z5Z6OrbifoldAndNelsonBarrCP.yukawaUpC 1 (1 / 2)
          Z5Z6OrbifoldAndNelsonBarrCP.v_u_witness)
        (Z5Z6OrbifoldAndNelsonBarrCP.yukawaDownC 1 (1 / 2)
          Z5Z6OrbifoldAndNelsonBarrCP.v_d_gauss) ≠ 0) := by
  have h1 : ∀ U : Matrix (Fin 2) (Fin 2) ℂ, Uᴴ * U = 1 →
      let DL := Matrix.diagonal (rephase2L U)
      let DR := Matrix.diagonal (rephase2R U)
      let R := DL * U * DR
      ‖U 0 0‖ = ‖U 1 1‖ ∧ ‖U 0 1‖ = ‖U 1 0‖ ∧ ‖U 0 0‖ ^ 2 + ‖U 0 1‖ ^ 2 = 1 ∧
      (∀ i : Fin 2, ‖rephase2L U i‖ = 1 ∧ ‖rephase2R U i‖ = 1) ∧
      DL * DLᴴ = 1 ∧ DR * DRᴴ = 1 ∧
      R = !![(‖U 0 0‖ : ℂ), (‖U 0 1‖ : ℂ); -((‖U 0 1‖ : ℂ)), (‖U 0 0‖ : ℂ)] ∧
      (∀ i j : Fin 2, (R i j).im = 0) ∧
      Rᵀ * R = 1 ∧ R.det = 1 ∧
      U 0 0 * U 1 1 * star (U 0 1) * star (U 1 0) =
        -((‖U 0 0‖ ^ 2 * ‖U 0 1‖ ^ 2 : ℝ) : ℂ) ∧
      (U 0 0 * U 1 1 * star (U 0 1) * star (U 1 0)).im = 0 := by
    intro U hU DL DR R
    set a := U 0 0; set b := U 0 1; set c := U 1 0; set d := U 1 1
    have h00C : star a * a + star c * c = 1 := by
      have h := congrFun (congrFun hU 0) 0
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
    have h11C : star b * b + star d * d = 1 := by
      have h := congrFun (congrFun hU 1) 1
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
    have h01C : star a * b + star c * d = 0 := by
      have h := congrFun (congrFun hU 0) 1
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
    have hac : ‖a‖ ^ 2 + ‖c‖ ^ 2 = 1 := by
      have hr := congrArg Complex.re h00C
      rw [conj_mul_c_eq_norm_sq, conj_mul_c_eq_norm_sq, ← Complex.ofReal_add,
        Complex.ofReal_re, Complex.one_re] at hr
      exact hr
    have hbd : ‖b‖ ^ 2 + ‖d‖ ^ 2 = 1 := by
      have hr := congrArg Complex.re h11C
      rw [conj_mul_c_eq_norm_sq, conj_mul_c_eq_norm_sq, ← Complex.ofReal_add,
        Complex.ofReal_re, Complex.one_re] at hr
      exact hr
    have hcd_eq : star c * d = -(star a * b) := eq_neg_of_add_eq_zero_right h01C
    have hnorm_cd : ‖c‖ ^ 2 * ‖d‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
      have hn := congrArg (fun z : ℂ => ‖z‖ ^ 2) hcd_eq
      simpa [norm_mul, norm_neg, norm_star, mul_pow] using hn
    have hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by nlinarith
    have had2 : ‖a‖ ^ 2 = ‖d‖ ^ 2 := by linarith
    have hbc2 : ‖b‖ ^ 2 = ‖c‖ ^ 2 := by linarith
    have had : ‖a‖ = ‖d‖ := (sq_eq_sq₀ (norm_nonneg a) (norm_nonneg d)).mp had2
    have hbc : ‖b‖ = ‖c‖ := (sq_eq_sq₀ (norm_nonneg b) (norm_nonneg c)).mp hbc2
    have hnorm_unit : ∀ z : ℂ, z ≠ 0 → ‖star z / (‖z‖ : ℂ)‖ = 1 := by
      intro z hz
      rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
        div_self (norm_ne_zero_iff.mpr hz)]
    have hL_case0 : a = 0 → rephase2L U 0 = 1 ∧ rephase2L U 1 = -star c := by
      intro ha
      unfold rephase2L
      split_ifs with h0
      · exact ⟨rfl, rfl⟩
      · exact absurd ha h0
    have hR_case0 : a = 0 → rephase2R U 0 = 1 ∧ rephase2R U 1 = star b := by
      intro ha
      unfold rephase2R
      split_ifs with h0
      · exact ⟨rfl, rfl⟩
      · exact absurd ha h0
    have hL_case1 : a ≠ 0 → rephase2L U 0 = 1 ∧
        rephase2L U 1 = star (d * (if b = 0 then (1 : ℂ) else star b / (‖b‖ : ℂ))) / (‖a‖ : ℂ) := by
      intro ha
      unfold rephase2L
      rw [dite_eq_right ha]
      exact ⟨rfl, rfl⟩
    have hR_case1 : a ≠ 0 → rephase2R U 0 = star a / (‖a‖ : ℂ) ∧
        rephase2R U 1 = (if b = 0 then (1 : ℂ) else star b / (‖b‖ : ℂ)) := by
      intro ha
      unfold rephase2R
      rw [dite_eq_right ha]
      exact ⟨rfl, rfl⟩
    have hrephase_norm : ∀ i : Fin 2, ‖rephase2L U i‖ = 1 ∧ ‖rephase2R U i‖ = 1 := by
      intro i
      by_cases ha : a = 0
      · have ha0 : ‖a‖ = 0 := by simp [ha]
        have hb1 : ‖b‖ = 1 := by
          have hb2 : ‖b‖ ^ 2 = 1 := by rw [ha0] at hab; linarith
          nlinarith [norm_nonneg b]
        have hc1 : ‖c‖ = 1 := by rw [← hbc, hb1]
        rcases fin2_cases i with rfl | rfl
        · rw [(hL_case0 ha).1, (hR_case0 ha).1, norm_one]
          exact ⟨rfl, rfl⟩
        · rw [(hL_case0 ha).2, (hR_case0 ha).2, norm_neg, norm_star, norm_star, hc1, hb1]
          exact ⟨rfl, rfl⟩
      · have ha_nz : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
        have hv1 : ‖(if b = 0 then (1 : ℂ) else star b / (‖b‖ : ℂ))‖ = 1 := by
          by_cases hb : b = 0
          · simp [hb]
          · simp [hb]
        rcases fin2_cases i with rfl | rfl
        · rw [(hL_case1 ha).1, (hR_case1 ha).1, norm_one, hnorm_unit a ha]
          exact ⟨rfl, rfl⟩
        · rw [(hL_case1 ha).2, (hR_case1 ha).2, norm_div, norm_star, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg (norm_nonneg a), ← had, hv1, mul_one,
            div_self ha_nz]
          exact ⟨rfl, rfl⟩
    have hDL_u : DL * DLᴴ = 1 := diag_mul_diag_conjTranspose2 _ fun i => (hrephase_norm i).1
    have hDR_u : DR * DRᴴ = 1 := diag_mul_diag_conjTranspose2 _ fun i => (hrephase_norm i).2
    have hR_eq : R = !![(‖a‖ : ℂ), (‖b‖ : ℂ); -((‖b‖ : ℂ)), (‖a‖ : ℂ)] := by
      have hentry : ∀ i j : Fin 2, R i j = rephase2L U i * U i j * rephase2R U j := by
        intro i j
        dsimp only [R, DL, DR]
        rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
          Fin.sum_univ_two, Fin.sum_univ_two]
        rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
        · simp
        · simp
        · simp
        · simp
      have hcancel : ∀ z : ℂ, z ≠ 0 → z * (star z / (‖z‖ : ℂ)) = (‖z‖ : ℂ) := by
        intro z hz
        have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
        calc z * (star z / (‖z‖ : ℂ)) = (z * star z) / (‖z‖ : ℂ) := by ring
          _ = ((‖z‖ ^ 2 : ℝ) : ℂ) / (‖z‖ : ℂ) := by rw [c_mul_conj_eq_norm_sq]
          _ = (‖z‖ : ℂ) := by push_cast; field_simp [hnz]
      ext i j
      by_cases ha : a = 0
      · have hd_eq0 : d = 0 := by
          have hd0 : ‖d‖ = 0 := by rw [← had, ha, norm_zero]
          exact norm_eq_zero.mp hd0
        have hb1 : ‖b‖ = 1 := by
          have hb2 : ‖b‖ ^ 2 = 1 := by rw [ha, norm_zero, zero_pow (by decide), zero_add] at hab; exact hab
          nlinarith [norm_nonneg b]
        rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
        · rw [hentry, (hL_case0 ha).1, (hR_case0 ha).1]
          change 1 * a * 1 = (‖a‖ : ℂ)
          rw [ha, norm_zero, Complex.ofReal_zero]; ring
        · rw [hentry, (hL_case0 ha).1, (hR_case0 ha).2]
          change 1 * b * star b = (‖b‖ : ℂ)
          rw [one_mul, c_mul_conj_eq_norm_sq, hb1, one_pow, Complex.ofReal_one]
        · rw [hentry, (hL_case0 ha).2, (hR_case0 ha).1]
          change (-star c) * c * 1 = -(‖b‖ : ℂ)
          rw [mul_one, neg_mul, conj_mul_c_eq_norm_sq, ← hbc, hb1, one_pow, Complex.ofReal_one]
        · rw [hentry, (hL_case0 ha).2, (hR_case0 ha).2]
          change (-star c) * d * star b = (‖a‖ : ℂ)
          rw [hd_eq0, ha, norm_zero, Complex.ofReal_zero]; ring
      · by_cases hb : b = 0
        · have hc_eq0 : c = 0 := by
            have hc0 : ‖c‖ = 0 := by rw [← hbc, hb, norm_zero]
            exact norm_eq_zero.mp hc0
          rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
          · rw [hentry, (hL_case1 ha).1, (hR_case1 ha).1]
            change 1 * a * (star a / (‖a‖ : ℂ)) = (‖a‖ : ℂ)
            rw [one_mul]; exact hcancel a ha
          · rw [hentry, (hL_case1 ha).1, (hR_case1 ha).2]
            change 1 * b * (if b = 0 then (1 : ℂ) else star b / (‖b‖ : ℂ)) = (‖b‖ : ℂ)
            rw [hb, norm_zero, Complex.ofReal_zero]; ring
          · rw [hentry, (hL_case1 ha).2, (hR_case1 ha).1]
            change (star (d * (if b = 0 then (1 : ℂ) else star b / (‖b‖ : ℂ))) / (‖a‖ : ℂ)) * c *
              (star a / (‖a‖ : ℂ)) = -(‖b‖ : ℂ)
            rw [hc_eq0, hb, norm_zero, Complex.ofReal_zero]; ring
          · have hd_nz : d ≠ 0 := by
              intro hd0; apply ha; exact norm_eq_zero.mp (by rw [had, hd0, norm_zero])
            have ha_nz : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
            have hif : (if b = 0 then (1 : ℂ) else star b / (‖b‖ : ℂ)) = 1 := by simp [hb]
            rw [hentry, (hL_case1 ha).2, (hR_case1 ha).2]
            change (star (d * (if b = 0 then (1 : ℂ) else star b / (‖b‖ : ℂ))) / (‖a‖ : ℂ)) * d *
              (if b = 0 then (1 : ℂ) else star b / (‖b‖ : ℂ)) = (‖a‖ : ℂ)
            rw [hif, mul_one, mul_one]
            calc (star d / (‖a‖ : ℂ)) * d = (d * star d) / (‖a‖ : ℂ) := by ring
              _ = ((‖d‖ ^ 2 : ℝ) : ℂ) / (‖a‖ : ℂ) := by rw [c_mul_conj_eq_norm_sq]
              _ = ((‖a‖ ^ 2 : ℝ) : ℂ) / (‖a‖ : ℂ) := by rw [had]
              _ = (‖a‖ : ℂ) := by push_cast; field_simp [ha_nz]
        · have hd_nz : d ≠ 0 := by
            intro hd0; apply ha; exact norm_eq_zero.mp (by rw [had, hd0, norm_zero])
          have ha_nz : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
          have hb_nz : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb)
          have hif : (if b = 0 then (1 : ℂ) else star b / (‖b‖ : ℂ)) = star b / (‖b‖ : ℂ) := by simp [hb]
          rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
          · rw [hentry, (hL_case1 ha).1, (hR_case1 ha).1]
            change 1 * a * (star a / (‖a‖ : ℂ)) = (‖a‖ : ℂ)
            rw [one_mul]; exact hcancel a ha
          · rw [hentry, (hL_case1 ha).1, (hR_case1 ha).2]
            change 1 * b * (if b = 0 then (1 : ℂ) else star b / (‖b‖ : ℂ)) = (‖b‖ : ℂ)
            rw [hif, one_mul]; exact hcancel b hb
          · have hst : c * star d = -(a * star b) := by
              have hs := congrArg star h01C
              simp only [star_add, star_mul', star_star, star_zero] at hs
              exact eq_neg_of_add_eq_zero_right hs
            have hstar_v : star (d * (star b / (‖b‖ : ℂ))) = star d * (b / (‖b‖ : ℂ)) := by
              rw [Complex.star_def, map_mul, map_div₀, Complex.conj_conj, Complex.conj_ofReal]
            rw [hentry, (hL_case1 ha).2, (hR_case1 ha).1]
            change (star (d * (if b = 0 then (1 : ℂ) else star b / (‖b‖ : ℂ))) / (‖a‖ : ℂ)) * c *
              (star a / (‖a‖ : ℂ)) = -(‖b‖ : ℂ)
            rw [hif, hstar_v]
            calc (star d * (b / (‖b‖ : ℂ)) / (‖a‖ : ℂ)) * c * (star a / (‖a‖ : ℂ))
                = ((c * star d) * (b * star a)) / ((‖a‖ : ℂ) ^ 2 * (‖b‖ : ℂ)) := by ring
              _ = (-(a * star b) * (b * star a)) / ((‖a‖ : ℂ) ^ 2 * (‖b‖ : ℂ)) := by rw [hst]
              _ = -((a * star a) * (b * star b)) / ((‖a‖ : ℂ) ^ 2 * (‖b‖ : ℂ)) := by ring
              _ = -(((‖a‖ ^ 2 : ℝ) : ℂ) * ((‖b‖ ^ 2 : ℝ) : ℂ)) / ((‖a‖ : ℂ) ^ 2 * (‖b‖ : ℂ)) := by
                    rw [c_mul_conj_eq_norm_sq, c_mul_conj_eq_norm_sq]
              _ = -(‖b‖ : ℂ) := by push_cast; field_simp [ha_nz, hb_nz]
          · rw [hentry, (hL_case1 ha).2, (hR_case1 ha).2]
            change (star (d * (if b = 0 then (1 : ℂ) else star b / (‖b‖ : ℂ))) / (‖a‖ : ℂ)) * d *
              (if b = 0 then (1 : ℂ) else star b / (‖b‖ : ℂ)) = (‖a‖ : ℂ)
            rw [hif]
            calc (star (d * (star b / (‖b‖ : ℂ))) / (‖a‖ : ℂ)) * d * (star b / (‖b‖ : ℂ))
                = ((d * (star b / (‖b‖ : ℂ))) * star (d * (star b / (‖b‖ : ℂ)))) / (‖a‖ : ℂ) := by ring
              _ = ((‖d * (star b / (‖b‖ : ℂ))‖ ^ 2 : ℝ) : ℂ) / (‖a‖ : ℂ) := by
                    rw [c_mul_conj_eq_norm_sq]
              _ = ((‖a‖ ^ 2 : ℝ) : ℂ) / (‖a‖ : ℂ) := by
                    rw [norm_mul, hnorm_unit b hb, mul_one, had]
              _ = (‖a‖ : ℂ) := by push_cast; field_simp [ha_nz]
    have hRim : ∀ i j : Fin 2, (R i j).im = 0 := by
      intro i j
      rw [hR_eq]
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp
    have habC : (‖a‖ : ℂ) ^ 2 + (‖b‖ : ℂ) ^ 2 = 1 := by exact_mod_cast hab
    have hRTR : Rᵀ * R = 1 := by
      rw [hR_eq]
      ext i j
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
      · simp [Matrix.mul_apply, Fin.sum_univ_two]; linear_combination habC
      · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two]; linear_combination habC
    have hRdet : R.det = 1 := by
      rw [hR_eq, Matrix.det_fin_two_of]
      linear_combination habC
    have hJ2_eq : a * d * star b * star c = -((‖a‖ ^ 2 * ‖b‖ ^ 2 : ℝ) : ℂ) := by
      calc a * d * star b * star c
          = (a * star b) * (star c * d) := by ring
        _ = (a * star b) * (-(star a * b)) := by rw [hcd_eq]
        _ = -((a * star a) * (b * star b)) := by ring
        _ = -((‖a‖ ^ 2 * ‖b‖ ^ 2 : ℝ) : ℂ) := by
              rw [c_mul_conj_eq_norm_sq, c_mul_conj_eq_norm_sq]; push_cast; ring
    have hJ2_im : (a * d * star b * star c).im = 0 := by
      rw [hJ2_eq, Complex.neg_im, Complex.ofReal_im, neg_zero]
    exact ⟨had, hbc, hab, hrephase_norm, hDL_u, hDR_u, hR_eq, hRim, hRTR, hRdet, hJ2_eq, hJ2_im⟩
  have h2 : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.trace ((A * B - B * A) ^ 3) = 0 := by
    intro A B
    set M := A * B - B * A
    have htr0 : M 0 0 + M 1 1 = 0 := by
      simp only [M, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    have hm11 : M 1 1 = -M 0 0 := eq_neg_of_add_eq_zero_right htr0
    have hpow : M ^ 3 = M * (M * M) := pow_three M
    rw [hpow, Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, hm11]
    ring
  have h3 : (Z5AnarchyDW45EscapeAndBlochHorizonNoGo.U_PMNS_wit 0 1 *
        Z5AnarchyDW45EscapeAndBlochHorizonNoGo.U_PMNS_wit 1 2 *
        star (Z5AnarchyDW45EscapeAndBlochHorizonNoGo.U_PMNS_wit 0 2) *
        star (Z5AnarchyDW45EscapeAndBlochHorizonNoGo.U_PMNS_wit 1 1)).im = 16 / 225 ∧
      Z5Z6OrbifoldAndNelsonBarrCP.jarlskogJ
        (Z5Z6OrbifoldAndNelsonBarrCP.yukawaUpC 1 (1 / 2)
          Z5Z6OrbifoldAndNelsonBarrCP.v_u_witness)
        (Z5Z6OrbifoldAndNelsonBarrCP.yukawaDownC 1 (1 / 2)
          Z5Z6OrbifoldAndNelsonBarrCP.v_d_gauss) ≠ 0 :=
    ⟨Z5AnarchyDW45EscapeAndBlochHorizonNoGo.Z5_SU5Anarchy_E10H5_PMNS_And_Tradeoffs.2.2.2.1.2.2.2.2.2.2.1,
     Z5Z6OrbifoldAndNelsonBarrCP.crystal_nelson_barr_CP_witnesses.1.2.2.2.2⟩
  exact ⟨h1, h2, h3⟩

private lemma quartetJ_swap_row (V : Matrix (Fin 3) (Fin 3) ℂ) (i j a b : Fin 3) :
    quartetJ V j i a b = -quartetJ V i j a b := by
  unfold quartetJ
  have hs : V j a * V i b * star (V j b) * star (V i a) =
      star (V i a * V j b * star (V i b) * star (V j a)) := by
    simp only [star_mul', star_star]; ring
  rw [hs, Complex.star_def, Complex.conj_im]

private lemma quartetJ_swap_col (V : Matrix (Fin 3) (Fin 3) ℂ) (i j a b : Fin 3) :
    quartetJ V i j b a = -quartetJ V i j a b := by
  unfold quartetJ
  have hs : V i b * V j a * star (V i a) * star (V j b) =
      star (V i a * V j b * star (V i b) * star (V j a)) := by
    simp only [star_mul', star_star]; ring
  rw [hs, Complex.star_def, Complex.conj_im]

private lemma quartetJ_self_row (V : Matrix (Fin 3) (Fin 3) ℂ) (i a b : Fin 3) :
    quartetJ V i i a b = 0 := by
  unfold quartetJ
  have hr : V i a * V i b * star (V i b) * star (V i a) =
      ((‖V i a‖ ^ 2 * ‖V i b‖ ^ 2 : ℝ) : ℂ) := by
    calc V i a * V i b * star (V i b) * star (V i a)
        = (V i a * star (V i a)) * (V i b * star (V i b)) := by ring
      _ = ((‖V i a‖ ^ 2 * ‖V i b‖ ^ 2 : ℝ) : ℂ) := by
            rw [c_mul_conj_eq_norm_sq, c_mul_conj_eq_norm_sq, Complex.ofReal_mul]
  rw [hr, Complex.ofReal_im]

private lemma quartetJ_self_col (V : Matrix (Fin 3) (Fin 3) ℂ) (i j a : Fin 3) :
    quartetJ V i j a a = 0 := by
  unfold quartetJ
  have hr : V i a * V j a * star (V i a) * star (V j a) =
      ((‖V i a‖ ^ 2 * ‖V j a‖ ^ 2 : ℝ) : ℂ) := by
    calc V i a * V j a * star (V i a) * star (V j a)
        = (V i a * star (V i a)) * (V j a * star (V j a)) := by ring
      _ = ((‖V i a‖ ^ 2 * ‖V j a‖ ^ 2 : ℝ) : ℂ) := by
            rw [c_mul_conj_eq_norm_sq, c_mul_conj_eq_norm_sq, Complex.ofReal_mul]
  rw [hr, Complex.ofReal_im]

private lemma unitarity_triangle_and_jarlskog_9_quartets :
    (∀ V : Matrix (Fin 3) (Fin 3) ℂ, V * Vᴴ = 1 → Vᴴ * V = 1 →
      (∀ a b : Fin 3, a ≠ b →
        triEdge V a b 0 + triEdge V a b 1 + triEdge V a b 2 = 0) ∧
      (V 0 0 * star (V 0 2) + V 1 0 * star (V 1 2) + V 2 0 * star (V 2 2) = 0) ∧
      (∀ i j a b : Fin 3,
        quartetJ V i (cycNext3 i) a (cycNext3 a) =
          quartetJ V j (cycNext3 j) b (cycNext3 b)) ∧
      (∀ a i : Fin 3,
        (triEdge V a (cycNext3 a) i * star (triEdge V a (cycNext3 a) (cycNext3 i))).im =
          quartetJ V 0 1 0 1) ∧
      ((triEdge V 0 2 1 * star (triEdge V 0 2 0)).im = quartetJ V 0 1 0 1 ∧
       (triEdge V 0 2 2 * star (triEdge V 0 2 1)).im = quartetJ V 0 1 0 1 ∧
       (triEdge V 0 2 0 * star (triEdge V 0 2 2)).im = quartetJ V 0 1 0 1)) ∧
    ((∀ i a : Fin 3,
        quartetJ Z5AnarchyDW45EscapeAndBlochHorizonNoGo.U_PMNS_wit i (cycNext3 i) a (cycNext3 a) =
          16 / 225) ∧
      (triEdge Z5AnarchyDW45EscapeAndBlochHorizonNoGo.U_PMNS_wit 0 2 1 *
        star (triEdge Z5AnarchyDW45EscapeAndBlochHorizonNoGo.U_PMNS_wit 0 2 0)).im = 16 / 225) := by
  have hgen : ∀ V : Matrix (Fin 3) (Fin 3) ℂ, V * Vᴴ = 1 → Vᴴ * V = 1 →
      (∀ a b : Fin 3, a ≠ b →
        triEdge V a b 0 + triEdge V a b 1 + triEdge V a b 2 = 0) ∧
      (V 0 0 * star (V 0 2) + V 1 0 * star (V 1 2) + V 2 0 * star (V 2 2) = 0) ∧
      (∀ i j a b : Fin 3,
        quartetJ V i (cycNext3 i) a (cycNext3 a) =
          quartetJ V j (cycNext3 j) b (cycNext3 b)) ∧
      (∀ a i : Fin 3,
        (triEdge V a (cycNext3 a) i * star (triEdge V a (cycNext3 a) (cycNext3 i))).im =
          quartetJ V 0 1 0 1) ∧
      ((triEdge V 0 2 1 * star (triEdge V 0 2 0)).im = quartetJ V 0 1 0 1 ∧
       (triEdge V 0 2 2 * star (triEdge V 0 2 1)).im = quartetJ V 0 1 0 1 ∧
       (triEdge V 0 2 0 * star (triEdge V 0 2 2)).im = quartetJ V 0 1 0 1) := by
    intro V hVV hVVH
    have htri : ∀ a b : Fin 3, a ≠ b →
        triEdge V a b 0 + triEdge V a b 1 + triEdge V a b 2 = 0 := by
      intro a b hab
      have hba := congrFun (congrFun hVVH b) a
      rw [Matrix.mul_apply, Matrix.one_apply_ne (Ne.symm hab)] at hba
      simp only [Matrix.conjTranspose_apply, Fin.sum_univ_three] at hba
      unfold triEdge
      linear_combination hba
    have htri02 : V 0 0 * star (V 0 2) + V 1 0 * star (V 1 2) + V 2 0 * star (V 2 2) = 0 :=
      htri 0 2 (by decide)
    have hrow_sum : ∀ i a b : Fin 3, a ≠ b →
        quartetJ V i 0 a b + quartetJ V i 1 a b + quartetJ V i 2 a b = 0 := by
      intro i a b hab
      have hba := htri b a hab.symm
      have hmul : V i a * star (V i b) * (triEdge V b a 0 + triEdge V b a 1 + triEdge V b a 2) = 0 := by
        rw [hba, mul_zero]
      have him := congrArg Complex.im hmul
      rw [Complex.zero_im] at him
      have hexp : V i a * star (V i b) * (triEdge V b a 0 + triEdge V b a 1 + triEdge V b a 2) =
          (V i a * V 0 b * star (V i b) * star (V 0 a)) +
          (V i a * V 1 b * star (V i b) * star (V 1 a)) +
          (V i a * V 2 b * star (V i b) * star (V 2 a)) := by
        unfold triEdge; ring
      rw [hexp, Complex.add_im, Complex.add_im] at him
      exact him
    have hcol_sum : ∀ i j a : Fin 3, i ≠ j →
        quartetJ V i j a 0 + quartetJ V i j a 1 + quartetJ V i j a 2 = 0 := by
      intro i j a hij
      have hji := congrFun (congrFun hVV j) i
      rw [Matrix.mul_apply, Matrix.one_apply_ne (Ne.symm hij)] at hji
      simp only [Matrix.conjTranspose_apply, Fin.sum_univ_three] at hji
      have hmul : V i a * star (V j a) *
          (V j 0 * star (V i 0) + V j 1 * star (V i 1) + V j 2 * star (V i 2)) = 0 := by
        rw [hji, mul_zero]
      have him := congrArg Complex.im hmul
      rw [Complex.zero_im] at him
      have hexp : V i a * star (V j a) *
          (V j 0 * star (V i 0) + V j 1 * star (V i 1) + V j 2 * star (V i 2)) =
          (V i a * V j 0 * star (V i 0) * star (V j a)) +
          (V i a * V j 1 * star (V i 1) * star (V j a)) +
          (V i a * V j 2 * star (V i 2) * star (V j a)) := by ring
      rw [hexp, Complex.add_im, Complex.add_im] at him
      exact him
    have hrow_eq : ∀ i a b : Fin 3, a ≠ b →
        quartetJ V i (cycNext3 i) a b = quartetJ V 0 1 a b := by
      intro i a b hab
      have hs0 := hrow_sum 0 a b hab
      have hs1 := hrow_sum 1 a b hab
      rw [quartetJ_self_row] at hs0 hs1
      have h02 : quartetJ V 2 0 a b = quartetJ V 0 1 a b := by
        rw [quartetJ_swap_row V 0 2 a b]; linarith
      have h12 : quartetJ V 1 2 a b = quartetJ V 0 1 a b := by
        rw [quartetJ_swap_row V 0 1 a b] at hs1; linarith
      rcases fin3_cases i with rfl | rfl | rfl
      · rfl
      · exact h12
      · exact h02
    have hcol_eq : ∀ a : Fin 3,
        quartetJ V 0 1 a (cycNext3 a) = quartetJ V 0 1 0 1 := by
      intro a
      have hc0 := hcol_sum 0 1 0 (by decide)
      have hc1 := hcol_sum 0 1 1 (by decide)
      rw [quartetJ_self_col] at hc0 hc1
      have h20 : quartetJ V 0 1 2 0 = quartetJ V 0 1 0 1 := by
        rw [quartetJ_swap_col V 0 1 0 2]; linarith
      have h12 : quartetJ V 0 1 1 2 = quartetJ V 0 1 0 1 := by
        rw [quartetJ_swap_col V 0 1 0 1] at hc1; linarith
      rcases fin3_cases a with rfl | rfl | rfl
      · rfl
      · exact h12
      · exact h20
    have h9 : ∀ i j a b : Fin 3,
        quartetJ V i (cycNext3 i) a (cycNext3 a) =
          quartetJ V j (cycNext3 j) b (cycNext3 b) := by
      have ha_ne : ∀ x : Fin 3, x ≠ cycNext3 x := by
        intro x; rcases fin3_cases x with rfl | rfl | rfl <;> decide
      intro i j a b
      rw [hrow_eq i a (cycNext3 a) (ha_ne a), hcol_eq a,
        hrow_eq j b (cycNext3 b) (ha_ne b), hcol_eq b]
    have harea1 : ∀ a i : Fin 3,
        (triEdge V a (cycNext3 a) i * star (triEdge V a (cycNext3 a) (cycNext3 i))).im =
          quartetJ V 0 1 0 1 := by
      intro a i
      have hexp : triEdge V a (cycNext3 a) i * star (triEdge V a (cycNext3 a) (cycNext3 i)) =
          V i a * V (cycNext3 i) (cycNext3 a) *
            star (V i (cycNext3 a)) * star (V (cycNext3 i) a) := by
        unfold triEdge
        simp only [star_mul', star_star]
        ring
      rw [hexp]
      exact h9 i 0 a 0
    have h02_10 : (triEdge V 0 2 1 * star (triEdge V 0 2 0)).im = quartetJ V 0 1 0 1 := by
      have hexp : triEdge V 0 2 1 * star (triEdge V 0 2 0) =
          V 0 2 * V 1 0 * star (V 0 0) * star (V 1 2) := by
        unfold triEdge; simp only [star_mul', star_star]; ring
      rw [hexp]
      change quartetJ V 0 1 2 0 = quartetJ V 0 1 0 1
      exact h9 0 0 2 0
    have h02_21 : (triEdge V 0 2 2 * star (triEdge V 0 2 1)).im = quartetJ V 0 1 0 1 := by
      have hexp : triEdge V 0 2 2 * star (triEdge V 0 2 1) =
          V 1 2 * V 2 0 * star (V 1 0) * star (V 2 2) := by
        unfold triEdge; simp only [star_mul', star_star]; ring
      rw [hexp]
      change quartetJ V 1 2 2 0 = quartetJ V 0 1 0 1
      exact h9 1 0 2 0
    have h02_02 : (triEdge V 0 2 0 * star (triEdge V 0 2 2)).im = quartetJ V 0 1 0 1 := by
      have hexp : triEdge V 0 2 0 * star (triEdge V 0 2 2) =
          V 2 2 * V 0 0 * star (V 2 0) * star (V 0 2) := by
        unfold triEdge; simp only [star_mul', star_star]; ring
      rw [hexp]
      change quartetJ V 2 0 2 0 = quartetJ V 0 1 0 1
      exact h9 2 0 2 0
    exact ⟨htri, htri02, h9, harea1, ⟨h02_10, h02_21, h02_02⟩⟩
  have hPMNS :=
    Z5AnarchyDW45EscapeAndBlochHorizonNoGo.Z5_SU5Anarchy_E10H5_PMNS_And_Tradeoffs.2.2.2.1.2.2.2.2
  have hgP := hgen Z5AnarchyDW45EscapeAndBlochHorizonNoGo.U_PMNS_wit hPMNS.1.1 hPMNS.1.2
  have hJ01 : quartetJ Z5AnarchyDW45EscapeAndBlochHorizonNoGo.U_PMNS_wit 0 1 0 1 = 16 / 225 := by
    have h0112 : quartetJ Z5AnarchyDW45EscapeAndBlochHorizonNoGo.U_PMNS_wit 0 1 1 2 = 16 / 225 :=
      hPMNS.2.2.1
    have heq := hgP.2.2.1 0 0 0 1
    change quartetJ Z5AnarchyDW45EscapeAndBlochHorizonNoGo.U_PMNS_wit 0 1 0 1 =
      quartetJ Z5AnarchyDW45EscapeAndBlochHorizonNoGo.U_PMNS_wit 0 1 1 2 at heq
    exact heq.trans h0112
  refine ⟨hgen, ⟨fun i a => ?_, ?_⟩⟩
  · rw [hgP.2.2.1 i 0 a 0]
    exact hJ01
  · rw [hgP.2.2.2.2.1, hJ01]

private lemma typeI_seesaw_2x2_eigenvalues_and_bound (mD MR : ℝ) :
    (seesawEigPos mD MR + seesawEigNeg mD MR = MR ∧
     seesawEigPos mD MR * seesawEigNeg mD MR = -(mD ^ 2) ∧
     seesawEigPos mD MR ^ 2 - MR * seesawEigPos mD MR - mD ^ 2 = 0 ∧
     seesawEigNeg mD MR ^ 2 - MR * seesawEigNeg mD MR - mD ^ 2 = 0 ∧
     seesaw2 mD MR *ᵥ ![mD, seesawEigPos mD MR] =
       seesawEigPos mD MR • ![mD, seesawEigPos mD MR] ∧
     seesaw2 mD MR *ᵥ ![mD, seesawEigNeg mD MR] =
       seesawEigNeg mD MR • ![mD, seesawEigNeg mD MR] ∧
     ![mD, seesawEigPos mD MR] ⬝ᵥ ![mD, seesawEigNeg mD MR] = 0) ∧
    (0 < MR → mD ≠ 0 →
      seesawEigNeg mD MR = -(2 * mD ^ 2 / (MR + seesawDisc mD MR)) ∧
      seesawEigNeg mD MR < 0 ∧
      |seesawEigNeg mD MR| = 2 * mD ^ 2 / (MR + seesawDisc mD MR) ∧
      |seesawEigNeg mD MR| < mD ^ 2 / MR) ∧
    (mD ≠ 0 →
      Tendsto (fun M : ℝ => M * |seesawEigNeg mD M|) atTop (𝓝 (mD ^ 2)) ∧
      Tendsto (fun M : ℝ => |seesawEigNeg mD M|) atTop (𝓝 0) ∧
      Tendsto (fun M : ℝ => seesawEigPos mD M / M) atTop (𝓝 1)) := by
  have hD_sq : seesawDisc mD MR ^ 2 = MR ^ 2 + 4 * mD ^ 2 := by
    unfold seesawDisc
    exact Real.sq_sqrt (by positivity)
  have hsum : seesawEigPos mD MR + seesawEigNeg mD MR = MR := by
    unfold seesawEigPos seesawEigNeg; ring
  have hprod : seesawEigPos mD MR * seesawEigNeg mD MR = -(mD ^ 2) := by
    unfold seesawEigPos seesawEigNeg
    linear_combination -(1 / 4 : ℝ) * hD_sq
  have hchP : seesawEigPos mD MR ^ 2 - MR * seesawEigPos mD MR - mD ^ 2 = 0 := by
    unfold seesawEigPos
    linear_combination (1 / 4 : ℝ) * hD_sq
  have hchN : seesawEigNeg mD MR ^ 2 - MR * seesawEigNeg mD MR - mD ^ 2 = 0 := by
    unfold seesawEigNeg
    linear_combination (1 / 4 : ℝ) * hD_sq
  have hevP : seesaw2 mD MR *ᵥ ![mD, seesawEigPos mD MR] =
      seesawEigPos mD MR • ![mD, seesawEigPos mD MR] := by
    ext i
    rcases fin2_cases i with rfl | rfl
    · simp [seesaw2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · simp [seesaw2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linarith
  have hevN : seesaw2 mD MR *ᵥ ![mD, seesawEigNeg mD MR] =
      seesawEigNeg mD MR • ![mD, seesawEigNeg mD MR] := by
    ext i
    rcases fin2_cases i with rfl | rfl
    · simp [seesaw2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · simp [seesaw2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linarith
  have horth : ![mD, seesawEigPos mD MR] ⬝ᵥ ![mD, seesawEigNeg mD MR] = 0 := by
    simp [dotProduct, Fin.sum_univ_two]
    linarith
  have hbound : ∀ M : ℝ, 0 < M → mD ≠ 0 →
      seesawEigNeg mD M = -(2 * mD ^ 2 / (M + seesawDisc mD M)) ∧
      seesawEigNeg mD M < 0 ∧
      |seesawEigNeg mD M| = 2 * mD ^ 2 / (M + seesawDisc mD M) ∧
      |seesawEigNeg mD M| < mD ^ 2 / M := by
    intro M hM hmD
    have hD_sqM : seesawDisc mD M ^ 2 = M ^ 2 + 4 * mD ^ 2 := by
      unfold seesawDisc; exact Real.sq_sqrt (by positivity)
    have hD_pos : 0 < seesawDisc mD M := Real.sqrt_pos.mpr (by positivity)
    have hM_lt_D : M < seesawDisc mD M := by
      have hmD2 : 0 < 4 * mD ^ 2 := by positivity
      by_contra hle
      push Not at hle
      nlinarith
    have hden_gt : 2 * M < M + seesawDisc mD M := by linarith
    have hden_pos : 0 < M + seesawDisc mD M := by linarith
    have hneg_eq : seesawEigNeg mD M = -(2 * mD ^ 2 / (M + seesawDisc mD M)) := by
      unfold seesawEigNeg
      field_simp [hden_pos.ne']
      linear_combination -hD_sqM
    have hneg_lt : seesawEigNeg mD M < 0 := by
      rw [hneg_eq]
      have hm2_pos : 0 < 2 * mD ^ 2 := by positivity
      exact neg_neg_of_pos (div_pos hm2_pos hden_pos)
    have habs_eq : |seesawEigNeg mD M| = 2 * mD ^ 2 / (M + seesawDisc mD M) := by
      rw [abs_of_neg hneg_lt, hneg_eq, neg_neg]
    have hlt_bd : |seesawEigNeg mD M| < mD ^ 2 / M := by
      rw [habs_eq]
      have hm2_pos : 0 < 2 * mD ^ 2 := by positivity
      calc 2 * mD ^ 2 / (M + seesawDisc mD M)
          < 2 * mD ^ 2 / (2 * M) := div_lt_div_of_pos_left hm2_pos (by positivity) hden_gt
        _ = mD ^ 2 / M := by field_simp [hM.ne']
    exact ⟨hneg_eq, hneg_lt, habs_eq, hlt_bd⟩
  refine ⟨⟨hsum, hprod, hchP, hchN, hevP, hevN, horth⟩, hbound MR, fun hmD => ?_⟩
  have hsqrt_lim : Tendsto (fun M : ℝ => Real.sqrt (1 + 4 * mD ^ 2 / M ^ 2)) atTop (𝓝 1) := by
    have hinv2 : Tendsto (fun M : ℝ => 4 * mD ^ 2 / M ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    have h1 : Tendsto (fun M : ℝ => 1 + 4 * mD ^ 2 / M ^ 2) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hinv2
    rw [add_zero] at h1
    have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp h1
    rw [Real.sqrt_one] at hsq
    exact hsq
  have hdisc_div : ∀ M : ℝ, 0 < M →
      seesawDisc mD M = M * Real.sqrt (1 + 4 * mD ^ 2 / M ^ 2) := by
    intro M hM
    unfold seesawDisc
    have hfac : M ^ 2 + 4 * mD ^ 2 = M ^ 2 * (1 + 4 * mD ^ 2 / M ^ 2) := by
      field_simp [hM.ne']
    rw [hfac, Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM.le]
  have hM_abs : Tendsto (fun M : ℝ => M * |seesawEigNeg mD M|) atTop (𝓝 (mD ^ 2)) := by
    have hden_lim : Tendsto (fun M : ℝ => 1 + Real.sqrt (1 + 4 * mD ^ 2 / M ^ 2))
        atTop (𝓝 (1 + 1)) := tendsto_const_nhds.add hsqrt_lim
    have hq_lim : Tendsto (fun M : ℝ => 2 * mD ^ 2 / (1 + Real.sqrt (1 + 4 * mD ^ 2 / M ^ 2)))
        atTop (𝓝 (2 * mD ^ 2 / (1 + 1))) :=
      tendsto_const_nhds.div hden_lim (by norm_num)
    have hq_eq : 2 * mD ^ 2 / (1 + 1 : ℝ) = mD ^ 2 := by ring
    rw [hq_eq] at hq_lim
    refine hq_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    rw [(hbound M hM hmD).2.2.1, hdisc_div M hM]
    have hpos_r : 0 < 1 + Real.sqrt (1 + 4 * mD ^ 2 / M ^ 2) := by positivity
    field_simp [hM.ne', hpos_r.ne']
  have habs_zero : Tendsto (fun M : ℝ => |seesawEigNeg mD M|) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun M : ℝ => (M * |seesawEigNeg mD M|) / M) atTop (𝓝 0) :=
      hM_abs.div_atTop tendsto_id
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    field_simp [hM.ne']
  have hpos_one : Tendsto (fun M : ℝ => seesawEigPos mD M / M) atTop (𝓝 1) := by
    have hlim : Tendsto (fun M : ℝ => (1 + Real.sqrt (1 + 4 * mD ^ 2 / M ^ 2)) / 2)
        atTop (𝓝 ((1 + 1) / 2)) :=
      (tendsto_const_nhds.add hsqrt_lim).div_const 2
    have h1eq : (1 + 1 : ℝ) / 2 = 1 := by norm_num
    rw [h1eq] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    unfold seesawEigPos
    rw [hdisc_div M hM]
    field_simp [hM.ne']
  exact ⟨hM_abs, habs_zero, hpos_one⟩

/-- **Headline Theorem 3 (`GenerationsAndMixing_KMCount_2x2ZeroCP_9QuartetJarlskog_And_TypeISeesaw_CRY157`, `CRY-157`, `shape, not a result`):**
Bundles:
1. Kobayashi-Maskawa parameter count `N^2 - (2 N - 1) = (N - 1)^2 = N(N-1)/2 + (N-1)(N-2)/2`
   (`0` CP phases for `N = 1, 2`; `1` for `N = 3`; `3` for `N = 4`);
2. Unconditional `2 x 2` unitary rephasing into real `SO(2)` (`J_2 = 0`, `Tr([A, B]^3) = 0`),
   contrasted against `N = 3` (`U_PMNS_wit` `16/225 != 0` and `w_0 * CP`);
3. `3 x 3` unitarity triangle closure, `9`-quartet Jarlskog invariance, and cyclic complex
   cross-product identity `(triEdge V a (cycNext3 a) i * star (triEdge V a (cycNext3 a) (cycNext3 i))).im = J`
   (evaluated at `16/225` on `U_PMNS_wit`);
4. Exact `2 x 2` Type-I seesaw eigenvalues, orthogonal eigenvectors, sharp bound `|lam_-| < m_D^2 / M_R`,
   and asymptotics `M_R |lam_-| -> m_D^2`, wired to `ThreeGenerations`, `Z5Z6OrbifoldAndNelsonBarrCP`,
   `E10Symmetric126YukawaAndPetersonSupertrace`, and `NonDegenerateDTFlavorNoGoAndUnitaryPageCurve`.

Honest limits (`open_class: "limit"`): `CRY-346..351` (exact mass ratios and mixing angles/phases)
and `CRY-358` (dynamical orbifold selection and dynamical `(2, 2)` `O(eps)` lift) remain open. -/
theorem GenerationsAndMixing_KMCount_2x2ZeroCP_9QuartetJarlskog_And_TypeISeesaw_CRY157 :
    ((∀ N : ℕ, 1 ≤ N →
        N ^ 2 - (2 * N - 1) = kmTotalParams N ∧
        kmTotalParams N = kmEulerAngles N + kmCPPhases N) ∧
      kmCPPhases 2 = 0 ∧ kmCPPhases 3 = 1) ∧
    ((∀ U : Matrix (Fin 2) (Fin 2) ℂ, Uᴴ * U = 1 →
        let DL := Matrix.diagonal (rephase2L U)
        let DR := Matrix.diagonal (rephase2R U)
        let R := DL * U * DR
        (∀ i j : Fin 2, (R i j).im = 0) ∧
        Rᵀ * R = 1 ∧ R.det = 1 ∧
        (U 0 0 * U 1 1 * star (U 0 1) * star (U 1 0)).im = 0) ∧
      (∀ A B : Matrix (Fin 2) (Fin 2) ℂ, Matrix.trace ((A * B - B * A) ^ 3) = 0) ∧
      (Z5AnarchyDW45EscapeAndBlochHorizonNoGo.U_PMNS_wit 0 1 *
        Z5AnarchyDW45EscapeAndBlochHorizonNoGo.U_PMNS_wit 1 2 *
        star (Z5AnarchyDW45EscapeAndBlochHorizonNoGo.U_PMNS_wit 0 2) *
        star (Z5AnarchyDW45EscapeAndBlochHorizonNoGo.U_PMNS_wit 1 1)).im = 16 / 225 ∧
      Z5Z6OrbifoldAndNelsonBarrCP.jarlskogJ
        (Z5Z6OrbifoldAndNelsonBarrCP.yukawaUpC 1 (1 / 2)
          Z5Z6OrbifoldAndNelsonBarrCP.v_u_witness)
        (Z5Z6OrbifoldAndNelsonBarrCP.yukawaDownC 1 (1 / 2)
          Z5Z6OrbifoldAndNelsonBarrCP.v_d_gauss) ≠ 0) ∧
    ((∀ V : Matrix (Fin 3) (Fin 3) ℂ, V * Vᴴ = 1 → Vᴴ * V = 1 →
        (∀ a b : Fin 3, a ≠ b → triEdge V a b 0 + triEdge V a b 1 + triEdge V a b 2 = 0) ∧
        (∀ i j a b : Fin 3,
          quartetJ V i (cycNext3 i) a (cycNext3 a) =
            quartetJ V j (cycNext3 j) b (cycNext3 b)) ∧
        (∀ a i : Fin 3,
          (triEdge V a (cycNext3 a) i * star (triEdge V a (cycNext3 a) (cycNext3 i))).im =
            quartetJ V 0 1 0 1)) ∧
      (∀ i a : Fin 3,
        quartetJ Z5AnarchyDW45EscapeAndBlochHorizonNoGo.U_PMNS_wit i (cycNext3 i) a (cycNext3 a) =
          16 / 225)) ∧
    (∀ mD MR : ℝ,
      (seesawEigPos mD MR + seesawEigNeg mD MR = MR ∧
       seesawEigPos mD MR * seesawEigNeg mD MR = -(mD ^ 2) ∧
       seesaw2 mD MR *ᵥ ![mD, seesawEigPos mD MR] =
         seesawEigPos mD MR • ![mD, seesawEigPos mD MR] ∧
       seesaw2 mD MR *ᵥ ![mD, seesawEigNeg mD MR] =
         seesawEigNeg mD MR • ![mD, seesawEigNeg mD MR] ∧
       ![mD, seesawEigPos mD MR] ⬝ᵥ ![mD, seesawEigNeg mD MR] = 0) ∧
      (0 < MR → mD ≠ 0 →
        |seesawEigNeg mD MR| = 2 * mD ^ 2 / (MR + seesawDisc mD MR) ∧
        |seesawEigNeg mD MR| < mD ^ 2 / MR) ∧
      (mD ≠ 0 →
        Tendsto (fun M : ℝ => M * |seesawEigNeg mD M|) atTop (𝓝 (mD ^ 2)))) ∧
    ((StandardModelBase.e8Roots.filter
        (fun r => decide (WebMotion.pair8 ThreeGenerations.omega6 r = 1))).length = 48 ∧
      (StandardModelBase.e8Roots.filter
        (fun r => decide (WebMotion.pair8 ThreeGenerations.omega6 r = -3))).length = 16 ∧
      (∀ r1 ∈ StandardModelBase.copyList4, ∀ r2 ∈ StandardModelBase.copyList4,
        ∀ h ∈ ThreeGenerations.higgs24_TG, r1 + (-r2) + h ≠ 0) ∧
      (∀ r ∈ EdgeAxes.copy1, ∃ r2 ∈ EdgeAxes.copy2,
        Z5Z6OrbifoldAndNelsonBarrCP.wA4 (ThreeGenerations.embed10 r) =
          ThreeGenerations.embed10 r2) ∧
      (E10Symmetric126YukawaAndPetersonSupertrace.GJ126_Prop ∧
        E10Symmetric126YukawaAndPetersonSupertrace.GJ10_Prop ∧
        (3 : ℚ) / (-1 : ℚ) = -3) ∧
      (NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.fnMatZ7 = !![2, 3, 1; 3, 1, 3; 1, 3, 0] ∧
        ∀ (M : ℕ) (_hM : 2 ≤ M) (w : Fin 3 → ZMod M) (h_f h_M q : ZMod M) (_hq : q ≠ 0)
          (n_f n_R : Fin 3 → ℤ)
          (_hf : ∀ i : Fin 3, (n_f i : ZMod M) * q = -(2 * w i + h_f))
          (_hR : ∀ i : Fin 3, (n_R i : ZMod M) * q = -(2 * w i + h_M)),
          (∃ i j : Fin 3, ¬ (n_f i ≡ n_f j [ZMOD (addOrderOf q : ℤ)])) →
          ¬ ∃ c_f c_R : ℤ, ∀ i : Fin 3, n_R i - c_R = 2 * (n_f i - c_f))) := by
  have hKM := kobayashiMaskawa_parameter_counting
  have h2 := unitary2x2_rephasing_to_SO2_and_zero_CP
  have h3 := unitarity_triangle_and_jarlskog_9_quartets
  have h3g := ThreeGenerations.E8_v5_three_plus_one_split
  have hC4 := ThreeGenerations.E8_Copy4_Decoupling_NoGo_And_E10_Escape
  have hZ5 := Z5Z6OrbifoldAndNelsonBarrCP.Z5Z6Orbifold_DoubletTriplet_GSAxion_And_CrystalNelsonBarrCP.{0, 0}
  have h126 := E10Symmetric126YukawaAndPetersonSupertrace.E10_Symmetric126_Rank1_GeorgiJarlskogMinus3_And_SeesawSeparation
  have hFN := NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Z6xZ7_A2_flavon_3scale_FN_and_L1L4_alignment
  refine ⟨⟨hKM.1, hKM.2.2.1.2.2, hKM.2.2.2.1.2.2⟩,
    ⟨fun U hU =>
      let res := h2.1 U hU
      ⟨res.2.2.2.2.2.2.2.1, res.2.2.2.2.2.2.2.2.1, res.2.2.2.2.2.2.2.2.2.1,
       res.2.2.2.2.2.2.2.2.2.2.2⟩,
     h2.2.1, h2.2.2.1, h2.2.2.2⟩,
    ⟨fun V hV1 hV2 =>
      let res := h3.1 V hV1 hV2
      ⟨res.1, res.2.2.1, res.2.2.2.1⟩,
     h3.2.1⟩,
    fun mD MR =>
      let res := typeI_seesaw_2x2_eigenvalues_and_bound mD MR
      ⟨⟨res.1.1, res.1.2.1, res.1.2.2.2.2.1, res.1.2.2.2.2.2.1, res.1.2.2.2.2.2.2⟩,
       fun hMR hmD => ⟨(res.2.1 hMR hmD).2.2.1, (res.2.1 hMR hmD).2.2.2⟩,
       fun hmD => (res.2.2 hmD).1⟩,
    ⟨h3g.2.2.2.1, h3g.2.2.2.2.2.1, hC4.2.2.1.1, hZ5.1.2.2.2.2.2.2.2.1,
     ⟨h126.2.2.1.2.1, h126.2.2.1.2.2.1, h126.2.2.1.2.2.2.1⟩,
     ⟨hFN.2.2.2.2.1, fun M hM w hf hM' q hq nf nR hnf hnR =>
       (NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.abelian_seesaw_quad_nogo M hM w hf hM' q hq nf nR hnf hnR).2.2.2⟩⟩⟩


/-! ## §4 Measurement (`CRY-181`, open) and Fine-Structure Constant (`CRY-152`, open) -/

/-! ### §4a `E_8` `copy1` Pointer Quartet `{|nu>, |e>, |u>, |d>}` & Quantum Darwinism Plateau (`CRY-181`, open) -/

/-- Exact indices `(15, 14, 8, 6)` of `{|nu>, |e>, |u>, |d>}` (color `0` for `u, d`) inside
`Copy1GaugeAlgebra.copy1Root`. -/
def copy1QuartetIdx : Fin 4 → Fin 16 := ![15, 14, 8, 6]

/-- The `4` `E_8` `copy1` pointer roots `(|nu>, |e>, |u>, |d>)`. -/
def copy1QuartetRoot (k : Fin 4) : Fin 8 → ℤ :=
  Copy1GaugeAlgebra.copy1Root (copy1QuartetIdx k)

/-- Orthonormal pointer kets in the `ℂ^16` `copy1` Hilbert space (`Fin 16 -> ℂ`). -/
noncomputable def copy1Ket (k : Fin 4) : Fin 16 → ℂ :=
  (Pi.single (copy1QuartetIdx k) (1 : ℂ) : Fin 16 → ℂ)

/-- Tensor-product `m`-copy environment branch vector `|k>^{otimes m}` on `(Fin m -> αE) -> ℂ`. -/
noncomputable def prodKet {d : ℕ} {αE : Type} (ketE : Fin d → αE → ℂ) (m : ℕ) (k : Fin d) :
    (Fin m → αE) → ℂ :=
  fun f => ∏ i : Fin m, ketE k (f i)

/-- Pure-branching CNOT/GHZ tripartite pointer state `sum_k c_k |k>_S |k>^{otimes m}_F |k>^{otimes r}_R`. -/
noncomputable def ghzBranchVec {d : ℕ} {αS αE : Type}
    (ketS : Fin d → αS → ℂ) (ketE : Fin d → αE → ℂ) (c : Fin d → ℂ) (m r : ℕ) :
    (αS × (Fin m → αE)) × (Fin r → αE) → ℂ :=
  fun p => ∑ k : Fin d, c k * ketS k p.1.1 * prodKet ketE m k p.1.2 * prodKet ketE r k p.2

private lemma copy1Quartet_mem_and_charges_chk :
    (∀ k : Fin 4, copy1QuartetRoot k ∈ EdgeAxes.copy1 ∧
      copy1QuartetRoot k ∈ StandardModelBase.e8Roots) ∧
    (EdgeAxes.twoT3 (copy1QuartetRoot 0) = 1 ∧ EdgeAxes.sixY (copy1QuartetRoot 0) = -3 ∧
      EdgeAxes.c2Col (copy1QuartetRoot 0) = 0) ∧
    (EdgeAxes.twoT3 (copy1QuartetRoot 1) = -1 ∧ EdgeAxes.sixY (copy1QuartetRoot 1) = -3 ∧
      EdgeAxes.c2Col (copy1QuartetRoot 1) = 0) ∧
    (EdgeAxes.twoT3 (copy1QuartetRoot 2) = 1 ∧ EdgeAxes.sixY (copy1QuartetRoot 2) = 1 ∧
      EdgeAxes.c2Col (copy1QuartetRoot 2) ≠ 0) ∧
    (EdgeAxes.twoT3 (copy1QuartetRoot 3) = -1 ∧ EdgeAxes.sixY (copy1QuartetRoot 3) = 1 ∧
      EdgeAxes.c2Col (copy1QuartetRoot 3) ≠ 0) ∧
    (∀ j k : Fin 4, copy1QuartetIdx j = copy1QuartetIdx k ↔ j = k) := by
  decide +kernel

private lemma copy1Quartet_charges_and_casimirs :
    (∀ k : Fin 4, copy1QuartetRoot k ∈ EdgeAxes.copy1 ∧
      copy1QuartetRoot k ∈ StandardModelBase.e8Roots) ∧
    (GaugeAnomaliesAndChirality.qT3L (copy1QuartetRoot 0),
      GaugeAnomaliesAndChirality.qY (copy1QuartetRoot 0),
      WeinbergAngle.qEM (copy1QuartetRoot 0)) = (1 / 2, -1 / 2, 0) ∧
    (GaugeAnomaliesAndChirality.qT3L (copy1QuartetRoot 1),
      GaugeAnomaliesAndChirality.qY (copy1QuartetRoot 1),
      WeinbergAngle.qEM (copy1QuartetRoot 1)) = (-1 / 2, -1 / 2, -1) ∧
    (GaugeAnomaliesAndChirality.qT3L (copy1QuartetRoot 2),
      GaugeAnomaliesAndChirality.qY (copy1QuartetRoot 2),
      WeinbergAngle.qEM (copy1QuartetRoot 2)) = (1 / 2, 1 / 6, 2 / 3) ∧
    (GaugeAnomaliesAndChirality.qT3L (copy1QuartetRoot 3),
      GaugeAnomaliesAndChirality.qY (copy1QuartetRoot 3),
      WeinbergAngle.qEM (copy1QuartetRoot 3)) = (-1 / 2, 1 / 6, -1 / 3) ∧
    (∀ j k : Fin 4, j ≠ k →
      (GaugeAnomaliesAndChirality.qT3L (copy1QuartetRoot j),
        GaugeAnomaliesAndChirality.qY (copy1QuartetRoot j),
        WeinbergAngle.qEM (copy1QuartetRoot j)) ≠
      (GaugeAnomaliesAndChirality.qT3L (copy1QuartetRoot k),
        GaugeAnomaliesAndChirality.qY (copy1QuartetRoot k),
        WeinbergAngle.qEM (copy1QuartetRoot k))) ∧
    (∀ j k : Fin 4, Core.cInner (copy1Ket j) (copy1Ket k) = if j = k then 1 else 0) ∧
    (let casSU2 := Copy1GaugeAlgebra.T_su2 0 * Copy1GaugeAlgebra.T_su2 0 +
        Copy1GaugeAlgebra.T_su2 1 * Copy1GaugeAlgebra.T_su2 1 +
        Copy1GaugeAlgebra.T_su2 2 * Copy1GaugeAlgebra.T_su2 2
     let casSU3 := ∑ a : Fin 8, Copy1GaugeAlgebra.L_su3 a * Copy1GaugeAlgebra.L_su3 a
     (∀ k : Fin 4, casSU2 *ᵥ copy1Ket k = (3 / 4 : ℂ) • copy1Ket k) ∧
     casSU3 *ᵥ copy1Ket 0 = 0 ∧ casSU3 *ᵥ copy1Ket 1 = 0 ∧
     casSU3 *ᵥ copy1Ket 2 = (4 / 3 : ℂ) • copy1Ket 2 ∧
     casSU3 *ᵥ copy1Ket 3 = (4 / 3 : ℂ) • copy1Ket 3) := by
  rcases copy1Quartet_mem_and_charges_chk with ⟨hmem, h0, h1, h2, h3, hinj⟩
  have hQ_eval : ∀ r : Fin 8 → ℤ, ∀ a b : ℤ,
      EdgeAxes.twoT3 r = a → EdgeAxes.sixY r = b →
      GaugeAnomaliesAndChirality.qT3L r = (a : ℚ) / 2 ∧
      GaugeAnomaliesAndChirality.qY r = (b : ℚ) / 6 ∧
      WeinbergAngle.qEM r = (a : ℚ) / 2 + (b : ℚ) / 6 := by
    intro r a b ha hb
    have ht : GaugeAnomaliesAndChirality.qT3L r = (a : ℚ) / 2 := by
      rw [WeinbergAngle.qT3L_eq_EdgeAxes, ha]
    have hy : GaugeAnomaliesAndChirality.qY r = (b : ℚ) / 6 := by
      rw [WeinbergAngle.qY_eq_EdgeAxes, hb]
    have hq : WeinbergAngle.qEM r = (a : ℚ) / 2 + (b : ℚ) / 6 := by
      rw [WeinbergAngle.qEM, ht, hy]
    exact ⟨ht, hy, hq⟩
  have hc0 : (GaugeAnomaliesAndChirality.qT3L (copy1QuartetRoot 0),
      GaugeAnomaliesAndChirality.qY (copy1QuartetRoot 0),
      WeinbergAngle.qEM (copy1QuartetRoot 0)) = (1 / 2, -1 / 2, 0) := by
    obtain ⟨ht, hy, hq⟩ := hQ_eval _ _ _ h0.1 h0.2.1
    rw [ht, hy, hq]; norm_num
  have hc1 : (GaugeAnomaliesAndChirality.qT3L (copy1QuartetRoot 1),
      GaugeAnomaliesAndChirality.qY (copy1QuartetRoot 1),
      WeinbergAngle.qEM (copy1QuartetRoot 1)) = (-1 / 2, -1 / 2, -1) := by
    obtain ⟨ht, hy, hq⟩ := hQ_eval _ _ _ h1.1 h1.2.1
    rw [ht, hy, hq]; norm_num
  have hc2 : (GaugeAnomaliesAndChirality.qT3L (copy1QuartetRoot 2),
      GaugeAnomaliesAndChirality.qY (copy1QuartetRoot 2),
      WeinbergAngle.qEM (copy1QuartetRoot 2)) = (1 / 2, 1 / 6, 2 / 3) := by
    obtain ⟨ht, hy, hq⟩ := hQ_eval _ _ _ h2.1 h2.2.1
    rw [ht, hy, hq]; norm_num
  have hc3 : (GaugeAnomaliesAndChirality.qT3L (copy1QuartetRoot 3),
      GaugeAnomaliesAndChirality.qY (copy1QuartetRoot 3),
      WeinbergAngle.qEM (copy1QuartetRoot 3)) = (-1 / 2, 1 / 6, -1 / 3) := by
    obtain ⟨ht, hy, hq⟩ := hQ_eval _ _ _ h3.1 h3.2.1
    rw [ht, hy, hq]; norm_num
  have hdist' : ∀ j k : Fin 4, j ≠ k →
      (GaugeAnomaliesAndChirality.qT3L (copy1QuartetRoot j),
        GaugeAnomaliesAndChirality.qY (copy1QuartetRoot j),
        WeinbergAngle.qEM (copy1QuartetRoot j)) ≠
      (GaugeAnomaliesAndChirality.qT3L (copy1QuartetRoot k),
        GaugeAnomaliesAndChirality.qY (copy1QuartetRoot k),
        WeinbergAngle.qEM (copy1QuartetRoot k)) := by
    let qVals : Fin 4 → ℚ × ℚ × ℚ :=
      ![(1 / 2, -1 / 2, 0), (-1 / 2, -1 / 2, -1), (1 / 2, 1 / 6, 2 / 3), (-1 / 2, 1 / 6, -1 / 3)]
    have hq_eq : ∀ i : Fin 4,
        (GaugeAnomaliesAndChirality.qT3L (copy1QuartetRoot i),
          GaugeAnomaliesAndChirality.qY (copy1QuartetRoot i),
          WeinbergAngle.qEM (copy1QuartetRoot i)) = qVals i := by
      intro i
      rcases fin4_cases i with rfl | rfl | rfl | rfl
      · exact hc0
      · exact hc1
      · exact hc2
      · exact hc3
    intro j k hjk
    rw [hq_eq j, hq_eq k]
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hjk
      | (dsimp only [qVals]; norm_num)
  have horth : ∀ j k : Fin 4, Core.cInner (copy1Ket j) (copy1Ket k) = if j = k then 1 else 0 := by
    intro j k
    unfold Core.cInner copy1Ket
    rw [Finset.sum_eq_single (copy1QuartetIdx j)]
    · by_cases hjk : j = k
      · subst hjk; simp
      · have hne : copy1QuartetIdx j ≠ copy1QuartetIdx k := fun heq => hjk ((hinj j k).mp heq)
        simp [hjk, hne]
    · intro x _ hx
      simp only [Pi.single_apply, hx, ↓reduceIte, star_zero, zero_mul]
    · intro hx; exact absurd (Finset.mem_univ _) hx
  have hAlg := Copy1GaugeAlgebra.E8_Copy1_SU2L_Chiral_And_SU3C_Color_Algebras
  have hSU2_diag := hAlg.2.2.2.2.2.1
  have hSU3_diag := hAlg.2.2.2.2.2.2.2.2.2.2
  have hdiag_single : ∀ (d : Fin 16 → ℂ) (idx : Fin 16),
      Matrix.diagonal d *ᵥ (Pi.single idx (1 : ℂ) : Fin 16 → ℂ) =
        d idx • (Pi.single idx (1 : ℂ) : Fin 16 → ℂ) := by
    intro d idx
    ext i
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hi : i = idx <;> simp [hi]
  have hcas2 : ∀ k : Fin 4,
      (Copy1GaugeAlgebra.T_su2 0 * Copy1GaugeAlgebra.T_su2 0 +
        Copy1GaugeAlgebra.T_su2 1 * Copy1GaugeAlgebra.T_su2 1 +
        Copy1GaugeAlgebra.T_su2 2 * Copy1GaugeAlgebra.T_su2 2) *ᵥ copy1Ket k =
        (3 / 4 : ℂ) • copy1Ket k := by
    intro k
    rw [hSU2_diag]
    unfold copy1Ket
    rw [hdiag_single]
    have hne0 : EdgeAxes.twoT3 (copy1QuartetRoot k) ≠ 0 := by
      rcases fin4_cases k with rfl | rfl | rfl | rfl
      · rw [h0.1]; decide
      · rw [h1.1]; decide
      · rw [h2.1]; decide
      · rw [h3.1]; decide
    change (if EdgeAxes.twoT3 (copy1QuartetRoot k) = 0 then (0 : ℂ) else (3 / 4 : ℂ)) •
      (Pi.single (copy1QuartetIdx k) (1 : ℂ) : Fin 16 → ℂ) = _
    simp [hne0]
  have hcas3_0 : (∑ a : Fin 8, Copy1GaugeAlgebra.L_su3 a * Copy1GaugeAlgebra.L_su3 a) *ᵥ copy1Ket 0 = 0 := by
    rw [hSU3_diag]; unfold copy1Ket; rw [hdiag_single]
    change (if EdgeAxes.c2Col (copy1QuartetRoot 0) = 0 then (0 : ℂ) else (4 / 3 : ℂ)) • _ = 0
    simp [h0.2.2]
  have hcas3_1 : (∑ a : Fin 8, Copy1GaugeAlgebra.L_su3 a * Copy1GaugeAlgebra.L_su3 a) *ᵥ copy1Ket 1 = 0 := by
    rw [hSU3_diag]; unfold copy1Ket; rw [hdiag_single]
    change (if EdgeAxes.c2Col (copy1QuartetRoot 1) = 0 then (0 : ℂ) else (4 / 3 : ℂ)) • _ = 0
    simp [h1.2.2]
  have hcas3_2 : (∑ a : Fin 8, Copy1GaugeAlgebra.L_su3 a * Copy1GaugeAlgebra.L_su3 a) *ᵥ copy1Ket 2 =
      (4 / 3 : ℂ) • copy1Ket 2 := by
    rw [hSU3_diag]; unfold copy1Ket; rw [hdiag_single]
    change (if EdgeAxes.c2Col (copy1QuartetRoot 2) = 0 then (0 : ℂ) else (4 / 3 : ℂ)) • _ = _
    simp [h2.2.2]
  have hcas3_3 : (∑ a : Fin 8, Copy1GaugeAlgebra.L_su3 a * Copy1GaugeAlgebra.L_su3 a) *ᵥ copy1Ket 3 =
      (4 / 3 : ℂ) • copy1Ket 3 := by
    rw [hSU3_diag]; unfold copy1Ket; rw [hdiag_single]
    change (if EdgeAxes.c2Col (copy1QuartetRoot 3) = 0 then (0 : ℂ) else (4 / 3 : ℂ)) • _ = _
    simp [h3.2.2]
  exact ⟨hmem, hc0, hc1, hc2, hc3, hdist', horth, ⟨hcas2, hcas3_0, hcas3_1, hcas3_2, hcas3_3⟩⟩

private lemma cInner_prodKet {d : ℕ} {αE : Type} [Fintype αE]
    (ketE : Fin d → αE → ℂ)
    (hE : ∀ j k : Fin d, Core.cInner (ketE j) (ketE k) = if j = k then 1 else 0)
    (m : ℕ) (hm : 0 < m) (j k : Fin d) :
    Core.cInner (prodKet ketE m j) (prodKet ketE m k) = if j = k then 1 else 0 := by
  unfold Core.cInner prodKet
  simp_rw [Complex.star_def, map_prod, ← Complex.star_def, ← Finset.prod_mul_distrib]
  rw [piFin_prod_sum_C_loc m (fun _ a => star (ketE j a) * ketE k a)]
  have h1 : (∑ a : αE, star (ketE j a) * ketE k a) = Core.cInner (ketE j) (ketE k) := rfl
  simp_rw [h1, hE j k]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  by_cases hjk : j = k
  · simp [hjk]
  · simp [hjk, zero_pow hm.ne']

private lemma outerC_diagonal_spectral_laws {d : ℕ} {α : Type} [Fintype α]
    (u : Fin d → α → ℂ)
    (hu : ∀ j k : Fin d, Core.cInner (u j) (u k) = if j = k then 1 else 0)
    (p : Fin d → ℝ) :
    let ρ : Matrix α α ℂ := ∑ k : Fin d, (p k : ℂ) • Core.outerC (u k) (u k)
    ρᴴ = ρ ∧
    (∀ k : Fin d, ρ *ᵥ u k = (p k : ℂ) • u k) ∧
    (∀ v : α → ℂ, (∀ k : Fin d, Core.cInner (u k) v = 0) → ρ *ᵥ v = 0) ∧
    Matrix.trace ρ = ∑ k : Fin d, (p k : ℂ) := by
  intro ρ
  have hout_mulVec : ∀ (a b : α → ℂ) (v : α → ℂ),
      Core.outerC a b *ᵥ v = Core.cInner b v • a := by
    intro a b v
    ext i
    simp only [Core.outerC, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      Core.cInner, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hout_conj : ∀ a : α → ℂ, (Core.outerC a a)ᴴ = Core.outerC a a := by
    intro a
    ext i j
    simp [Core.outerC, Matrix.conjTranspose_apply, mul_comm]
  have hout_tr : ∀ a : α → ℂ, Matrix.trace (Core.outerC a a) = Core.cInner a a := by
    intro a
    simp only [Matrix.trace, Matrix.diag, Core.outerC, Matrix.of_apply, Core.cInner]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hH : ρᴴ = ρ := by
    dsimp only [ρ]
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, hout_conj]
  have hev : ∀ k : Fin d, ρ *ᵥ u k = (p k : ℂ) • u k := by
    intro k
    dsimp only [ρ]
    rw [Matrix.sum_mulVec]
    simp_rw [Matrix.smul_mulVec, hout_mulVec, hu]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hker : ∀ v : α → ℂ, (∀ k : Fin d, Core.cInner (u k) v = 0) → ρ *ᵥ v = 0 := by
    intro v hv
    dsimp only [ρ]
    rw [Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.smul_mulVec, hout_mulVec, hv k, zero_smul, smul_zero]
  have htr : Matrix.trace ρ = ∑ k : Fin d, (p k : ℂ) := by
    dsimp only [ρ]
    rw [Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.trace_smul, hout_tr, hu k k]
    simp
  exact ⟨hH, hev, hker, htr⟩

private lemma ghz_quantum_darwinism_plateau {d : ℕ} {αS αE : Type}
    [Fintype αS] [Fintype αE]
    (ketS : Fin d → αS → ℂ) (ketE : Fin d → αE → ℂ)
    (hS : ∀ j k : Fin d, Core.cInner (ketS j) (ketS k) = if j = k then 1 else 0)
    (hE : ∀ j k : Fin d, Core.cInner (ketE j) (ketE k) = if j = k then 1 else 0)
    (c : Fin d → ℂ) (hp_sum : ∑ k : Fin d, ‖c k‖ ^ 2 = 1) :
    let p : Fin d → ℝ := fun k => ‖c k‖ ^ 2
    let H_p := Why3Plus1SpinStatisticsAndEverettLoopholes.vnEntropy p
    (∀ m r : ℕ, 0 < m → 0 < r →
      let ψ := ghzBranchVec ketS ketE c m r
      let ρ_SF := SternGerlachAndNoSignalling.partialTraceB (Core.outerC ψ ψ)
      let ρ_S := SternGerlachAndNoSignalling.partialTraceB ρ_SF
      let ρ_F := SternGerlachAndNoSignalling.partialTraceA ρ_SF
      let uSF : Fin d → (αS × (Fin m → αE)) → ℂ :=
        fun k => Core.vecKron (ketS k) (prodKet ketE m k)
      ρ_S = ∑ k : Fin d, (p k : ℂ) • Core.outerC (ketS k) (ketS k) ∧
      ρ_F = ∑ k : Fin d, (p k : ℂ) • Core.outerC (prodKet ketE m k) (prodKet ketE m k) ∧
      ρ_SF = ∑ k : Fin d, (p k : ℂ) • Core.outerC (uSF k) (uSF k) ∧
      (∀ k : Fin d, ρ_S *ᵥ ketS k = (p k : ℂ) • ketS k) ∧
      (∀ k : Fin d, ρ_F *ᵥ prodKet ketE m k = (p k : ℂ) • prodKet ketE m k) ∧
      (∀ k : Fin d, ρ_SF *ᵥ uSF k = (p k : ℂ) • uSF k) ∧
      Why3Plus1SpinStatisticsAndEverettLoopholes.mutualInfo H_p H_p H_p = H_p) ∧
    (∀ m : ℕ, 0 < m →
      let ψ0 := ghzBranchVec ketS ketE c m 0
      let ρ_SE := SternGerlachAndNoSignalling.partialTraceB (Core.outerC ψ0 ψ0)
      let ψ_pure : αS × (Fin m → αE) → ℂ :=
        fun sf => ∑ k : Fin d, c k * ketS k sf.1 * prodKet ketE m k sf.2
      ρ_SE = Core.outerC ψ_pure ψ_pure ∧
      Core.cNormSq ψ_pure = 1 ∧
      ρ_SE * ρ_SE = ρ_SE ∧
      Matrix.trace ρ_SE = 1 ∧
      Why3Plus1SpinStatisticsAndEverettLoopholes.mutualInfo H_p H_p 0 = 2 * H_p) := by
  intro p H_p
  refine ⟨?_, ?_⟩
  · intro m r hm hr ψ ρ_SF ρ_S ρ_F uSF
    have hSF_eq : ρ_SF = ∑ k : Fin d, (p k : ℂ) • Core.outerC (uSF k) (uSF k) := by
      ext sf1 sf2
      simp only [ρ_SF, SternGerlachAndNoSignalling.partialTraceB, Matrix.of_apply,
        Core.outerC, ψ, ghzBranchVec, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, uSF, Core.vecKron]
      have hterm : ∀ rem : Fin r → αE,
          (∑ k1 : Fin d, c k1 * ketS k1 sf1.1 * prodKet ketE m k1 sf1.2 * prodKet ketE r k1 rem) *
            star (∑ k2 : Fin d, c k2 * ketS k2 sf2.1 * prodKet ketE m k2 sf2.2 * prodKet ketE r k2 rem) =
          ∑ k1 : Fin d, ∑ k2 : Fin d,
            (c k1 * star (c k2) * (ketS k1 sf1.1 * prodKet ketE m k1 sf1.2) *
              star (ketS k2 sf2.1 * prodKet ketE m k2 sf2.2)) *
              (star (prodKet ketE r k2 rem) * prodKet ketE r k1 rem) := by
        intro rem
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k2 _ => ?_
        simp only [star_mul']
        ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hswap2 :
          (∑ k1 : Fin d, ∑ rem : Fin r → αE, ∑ k2 : Fin d,
            (c k1 * star (c k2) * (ketS k1 sf1.1 * prodKet ketE m k1 sf1.2) *
              star (ketS k2 sf2.1 * prodKet ketE m k2 sf2.2)) *
              (star (prodKet ketE r k2 rem) * prodKet ketE r k1 rem)) =
          ∑ k1 : Fin d, ∑ k2 : Fin d,
            (c k1 * star (c k2) * (ketS k1 sf1.1 * prodKet ketE m k1 sf1.2) *
              star (ketS k2 sf2.1 * prodKet ketE m k2 sf2.2)) *
              Core.cInner (prodKet ketE r k2) (prodKet ketE r k1) := by
        refine Finset.sum_congr rfl fun k1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k2 _ => ?_
        rw [← Finset.mul_sum]
        rfl
      rw [hswap2]
      refine Finset.sum_congr rfl fun k1 _ => ?_
      rw [Finset.sum_eq_single k1]
      · rw [cInner_prodKet ketE hE r hr k1 k1]
        simp only [↓reduceIte, mul_one, p]
        rw [c_mul_conj_eq_norm_sq]
        ring
      · intro k2 _ hk2
        rw [cInner_prodKet ketE hE r hr k2 k1]
        simp [hk2]
      · intro hk1; exact absurd (Finset.mem_univ k1) hk1
    have huF : ∀ j k : Fin d,
        Core.cInner (prodKet ketE m j) (prodKet ketE m k) = if j = k then 1 else 0 :=
      cInner_prodKet ketE hE m hm
    have huSF : ∀ j k : Fin d, Core.cInner (uSF j) (uSF k) = if j = k then 1 else 0 := by
      intro j k
      dsimp only [uSF]
      rw [Core.cInner_vecKron, hS j k, huF j k]
      by_cases hjk : j = k <;> simp [hjk]
    have hS_eq : ρ_S = ∑ k : Fin d, (p k : ℂ) • Core.outerC (ketS k) (ketS k) := by
      ext s1 s2
      simp only [ρ_S, hSF_eq, SternGerlachAndNoSignalling.partialTraceB, Matrix.of_apply,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Core.outerC, uSF, Core.vecKron]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hfac : (∑ b : Fin m → αE,
          (p k : ℂ) * (ketS k s1 * prodKet ketE m k b * star (ketS k s2 * prodKet ketE m k b))) =
          (p k : ℂ) * (ketS k s1 * star (ketS k s2)) *
            Core.cInner (prodKet ketE m k) (prodKet ketE m k) := by
        simp only [Core.cInner, Finset.mul_sum, star_mul']
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hfac, huF k k]
      simp
    have hF_eq : ρ_F = ∑ k : Fin d, (p k : ℂ) • Core.outerC (prodKet ketE m k) (prodKet ketE m k) := by
      ext f1 f2
      simp only [ρ_F, hSF_eq, SternGerlachAndNoSignalling.partialTraceA, Matrix.of_apply,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Core.outerC, uSF, Core.vecKron]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hfac : (∑ a : αS,
          (p k : ℂ) * (ketS k a * prodKet ketE m k f1 * star (ketS k a * prodKet ketE m k f2))) =
          (p k : ℂ) * (prodKet ketE m k f1 * star (prodKet ketE m k f2)) *
            Core.cInner (ketS k) (ketS k) := by
        simp only [Core.cInner, Finset.mul_sum, star_mul']
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hfac, hS k k]
      simp
    have hspecS := outerC_diagonal_spectral_laws ketS hS p
    have hspecF := outerC_diagonal_spectral_laws (prodKet ketE m) huF p
    have hspecSF := outerC_diagonal_spectral_laws uSF huSF p
    refine ⟨hS_eq, hF_eq, hSF_eq, ?_, ?_, ?_, ?_⟩
    · rw [hS_eq]; exact hspecS.2.1
    · rw [hF_eq]; exact hspecF.2.1
    · rw [hSF_eq]; exact hspecSF.2.1
    · unfold Why3Plus1SpinStatisticsAndEverettLoopholes.mutualInfo; ring
  · intro m hm ψ0 ρ_SE ψ_pure
    have hprod0 : ∀ k : Fin d, ∀ rem : Fin 0 → αE, prodKet ketE 0 k rem = 1 := by
      intro k rem; simp [prodKet]
    have hpsi0_eq : ∀ sf rem, ψ0 (sf, rem) = ψ_pure sf := by
      intro sf rem
      simp only [ψ0, ghzBranchVec, hprod0, mul_one, ψ_pure]
    have hSE_eq : ρ_SE = Core.outerC ψ_pure ψ_pure := by
      ext sf1 sf2
      simp only [ρ_SE, SternGerlachAndNoSignalling.partialTraceB, Matrix.of_apply, Core.outerC,
        hpsi0_eq, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fin.prod_univ_zero,
        one_smul]
    have huSF : ∀ j k : Fin d, Core.cInner (Core.vecKron (ketS j) (prodKet ketE m j))
        (Core.vecKron (ketS k) (prodKet ketE m k)) = if j = k then 1 else 0 := by
      intro j k
      rw [Core.cInner_vecKron, hS j k, cInner_prodKet ketE hE m hm j k]
      by_cases hjk : j = k <;> simp [hjk]
    have hpsi_sum : ψ_pure = ∑ k : Fin d, c k • Core.vecKron (ketS k) (prodKet ketE m k) := by
      ext sf
      simp [ψ_pure, Core.vecKron, mul_assoc]
    have hnormC : Core.cInner ψ_pure ψ_pure = 1 := by
      rw [hpsi_sum]
      simp only [Core.cInner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul']
      have hprod_exp : ∀ sf : αS × (Fin m → αE),
          (∑ x : Fin d, star (c x) * star (Core.vecKron (ketS x) (prodKet ketE m x) sf)) *
            (∑ y : Fin d, c y * Core.vecKron (ketS y) (prodKet ketE m y) sf) =
          ∑ x : Fin d, ∑ y : Fin d,
            star (c x) * star (Core.vecKron (ketS x) (prodKet ketE m x) sf) *
              (c y * Core.vecKron (ketS y) (prodKet ketE m y) sf) := by
        intro sf
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
      simp_rw [hprod_exp]
      rw [Finset.sum_comm]
      have hswap : (∑ x : Fin d, ∑ i : αS × (Fin m → αE), ∑ y : Fin d,
          star (c x) * star (Core.vecKron (ketS x) (prodKet ketE m x) i) *
            (c y * Core.vecKron (ketS y) (prodKet ketE m y) i)) =
          ∑ x : Fin d, ∑ y : Fin d,
            (star (c x) * c y) * Core.cInner (Core.vecKron (ketS x) (prodKet ketE m x))
              (Core.vecKron (ketS y) (prodKet ketE m y)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [Core.cInner, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hswap]
      have hdiag : (∑ x : Fin d, ∑ y : Fin d,
          (star (c x) * c y) * Core.cInner (Core.vecKron (ketS x) (prodKet ketE m x))
            (Core.vecKron (ketS y) (prodKet ketE m y))) =
          ∑ x : Fin d, ((‖c x‖ ^ 2 : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single x]
        · rw [huSF x x]
          simp only [↓reduceIte, mul_one]
          exact conj_mul_c_eq_norm_sq (c x)
        · intro y _ hxy
          rw [huSF x y]
          simp [hxy.symm]
        · intro hx; exact absurd (Finset.mem_univ x) hx
      rw [hdiag, ← Complex.ofReal_sum, hp_sum, Complex.ofReal_one]
    have hnormR : Core.cNormSq ψ_pure = 1 := by
      apply Complex.ofReal_injective
      rw [← Core.cInner_self_eq, hnormC, Complex.ofReal_one]
    have hidem : ρ_SE * ρ_SE = ρ_SE := by
      rw [hSE_eq]
      ext sf1 sf2
      simp only [Core.outerC, Matrix.mul_apply, Matrix.of_apply]
      have hfac : (∑ k : αS × (Fin m → αE),
          ψ_pure sf1 * star (ψ_pure k) * (ψ_pure k * star (ψ_pure sf2))) =
          (ψ_pure sf1 * star (ψ_pure sf2)) * Core.cInner ψ_pure ψ_pure := by
        simp only [Core.cInner, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hfac, hnormC, mul_one]
    have htr : Matrix.trace ρ_SE = 1 := by
      rw [hSE_eq]
      simp only [Matrix.trace, Matrix.diag, Core.outerC, Matrix.of_apply]
      have hcomm : (∑ x : αS × (Fin m → αE), ψ_pure x * star (ψ_pure x)) =
          Core.cInner ψ_pure ψ_pure := by
        refine Finset.sum_congr rfl fun x _ => mul_comm _ _
      rw [hcomm, hnormC]
    have hMI : Why3Plus1SpinStatisticsAndEverettLoopholes.mutualInfo H_p H_p 0 = 2 * H_p := by
      unfold Why3Plus1SpinStatisticsAndEverettLoopholes.mutualInfo; ring
    exact ⟨hSE_eq, hnormR, hidem, htr, hMI⟩


/-! ### §4b Imperfect-Overlap Einselection & Exact `2 x 2` Spectrum (`CRY-181`, open) -/

/-- Analytic `2 x 2` largest eigenvalue `lam_+(k)` for imperfect-overlap `<e_0|e_1> = gamma`. -/
noncomputable def gmhLamPlus (p0 γ : ℝ) (k : ℕ) : ℝ :=
  (1 + Real.sqrt (1 - 4 * p0 * (1 - p0) * (1 - γ ^ (2 * k)))) / 2

/-- Analytic `2 x 2` smallest eigenvalue `lam_-(k)` for imperfect-overlap `<e_0|e_1> = gamma`. -/
noncomputable def gmhLamMinus (p0 γ : ℝ) (k : ℕ) : ℝ :=
  (1 - Real.sqrt (1 - 4 * p0 * (1 - p0) * (1 - γ ^ (2 * k)))) / 2

/-- Binary von Neumann entropy `H_2(p) = vnEntropy ![p, 1 - p]` (in nats). -/
noncomputable def binEntropy (p : ℝ) : ℝ :=
  Why3Plus1SpinStatisticsAndEverettLoopholes.vnEntropy ![p, 1 - p]

/-- Exact analytic Quantum Darwinism mutual information `I(S : F_m)` for imperfect overlap. -/
noncomputable def gmhMutualInfo (p0 γ : ℝ) (N m : ℕ) : ℝ :=
  binEntropy (gmhLamPlus p0 γ N) + binEntropy (gmhLamPlus p0 γ m) -
    binEntropy (gmhLamPlus p0 γ (N - m))

/-- Tripartite imperfect-overlap pointer state `c0 |0> |e0>^m |e0>^r + c1 |1> |e1>^m |e1>^r`. -/
noncomputable def psiGMH_tri (c0 c1 : ℂ) (θ : ℝ) (m r : ℕ) :
    (Fin 2 × (Fin m → Fin 2)) × (Fin r → Fin 2) → ℂ :=
  fun p =>
    if p.1.1 = 0 then
      c0 * Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ m p.1.2 *
        Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ r p.2
    else
      c1 * Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ m p.1.2 *
        Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ r p.2

/-- Joint reduced density matrix `rho_{S F_m} = Tr_{E \ F_m}(|Psi><Psi|)`. -/
noncomputable def rhoSF_GMH (c0 c1 : ℂ) (θ : ℝ) (m r : ℕ) :
    Matrix (Fin 2 × (Fin m → Fin 2)) (Fin 2 × (Fin m → Fin 2)) ℂ :=
  SternGerlachAndNoSignalling.partialTraceB
    (Core.outerC (psiGMH_tri c0 c1 θ m r) (psiGMH_tri c0 c1 θ m r))

/-- Fragment reduced density matrix `rho_{F_m} = Tr_S(rho_{S F_m})`. -/
noncomputable def rhoF_GMH (c0 c1 : ℂ) (θ : ℝ) (m r : ℕ) :
    Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ :=
  SternGerlachAndNoSignalling.partialTraceA (rhoSF_GMH c0 c1 θ m r)

/-- System reduced density matrix `rho_S = Tr_{F_m}(rho_{S F_m})`. -/
noncomputable def rhoS_GMH (c0 c1 : ℂ) (θ : ℝ) (m r : ℕ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  SternGerlachAndNoSignalling.partialTraceB (rhoSF_GMH c0 c1 θ m r)

/-- Effective `2 x 2` non-orthogonal Gram operator `M_F(m)` on `span{|e_0^m>, |e_1^m>}`. -/
noncomputable def matF_GMH (p0 γ : ℝ) (m : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(p0 : ℂ), (p0 : ℂ) * (γ : ℂ) ^ m;
     ((1 - p0 : ℝ) : ℂ) * (γ : ℂ) ^ m, ((1 - p0 : ℝ) : ℂ)]

private lemma envQubit_inner_loc (θ : ℝ) (α β : Fin 2) :
    Core.cInner (Why3Plus1SpinStatisticsAndEverettLoopholes.envQubit α θ)
      (Why3Plus1SpinStatisticsAndEverettLoopholes.envQubit β θ) =
      if α = β then 1 else (Real.cos (2 * θ) : ℂ) := by
  have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hc2 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hcos2 : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  rcases fin2_cases α with rfl | rfl <;> rcases fin2_cases β with rfl | rfl <;>
    simp only [Core.cInner, Fin.sum_univ_two, Why3Plus1SpinStatisticsAndEverettLoopholes.envQubit,
      ↓reduceIte, Complex.star_def, map_div₀, map_add, map_sub, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
  · simp only [div_mul_div_comm, hsq2]
    rw [← add_div, div_eq_one_iff_eq (by norm_num)]
    linear_combination (-(Real.sin θ : ℂ) ^ 2 * 2) * hI2 + 2 * (by exact_mod_cast hc2 :
      (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1)
  · simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, div_mul_div_comm, hsq2, hcos2]
    rw [← add_div, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow]
    linear_combination ((Real.sin θ : ℂ) ^ 2) * hI2
  · simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, div_mul_div_comm, hsq2, hcos2]
    rw [← add_div, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow]
    linear_combination ((Real.sin θ : ℂ) ^ 2) * hI2
  · simp only [div_mul_div_comm, hsq2]
    rw [← add_div, div_eq_one_iff_eq (by norm_num)]
    linear_combination (-(Real.sin θ : ℂ) ^ 2 * 2) * hI2 + 2 * (by exact_mod_cast hc2 :
      (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1)

private lemma envBranch_inner_loc (θ : ℝ) (N : ℕ) (α β : Fin 2) :
    Core.cInner (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch α θ N)
      (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch β θ N) =
      if α = β then 1 else (Real.cos (2 * θ) : ℂ) ^ N := by
  unfold Core.cInner Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch
  simp_rw [Complex.star_def, map_prod, ← Complex.star_def, ← Finset.prod_mul_distrib]
  rw [piFin_prod_sum_C_loc N (fun _ a =>
    star (Why3Plus1SpinStatisticsAndEverettLoopholes.envQubit α θ a) *
      Why3Plus1SpinStatisticsAndEverettLoopholes.envQubit β θ a)]
  have h1 : (∑ a : Fin 2, star (Why3Plus1SpinStatisticsAndEverettLoopholes.envQubit α θ a) *
      Why3Plus1SpinStatisticsAndEverettLoopholes.envQubit β θ a) =
      Core.cInner (Why3Plus1SpinStatisticsAndEverettLoopholes.envQubit α θ)
        (Why3Plus1SpinStatisticsAndEverettLoopholes.envQubit β θ) := rfl
  simp_rw [h1, envQubit_inner_loc θ α β]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  split_ifs <;> simp

private lemma gmh_lam_algebra (p0 γ : ℝ) (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1) (hγ : |γ| ≤ 1) (k : ℕ) :
    let lp := gmhLamPlus p0 γ k
    let lm := gmhLamMinus p0 γ k
    0 ≤ 1 - 4 * p0 * (1 - p0) * (1 - γ ^ (2 * k)) ∧
    1 - 4 * p0 * (1 - p0) * (1 - γ ^ (2 * k)) ≤ 1 ∧
    lp + lm = 1 ∧
    lp * lm = p0 * (1 - p0) * (1 - γ ^ (2 * k)) ∧
    0 ≤ lm ∧ lm ≤ lp ∧ lp ≤ 1 ∧
    lp ^ 2 - lp + p0 * (1 - p0) * (1 - γ ^ (2 * k)) = 0 ∧
    lm ^ 2 - lm + p0 * (1 - p0) * (1 - γ ^ (2 * k)) = 0 := by
  intro lp lm
  have hγ2_nn : 0 ≤ γ ^ (2 * k) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg γ) k
  have hγ2_le : γ ^ (2 * k) ≤ 1 := by
    rw [pow_mul]
    have hγ2 : γ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hγ]
    exact pow_le_one₀ (sq_nonneg γ) hγ2
  have h4p_nn : 0 ≤ 4 * p0 * (1 - p0) := by nlinarith
  have h1γ_nn : 0 ≤ 1 - γ ^ (2 * k) := by linarith
  have hdisc_id : 1 - 4 * p0 * (1 - p0) * (1 - γ ^ (2 * k)) =
      (1 - 2 * p0) ^ 2 + 4 * p0 * (1 - p0) * γ ^ (2 * k) := by ring
  have hdisc_nn : 0 ≤ 1 - 4 * p0 * (1 - p0) * (1 - γ ^ (2 * k)) := by
    rw [hdisc_id]
    nlinarith [sq_nonneg (1 - 2 * p0)]
  have hdisc_le : 1 - 4 * p0 * (1 - p0) * (1 - γ ^ (2 * k)) ≤ 1 := by
    nlinarith
  have hsqrt_nn : 0 ≤ Real.sqrt (1 - 4 * p0 * (1 - p0) * (1 - γ ^ (2 * k))) :=
    Real.sqrt_nonneg _
  have hsqrt_le : Real.sqrt (1 - 4 * p0 * (1 - p0) * (1 - γ ^ (2 * k))) ≤ 1 := by
    calc Real.sqrt (1 - 4 * p0 * (1 - p0) * (1 - γ ^ (2 * k))) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hdisc_le
      _ = 1 := Real.sqrt_one
  have hsqrt_sq : Real.sqrt (1 - 4 * p0 * (1 - p0) * (1 - γ ^ (2 * k))) ^ 2 =
      1 - 4 * p0 * (1 - p0) * (1 - γ ^ (2 * k)) := Real.sq_sqrt hdisc_nn
  have hsum : lp + lm = 1 := by dsimp only [lp, lm, gmhLamPlus, gmhLamMinus]; ring
  have hprod : lp * lm = p0 * (1 - p0) * (1 - γ ^ (2 * k)) := by
    dsimp only [lp, lm, gmhLamPlus, gmhLamMinus]
    linear_combination -(1 / 4 : ℝ) * hsqrt_sq
  have hlm_nn : 0 ≤ lm := by dsimp only [lm, gmhLamMinus]; linarith
  have hlm_le : lm ≤ lp := by dsimp only [lm, lp, gmhLamMinus, gmhLamPlus]; linarith
  have hlp_le : lp ≤ 1 := by dsimp only [lp, gmhLamPlus]; linarith
  have hchP : lp ^ 2 - lp + p0 * (1 - p0) * (1 - γ ^ (2 * k)) = 0 := by
    dsimp only [lp, gmhLamPlus]
    linear_combination (1 / 4 : ℝ) * hsqrt_sq
  have hchM : lm ^ 2 - lm + p0 * (1 - p0) * (1 - γ ^ (2 * k)) = 0 := by
    dsimp only [lm, gmhLamMinus]
    linear_combination (1 / 4 : ℝ) * hsqrt_sq
  exact ⟨hdisc_nn, hdisc_le, hsum, hprod, hlm_nn, hlm_le, hlp_le, hchP, hchM⟩

private lemma binEntropy_symm (p : ℝ) : binEntropy (1 - p) = binEntropy p := by
  unfold binEntropy Why3Plus1SpinStatisticsAndEverettLoopholes.vnEntropy
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_sub_cancel]
  ring

private lemma binEntropy_max_eq (p : ℝ) : binEntropy (max p (1 - p)) = binEntropy p := by
  rcases le_total p (1 - p) with h | h
  · rw [max_eq_right h, binEntropy_symm]
  · rw [max_eq_left h]

private lemma gmhLamPlus_zero_eq_max (p0 : ℝ) (_hp0 : 0 ≤ p0) (_hp1 : p0 ≤ 1) (k : ℕ) (hk : 0 < k) :
    gmhLamPlus p0 0 k = max p0 (1 - p0) := by
  unfold gmhLamPlus
  have hk0 : 2 * k ≠ 0 := by omega
  rw [zero_pow hk0, sub_zero, mul_one]
  have hid : 1 - 4 * p0 * (1 - p0) = (1 - 2 * p0) ^ 2 := by ring
  rw [hid, Real.sqrt_sq_eq_abs]
  rcases le_total (2 * p0) 1 with h | h
  · have ha : |1 - 2 * p0| = 1 - 2 * p0 := abs_of_nonneg (by linarith)
    have hm : max p0 (1 - p0) = 1 - p0 := max_eq_right (by linarith)
    rw [ha, hm]; ring
  · have ha : |1 - 2 * p0| = -(1 - 2 * p0) := abs_of_nonpos (by linarith)
    have hm : max p0 (1 - p0) = p0 := max_eq_left (by linarith)
    rw [ha, hm]; ring

private lemma binEntropy_one : binEntropy 1 = 0 := by
  unfold binEntropy Why3Plus1SpinStatisticsAndEverettLoopholes.vnEntropy
  rw [Fin.sum_univ_two]
  simp

private lemma gmh_imperfect_overlap_spectrum_and_darwinism :
    (∀ (c0 c1 : ℂ) (θ : ℝ) (m r : ℕ), ‖c0‖ ^ 2 + ‖c1‖ ^ 2 = 1 →
      let p0 := ‖c0‖ ^ 2
      let γ := Real.cos (2 * θ)
      let lp := gmhLamPlus p0 γ
      let lm := gmhLamMinus p0 γ
      let phiSF : Fin 2 → (Fin 2 × (Fin m → Fin 2)) → ℂ := fun a =>
        Core.vecKron (Pi.single a (1 : ℂ)) (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch a θ m)
      rhoS_GMH c0 c1 θ m r =
        !![(p0 : ℂ), c0 * star c1 * (γ : ℂ) ^ (m + r);
           c1 * star c0 * (γ : ℂ) ^ (m + r), ((1 - p0 : ℝ) : ℂ)] ∧
      rhoS_GMH c0 c1 θ m r =
        Why3Plus1SpinStatisticsAndEverettLoopholes.rhoSysGMH c0 c1 θ (m + r) ∧
      (∀ u : Fin 2 → ℂ,
        rhoSF_GMH c0 c1 θ m r *ᵥ (u 0 • phiSF 0 + u 1 • phiSF 1) =
          ((Why3Plus1SpinStatisticsAndEverettLoopholes.rhoSysGMH c0 c1 θ r *ᵥ u) 0) • phiSF 0 +
          ((Why3Plus1SpinStatisticsAndEverettLoopholes.rhoSysGMH c0 c1 θ r *ᵥ u) 1) • phiSF 1) ∧
      (∀ w : Fin 2 × (Fin m → Fin 2) → ℂ,
        Core.cInner (phiSF 0) w = 0 → Core.cInner (phiSF 1) w = 0 →
        rhoSF_GMH c0 c1 θ m r *ᵥ w = 0) ∧
      (∀ u : Fin 2 → ℂ,
        rhoF_GMH c0 c1 θ m r *ᵥ
            (u 0 • Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ m +
              u 1 • Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ m) =
          ((matF_GMH p0 γ m *ᵥ u) 0) •
            Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ m +
          ((matF_GMH p0 γ m *ᵥ u) 1) •
            Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ m) ∧
      (∀ w : (Fin m → Fin 2) → ℂ,
        Core.cInner (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ m) w = 0 →
        Core.cInner (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ m) w = 0 →
        rhoF_GMH c0 c1 θ m r *ᵥ w = 0) ∧
      (∀ k : ℕ,
        Matrix.trace (Why3Plus1SpinStatisticsAndEverettLoopholes.rhoSysGMH c0 c1 θ k) =
          ((lp k + lm k : ℝ) : ℂ) ∧
        (Why3Plus1SpinStatisticsAndEverettLoopholes.rhoSysGMH c0 c1 θ k).det =
          ((lp k * lm k : ℝ) : ℂ) ∧
        (Why3Plus1SpinStatisticsAndEverettLoopholes.rhoSysGMH c0 c1 θ k - (lp k : ℂ) • 1) *
          (Why3Plus1SpinStatisticsAndEverettLoopholes.rhoSysGMH c0 c1 θ k - (lm k : ℂ) • 1) = 0 ∧
        Matrix.trace (matF_GMH p0 γ k) = ((lp k + lm k : ℝ) : ℂ) ∧
        (matF_GMH p0 γ k).det = ((lp k * lm k : ℝ) : ℂ) ∧
        (matF_GMH p0 γ k - (lp k : ℂ) • 1) * (matF_GMH p0 γ k - (lm k : ℂ) • 1) = 0)) ∧
    (∀ (p0 : ℝ) (N m : ℕ), 0 ≤ p0 → p0 ≤ 1 → 0 < m → m < N →
      gmhMutualInfo p0 0 N m = binEntropy p0 ∧
      gmhMutualInfo p0 0 N N = 2 * binEntropy p0) ∧
    (∀ (p0 θ : ℝ), 0 ≤ p0 → p0 ≤ 1 → |Real.cos (2 * θ)| < 1 →
      Tendsto (fun k : ℕ => binEntropy (gmhLamPlus p0 (Real.cos (2 * θ)) k))
        atTop (𝓝 (binEntropy p0)) ∧
      Tendsto (fun m : ℕ => gmhMutualInfo p0 (Real.cos (2 * θ)) (2 * m) m)
        atTop (𝓝 (binEntropy p0))) := by
  have h1 : ∀ (c0 c1 : ℂ) (θ : ℝ) (m r : ℕ), ‖c0‖ ^ 2 + ‖c1‖ ^ 2 = 1 →
      let p0 := ‖c0‖ ^ 2
      let γ := Real.cos (2 * θ)
      let lp := gmhLamPlus p0 γ
      let lm := gmhLamMinus p0 γ
      let phiSF : Fin 2 → (Fin 2 × (Fin m → Fin 2)) → ℂ := fun a =>
        Core.vecKron (Pi.single a (1 : ℂ)) (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch a θ m)
      rhoS_GMH c0 c1 θ m r =
        !![(p0 : ℂ), c0 * star c1 * (γ : ℂ) ^ (m + r);
           c1 * star c0 * (γ : ℂ) ^ (m + r), ((1 - p0 : ℝ) : ℂ)] ∧
      rhoS_GMH c0 c1 θ m r =
        Why3Plus1SpinStatisticsAndEverettLoopholes.rhoSysGMH c0 c1 θ (m + r) ∧
      (∀ u : Fin 2 → ℂ,
        rhoSF_GMH c0 c1 θ m r *ᵥ (u 0 • phiSF 0 + u 1 • phiSF 1) =
          ((Why3Plus1SpinStatisticsAndEverettLoopholes.rhoSysGMH c0 c1 θ r *ᵥ u) 0) • phiSF 0 +
          ((Why3Plus1SpinStatisticsAndEverettLoopholes.rhoSysGMH c0 c1 θ r *ᵥ u) 1) • phiSF 1) ∧
      (∀ w : Fin 2 × (Fin m → Fin 2) → ℂ,
        Core.cInner (phiSF 0) w = 0 → Core.cInner (phiSF 1) w = 0 →
        rhoSF_GMH c0 c1 θ m r *ᵥ w = 0) ∧
      (∀ u : Fin 2 → ℂ,
        rhoF_GMH c0 c1 θ m r *ᵥ
            (u 0 • Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ m +
              u 1 • Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ m) =
          ((matF_GMH p0 γ m *ᵥ u) 0) •
            Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ m +
          ((matF_GMH p0 γ m *ᵥ u) 1) •
            Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ m) ∧
      (∀ w : (Fin m → Fin 2) → ℂ,
        Core.cInner (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ m) w = 0 →
        Core.cInner (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ m) w = 0 →
        rhoF_GMH c0 c1 θ m r *ᵥ w = 0) ∧
      (∀ k : ℕ,
        Matrix.trace (Why3Plus1SpinStatisticsAndEverettLoopholes.rhoSysGMH c0 c1 θ k) =
          ((lp k + lm k : ℝ) : ℂ) ∧
        (Why3Plus1SpinStatisticsAndEverettLoopholes.rhoSysGMH c0 c1 θ k).det =
          ((lp k * lm k : ℝ) : ℂ) ∧
        (Why3Plus1SpinStatisticsAndEverettLoopholes.rhoSysGMH c0 c1 θ k - (lp k : ℂ) • 1) *
          (Why3Plus1SpinStatisticsAndEverettLoopholes.rhoSysGMH c0 c1 θ k - (lm k : ℂ) • 1) = 0 ∧
        Matrix.trace (matF_GMH p0 γ k) = ((lp k + lm k : ℝ) : ℂ) ∧
        (matF_GMH p0 γ k).det = ((lp k * lm k : ℝ) : ℂ) ∧
        (matF_GMH p0 γ k - (lp k : ℂ) • 1) * (matF_GMH p0 γ k - (lm k : ℂ) • 1) = 0) := by
    intro c0 c1 θ m r hsum1 p0 γ lp lm phiSF
    have hp1_eq : ‖c1‖ ^ 2 = 1 - p0 := by dsimp only [p0]; linarith
    have hp0_nn : 0 ≤ p0 := sq_nonneg _
    have hp0_le1 : p0 ≤ 1 := by dsimp only [p0]; linarith [sq_nonneg ‖c1‖]
    have hγ_le1 : |γ| ≤ 1 := Real.abs_cos_le_one (2 * θ)
    have hrhoSys_mat : ∀ k : ℕ,
        Why3Plus1SpinStatisticsAndEverettLoopholes.rhoSysGMH c0 c1 θ k =
          !![(p0 : ℂ), c0 * star c1 * (γ : ℂ) ^ k;
             c1 * star c0 * (γ : ℂ) ^ k, ((1 - p0 : ℝ) : ℂ)] := by
      intro k
      have hgmh := Why3Plus1SpinStatisticsAndEverettLoopholes.CleanCrystal_BellLoopholes_EverettDecoherence_And_HaydenPreskill.2.1.1 c0 c1 θ k
      have h10 : Why3Plus1SpinStatisticsAndEverettLoopholes.rhoSysGMH c0 c1 θ k 1 0 =
          c1 * star c0 * (γ : ℂ) ^ k := by
        simp only [Why3Plus1SpinStatisticsAndEverettLoopholes.rhoSysGMH,
          SternGerlachAndNoSignalling.partialTraceB, Matrix.of_apply, Core.outerC,
          Why3Plus1SpinStatisticsAndEverettLoopholes.psiGMH, show (1 : Fin 2) ≠ 0 by decide,
          ↓reduceIte, star_mul']
        have hsum' : (∑ b : Fin k → Fin 2, c1 * Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ k b *
            (star c0 * star (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ k b))) =
            (c1 * star c0) * Core.cInner (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ k)
              (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ k) := by
          simp only [Core.cInner, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        rw [hsum', envBranch_inner_loc θ k 0 1]
        simp [show (0 : Fin 2) ≠ 1 by decide, γ]
      ext i j
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
      · simpa [p0] using hgmh.1
      · have h01 : Why3Plus1SpinStatisticsAndEverettLoopholes.rhoSysGMH c0 c1 θ k 0 1 =
            c0 * star c1 * (γ : ℂ) ^ k := by
          simp only [Why3Plus1SpinStatisticsAndEverettLoopholes.rhoSysGMH,
            SternGerlachAndNoSignalling.partialTraceB, Matrix.of_apply, Core.outerC,
            Why3Plus1SpinStatisticsAndEverettLoopholes.psiGMH, ↓reduceIte,
            show (1 : Fin 2) ≠ 0 by decide, star_mul']
          have hsum' : (∑ b : Fin k → Fin 2, c0 * Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ k b *
              (star c1 * star (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ k b))) =
              (c0 * star c1) * Core.cInner (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ k)
                (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ k) := by
            simp only [Core.cInner, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
          rw [hsum', envBranch_inner_loc θ k 1 0]
          simp [show (1 : Fin 2) ≠ 0 by decide, γ]
        exact h01
      · exact h10
      · simpa [hp1_eq] using hgmh.2.1
    have hphi_orth : ∀ a b : Fin 2, Core.cInner (phiSF a) (phiSF b) = if a = b then 1 else 0 := by
      intro a b
      dsimp only [phiSF]
      rw [Core.cInner_vecKron]
      have hS : Core.cInner (Pi.single a (1 : ℂ) : Fin 2 → ℂ) (Pi.single b (1 : ℂ) : Fin 2 → ℂ) =
          if a = b then 1 else 0 := by
        unfold Core.cInner
        rw [Finset.sum_eq_single a]
        · by_cases hab : a = b <;> simp [hab]
        · intro x _ hx; simp [Pi.single_apply, hx]
        · intro hx; exact absurd (Finset.mem_univ a) hx
      rw [hS]
      by_cases hab : a = b <;> simp [hab, envBranch_inner_loc]
    have hSF_eq : rhoSF_GMH c0 c1 θ m r =
        (p0 : ℂ) • Core.outerC (phiSF 0) (phiSF 0) +
        (c0 * star c1 * (γ : ℂ) ^ r) • Core.outerC (phiSF 0) (phiSF 1) +
        (c1 * star c0 * (γ : ℂ) ^ r) • Core.outerC (phiSF 1) (phiSF 0) +
        ((1 - p0 : ℝ) : ℂ) • Core.outerC (phiSF 1) (phiSF 1) := by
      have hsingle0 : ∀ s : Fin 2, (Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) s = if s = 0 then 1 else 0 := by
        intro s; rcases fin2_cases s with rfl | rfl <;> simp
      have hsingle1 : ∀ s : Fin 2, (Pi.single (1 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) s = if s = 0 then 0 else 1 := by
        intro s; rcases fin2_cases s with rfl | rfl <;> simp
      ext sf1 sf2
      simp only [rhoSF_GMH, SternGerlachAndNoSignalling.partialTraceB, Matrix.of_apply,
        Core.outerC, psiGMH_tri, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        phiSF, Core.vecKron, hsingle0, hsingle1]
      rcases fin2_cases sf1.1 with hs1 | hs1 <;> rcases fin2_cases sf2.1 with hs2 | hs2 <;>
        simp only [hs1, hs2, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, one_mul, zero_mul, mul_zero,
          star_zero, add_zero, zero_add]
      · have hsum : (∑ b : Fin r → Fin 2,
            c0 * Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ m sf1.2 *
              Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ r b *
              star (c0 * Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ m sf2.2 *
                Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ r b)) =
            (c0 * star c0) * (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ m sf1.2 *
              star (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ m sf2.2)) *
              Core.cInner (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ r)
                (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ r) := by
          simp only [Core.cInner, Finset.mul_sum, star_mul']
          refine Finset.sum_congr rfl fun b _ => by ring
        rw [hsum, envBranch_inner_loc]
        simp only [↓reduceIte, mul_one]
        rw [c_mul_conj_eq_norm_sq]
      · have hsum : (∑ b : Fin r → Fin 2,
            c0 * Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ m sf1.2 *
              Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ r b *
              star (c1 * Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ m sf2.2 *
                Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ r b)) =
            (c0 * star c1) * (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ m sf1.2 *
              star (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ m sf2.2)) *
              Core.cInner (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ r)
                (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ r) := by
          simp only [Core.cInner, Finset.mul_sum, star_mul']
          refine Finset.sum_congr rfl fun b _ => by ring
        have h10_ne : (1 : Fin 2) ≠ 0 := by decide
        rw [hsum, envBranch_inner_loc]
        simp only [h10_ne, ↓reduceIte]
        dsimp only [γ]; ring
      · have hsum : (∑ b : Fin r → Fin 2,
            c1 * Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ m sf1.2 *
              Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ r b *
              star (c0 * Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ m sf2.2 *
                Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ r b)) =
            (c1 * star c0) * (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ m sf1.2 *
              star (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ m sf2.2)) *
              Core.cInner (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ r)
                (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ r) := by
          simp only [Core.cInner, Finset.mul_sum, star_mul']
          refine Finset.sum_congr rfl fun b _ => by ring
        have h01_ne : (0 : Fin 2) ≠ 1 := by decide
        rw [hsum, envBranch_inner_loc]
        simp only [h01_ne, ↓reduceIte]
        dsimp only [γ]; ring
      · have hsum : (∑ b : Fin r → Fin 2,
            c1 * Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ m sf1.2 *
              Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ r b *
              star (c1 * Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ m sf2.2 *
                Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ r b)) =
            (c1 * star c1) * (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ m sf1.2 *
              star (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ m sf2.2)) *
              Core.cInner (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ r)
                (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ r) := by
          simp only [Core.cInner, Finset.mul_sum, star_mul']
          refine Finset.sum_congr rfl fun b _ => by ring
        rw [hsum, envBranch_inner_loc]
        simp only [↓reduceIte, mul_one]
        rw [c_mul_conj_eq_norm_sq, hp1_eq]
    have hS_mat : rhoS_GMH c0 c1 θ m r =
        !![(p0 : ℂ), c0 * star c1 * (γ : ℂ) ^ (m + r);
           c1 * star c0 * (γ : ℂ) ^ (m + r), ((1 - p0 : ℝ) : ℂ)] := by
      ext i j
      simp only [rhoS_GMH, hSF_eq, SternGerlachAndNoSignalling.partialTraceB, Matrix.of_apply,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Core.outerC, phiSF, Core.vecKron]
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
      · simp only [Pi.single_apply, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, one_mul, zero_mul,
          mul_zero, star_zero, add_zero]
        have htr0 : (∑ x : Fin m → Fin 2,
            (p0 : ℂ) * (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ m x *
              star (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ m x))) =
            (p0 : ℂ) * Core.cInner (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ m)
              (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ m) := by
          simp only [Core.cInner, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        rw [htr0, envBranch_inner_loc]; simp
      · simp only [Pi.single_apply, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
          one_mul, zero_mul, mul_zero, star_zero, add_zero, zero_add]
        have htr01 : (∑ x : Fin m → Fin 2,
            c0 * star c1 * (γ : ℂ) ^ r *
              (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ m x *
                star (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ m x))) =
            (c0 * star c1 * (γ : ℂ) ^ r) *
              Core.cInner (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ m)
                (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ m) := by
          simp only [Core.cInner, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        have h10_ne : (1 : Fin 2) ≠ 0 := by decide
        rw [htr01, envBranch_inner_loc]
        simp only [h10_ne, ↓reduceIte]
        change (c0 * star c1 * (γ : ℂ) ^ r) * (γ : ℂ) ^ m = c0 * star c1 * (γ : ℂ) ^ (m + r)
        rw [pow_add]; ring
      · simp only [Pi.single_apply, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
          one_mul, zero_mul, mul_zero, star_zero, add_zero, zero_add]
        have htr10 : (∑ x : Fin m → Fin 2,
            c1 * star c0 * (γ : ℂ) ^ r *
              (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ m x *
                star (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ m x))) =
            (c1 * star c0 * (γ : ℂ) ^ r) *
              Core.cInner (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ m)
                (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ m) := by
          simp only [Core.cInner, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        have h01_ne : (0 : Fin 2) ≠ 1 := by decide
        rw [htr10, envBranch_inner_loc]
        simp only [h01_ne, ↓reduceIte]
        change (c1 * star c0 * (γ : ℂ) ^ r) * (γ : ℂ) ^ m = c1 * star c0 * (γ : ℂ) ^ (m + r)
        rw [pow_add]; ring
      · simp only [Pi.single_apply, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, one_mul, zero_mul,
          mul_zero, star_zero, zero_add]
        have htr1 : (∑ x : Fin m → Fin 2,
            ((1 - p0 : ℝ) : ℂ) * (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ m x *
              star (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ m x))) =
            ((1 - p0 : ℝ) : ℂ) *
              Core.cInner (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ m)
                (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ m) := by
          simp only [Core.cInner, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        rw [htr1, envBranch_inner_loc]; simp
    have hS_eq_GMH : rhoS_GMH c0 c1 θ m r =
        Why3Plus1SpinStatisticsAndEverettLoopholes.rhoSysGMH c0 c1 θ (m + r) := by
      rw [hS_mat, hrhoSys_mat (m + r)]
    have hout_mulVec : ∀ {α : Type} [Fintype α] (a b v : α → ℂ),
        Core.outerC a b *ᵥ v = Core.cInner b v • a := by
      intro α _ a b v
      ext i
      simp only [Core.outerC, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
        Core.cInner, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hSF_act : ∀ v : Fin 2 × (Fin m → Fin 2) → ℂ,
        rhoSF_GMH c0 c1 θ m r *ᵥ v =
          ((p0 : ℂ) * Core.cInner (phiSF 0) v +
            (c0 * star c1 * (γ : ℂ) ^ r) * Core.cInner (phiSF 1) v) • phiSF 0 +
          ((c1 * star c0 * (γ : ℂ) ^ r) * Core.cInner (phiSF 0) v +
            ((1 - p0 : ℝ) : ℂ) * Core.cInner (phiSF 1) v) • phiSF 1 := by
      intro v
      rw [hSF_eq]
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, hout_mulVec, smul_smul]
      module
    have hSF_sub : ∀ u : Fin 2 → ℂ,
        rhoSF_GMH c0 c1 θ m r *ᵥ (u 0 • phiSF 0 + u 1 • phiSF 1) =
          ((Why3Plus1SpinStatisticsAndEverettLoopholes.rhoSysGMH c0 c1 θ r *ᵥ u) 0) • phiSF 0 +
          ((Why3Plus1SpinStatisticsAndEverettLoopholes.rhoSysGMH c0 c1 θ r *ᵥ u) 1) • phiSF 1 := by
      intro u
      have hc0 : Core.cInner (phiSF 0) (u 0 • phiSF 0 + u 1 • phiSF 1) = u 0 := by
        rw [Core.cInner_add_right, Core.cInner_smul_right, Core.cInner_smul_right,
          hphi_orth 0 0, hphi_orth 0 1]
        simp
      have hc1 : Core.cInner (phiSF 1) (u 0 • phiSF 0 + u 1 • phiSF 1) = u 1 := by
        rw [Core.cInner_add_right, Core.cInner_smul_right, Core.cInner_smul_right,
          hphi_orth 1 0, hphi_orth 1 1]
        simp
      rw [hSF_act, hc0, hc1, hrhoSys_mat r]
      have hs0 : (!![(p0 : ℂ), c0 * star c1 * (γ : ℂ) ^ r;
            c1 * star c0 * (γ : ℂ) ^ r, ((1 - p0 : ℝ) : ℂ)] *ᵥ u) 0 =
          (p0 : ℂ) * u 0 + c0 * star c1 * (γ : ℂ) ^ r * u 1 := by
        dsimp only [Matrix.mulVec, dotProduct]
        rw [Fin.sum_univ_two]
        simp
      have hs1 : (!![(p0 : ℂ), c0 * star c1 * (γ : ℂ) ^ r;
            c1 * star c0 * (γ : ℂ) ^ r, ((1 - p0 : ℝ) : ℂ)] *ᵥ u) 1 =
          c1 * star c0 * (γ : ℂ) ^ r * u 0 + ((1 - p0 : ℝ) : ℂ) * u 1 := by
        dsimp only [Matrix.mulVec, dotProduct]
        rw [Fin.sum_univ_two]
        simp
      rw [hs0, hs1]
    have hSF_ker : ∀ w : Fin 2 × (Fin m → Fin 2) → ℂ,
        Core.cInner (phiSF 0) w = 0 → Core.cInner (phiSF 1) w = 0 →
        rhoSF_GMH c0 c1 θ m r *ᵥ w = 0 := by
      intro w hw0 hw1
      rw [hSF_act, hw0, hw1]
      simp
    have hF_eq : rhoF_GMH c0 c1 θ m r =
        (p0 : ℂ) • Core.outerC
          (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ m)
          (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ m) +
        ((1 - p0 : ℝ) : ℂ) • Core.outerC
          (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ m)
          (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ m) := by
      ext f1 f2
      simp only [rhoF_GMH, hSF_eq, SternGerlachAndNoSignalling.partialTraceA, Matrix.of_apply,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Core.outerC, phiSF, Core.vecKron,
        Fin.sum_univ_two, Pi.single_apply]
      simp
    have hF_act : ∀ v : (Fin m → Fin 2) → ℂ,
        rhoF_GMH c0 c1 θ m r *ᵥ v =
          ((p0 : ℂ) * Core.cInner (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ m) v) •
            Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ m +
          (((1 - p0 : ℝ) : ℂ) * Core.cInner (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ m) v) •
            Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ m := by
      intro v
      rw [hF_eq]
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, hout_mulVec, smul_smul]
    have hF_sub : ∀ u : Fin 2 → ℂ,
        rhoF_GMH c0 c1 θ m r *ᵥ
            (u 0 • Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ m +
              u 1 • Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ m) =
          ((matF_GMH p0 γ m *ᵥ u) 0) •
            Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ m +
          ((matF_GMH p0 γ m *ᵥ u) 1) •
            Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ m := by
      intro u
      have hc0 : Core.cInner (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ m)
          (u 0 • Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ m +
            u 1 • Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ m) =
          u 0 + (γ : ℂ) ^ m * u 1 := by
        rw [Core.cInner_add_right, Core.cInner_smul_right, Core.cInner_smul_right,
          envBranch_inner_loc, envBranch_inner_loc]
        simp only [↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, mul_one]
        dsimp only [γ]; ring
      have hc1 : Core.cInner (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ m)
          (u 0 • Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ m +
            u 1 • Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ m) =
          (γ : ℂ) ^ m * u 0 + u 1 := by
        rw [Core.cInner_add_right, Core.cInner_smul_right, Core.cInner_smul_right,
          envBranch_inner_loc, envBranch_inner_loc]
        simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, mul_one]
        dsimp only [γ]; ring
      rw [hF_act, hc0, hc1]
      dsimp only [matF_GMH]
      have hm0 : (!![(p0 : ℂ), (p0 : ℂ) * (γ : ℂ) ^ m;
            ((1 - p0 : ℝ) : ℂ) * (γ : ℂ) ^ m, ((1 - p0 : ℝ) : ℂ)] *ᵥ u) 0 =
          (p0 : ℂ) * (u 0 + (γ : ℂ) ^ m * u 1) := by
        dsimp only [Matrix.mulVec, dotProduct]
        rw [Fin.sum_univ_two]
        simp; ring
      have hm1 : (!![(p0 : ℂ), (p0 : ℂ) * (γ : ℂ) ^ m;
            ((1 - p0 : ℝ) : ℂ) * (γ : ℂ) ^ m, ((1 - p0 : ℝ) : ℂ)] *ᵥ u) 1 =
          ((1 - p0 : ℝ) : ℂ) * ((γ : ℂ) ^ m * u 0 + u 1) := by
        dsimp only [Matrix.mulVec, dotProduct]
        rw [Fin.sum_univ_two]
        simp; ring
      rw [hm0, hm1]
    have hF_ker : ∀ w : (Fin m → Fin 2) → ℂ,
        Core.cInner (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 0 θ m) w = 0 →
        Core.cInner (Why3Plus1SpinStatisticsAndEverettLoopholes.envBranch 1 θ m) w = 0 →
        rhoF_GMH c0 c1 θ m r *ᵥ w = 0 := by
      intro w hw0 hw1
      rw [hF_act, hw0, hw1]
      simp
    have hchar : ∀ k : ℕ,
        Matrix.trace (Why3Plus1SpinStatisticsAndEverettLoopholes.rhoSysGMH c0 c1 θ k) =
          ((lp k + lm k : ℝ) : ℂ) ∧
        (Why3Plus1SpinStatisticsAndEverettLoopholes.rhoSysGMH c0 c1 θ k).det =
          ((lp k * lm k : ℝ) : ℂ) ∧
        (Why3Plus1SpinStatisticsAndEverettLoopholes.rhoSysGMH c0 c1 θ k - (lp k : ℂ) • 1) *
          (Why3Plus1SpinStatisticsAndEverettLoopholes.rhoSysGMH c0 c1 θ k - (lm k : ℂ) • 1) = 0 ∧
        Matrix.trace (matF_GMH p0 γ k) = ((lp k + lm k : ℝ) : ℂ) ∧
        (matF_GMH p0 γ k).det = ((lp k * lm k : ℝ) : ℂ) ∧
        (matF_GMH p0 γ k - (lp k : ℂ) • 1) * (matF_GMH p0 γ k - (lm k : ℂ) • 1) = 0 := by
      intro k
      obtain ⟨_, _, hsum, hprod, _, _, _, hchP, _⟩ := gmh_lam_algebra p0 γ hp0_nn hp0_le1 hγ_le1 k
      have hsumC : (lp k : ℂ) + (lm k : ℂ) = 1 := by exact_mod_cast hsum
      have hsumR : ((lp k + lm k : ℝ) : ℂ) = 1 := by exact_mod_cast hsum
      have hprodC : (lp k : ℂ) * (lm k : ℂ) =
          ((p0 : ℂ) * ((1 - p0 : ℝ) : ℂ)) * (1 - ((γ : ℂ) ^ k) ^ 2) := by
        have hpow : γ ^ (2 * k) = (γ ^ k) ^ 2 := by rw [mul_comm 2 k, pow_mul]
        rw [hpow] at hprod
        have heq : (lp k : ℂ) * (lm k : ℂ) =
            ((p0 * (1 - p0) * (1 - (γ ^ k) ^ 2) : ℝ) : ℂ) := by
          exact_mod_cast hprod
        rw [heq]
        push_cast
        rfl
      have hc01 : (c0 * star c1) * (c1 * star c0) = (p0 : ℂ) * ((1 - p0 : ℝ) : ℂ) := by
        calc (c0 * star c1) * (c1 * star c0)
            = (c0 * star c0) * (c1 * star c1) := by ring
          _ = ((‖c0‖ ^ 2 : ℝ) : ℂ) * ((‖c1‖ ^ 2 : ℝ) : ℂ) := by
                rw [c_mul_conj_eq_norm_sq, c_mul_conj_eq_norm_sq]
          _ = (p0 : ℂ) * ((1 - p0 : ℝ) : ℂ) := by rw [hp1_eq]
      have htrS : Matrix.trace (Why3Plus1SpinStatisticsAndEverettLoopholes.rhoSysGMH c0 c1 θ k) =
          ((lp k + lm k : ℝ) : ℂ) := by
        rw [hrhoSys_mat k, hsumR]
        simp [Matrix.trace, Fin.sum_univ_two]
      have hdetS : (Why3Plus1SpinStatisticsAndEverettLoopholes.rhoSysGMH c0 c1 θ k).det =
          ((lp k * lm k : ℝ) : ℂ) := by
        rw [hrhoSys_mat k, Matrix.det_fin_two_of, Complex.ofReal_mul]
        calc (p0 : ℂ) * ((1 - p0 : ℝ) : ℂ) - c0 * star c1 * (γ : ℂ) ^ k * (c1 * star c0 * (γ : ℂ) ^ k)
            = (p0 : ℂ) * ((1 - p0 : ℝ) : ℂ) - ((c0 * star c1) * (c1 * star c0)) * ((γ : ℂ) ^ k) ^ 2 := by ring
          _ = (p0 : ℂ) * ((1 - p0 : ℝ) : ℂ) * (1 - ((γ : ℂ) ^ k) ^ 2) := by rw [hc01]; ring
          _ = (lp k : ℂ) * (lm k : ℂ) := hprodC.symm
      have h1p0 : ((1 - p0 : ℝ) : ℂ) = 1 - (p0 : ℂ) := by push_cast; rfl
      have hprodC' : (lp k : ℂ) * (lm k : ℂ) =
          ((p0 : ℂ) * (1 - (p0 : ℂ))) * (1 - ((γ : ℂ) ^ k) ^ 2) := by
        simpa only [h1p0] using hprodC
      have hc01' : (c0 * star c1) * (c1 * star c0) = (p0 : ℂ) * (1 - (p0 : ℂ)) := by
        simpa only [h1p0] using hc01
      have hchS : (Why3Plus1SpinStatisticsAndEverettLoopholes.rhoSysGMH c0 c1 θ k - (lp k : ℂ) • 1) *
          (Why3Plus1SpinStatisticsAndEverettLoopholes.rhoSysGMH c0 c1 θ k - (lm k : ℂ) • 1) = 0 := by
        rw [hrhoSys_mat k]
        ext i j
        rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
        · simp [Matrix.mul_apply, Fin.sum_univ_two]
          simp only [← Complex.star_def]
          linear_combination ((γ : ℂ) ^ k) ^ 2 * hc01' + hprodC' - (p0 : ℂ) * hsumC
        · simp [Matrix.mul_apply, Fin.sum_univ_two]
          simp only [← Complex.star_def]
          linear_combination -(c0 * star c1 * (γ : ℂ) ^ k) * hsumC
        · simp [Matrix.mul_apply, Fin.sum_univ_two]
          simp only [← Complex.star_def]
          linear_combination -(c1 * star c0 * (γ : ℂ) ^ k) * hsumC
        · simp [Matrix.mul_apply, Fin.sum_univ_two]
          simp only [← Complex.star_def]
          linear_combination ((γ : ℂ) ^ k) ^ 2 * hc01' + hprodC' - (1 - (p0 : ℂ)) * hsumC
      have htrF : Matrix.trace (matF_GMH p0 γ k) = ((lp k + lm k : ℝ) : ℂ) := by
        rw [matF_GMH, hsumR]
        simp [Matrix.trace, Fin.sum_univ_two]
      have hdetF : (matF_GMH p0 γ k).det = ((lp k * lm k : ℝ) : ℂ) := by
        rw [matF_GMH, Matrix.det_fin_two_of, Complex.ofReal_mul, hprodC]
        ring
      have hchF : (matF_GMH p0 γ k - (lp k : ℂ) • 1) * (matF_GMH p0 γ k - (lm k : ℂ) • 1) = 0 := by
        rw [matF_GMH]
        ext i j
        rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
        · simp [Matrix.mul_apply, Fin.sum_univ_two]
          linear_combination hprodC' - (p0 : ℂ) * hsumC
        · simp [Matrix.mul_apply, Fin.sum_univ_two]
          linear_combination -((p0 : ℂ) * (γ : ℂ) ^ k) * hsumC
        · simp [Matrix.mul_apply, Fin.sum_univ_two]
          linear_combination -((1 - (p0 : ℂ)) * (γ : ℂ) ^ k) * hsumC
        · simp [Matrix.mul_apply, Fin.sum_univ_two]
          linear_combination hprodC' - (1 - (p0 : ℂ)) * hsumC
      exact ⟨htrS, hdetS, hchS, htrF, hdetF, hchF⟩
    exact ⟨hS_mat, hS_eq_GMH, hSF_sub, hSF_ker, hF_sub, hF_ker, hchar⟩
  have h2 : ∀ (p0 : ℝ) (N m : ℕ), 0 ≤ p0 → p0 ≤ 1 → 0 < m → m < N →
      gmhMutualInfo p0 0 N m = binEntropy p0 ∧
      gmhMutualInfo p0 0 N N = 2 * binEntropy p0 := by
    intro p0 N m hp0 hp1 hm hmN
    have hN : 0 < N := lt_trans hm hmN
    have hNm : 0 < N - m := Nat.sub_pos_of_lt hmN
    have hS_N : binEntropy (gmhLamPlus p0 0 N) = binEntropy p0 := by
      rw [gmhLamPlus_zero_eq_max p0 hp0 hp1 N hN, binEntropy_max_eq]
    have hS_m : binEntropy (gmhLamPlus p0 0 m) = binEntropy p0 := by
      rw [gmhLamPlus_zero_eq_max p0 hp0 hp1 m hm, binEntropy_max_eq]
    have hS_Nm : binEntropy (gmhLamPlus p0 0 (N - m)) = binEntropy p0 := by
      rw [gmhLamPlus_zero_eq_max p0 hp0 hp1 (N - m) hNm, binEntropy_max_eq]
    have hS_0 : binEntropy (gmhLamPlus p0 0 0) = 0 := by
      have hlam0 : gmhLamPlus p0 0 0 = 1 := by
        unfold gmhLamPlus
        simp
      rw [hlam0, binEntropy_one]
    refine ⟨?_, ?_⟩
    · unfold gmhMutualInfo; rw [hS_N, hS_m, hS_Nm]; ring
    · unfold gmhMutualInfo; rw [hS_N, Nat.sub_self, hS_0]; ring
  have h3 : ∀ (p0 θ : ℝ), 0 ≤ p0 → p0 ≤ 1 → |Real.cos (2 * θ)| < 1 →
      Tendsto (fun k : ℕ => binEntropy (gmhLamPlus p0 (Real.cos (2 * θ)) k))
        atTop (𝓝 (binEntropy p0)) ∧
      Tendsto (fun m : ℕ => gmhMutualInfo p0 (Real.cos (2 * θ)) (2 * m) m)
        atTop (𝓝 (binEntropy p0)) := by
    intro p0 θ hp0 hp1 hcos
    set γ := Real.cos (2 * θ)
    have hγ2_abs : |γ ^ 2| < 1 := by
      rw [abs_pow]
      have hlt : |γ| ^ 2 < 1 ^ 2 := sq_lt_sq' (by linarith [abs_nonneg γ]) hcos
      simpa using hlt
    have hγ2_lim : Tendsto (fun k : ℕ => γ ^ (2 * k)) atTop (𝓝 0) := by
      have ht := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hγ2_abs
      refine ht.congr fun k => ?_
      rw [pow_mul]
    have hlam_lim : Tendsto (fun k : ℕ => gmhLamPlus p0 γ k) atTop (𝓝 (max p0 (1 - p0))) := by
      have hsub : Tendsto (fun k : ℕ => 1 - 4 * p0 * (1 - p0) * (1 - γ ^ (2 * k)))
          atTop (𝓝 ((1 - 2 * p0) ^ 2)) := by
        have ht1 : Tendsto (fun k : ℕ => 1 - 4 * p0 * (1 - p0) * (1 - γ ^ (2 * k)))
            atTop (𝓝 (1 - 4 * p0 * (1 - p0) * (1 - 0))) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_const_nhds.sub hγ2_lim))
        have hsq1 : 1 - 4 * p0 * (1 - p0) = (1 - 2 * p0) ^ 2 := by ring
        rwa [sub_zero, mul_one, hsq1] at ht1
      have hsqrt : Tendsto (fun k : ℕ => Real.sqrt (1 - 4 * p0 * (1 - p0) * (1 - γ ^ (2 * k))))
          atTop (𝓝 |1 - 2 * p0|) := by
        have hc := Real.continuous_sqrt.continuousAt.tendsto.comp hsub
        rw [Real.sqrt_sq_eq_abs] at hc
        exact hc
      have hdiv : Tendsto (fun k : ℕ => gmhLamPlus p0 γ k) atTop (𝓝 ((1 + |1 - 2 * p0|) / 2)) :=
        (tendsto_const_nhds.add hsqrt).div_const 2
      have hmax : (1 + |1 - 2 * p0|) / 2 = max p0 (1 - p0) := by
        rcases le_total (2 * p0) 1 with h | h
        · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
        · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
      rwa [hmax] at hdiv
    have hS_lim : Tendsto (fun k : ℕ => binEntropy (gmhLamPlus p0 γ k)) atTop (𝓝 (binEntropy p0)) := by
      have hcont : Continuous binEntropy := by
        unfold binEntropy Why3Plus1SpinStatisticsAndEverettLoopholes.vnEntropy
        have hf : (fun p : ℝ => ∑ i : Fin 2, -(![p, 1 - p] i * Real.log (![p, 1 - p] i))) =
            fun p : ℝ => -(p * Real.log p) + -((1 - p) * Real.log (1 - p)) := by
          ext p
          rw [Fin.sum_univ_two]
          simp
        rw [hf]
        exact (Real.continuous_mul_log.neg).add ((Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).neg)
      have ht := hcont.continuousAt.tendsto.comp hlam_lim
      rwa [binEntropy_max_eq] at ht
    have h2m_lim : Tendsto (fun m : ℕ => binEntropy (gmhLamPlus p0 γ (2 * m)))
        atTop (𝓝 (binEntropy p0)) := by
      have hmul : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
      exact hS_lim.comp hmul
    have hMI_lim : Tendsto (fun m : ℕ => gmhMutualInfo p0 γ (2 * m) m) atTop (𝓝 (binEntropy p0)) := by
      have hsub_m : Tendsto (fun m : ℕ => binEntropy (gmhLamPlus p0 γ (2 * m)) +
          binEntropy (gmhLamPlus p0 γ m) - binEntropy (gmhLamPlus p0 γ m))
          atTop (𝓝 (binEntropy p0 + binEntropy p0 - binEntropy p0)) :=
        (h2m_lim.add hS_lim).sub hS_lim
      rw [add_sub_cancel_right] at hsub_m
      refine hsub_m.congr fun m => ?_
      unfold gmhMutualInfo
      have h2m : 2 * m - m = m := by omega
      rw [h2m]
    exact ⟨hS_lim, hMI_lim⟩
  exact ⟨h1, h2, h3⟩


/-! ### §4c Wigner's Friend Linearity-vs-Definiteness No-Go (`CRY-181`, open) -/

private lemma wigner_friend_linearity_vs_definiteness_nogo :
    (∀ {αS αA : Type} [Fintype αS] [Fintype αA]
      (ψS0 ψS1 : αS → ℂ) (φReady φA0 φA1 : αA → ℂ)
      (U : (αS × αA → ℂ) →ₗ[ℂ] (αS × αA → ℂ)),
      Core.cInner ψS0 ψS0 = 1 → Core.cInner ψS1 ψS1 = 1 → Core.cInner ψS0 ψS1 = 0 →
      Core.cInner φA0 φA0 = 1 → Core.cInner φA1 φA1 = 1 → Core.cInner φA0 φA1 = 0 →
      U (Core.vecKron ψS0 φReady) = Core.vecKron ψS0 φA0 →
      U (Core.vecKron ψS1 φReady) = Core.vecKron ψS1 φA1 →
      ∀ α β : ℂ, ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 → α ≠ 0 → β ≠ 0 →
        let Φ := U (Core.vecKron (α • ψS0 + β • ψS1) φReady)
        let ketS : Fin 2 → αS → ℂ := ![ψS0, ψS1]
        let ketA : Fin 2 → αA → ℂ := ![φA0, φA1]
        let C : Matrix (Fin 2) (Fin 2) ℂ :=
          Matrix.of fun i j => Core.cInner (Core.vecKron (ketS i) (ketA j)) Φ
        let ρ_S := SternGerlachAndNoSignalling.partialTraceB (Core.outerC Φ Φ)
        let X_SA := Core.outerC (Core.vecKron ψS0 φA0) (Core.vecKron ψS1 φA1) +
          Core.outerC (Core.vecKron ψS1 φA1) (Core.vecKron ψS0 φA0)
        let ρ_mix := ((‖α‖ ^ 2 : ℝ) : ℂ) • Core.outerC (Core.vecKron ψS0 φA0) (Core.vecKron ψS0 φA0) +
          ((‖β‖ ^ 2 : ℝ) : ℂ) • Core.outerC (Core.vecKron ψS1 φA1) (Core.vecKron ψS1 φA1)
        Φ = α • Core.vecKron ψS0 φA0 + β • Core.vecKron ψS1 φA1 ∧
        C = !![α, 0; 0, β] ∧
        C.det = α * β ∧ C.det ≠ 0 ∧
        (∀ u : αS → ℂ, ∀ v : αA → ℂ, Φ ≠ Core.vecKron u v) ∧
        ρ_S = ((‖α‖ ^ 2 : ℝ) : ℂ) • Core.outerC ψS0 ψS0 +
          ((‖β‖ ^ 2 : ℝ) : ℂ) • Core.outerC ψS1 ψS1 ∧
        Matrix.trace (ρ_S * ρ_S) = ((1 - 2 * ‖α‖ ^ 2 * ‖β‖ ^ 2 : ℝ) : ℂ) ∧
        (Matrix.trace (ρ_S * ρ_S)).re < 1 ∧
        0 < binEntropy (‖α‖ ^ 2) ∧
        Core.expVal X_SA Φ = 2 * (star α * β).re ∧
        Matrix.trace (ρ_mix * X_SA) = 0) ∧
    (∀ (U : (Fin 16 × Fin 2 → ℂ) →ₗ[ℂ] (Fin 16 × Fin 2 → ℂ))
      (φReady φA0 φA1 : Fin 2 → ℂ),
      Core.cInner φA0 φA0 = 1 → Core.cInner φA1 φA1 = 1 → Core.cInner φA0 φA1 = 0 →
      U (Core.vecKron (copy1Ket 0) φReady) = Core.vecKron (copy1Ket 0) φA0 →
      U (Core.vecKron (copy1Ket 1) φReady) = Core.vecKron (copy1Ket 1) φA1 →
      ∀ α β : ℂ, ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 → α ≠ 0 → β ≠ 0 →
        ∀ u : Fin 16 → ℂ, ∀ v : Fin 2 → ℂ,
          U (Core.vecKron (α • copy1Ket 0 + β • copy1Ket 1) φReady) ≠ Core.vecKron u v) := by
  have hgen : ∀ {αS αA : Type} [Fintype αS] [Fintype αA]
      (ψS0 ψS1 : αS → ℂ) (φReady φA0 φA1 : αA → ℂ)
      (U : (αS × αA → ℂ) →ₗ[ℂ] (αS × αA → ℂ)),
      Core.cInner ψS0 ψS0 = 1 → Core.cInner ψS1 ψS1 = 1 → Core.cInner ψS0 ψS1 = 0 →
      Core.cInner φA0 φA0 = 1 → Core.cInner φA1 φA1 = 1 → Core.cInner φA0 φA1 = 0 →
      U (Core.vecKron ψS0 φReady) = Core.vecKron ψS0 φA0 →
      U (Core.vecKron ψS1 φReady) = Core.vecKron ψS1 φA1 →
      ∀ α β : ℂ, ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 → α ≠ 0 → β ≠ 0 →
        let Φ := U (Core.vecKron (α • ψS0 + β • ψS1) φReady)
        let ketS : Fin 2 → αS → ℂ := ![ψS0, ψS1]
        let ketA : Fin 2 → αA → ℂ := ![φA0, φA1]
        let C : Matrix (Fin 2) (Fin 2) ℂ :=
          Matrix.of fun i j => Core.cInner (Core.vecKron (ketS i) (ketA j)) Φ
        let ρ_S := SternGerlachAndNoSignalling.partialTraceB (Core.outerC Φ Φ)
        let X_SA := Core.outerC (Core.vecKron ψS0 φA0) (Core.vecKron ψS1 φA1) +
          Core.outerC (Core.vecKron ψS1 φA1) (Core.vecKron ψS0 φA0)
        let ρ_mix := ((‖α‖ ^ 2 : ℝ) : ℂ) • Core.outerC (Core.vecKron ψS0 φA0) (Core.vecKron ψS0 φA0) +
          ((‖β‖ ^ 2 : ℝ) : ℂ) • Core.outerC (Core.vecKron ψS1 φA1) (Core.vecKron ψS1 φA1)
        Φ = α • Core.vecKron ψS0 φA0 + β • Core.vecKron ψS1 φA1 ∧
        C = !![α, 0; 0, β] ∧
        C.det = α * β ∧ C.det ≠ 0 ∧
        (∀ u : αS → ℂ, ∀ v : αA → ℂ, Φ ≠ Core.vecKron u v) ∧
        ρ_S = ((‖α‖ ^ 2 : ℝ) : ℂ) • Core.outerC ψS0 ψS0 +
          ((‖β‖ ^ 2 : ℝ) : ℂ) • Core.outerC ψS1 ψS1 ∧
        Matrix.trace (ρ_S * ρ_S) = ((1 - 2 * ‖α‖ ^ 2 * ‖β‖ ^ 2 : ℝ) : ℂ) ∧
        (Matrix.trace (ρ_S * ρ_S)).re < 1 ∧
        0 < binEntropy (‖α‖ ^ 2) ∧
        Core.expVal X_SA Φ = 2 * (star α * β).re ∧
        Matrix.trace (ρ_mix * X_SA) = 0 := by
    intro αS αA _ _ ψS0 ψS1 φReady φA0 φA1 U hS00 hS11 hS01 hA00 hA11 hA01 hU0 hU1
      α β hsum1 hα hβ Φ ketS ketA C ρ_S X_SA ρ_mix
    have hS10 : Core.cInner ψS1 ψS0 = 0 := by
      rw [Core.cInner_conj_symm, hS01, star_zero]
    have hA10 : Core.cInner φA1 φA0 = 0 := by
      rw [Core.cInner_conj_symm, hA01, star_zero]
    have hk_add : Core.vecKron (α • ψS0 + β • ψS1) φReady =
        α • Core.vecKron ψS0 φReady + β • Core.vecKron ψS1 φReady := by
      ext p
      simp [Core.vecKron]
      ring
    have hΦ : Φ = α • Core.vecKron ψS0 φA0 + β • Core.vecKron ψS1 φA1 := by
      dsimp only [Φ]
      rw [hk_add, U.map_add, U.map_smul, U.map_smul, hU0, hU1]
    have hC : C = !![α, 0; 0, β] := by
      ext i j
      dsimp only [C]
      rw [Matrix.of_apply, hΦ,
        Core.cInner_add_right, Core.cInner_smul_right, Core.cInner_smul_right,
        Core.cInner_vecKron, Core.cInner_vecKron]
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
      · simp [ketS, ketA, hS00, hA00, hS01, hA01]
      · simp [ketS, ketA, hS00, hA10, hS01, hA11]
      · simp [ketS, ketA, hS10, hA00, hS11, hA01]
      · simp [ketS, ketA, hS10, hS11, hA11]
    have hdet : C.det = α * β := by
      rw [hC, Matrix.det_fin_two_of]
      ring
    have hdet_ne : C.det ≠ 0 := by rw [hdet]; exact mul_ne_zero hα hβ
    have hno_prod : ∀ u : αS → ℂ, ∀ v : αA → ℂ, Φ ≠ Core.vecKron u v := by
      intro u v heq
      let Cu : Matrix (Fin 2) (Fin 2) ℂ :=
        Matrix.of fun i j => Core.cInner (Core.vecKron (ketS i) (ketA j)) (Core.vecKron u v)
      have hCu_eq : C = Cu := by
        ext i j
        dsimp only [C, Cu]
        rw [heq]
      have hCu_det : Cu.det = 0 := by
        dsimp only [Cu]
        rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, Core.cInner_vecKron]
        ring
      rw [hCu_eq, hCu_det] at hdet_ne
      exact hdet_ne rfl
    have hρS : ρ_S = ((‖α‖ ^ 2 : ℝ) : ℂ) • Core.outerC ψS0 ψS0 +
        ((‖β‖ ^ 2 : ℝ) : ℂ) • Core.outerC ψS1 ψS1 := by
      ext s1 s2
      simp only [ρ_S, hΦ, SternGerlachAndNoSignalling.partialTraceB, Matrix.of_apply, Core.outerC,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply]
      have hexp : (∑ b : αA,
          (α * Core.vecKron ψS0 φA0 (s1, b) + β * Core.vecKron ψS1 φA1 (s1, b)) *
            star (α * Core.vecKron ψS0 φA0 (s2, b) + β * Core.vecKron ψS1 φA1 (s2, b))) =
          (α * star α) * (ψS0 s1 * star (ψS0 s2)) * Core.cInner φA0 φA0 +
          (α * star β) * (ψS0 s1 * star (ψS1 s2)) * Core.cInner φA1 φA0 +
          (β * star α) * (ψS1 s1 * star (ψS0 s2)) * Core.cInner φA0 φA1 +
          (β * star β) * (ψS1 s1 * star (ψS1 s2)) * Core.cInner φA1 φA1 := by
        have hterm : ∀ b : αA,
            (α * Core.vecKron ψS0 φA0 (s1, b) + β * Core.vecKron ψS1 φA1 (s1, b)) *
              star (α * Core.vecKron ψS0 φA0 (s2, b) + β * Core.vecKron ψS1 φA1 (s2, b)) =
            ((α * star α) * (ψS0 s1 * star (ψS0 s2))) * (star (φA0 b) * φA0 b) +
            ((α * star β) * (ψS0 s1 * star (ψS1 s2))) * (star (φA1 b) * φA0 b) +
            ((β * star α) * (ψS1 s1 * star (ψS0 s2))) * (star (φA0 b) * φA1 b) +
            ((β * star β) * (ψS1 s1 * star (ψS1 s2))) * (star (φA1 b) * φA1 b) := by
          intro b
          simp only [Core.vecKron, star_add, star_mul']
          ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        rfl
      rw [hexp, hA00, hA11, hA01, hA10, c_mul_conj_eq_norm_sq, c_mul_conj_eq_norm_sq]
      ring
    have hout_mul : ∀ a b c d : αS → ℂ,
        Core.outerC a b * Core.outerC c d = Core.cInner b c • Core.outerC a d := by
      intro a b c d
      ext i j
      simp only [Core.outerC, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        Core.cInner, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hout_tr : ∀ a b : αS → ℂ, Matrix.trace (Core.outerC a b) = Core.cInner b a := by
      intro a b
      simp only [Matrix.trace, Matrix.diag, Core.outerC, Matrix.of_apply, Core.cInner]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hρ_sq_tr : Matrix.trace (ρ_S * ρ_S) = ((1 - 2 * ‖α‖ ^ 2 * ‖β‖ ^ 2 : ℝ) : ℂ) := by
      rw [hρS, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, hout_mul, hout_mul, hout_mul, hout_mul,
        hS00, hS11, hS01, hS10]
      simp only [zero_smul, smul_zero, add_zero, zero_add, one_smul, smul_smul,
        Matrix.trace_add, Matrix.trace_smul, hout_tr, hS00, hS11, smul_eq_mul, mul_one]
      have hsq : ((‖α‖ ^ 2 : ℝ) : ℂ) * ((‖α‖ ^ 2 : ℝ) : ℂ) +
          ((‖β‖ ^ 2 : ℝ) : ℂ) * ((‖β‖ ^ 2 : ℝ) : ℂ) =
          ((1 - 2 * ‖α‖ ^ 2 * ‖β‖ ^ 2 : ℝ) : ℂ) := by
        have hR : ‖α‖ ^ 2 * ‖α‖ ^ 2 + ‖β‖ ^ 2 * ‖β‖ ^ 2 = 1 - 2 * ‖α‖ ^ 2 * ‖β‖ ^ 2 := by
          nlinarith
        exact_mod_cast hR
      exact hsq
    have hpur_lt : (Matrix.trace (ρ_S * ρ_S)).re < 1 := by
      rw [hρ_sq_tr, Complex.ofReal_re]
      have ha2 : 0 < ‖α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hα)
      have hb2 : 0 < ‖β‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hβ)
      nlinarith
    have hS_pos : 0 < binEntropy (‖α‖ ^ 2) := by
      have ha2_pos : 0 < ‖α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hα)
      have hb2_pos : 0 < ‖β‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hβ)
      have ha2_lt1 : ‖α‖ ^ 2 < 1 := by linarith
      have hl1 : Real.log (‖α‖ ^ 2) < 0 := Real.log_neg ha2_pos ha2_lt1
      have hl2 : Real.log (1 - ‖α‖ ^ 2) < 0 := Real.log_neg (by linarith) (by linarith)
      unfold binEntropy Why3Plus1SpinStatisticsAndEverettLoopholes.vnEntropy
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have t1 : 0 < -(‖α‖ ^ 2 * Real.log (‖α‖ ^ 2)) := by nlinarith
      have t2 : 0 < -((1 - ‖α‖ ^ 2) * Real.log (1 - ‖α‖ ^ 2)) := by nlinarith
      linarith
    have hv0_norm : Core.cInner (Core.vecKron ψS0 φA0) (Core.vecKron ψS0 φA0) = 1 := by
      rw [Core.cInner_vecKron, hS00, hA00, mul_one]
    have hv1_norm : Core.cInner (Core.vecKron ψS1 φA1) (Core.vecKron ψS1 φA1) = 1 := by
      rw [Core.cInner_vecKron, hS11, hA11, mul_one]
    have hv01_orth : Core.cInner (Core.vecKron ψS0 φA0) (Core.vecKron ψS1 φA1) = 0 := by
      rw [Core.cInner_vecKron, hS01, hA01, mul_zero]
    have hv10_orth : Core.cInner (Core.vecKron ψS1 φA1) (Core.vecKron ψS0 φA0) = 0 := by
      rw [Core.cInner_vecKron, hS10, hA10, mul_zero]
    have hout_mulVec_prod : ∀ (a b v : αS × αA → ℂ),
        Core.outerC a b *ᵥ v = Core.cInner b v • a := by
      intro a b v
      ext i
      simp only [Core.outerC, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
        Core.cInner, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hexp_X : Core.expVal X_SA Φ = 2 * (star α * β).re := by
      unfold Core.expVal
      have hX_Phi : X_SA *ᵥ Φ = β • Core.vecKron ψS0 φA0 + α • Core.vecKron ψS1 φA1 := by
        dsimp only [X_SA]
        rw [Matrix.add_mulVec, hout_mulVec_prod, hout_mulVec_prod, hΦ,
          Core.cInner_add_right, Core.cInner_smul_right, Core.cInner_smul_right,
          Core.cInner_add_right, Core.cInner_smul_right, Core.cInner_smul_right,
          hv0_norm, hv1_norm, hv01_orth, hv10_orth]
        simp
      rw [hX_Phi, hΦ, Core.cInner_add_left, Core.cInner_add_right, Core.cInner_add_right,
        Core.cInner_smul_left, Core.cInner_smul_left, Core.cInner_smul_left, Core.cInner_smul_left,
        Core.cInner_smul_right, Core.cInner_smul_right, Core.cInner_smul_right, Core.cInner_smul_right,
        hv0_norm, hv1_norm, hv01_orth, hv10_orth]
      simp only [mul_zero, mul_one, add_zero, zero_add, Complex.add_re]
      have hre : (star α * β + star β * α).re = 2 * (star α * β).re := by
        have hs : star β * α = star (star α * β) := by
          simp only [star_mul', star_star]; ring
        rw [hs, Complex.add_re, Complex.star_def, Complex.conj_re]
        ring
      exact hre
    have hout_mul_prod : ∀ a b c d : αS × αA → ℂ,
        Core.outerC a b * Core.outerC c d = Core.cInner b c • Core.outerC a d := by
      intro a b c d
      ext i j
      simp only [Core.outerC, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        Core.cInner, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hout_tr_prod : ∀ a b : αS × αA → ℂ, Matrix.trace (Core.outerC a b) = Core.cInner b a := by
      intro a b
      simp only [Matrix.trace, Matrix.diag, Core.outerC, Matrix.of_apply, Core.cInner]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have htr_mix : Matrix.trace (ρ_mix * X_SA) = 0 := by
      dsimp only [ρ_mix, X_SA]
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.smul_mul, hout_mul_prod, hout_mul_prod, hout_mul_prod, hout_mul_prod,
        hv0_norm, hv1_norm, hv01_orth, hv10_orth]
      simp only [zero_smul, smul_zero, add_zero, zero_add, one_smul, Matrix.trace_add,
        Matrix.trace_smul, hout_tr_prod, hv01_orth, hv10_orth, smul_eq_mul, mul_zero]
    exact ⟨hΦ, hC, hdet, hdet_ne, hno_prod, hρS, hρ_sq_tr, hpur_lt, hS_pos, hexp_X, htr_mix⟩
  refine ⟨hgen, fun U φReady φA0 φA1 hA00 hA11 hA01 hU0 hU1 α β hsum1 hα hβ u v => ?_⟩
  have horth := copy1Quartet_charges_and_casimirs.2.2.2.2.2.2.1
  exact (hgen (copy1Ket 0) (copy1Ket 1) φReady φA0 φA1 U
    (by simpa using horth 0 0) (by simpa using horth 1 1) (by simpa using horth 0 1)
    hA00 hA11 hA01 hU0 hU1 α β hsum1 hα hβ).2.2.2.2.1 u v


/-! ### §4d Direct `E_8` Root-Summed 1-Loop EM Screening Beta & `RG_scaling_degeneracy` (`CRY-152`, open) -/

/-- Direct `E_8` root-summed electric-charge Dynkin sum `sum_{r in L} Q(r)^2`. -/
def dynkinQ (L : List (Fin 8 → ℤ)) : ℚ :=
  (L.map fun r => WeinbergAngle.qEM r ^ 2).sum

/-- Direct `E_8` root-summed 1-loop electromagnetic beta `b_EM = (5/3) b_1 + b_2`. -/
def bEMFromRoots (L_Weyl L_Higgs : List (Fin 8 → ℤ)) : ℚ :=
  (5 / 3 : ℚ) * WeinbergAngle.b1FromRoots L_Weyl L_Higgs +
    WeinbergAngle.b2FromRoots L_Weyl L_Higgs

/-- Parametric 1-loop EM beta `b_EM(N_gen, n_H, k_10) = (5/3) b_1 + b_2`. -/
def bEM (N_gen n_H k_10 : ℚ) : ℚ :=
  (5 / 3 : ℚ) * WeinbergAngle.beta1 N_gen n_H k_10 +
    WeinbergAngle.beta2 N_gen n_H k_10

/-- Combined inverse EM coupling `(5/3) a1^{-1} + a2^{-1}` from `(U(1)_Y, SU(2)_L)`. -/
noncomputable def invAlphaEM_from_12 (a1inv a2inv : ℝ) : ℝ :=
  (5 / 3 : ℝ) * a1inv + a2inv

private lemma dynkinQ_eq_T2_add_53_T1 (L : List (Fin 8 → ℤ))
    (hmix : (L.map fun r => GaugeAnomaliesAndChirality.qT3L r * GaugeAnomaliesAndChirality.qY r).sum = 0) :
    dynkinQ L = WeinbergAngle.dynkinT2 L + (5 / 3 : ℚ) * WeinbergAngle.dynkinT1 L := by
  have hsum_split : ∀ L' : List (Fin 8 → ℤ),
      (L'.map fun r => WeinbergAngle.qEM r ^ 2).sum =
        (L'.map fun r => GaugeAnomaliesAndChirality.qT3L r ^ 2).sum +
        2 * (L'.map fun r => GaugeAnomaliesAndChirality.qT3L r * GaugeAnomaliesAndChirality.qY r).sum +
        (L'.map fun r => GaugeAnomaliesAndChirality.qY r ^ 2).sum := by
    intro L'
    induction L' with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      simp only [WeinbergAngle.qEM]
      ring
  unfold dynkinQ WeinbergAngle.dynkinT2 WeinbergAngle.dynkinT1
  rw [hsum_split L, hmix]
  ring

private lemma higgs1_mix_zero_chk :
    ((WeinbergAngle.higgsDoubletRoots 1).map fun r => EdgeAxes.twoT3 r * EdgeAxes.sixY r).sum = 0 ∧
    (WeinbergAngle.d5WRoots2.map fun r => EdgeAxes.twoT3 r * EdgeAxes.sixY r).sum = 0 := by
  decide +kernel

private lemma e8_em_beta_screening_landau_pole_and_rg_degeneracy :
    (dynkinQ WeinbergAngle.d5WRoots2 = 2 ∧
      dynkinQ StandardModelBase.copyList3 = 16 ∧
      dynkinQ (WeinbergAngle.higgsDoubletRoots 1) = 1 ∧
      bEMFromRoots StandardModelBase.copyList3 (WeinbergAngle.higgsDoubletRoots 1) =
        -(11 / 3 : ℚ) * dynkinQ WeinbergAngle.d5WRoots2 +
        (2 / 3 : ℚ) * dynkinQ StandardModelBase.copyList3 +
        (1 / 3 : ℚ) * dynkinQ (WeinbergAngle.higgsDoubletRoots 1) ∧
      bEMFromRoots StandardModelBase.copyList3 (WeinbergAngle.higgsDoubletRoots 1) = 11 / 3 ∧
      0 < bEMFromRoots StandardModelBase.copyList3 (WeinbergAngle.higgsDoubletRoots 1) ∧
      (bEM 3 1 0 = 11 / 3 ∧ bEM 4 1 0 = 65 / 9 ∧ bEM 3 2 0 = 4 ∧ bEM 3 1 3 = 9) ∧
      ((4 / 3 : ℚ) * 1 = 4 / 3 ∧
       (4 / 3 : ℚ) * (1 + 3 * (2 / 3 : ℚ) ^ 2 + 3 * (-(1 / 3 : ℚ)) ^ 2) = 32 / 9 ∧
       (4 / 3 : ℚ) * (3 * 1 + 2 * 3 * (2 / 3 : ℚ) ^ 2 + 3 * 3 * (-(1 / 3 : ℚ)) ^ 2) = 80 / 9 ∧
       (4 / 3 : ℚ) * 3 * (1 + 3 * (2 / 3 : ℚ) ^ 2 + 3 * (-(1 / 3 : ℚ)) ^ 2) = 32 / 3)) ∧
    ((∀ a0 b1 b2 mu mu0 : ℝ, a0 ≠ 0 →
        invAlphaEM_from_12 (WeinbergAngle.invAlphaRG a0 b1 mu mu0)
          (WeinbergAngle.invAlphaRG a0 b2 mu mu0) =
          WeinbergAngle.invAlphaRG ((3 / 8 : ℝ) * a0) ((5 / 3 : ℝ) * b1 + b2) mu mu0) ∧
      (∀ a0 b1 b2 mu0 : ℝ, a0 ≠ 0 → 0 < mu0 →
        (invAlphaEM_from_12 (WeinbergAngle.invAlphaRG a0 b1 mu0 mu0)
          (WeinbergAngle.invAlphaRG a0 b2 mu0 mu0))⁻¹ = (3 / 8 : ℝ) * a0) ∧
      (∀ aEM0 bEM_val mu0 : ℝ, 0 < aEM0 → 0 < bEM_val → 0 < mu0 →
        StrictAntiOn (fun mu => WeinbergAngle.invAlphaRG aEM0 bEM_val mu mu0) (Set.Ioi 0) ∧
        let mu_Landau := mu0 * Real.exp (2 * Real.pi / (bEM_val * aEM0))
        mu0 < mu_Landau ∧
        WeinbergAngle.invAlphaRG aEM0 bEM_val mu_Landau mu0 = 0) ∧
      (∀ a0 mu0 : ℝ, 0 < a0 → 0 < mu0 →
        StrictMonoOn (fun mu => WeinbergAngle.invAlphaRG a0 (-7) mu mu0) (Set.Ioi 0) ∧
        Tendsto (fun mu => WeinbergAngle.invAlphaRG a0 (-7) mu mu0) atTop atTop)) ∧
    ((∀ a0 mu mu0 c : ℝ, 0 < a0 → 0 < mu → 0 < mu0 → 0 < c →
        let a0' := c * a0
        let mu' := mu0 * (mu / mu0) ^ c⁻¹
        let b1 := (41 / 10 : ℝ)
        let b2 := (-19 / 6 : ℝ)
        invAlphaEM_from_12 (WeinbergAngle.invAlphaRG a0' b1 mu' mu0)
          (WeinbergAngle.invAlphaRG a0' b2 mu' mu0) =
          c⁻¹ * invAlphaEM_from_12 (WeinbergAngle.invAlphaRG a0 b1 mu mu0)
            (WeinbergAngle.invAlphaRG a0 b2 mu mu0) ∧
        WeinbergAngle.invAlphaRG a0' b2 mu' mu0 /
          invAlphaEM_from_12 (WeinbergAngle.invAlphaRG a0' b1 mu' mu0)
            (WeinbergAngle.invAlphaRG a0' b2 mu' mu0) =
          WeinbergAngle.invAlphaRG a0 b2 mu mu0 /
            invAlphaEM_from_12 (WeinbergAngle.invAlphaRG a0 b1 mu mu0)
              (WeinbergAngle.invAlphaRG a0 b2 mu mu0)) ∧
      ((25 : ℚ) * ((8 / 3 : ℚ) + bEM 3 1 0 * (1 / 10 : ℚ)) = 455 / 6 ∧
       (40 : ℚ) * ((8 / 3 : ℚ) + bEM 3 1 0 * (1 / 10 : ℚ)) = 364 / 3 ∧
       WeinbergAngle.sin2_x (41 / 10) (-19 / 6) (1 / 10) = 41 / 182)) := by
  have hD := WeinbergAngle.E8_rootSummed_dynkin_and_betas
  have hC := WeinbergAngle.cartan_traces_universal_across_E8
  have hhmix : ∀ L : List (Fin 8 → ℤ),
      (L.map fun r => EdgeAxes.twoT3 r * EdgeAxes.sixY r).sum = 0 →
      (L.map fun r => GaugeAnomaliesAndChirality.qT3L r * GaugeAnomaliesAndChirality.qY r).sum = 0 := by
    intro L hL
    have hm := StandardModelBase.list_sum_mul_div L GaugeAnomaliesAndChirality.qT3L
      GaugeAnomaliesAndChirality.qY EdgeAxes.twoT3 EdgeAxes.sixY 2 6
      WeinbergAngle.qT3L_eq_EdgeAxes WeinbergAngle.qY_eq_EdgeAxes
    rw [hL] at hm
    simpa using hm
  have hW_mix : (WeinbergAngle.d5WRoots2.map fun r =>
      GaugeAnomaliesAndChirality.qT3L r * GaugeAnomaliesAndChirality.qY r).sum = 0 :=
    hhmix _ higgs1_mix_zero_chk.2
  have hH_mix : ((WeinbergAngle.higgsDoubletRoots 1).map fun r =>
      GaugeAnomaliesAndChirality.qT3L r * GaugeAnomaliesAndChirality.qY r).sum = 0 :=
    hhmix _ higgs1_mix_zero_chk.1
  have hc3_mix : (StandardModelBase.copyList3.map fun r =>
      GaugeAnomaliesAndChirality.qT3L r * GaugeAnomaliesAndChirality.qY r).sum = 0 :=
    hC.2.1.1
  have hQW : dynkinQ WeinbergAngle.d5WRoots2 = 2 := by
    rw [dynkinQ_eq_T2_add_53_T1 _ hW_mix, hD.2.2.1.2.2.2.2.1, hD.2.2.1.2.2.2.1]
    norm_num
  have hQc3 : dynkinQ StandardModelBase.copyList3 = 16 := by
    rw [dynkinQ_eq_T2_add_53_T1 _ hc3_mix, hD.2.2.2.2.1.2.1, hD.2.2.2.2.1.1]
    norm_num
  have hQH1 : dynkinQ (WeinbergAngle.higgsDoubletRoots 1) = 1 := by
    have hH := hD.2.2.2.2.2.2.2.1 ⟨1, by omega⟩
    rw [dynkinQ_eq_T2_add_53_T1 _ hH_mix, hH.2.2.2.1, hH.2.2.1]
    norm_num
  have hbEM_decomp : bEMFromRoots StandardModelBase.copyList3 (WeinbergAngle.higgsDoubletRoots 1) =
      -(11 / 3 : ℚ) * dynkinQ WeinbergAngle.d5WRoots2 +
      (2 / 3 : ℚ) * dynkinQ StandardModelBase.copyList3 +
      (1 / 3 : ℚ) * dynkinQ (WeinbergAngle.higgsDoubletRoots 1) := by
    unfold bEMFromRoots WeinbergAngle.b1FromRoots WeinbergAngle.b2FromRoots
    rw [dynkinQ_eq_T2_add_53_T1 _ hW_mix, dynkinQ_eq_T2_add_53_T1 _ hc3_mix,
      dynkinQ_eq_T2_add_53_T1 _ hH_mix, hD.2.2.1.2.2.2.1]
    ring
  have hbEM_val : bEMFromRoots StandardModelBase.copyList3 (WeinbergAngle.higgsDoubletRoots 1) = 11 / 3 := by
    rw [hbEM_decomp, hQW, hQc3, hQH1]
    norm_num
  have hbEM_pos : 0 < bEMFromRoots StandardModelBase.copyList3 (WeinbergAngle.higgsDoubletRoots 1) := by
    rw [hbEM_val]; norm_num
  have hbEM_exts : bEM 3 1 0 = 11 / 3 ∧ bEM 4 1 0 = 65 / 9 ∧ bEM 3 2 0 = 4 ∧ bEM 3 1 3 = 9 := by
    unfold bEM WeinbergAngle.beta1 WeinbergAngle.beta2
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hQED : (4 / 3 : ℚ) * 1 = 4 / 3 ∧
      (4 / 3 : ℚ) * (1 + 3 * (2 / 3 : ℚ) ^ 2 + 3 * (-(1 / 3 : ℚ)) ^ 2) = 32 / 9 ∧
      (4 / 3 : ℚ) * (3 * 1 + 2 * 3 * (2 / 3 : ℚ) ^ 2 + 3 * 3 * (-(1 / 3 : ℚ)) ^ 2) = 80 / 9 ∧
      (4 / 3 : ℚ) * 3 * (1 + 3 * (2 / 3 : ℚ) ^ 2 + 3 * (-(1 / 3 : ℚ)) ^ 2) = 32 / 3 :=
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hrg_sum : ∀ a0 b1 b2 mu mu0 : ℝ, a0 ≠ 0 →
      invAlphaEM_from_12 (WeinbergAngle.invAlphaRG a0 b1 mu mu0)
        (WeinbergAngle.invAlphaRG a0 b2 mu mu0) =
        WeinbergAngle.invAlphaRG ((3 / 8 : ℝ) * a0) ((5 / 3 : ℝ) * b1 + b2) mu mu0 := by
    intro a0 b1 b2 mu mu0 ha0
    unfold invAlphaEM_from_12 WeinbergAngle.invAlphaRG
    field_simp [ha0]
    all_goals ring
  have hrg_tree : ∀ a0 b1 b2 mu0 : ℝ, a0 ≠ 0 → 0 < mu0 →
      (invAlphaEM_from_12 (WeinbergAngle.invAlphaRG a0 b1 mu0 mu0)
        (WeinbergAngle.invAlphaRG a0 b2 mu0 mu0))⁻¹ = (3 / 8 : ℝ) * a0 := by
    intro a0 b1 b2 mu0 ha0 hmu0
    rw [hrg_sum a0 b1 b2 mu0 mu0 ha0]
    unfold WeinbergAngle.invAlphaRG
    rw [div_self hmu0.ne', Real.log_one, mul_zero, add_zero, inv_inv]
  have hlandau : ∀ aEM0 bEM_val mu0 : ℝ, 0 < aEM0 → 0 < bEM_val → 0 < mu0 →
      StrictAntiOn (fun mu => WeinbergAngle.invAlphaRG aEM0 bEM_val mu mu0) (Set.Ioi 0) ∧
      let mu_Landau := mu0 * Real.exp (2 * Real.pi / (bEM_val * aEM0))
      mu0 < mu_Landau ∧
      WeinbergAngle.invAlphaRG aEM0 bEM_val mu_Landau mu0 = 0 := by
    intro aEM0 bEM_val mu0 haEM0 hbEM hmu0
    have hpi : 0 < Real.pi := Real.pi_pos
    have hanti : StrictAntiOn (fun mu => WeinbergAngle.invAlphaRG aEM0 bEM_val mu mu0) (Set.Ioi 0) := by
      intro m1 hm1 m2 hm2 hlt
      have hm1_pos : 0 < m1 := hm1
      have hm2_pos : 0 < m2 := hm2
      have hdiv_lt : mu0 / m2 < mu0 / m1 := div_lt_div_of_pos_left hmu0 hm1_pos hlt
      have hlog_lt : Real.log (mu0 / m2) < Real.log (mu0 / m1) :=
        Real.log_lt_log (div_pos hmu0 hm2_pos) hdiv_lt
      have hcoef : 0 < bEM_val / (2 * Real.pi) := by positivity
      unfold WeinbergAngle.invAlphaRG
      linarith [mul_lt_mul_of_pos_left hlog_lt hcoef]
    set mu_L := mu0 * Real.exp (2 * Real.pi / (bEM_val * aEM0))
    have hexp_gt1 : 1 < Real.exp (2 * Real.pi / (bEM_val * aEM0)) :=
      Real.one_lt_exp_iff.mpr (by positivity)
    have hmu_lt : mu0 < mu_L := by
      dsimp only [mu_L]
      nlinarith
    have hpole : WeinbergAngle.invAlphaRG aEM0 bEM_val mu_L mu0 = 0 := by
      unfold WeinbergAngle.invAlphaRG
      have hdiv_eq : mu0 / mu_L = (Real.exp (2 * Real.pi / (bEM_val * aEM0)))⁻¹ := by
        dsimp only [mu_L]
        field_simp [hmu0.ne']
      rw [hdiv_eq, Real.log_inv, Real.log_exp]
      field_simp [hpi.ne', hbEM.ne', haEM0.ne']
      all_goals ring
    exact ⟨hanti, hmu_lt, hpole⟩
  have hqcd : ∀ a0 mu0 : ℝ, 0 < a0 → 0 < mu0 →
      StrictMonoOn (fun mu => WeinbergAngle.invAlphaRG a0 (-7) mu mu0) (Set.Ioi 0) ∧
      Tendsto (fun mu => WeinbergAngle.invAlphaRG a0 (-7) mu mu0) atTop atTop := by
    intro a0 mu0 ha0 hmu0
    have hpi : 0 < Real.pi := Real.pi_pos
    have hmono : StrictMonoOn (fun mu => WeinbergAngle.invAlphaRG a0 (-7) mu mu0) (Set.Ioi 0) := by
      intro m1 hm1 m2 hm2 hlt
      have hm1_pos : 0 < m1 := hm1
      have hm2_pos : 0 < m2 := hm2
      have hdiv_lt : mu0 / m2 < mu0 / m1 := div_lt_div_of_pos_left hmu0 hm1_pos hlt
      have hlog_lt : Real.log (mu0 / m2) < Real.log (mu0 / m1) :=
        Real.log_lt_log (div_pos hmu0 hm2_pos) hdiv_lt
      have hcoef : (-7 : ℝ) / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
      unfold WeinbergAngle.invAlphaRG
      linarith [mul_lt_mul_of_neg_left hlog_lt hcoef]
    have hlim : Tendsto (fun mu => WeinbergAngle.invAlphaRG a0 (-7) mu mu0) atTop atTop := by
      have hdiv : Tendsto (fun mu : ℝ => mu / mu0) atTop atTop :=
        tendsto_id.atTop_div_const hmu0
      have hlog : Tendsto (fun mu : ℝ => Real.log (mu / mu0)) atTop atTop :=
        Real.tendsto_log_atTop.comp hdiv
      have hscaled : Tendsto (fun mu : ℝ => (7 / (2 * Real.pi)) * Real.log (mu / mu0) + a0⁻¹)
          atTop atTop :=
        (hlog.const_mul_atTop (by positivity)).atTop_add (tendsto_const_nhds (x := a0⁻¹))
      refine hscaled.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with mu hmu
      unfold WeinbergAngle.invAlphaRG
      rw [← inv_div mu mu0, Real.log_inv]
      ring
    exact ⟨hmono, hlim⟩
  have hdeg : ∀ a0 mu mu0 c : ℝ, 0 < a0 → 0 < mu → 0 < mu0 → 0 < c →
      let a0' := c * a0
      let mu' := mu0 * (mu / mu0) ^ c⁻¹
      let b1 := (41 / 10 : ℝ)
      let b2 := (-19 / 6 : ℝ)
      invAlphaEM_from_12 (WeinbergAngle.invAlphaRG a0' b1 mu' mu0)
        (WeinbergAngle.invAlphaRG a0' b2 mu' mu0) =
        c⁻¹ * invAlphaEM_from_12 (WeinbergAngle.invAlphaRG a0 b1 mu mu0)
          (WeinbergAngle.invAlphaRG a0 b2 mu mu0) ∧
      WeinbergAngle.invAlphaRG a0' b2 mu' mu0 /
        invAlphaEM_from_12 (WeinbergAngle.invAlphaRG a0' b1 mu' mu0)
          (WeinbergAngle.invAlphaRG a0' b2 mu' mu0) =
        WeinbergAngle.invAlphaRG a0 b2 mu mu0 /
          invAlphaEM_from_12 (WeinbergAngle.invAlphaRG a0 b1 mu mu0)
            (WeinbergAngle.invAlphaRG a0 b2 mu mu0) := by
    intro a0 mu mu0 c ha0 hmu hmu0 hc a0' mu' b1 b2
    have hRG1 := WeinbergAngle.RG_scaling_degeneracy a0 b1 b2 b1 b2 mu mu0 c ha0 hmu hmu0 hc
    have hRG2 := WeinbergAngle.RG_scaling_degeneracy a0 b1 b2 b2 b2 mu mu0 c ha0 hmu hmu0 hc
    have hb1' : WeinbergAngle.invAlphaRG a0' b1 mu' mu0 = c⁻¹ * WeinbergAngle.invAlphaRG a0 b1 mu mu0 :=
      hRG1.2.2.2.1
    have hb2' : WeinbergAngle.invAlphaRG a0' b2 mu' mu0 = c⁻¹ * WeinbergAngle.invAlphaRG a0 b2 mu mu0 :=
      hRG2.2.2.2.1
    refine ⟨?_, hRG1.2.2.2.2.2⟩
    unfold invAlphaEM_from_12
    rw [hb1', hb2']
    ring
  have hrat_chk : (25 : ℚ) * ((8 / 3 : ℚ) + bEM 3 1 0 * (1 / 10 : ℚ)) = 455 / 6 ∧
      (40 : ℚ) * ((8 / 3 : ℚ) + bEM 3 1 0 * (1 / 10 : ℚ)) = 364 / 3 ∧
      WeinbergAngle.sin2_x (41 / 10) (-19 / 6) (1 / 10) = 41 / 182 := by
    unfold bEM WeinbergAngle.beta1 WeinbergAngle.beta2 WeinbergAngle.sin2_x
    norm_num
  exact ⟨⟨hQW, hQc3, hQH1, hbEM_decomp, hbEM_val, hbEM_pos, hbEM_exts, hQED⟩,
    ⟨hrg_sum, hrg_tree, hlandau, hqcd⟩, ⟨hdeg, hrat_chk⟩⟩

/-- **Headline Theorem 4 (`QuantumDarwinism_ImperfectEinselection_WignerLinearityNoGo_And_E8EMBetaScreening_CRY181_CRY152`, `shape, not a result`):**
Bundles both honestly **`open`** Wave 12 W2 summits:
1. **`CRY-181` (Quantum Darwinism + Wigner's Friend No-Go, wired to `E_8 copy1`, remains `open`):**
   - `E_8` `copy1` quartet `{|nu>, |e>, |u>, |d>}` uniquely separated by `(T_3, Y, Q)` and
     `SU(2)_L x SU(3)_c` Casimirs (`3/4`, `0` vs `4/3`) via `Copy1GaugeAlgebra`;
   - Exact tripartite partial-trace Quantum Darwinism plateau `I(S : F_m) = H(p)` (`1 <= m <= N - 1`)
     contrasted against pure-state `I(S : E) = 2 H(p)` (`m = N`);
   - Exact `2 x 2` analytic spectrum `gmhLamPlus, gmhLamMinus` for `psiGMH` (`<e_0|e_1> = cos(2 theta)`)
     and convergence `gmhMutualInfo(2m, m) -> binEntropy p0`;
   - Exact Wigner's friend Linearity-vs-Definiteness No-Go (`det C = alpha * beta != 0`,
     `Tr(rho_S^2) < 1`, `binEntropy(|alpha|^2) > 0`, interference witness) on general `Type` and `E_8 copy1`,
     alongside `Why3Plus1SpinStatisticsAndEverettLoopholes` (`sn_epr_nosignalling_violation`, `complex_tilt_obstructions`).
2. **`CRY-152` (Fine-Structure Constant EM Screening & Scale Degeneracy, remains `open`):**
   - Direct `E_8` root-summed 1-loop EM beta `b_EM^SM = (5/3) b_1 + b_2 = +11/3 > 0`, pure QED betas (`> 0`),
     tree relation `alpha_EM(M_GUT) = (3/8) alpha_GUT`, UV Landau pole (`StrictAntiOn`, `invAlphaRG = 0`) vs
     `SU(3)_c` asymptotic freedom (`b_3 = -7 < 0`, `StrictMonoOn`), and `WeinbergAngle.RG_scaling_degeneracy`. -/
theorem QuantumDarwinism_ImperfectEinselection_WignerLinearityNoGo_And_E8EMBetaScreening_CRY181_CRY152 :
    ((∀ k : Fin 4, copy1QuartetRoot k ∈ EdgeAxes.copy1 ∧
        copy1QuartetRoot k ∈ StandardModelBase.e8Roots) ∧
      (∀ j k : Fin 4, j ≠ k →
        (GaugeAnomaliesAndChirality.qT3L (copy1QuartetRoot j),
          GaugeAnomaliesAndChirality.qY (copy1QuartetRoot j),
          WeinbergAngle.qEM (copy1QuartetRoot j)) ≠
        (GaugeAnomaliesAndChirality.qT3L (copy1QuartetRoot k),
          GaugeAnomaliesAndChirality.qY (copy1QuartetRoot k),
          WeinbergAngle.qEM (copy1QuartetRoot k))) ∧
      (∀ c : Fin 4 → ℂ, ∑ k : Fin 4, ‖c k‖ ^ 2 = 1 →
        let ketE : Fin 4 → Fin 4 → ℂ := fun k => (Pi.single k (1 : ℂ) : Fin 4 → ℂ)
        let p : Fin 4 → ℝ := fun k => ‖c k‖ ^ 2
        let H_p := Why3Plus1SpinStatisticsAndEverettLoopholes.vnEntropy p
        (∀ m r : ℕ, 0 < m → 0 < r →
          let ψ := ghzBranchVec copy1Ket ketE c m r
          let ρ_SF := SternGerlachAndNoSignalling.partialTraceB (Core.outerC ψ ψ)
          let ρ_S := SternGerlachAndNoSignalling.partialTraceB ρ_SF
          let ρ_F := SternGerlachAndNoSignalling.partialTraceA ρ_SF
          (∀ k : Fin 4, ρ_S *ᵥ copy1Ket k = (p k : ℂ) • copy1Ket k) ∧
          (∀ k : Fin 4, ρ_F *ᵥ prodKet ketE m k = (p k : ℂ) • prodKet ketE m k) ∧
          (∀ k : Fin 4, ρ_SF *ᵥ Core.vecKron (copy1Ket k) (prodKet ketE m k) =
            (p k : ℂ) • Core.vecKron (copy1Ket k) (prodKet ketE m k)) ∧
          Why3Plus1SpinStatisticsAndEverettLoopholes.mutualInfo H_p H_p H_p = H_p) ∧
        (∀ m : ℕ, 0 < m →
          let ψ0 := ghzBranchVec copy1Ket ketE c m 0
          let ρ_SE := SternGerlachAndNoSignalling.partialTraceB (Core.outerC ψ0 ψ0)
          ρ_SE * ρ_SE = ρ_SE ∧ Matrix.trace ρ_SE = 1 ∧
          Why3Plus1SpinStatisticsAndEverettLoopholes.mutualInfo H_p H_p 0 = 2 * H_p))) ∧
    ((∀ (c0 c1 : ℂ) (θ : ℝ) (m r : ℕ), ‖c0‖ ^ 2 + ‖c1‖ ^ 2 = 1 →
        let p0 := ‖c0‖ ^ 2
        let γ := Real.cos (2 * θ)
        rhoS_GMH c0 c1 θ m r = Why3Plus1SpinStatisticsAndEverettLoopholes.rhoSysGMH c0 c1 θ (m + r) ∧
        (∀ k : ℕ,
          Matrix.trace (Why3Plus1SpinStatisticsAndEverettLoopholes.rhoSysGMH c0 c1 θ k) =
            ((gmhLamPlus p0 γ k + gmhLamMinus p0 γ k : ℝ) : ℂ) ∧
          (Why3Plus1SpinStatisticsAndEverettLoopholes.rhoSysGMH c0 c1 θ k).det =
            ((gmhLamPlus p0 γ k * gmhLamMinus p0 γ k : ℝ) : ℂ) ∧
          (Why3Plus1SpinStatisticsAndEverettLoopholes.rhoSysGMH c0 c1 θ k -
              (gmhLamPlus p0 γ k : ℂ) • 1) *
            (Why3Plus1SpinStatisticsAndEverettLoopholes.rhoSysGMH c0 c1 θ k -
              (gmhLamMinus p0 γ k : ℂ) • 1) = 0 ∧
          Matrix.trace (matF_GMH p0 γ k) = ((gmhLamPlus p0 γ k + gmhLamMinus p0 γ k : ℝ) : ℂ) ∧
          (matF_GMH p0 γ k).det = ((gmhLamPlus p0 γ k * gmhLamMinus p0 γ k : ℝ) : ℂ) ∧
          (matF_GMH p0 γ k - (gmhLamPlus p0 γ k : ℂ) • 1) *
            (matF_GMH p0 γ k - (gmhLamMinus p0 γ k : ℂ) • 1) = 0)) ∧
      (∀ (p0 θ : ℝ), 0 ≤ p0 → p0 ≤ 1 → |Real.cos (2 * θ)| < 1 →
        Tendsto (fun m : ℕ => gmhMutualInfo p0 (Real.cos (2 * θ)) (2 * m) m)
          atTop (𝓝 (binEntropy p0)))) ∧
    ((∀ {αS αA : Type} [Fintype αS] [Fintype αA]
        (ψS0 ψS1 : αS → ℂ) (φReady φA0 φA1 : αA → ℂ)
        (U : (αS × αA → ℂ) →ₗ[ℂ] (αS × αA → ℂ)),
        Core.cInner ψS0 ψS0 = 1 → Core.cInner ψS1 ψS1 = 1 → Core.cInner ψS0 ψS1 = 0 →
        Core.cInner φA0 φA0 = 1 → Core.cInner φA1 φA1 = 1 → Core.cInner φA0 φA1 = 0 →
        U (Core.vecKron ψS0 φReady) = Core.vecKron ψS0 φA0 →
        U (Core.vecKron ψS1 φReady) = Core.vecKron ψS1 φA1 →
        ∀ α β : ℂ, ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 → α ≠ 0 → β ≠ 0 →
          let Φ := U (Core.vecKron (α • ψS0 + β • ψS1) φReady)
          let ρ_S := SternGerlachAndNoSignalling.partialTraceB (Core.outerC Φ Φ)
          (∀ u : αS → ℂ, ∀ v : αA → ℂ, Φ ≠ Core.vecKron u v) ∧
          (Matrix.trace (ρ_S * ρ_S)).re < 1 ∧ 0 < binEntropy (‖α‖ ^ 2)) ∧
      (∀ (U : (Fin 16 × Fin 2 → ℂ) →ₗ[ℂ] (Fin 16 × Fin 2 → ℂ))
        (φReady φA0 φA1 : Fin 2 → ℂ),
        Core.cInner φA0 φA0 = 1 → Core.cInner φA1 φA1 = 1 → Core.cInner φA0 φA1 = 0 →
        U (Core.vecKron (copy1Ket 0) φReady) = Core.vecKron (copy1Ket 0) φA0 →
        U (Core.vecKron (copy1Ket 1) φReady) = Core.vecKron (copy1Ket 1) φA1 →
        ∀ α β : ℂ, ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 → α ≠ 0 → β ≠ 0 →
          ∀ u : Fin 16 → ℂ, ∀ v : Fin 2 → ℂ,
            U (Core.vecKron (α • copy1Ket 0 + β • copy1Ket 1) φReady) ≠ Core.vecKron u v) ∧
      ((∀ ψ : Fin 2 → ℂ,
          Core.cNormSq (Why3Plus1SpinStatisticsAndEverettLoopholes.phiSN_Cayley ψ) = Core.cNormSq ψ) ∧
        (let p0 := Why3Plus1SpinStatisticsAndEverettLoopholes.phiSN_Cayley ![1, 0]
         let p1 := Why3Plus1SpinStatisticsAndEverettLoopholes.phiSN_Cayley ![0, 1]
         let pp := Why3Plus1SpinStatisticsAndEverettLoopholes.phiSN_Cayley
           ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)]
         let pm := Why3Plus1SpinStatisticsAndEverettLoopholes.phiSN_Cayley
           ![((1 / Real.sqrt 2 : ℝ) : ℂ), -((1 / Real.sqrt 2 : ℝ) : ℂ)]
         let rhoZ := (1 / 2 : ℂ) • (Core.outerC p0 p0 + Core.outerC p1 p1)
         let rhoX := (1 / 2 : ℂ) • (Core.outerC pp pp + Core.outerC pm pm)
         rhoZ 0 1 = -(4 / 9 : ℂ) ∧ rhoX 0 1 = 0 ∧ rhoZ ≠ rhoX) ∧
        (∀ (g : ℝ) (ψ : Fin 2 → ℂ),
          Core.cNormSq (Why3Plus1SpinStatisticsAndEverettLoopholes.phiNL_diag g ψ) = Core.cNormSq ψ) ∧
        (let c : ℝ := Real.sqrt 3 / 2
         let s : ℝ := 1 / 2
         let p0 := Why3Plus1SpinStatisticsAndEverettLoopholes.phiNL_diag Real.pi ![1, 0]
         let p1 := Why3Plus1SpinStatisticsAndEverettLoopholes.phiNL_diag Real.pi ![0, 1]
         let p_th := Why3Plus1SpinStatisticsAndEverettLoopholes.phiNL_diag Real.pi ![(c : ℂ), (s : ℂ)]
         let m_th := Why3Plus1SpinStatisticsAndEverettLoopholes.phiNL_diag Real.pi ![-(s : ℂ), (c : ℂ)]
         let rhoZ := (1 / 2 : ℂ) • (Core.outerC p0 p0 + Core.outerC p1 p1)
         let rhoTh := (1 / 2 : ℂ) • (Core.outerC p_th p_th + Core.outerC m_th m_th)
         rhoZ 0 1 = 0 ∧ rhoTh 0 1 = Complex.I * ((Real.sqrt 3 / 4 : ℝ) : ℂ) ∧ rhoTh ≠ rhoZ)) ∧
      (∀ c0 c1 : ℂ, c0 ≠ 0 →
        Tendsto (Why3Plus1SpinStatisticsAndEverettLoopholes.p0_complexTilt c0 c1) atTop (𝓝 1))) ∧
    ((bEMFromRoots StandardModelBase.copyList3 (WeinbergAngle.higgsDoubletRoots 1) = 11 / 3 ∧
        0 < bEMFromRoots StandardModelBase.copyList3 (WeinbergAngle.higgsDoubletRoots 1) ∧
        bEM 3 1 0 = 11 / 3 ∧ (4 / 3 : ℚ) * (1 + 3 * (2 / 3 : ℚ) ^ 2 + 3 * (-(1 / 3 : ℚ)) ^ 2) = 32 / 9) ∧
      (∀ a0 b1 b2 mu0 : ℝ, a0 ≠ 0 → 0 < mu0 →
        (invAlphaEM_from_12 (WeinbergAngle.invAlphaRG a0 b1 mu0 mu0)
          (WeinbergAngle.invAlphaRG a0 b2 mu0 mu0))⁻¹ = (3 / 8 : ℝ) * a0) ∧
      (∀ aEM0 bEM_val mu0 : ℝ, 0 < aEM0 → 0 < bEM_val → 0 < mu0 →
        StrictAntiOn (fun mu => WeinbergAngle.invAlphaRG aEM0 bEM_val mu mu0) (Set.Ioi 0) ∧
        WeinbergAngle.invAlphaRG aEM0 bEM_val (mu0 * Real.exp (2 * Real.pi / (bEM_val * aEM0))) mu0 = 0) ∧
      (∀ a0 mu0 : ℝ, 0 < a0 → 0 < mu0 →
        StrictMonoOn (fun mu => WeinbergAngle.invAlphaRG a0 (-7) mu mu0) (Set.Ioi 0) ∧
        Tendsto (fun mu => WeinbergAngle.invAlphaRG a0 (-7) mu mu0) atTop atTop) ∧
      (∀ a0 mu mu0 c : ℝ, 0 < a0 → 0 < mu → 0 < mu0 → 0 < c →
        let a0' := c * a0
        let mu' := mu0 * (mu / mu0) ^ c⁻¹
        let b1 := (41 / 10 : ℝ)
        let b2 := (-19 / 6 : ℝ)
        invAlphaEM_from_12 (WeinbergAngle.invAlphaRG a0' b1 mu' mu0)
          (WeinbergAngle.invAlphaRG a0' b2 mu' mu0) =
          c⁻¹ * invAlphaEM_from_12 (WeinbergAngle.invAlphaRG a0 b1 mu mu0)
            (WeinbergAngle.invAlphaRG a0 b2 mu mu0) ∧
        WeinbergAngle.invAlphaRG a0' b2 mu' mu0 /
          invAlphaEM_from_12 (WeinbergAngle.invAlphaRG a0' b1 mu' mu0)
            (WeinbergAngle.invAlphaRG a0' b2 mu' mu0) =
          WeinbergAngle.invAlphaRG a0 b2 mu mu0 /
            invAlphaEM_from_12 (WeinbergAngle.invAlphaRG a0 b1 mu mu0)
              (WeinbergAngle.invAlphaRG a0 b2 mu mu0))) := by
  have hc1 := copy1Quartet_charges_and_casimirs
  have himp := gmh_imperfect_overlap_spectrum_and_darwinism
  have hwig := wigner_friend_linearity_vs_definiteness_nogo
  have hwhy := Why3Plus1SpinStatisticsAndEverettLoopholes.CleanCrystal_BellLoopholes_EverettDecoherence_And_HaydenPreskill
  have hem := e8_em_beta_screening_landau_pole_and_rg_degeneracy
  have hE_orth : ∀ j k : Fin 4,
      Core.cInner (Pi.single j (1 : ℂ) : Fin 4 → ℂ) (Pi.single k (1 : ℂ) : Fin 4 → ℂ) =
        if j = k then 1 else 0 := by
    intro j k
    unfold Core.cInner
    rw [Finset.sum_eq_single j]
    · by_cases hjk : j = k <;> simp [hjk]
    · intro x _ hx; simp [Pi.single_apply, hx]
    · intro hx; exact absurd (Finset.mem_univ j) hx
  refine ⟨⟨hc1.1, hc1.2.2.2.2.2.1, fun c hc => ?_⟩,
    ⟨fun c0 c1 θ m r hsum =>
      let res := himp.1 c0 c1 θ m r hsum
      ⟨res.2.1, res.2.2.2.2.2.2⟩,
     fun p0 θ hp0 hp1 hcos => (himp.2.2 p0 θ hp0 hp1 hcos).2⟩,
    ⟨fun {αS αA} _ _ ψS0 ψS1 φReady φA0 φA1 U hS0 hS1 hS01 hA0 hA1 hA01 hU0 hU1 α β hsum hα hβ =>
      let res := hwig.1 ψS0 ψS1 φReady φA0 φA1 U hS0 hS1 hS01 hA0 hA1 hA01 hU0 hU1 α β hsum hα hβ
      ⟨res.2.2.2.2.1, res.2.2.2.2.2.2.2.1, res.2.2.2.2.2.2.2.2.1⟩,
     hwig.2, hwhy.2.1.2.2.1, fun c0 c1 hc0 => (hwhy.2.1.2.2.2.1 c0 c1 hc0).1⟩,
    ⟨⟨hem.1.2.2.2.2.1, hem.1.2.2.2.2.2.1, hem.1.2.2.2.2.2.2.1.1, hem.1.2.2.2.2.2.2.2.2.1⟩,
     hem.2.1.2.1, fun aEM0 bEM_val mu0 ha hb hm =>
      let res := hem.2.1.2.2.1 aEM0 bEM_val mu0 ha hb hm
      ⟨res.1, res.2.2⟩,
     hem.2.1.2.2.2, hem.2.2.1⟩⟩
  · have hGHZ := ghz_quantum_darwinism_plateau copy1Ket
      (fun k => (Pi.single k (1 : ℂ) : Fin 4 → ℂ)) hc1.2.2.2.2.2.2.1 hE_orth c hc
    refine ⟨fun m r hm hr => ?_, fun m hm => ?_⟩
    · have res := hGHZ.1 m r hm hr
      exact ⟨res.2.2.2.1, res.2.2.2.2.1, res.2.2.2.2.2.1, res.2.2.2.2.2.2⟩
    · have res := hGHZ.2 m hm
      exact ⟨res.2.2.1, res.2.2.2.1, res.2.2.2.2⟩


/-! ## §5 Master Knot Wave 12 Synthesis & Standard Axiom Audit -/

/-- **Master Knot Wave 12 Headline Theorem (`DarkEnergy_Higgs_Generations_And_QuantumDarwinism_master`, `shape, not a result`):**
Bundles all four clean-crystal pillars of Knot Wave 12 (`CRY-134`, `CRY-156`, `CRY-157`,
and honestly **`open`** `CRY-181`, `CRY-152`) with zero universe metavariables and standard axioms only. -/
theorem DarkEnergy_Higgs_Generations_And_QuantumDarwinism_master :
    ((∀ (G a a' a'' rho P : ℝ),
        0 < G → 0 < a →
        Matrix.of (DiscreteCosmology.einsteinTensorFLRW4 (DiscreteCosmology.gFLRW4 a)
          (Matrix.of (DiscreteCosmology.ricciTensorFLRW4
            (DiscreteCosmology.gammaFLRW4 a a') (DiscreteCosmology.dgammaFLRW4 a a' a'')))
          (DiscreteCosmology.ricciScalarFLRW4 (DiscreteCosmology.gFLRW4Inv a)
            (Matrix.of (DiscreteCosmology.ricciTensorFLRW4
              (DiscreteCosmology.gammaFLRW4 a a') (DiscreteCosmology.dgammaFLRW4 a a' a''))))) =
          (8 * Real.pi * G) • DiscreteCosmology.T_FLRW4 a rho P →
        (0 < a'' ↔ rho + 3 * P < 0)) ∧
      (∀ (a a' rho : ℝ → ℝ) (w t1 t2 : ℝ), t1 < t2 →
        (∀ t ∈ Set.Ioo t1 t2, a t ≠ 0 ∧ a' t ≠ 0 ∧ rho t ≠ 0 ∧
          HasDerivAt a (a' t) t ∧
          HasDerivAt (fun s => rho s * a s ^ 3) (-(w * rho t) * (3 * a t ^ 2 * a' t)) t) →
        ((∃ c0 : ℝ, ∀ t ∈ Set.Ioo t1 t2, rho t = c0) ↔ w = -1)) ∧
      (∀ c H_dS G : ℝ, 0 < c → 0 < H_dS → 0 < G →
        let t_acc := t_acc_dustLambda H_dS
        BigBangHeatDeathCMBAndArrowOfTime.rho_dustLambda G c H_dS t_acc =
          2 * BigBangHeatDeathCMBAndArrowOfTime.rho_Lambda G H_dS ∧
        Omega_Lambda_dustLambda G c H_dS t_acc = 1 / 3 ∧
        BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda'' c H_dS t_acc = 0 ∧
        (∀ t Delta : ℝ, 0 < t →
          3 * (BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda' c H_dS t /
            BigBangHeatDeathCMBAndArrowOfTime.a_dustLambda c H_dS t) ^ 2 -
            8 * Real.pi * G * (BigBangHeatDeathCMBAndArrowOfTime.rho_dustLambda G c H_dS t + Delta) =
            3 * H_dS ^ 2 - 8 * Real.pi * G * Delta))) ∧
    ((∀ mu2 lam : ℝ, 0 < mu2 → 0 < lam →
        let v : ℝ := Real.sqrt (mu2 / lam)
        let y_vac : Fin 4 → ℝ := ![0, 0, v, 0]
        (∀ y : Fin 4 → ℝ, -(mu2 ^ 2) / (4 * lam) ≤ V_mexHat mu2 lam y) ∧
        Matrix.of (hess_V_mexHat mu2 lam y_vac) = Matrix.diagonal ![0, 0, 2 * lam * v ^ 2, 0] ∧
        0 < 2 * lam * v ^ 2) ∧
      (∀ (g gp v h W1 W2 W3 B : ℝ), 0 < g → 0 < gp → v ≠ 0 →
        let mW := g * v / 2
        let mZ := Real.sqrt (g ^ 2 + gp ^ 2) * v / 2
        let cos2W := g ^ 2 / (g ^ 2 + gp ^ 2)
        let Z := (g * W3 - gp * B) / Real.sqrt (g ^ 2 + gp ^ 2)
        let A := (gp * W3 + g * B) / Real.sqrt (g ^ 2 + gp ^ 2)
        let g_hWW := 2 * mW ^ 2 / v
        let g_hZZ := 2 * mZ ^ 2 / v
        gaugeCovariantNormSq g gp v h W1 W2 W3 B =
          ((1 / 2 : ℝ) * mW ^ 2 * (W1 ^ 2 + W2 ^ 2) + (1 / 2 : ℝ) * mZ ^ 2 * Z ^ 2) +
          h * ((1 / 2 : ℝ) * g_hWW * (W1 ^ 2 + W2 ^ 2) + (1 / 2 : ℝ) * g_hZZ * Z ^ 2) +
          h ^ 2 * ((1 / 8 : ℝ) * g ^ 2 * (W1 ^ 2 + W2 ^ 2) + (1 / 8 : ℝ) * (g ^ 2 + gp ^ 2) * Z ^ 2) ∧
        (∀ dA : ℝ,
          let W3' := (g * Z + gp * (A + dA)) / Real.sqrt (g ^ 2 + gp ^ 2)
          let B' := (-gp * Z + g * (A + dA)) / Real.sqrt (g ^ 2 + gp ^ 2)
          gaugeCovariantNormSq g gp v h W1 W2 W3' B' = gaugeCovariantNormSq g gp v h W1 W2 W3 B) ∧
        mW ^ 2 / (mZ ^ 2 * cos2W) = 1 ∧
        g_hWW / (2 * mW ^ 2) = 1 / v ∧
        g_hZZ / (2 * mZ ^ 2) = 1 / v) ∧
      (∀ y_f v : ℝ, y_f ≠ 0 → v ≠ 0 → g_hff y_f / m_fermion y_f v = 1 / v)) ∧
    ((∀ N : ℕ, 1 ≤ N →
        N ^ 2 - (2 * N - 1) = kmTotalParams N ∧
        kmTotalParams N = kmEulerAngles N + kmCPPhases N) ∧
      (∀ U : Matrix (Fin 2) (Fin 2) ℂ, Uᴴ * U = 1 →
        (U 0 0 * U 1 1 * star (U 0 1) * star (U 1 0)).im = 0) ∧
      (∀ i a : Fin 3,
        quartetJ Z5AnarchyDW45EscapeAndBlochHorizonNoGo.U_PMNS_wit i (cycNext3 i) a (cycNext3 a) =
          16 / 225) ∧
      (∀ mD MR : ℝ, 0 < MR → mD ≠ 0 →
        |seesawEigNeg mD MR| < mD ^ 2 / MR ∧
        Tendsto (fun M : ℝ => M * |seesawEigNeg mD M|) atTop (𝓝 (mD ^ 2)))) ∧
    ((∀ c : Fin 4 → ℂ, ∑ k : Fin 4, ‖c k‖ ^ 2 = 1 →
        let ketE : Fin 4 → Fin 4 → ℂ := fun k => (Pi.single k (1 : ℂ) : Fin 4 → ℂ)
        let p : Fin 4 → ℝ := fun k => ‖c k‖ ^ 2
        let H_p := Why3Plus1SpinStatisticsAndEverettLoopholes.vnEntropy p
        (∀ m r : ℕ, 0 < m → 0 < r →
          let ψ := ghzBranchVec copy1Ket ketE c m r
          let ρ_SF := SternGerlachAndNoSignalling.partialTraceB (Core.outerC ψ ψ)
          let ρ_F := SternGerlachAndNoSignalling.partialTraceA ρ_SF
          (∀ k : Fin 4, ρ_F *ᵥ prodKet ketE m k = (p k : ℂ) • prodKet ketE m k) ∧
          Why3Plus1SpinStatisticsAndEverettLoopholes.mutualInfo H_p H_p H_p = H_p)) ∧
      (∀ (p0 θ : ℝ), 0 ≤ p0 → p0 ≤ 1 → |Real.cos (2 * θ)| < 1 →
        Tendsto (fun m : ℕ => gmhMutualInfo p0 (Real.cos (2 * θ)) (2 * m) m)
          atTop (𝓝 (binEntropy p0))) ∧
      (∀ (U : (Fin 16 × Fin 2 → ℂ) →ₗ[ℂ] (Fin 16 × Fin 2 → ℂ))
        (φReady φA0 φA1 : Fin 2 → ℂ),
        Core.cInner φA0 φA0 = 1 → Core.cInner φA1 φA1 = 1 → Core.cInner φA0 φA1 = 0 →
        U (Core.vecKron (copy1Ket 0) φReady) = Core.vecKron (copy1Ket 0) φA0 →
        U (Core.vecKron (copy1Ket 1) φReady) = Core.vecKron (copy1Ket 1) φA1 →
        ∀ α β : ℂ, ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 → α ≠ 0 → β ≠ 0 →
          ∀ u : Fin 16 → ℂ, ∀ v : Fin 2 → ℂ,
            U (Core.vecKron (α • copy1Ket 0 + β • copy1Ket 1) φReady) ≠ Core.vecKron u v) ∧
      (bEMFromRoots StandardModelBase.copyList3 (WeinbergAngle.higgsDoubletRoots 1) = 11 / 3 ∧
        0 < bEMFromRoots StandardModelBase.copyList3 (WeinbergAngle.higgsDoubletRoots 1)) ∧
      (∀ a0 mu mu0 c : ℝ, 0 < a0 → 0 < mu → 0 < mu0 → 0 < c →
        let a0' := c * a0
        let mu' := mu0 * (mu / mu0) ^ c⁻¹
        let b1 := (41 / 10 : ℝ)
        let b2 := (-19 / 6 : ℝ)
        invAlphaEM_from_12 (WeinbergAngle.invAlphaRG a0' b1 mu' mu0)
          (WeinbergAngle.invAlphaRG a0' b2 mu' mu0) =
          c⁻¹ * invAlphaEM_from_12 (WeinbergAngle.invAlphaRG a0 b1 mu mu0)
            (WeinbergAngle.invAlphaRG a0 b2 mu mu0) ∧
        WeinbergAngle.invAlphaRG a0' b2 mu' mu0 /
          invAlphaEM_from_12 (WeinbergAngle.invAlphaRG a0' b1 mu' mu0)
            (WeinbergAngle.invAlphaRG a0' b2 mu' mu0) =
          WeinbergAngle.invAlphaRG a0 b2 mu mu0 /
            invAlphaEM_from_12 (WeinbergAngle.invAlphaRG a0 b1 mu mu0)
              (WeinbergAngle.invAlphaRG a0 b2 mu mu0))) := by
  have h1 := DarkEnergy_FLRWAcceleration_UniqueVacuumEoS_DustLambdaTransition_And_UnimodularDecoupling_CRY134
  have h2 := Higgs_MexicanHatFull4x4Hessian_CovariantEWMasses_And_UniversalYukawaRatio_CRY156
  have h3 := GenerationsAndMixing_KMCount_2x2ZeroCP_9QuartetJarlskog_And_TypeISeesaw_CRY157
  have h4 := QuantumDarwinism_ImperfectEinselection_WignerLinearityNoGo_And_E8EMBetaScreening_CRY181_CRY152
  refine ⟨⟨fun G a a' a'' rho P hG ha hE => (h1.1.1 G a a' a'' rho P hG ha hE).1,
      h1.1.2.2.2,
      fun c H_dS G hc hH hG =>
        let res := h1.2.1 c H_dS G hc hH hG
        ⟨res.2.2.2.1, res.2.2.2.2.1, res.2.2.2.2.2.1,
         fun t Delta ht => (res.2.2.2.2.2.2.2.2.2 t Delta ht).2.1⟩⟩,
    ⟨fun mu2 lam hmu hlam =>
      let res := h2.1 mu2 lam hmu hlam
      ⟨fun y => (res.2.2.2.2.1 y).2.1, res.2.2.2.2.2.2.2.2.1, res.2.2.2.2.2.2.2.2.2.2⟩,
     fun g gp v h W1 W2 W3 B hg hgp hv =>
      let res := h2.2.1 g gp v h W1 W2 W3 B hg hgp hv
      ⟨res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2.2.2.1, res.2.2.2.2.2.2.2⟩,
     fun y_f v hy hv => ((h2.2.2.1 y_f v 0 0).2 hy hv).2⟩,
    ⟨h3.1.1,
     fun U hU => (h3.2.1.1 U hU).2.2.2,
     h3.2.2.1.2,
     fun mD MR hMR hmD => ⟨(h3.2.2.2.1 mD MR).2.1 hMR hmD |>.2, (h3.2.2.2.1 mD MR).2.2 hmD⟩⟩,
    ⟨fun c hc m r hm hr =>
      let res := (h4.1.2.2 c hc).1 m r hm hr
      ⟨res.2.1, res.2.2.2⟩,
     h4.2.1.2,
     h4.2.2.1.2.1,
     ⟨h4.2.2.2.1.1, h4.2.2.2.1.2.1⟩,
     h4.2.2.2.2.2.2.2⟩⟩

#print axioms DarkEnergy_FLRWAcceleration_UniqueVacuumEoS_DustLambdaTransition_And_UnimodularDecoupling_CRY134
#print axioms Higgs_MexicanHatFull4x4Hessian_CovariantEWMasses_And_UniversalYukawaRatio_CRY156
#print axioms GenerationsAndMixing_KMCount_2x2ZeroCP_9QuartetJarlskog_And_TypeISeesaw_CRY157
#print axioms QuantumDarwinism_ImperfectEinselection_WignerLinearityNoGo_And_E8EMBetaScreening_CRY181_CRY152
#print axioms DarkEnergy_Higgs_Generations_And_QuantumDarwinism_master

end Reached.DarkEnergyHiggsGenerationsAndQuantumDarwinism
