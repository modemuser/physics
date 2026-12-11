import Mathlib
import Physics.Stack.Turn
import Physics.Stack.Nine
import Physics.SpaceTime.TitsShift
import Physics.Particles.EdgeAxes
import Physics.Particles.GaugeAnomaliesAndChirality
import Physics.SpaceTime.Core
import Physics.Particles.E8DiscreteGleasonBornRule
import Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP
import Physics.SpaceTime.E11E12ShiftAndDynamicalOrbifoldLeptogenesis
import Reached.CasiniBekensteinSecondLawAndHolography
import Reached.HorizonThermodynamics
import Reached.DeepPutInReductionsAndE1SpinSelection
import Reached.ChandrasekharLimit
import Reached.DegeneracyPressure
import Reached.SpecialRelativity
import Reached.HiggsAndPhoton
import Reached.NonDegenerateDTFlavorNoGoAndUnitaryPageCurve
import Physics.Particles.Copy1GaugeAlgebra
import Physics.Gravity.E10KasnerBilliard
import Reached.KerrVacuumBirkhoffGaugeAndLenseThirring
import Reached.QuantumFoundations
import Physics.Particles.ThreeGenerations
import Reached.DarkEnergyHiggsGenerationsAndQuantumDarwinism

/-!
# Put-In Reductions Part 3: Derivatives, Integrals, Lattice Counting, and Lie/Matrix Algebra

**Records:** CRY-524
**Shows:**
- **Section 1 (Derivatives, Integrals, and Continuum Vector Calculus):**
- `BernoulliB4_Appell_Uniqueness_And_FourierZeta4` (`CRY-469`): Uniqueness of `bernoulliB4` from the Appell ODE (`B_0 = 1`, `B_k' = k B_{k-1}`, zero unit-interval mean forcing `-1/30`), plus 4-fold Fourier cosine integral `2 * int_0^1 B_4(x) cos(2 pi n x) dx = -3/(pi^4 n^4)` summing via `hasSum_zeta_four` to.
- `Chandrasekhar_u_rel_kin_ClosedForm_And_Asymptotics` (`CRY-446`): Exact `Real.arsinh` antiderivative `F_rel_kin` via `HasDerivAt` + FTC, and both continuum limits `u_rel_kin / u_NR_kF -> 1` (`kF -> 0+`) and `u_rel_kin / u_UR_kF -> 1` (`kF -> +infty`).
- `FCC12_Grad_Curl_ExactIdentities_And_ContinuumLimit` (`CRY-498`, in part): Universal discrete vector-calculus identities `curlFCC12 (gradFCC12 f h) h x = 0` and `div(curlFCC12 A h) = 0` for all `f, A`, plus general `HasFDerivAt` continuum limit for `gradFCC12` (stencil choice itself is not forced).
- **Section 2 (Lattice Counting, Continuum Density Scaling, and DeWitt Householder Reflections):**
**Does not show:**
- Irreducible base/dictionary put-ins remaining inside the `CRY-xxx` records (physical identifications, Yukawa witness choices, Born frame selections, dynamical `a_0`/`n=12` selection, and comparisons with measured constants).
**Rests on:** none (mathematics only)
-/

namespace Reached.PutInReductionsPart3DerivativesIntegralsAndAlgebra

open Physics.Particles Physics.SpaceTime Physics.Gravity

open Matrix BigOperators Filter Topology Set Physics.Billiard Physics.E8 Physics.Particles Physics.Tick Physics.Stack Physics.SpaceTime
open scoped Topology

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

private lemma eq_const_of_hasDerivAt_zero (f : ℝ → ℝ) (hf : ∀ t : ℝ, HasDerivAt f 0 t) :
    ∀ t1 t2 : ℝ, f t1 = f t2 := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hlt : ∀ a b : ℝ, a < b → f a = f b := by
    intro a b hab
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hab hcont.continuousOn
      (fun t _ => hf t)
    have hdiff : f b - f a = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hab.ne')
    linarith
  intro t1 t2
  rcases lt_trichotomy t1 t2 with h | rfl | h
  · exact hlt t1 t2 h
  · rfl
  · exact (hlt t2 t1 h).symm

/-! ## Section 1: Derivatives, Integrals, and Continuum Vector Calculus (`CRY-469`, `CRY-446`, `CRY-498`) -/

private noncomputable def b4FourierAnti (a x : ℝ) : ℝ :=
  ((x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30) / a -
    (12 * x ^ 2 - 12 * x + 2) / a ^ 3 + 24 / a ^ 5) * Real.sin (a * x) +
  ((4 * x ^ 3 - 6 * x ^ 2 + 2 * x) / a ^ 2 - (24 * x - 12) / a ^ 4) * Real.cos (a * x)

private lemma b4FourierAnti_hasDerivAt {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    HasDerivAt (b4FourierAnti a)
      ((x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30) * Real.cos (a * x)) x := by
  let hid : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have hax : HasDerivAt (fun t : ℝ => a * t) a x := by
    simpa using hid.const_mul a
  have hp1 : HasDerivAt
      (fun t : ℝ => (t ^ 4 - 2 * t ^ 3 + t ^ 2 - 1 / 30) / a -
        (12 * t ^ 2 - 12 * t + 2) / a ^ 3 + 24 / a ^ 5)
      ((4 * x ^ 3 - 6 * x ^ 2 + 2 * x) / a - (24 * x - 12) / a ^ 3) x := by
    have ha1 := ((((hasDerivAt_pow 4 x).sub ((hasDerivAt_pow 3 x).const_mul 2)).add
      (hasDerivAt_pow 2 x)).sub_const (1 / 30 : ℝ)).div_const a
    have ha2 := ((((hasDerivAt_pow 2 x).const_mul 12).sub (hid.const_mul 12)).add_const
      (2 : ℝ)).div_const (a ^ 3)
    exact ((ha1.sub ha2).add_const (24 / a ^ 5)).congr_deriv (by ring)
  have hp2 : HasDerivAt
      (fun t : ℝ => (4 * t ^ 3 - 6 * t ^ 2 + 2 * t) / a ^ 2 - (24 * t - 12) / a ^ 4)
      ((12 * x ^ 2 - 12 * x + 2) / a ^ 2 - 24 / a ^ 4) x := by
    have hb1 := ((((hasDerivAt_pow 3 x).const_mul 4).sub ((hasDerivAt_pow 2 x).const_mul 6)).add
      (hid.const_mul 2)).div_const (a ^ 2)
    have hb2 := ((hid.const_mul 24).sub_const (12 : ℝ)).div_const (a ^ 4)
    exact (hb1.sub hb2).congr_deriv (by ring)
  have hsin := hax.sin
  have hcos := hax.cos
  refine ((hp1.mul hsin).add (hp2.mul hcos)).congr_deriv ?_
  field_simp [ha]
  ring

/-- **Target 2 (`CRY-469`):** Appell ODE uniqueness for `bernoulliB4` and exact 4-fold Fourier
cosine integral bridging to `_root_.hasSum_zeta_four` at `bernoulliB4 0 = -1/30`. -/
theorem BernoulliB4_Appell_Uniqueness_And_FourierZeta4 :
    (∀ B1 B2 B3 B4 : ℝ → ℝ,
      (∀ x, HasDerivAt B1 1 x) → (∫ x in (0 : ℝ)..1, B1 x) = 0 →
      (∀ x, HasDerivAt B2 (2 * B1 x) x) → (∫ x in (0 : ℝ)..1, B2 x) = 0 →
      (∀ x, HasDerivAt B3 (3 * B2 x) x) → (∫ x in (0 : ℝ)..1, B3 x) = 0 →
      (∀ x, HasDerivAt B4 (4 * B3 x) x) → (∫ x in (0 : ℝ)..1, B4 x) = 0 →
      ∀ x : ℝ, B4 x = x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30) ∧
    (∀ x : ℚ,
      E11E12ShiftAndDynamicalOrbifoldLeptogenesis.bernoulliB4 x =
        x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30) ∧
    (∀ n : ℕ, 1 ≤ n →
      2 * ∫ x in (0 : ℝ)..1,
        (x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30) * Real.cos (2 * Real.pi * (n : ℝ) * x) =
        -3 / (Real.pi ^ 4 * (n : ℝ) ^ 4)) ∧
    HasSum
      (fun n : ℕ =>
        2 * ∫ x in (0 : ℝ)..1,
          (x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30) * Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * x))
      ((E11E12ShiftAndDynamicalOrbifoldLeptogenesis.bernoulliB4 0 : ℚ) : ℝ) := by
  have happ : ∀ B1 B2 B3 B4 : ℝ → ℝ,
      (∀ x, HasDerivAt B1 1 x) → (∫ x in (0 : ℝ)..1, B1 x) = 0 →
      (∀ x, HasDerivAt B2 (2 * B1 x) x) → (∫ x in (0 : ℝ)..1, B2 x) = 0 →
      (∀ x, HasDerivAt B3 (3 * B2 x) x) → (∫ x in (0 : ℝ)..1, B3 x) = 0 →
      (∀ x, HasDerivAt B4 (4 * B3 x) x) → (∫ x in (0 : ℝ)..1, B4 x) = 0 →
      ∀ x : ℝ, B4 x = x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30 := by
    intro B1 B2 B3 B4 h1 hi1 h2 hi2 h3 hi3 h4 hi4
    have hB1 : ∀ x : ℝ, B1 x = x - 1 / 2 := by
      have hd : ∀ x, HasDerivAt (fun t => B1 t - t) 0 x := fun x =>
        ((h1 x).sub (hasDerivAt_id x)).congr_deriv (by ring)
      have hc : ∀ x, B1 x - x = B1 0 := fun x => by
        simpa using eq_const_of_hasDerivAt_zero _ hd x 0
      have hint : (∫ x in (0 : ℝ)..1, B1 x) = 1 / 2 + B1 0 := by
        have hfun : B1 = fun x => x + B1 0 := funext fun x => by linarith [hc x]
        rw [hfun]
        have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun t : ℝ => t ^ 2 / 2 + B1 0 * t) (x + B1 0) x := fun x _ =>
          (((hasDerivAt_pow 2 x).div_const 2).add ((hasDerivAt_id x).const_mul (B1 0))).congr_deriv
            (by ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
          (Continuous.intervalIntegrable (by fun_prop) 0 1)]
        ring
      have h0 : B1 0 = -1 / 2 := by linarith [hi1, hint]
      intro x; linarith [hc x, h0]
    have hB2 : ∀ x : ℝ, B2 x = x ^ 2 - x + 1 / 6 := by
      have hd : ∀ x, HasDerivAt (fun t => B2 t - (t ^ 2 - t)) 0 x := fun x => by
        have h2x : HasDerivAt B2 (2 * x - 1) x := (h2 x).congr_deriv (by rw [hB1 x]; ring)
        have hp : HasDerivAt (fun t : ℝ => t ^ 2 - t) (2 * x - 1) x :=
          ((hasDerivAt_pow 2 x).sub (hasDerivAt_id x)).congr_deriv (by norm_num)
        exact (h2x.sub hp).congr_deriv (by ring)
      have hc : ∀ x, B2 x - (x ^ 2 - x) = B2 0 := fun x => by
        simpa using eq_const_of_hasDerivAt_zero _ hd x 0
      have hint : (∫ x in (0 : ℝ)..1, B2 x) = -1 / 6 + B2 0 := by
        have hfun : B2 = fun x => x ^ 2 - x + B2 0 := funext fun x => by linarith [hc x]
        rw [hfun]
        have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun t : ℝ => t ^ 3 / 3 - t ^ 2 / 2 + B2 0 * t)
              (x ^ 2 - x + B2 0) x := fun x _ =>
          ((((hasDerivAt_pow 3 x).div_const 3).sub ((hasDerivAt_pow 2 x).div_const 2)).add
            ((hasDerivAt_id x).const_mul (B2 0))).congr_deriv (by norm_num)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
          (Continuous.intervalIntegrable (by fun_prop) 0 1)]
        ring
      have h0 : B2 0 = 1 / 6 := by linarith [hi2, hint]
      intro x; linarith [hc x, h0]
    have hB3 : ∀ x : ℝ, B3 x = x ^ 3 - 3 / 2 * x ^ 2 + 1 / 2 * x := by
      have hd : ∀ x, HasDerivAt (fun t => B3 t - (t ^ 3 - 3 / 2 * t ^ 2 + 1 / 2 * t)) 0 x :=
        fun x => by
          have h3x : HasDerivAt B3 (3 * x ^ 2 - 3 * x + 1 / 2) x :=
            (h3 x).congr_deriv (by rw [hB2 x]; ring)
          have hp : HasDerivAt (fun t : ℝ => t ^ 3 - 3 / 2 * t ^ 2 + 1 / 2 * t)
              (3 * x ^ 2 - 3 * x + 1 / 2) x :=
            (((hasDerivAt_pow 3 x).sub ((hasDerivAt_pow 2 x).const_mul (3 / 2 : ℝ))).add
              ((hasDerivAt_id x).const_mul (1 / 2 : ℝ))).congr_deriv (by norm_num; ring)
          exact (h3x.sub hp).congr_deriv (by ring)
      have hc : ∀ x, B3 x - (x ^ 3 - 3 / 2 * x ^ 2 + 1 / 2 * x) = B3 0 := fun x => by
        simpa using eq_const_of_hasDerivAt_zero _ hd x 0
      have hint : (∫ x in (0 : ℝ)..1, B3 x) = B3 0 := by
        have hfun : B3 = fun x => x ^ 3 - 3 / 2 * x ^ 2 + 1 / 2 * x + B3 0 :=
          funext fun x => by linarith [hc x]
        rw [hfun]
        have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun t : ℝ => t ^ 4 / 4 - t ^ 3 / 2 + t ^ 2 / 4 + B3 0 * t)
              (x ^ 3 - 3 / 2 * x ^ 2 + 1 / 2 * x + B3 0) x := fun x _ =>
          (((((hasDerivAt_pow 4 x).div_const 4).sub ((hasDerivAt_pow 3 x).div_const 2)).add
            ((hasDerivAt_pow 2 x).div_const 4)).add
            ((hasDerivAt_id x).const_mul (B3 0))).congr_deriv (by norm_num; ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
          (Continuous.intervalIntegrable (by fun_prop) 0 1)]
        ring
      have h0 : B3 0 = 0 := by linarith [hi3, hint]
      intro x; linarith [hc x, h0]
    have hd4 : ∀ x, HasDerivAt (fun t => B4 t - (t ^ 4 - 2 * t ^ 3 + t ^ 2)) 0 x := fun x => by
      have h4x : HasDerivAt B4 (4 * x ^ 3 - 6 * x ^ 2 + 2 * x) x :=
        (h4 x).congr_deriv (by rw [hB3 x]; ring)
      have hp : HasDerivAt (fun t : ℝ => t ^ 4 - 2 * t ^ 3 + t ^ 2)
          (4 * x ^ 3 - 6 * x ^ 2 + 2 * x) x :=
        (((hasDerivAt_pow 4 x).sub ((hasDerivAt_pow 3 x).const_mul 2)).add
          (hasDerivAt_pow 2 x)).congr_deriv (by norm_num; ring)
      exact (h4x.sub hp).congr_deriv (by ring)
    have hc4 : ∀ x, B4 x - (x ^ 4 - 2 * x ^ 3 + x ^ 2) = B4 0 := fun x => by
      simpa using eq_const_of_hasDerivAt_zero _ hd4 x 0
    have hint4 : (∫ x in (0 : ℝ)..1, B4 x) = 1 / 30 + B4 0 := by
      have hfun : B4 = fun x => x ^ 4 - 2 * x ^ 3 + x ^ 2 + B4 0 :=
        funext fun x => by linarith [hc4 x]
      rw [hfun]
      have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => t ^ 5 / 5 - t ^ 4 / 2 + t ^ 3 / 3 + B4 0 * t)
            (x ^ 4 - 2 * x ^ 3 + x ^ 2 + B4 0) x := fun x _ =>
        (((((hasDerivAt_pow 5 x).div_const 5).sub ((hasDerivAt_pow 4 x).div_const 2)).add
          ((hasDerivAt_pow 3 x).div_const 3)).add
          ((hasDerivAt_id x).const_mul (B4 0))).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
      ring
    have h0 : B4 0 = -1 / 30 := by linarith [hi4, hint4]
    intro x; linarith [hc4 x, h0]
  have hfour : ∀ n : ℕ, 1 ≤ n →
      2 * ∫ x in (0 : ℝ)..1,
        (x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30) * Real.cos (2 * Real.pi * (n : ℝ) * x) =
        -3 / (Real.pi ^ 4 * (n : ℝ) ^ 4) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    let a : ℝ := 2 * Real.pi * (n : ℝ)
    have ha_ne : a ≠ 0 := by dsimp only [a]; positivity
    have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (b4FourierAnti a)
          ((x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30) * Real.cos (a * x)) x :=
      fun x _ => b4FourierAnti_hasDerivAt ha_ne x
    have hcont : IntervalIntegrable
        (fun x : ℝ => (x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30) * Real.cos (a * x))
        MeasureTheory.volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont
    have hsin1 : Real.sin (a * 1) = 0 := by
      dsimp only [a]
      rw [show 2 * Real.pi * (n : ℝ) * 1 = ((2 * n : ℕ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi (2 * n)
    have hcos1 : Real.cos (a * 1) = 1 := by
      dsimp only [a]
      rw [show 2 * Real.pi * (n : ℝ) * 1 = ((2 * n : ℕ) : ℝ) * Real.pi by push_cast; ring]
      rw [Real.cos_nat_mul_pi]
      norm_num
    have hsin0 : Real.sin (a * 0) = 0 := by simp
    have hcos0 : Real.cos (a * 0) = 1 := by simp
    have hfunc : (fun x : ℝ =>
        (x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30) * Real.cos (2 * Real.pi * (n : ℝ) * x)) =
        (fun x : ℝ => (x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30) * Real.cos (a * x)) := rfl
    rw [hfunc, hint]
    dsimp only [b4FourierAnti]
    rw [hsin1, hcos1, hsin0, hcos0]
    dsimp only [a]
    field_simp [Real.pi_ne_zero, hn_pos.ne']
    ring
  have hsum : HasSum
      (fun n : ℕ =>
        2 * ∫ x in (0 : ℝ)..1,
          (x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30) * Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * x))
      ((E11E12ShiftAndDynamicalOrbifoldLeptogenesis.bernoulliB4 0 : ℚ) : ℝ) := by
    have hzeta_shift : HasSum (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 4) (Real.pi ^ 4 / 90) := by
      have hz := _root_.hasSum_zeta_four
      rw [← hasSum_nat_add_iff' 1] at hz
      simpa [Finset.sum_range_one] using hz
    have hscaled := hzeta_shift.mul_left (-3 / Real.pi ^ 4)
    have hval : ((E11E12ShiftAndDynamicalOrbifoldLeptogenesis.bernoulliB4 0 : ℚ) : ℝ) =
        (-3 / Real.pi ^ 4) * (Real.pi ^ 4 / 90) := by
      unfold E11E12ShiftAndDynamicalOrbifoldLeptogenesis.bernoulliB4
      push_cast
      field_simp [Real.pi_ne_zero]
      norm_num
    rw [hval]
    refine hscaled.congr_fun fun n => ?_
    rw [hfour (n + 1) (by omega)]
    field_simp [Real.pi_ne_zero]
  exact ⟨happ, fun x => rfl, hfour, hsum⟩

/-- Exact elementary `Real.arsinh` antiderivative of the relativistic Fermi kinetic integrand
`(sqrt(m_e^2 c^4 + k^2 c^2) - m_e c^2) * k^2`. -/
noncomputable def F_rel_kin (m_e c k : ℝ) : ℝ :=
  (c / 8) * (k * (2 * k ^ 2 + m_e ^ 2 * c ^ 2) * Real.sqrt (k ^ 2 + m_e ^ 2 * c ^ 2) -
    m_e ^ 4 * c ^ 4 * Real.arsinh (k / (m_e * c))) - (1 / 3 : ℝ) * m_e * c ^ 2 * k ^ 3

private lemma F_rel_kin_hasDerivAt {m_e c : ℝ} (hm : 0 < m_e) (hc : 0 < c) (k : ℝ) :
    HasDerivAt (F_rel_kin m_e c)
      ((SpecialRelativity.E_rel m_e c ![k, 0, 0] - m_e * c ^ 2) * k ^ 2) k := by
  let s : ℝ → ℝ := fun t => Real.sqrt (t ^ 2 + m_e ^ 2 * c ^ 2)
  have hmc_pos : 0 < m_e * c := mul_pos hm hc
  have hrad_pos : 0 < k ^ 2 + m_e ^ 2 * c ^ 2 := by positivity
  have hs_pos : 0 < s k := Real.sqrt_pos.mpr hrad_pos
  have hs_sq : s k ^ 2 = k ^ 2 + m_e ^ 2 * c ^ 2 := Real.sq_sqrt hrad_pos.le
  have hs_deriv : HasDerivAt s (k / s k) k := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + m_e ^ 2 * c ^ 2) (2 * k) k := by
      simpa using (hasDerivAt_pow 2 k).add_const (m_e ^ 2 * c ^ 2)
    refine (h1.sqrt hrad_pos.ne').congr_deriv ?_
    change (2 * k) / (2 * s k) = k / s k
    field_simp [hs_pos.ne']
  have hars_deriv : HasDerivAt (fun t : ℝ => Real.arsinh (t / (m_e * c))) (1 / s k) k := by
    have harg : HasDerivAt (fun t : ℝ => t / (m_e * c)) (1 / (m_e * c)) k :=
      (hasDerivAt_id k).div_const (m_e * c)
    have hraw := harg.arsinh
    have hden_eq : m_e * c * Real.sqrt (1 + (k / (m_e * c)) ^ 2) = s k := by
      have hl_pos : 0 < Real.sqrt (1 + (k / (m_e * c)) ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hsq : (m_e * c * Real.sqrt (1 + (k / (m_e * c)) ^ 2)) ^ 2 = s k ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), hs_sq]
        field_simp [hmc_pos.ne']
        ring
      exact (sq_eq_sq₀ (mul_pos hmc_pos hl_pos).le hs_pos.le).mp hsq
    refine hraw.congr_deriv ?_
    rw [smul_eq_mul, ← hden_eq]
    field_simp [hmc_pos.ne']
  have hpoly : HasDerivAt (fun t : ℝ => t * (2 * t ^ 2 + m_e ^ 2 * c ^ 2))
      (6 * k ^ 2 + m_e ^ 2 * c ^ 2) k := by
    have h2 := ((hasDerivAt_pow 2 k).const_mul 2).add_const (m_e ^ 2 * c ^ 2)
    exact ((hasDerivAt_id k).mul h2).congr_deriv (by simp only [id_eq]; norm_num; ring)
  have hpow3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * k ^ 2) k :=
    (hasDerivAt_pow 3 k).congr_deriv (by norm_num)
  have hmain := ((((hpoly.mul hs_deriv).sub (hars_deriv.const_mul (m_e ^ 4 * c ^ 4))).const_mul
    (c / 8)).sub (hpow3.const_mul ((1 / 3 : ℝ) * m_e * c ^ 2)))
  have hErel : SpecialRelativity.E_rel m_e c ![k, 0, 0] = c * s k := by
    unfold SpecialRelativity.E_rel
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have hsq : (SpecialRelativity.E_rel m_e c ![k, 0, 0]) ^ 2 = (c * s k) ^ 2 := by
      unfold SpecialRelativity.E_rel
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      rw [Real.sq_sqrt (by positivity), mul_pow, hs_sq]
      ring
    have hL_nn : 0 ≤ Real.sqrt (m_e ^ 2 * c ^ 4 + (k ^ 2 + 0 ^ 2 + 0 ^ 2) * c ^ 2) :=
      Real.sqrt_nonneg _
    exact (sq_eq_sq₀ hL_nn (mul_pos hc hs_pos).le).mp (by
      simpa [SpecialRelativity.E_rel] using hsq)
  refine hmain.congr_deriv ?_
  rw [hErel]
  have hnum : (6 * k ^ 2 + m_e ^ 2 * c ^ 2) * s k + k * (2 * k ^ 2 + m_e ^ 2 * c ^ 2) * (k / s k) -
      m_e ^ 4 * c ^ 4 * (1 / s k) = 8 * k ^ 2 * s k := by
    field_simp [hs_pos.ne']
    linear_combination (m_e ^ 2 * c ^ 2 - 2 * k ^ 2) * hs_sq
  calc (c / 8) * ((6 * k ^ 2 + m_e ^ 2 * c ^ 2) * s k +
        k * (2 * k ^ 2 + m_e ^ 2 * c ^ 2) * (k / s k) - m_e ^ 4 * c ^ 4 * (1 / s k)) -
        (1 / 3 : ℝ) * m_e * c ^ 2 * (3 * k ^ 2)
      = (c / 8) * (8 * k ^ 2 * s k) - (1 / 3 : ℝ) * m_e * c ^ 2 * (3 * k ^ 2) := by rw [hnum]
    _ = (c * s k - m_e * c ^ 2) * k ^ 2 := by ring

/-- **Target 5 (`CRY-446`):** Closed-form `Real.arsinh` integral evaluation of
`ChandrasekharLimit.u_rel_kin` and rigorous derivation of both nonrelativistic (`kF -> 0+`) and
ultrarelativistic (`kF -> +infty`) kinetic energy density limits. -/
theorem Chandrasekhar_u_rel_kin_ClosedForm_And_Asymptotics
    {m_e c : ℝ} (hm : 0 < m_e) (hc : 0 < c) :
    (∀ k : ℝ,
      HasDerivAt (F_rel_kin m_e c)
        ((SpecialRelativity.E_rel m_e c ![k, 0, 0] - m_e * c ^ 2) * k ^ 2) k) ∧
    (∀ kF : ℝ, 0 ≤ kF →
      ChandrasekharLimit.u_rel_kin m_e c kF = F_rel_kin m_e c kF / Real.pi ^ 2) ∧
    Filter.Tendsto
      (fun kF : ℝ => ChandrasekharLimit.u_rel_kin m_e c kF / DegeneracyPressure.u_NR_kF 2 m_e kF)
      (𝓝[>] 0) (𝓝 1) ∧
    Filter.Tendsto
      (fun kF : ℝ => ChandrasekharLimit.u_rel_kin m_e c kF / DegeneracyPressure.u_UR_kF 2 c kF)
      Filter.atTop (𝓝 1) := by
  have hder : ∀ k : ℝ,
      HasDerivAt (F_rel_kin m_e c)
        ((SpecialRelativity.E_rel m_e c ![k, 0, 0] - m_e * c ^ 2) * k ^ 2) k :=
    fun k => F_rel_kin_hasDerivAt hm hc k
  have hEcont : Continuous (fun k : ℝ => (SpecialRelativity.E_rel m_e c ![k, 0, 0] - m_e * c ^ 2) * k ^ 2) := by
    have h1 : Continuous (fun k : ℝ => SpecialRelativity.E_rel m_e c ![k, 0, 0]) := by
      unfold SpecialRelativity.E_rel
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      fun_prop
    fun_prop
  have hclosed : ∀ kF : ℝ, 0 ≤ kF →
      ChandrasekharLimit.u_rel_kin m_e c kF = F_rel_kin m_e c kF / Real.pi ^ 2 := by
    intro kF _
    have h0 : F_rel_kin m_e c 0 = 0 := by
      unfold F_rel_kin
      simp [Real.arsinh_zero]
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun k _ => hder k)
      (hEcont.intervalIntegrable 0 kF)
    unfold ChandrasekharLimit.u_rel_kin
    rw [hint, h0, sub_zero]
    ring
  have hNR_form : ∀ kF : ℝ,
      DegeneracyPressure.u_NR_kF 2 m_e kF = kF ^ 5 / (10 * Real.pi ^ 2 * m_e) := by
    intro kF
    have h := (DegeneracyPressure.FermiGas3D_Polytropic_NR53_And_UR43_EquationsOfState.2.1 2 m_e c kF).2.1
    rw [h]
    ring
  have hUR_form : ∀ kF : ℝ,
      DegeneracyPressure.u_UR_kF 2 c kF = c * kF ^ 4 / (4 * Real.pi ^ 2) := by
    intro kF
    have h := (DegeneracyPressure.FermiGas3D_Polytropic_NR53_And_UR43_EquationsOfState.2.1 2 m_e c kF).2.2
    rw [h]
    ring
  have hErel_eq : ∀ k : ℝ,
      SpecialRelativity.E_rel m_e c ![k, 0, 0] = Real.sqrt ((m_e * c ^ 2) ^ 2 + k ^ 2 * c ^ 2) := by
    intro k
    unfold SpecialRelativity.E_rel
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    congr 1; ring
  have hM_pos : 0 < m_e * c ^ 2 := by positivity
  have hNR_lim : Filter.Tendsto
      (fun kF : ℝ => ChandrasekharLimit.u_rel_kin m_e c kF / DegeneracyPressure.u_NR_kF 2 m_e kF)
      (𝓝[>] 0) (𝓝 1) := by
    have hC_pos : 0 < (5 : ℝ) / (28 * m_e ^ 2 * c ^ 2) := by positivity
    have hlow : Filter.Tendsto
        (fun kF : ℝ => 1 - (5 : ℝ) / (28 * m_e ^ 2 * c ^ 2) * kF ^ 2) (𝓝[>] 0) (𝓝 1) := by
      have h0 : Filter.Tendsto
          (fun kF : ℝ => 1 - (5 : ℝ) / (28 * m_e ^ 2 * c ^ 2) * kF ^ 2) (𝓝 0)
          (𝓝 (1 - (5 : ℝ) / (28 * m_e ^ 2 * c ^ 2) * (0 : ℝ) ^ 2)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_id.pow 2))
      simpa using h0.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with kF hkF
      have hkF_pos : 0 < kF := hkF
      have hden_pos : 0 < DegeneracyPressure.u_NR_kF 2 m_e kF := by
        rw [hNR_form]; positivity
      have hpt : ∀ k ∈ Set.Icc (0 : ℝ) kF,
          (k ^ 4 / (2 * m_e) - k ^ 6 / (8 * m_e ^ 3 * c ^ 2)) ≤
            (SpecialRelativity.E_rel m_e c ![k, 0, 0] - m_e * c ^ 2) * k ^ 2 := by
        intro k ⟨hk0, _⟩
        rw [hErel_eq]
        set E := Real.sqrt ((m_e * c ^ 2) ^ 2 + k ^ 2 * c ^ 2)
        have hE_sq : E ^ 2 = (m_e * c ^ 2) ^ 2 + k ^ 2 * c ^ 2 := Real.sq_sqrt (by positivity)
        have hE_ge : m_e * c ^ 2 ≤ E := by
          have hsq : (m_e * c ^ 2) ^ 2 ≤ E ^ 2 := by rw [hE_sq]; linarith [mul_nonneg (sq_nonneg k) (sq_nonneg c)]
          exact (sq_le_sq₀ hM_pos.le (Real.sqrt_nonneg _)).mp hsq
        have hE_le : E ≤ m_e * c ^ 2 + k ^ 2 / (2 * m_e) := by
          have hsq : E ^ 2 ≤ (m_e * c ^ 2 + k ^ 2 / (2 * m_e)) ^ 2 := by
            rw [hE_sq]
            have hsimp : (m_e * c ^ 2 + k ^ 2 / (2 * m_e)) ^ 2 - ((m_e * c ^ 2) ^ 2 + k ^ 2 * c ^ 2) =
                (k ^ 2 / (2 * m_e)) ^ 2 := by
              field_simp [hm.ne']; ring
            linarith [sq_nonneg (k ^ 2 / (2 * m_e))]
          exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp hsq
        have hsum_pos : 0 < E + m_e * c ^ 2 := by linarith
        have hdiff_eq : E - m_e * c ^ 2 = (k ^ 2 * c ^ 2) / (E + m_e * c ^ 2) := by
          rw [eq_div_iff hsum_pos.ne']
          linear_combination hE_sq
        have hgap : k ^ 2 / (2 * m_e) - (E - m_e * c ^ 2) ≤ k ^ 4 / (8 * m_e ^ 3 * c ^ 2) := by
          have h1 : k ^ 2 / (2 * m_e) - (E - m_e * c ^ 2) =
              k ^ 2 * c ^ 2 * (E - m_e * c ^ 2) / (2 * (m_e * c ^ 2) * (E + m_e * c ^ 2)) := by
            rw [hdiff_eq]
            field_simp [hm.ne', hc.ne', hsum_pos.ne']
            linear_combination k ^ 2 * hE_sq
          rw [h1]
          have hnum : k ^ 2 * c ^ 2 * (E - m_e * c ^ 2) ≤ k ^ 2 * c ^ 2 * (k ^ 2 / (2 * m_e)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have hden : 4 * (m_e * c ^ 2) ^ 2 ≤ 2 * (m_e * c ^ 2) * (E + m_e * c ^ 2) := by
            nlinarith
          have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hden
          refine hdiv.trans_eq ?_
          field_simp [hm.ne', hc.ne']; ring
        have hge := mul_le_mul_of_nonneg_right
          (by linarith [hgap] : k ^ 2 / (2 * m_e) - k ^ 4 / (8 * m_e ^ 3 * c ^ 2) ≤ E - m_e * c ^ 2)
          (sq_nonneg k)
        refine hge.trans_eq' ?_
        ring
      have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hkF_pos.le
        (Continuous.intervalIntegrable (by fun_prop) 0 kF)
        (hEcont.intervalIntegrable 0 kF) hpt
      have hpoly_int : (∫ k in (0 : ℝ)..kF, (k ^ 4 / (2 * m_e) - k ^ 6 / (8 * m_e ^ 3 * c ^ 2))) =
          kF ^ 5 / (10 * m_e) - kF ^ 7 / (56 * m_e ^ 3 * c ^ 2) := by
        have hF : ∀ k ∈ Set.uIcc (0 : ℝ) kF,
            HasDerivAt (fun t : ℝ => t ^ 5 / (10 * m_e) - t ^ 7 / (56 * m_e ^ 3 * c ^ 2))
              (k ^ 4 / (2 * m_e) - k ^ 6 / (8 * m_e ^ 3 * c ^ 2)) k := fun k _ =>
          (((hasDerivAt_pow 5 k).div_const (10 * m_e)).sub
            ((hasDerivAt_pow 7 k).div_const (56 * m_e ^ 3 * c ^ 2))).congr_deriv (by
              field_simp [hm.ne', hc.ne']; ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
          (Continuous.intervalIntegrable (by fun_prop) 0 kF)]
        ring
      rw [hpoly_int] at hmono
      have hu_ge : (1 / Real.pi ^ 2) * (kF ^ 5 / (10 * m_e) - kF ^ 7 / (56 * m_e ^ 3 * c ^ 2)) ≤
          ChandrasekharLimit.u_rel_kin m_e c kF := by
        unfold ChandrasekharLimit.u_rel_kin
        have hfac : (2 / (2 * Real.pi ^ 2)) = (1 / Real.pi ^ 2) := by
          field_simp [Real.pi_ne_zero]
        rw [hfac]
        exact mul_le_mul_of_nonneg_left hmono (by positivity)
      rw [le_div_iff₀ hden_pos, hNR_form]
      refine le_trans (le_of_eq ?_) hu_ge
      field_simp [Real.pi_ne_zero, hm.ne', hc.ne']
      ring
    · filter_upwards [self_mem_nhdsWithin] with kF hkF
      have hkF_pos : 0 < kF := hkF
      have hden_pos : 0 < DegeneracyPressure.u_NR_kF 2 m_e kF := by
        rw [hNR_form]; positivity
      have hpt : ∀ k ∈ Set.Icc (0 : ℝ) kF,
          (SpecialRelativity.E_rel m_e c ![k, 0, 0] - m_e * c ^ 2) * k ^ 2 ≤ k ^ 4 / (2 * m_e) := by
        intro k _
        rw [hErel_eq]
        set E := Real.sqrt ((m_e * c ^ 2) ^ 2 + k ^ 2 * c ^ 2)
        have hE_sq : E ^ 2 = (m_e * c ^ 2) ^ 2 + k ^ 2 * c ^ 2 := Real.sq_sqrt (by positivity)
        have hE_le : E ≤ m_e * c ^ 2 + k ^ 2 / (2 * m_e) := by
          have hsq : E ^ 2 ≤ (m_e * c ^ 2 + k ^ 2 / (2 * m_e)) ^ 2 := by
            rw [hE_sq]
            have hsimp : (m_e * c ^ 2 + k ^ 2 / (2 * m_e)) ^ 2 - ((m_e * c ^ 2) ^ 2 + k ^ 2 * c ^ 2) =
                (k ^ 2 / (2 * m_e)) ^ 2 := by
              field_simp [hm.ne']; ring
            linarith [sq_nonneg (k ^ 2 / (2 * m_e))]
          exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp hsq
        have hle := mul_le_mul_of_nonneg_right
          (by linarith [hE_le] : E - m_e * c ^ 2 ≤ k ^ 2 / (2 * m_e)) (sq_nonneg k)
        refine hle.trans_eq ?_
        ring
      have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hkF_pos.le
        (hEcont.intervalIntegrable 0 kF)
        (Continuous.intervalIntegrable (by fun_prop) 0 kF) hpt
      have hpoly_int : (∫ k in (0 : ℝ)..kF, k ^ 4 / (2 * m_e)) = kF ^ 5 / (10 * m_e) := by
        have hF : ∀ k ∈ Set.uIcc (0 : ℝ) kF,
            HasDerivAt (fun t : ℝ => t ^ 5 / (10 * m_e)) (k ^ 4 / (2 * m_e)) k := fun k _ =>
          ((hasDerivAt_pow 5 k).div_const (10 * m_e)).congr_deriv (by
            field_simp [hm.ne']; ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
          (Continuous.intervalIntegrable (by fun_prop) 0 kF)]
        ring
      rw [hpoly_int] at hmono
      rw [div_le_one hden_pos, hNR_form]
      unfold ChandrasekharLimit.u_rel_kin
      have hfac : (2 / (2 * Real.pi ^ 2)) = (1 / Real.pi ^ 2) := by
        field_simp [Real.pi_ne_zero]
      rw [hfac]
      calc (1 / Real.pi ^ 2) * ∫ k in (0 : ℝ)..kF,
            (SpecialRelativity.E_rel m_e c ![k, 0, 0] - m_e * c ^ 2) * k ^ 2
          ≤ (1 / Real.pi ^ 2) * (kF ^ 5 / (10 * m_e)) :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
        _ = kF ^ 5 / (10 * Real.pi ^ 2 * m_e) := by ring
  have hUR_lim : Filter.Tendsto
      (fun kF : ℝ => ChandrasekharLimit.u_rel_kin m_e c kF / DegeneracyPressure.u_UR_kF 2 c kF)
      Filter.atTop (𝓝 1) := by
    have hlow : Filter.Tendsto (fun kF : ℝ => 1 - (4 * m_e * c / 3) / kF) Filter.atTop (𝓝 1) := by
      have hinv : Filter.Tendsto (fun kF : ℝ => (4 * m_e * c / 3) / kF) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using tendsto_const_nhds.sub hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with kF hkF
      have hkF_pos : 0 < kF := by linarith
      have hden_pos : 0 < DegeneracyPressure.u_UR_kF 2 c kF := by
        rw [hUR_form]; positivity
      have hpt : ∀ k ∈ Set.Icc (0 : ℝ) kF,
          (c * k ^ 3 - m_e * c ^ 2 * k ^ 2) ≤
            (SpecialRelativity.E_rel m_e c ![k, 0, 0] - m_e * c ^ 2) * k ^ 2 := by
        intro k ⟨hk0, _⟩
        rw [hErel_eq]
        set E := Real.sqrt ((m_e * c ^ 2) ^ 2 + k ^ 2 * c ^ 2)
        have hE_sq : E ^ 2 = (m_e * c ^ 2) ^ 2 + k ^ 2 * c ^ 2 := Real.sq_sqrt (by positivity)
        have hE_ge : k * c ≤ E := by
          have hsq : (k * c) ^ 2 ≤ E ^ 2 := by rw [hE_sq]; linarith [sq_nonneg (m_e * c ^ 2)]
          exact (sq_le_sq₀ (mul_nonneg hk0 hc.le) (Real.sqrt_nonneg _)).mp hsq
        have hge := mul_le_mul_of_nonneg_right
          (by linarith [hE_ge] : c * k - m_e * c ^ 2 ≤ E - m_e * c ^ 2) (sq_nonneg k)
        refine hge.trans_eq' ?_
        ring
      have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hkF_pos.le
        (Continuous.intervalIntegrable (by fun_prop) 0 kF)
        (hEcont.intervalIntegrable 0 kF) hpt
      have hpoly_int : (∫ k in (0 : ℝ)..kF, (c * k ^ 3 - m_e * c ^ 2 * k ^ 2)) =
          c * kF ^ 4 / 4 - m_e * c ^ 2 * kF ^ 3 / 3 := by
        have hF : ∀ k ∈ Set.uIcc (0 : ℝ) kF,
            HasDerivAt (fun t : ℝ => c * t ^ 4 / 4 - m_e * c ^ 2 * t ^ 3 / 3)
              (c * k ^ 3 - m_e * c ^ 2 * k ^ 2) k := fun k _ =>
          ((((hasDerivAt_pow 4 k).const_mul c).div_const 4).sub
            (((hasDerivAt_pow 3 k).const_mul (m_e * c ^ 2)).div_const 3)).congr_deriv (by ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
          (Continuous.intervalIntegrable (by fun_prop) 0 kF)]
        ring
      rw [hpoly_int] at hmono
      rw [le_div_iff₀ hden_pos, hUR_form]
      unfold ChandrasekharLimit.u_rel_kin
      have hfac : (2 / (2 * Real.pi ^ 2)) = (1 / Real.pi ^ 2) := by
        field_simp [Real.pi_ne_zero]
      rw [hfac]
      have hu_ge : (1 / Real.pi ^ 2) * (c * kF ^ 4 / 4 - m_e * c ^ 2 * kF ^ 3 / 3) ≤
          (1 / Real.pi ^ 2) * ∫ k in (0 : ℝ)..kF,
            (SpecialRelativity.E_rel m_e c ![k, 0, 0] - m_e * c ^ 2) * k ^ 2 :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
      refine le_trans (le_of_eq ?_) hu_ge
      field_simp [Real.pi_ne_zero, hc.ne', hkF_pos.ne']
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with kF hkF
      have hkF_pos : 0 < kF := by linarith
      have hlt : ChandrasekharLimit.u_rel_kin m_e c kF < DegeneracyPressure.u_UR_kF 2 c kF :=
        (ChandrasekharLimit.Chandrasekhar_PolytropicEquilibrium_NRMinimum_And_URCollapseLimit.2.2.2.2.2.1
          m_e c kF hm hc hkF_pos)
      exact (div_le_one (by rw [hUR_form]; positivity)).mpr hlt.le
  exact ⟨hder, hclosed, hNR_lim, hUR_lim⟩

private lemma fccShiftsZ_checks :
    (∀ i : Fin 3, ∑ e : Fin 12, Core.fccShiftsZ e i = 0) ∧
    (∀ i j : Fin 3,
      ∑ e : Fin 12, Core.fccShiftsZ e i * Core.fccShiftsZ e j = if i = j then 8 else 0) := by
  decide

private lemma fccShiftsZ_moments :
    (∀ i : Fin 3, ∑ e : Fin 12, (Core.fccShiftsZ e i : ℝ) = 0) ∧
    (∀ i j : Fin 3,
      ∑ e : Fin 12, (Core.fccShiftsZ e i : ℝ) * (Core.fccShiftsZ e j : ℝ) =
        if i = j then 8 else 0) := by
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · exact_mod_cast fccShiftsZ_checks.1 i
  · by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      have h := fccShiftsZ_checks.2 i j
      simp only [hij, ↓reduceIte] at h
      exact_mod_cast h
    · simp only [hij, ↓reduceIte]
      have h := fccShiftsZ_checks.2 i j
      simp only [hij, ↓reduceIte] at h
      exact_mod_cast h

/-- **Target 9 (`CRY-498`, in part):** Universal discrete `curl(grad) = 0`, `div(curl) = 0`, and
general `HasFDerivAt` continuum limit for `KerrVacuumBirkhoffGaugeAndLenseThirring.gradFCC12`
(the 12-neighbor stencil choice itself is not forced). -/
theorem FCC12_Grad_Curl_ExactIdentities_And_ContinuumLimit :
    (∀ (f : (Fin 3 → ℝ) → ℝ) (h : ℝ) (x : Fin 3 → ℝ),
      KerrVacuumBirkhoffGaugeAndLenseThirring.curlFCC12
        (KerrVacuumBirkhoffGaugeAndLenseThirring.gradFCC12 f h) h x = 0) ∧
    (∀ (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (h : ℝ) (x : Fin 3 → ℝ),
      ∑ j : Fin 3,
        KerrVacuumBirkhoffGaugeAndLenseThirring.gradFCC12
          (fun y => KerrVacuumBirkhoffGaugeAndLenseThirring.curlFCC12 A h y j) h x j = 0) ∧
    (∀ (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (df : (Fin 3 → ℝ) →L[ℝ] ℝ),
      HasFDerivAt f df x →
      ∀ i : Fin 3,
        Filter.Tendsto
          (fun h : ℝ => KerrVacuumBirkhoffGaugeAndLenseThirring.gradFCC12 f h x i)
          (𝓝[≠] 0) (𝓝 (df (Pi.single i (1 : ℝ))))) := by
  have hhess : ∀ (f : (Fin 3 → ℝ) → ℝ) (h : ℝ) (x : Fin 3 → ℝ) (j k : Fin 3),
      KerrVacuumBirkhoffGaugeAndLenseThirring.gradFCC12
        (fun y => KerrVacuumBirkhoffGaugeAndLenseThirring.gradFCC12 f h y k) h x j =
      KerrVacuumBirkhoffGaugeAndLenseThirring.gradFCC12
        (fun y => KerrVacuumBirkhoffGaugeAndLenseThirring.gradFCC12 f h y j) h x k := by
    intro f h x j k
    unfold KerrVacuumBirkhoffGaugeAndLenseThirring.gradFCC12
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e1 _ => Finset.sum_congr rfl fun e2 _ => ?_
    have hx : (fun m : Fin 3 =>
        (x m + h * (Core.fccShiftsZ e2 m : ℝ)) + h * (Core.fccShiftsZ e1 m : ℝ)) =
        (fun m : Fin 3 =>
        (x m + h * (Core.fccShiftsZ e1 m : ℝ)) + h * (Core.fccShiftsZ e2 m : ℝ)) := by
      funext m; ring
    rw [hx]
    ring
  have hcurl_grad : ∀ (f : (Fin 3 → ℝ) → ℝ) (h : ℝ) (x : Fin 3 → ℝ),
      KerrVacuumBirkhoffGaugeAndLenseThirring.curlFCC12
        (KerrVacuumBirkhoffGaugeAndLenseThirring.gradFCC12 f h) h x = 0 := by
    intro f h x
    ext i
    unfold KerrVacuumBirkhoffGaugeAndLenseThirring.curlFCC12
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [ClassicGRKerrRNBirkhoffAndPlanckLocking.curl3, Pi.zero_apply]
    · rw [hhess f h x 1 2, sub_self]
    · rw [hhess f h x 2 0, sub_self]
    · rw [hhess f h x 0 1, sub_self]
  have hdiv_curl : ∀ (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (h : ℝ) (x : Fin 3 → ℝ),
      ∑ j : Fin 3,
        KerrVacuumBirkhoffGaugeAndLenseThirring.gradFCC12
          (fun y => KerrVacuumBirkhoffGaugeAndLenseThirring.curlFCC12 A h y j) h x j = 0 := by
    intro A h x
    have hlin : ∀ (g1 g2 : (Fin 3 → ℝ) → ℝ) (j : Fin 3),
        KerrVacuumBirkhoffGaugeAndLenseThirring.gradFCC12 (fun y => g1 y - g2 y) h x j =
          KerrVacuumBirkhoffGaugeAndLenseThirring.gradFCC12 g1 h x j -
          KerrVacuumBirkhoffGaugeAndLenseThirring.gradFCC12 g2 h x j := by
      intro g1 g2 j
      unfold KerrVacuumBirkhoffGaugeAndLenseThirring.gradFCC12
      simp only [mul_sub, Finset.sum_sub_distrib]
    rw [Fin.sum_univ_three]
    have hc0 : (fun y => KerrVacuumBirkhoffGaugeAndLenseThirring.curlFCC12 A h y 0) =
        fun y =>
          KerrVacuumBirkhoffGaugeAndLenseThirring.gradFCC12 (fun z => A z 2) h y 1 -
          KerrVacuumBirkhoffGaugeAndLenseThirring.gradFCC12 (fun z => A z 1) h y 2 := rfl
    have hc1 : (fun y => KerrVacuumBirkhoffGaugeAndLenseThirring.curlFCC12 A h y 1) =
        fun y =>
          KerrVacuumBirkhoffGaugeAndLenseThirring.gradFCC12 (fun z => A z 0) h y 2 -
          KerrVacuumBirkhoffGaugeAndLenseThirring.gradFCC12 (fun z => A z 2) h y 0 := rfl
    have hc2 : (fun y => KerrVacuumBirkhoffGaugeAndLenseThirring.curlFCC12 A h y 2) =
        fun y =>
          KerrVacuumBirkhoffGaugeAndLenseThirring.gradFCC12 (fun z => A z 1) h y 0 -
          KerrVacuumBirkhoffGaugeAndLenseThirring.gradFCC12 (fun z => A z 0) h y 1 := rfl
    rw [hc0, hc1, hc2, hlin _ _ 0, hlin _ _ 1, hlin _ _ 2]
    rw [hhess (fun z => A z 2) h x 0 1, hhess (fun z => A z 0) h x 1 2,
      hhess (fun z => A z 1) h x 2 0]
    ring
  have hlim : ∀ (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (df : (Fin 3 → ℝ) →L[ℝ] ℝ),
      HasFDerivAt f df x →
      ∀ i : Fin 3,
        Filter.Tendsto
          (fun h : ℝ => KerrVacuumBirkhoffGaugeAndLenseThirring.gradFCC12 f h x i)
          (𝓝[≠] 0) (𝓝 (df (Pi.single i (1 : ℝ)))) := by
    intro f x df hdf i
    let svec : Fin 12 → Fin 3 → ℝ := fun e k => (Core.fccShiftsZ e k : ℝ)
    have hm1 := fccShiftsZ_moments.1 i
    have hm2 : ∀ j : Fin 3, ∑ e : Fin 12, svec e i * svec e j = if i = j then 8 else 0 :=
      fun j => fccShiftsZ_moments.2 i j
    have hdf_svec : ∑ e : Fin 12, (svec e i / 8) * df (svec e) = df (Pi.single i (1 : ℝ)) := by
      have hdecomp : ∀ e : Fin 12, svec e = ∑ j : Fin 3, svec e j • (Pi.single j (1 : ℝ) : Fin 3 → ℝ) := by
        intro e
        ext k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        rw [Finset.sum_eq_single k (fun b _ hbk => by simp [Ne.symm hbk])
          (fun hk => absurd (Finset.mem_univ k) hk)]
        simp
      have hdf_exp : ∀ e : Fin 12, df (svec e) = ∑ j : Fin 3, svec e j * df (Pi.single j (1 : ℝ)) := by
        intro e
        conv_lhs => rw [hdecomp e]
        simp only [map_sum, map_smul, smul_eq_mul]
      simp_rw [hdf_exp, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ j : Fin 3,
          (∑ e : Fin 12, (svec e i / 8) * (svec e j * df (Pi.single j (1 : ℝ)))) =
            if i = j then df (Pi.single j (1 : ℝ)) else 0 := by
        intro j
        have hsum : (∑ e : Fin 12, (svec e i / 8) * (svec e j * df (Pi.single j (1 : ℝ)))) =
            (∑ e : Fin 12, svec e i * svec e j) * (df (Pi.single j (1 : ℝ)) / 8) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => by ring
        rw [hsum, hm2 j]
        split_ifs <;> ring
      simp_rw [hterm]
      rw [Finset.sum_eq_single i (fun j _ hji => by simp [Ne.symm hji])
        (fun hi => absurd (Finset.mem_univ i) hi)]
      simp
    have hrem : ∀ e : Fin 12,
        Filter.Tendsto
          (fun h : ℝ => (f (fun k => x k + h * svec e k) - f x - h * df (svec e)) / h)
          (𝓝[≠] 0) (𝓝 0) := by
      intro e
      have htend : Filter.Tendsto (fun h : ℝ => x + h • svec e) (𝓝[≠] 0) (𝓝 x) := by
        have hcont : Continuous (fun h : ℝ => x + h • svec e) := by fun_prop
        have h0 : Filter.Tendsto (fun h : ℝ => x + h • svec e) (𝓝 (0 : ℝ)) (𝓝 x) := by
          simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
        exact h0.mono_left nhdsWithin_le_nhds
      have hlo : (fun h : ℝ => f (x + h • svec e) - f x - df (h • svec e)) =o[𝓝[≠] 0]
          (fun h : ℝ => h • svec e) := by
        have h1 := hdf.isLittleO.comp_tendsto htend
        simpa [Function.comp_def, add_sub_cancel_left] using h1
      have hbo : (fun h : ℝ => h • svec e) =O[𝓝[≠] 0] (fun h : ℝ => h) :=
        Asymptotics.isBigO_iff.mpr ⟨‖svec e‖, Filter.Eventually.of_forall fun h => by
          rw [norm_smul, mul_comm]⟩
      have hdiv := (hlo.trans_isBigO hbo).tendsto_div_nhds_zero
      refine hdiv.congr (fun h => ?_)
      have hxs : (fun k => x k + h * svec e k) = x + h • svec e := rfl
      rw [hxs, map_smul, smul_eq_mul]
    have hsum_rem : Filter.Tendsto
        (fun h : ℝ => ∑ e : Fin 12, (svec e i / 8) *
          ((f (fun k => x k + h * svec e k) - f x - h * df (svec e)) / h))
        (𝓝[≠] 0) (𝓝 0) := by
      have hsum_lim : Filter.Tendsto
          (fun h : ℝ => ∑ e : Fin 12, (svec e i / 8) *
            ((f (fun k => x k + h * svec e k) - f x - h * df (svec e)) / h))
          (𝓝[≠] 0) (𝓝 (∑ _e : Fin 12, (0 : ℝ))) :=
        tendsto_finsetSum Finset.univ fun e _ => by
          simpa only [mul_zero] using (tendsto_const_nhds (x := svec e i / 8)).mul (hrem e)
      simpa using hsum_lim
    have htot := hsum_rem.add (tendsto_const_nhds (x := df (Pi.single i (1 : ℝ))))
    rw [zero_add] at htot
    refine htot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : h ≠ 0 := hh
    unfold KerrVacuumBirkhoffGaugeAndLenseThirring.gradFCC12
    have hsum_zero : (∑ e : Fin 12, (svec e i / 8) * (f x / h)) = 0 := by
      rw [← Finset.sum_mul]
      have h0 : (∑ e : Fin 12, svec e i / 8) = 0 := by
        rw [← Finset.sum_div, hm1, zero_div]
      rw [h0, zero_mul]
    calc (∑ e : Fin 12, (svec e i / 8) *
          ((f (fun k => x k + h * svec e k) - f x - h * df (svec e)) / h)) +
          df (Pi.single i (1 : ℝ))
        = (∑ e : Fin 12, (svec e i / 8) * (f (fun k => x k + h * svec e k) / h)) -
          (∑ e : Fin 12, (svec e i / 8) * (f x / h)) -
          (∑ e : Fin 12, (svec e i / 8) * df (svec e)) +
          df (Pi.single i (1 : ℝ)) := by
            simp only [← Finset.sum_sub_distrib]
            congr 1
            refine Finset.sum_congr rfl fun e _ => ?_
            field_simp [hh0]
      _ = (∑ e : Fin 12, (svec e i / 8) * (f (fun k => x k + h * svec e k) / h)) := by
            rw [hsum_zero, hdf_svec]; ring
      _ = (1 / (8 * h)) * ∑ e : Fin 12,
            (Core.fccShiftsZ e i : ℝ) * f (fun k => x k + h * (Core.fccShiftsZ e k : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => ?_
            dsimp only [svec]; ring
  exact ⟨hcurl_grad, hdiv_curl, hlim⟩


/-! ## Section 2: Lattice Counting, Continuum Density Scaling, and DeWitt Householder Reflections (`CRY-480`, `CRY-452`, `CRY-455`) -/

private lemma card_Icc_parity (R : ℕ) (b : ℤ) (hb : b = 0 ∨ b = 1) :
    ((Finset.Icc (-(R : ℤ)) (R : ℤ)).filter fun x => x % 2 = b).card =
      R + (if (R : ℤ) % 2 = b then 1 else 0) := by
  let off : ℤ := if (-(R : ℤ) - b) % 2 = 0 then 0 else 1
  have hoff_eq : (off = 0 ↔ (R : ℤ) % 2 = b) := by
    dsimp only [off]
    rcases hb with rfl | rfl <;> split_ifs <;> omega
  let m : ℕ := R + if (R : ℤ) % 2 = b then 1 else 0
  let φ : ℕ → ℤ := fun k => -(R : ℤ) + off + 2 * (k : ℤ)
  have hmem : ∀ k ∈ Finset.range m,
      φ k ∈ (Finset.Icc (-(R : ℤ)) (R : ℤ)).filter fun x => x % 2 = b := by
    intro k hk
    rw [Finset.mem_range] at hk
    dsimp only [φ, m] at hk ⊢
    simp only [Finset.mem_filter, Finset.mem_Icc]
    rcases hb with rfl | rfl
    · by_cases hpar : (R : ℤ) % 2 = 0
      · have hoff0 : off = 0 := hoff_eq.mpr hpar
        simp only [hpar, ↓reduceIte] at hk
        rw [hoff0]; refine ⟨⟨by omega, by omega⟩, by omega⟩
      · have hoff1 : off = 1 := by dsimp only [off]; split_ifs <;> omega
        simp only [hpar, ↓reduceIte] at hk
        rw [hoff1]; refine ⟨⟨by omega, by omega⟩, by omega⟩
    · by_cases hpar : (R : ℤ) % 2 = 1
      · have hoff0 : off = 0 := hoff_eq.mpr hpar
        simp only [hpar, ↓reduceIte] at hk
        rw [hoff0]; refine ⟨⟨by omega, by omega⟩, by omega⟩
      · have hoff1 : off = 1 := by dsimp only [off]; split_ifs <;> omega
        simp only [hpar, ↓reduceIte] at hk
        rw [hoff1]; refine ⟨⟨by omega, by omega⟩, by omega⟩
  have hinj : ∀ a ∈ Finset.range m, ∀ c ∈ Finset.range m, φ a = φ c → a = c := by
    intro a _ c _ hac
    dsimp only [φ] at hac
    omega
  have hsurj : ∀ x ∈ (Finset.Icc (-(R : ℤ)) (R : ℤ)).filter fun x => x % 2 = b,
      ∃ k ∈ Finset.range m, φ k = x := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx
    rcases hx with ⟨⟨hx1, hx2⟩, hxb⟩
    have hpar_diff : (x - (-(R : ℤ) + off)) % 2 = 0 := by
      dsimp only [off]; rcases hb with rfl | rfl <;> split_ifs <;> omega
    have hk_nn : 0 ≤ (x - (-(R : ℤ) + off)) / 2 := by
      dsimp only [off]; rcases hb with rfl | rfl <;> split_ifs <;> omega
    let k : ℕ := Int.toNat ((x - (-(R : ℤ) + off)) / 2)
    have hk_eq : (k : ℤ) = (x - (-(R : ℤ) + off)) / 2 := Int.toNat_of_nonneg hk_nn
    have hmul : 2 * (k : ℤ) = x - (-(R : ℤ) + off) := by
      rw [hk_eq]
      exact Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hpar_diff)
    have hk_lt : k < m := by
      dsimp only [m]
      by_cases hpar : (R : ℤ) % 2 = b
      · have hoff0 : off = 0 := hoff_eq.mpr hpar
        simp only [hpar, ↓reduceIte]
        rw [hoff0] at hmul; omega
      · have hoff1 : off = 1 := by
          dsimp only [off]
          rcases hb with rfl | rfl <;> split_ifs <;> omega
        simp only [hpar, ↓reduceIte]
        rw [hoff1] at hmul; omega
    refine ⟨k, Finset.mem_range.mpr hk_lt, ?_⟩
    dsimp only [φ]; linarith
  refine (Finset.card_bij (fun k _ => φ k) hmem hinj (fun x hx => ?_)).symm.trans (Finset.card_range m)
  obtain ⟨k, hk, hkx⟩ := hsurj x hx
  exact ⟨k, hk, hkx⟩

private lemma card_pair_parity (R : ℕ) (b : ℤ) (hb : b = 0 ∨ b = 1) :
    let I := Finset.Icc (-(R : ℤ)) (R : ℤ)
    ((I ×ˢ I).filter fun p => (p.1 + p.2) % 2 = b).card =
      2 * R ^ 2 + 2 * R + (if b = 0 then 1 else 0) := by
  intro I
  let Ie := I.filter fun x => x % 2 = 0
  let Io := I.filter fun x => x % 2 = 1
  have hIe : Ie.card = R + (if (R : ℤ) % 2 = 0 then 1 else 0) := card_Icc_parity R 0 (Or.inl rfl)
  have hIo : Io.card = R + (if (R : ℤ) % 2 = 1 then 1 else 0) := card_Icc_parity R 1 (Or.inr rfl)
  rcases hb with rfl | rfl
  · have hsplit : ((I ×ˢ I).filter fun p => (p.1 + p.2) % 2 = 0) = (Ie ×ˢ Ie) ∪ (Io ×ˢ Io) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Ie, Io]
      have hmod : (x + y) % 2 = 0 ↔ (x % 2 = 0 ∧ y % 2 = 0) ∨ (x % 2 = 1 ∧ y % 2 = 1) := by omega
      tauto
    have hdisj : Disjoint (Ie ×ˢ Ie) (Io ×ˢ Io) := by
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_filter, Ie, Io] at h1 h2
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product, hIe, hIo]
    simp only [↓reduceIte]
    rcases Int.emod_two_eq_zero_or_one (R : ℤ) with hR | hR <;>
      simp only [hR, zero_ne_one, one_ne_zero, ↓reduceIte] <;> ring
  · have hsplit : ((I ×ˢ I).filter fun p => (p.1 + p.2) % 2 = 1) = (Ie ×ˢ Io) ∪ (Io ×ˢ Ie) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Ie, Io]
      have hmod : (x + y) % 2 = 1 ↔ (x % 2 = 0 ∧ y % 2 = 1) ∨ (x % 2 = 1 ∧ y % 2 = 0) := by omega
      tauto
    have hdisj : Disjoint (Ie ×ˢ Io) (Io ×ˢ Ie) := by
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_filter, Ie, Io] at h1 h2
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product, hIe, hIo]
    simp only [one_ne_zero, ↓reduceIte]
    rcases Int.emod_two_eq_zero_or_one (R : ℤ) with hR | hR <;>
      simp only [hR, zero_ne_one, one_ne_zero, ↓reduceIte] <;> ring

private lemma fccBox_card_exact (R : ℕ) :
    (CasiniBekensteinSecondLawAndHolography.fccBox R).card =
      4 * R ^ 3 + 6 * R ^ 2 + 3 * R + (if R % 2 = 0 then 1 else 0) := by
  let I : Finset ℤ := Finset.Icc (-(R : ℤ)) (R : ℤ)
  let S := (I ×ˢ I).sigma fun xy => I.filter fun z => (xy.1 + xy.2 + z) % 2 = 0
  have hbij : S.card = (CasiniBekensteinSecondLawAndHolography.fccBox R).card := by
    refine Finset.card_bij (fun p _ => (p.1.1, p.1.2, p.2)) ?_ ?_ ?_
    · rintro ⟨⟨x, y⟩, z⟩ hp
      simp only [S, I, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter,
        CasiniBekensteinSecondLawAndHolography.fccBox] at hp ⊢
      exact ⟨⟨hp.1.1, hp.1.2, hp.2.1⟩, hp.2.2⟩
    · rintro ⟨⟨x1, y1⟩, z1⟩ _ ⟨⟨x2, y2⟩, z2⟩ _ h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      rfl
    · rintro ⟨x, y, z⟩ hp
      simp only [CasiniBekensteinSecondLawAndHolography.fccBox, Finset.mem_filter,
        Finset.mem_product] at hp
      refine ⟨⟨(x, y), z⟩, ?_, rfl⟩
      simp only [S, I, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter]
      exact ⟨⟨hp.1.1, hp.1.2.1⟩, hp.1.2.2, hp.2⟩
  rw [← hbij, Finset.card_sigma]
  have hsplit : I ×ˢ I =
      ((I ×ˢ I).filter fun xy => (xy.1 + xy.2) % 2 = 0) ∪
      ((I ×ˢ I).filter fun xy => (xy.1 + xy.2) % 2 = 1) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    rcases Int.emod_two_eq_zero_or_one (x + y) with h | h <;> simp [h]
  have hdisj : Disjoint
      ((I ×ˢ I).filter fun xy => (xy.1 + xy.2) % 2 = 0)
      ((I ×ˢ I).filter fun xy => (xy.1 + xy.2) % 2 = 1) := by
    rw [Finset.disjoint_left]
    intro xy h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have h0 : ∀ xy ∈ (I ×ˢ I).filter fun xy => (xy.1 + xy.2) % 2 = 0,
      (I.filter fun z => (xy.1 + xy.2 + z) % 2 = 0).card =
        R + (if (R : ℤ) % 2 = 0 then 1 else 0) := by
    intro xy hxy
    have hxy2 : (xy.1 + xy.2) % 2 = 0 := (Finset.mem_filter.mp hxy).2
    have hfeq : (I.filter fun z => (xy.1 + xy.2 + z) % 2 = 0) = I.filter fun z => z % 2 = 0 := by
      ext z; simp only [Finset.mem_filter]; exact and_congr_right fun _ => by omega
    rw [hfeq]
    exact card_Icc_parity R 0 (Or.inl rfl)
  have h1 : ∀ xy ∈ (I ×ˢ I).filter fun xy => (xy.1 + xy.2) % 2 = 1,
      (I.filter fun z => (xy.1 + xy.2 + z) % 2 = 0).card =
        R + (if (R : ℤ) % 2 = 1 then 1 else 0) := by
    intro xy hxy
    have hxy2 : (xy.1 + xy.2) % 2 = 1 := (Finset.mem_filter.mp hxy).2
    have hfeq : (I.filter fun z => (xy.1 + xy.2 + z) % 2 = 0) = I.filter fun z => z % 2 = 1 := by
      ext z; simp only [Finset.mem_filter]; exact and_congr_right fun _ => by omega
    rw [hfeq]
    exact card_Icc_parity R 1 (Or.inr rfl)
  rw [Finset.sum_congr rfl h0, Finset.sum_congr rfl h1, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul, card_pair_parity R 0 (Or.inl rfl),
    card_pair_parity R 1 (Or.inr rfl)]
  have hmod : (R : ℤ) % 2 = 0 ↔ R % 2 = 0 := by omega
  rcases Int.emod_two_eq_zero_or_one (R : ℤ) with hR | hR
  · have hRN : R % 2 = 0 := hmod.mp hR
    simp only [hR, hRN, zero_ne_one, one_ne_zero, ↓reduceIte]
    ring
  · have hRN : R % 2 ≠ 0 := by omega
    simp only [hR, hRN, one_ne_zero, ↓reduceIte]
    ring

private def shift3 (p s : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (p.1 + s.1, p.2.1 + s.2.1, p.2.2 + s.2.2)

private lemma fccBox_shift_card_eq (R : ℕ) (f : (ℤ × ℤ × ℤ) ≃ (ℤ × ℤ × ℤ))
    (hadd : ∀ p s, f (shift3 p s) = shift3 (f p) (f s))
    (hbox : ∀ p, f p ∈ CasiniBekensteinSecondLawAndHolography.fccBox R ↔
      p ∈ CasiniBekensteinSecondLawAndHolography.fccBox R)
    (s : ℤ × ℤ × ℤ) :
    ((CasiniBekensteinSecondLawAndHolography.fccBox R).filter fun p =>
      shift3 p s ∉ CasiniBekensteinSecondLawAndHolography.fccBox R).card =
    ((CasiniBekensteinSecondLawAndHolography.fccBox R).filter fun p =>
      shift3 p (f s) ∉ CasiniBekensteinSecondLawAndHolography.fccBox R).card := by
  refine Finset.card_bij (fun p _ => f p) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    refine ⟨(hbox p).mpr hp.1, ?_⟩
    rw [← hadd p s, hbox]
    exact hp.2
  · intro a _ b _ hab
    exact f.injective hab
  · intro q hq
    simp only [Finset.mem_filter] at hq
    refine ⟨f.symm q, ?_, f.apply_symm_apply q⟩
    simp only [Finset.mem_filter]
    refine ⟨(hbox (f.symm q)).mp (by simpa using hq.1), ?_⟩
    rw [← hbox, hadd, f.apply_symm_apply]
    exact hq.2

private def rotXYZ : (ℤ × ℤ × ℤ) ≃ (ℤ × ℤ × ℤ) where
  toFun p := (p.2.1, p.2.2, p.1)
  invFun p := (p.2.2, p.1, p.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

private def negX : (ℤ × ℤ × ℤ) ≃ (ℤ × ℤ × ℤ) where
  toFun p := (-p.1, p.2.1, p.2.2)
  invFun p := (-p.1, p.2.1, p.2.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

private def negY : (ℤ × ℤ × ℤ) ≃ (ℤ × ℤ × ℤ) where
  toFun p := (p.1, -p.2.1, p.2.2)
  invFun p := (p.1, -p.2.1, p.2.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

private def negZ : (ℤ × ℤ × ℤ) ≃ (ℤ × ℤ × ℤ) where
  toFun p := (p.1, p.2.1, -p.2.2)
  invFun p := (p.1, p.2.1, -p.2.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

private def swapXY : (ℤ × ℤ × ℤ) ≃ (ℤ × ℤ × ℤ) where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun p := (p.2.1, p.1, p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma fccBox_symms (R : ℕ) :
    (∀ p, rotXYZ p ∈ CasiniBekensteinSecondLawAndHolography.fccBox R ↔
      p ∈ CasiniBekensteinSecondLawAndHolography.fccBox R) ∧
    (∀ p, negX p ∈ CasiniBekensteinSecondLawAndHolography.fccBox R ↔
      p ∈ CasiniBekensteinSecondLawAndHolography.fccBox R) ∧
    (∀ p, negY p ∈ CasiniBekensteinSecondLawAndHolography.fccBox R ↔
      p ∈ CasiniBekensteinSecondLawAndHolography.fccBox R) ∧
    (∀ p, negZ p ∈ CasiniBekensteinSecondLawAndHolography.fccBox R ↔
      p ∈ CasiniBekensteinSecondLawAndHolography.fccBox R) ∧
    (∀ p, swapXY p ∈ CasiniBekensteinSecondLawAndHolography.fccBox R ↔
      p ∈ CasiniBekensteinSecondLawAndHolography.fccBox R) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · rintro ⟨x, y, z⟩
    simp only [rotXYZ, negX, negY, negZ, swapXY, Equiv.coe_fn_mk,
      CasiniBekensteinSecondLawAndHolography.fccBox, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc]
    omega

private lemma fccBox_cut110_card (R : ℕ) :
    ((CasiniBekensteinSecondLawAndHolography.fccBox R).filter fun p =>
      shift3 p (1, 1, 0) ∉ CasiniBekensteinSecondLawAndHolography.fccBox R).card =
      4 * R ^ 2 + 3 * R + (if R % 2 = 0 then 1 else 0) := by
  let B := CasiniBekensteinSecondLawAndHolography.fccBox R
  let A1 := B.filter fun p => p.1 = (R : ℤ)
  let A2 := B.filter fun p => p.2.1 = (R : ℤ)
  have hfilt : (B.filter fun p => shift3 p (1, 1, 0) ∉ B) = A1 ∪ A2 := by
    ext ⟨x, y, z⟩
    simp only [B, A1, A2, shift3, Finset.mem_filter, Finset.mem_union,
      CasiniBekensteinSecondLawAndHolography.fccBox, Finset.mem_product, Finset.mem_Icc]
    omega
  have hA1 : A1.card = 2 * R ^ 2 + 2 * R + (if R % 2 = 0 then 1 else 0) := by
    let I := Finset.Icc (-(R : ℤ)) (R : ℤ)
    let P := (I ×ˢ I).filter fun yz => (yz.1 + yz.2) % 2 = (R : ℤ) % 2
    have hbij : P.card = A1.card := by
      refine Finset.card_bij (fun yz _ => ((R : ℤ), yz.1, yz.2)) ?_ ?_ ?_
      · rintro ⟨y, z⟩ hyz
        simp only [P, I, A1, B, Finset.mem_filter, Finset.mem_product,
          CasiniBekensteinSecondLawAndHolography.fccBox, Finset.mem_Icc] at hyz ⊢
        refine ⟨⟨⟨⟨by omega, by omega⟩, hyz.1.1, hyz.1.2⟩, by omega⟩, trivial⟩
      · rintro ⟨y1, z1⟩ _ ⟨y2, z2⟩ _ h
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨_, rfl, rfl⟩; rfl
      · rintro ⟨x, y, z⟩ hx
        simp only [A1, B, Finset.mem_filter, Finset.mem_product,
          CasiniBekensteinSecondLawAndHolography.fccBox, Finset.mem_Icc] at hx
        rcases hx with ⟨⟨⟨hx1, hy1, hz1⟩, hpar⟩, rfl⟩
        refine ⟨(y, z), ?_, rfl⟩
        simp only [P, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨hy1, hz1⟩, by omega⟩
    rw [← hbij]
    rcases Int.emod_two_eq_zero_or_one (R : ℤ) with hR | hR
    · have hRN : R % 2 = 0 := by omega
      have hP : P = (I ×ˢ I).filter fun yz => (yz.1 + yz.2) % 2 = 0 := by
        dsimp only [P]; rw [hR]
      rw [hP, card_pair_parity R 0 (Or.inl rfl)]
      simp [hRN]
    · have hRN : R % 2 ≠ 0 := by omega
      have hP : P = (I ×ˢ I).filter fun yz => (yz.1 + yz.2) % 2 = 1 := by
        dsimp only [P]; rw [hR]
      rw [hP, card_pair_parity R 1 (Or.inr rfl)]
      simp [hRN]
  have hA2 : A2.card = A1.card := by
    refine Finset.card_bij (fun p _ => swapXY p) ?_ ?_ ?_
    · intro p hp
      simp only [A2, A1, Finset.mem_filter] at hp ⊢
      exact ⟨(fccBox_symms R).2.2.2.2 p |>.mpr hp.1, hp.2⟩
    · intro a _ b _ hab
      exact swapXY.injective hab
    · intro q hq
      simp only [A1, A2, Finset.mem_filter] at hq ⊢
      refine ⟨swapXY q, ⟨(fccBox_symms R).2.2.2.2 q |>.mpr hq.1, hq.2⟩, swapXY.left_inv q⟩
  have hA12 : (A1 ∩ A2).card = R + (if R % 2 = 0 then 1 else 0) := by
    let I := Finset.Icc (-(R : ℤ)) (R : ℤ)
    let P := I.filter fun z => z % 2 = 0
    have hbij : P.card = (A1 ∩ A2).card := by
      refine Finset.card_bij (fun z _ => ((R : ℤ), (R : ℤ), z)) ?_ ?_ ?_
      · intro z hz
        simp only [P, I, A1, A2, B, Finset.mem_inter, Finset.mem_filter, Finset.mem_product,
          CasiniBekensteinSecondLawAndHolography.fccBox, Finset.mem_Icc] at hz ⊢
        refine ⟨⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, hz.1⟩, by omega⟩,
            trivial⟩,
          ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, hz.1⟩, by omega⟩,
            trivial⟩⟩
      · intro z1 _ z2 _ h
        simp only [Prod.mk.injEq] at h
        exact h.2.2
      · rintro ⟨x, y, z⟩ hxyz
        simp only [A1, A2, B, Finset.mem_inter, Finset.mem_filter, Finset.mem_product,
          CasiniBekensteinSecondLawAndHolography.fccBox, Finset.mem_Icc] at hxyz
        rcases hxyz with ⟨⟨⟨⟨hx, hy, hz⟩, hpar⟩, rfl⟩, ⟨_, rfl⟩⟩
        refine ⟨z, ?_, rfl⟩
        simp only [P, I, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨hz, by omega⟩
    rw [← hbij, card_Icc_parity R 0 (Or.inl rfl)]
    have hiff : (R : ℤ) % 2 = 0 ↔ R % 2 = 0 := by omega
    simp only [hiff]
  have hinc := Finset.card_union_add_card_inter A1 A2
  rw [hfilt]
  omega

private lemma fccBox_cut_all_shifts (R : ℕ) :
    ∀ s ∈ CasiniBekensteinSecondLawAndHolography.fccUnitShifts,
      ((CasiniBekensteinSecondLawAndHolography.fccBox R).filter fun p =>
        shift3 p s ∉ CasiniBekensteinSecondLawAndHolography.fccBox R).card =
        4 * R ^ 2 + 3 * R + (if R % 2 = 0 then 1 else 0) := by
  have hrot : ∀ p s, rotXYZ (shift3 p s) = shift3 (rotXYZ p) (rotXYZ s) := by
    rintro ⟨x, y, z⟩ ⟨a, b, c⟩; rfl
  have hnx : ∀ p s, negX (shift3 p s) = shift3 (negX p) (negX s) := by
    rintro ⟨x, y, z⟩ ⟨a, b, c⟩; simp [negX, shift3]; ring
  have hny : ∀ p s, negY (shift3 p s) = shift3 (negY p) (negY s) := by
    rintro ⟨x, y, z⟩ ⟨a, b, c⟩; simp [negY, shift3]; ring
  have hnz : ∀ p s, negZ (shift3 p s) = shift3 (negZ p) (negZ s) := by
    rintro ⟨x, y, z⟩ ⟨a, b, c⟩; simp [negZ, shift3]; ring
  have hs := fccBox_symms R
  have hc110 := fccBox_cut110_card R
  have hc_m110 : ((CasiniBekensteinSecondLawAndHolography.fccBox R).filter fun p =>
      shift3 p (-1, 1, 0) ∉ CasiniBekensteinSecondLawAndHolography.fccBox R).card =
      4 * R ^ 2 + 3 * R + (if R % 2 = 0 then 1 else 0) := by
    rw [← hc110, fccBox_shift_card_eq R negX hnx hs.2.1 (1, 1, 0)]; rfl
  have hc_1m10 : ((CasiniBekensteinSecondLawAndHolography.fccBox R).filter fun p =>
      shift3 p (1, -1, 0) ∉ CasiniBekensteinSecondLawAndHolography.fccBox R).card =
      4 * R ^ 2 + 3 * R + (if R % 2 = 0 then 1 else 0) := by
    rw [← hc110, fccBox_shift_card_eq R negY hny hs.2.2.1 (1, 1, 0)]; rfl
  have hc_m1m10 : ((CasiniBekensteinSecondLawAndHolography.fccBox R).filter fun p =>
      shift3 p (-1, -1, 0) ∉ CasiniBekensteinSecondLawAndHolography.fccBox R).card =
      4 * R ^ 2 + 3 * R + (if R % 2 = 0 then 1 else 0) := by
    rw [← hc_m110, fccBox_shift_card_eq R negY hny hs.2.2.1 (-1, 1, 0)]; rfl
  have hc_101 : ((CasiniBekensteinSecondLawAndHolography.fccBox R).filter fun p =>
      shift3 p (1, 0, 1) ∉ CasiniBekensteinSecondLawAndHolography.fccBox R).card =
      4 * R ^ 2 + 3 * R + (if R % 2 = 0 then 1 else 0) := by
    rw [← hc110, fccBox_shift_card_eq R rotXYZ hrot hs.1 (1, 1, 0)]; rfl
  have hc_10m1 : ((CasiniBekensteinSecondLawAndHolography.fccBox R).filter fun p =>
      shift3 p (1, 0, -1) ∉ CasiniBekensteinSecondLawAndHolography.fccBox R).card =
      4 * R ^ 2 + 3 * R + (if R % 2 = 0 then 1 else 0) := by
    rw [← hc_101, fccBox_shift_card_eq R negZ hnz hs.2.2.2.1 (1, 0, 1)]; rfl
  have hc_m101 : ((CasiniBekensteinSecondLawAndHolography.fccBox R).filter fun p =>
      shift3 p (-1, 0, 1) ∉ CasiniBekensteinSecondLawAndHolography.fccBox R).card =
      4 * R ^ 2 + 3 * R + (if R % 2 = 0 then 1 else 0) := by
    rw [← hc_101, fccBox_shift_card_eq R negX hnx hs.2.1 (1, 0, 1)]; rfl
  have hc_m10m1 : ((CasiniBekensteinSecondLawAndHolography.fccBox R).filter fun p =>
      shift3 p (-1, 0, -1) ∉ CasiniBekensteinSecondLawAndHolography.fccBox R).card =
      4 * R ^ 2 + 3 * R + (if R % 2 = 0 then 1 else 0) := by
    rw [← hc_m101, fccBox_shift_card_eq R negZ hnz hs.2.2.2.1 (-1, 0, 1)]; rfl
  have hc_011 : ((CasiniBekensteinSecondLawAndHolography.fccBox R).filter fun p =>
      shift3 p (0, 1, 1) ∉ CasiniBekensteinSecondLawAndHolography.fccBox R).card =
      4 * R ^ 2 + 3 * R + (if R % 2 = 0 then 1 else 0) := by
    rw [← hc_101, fccBox_shift_card_eq R rotXYZ hrot hs.1 (1, 0, 1)]; rfl
  have hc_01m1 : ((CasiniBekensteinSecondLawAndHolography.fccBox R).filter fun p =>
      shift3 p (0, 1, -1) ∉ CasiniBekensteinSecondLawAndHolography.fccBox R).card =
      4 * R ^ 2 + 3 * R + (if R % 2 = 0 then 1 else 0) := by
    rw [← hc_011, fccBox_shift_card_eq R negZ hnz hs.2.2.2.1 (0, 1, 1)]; rfl
  have hc_0m11 : ((CasiniBekensteinSecondLawAndHolography.fccBox R).filter fun p =>
      shift3 p (0, -1, 1) ∉ CasiniBekensteinSecondLawAndHolography.fccBox R).card =
      4 * R ^ 2 + 3 * R + (if R % 2 = 0 then 1 else 0) := by
    rw [← hc_011, fccBox_shift_card_eq R negY hny hs.2.2.1 (0, 1, 1)]; rfl
  have hc_0m1m1 : ((CasiniBekensteinSecondLawAndHolography.fccBox R).filter fun p =>
      shift3 p (0, -1, -1) ∉ CasiniBekensteinSecondLawAndHolography.fccBox R).card =
      4 * R ^ 2 + 3 * R + (if R % 2 = 0 then 1 else 0) := by
    rw [← hc_0m11, fccBox_shift_card_eq R negZ hnz hs.2.2.2.1 (0, -1, 1)]; rfl
  intro s hs_mem
  simp only [CasiniBekensteinSecondLawAndHolography.fccUnitShifts, Finset.mem_insert,
    Finset.mem_singleton] at hs_mem
  rcases hs_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hc110
  · exact hc_1m10
  · exact hc_101
  · exact hc_10m1
  · exact hc_011
  · exact hc_01m1
  · exact hc_m1m10
  · exact hc_m110
  · exact hc_m10m1
  · exact hc_m101
  · exact hc_0m1m1
  · exact hc_0m11

/-- **Target 3 (`CRY-480`):** Exact closed-form counting polynomials for `fccBox R` and
`fccBoxCutLinks R`, plus exact continuum surface-to-volume limits `12 * 2^(2/3)` and `2`. -/
theorem FCCBox_And_CutLinks_Exact_Polynomials :
    (∀ R : ℕ,
      (CasiniBekensteinSecondLawAndHolography.fccBox R).card =
        4 * R ^ 3 + 6 * R ^ 2 + 3 * R + (if R % 2 = 0 then 1 else 0)) ∧
    (∀ R : ℕ,
      CasiniBekensteinSecondLawAndHolography.fccBoxCutLinks R =
        48 * R ^ 2 + 36 * R + (if R % 2 = 0 then 12 else 0)) ∧
    Filter.Tendsto
      (fun R : ℕ =>
        (CasiniBekensteinSecondLawAndHolography.fccBoxCutLinks R : ℝ) /
          ((CasiniBekensteinSecondLawAndHolography.fccBox R).card : ℝ) ^ ((2 : ℝ) / 3))
      Filter.atTop (𝓝 (12 * (2 : ℝ) ^ ((2 : ℝ) / 3))) ∧
    Filter.Tendsto
      (fun R : ℕ =>
        (CasiniBekensteinSecondLawAndHolography.fccBoxCutLinks R : ℝ) / (24 * (R : ℝ) ^ 2))
      Filter.atTop (𝓝 2) := by
  have hcuts : ∀ R : ℕ,
      CasiniBekensteinSecondLawAndHolography.fccBoxCutLinks R =
        48 * R ^ 2 + 36 * R + (if R % 2 = 0 then 12 else 0) := by
    intro R
    let S :=
      CasiniBekensteinSecondLawAndHolography.fccUnitShifts.sigma fun s =>
        (CasiniBekensteinSecondLawAndHolography.fccBox R).filter fun p =>
          shift3 p s ∉ CasiniBekensteinSecondLawAndHolography.fccBox R
    have hbij : S.card = CasiniBekensteinSecondLawAndHolography.fccBoxCutLinks R := by
      refine Finset.card_bij (fun sp _ => (sp.2, sp.1)) ?_ ?_ ?_
      · rintro ⟨s, p⟩ hsp
        dsimp only [S] at hsp
        rw [Finset.mem_sigma, Finset.mem_filter] at hsp
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hsp.2.1, hsp.1⟩, hsp.2.2⟩
      · rintro ⟨s1, p1⟩ _ ⟨s2, p2⟩ _ h
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; rfl
      · rintro ⟨p, s⟩ hps
        simp only [Finset.mem_filter, Finset.mem_product] at hps
        refine ⟨⟨s, p⟩, ?_, rfl⟩
        dsimp only [S]
        rw [Finset.mem_sigma, Finset.mem_filter]
        exact ⟨hps.1.2, hps.1.1, hps.2⟩
    have hsum : CasiniBekensteinSecondLawAndHolography.fccBoxCutLinks R =
        ∑ s ∈ CasiniBekensteinSecondLawAndHolography.fccUnitShifts,
          ((CasiniBekensteinSecondLawAndHolography.fccBox R).filter fun p =>
            shift3 p s ∉ CasiniBekensteinSecondLawAndHolography.fccBox R).card := by
      rw [← hbij]
      dsimp only [S]
      exact Finset.card_sigma _ _
    rw [Finset.sum_congr rfl (fccBox_cut_all_shifts R), Finset.sum_const, nsmul_eq_mul] at hsum
    have h12 : CasiniBekensteinSecondLawAndHolography.fccUnitShifts.card = 12 := by decide
    rw [h12] at hsum
    rw [hsum]
    split_ifs <;> ring
  have hinvN : Filter.Tendsto (fun R : ℕ => (1 : ℝ) / (R : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hbox_lim : Filter.Tendsto
      (fun R : ℕ => ((CasiniBekensteinSecondLawAndHolography.fccBox R).card : ℝ) / (R : ℝ) ^ 3)
      Filter.atTop (𝓝 4) := by
    have hlow : Filter.Tendsto (fun R : ℕ => 4 + 6 * ((1 : ℝ) / (R : ℝ)) +
        3 * ((1 : ℝ) / (R : ℝ)) ^ 2) Filter.atTop (𝓝 4) := by
      simpa using (((tendsto_const_nhds (x := (4 : ℝ))).add
        (tendsto_const_nhds.mul hinvN)).add (tendsto_const_nhds.mul (hinvN.pow 2)))
    have hhi : Filter.Tendsto (fun R : ℕ => 4 + 6 * ((1 : ℝ) / (R : ℝ)) +
        3 * ((1 : ℝ) / (R : ℝ)) ^ 2 + ((1 : ℝ) / (R : ℝ)) ^ 3) Filter.atTop (𝓝 4) := by
      simpa using hlow.add (hinvN.pow 3)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhi ?_ ?_ <;>
    · filter_upwards [Filter.eventually_ge_atTop 1] with R hR
      have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
      rw [fccBox_card_exact R]
      push_cast
      split_ifs <;> · field_simp [hR_pos.ne']; linarith [pow_pos hR_pos 0]
  have hcut_lim : Filter.Tendsto
      (fun R : ℕ => (CasiniBekensteinSecondLawAndHolography.fccBoxCutLinks R : ℝ) / (R : ℝ) ^ 2)
      Filter.atTop (𝓝 48) := by
    have hlow : Filter.Tendsto
        (fun R : ℕ => 48 + 36 * ((1 : ℝ) / (R : ℝ))) Filter.atTop (𝓝 48) := by
      simpa using (tendsto_const_nhds (x := (48 : ℝ))).add (tendsto_const_nhds.mul hinvN)
    have hhi : Filter.Tendsto
        (fun R : ℕ => 48 + 36 * ((1 : ℝ) / (R : ℝ)) + 12 * ((1 : ℝ) / (R : ℝ)) ^ 2)
        Filter.atTop (𝓝 48) := by
      simpa using hlow.add (tendsto_const_nhds.mul (hinvN.pow 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhi ?_ ?_ <;>
    · filter_upwards [Filter.eventually_ge_atTop 1] with R hR
      have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
      rw [hcuts R]
      push_cast
      split_ifs <;> · field_simp [hR_pos.ne']; linarith
  have hlim1 : Filter.Tendsto
      (fun R : ℕ =>
        (CasiniBekensteinSecondLawAndHolography.fccBoxCutLinks R : ℝ) /
          ((CasiniBekensteinSecondLawAndHolography.fccBox R).card : ℝ) ^ ((2 : ℝ) / 3))
      Filter.atTop (𝓝 (12 * (2 : ℝ) ^ ((2 : ℝ) / 3))) := by
    have hden_lim : Filter.Tendsto
        (fun R : ℕ =>
          (((CasiniBekensteinSecondLawAndHolography.fccBox R).card : ℝ) / (R : ℝ) ^ 3) ^
            ((2 : ℝ) / 3))
        Filter.atTop (𝓝 ((4 : ℝ) ^ ((2 : ℝ) / 3))) :=
      hbox_lim.rpow_const (Or.inl (by norm_num))
    have hq := hcut_lim.div hden_lim (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) _).ne'
    have hconst : (48 : ℝ) / (4 : ℝ) ^ ((2 : ℝ) / 3) = 12 * (2 : ℝ) ^ ((2 : ℝ) / 3) := by
      have h4_eq : (4 : ℝ) ^ ((2 : ℝ) / 3) = (2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast 2 2,
          ← Real.rpow_mul (by norm_num),
          show ((2 : ℕ) : ℝ) * ((2 : ℝ) / 3) = (1 : ℝ) + (1 / 3 : ℝ) by norm_num,
          Real.rpow_add (by norm_num), Real.rpow_one]
      have h2_eq : (2 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
        rw [← Real.rpow_add (by norm_num), show (2 : ℝ) / 3 + 1 / 3 = 1 by norm_num, Real.rpow_one]
      rw [h4_eq]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
      field_simp [hpos.ne']
      calc (48 : ℝ) = 24 * 2 := by norm_num
        _ = 24 * ((2 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3)) := by rw [h2_eq]
        _ = 2 * (2 : ℝ) ^ ((1 : ℝ) / 3) * 12 * (2 : ℝ) ^ ((2 : ℝ) / 3) := by ring
    rw [hconst] at hq
    refine hq.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with R hR
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
    have hbox_nn : 0 ≤ ((CasiniBekensteinSecondLawAndHolography.fccBox R).card : ℝ) := by positivity
    have hpow_eq : ((CasiniBekensteinSecondLawAndHolography.fccBox R).card : ℝ) ^ ((2 : ℝ) / 3) =
        (((CasiniBekensteinSecondLawAndHolography.fccBox R).card : ℝ) / (R : ℝ) ^ 3) ^
          ((2 : ℝ) / 3) * (R : ℝ) ^ 2 := by
      rw [Real.div_rpow hbox_nn (by positivity),
        show ((R : ℝ) ^ (3 : ℕ)) ^ ((2 : ℝ) / 3) = (R : ℝ) ^ 2 by
          rw [← Real.rpow_natCast (R : ℝ) 3, ← Real.rpow_mul hR_pos.le,
            show ((3 : ℕ) : ℝ) * ((2 : ℝ) / 3) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
      field_simp [hR_pos.ne']
    rw [hpow_eq]
    have hden_ne : ((((CasiniBekensteinSecondLawAndHolography.fccBox R).card : ℝ) / (R : ℝ) ^ 3) ^
        ((2 : ℝ) / 3)) ≠ 0 := by
      have hcard_pos : 0 < (CasiniBekensteinSecondLawAndHolography.fccBox R).card := by
        rw [fccBox_card_exact]; positivity
      have : 0 < ((CasiniBekensteinSecondLawAndHolography.fccBox R).card : ℝ) / (R : ℝ) ^ 3 :=
        div_pos (by exact_mod_cast hcard_pos) (pow_pos hR_pos 3)
      exact (Real.rpow_pos_of_pos this _).ne'
    dsimp only [Pi.div_apply]
    field_simp [hR_pos.ne', hden_ne]
  have hlim2 : Filter.Tendsto
      (fun R : ℕ =>
        (CasiniBekensteinSecondLawAndHolography.fccBoxCutLinks R : ℝ) / (24 * (R : ℝ) ^ 2))
      Filter.atTop (𝓝 2) := by
    have hq := hcut_lim.div_const (24 : ℝ)
    rw [show (48 : ℝ) / 24 = 2 by norm_num] at hq
    refine hq.congr fun R => ?_
    ring
  exact ⟨fccBox_card_exact, hcuts, hlim1, hlim2⟩

/-- Nearest-neighbor Euclidean bond length on the `Z^3` even-parity `FCC` lattice: `sqrt 2`. -/
noncomputable def d_nn_FCC : ℝ := Real.sqrt ((1 : ℝ) ^ 2 + 1 ^ 2 + 0 ^ 2)

/-- Unit-site-volume `FCC` lattice spacing `a_site = v_site^(1/3) = 2^(1/3)`. -/
noncomputable def a_site_FCC : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)

/-- **Target 4 (`CRY-452`):** Derives BOTH `HorizonThermodynamics.c_FCC_nn = 3 * sqrt 2` and
`HorizonThermodynamics.c_FCC_site = 3 * 2^(1/6)` directly from
`DeepPutInReductionsAndE1SpinSelection.c_FCC_Z3_derived` via `d_nn_FCC` and `a_site_FCC`. -/
theorem Horizon_c_FCC_nn_And_site_Derived_From_Z3 :
    d_nn_FCC = Real.sqrt 2 ∧
    a_site_FCC ^ 3 = 2 ∧
    DeepPutInReductionsAndE1SpinSelection.c_FCC_Z3_derived * d_nn_FCC ^ 2 =
      HorizonThermodynamics.c_FCC_nn ∧
    DeepPutInReductionsAndE1SpinSelection.c_FCC_Z3_derived * a_site_FCC ^ 2 =
      HorizonThermodynamics.c_FCC_site := by
  have hc_z3 : DeepPutInReductionsAndE1SpinSelection.c_FCC_Z3_derived = 3 / Real.sqrt 2 :=
    DeepPutInReductionsAndE1SpinSelection.PutInReduction2_HiggsRatio_E10126barMR_And_GRHasDerivAtIntegrals.2.2.2.1.2.2.2.2.2
  have hd : d_nn_FCC = Real.sqrt 2 := by
    unfold d_nn_FCC; norm_num
  have ha3 : a_site_FCC ^ 3 = 2 := by
    unfold a_site_FCC
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul (by norm_num),
      show (1 : ℝ) / 3 * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hcnn : DeepPutInReductionsAndE1SpinSelection.c_FCC_Z3_derived * d_nn_FCC ^ 2 =
      HorizonThermodynamics.c_FCC_nn := by
    rw [hc_z3, hd, hs2]
    unfold HorizonThermodynamics.c_FCC_nn
    field_simp [hs2_pos.ne']
    linarith [hs2]
  have hcsite : DeepPutInReductionsAndE1SpinSelection.c_FCC_Z3_derived * a_site_FCC ^ 2 =
      HorizonThermodynamics.c_FCC_site := by
    rw [hc_z3]
    unfold a_site_FCC HorizonThermodynamics.c_FCC_site
    have hs2_rpow : Real.sqrt 2 = (2 : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow 2
    have ha2 : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = (2 : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 3)) 2, ← Real.rpow_mul (by norm_num)]
      congr 1; norm_num
    rw [hs2_rpow, ha2]
    have hadd : (2 : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ ((1 : ℝ) / 6) = (2 : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1; norm_num
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 2) := by positivity
    field_simp [hpos.ne']
    linarith [hadd]
  exact ⟨hd, ha3, hcnn, hcsite⟩

private def threeElectricU : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j =>
    if i = j then 1
    else if i = 0 ∧ j = 1 then 2
    else if i = 0 ∧ j = 2 then -2
    else if i = 1 ∧ j = 2 then -2
    else 0

private def threeElectricL : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j =>
    if i = j then (if i = 0 then 1 else if i = 1 then -3 else if i = 2 then 9 else 3)
    else if i = 1 ∧ j = 0 then -2
    else if i = 2 ∧ j = 0 then -2
    else if i = 2 ∧ j = 1 then -6
    else if 3 ≤ i.val ∧ j = 0 then 1
    else if 3 ≤ i.val ∧ j = 1 then 3
    else if 3 ≤ i.val ∧ j = 2 then -3
    else 0

private def dewittGZ10 : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - 1

private def matEqBool {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j => A i j == B i j

private lemma matEqBool_iff {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) :
    matEqBool A B = true ↔ A = B := by
  constructor
  · intro h
    ext i j
    simp only [matEqBool, List.all_eq_true, beq_iff_eq] at h
    exact h i (List.mem_finRange i) j (List.mem_finRange j)
  · rintro rfl
    simp only [matEqBool, List.all_eq_true, beq_iff_eq, implies_true]

private def threeElectricBool : Bool :=
  matEqBool (E10KasnerBilliard.threeElectricMat * E10KasnerBilliard.threeElectricMat) ((9 : ℤ) • 1) &&
  (E10KasnerBilliard.threeElectricMat.trace == 24) &&
  matEqBool (E10KasnerBilliard.threeElectricMatᵀ * dewittGZ10 * E10KasnerBilliard.threeElectricMat)
    ((9 : ℤ) • dewittGZ10) &&
  matEqBool (E10KasnerBilliard.threeElectricMat * threeElectricU) threeElectricL &&
  ((List.finRange 10).all fun i => (List.finRange 10).all fun j =>
    !(decide (j.val < i.val)) || (threeElectricU i j == 0)) &&
  ((List.finRange 10).all fun i => threeElectricU i i == 1) &&
  ((List.finRange 10).all fun i => (List.finRange 10).all fun j =>
    !(decide (i.val < j.val)) || (threeElectricL i j == 0))

private lemma threeElectricBool_chk : threeElectricBool = true := by decide +kernel

private lemma threeElectric_checks :
    E10KasnerBilliard.threeElectricMat * E10KasnerBilliard.threeElectricMat = (9 : ℤ) • 1 ∧
    E10KasnerBilliard.threeElectricMat.trace = 24 ∧
    E10KasnerBilliard.threeElectricMatᵀ * dewittGZ10 * E10KasnerBilliard.threeElectricMat =
      (9 : ℤ) • dewittGZ10 ∧
    E10KasnerBilliard.threeElectricMat * threeElectricU = threeElectricL ∧
    (∀ i j : Fin 10, j < i → threeElectricU i j = 0) ∧
    (∀ i : Fin 10, threeElectricU i i = 1) ∧
    (∀ i j : Fin 10, i < j → threeElectricL i j = 0) := by
  have h := threeElectricBool_chk
  simp only [threeElectricBool, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  refine ⟨(matEqBool_iff _ _).mp h1, beq_iff_eq.mp h2, (matEqBool_iff _ _).mp h3,
    (matEqBool_iff _ _).mp h4, ?_, ?_, ?_⟩
  · intro i j hji
    have hp := List.all_eq_true.mp (List.all_eq_true.mp h5 i (List.mem_finRange i)) j
      (List.mem_finRange j)
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hp
    exact hp.resolve_left (not_not.mpr hji)
  · intro i
    have hp := List.all_eq_true.mp h6 i (List.mem_finRange i)
    exact beq_iff_eq.mp hp
  · intro i j hij
    have hp := List.all_eq_true.mp (List.all_eq_true.mp h7 i (List.mem_finRange i)) j
      (List.mem_finRange j)
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hp
    exact hp.resolve_left (not_not.mpr hij)

/-- **Target 8 (`CRY-455`):** Derives `electricReflectVec` and `threeElectricMat` directly as the
DeWitt metric-dual Householder reflection along the covector `alphaEl 10` (with metric dual
`uEl = dewittGInv 10 *ᵥ alphaEl 10` satisfying `dewittG 10 *ᵥ uEl = alphaEl 10`), plus
`threeElectricMat^2 = 9*I`, `tr = 24`, `det = -3^10`, `dewittG 10`-orthogonality, and universal
`swapMatZ a b` involution, determinant, and `dewittG 10`-orthogonality. -/
theorem E10_ElectricWall_Householder_And_DeWitt_Orthogonality :
    (∀ v : Fin 10 → ℝ,
      let aR : Fin 10 → ℝ := fun i => (E10KasnerBilliard.alphaEl 10 i : ℝ)
      let gR : Matrix (Fin 10) (Fin 10) ℝ := (E10KasnerBilliard.dewittG 10).map (algebraMap ℚ ℝ)
      let gInvR : Matrix (Fin 10) (Fin 10) ℝ := (E10KasnerBilliard.dewittGInv 10).map (algebraMap ℚ ℝ)
      let uEl : Fin 10 → ℝ := gInvR *ᵥ aR
      gR *ᵥ uEl = aR ∧
      uEl ⬝ᵥ (gR *ᵥ uEl) = 2 ∧
      E10KasnerBilliard.electricReflectVec v =
        v - (2 * (v ⬝ᵥ (gR *ᵥ uEl)) / (uEl ⬝ᵥ (gR *ᵥ uEl))) • uEl) ∧
    (∀ v : Fin 10 → ℝ,
      (E10KasnerBilliard.threeElectricMat.map (algebraMap ℤ ℝ)) *ᵥ v =
        (3 : ℝ) • E10KasnerBilliard.electricReflectVec v) ∧
    (E10KasnerBilliard.threeElectricMat * E10KasnerBilliard.threeElectricMat = (9 : ℤ) • 1 ∧
     E10KasnerBilliard.threeElectricMat.trace = 24 ∧
     E10KasnerBilliard.threeElectricMat.det = -(3 : ℤ) ^ 10 ∧
     (E10KasnerBilliard.threeElectricMat.map (algebraMap ℤ ℚ))ᵀ * E10KasnerBilliard.dewittG 10 *
         (E10KasnerBilliard.threeElectricMat.map (algebraMap ℤ ℚ)) =
       (9 : ℚ) • E10KasnerBilliard.dewittG 10) ∧
    (∀ a b : Fin 10,
      E10KasnerBilliard.swapMatZ a b * E10KasnerBilliard.swapMatZ a b = 1 ∧
      (E10KasnerBilliard.swapMatZ a b).det = (if a = b then 1 else -1) ∧
      ((E10KasnerBilliard.swapMatZ a b).map (algebraMap ℤ ℚ))ᵀ * E10KasnerBilliard.dewittG 10 *
          ((E10KasnerBilliard.swapMatZ a b).map (algebraMap ℤ ℚ)) =
        E10KasnerBilliard.dewittG 10) := by
  have hhouse : ∀ v : Fin 10 → ℝ,
      let aR : Fin 10 → ℝ := fun i => (E10KasnerBilliard.alphaEl 10 i : ℝ)
      let gR : Matrix (Fin 10) (Fin 10) ℝ := (E10KasnerBilliard.dewittG 10).map (algebraMap ℚ ℝ)
      let gInvR : Matrix (Fin 10) (Fin 10) ℝ := (E10KasnerBilliard.dewittGInv 10).map (algebraMap ℚ ℝ)
      let uEl : Fin 10 → ℝ := gInvR *ᵥ aR
      gR *ᵥ uEl = aR ∧
      uEl ⬝ᵥ (gR *ᵥ uEl) = 2 ∧
      E10KasnerBilliard.electricReflectVec v =
        v - (2 * (v ⬝ᵥ (gR *ᵥ uEl)) / (uEl ⬝ᵥ (gR *ᵥ uEl))) • uEl := by
    intro v aR gR gInvR uEl
    have hmul : E10KasnerBilliard.dewittG 10 * E10KasnerBilliard.dewittGInv 10 = 1 :=
      E10KasnerBilliard.dewittG_mul_dewittGInv (d := 10) (by omega)
    have hmulR : gR * gInvR = 1 := by
      have h1 := congrArg (Matrix.map · (algebraMap ℚ ℝ)) hmul
      simpa [gR, gInvR, ← Matrix.map_mul] using h1
    have hgu : gR *ᵥ uEl = aR := by
      dsimp only [uEl]
      rw [Matrix.mulVec_mulVec, hmulR, Matrix.one_mulVec]
    have hnormQ : E10KasnerBilliard.alphaEl 10 ⬝ᵥ
        (E10KasnerBilliard.dewittGInv 10 *ᵥ E10KasnerBilliard.alphaEl 10) = 2 := by
      rw [E10KasnerBilliard.alphaEl_norm_sq (d := 10) (by omega)]
      norm_num
    have hnormR : aR ⬝ᵥ uEl = 2 := by
      have h1 := congrArg (algebraMap ℚ ℝ) hnormQ
      simpa [aR, uEl, gInvR, dotProduct, Matrix.mulVec, map_sum, map_mul] using h1
    have hnorm2 : uEl ⬝ᵥ (gR *ᵥ uEl) = 2 := by
      rw [hgu, dotProduct_comm, hnormR]
    have huQ : E10KasnerBilliard.dewittGInv 10 *ᵥ E10KasnerBilliard.alphaEl 10 =
        fun i : Fin 10 => if i.val < 3 then (2 / 3 : ℚ) else (-1 / 3 : ℚ) := by
      ext i
      simp [Matrix.mulVec, dotProduct, E10KasnerBilliard.dewittGInv,
        E10KasnerBilliard.alphaEl, Fin.sum_univ_succ]
      fin_cases i <;> norm_num
    have huEl_val : ∀ i : Fin 10, uEl i = if i.val < 3 then (2 / 3 : ℝ) else (-1 / 3 : ℝ) := by
      intro i
      have hi := congrArg (algebraMap ℚ ℝ) (congrFun huQ i)
      have hlhs : algebraMap ℚ ℝ ((E10KasnerBilliard.dewittGInv 10 *ᵥ
          E10KasnerBilliard.alphaEl 10) i) = uEl i := by
        simp [uEl, gInvR, aR, Matrix.mulVec, dotProduct, map_sum, map_mul]
      rw [hlhs] at hi
      rw [hi]
      split_ifs <;> simp
    have hdot : v ⬝ᵥ aR = v 0 + v 1 + v 2 := by
      simp [dotProduct, aR, E10KasnerBilliard.alphaEl, Fin.sum_univ_succ]
      ring
    refine ⟨hgu, hnorm2, ?_⟩
    rw [hnorm2, hgu, hdot]
    ext i
    simp only [E10KasnerBilliard.electricReflectVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      huEl_val i]
    split_ifs <;> ring
  have hmv : ∀ v : Fin 10 → ℝ,
      (E10KasnerBilliard.threeElectricMat.map (algebraMap ℤ ℝ)) *ᵥ v =
        (3 : ℝ) • E10KasnerBilliard.electricReflectVec v := by
    intro v
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, E10KasnerBilliard.threeElectricMat,
      Matrix.of_apply, Pi.smul_apply, smul_eq_mul, E10KasnerBilliard.electricReflectVec,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    fin_cases i <;> norm_num <;> ring
  have hdet : E10KasnerBilliard.threeElectricMat.det = -(3 : ℤ) ^ 10 := by
    rcases threeElectric_checks with ⟨_, _, _, hEU, hU_tri, hU_diag, hL_tri⟩
    have hU_is : threeElectricU.IsUpperTriangular := fun i j hij => hU_tri i j hij
    have hL_is : threeElectricL.IsLowerTriangular := fun i j hij => hL_tri i j hij
    have hU_det : threeElectricU.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hU_is]
      simp [hU_diag]
    have hL_det : threeElectricL.det = -(3 : ℤ) ^ 10 := by
      rw [Matrix.det_of_isLowerTriangular threeElectricL hL_is]
      simp [Fin.prod_univ_succ, threeElectricL]
    have h := congrArg Matrix.det hEU
    rw [Matrix.det_mul, hU_det, mul_one] at h
    exact h.trans hL_det
  have hswap : ∀ a b : Fin 10,
      E10KasnerBilliard.swapMatZ a b * E10KasnerBilliard.swapMatZ a b = 1 ∧
      (E10KasnerBilliard.swapMatZ a b).det = (if a = b then 1 else -1) ∧
      ((E10KasnerBilliard.swapMatZ a b).map (algebraMap ℤ ℚ))ᵀ * E10KasnerBilliard.dewittG 10 *
          ((E10KasnerBilliard.swapMatZ a b).map (algebraMap ℤ ℚ)) =
        E10KasnerBilliard.dewittG 10 := by
    intro a b
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      simp only [Matrix.mul_apply, E10KasnerBilliard.swapMatZ, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (Equiv.swap a b i)
        (fun k _ hki => by simp [hki])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, one_mul, Equiv.swap_apply_self]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · have hsub : E10KasnerBilliard.swapMatZ a b =
          (1 : Matrix (Fin 10) (Fin 10) ℤ).submatrix (Equiv.swap a b) id := by
        ext i j
        simp only [E10KasnerBilliard.swapMatZ, Matrix.of_apply, Matrix.submatrix_apply, id_eq,
          Matrix.one_apply, eq_comm]
      rw [hsub, Matrix.det_permute, Matrix.det_one, mul_one, Equiv.Perm.sign_swap']
      split_ifs <;> simp
    · ext i j
      let S := (E10KasnerBilliard.swapMatZ a b).map (algebraMap ℤ ℚ)
      have hS : ∀ r c : Fin 10, S r c = if r = Equiv.swap a b c then (1 : ℚ) else 0 := by
        intro r c
        have hiff : c = Equiv.swap a b r ↔ r = Equiv.swap a b c :=
          ⟨fun h => by rw [h, Equiv.swap_apply_self], fun h => by rw [h, Equiv.swap_apply_self]⟩
        simp only [S, Matrix.map_apply, E10KasnerBilliard.swapMatZ, Matrix.of_apply, hiff]
        split_ifs <;> simp
      have hSG : ∀ k j : Fin 10, (E10KasnerBilliard.dewittG 10 * S) k j =
          E10KasnerBilliard.dewittG 10 k (Equiv.swap a b j) := by
        intro k j
        simp only [Matrix.mul_apply, hS]
        rw [Finset.sum_eq_single (Equiv.swap a b j)
          (fun c _ hcj => by simp only [hcj, ↓reduceIte, mul_zero])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp
      calc (Sᵀ * E10KasnerBilliard.dewittG 10 * S) i j
          = (Sᵀ * (E10KasnerBilliard.dewittG 10 * S)) i j := by rw [Matrix.mul_assoc]
        _ = ∑ k : Fin 10, S k i * (E10KasnerBilliard.dewittG 10 * S) k j := rfl
        _ = ∑ k : Fin 10, (if k = Equiv.swap a b i then (1 : ℚ) else 0) *
              E10KasnerBilliard.dewittG 10 k (Equiv.swap a b j) := by
            refine Finset.sum_congr rfl fun k _ => by rw [hS k i, hSG k j]
        _ = E10KasnerBilliard.dewittG 10 (Equiv.swap a b i) (Equiv.swap a b j) := by
            rw [Finset.sum_eq_single (Equiv.swap a b i)
              (fun k _ hki => by simp only [hki, ↓reduceIte, zero_mul])
              (fun h => absurd (Finset.mem_univ _) h)]
            simp
        _ = E10KasnerBilliard.dewittG 10 i j := by
            simp [E10KasnerBilliard.dewittG, (Equiv.swap a b).injective.eq_iff]
  have hE_orth : (E10KasnerBilliard.threeElectricMat.map (algebraMap ℤ ℚ))ᵀ *
      E10KasnerBilliard.dewittG 10 *
      (E10KasnerBilliard.threeElectricMat.map (algebraMap ℤ ℚ)) =
      (9 : ℚ) • E10KasnerBilliard.dewittG 10 := by
    have hG : E10KasnerBilliard.dewittG 10 = dewittGZ10.map (algebraMap ℤ ℚ) := by
      ext i j; simp [E10KasnerBilliard.dewittG, dewittGZ10]
    have hZ := threeElectric_checks.2.2.1
    have htr : ∀ M : Matrix (Fin 10) (Fin 10) ℤ,
        (Mᵀ).map (algebraMap ℤ ℚ) = (M.map (algebraMap ℤ ℚ))ᵀ := fun M => by ext i j; rfl
    have hmap := congrArg (Matrix.map · (algebraMap ℤ ℚ)) hZ
    rw [hG]
    calc (E10KasnerBilliard.threeElectricMat.map (algebraMap ℤ ℚ))ᵀ *
          (dewittGZ10.map (algebraMap ℤ ℚ)) *
          (E10KasnerBilliard.threeElectricMat.map (algebraMap ℤ ℚ))
        = (E10KasnerBilliard.threeElectricMatᵀ * dewittGZ10 *
            E10KasnerBilliard.threeElectricMat).map (algebraMap ℤ ℚ) := by
          rw [← htr, ← Matrix.map_mul, ← Matrix.map_mul]
      _ = ((9 : ℤ) • dewittGZ10).map (algebraMap ℤ ℚ) := hmap
      _ = (9 : ℚ) • (dewittGZ10.map (algebraMap ℤ ℚ)) := by
          ext i j
          rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply]
          simp [smul_eq_mul]
  exact ⟨hhouse, hmv, ⟨threeElectric_checks.1, threeElectric_checks.2.1, hdet, hE_orth⟩, hswap⟩


/-! ## Section 3: Spectral Polynomials, Lie Algebras, Casimirs, and Jarlskog Factorization (`CRY-463`, `CRY-459`, `CRY-472`, `CRY-458`, `CRY-508`, plus Copy1 Casimirs) -/

/-- Exact degree-`8` integer cyclotomic polynomial `Phi_30(X) = X^8 + X^7 - X^5 - X^4 - X^3 + X + 1`. -/
noncomputable def phi30Int : Polynomial ℤ :=
  Polynomial.X ^ 8 + Polynomial.X ^ 7 - Polynomial.X ^ 5 - Polynomial.X ^ 4 -
    Polynomial.X ^ 3 + Polynomial.X + 1

private def K_Mt : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, -1, 0, 0, -1, 0, -1, -1;
     0, 0, -1, 0, -1, -1, -1, -1;
     0, -1, 0, -1, -1, -1, -2, -1;
     0, -1, -1, -1, -2, -2, -2, -2;
     0, -1, -1, -1, -2, -1, -2, -2;
     0, -1, -1, -1, -1, -1, -2, -1;
     0, -1, -1, 0, -1, -1, -1, -1;
     0, -1, 0, 0, -1, 0, -1, 0]

private def K_Mt_inv : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, -1, 1, -1, 1, -1, 0;
     0, 1, 0, 0, 0, 0, -1, 0;
     0, 0, 1, 0, 0, -1, 0, 0;
     0, 1, 1, -1, 0, -1, 1, 0;
     0, 0, 1, -1, 0, 0, 1, -1;
     0, 0, 0, -1, 1, 0, 0, 0;
     0, -1, -1, 1, 0, 0, 0, 0;
     0, 0, -1, 1, -1, 1, -1, 1]

private lemma mt_krylov_checks :
    Turn.Mt ^ 8 + Turn.Mt ^ 7 - Turn.Mt ^ 5 - Turn.Mt ^ 4 - Turn.Mt ^ 3 + Turn.Mt + 1 = 0 ∧
    K_Mt_inv * K_Mt = 1 ∧
    (∀ j : Fin 8, (Turn.Mt ^ j.val) *ᵥ (![1, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) =
      fun i => K_Mt i j) ∧
    ((Finset.Ico 1 30).filter fun m => Nat.Coprime m 30).image (fun m : ℕ => (m : ℤ)) =
      E8DiscreteGleasonBornRule.coxeterExponents8 := by
  decide +kernel

private lemma q30Q_deg_lt :
    let q30Z : Polynomial ℤ :=
      Polynomial.X ^ 7 - Polynomial.X ^ 5 - Polynomial.X ^ 4 - Polynomial.X ^ 3 + Polynomial.X + 1
    (q30Z.map (Int.castRingHom ℚ)).degree < (8 : ℕ) := by
  intro q30Z
  dsimp only [q30Z]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_one,
    Polynomial.map_X]
  have d7 : (Polynomial.X ^ 7 : Polynomial ℚ).degree ≤ (7 : ℕ) := Polynomial.degree_X_pow_le 7
  have d5 : (Polynomial.X ^ 5 : Polynomial ℚ).degree ≤ (7 : ℕ) :=
    le_trans (Polynomial.degree_X_pow_le 5) (WithBot.coe_le_coe.mpr (by omega))
  have d4 : (Polynomial.X ^ 4 : Polynomial ℚ).degree ≤ (7 : ℕ) :=
    le_trans (Polynomial.degree_X_pow_le 4) (WithBot.coe_le_coe.mpr (by omega))
  have d3 : (Polynomial.X ^ 3 : Polynomial ℚ).degree ≤ (7 : ℕ) :=
    le_trans (Polynomial.degree_X_pow_le 3) (WithBot.coe_le_coe.mpr (by omega))
  have d1 : (Polynomial.X : Polynomial ℚ).degree ≤ (7 : ℕ) :=
    le_trans Polynomial.degree_X_le (WithBot.coe_le_coe.mpr (by omega))
  have d0 : (1 : Polynomial ℚ).degree ≤ (7 : ℕ) :=
    le_trans Polynomial.degree_one_le (WithBot.coe_le_coe.mpr (by omega))
  have hle : (Polynomial.X ^ 7 - Polynomial.X ^ 5 - Polynomial.X ^ 4 - Polynomial.X ^ 3 +
      Polynomial.X + (1 : Polynomial ℚ)).degree ≤ ((7 : ℕ) : WithBot ℕ) :=
    le_trans (Polynomial.degree_add_le _ _) <| max_le
      (le_trans (Polynomial.degree_add_le _ _) <| max_le
        (le_trans (Polynomial.degree_sub_le _ _) <| max_le
          (le_trans (Polynomial.degree_sub_le _ _) <| max_le
            (le_trans (Polynomial.degree_sub_le _ _) (max_le d7 d5)) d4) d3) d1) d0
  exact lt_of_le_of_lt hle (WithBot.coe_lt_coe.mpr (by omega))

/-- **Target 1A (`CRY-463`):** Derives `E8DiscreteGleasonBornRule.coxeterExponents8` directly as
the exact primitive 30th-root spectrum of `Turn.Mt` via `Matrix.charpoly Turn.Mt = phi30Int`. -/
theorem E8_CoxeterExponents_From_TurnMt :
    Matrix.charpoly Turn.Mt = phi30Int ∧
    Polynomial.aeval Turn.Mt phi30Int = 0 ∧
    Turn.Mt ^ 30 = 1 ∧
    ((Finset.Ico 1 30).filter fun m => Nat.Coprime m 30).image (fun m : ℕ => (m : ℤ)) =
      E8DiscreteGleasonBornRule.coxeterExponents8 ∧
    ((phi30Int.map (algebraMap ℤ ℂ)) =
      ∏ m ∈ E8DiscreteGleasonBornRule.coxeterExponents8,
        (Polynomial.X - Polynomial.C (Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) / 30))))) ∧
    (∀ m ∈ E8DiscreteGleasonBornRule.coxeterExponents8,
      (Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) / 30))) ^ 8 +
      (Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) / 30))) ^ 7 -
      (Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) / 30))) ^ 5 -
      (Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) / 30))) ^ 4 -
      (Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) / 30))) ^ 3 +
      Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) / 30)) + 1 = 0) := by
  have haevZ : Polynomial.aeval Turn.Mt phi30Int = 0 := by
    unfold phi30Int
    simp only [map_add, map_sub, map_pow, map_one, Polynomial.aeval_X]
    exact mt_krylov_checks.1
  have hchar : Matrix.charpoly Turn.Mt = phi30Int := by
    let f : ℤ →+* ℚ := Int.castRingHom ℚ
    let MtQ : Matrix (Fin 8) (Fin 8) ℚ := Turn.Mt.map f
    let pQ : Polynomial ℚ := phi30Int.map f
    have hmap_mul : ∀ A B : Matrix (Fin 8) (Fin 8) ℤ, (A * B).map f = A.map f * B.map f :=
      fun A B => by ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
    have hmap_add : ∀ A B : Matrix (Fin 8) (Fin 8) ℤ, (A + B).map f = A.map f + B.map f :=
      fun A B => by ext i j; simp
    have hmap_sub : ∀ A B : Matrix (Fin 8) (Fin 8) ℤ, (A - B).map f = A.map f - B.map f :=
      fun A B => by ext i j; simp
    have hmap_one : (1 : Matrix (Fin 8) (Fin 8) ℤ).map f = 1 := by
      ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
    have hmap_mv : ∀ (A : Matrix (Fin 8) (Fin 8) ℤ) (v : Fin 8 → ℤ),
        (fun i => f ((A *ᵥ v) i)) = A.map f *ᵥ (fun j => f (v j)) := fun A v => by
      ext i; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
    have hpow : ∀ k : ℕ, MtQ ^ k = (Turn.Mt ^ k).map f := fun k => by
      induction k with
      | zero => simp [MtQ, hmap_one]
      | succ k ih => rw [pow_succ, pow_succ, ih, ← hmap_mul]
    let q30Z : Polynomial ℤ :=
      Polynomial.X ^ 7 - Polynomial.X ^ 5 - Polynomial.X ^ 4 - Polynomial.X ^ 3 + Polynomial.X + 1
    have hp_eq : pQ = Polynomial.X ^ 8 + q30Z.map f := by
      simp [pQ, phi30Int, q30Z, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X]
      ring
    have hq30_deg : (q30Z.map f).degree < (8 : ℕ) := q30Q_deg_lt
    have hp_monic : pQ.Monic := by rw [hp_eq]; exact Polynomial.monic_X_pow_add hq30_deg
    have hp_deg : pQ.degree = (8 : ℕ) := by
      have hlt : (q30Z.map f).degree < (Polynomial.X ^ 8 : Polynomial ℚ).degree := by
        simpa [Polynomial.degree_X_pow] using hq30_deg
      rw [hp_eq, Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
    have haevQ : Polynomial.aeval MtQ pQ = 0 := by
      have h0 : (Polynomial.aeval Turn.Mt phi30Int).map f = (0 : Matrix (Fin 8) (Fin 8) ℤ).map f :=
        congrArg (Matrix.map · f) haevZ
      have hz : (0 : Matrix (Fin 8) (Fin 8) ℤ).map f = 0 := by ext i j; simp
      rw [hz] at h0
      simp only [phi30Int, map_add, map_sub, map_pow, map_one, Polynomial.aeval_X] at h0
      simp only [pQ, phi30Int, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_one, Polynomial.map_X, map_add, map_sub, map_pow, map_one,
        Polynomial.aeval_X]
      change (MtQ ^ 8 + MtQ ^ 7 - MtQ ^ 5 - MtQ ^ 4 - MtQ ^ 3 + MtQ + 1) = 0
      rw [hpow 8, hpow 7, hpow 5, hpow 4, hpow 3, show MtQ = Turn.Mt.map f from rfl, ← hmap_one]
      simp only [← hmap_add, ← hmap_sub]
      exact h0
    have hmin_gt : ∀ q : Polynomial ℚ, q.degree < pQ.degree → q = 0 ∨ Polynomial.aeval MtQ q ≠ 0 := by
      intro q hdeg
      by_cases hq0 : q = 0
      · exact Or.inl hq0
      · right
        intro haev
        have hndeg : q.natDegree < 8 := by
          rw [hp_deg] at hdeg
          exact (Polynomial.natDegree_lt_iff_degree_lt hq0).mpr hdeg
        have hsum_fin : q = ∑ j : Fin 8, Polynomial.C (q.coeff j.val) * Polynomial.X ^ j.val := by
          rw [Fin.sum_univ_eq_sum_range (fun j => Polynomial.C (q.coeff j) * Polynomial.X ^ j) 8]
          exact Polynomial.as_sum_range_C_mul_X_pow' q hndeg
        let e0 : Fin 8 → ℤ := ![1, 0, 0, 0, 0, 0, 0, 0]
        let e0Q : Fin 8 → ℚ := fun i => f (e0 i)
        have hmv : (Polynomial.aeval MtQ q) *ᵥ e0Q = 0 := by rw [haev, Matrix.zero_mulVec]
        rw [hsum_fin, map_sum] at hmv
        simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.sum_mulVec,
          Matrix.smul_mulVec] at hmv
        have hk_Q : ∀ j : Fin 8, (MtQ ^ j.val) *ᵥ e0Q = fun i => (K_Mt.map f) i j := fun j => by
          rw [hpow j.val]
          change (Turn.Mt ^ j.val).map f *ᵥ (fun k => f (e0 k)) = _
          rw [← hmap_mv]
          ext i
          simp [mt_krylov_checks.2.2.1 j, e0]
        simp_rw [hk_Q] at hmv
        have hK_mv : (K_Mt.map f) *ᵥ (fun j : Fin 8 => q.coeff j.val) = 0 := by
          ext i
          simpa [Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
            congrFun hmv i
        have hc0 : (fun j : Fin 8 => q.coeff j.val) = 0 := by
          calc (fun j : Fin 8 => q.coeff j.val)
              = (1 : Matrix (Fin 8) (Fin 8) ℚ) *ᵥ (fun j : Fin 8 => q.coeff j.val) := by
                  rw [Matrix.one_mulVec]
            _ = ((K_Mt_inv.map f) * (K_Mt.map f)) *ᵥ (fun j : Fin 8 => q.coeff j.val) := by
                  rw [← hmap_mul, mt_krylov_checks.2.1, hmap_one]
            _ = (K_Mt_inv.map f) *ᵥ ((K_Mt.map f) *ᵥ (fun j : Fin 8 => q.coeff j.val)) := by
                  rw [Matrix.mulVec_mulVec]
            _ = 0 := by rw [hK_mv, Matrix.mulVec_zero]
        have hq_zero : q = 0 := by
          rw [hsum_fin]
          exact Finset.sum_eq_zero fun j _ => by simp [congrFun hc0 j]
        exact hq0 hq_zero
    have hp_min : pQ = minpoly ℚ MtQ := minpoly.unique' ℚ MtQ hp_monic haevQ hmin_gt
    have hc_min : MtQ.charpoly = minpoly ℚ MtQ := by
      refine minpoly.unique' ℚ MtQ MtQ.charpoly_monic (Matrix.aeval_self_charpoly MtQ) ?_
      intro q hdeg
      have hcd : MtQ.charpoly.degree = (8 : ℕ) := by simp [Matrix.charpoly_degree_eq_dim]
      rw [hcd, ← hp_deg] at hdeg
      exact hmin_gt q hdeg
    have hcharQ : MtQ.charpoly = pQ := hc_min.trans hp_min.symm
    rw [show MtQ = Turn.Mt.map f from rfl, Matrix.charpoly_map] at hcharQ
    exact Polynomial.map_injective f Int.cast_injective hcharQ
  let z : ℤ → ℂ := fun m => Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) / 30))
  have hz_pow : ∀ (m : ℤ) (k : ℕ), z m ^ k = z (m * (k : ℤ)) := by
    intro m k
    dsimp only [z]
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hz_ne1 : ∀ k : ℤ, 1 ≤ k → k ≤ 29 → z k ≠ 1 := by
    intro k hk1 hk2 h1
    dsimp only [z] at h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨n, hn⟩
    have hmul : (2 * Real.pi * Complex.I) * ((k : ℂ) / 30 - (n : ℂ)) = 0 := by
      linear_combination hn
    have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hkn : ((k : ℝ) : ℂ) / 30 = (n : ℂ) := by
      have h0 := (mul_eq_zero.mp hmul).resolve_left hne
      linear_combination h0
    have hknR : (k : ℝ) / 30 = (n : ℝ) := Complex.ofReal_inj.mp (by
      calc (((k : ℝ) / 30 : ℝ) : ℂ) = (k : ℂ) / 30 := by push_cast; rfl
        _ = (n : ℂ) := hkn
        _ = ((n : ℝ) : ℂ) := by push_cast; rfl)
    have hknZ : k = 30 * n := by exact_mod_cast (by linarith : (k : ℝ) = 30 * (n : ℝ))
    omega
  have hz_period : ∀ k1 k2 : ℤ, k1 % 30 = k2 % 30 → z k1 = z k2 := by
    intro k1 k2 hmod
    have hd : ∃ q : ℤ, k1 - k2 = 30 * q := ⟨(k1 - k2) / 30, by omega⟩
    rcases hd with ⟨q, hq⟩
    dsimp only [z]
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨q, ?_⟩
    have hk12 : (k1 : ℂ) = (k2 : ℂ) + 30 * (q : ℂ) := by exact_mod_cast (by omega : k1 = k2 + 30 * q)
    push_cast
    rw [hk12]
    ring
  have hz_odd15 : ∀ m : ℤ, m % 2 = 1 → z m ^ 15 = -1 := by
    intro m hm
    rw [hz_pow]
    simp only [Nat.cast_ofNat]
    rw [hz_period (m * 15) 15 (by omega)]
    dsimp only [z]
    push_cast
    rw [show (2 * Real.pi * Complex.I * ((15 : ℂ) / 30)) = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]
  have hpolyZ : (Polynomial.X ^ 15 + 1) * (Polynomial.X + 1) =
      (Polynomial.X ^ 3 + 1) * (Polynomial.X ^ 5 + 1) * phi30Int := by
    unfold phi30Int; ring
  have hpolyC := congrArg (Polynomial.map (algebraMap ℤ ℂ)) hpolyZ
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_one,
    Polynomial.map_X] at hpolyC
  have hroots : ∀ m ∈ E8DiscreteGleasonBornRule.coxeterExponents8,
      (phi30Int.map (algebraMap ℤ ℂ)).IsRoot (z m) := by
    intro m hm
    have hm_props : m % 2 = 1 ∧ 1 ≤ (6 * m) % 30 ∧ (6 * m) % 30 ≤ 29 ∧
        1 ≤ (10 * m) % 30 ∧ (10 * m) % 30 ≤ 29 := by
      revert m hm
      decide
    rcases hm_props with ⟨hodd, h6a, h6b, h10a, h10b⟩
    have h15 : z m ^ 15 + 1 = 0 := by rw [hz_odd15 m hodd]; ring
    have h3 : z m ^ 3 + 1 ≠ 0 := by
      intro h0
      have h6 : z m ^ 6 = 1 := by
        calc z m ^ 6 = (z m ^ 3) ^ 2 := by ring
          _ = (-1) ^ 2 := by rw [eq_neg_of_add_eq_zero_left h0]
          _ = 1 := by norm_num
      rw [hz_pow] at h6
      simp only [Nat.cast_ofNat] at h6
      rw [hz_period (m * 6) ((6 * m) % 30) (by omega)] at h6
      exact hz_ne1 ((6 * m) % 30) h6a h6b h6
    have h5 : z m ^ 5 + 1 ≠ 0 := by
      intro h0
      have h10 : z m ^ 10 = 1 := by
        calc z m ^ 10 = (z m ^ 5) ^ 2 := by ring
          _ = (-1) ^ 2 := by rw [eq_neg_of_add_eq_zero_left h0]
          _ = 1 := by norm_num
      rw [hz_pow] at h10
      simp only [Nat.cast_ofNat] at h10
      rw [hz_period (m * 10) ((10 * m) % 30) (by omega)] at h10
      exact hz_ne1 ((10 * m) % 30) h10a h10b h10
    have hev := congrArg (Polynomial.eval (z m)) hpolyC
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, h15, zero_mul] at hev
    rw [Polynomial.IsRoot]
    exact ((mul_eq_zero.mp hev.symm).resolve_left (mul_ne_zero h3 h5))
  have hinj : ∀ m₁ ∈ E8DiscreteGleasonBornRule.coxeterExponents8,
      ∀ m₂ ∈ E8DiscreteGleasonBornRule.coxeterExponents8, m₁ ≠ m₂ → z m₁ ≠ z m₂ := by
    intro m₁ hm₁ m₂ hm₂ hne heq
    have hdiff_b : ∀ a ∈ E8DiscreteGleasonBornRule.coxeterExponents8,
        ∀ b ∈ E8DiscreteGleasonBornRule.coxeterExponents8, a ≠ b →
          1 ≤ (a - b) % 30 ∧ (a - b) % 30 ≤ 29 := by decide
    obtain ⟨ha, hb⟩ := hdiff_b m₁ hm₁ m₂ hm₂ hne
    have h1 : z (m₁ - m₂) = 1 := by
      dsimp only [z] at heq ⊢
      have hsub : (2 * Real.pi * Complex.I * (((m₁ - m₂ : ℤ) : ℝ) / 30) : ℂ) =
          (2 * Real.pi * Complex.I * ((m₁ : ℝ) / 30)) -
          (2 * Real.pi * Complex.I * ((m₂ : ℝ) / 30)) := by
        push_cast; ring
      rw [hsub, Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
    rw [hz_period (m₁ - m₂) ((m₁ - m₂) % 30) (by omega)] at h1
    exact hz_ne1 ((m₁ - m₂) % 30) ha hb h1
  have hprod_dvd : (∏ m ∈ E8DiscreteGleasonBornRule.coxeterExponents8,
      (Polynomial.X - Polynomial.C (z m))) ∣ phi30Int.map (algebraMap ℤ ℂ) := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro m₁ hm₁ m₂ hm₂ hne
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero.mpr (hinj m₁ hm₁ m₂ hm₂ hne)).isUnit
    · intro m hm
      exact Polynomial.dvd_iff_isRoot.mpr (hroots m hm)
  let phi30C : Polynomial ℂ := phi30Int.map (algebraMap ℤ ℂ)
  let prodC : Polynomial ℂ := ∏ m ∈ E8DiscreteGleasonBornRule.coxeterExponents8,
    (Polynomial.X - Polynomial.C (z m))
  have hphi_monic : phi30C.Monic := by
    have hmZ : phi30Int.Monic := by
      let q30Z : Polynomial ℤ :=
        Polynomial.X ^ 7 - Polynomial.X ^ 5 - Polynomial.X ^ 4 - Polynomial.X ^ 3 + Polynomial.X + 1
      have hq : phi30Int = Polynomial.X ^ 8 + q30Z := by unfold phi30Int; dsimp [q30Z]; ring
      rw [hq]
      apply Polynomial.monic_X_pow_add
      have hmap := q30Q_deg_lt
      simpa only [Polynomial.degree_lt_iff_coeff_zero] using
        fun n hn => by
          have h := (Polynomial.degree_lt_iff_coeff_zero _ _).mp hmap n hn
          simp only [Polynomial.coeff_map, Int.coe_castRingHom, Int.cast_eq_zero] at h
          exact h
    exact hmZ.map (algebraMap ℤ ℂ)
  have hprod_monic : prodC.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun m _ => Polynomial.monic_X_sub_C (z m)
  have hphi_deg : phi30C.natDegree ≤ 8 := by
    have hdegQ : (phi30Int.map (algebraMap ℤ ℂ)).degree ≤ (8 : ℕ) := by
      unfold phi30Int
      simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_one,
        Polynomial.map_X]
      have d8 : (Polynomial.X ^ 8 : Polynomial ℂ).degree ≤ (8 : ℕ) := Polynomial.degree_X_pow_le 8
      have d7 : (Polynomial.X ^ 7 : Polynomial ℂ).degree ≤ (8 : ℕ) :=
        le_trans (Polynomial.degree_X_pow_le 7) (WithBot.coe_le_coe.mpr (by omega))
      have d5 : (Polynomial.X ^ 5 : Polynomial ℂ).degree ≤ (8 : ℕ) :=
        le_trans (Polynomial.degree_X_pow_le 5) (WithBot.coe_le_coe.mpr (by omega))
      have d4 : (Polynomial.X ^ 4 : Polynomial ℂ).degree ≤ (8 : ℕ) :=
        le_trans (Polynomial.degree_X_pow_le 4) (WithBot.coe_le_coe.mpr (by omega))
      have d3 : (Polynomial.X ^ 3 : Polynomial ℂ).degree ≤ (8 : ℕ) :=
        le_trans (Polynomial.degree_X_pow_le 3) (WithBot.coe_le_coe.mpr (by omega))
      have d1 : (Polynomial.X : Polynomial ℂ).degree ≤ (8 : ℕ) :=
        le_trans Polynomial.degree_X_le (WithBot.coe_le_coe.mpr (by omega))
      have d0 : (1 : Polynomial ℂ).degree ≤ (8 : ℕ) :=
        le_trans Polynomial.degree_one_le (WithBot.coe_le_coe.mpr (by omega))
      exact le_trans (Polynomial.degree_add_le _ _) <| max_le
        (le_trans (Polynomial.degree_add_le _ _) <| max_le
          (le_trans (Polynomial.degree_sub_le _ _) <| max_le
            (le_trans (Polynomial.degree_sub_le _ _) <| max_le
              (le_trans (Polynomial.degree_sub_le _ _) <| max_le
                (le_trans (Polynomial.degree_add_le _ _) (max_le d8 d7)) d5) d4) d3) d1) d0
    exact Polynomial.natDegree_le_of_degree_le hdegQ
  have hprod_deg : prodC.natDegree = 8 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun m _ => Polynomial.monic_X_sub_C (z m)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    decide
  have hfac : phi30C = prodC :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le hprod_monic hphi_monic hprod_dvd
      (by rw [hprod_deg]; exact hphi_deg)
  have hvals : ∀ m ∈ E8DiscreteGleasonBornRule.coxeterExponents8,
      z m ^ 8 + z m ^ 7 - z m ^ 5 - z m ^ 4 - z m ^ 3 + z m + 1 = 0 := by
    intro m hm
    have hr := hroots m hm
    rw [Polynomial.IsRoot, show phi30Int.map (algebraMap ℤ ℂ) =
      Polynomial.X ^ 8 + Polynomial.X ^ 7 - Polynomial.X ^ 5 - Polynomial.X ^ 4 -
        Polynomial.X ^ 3 + Polynomial.X + 1 by
      unfold phi30Int
      simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_one,
        Polynomial.map_X]] at hr
    simpa only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] using hr
  exact ⟨hchar, haevZ, Turn.Mt_pow.2.2.2.2.2.2, mt_krylov_checks.2.2.2, hfac, hvals⟩

/-- **Target 1B (`CRY-463`):** Proves `Tr(C^3) = 3 det C` for any traceless `3 x 3` complex
matrix, anti-Hermiticity and pure-imaginary `jarlskogTr = 3 det = i * jarlskogJ`, and full
`U(3)^3` flavor-basis invariance of `jarlskogTr` and `jarlskogJ`. -/
theorem Jarlskog_Det_Trace_And_U3_Invariance :
    (∀ C : Matrix (Fin 3) (Fin 3) ℂ, C.trace = 0 →
      Matrix.trace (C ^ 3) = 3 * C.det) ∧
    (∀ A B : Matrix (Fin 3) (Fin 3) ℂ,
      Z5Z6OrbifoldAndNelsonBarrCP.jarlskogTr A B =
        3 * (Z5Z6OrbifoldAndNelsonBarrCP.jarlskogComm A B).det ∧
      (Z5Z6OrbifoldAndNelsonBarrCP.jarlskogComm A B)ᴴ =
        -(Z5Z6OrbifoldAndNelsonBarrCP.jarlskogComm A B) ∧
      (Z5Z6OrbifoldAndNelsonBarrCP.jarlskogTr A B).re = 0 ∧
      Z5Z6OrbifoldAndNelsonBarrCP.jarlskogTr A B =
        Complex.I * (Z5Z6OrbifoldAndNelsonBarrCP.jarlskogJ A B : ℂ)) ∧
    (∀ (U Va Vb A B : Matrix (Fin 3) (Fin 3) ℂ),
      Uᴴ * U = 1 → U * Uᴴ = 1 →
      Vaᴴ * Va = 1 → Va * Vaᴴ = 1 →
      Vbᴴ * Vb = 1 → Vb * Vbᴴ = 1 →
      Z5Z6OrbifoldAndNelsonBarrCP.jarlskogTr (U * A * Va) (U * B * Vb) =
        Z5Z6OrbifoldAndNelsonBarrCP.jarlskogTr A B ∧
      Z5Z6OrbifoldAndNelsonBarrCP.jarlskogJ (U * A * Va) (U * B * Vb) =
        Z5Z6OrbifoldAndNelsonBarrCP.jarlskogJ A B) := by
  have htr_det : ∀ C : Matrix (Fin 3) (Fin 3) ℂ, C.trace = 0 →
      Matrix.trace (C ^ 3) = 3 * C.det := by
    intro C hC
    have hc22 : C 2 2 = -(C 0 0 + C 1 1) := by
      have h : C 0 0 + C 1 1 + C 2 2 = 0 := by
        simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three] using hC
      linear_combination h
    rw [pow_three, Matrix.trace, Matrix.det_fin_three]
    simp only [Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, hc22]
    ring
  have hj_props : ∀ A B : Matrix (Fin 3) (Fin 3) ℂ,
      Z5Z6OrbifoldAndNelsonBarrCP.jarlskogTr A B =
        3 * (Z5Z6OrbifoldAndNelsonBarrCP.jarlskogComm A B).det ∧
      (Z5Z6OrbifoldAndNelsonBarrCP.jarlskogComm A B)ᴴ =
        -(Z5Z6OrbifoldAndNelsonBarrCP.jarlskogComm A B) ∧
      (Z5Z6OrbifoldAndNelsonBarrCP.jarlskogTr A B).re = 0 ∧
      Z5Z6OrbifoldAndNelsonBarrCP.jarlskogTr A B =
        Complex.I * (Z5Z6OrbifoldAndNelsonBarrCP.jarlskogJ A B : ℂ) := by
    intro A B
    have htr0 : (Z5Z6OrbifoldAndNelsonBarrCP.jarlskogComm A B).trace = 0 := by
      unfold Z5Z6OrbifoldAndNelsonBarrCP.jarlskogComm
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    have hdet : Z5Z6OrbifoldAndNelsonBarrCP.jarlskogTr A B =
        3 * (Z5Z6OrbifoldAndNelsonBarrCP.jarlskogComm A B).det :=
      htr_det _ htr0
    have hah : (Z5Z6OrbifoldAndNelsonBarrCP.jarlskogComm A B)ᴴ =
        -(Z5Z6OrbifoldAndNelsonBarrCP.jarlskogComm A B) := by
      unfold Z5Z6OrbifoldAndNelsonBarrCP.jarlskogComm
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      noncomm_ring
    have hcube_ah : (Z5Z6OrbifoldAndNelsonBarrCP.jarlskogComm A B ^ 3)ᴴ =
        -(Z5Z6OrbifoldAndNelsonBarrCP.jarlskogComm A B ^ 3) := by
      rw [pow_three, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hah]
      noncomm_ring
    have hre : (Z5Z6OrbifoldAndNelsonBarrCP.jarlskogTr A B).re = 0 := by
      unfold Z5Z6OrbifoldAndNelsonBarrCP.jarlskogTr
      have hstar : star (Matrix.trace (Z5Z6OrbifoldAndNelsonBarrCP.jarlskogComm A B ^ 3)) =
          Matrix.trace ((Z5Z6OrbifoldAndNelsonBarrCP.jarlskogComm A B ^ 3)ᴴ) := by
        rw [← Matrix.trace_conjTranspose]
      rw [hcube_ah, Matrix.trace_neg] at hstar
      have hre2 := congrArg Complex.re hstar
      simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre2
      linarith
    have hI : Z5Z6OrbifoldAndNelsonBarrCP.jarlskogTr A B =
        Complex.I * (Z5Z6OrbifoldAndNelsonBarrCP.jarlskogJ A B : ℂ) := by
      unfold Z5Z6OrbifoldAndNelsonBarrCP.jarlskogJ
      apply Complex.ext
      · simp [hre]
      · simp
    exact ⟨hdet, hah, hre, hI⟩
  have hu3 : ∀ (U Va Vb A B : Matrix (Fin 3) (Fin 3) ℂ),
      Uᴴ * U = 1 → U * Uᴴ = 1 →
      Vaᴴ * Va = 1 → Va * Vaᴴ = 1 →
      Vbᴴ * Vb = 1 → Vb * Vbᴴ = 1 →
      Z5Z6OrbifoldAndNelsonBarrCP.jarlskogTr (U * A * Va) (U * B * Vb) =
        Z5Z6OrbifoldAndNelsonBarrCP.jarlskogTr A B ∧
      Z5Z6OrbifoldAndNelsonBarrCP.jarlskogJ (U * A * Va) (U * B * Vb) =
        Z5Z6OrbifoldAndNelsonBarrCP.jarlskogJ A B := by
    intro U Va Vb A B hUU _ _ hVaR _ hVbR
    have hHu : (U * A * Va) * (U * A * Va)ᴴ = U * (A * Aᴴ) * Uᴴ := by
      calc (U * A * Va) * (U * A * Va)ᴴ
          = U * A * (Va * Vaᴴ) * Aᴴ * Uᴴ := by
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
              noncomm_ring
        _ = U * (A * Aᴴ) * Uᴴ := by
              rw [hVaR]
              noncomm_ring
    have hHb : (U * B * Vb) * (U * B * Vb)ᴴ = U * (B * Bᴴ) * Uᴴ := by
      calc (U * B * Vb) * (U * B * Vb)ᴴ
          = U * B * (Vb * Vbᴴ) * Bᴴ * Uᴴ := by
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
              noncomm_ring
        _ = U * (B * Bᴴ) * Uᴴ := by
              rw [hVbR]
              noncomm_ring
    have hcomm : Z5Z6OrbifoldAndNelsonBarrCP.jarlskogComm (U * A * Va) (U * B * Vb) =
        U * Z5Z6OrbifoldAndNelsonBarrCP.jarlskogComm A B * Uᴴ := by
      unfold Z5Z6OrbifoldAndNelsonBarrCP.jarlskogComm
      rw [hHu, hHb]
      calc (U * (A * Aᴴ) * Uᴴ) * (U * (B * Bᴴ) * Uᴴ) -
            (U * (B * Bᴴ) * Uᴴ) * (U * (A * Aᴴ) * Uᴴ)
          = U * (A * Aᴴ) * (Uᴴ * U) * (B * Bᴴ) * Uᴴ -
            U * (B * Bᴴ) * (Uᴴ * U) * (A * Aᴴ) * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * ((A * Aᴴ) * (B * Bᴴ) - (B * Bᴴ) * (A * Aᴴ)) * Uᴴ := by
              rw [hUU]
              simp only [Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    have hcube : Z5Z6OrbifoldAndNelsonBarrCP.jarlskogComm (U * A * Va) (U * B * Vb) ^ 3 =
        U * (Z5Z6OrbifoldAndNelsonBarrCP.jarlskogComm A B ^ 3) * Uᴴ := by
      rw [hcomm, pow_three, pow_three]
      calc (U * Z5Z6OrbifoldAndNelsonBarrCP.jarlskogComm A B * Uᴴ) *
            ((U * Z5Z6OrbifoldAndNelsonBarrCP.jarlskogComm A B * Uᴴ) *
             (U * Z5Z6OrbifoldAndNelsonBarrCP.jarlskogComm A B * Uᴴ))
          = U * Z5Z6OrbifoldAndNelsonBarrCP.jarlskogComm A B * (Uᴴ * U) *
            Z5Z6OrbifoldAndNelsonBarrCP.jarlskogComm A B * (Uᴴ * U) *
            Z5Z6OrbifoldAndNelsonBarrCP.jarlskogComm A B * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * (Z5Z6OrbifoldAndNelsonBarrCP.jarlskogComm A B *
              (Z5Z6OrbifoldAndNelsonBarrCP.jarlskogComm A B *
               Z5Z6OrbifoldAndNelsonBarrCP.jarlskogComm A B)) * Uᴴ := by
              rw [hUU]
              simp only [Matrix.mul_one, Matrix.mul_assoc]
    have htr : Z5Z6OrbifoldAndNelsonBarrCP.jarlskogTr (U * A * Va) (U * B * Vb) =
        Z5Z6OrbifoldAndNelsonBarrCP.jarlskogTr A B := by
      unfold Z5Z6OrbifoldAndNelsonBarrCP.jarlskogTr
      rw [hcube, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
    exact ⟨htr, by unfold Z5Z6OrbifoldAndNelsonBarrCP.jarlskogJ; rw [htr]⟩
  exact ⟨htr_det, hj_props, hu3⟩

/-! ### Target 6 (`CRY-459`): `E_8` Chevalley Lie Algebra Killing Ad-Invariance and Jacobi Identity -/

private lemma e8Roots_neg_mem {a : Fin 8 → ℤ} (ha : a ∈ StandardModelBase.e8Roots) :
    -a ∈ StandardModelBase.e8Roots := by
  rw [StandardModelBase.mem_e8Roots_iff_isRoot, Nine.root_iff_norm_two] at ha ⊢
  simpa [Roof.pair, Matrix.mulVec_neg, dotProduct_neg] using ha

private lemma e8Roots_zero_not_mem : (0 : Fin 8 → ℤ) ∉ StandardModelBase.e8Roots := by
  rw [StandardModelBase.mem_e8Roots_iff_isRoot, Nine.root_iff_norm_two]
  simp [Roof.pair]

private lemma pair8_eq_pair (a b : Fin 8 → ℤ) :
    WebMotion.pair8 a b = Roof.pair a b := by
  rw [WebMotion.pair8, Roof.pair, Ten.E8lit_eq]

private lemma pair8_comm (a b : Fin 8 → ℤ) : WebMotion.pair8 a b = WebMotion.pair8 b a := by
  simp [WebMotion.pair8, Ten.E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

private lemma pair8_add_left (a b c : Fin 8 → ℤ) :
    WebMotion.pair8 (a + b) c = WebMotion.pair8 a c + WebMotion.pair8 b c := by
  simp only [WebMotion.pair8, add_dotProduct]

private lemma pair8_add_right (a b c : Fin 8 → ℤ) :
    WebMotion.pair8 a (b + c) = WebMotion.pair8 a b + WebMotion.pair8 a c := by
  simp only [WebMotion.pair8, Matrix.mulVec_add, dotProduct_add]

private lemma pair8_neg_left (a b : Fin 8 → ℤ) : WebMotion.pair8 (-a) b = -WebMotion.pair8 a b := by
  simp only [WebMotion.pair8, neg_dotProduct]

private lemma pair8_neg_right (a b : Fin 8 → ℤ) : WebMotion.pair8 a (-b) = -WebMotion.pair8 a b := by
  simp only [WebMotion.pair8, Matrix.mulVec_neg, dotProduct_neg]

private lemma pair8_sub_left (a b c : Fin 8 → ℤ) :
    WebMotion.pair8 (a - b) c = WebMotion.pair8 a c - WebMotion.pair8 b c := by
  rw [sub_eq_add_neg, pair8_add_left, pair8_neg_left, ← sub_eq_add_neg]

private lemma pair8_sub_right (a b c : Fin 8 → ℤ) :
    WebMotion.pair8 a (b - c) = WebMotion.pair8 a b - WebMotion.pair8 a c := by
  rw [sub_eq_add_neg, pair8_add_right, pair8_neg_right, ← sub_eq_add_neg]

private lemma e8Roots_pair8_self {a : Fin 8 → ℤ} (ha : a ∈ StandardModelBase.e8Roots) :
    WebMotion.pair8 a a = 2 := by
  rw [pair8_eq_pair, ← Nine.root_iff_norm_two, ← StandardModelBase.mem_e8Roots_iff_isRoot]
  exact ha

private lemma e8Roots_pair8_dichotomy {a b : Fin 8 → ℤ}
    (ha : a ∈ StandardModelBase.e8Roots) (hb : b ∈ StandardModelBase.e8Roots) :
    (-2 ≤ WebMotion.pair8 a b ∧ WebMotion.pair8 a b ≤ 2) ∧
    (WebMotion.pair8 a b = 2 ↔ a = b) ∧
    (WebMotion.pair8 a b = -2 ↔ a = -b) ∧
    (a + b ∈ StandardModelBase.e8Roots ↔ WebMotion.pair8 a b = -1) ∧
    (a - b ∈ StandardModelBase.e8Roots ↔ WebMotion.pair8 a b = 1) := by
  have hqa := e8Roots_pair8_self ha
  have hqb := e8Roots_pair8_self hb
  have hq_add : WebMotion.pair8 (a + b) (a + b) = 4 + 2 * WebMotion.pair8 a b := by
    rw [pair8_add_left, pair8_add_right, pair8_add_right, hqa, hqb, pair8_comm b a]; ring
  have hq_sub : WebMotion.pair8 (a - b) (a - b) = 4 - 2 * WebMotion.pair8 a b := by
    rw [pair8_sub_left, pair8_sub_right, pair8_sub_right, hqa, hqb, pair8_comm b a]; ring
  have hnn_add : 0 ≤ WebMotion.pair8 (a + b) (a + b) := by
    rw [pair8_eq_pair]; exact Nine.pair_nonneg (a + b)
  have hnn_sub : 0 ≤ WebMotion.pair8 (a - b) (a - b) := by
    rw [pair8_eq_pair]; exact Nine.pair_nonneg (a - b)
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h2
      have h0 : Roof.pair (a - b) (a - b) = 0 := by
        rw [← pair8_eq_pair, hq_sub, h2]; ring
      exact sub_eq_zero.mp ((Nine.pair_eq_zero_iff (a - b)).mp h0)
    · rintro rfl; exact hqa
  · constructor
    · intro hm2
      have h0 : Roof.pair (a + b) (a + b) = 0 := by
        rw [← pair8_eq_pair, hq_add, hm2]; ring
      exact eq_neg_of_add_eq_zero_left ((Nine.pair_eq_zero_iff (a + b)).mp h0)
    · rintro rfl; rw [pair8_neg_left, hqb]
  · rw [StandardModelBase.mem_e8Roots_iff_isRoot, Nine.root_iff_norm_two, ← pair8_eq_pair, hq_add]
    omega
  · rw [StandardModelBase.mem_e8Roots_iff_isRoot, Nine.root_iff_norm_two, ← pair8_eq_pair, hq_sub]
    omega

private def epsZ2 (a b : Fin 8 → ℤ) : ZMod 2 := (TitsShift.B8 a b : ZMod 2)

private lemma epsZ2_add_left (a1 a2 b : Fin 8 → ℤ) :
    epsZ2 (a1 + a2) b = epsZ2 a1 b + epsZ2 a2 b := by
  simp only [epsZ2, TitsShift.B8, Pi.add_apply]; push_cast; ring

private lemma epsZ2_add_right (a b1 b2 : Fin 8 → ℤ) :
    epsZ2 a (b1 + b2) = epsZ2 a b1 + epsZ2 a b2 := by
  simp only [epsZ2, TitsShift.B8, Pi.add_apply]; push_cast; ring

private lemma epsZ2_neg_left (a b : Fin 8 → ℤ) : epsZ2 (-a) b = epsZ2 a b := by
  simp only [epsZ2, TitsShift.B8, Pi.neg_apply]; push_cast
  have h2 : ∀ z : ZMod 2, -z = z := by decide
  simp [h2]

private lemma epsZ2_neg_right (a b : Fin 8 → ℤ) : epsZ2 a (-b) = epsZ2 a b := by
  simp only [epsZ2, TitsShift.B8, Pi.neg_apply]; push_cast
  have h2 : ∀ z : ZMod 2, -z = z := by decide
  simp [h2]

private lemma epsZ2_sub_right (a b1 b2 : Fin 8 → ℤ) :
    epsZ2 a (b1 - b2) = epsZ2 a b1 + epsZ2 a b2 := by
  rw [sub_eq_add_neg, epsZ2_add_right, epsZ2_neg_right]

private lemma epsZ2_comm (a b : Fin 8 → ℤ) :
    epsZ2 a b + epsZ2 b a = (WebMotion.pair8 a b : ZMod 2) := by
  simpa only [epsZ2, Int.cast_add] using TitsShift.B8_add_comm_mod2 a b

private lemma epsZ2_self_root {a : Fin 8 → ℤ} (ha : a ∈ StandardModelBase.e8Roots) :
    epsZ2 a a = 1 + ((∑ i : Fin 8, a i : ℤ) : ZMod 2) := by
  have hpair : WebMotion.pair8 a a = 2 * (∑ i : Fin 8, a i ^ 2) + 2 * TitsShift.B8 a a := by
    simp [WebMotion.pair8, Ten.E8lit, TitsShift.B8, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  rw [e8Roots_pair8_self ha] at hpair
  have h1 : 1 = (∑ i : Fin 8, a i ^ 2) + TitsShift.B8 a a := by omega
  have h1Z := congrArg (Int.cast : ℤ → ZMod 2) h1
  have hsq : ∀ z : ℤ, ((z ^ 2 : ℤ) : ZMod 2) = (z : ZMod 2) := by
    intro z
    have h2 : ∀ x : ZMod 2, x ^ 2 = x := by decide
    push_cast; exact h2 _
  have hsum : ((∑ i : Fin 8, a i ^ 2 : ℤ) : ZMod 2) = ((∑ i : Fin 8, a i : ℤ) : ZMod 2) := by
    simp only [Int.cast_sum, hsq]
  rw [Int.cast_one, Int.cast_add, hsum] at h1Z
  have hchar2 : ∀ x y : ZMod 2, x + y = 1 → y = 1 + x := by decide
  exact hchar2 _ _ h1Z.symm

private lemma epsTits_eq_ite_epsZ2 (a b : Fin 8 → ℤ) :
    GaugeAnomaliesAndChirality.epsTits a b = if epsZ2 a b = 0 then 1 else -1 := by
  unfold GaugeAnomaliesAndChirality.epsTits epsZ2
  have hiff : TitsShift.B8 a b % 2 = 0 ↔ (TitsShift.B8 a b : ZMod 2) = 0 := by
    have hm2 : (TitsShift.B8 a b : ZMod 2) = ((TitsShift.B8 a b % 2 : ℤ) : ZMod 2) :=
      TitsShift.zmod2_eq_of_dvd_sub ⟨TitsShift.B8 a b / 2, by omega⟩
    rw [hm2]
    rcases Int.emod_two_eq_zero_or_one (TitsShift.B8 a b) with h0 | h1
    · simp [h0]
    · simp [h1]
  simp only [hiff]

private lemma cRoot8_eq_epsTits_self {a : Fin 8 → ℤ} (ha : a ∈ StandardModelBase.e8Roots) :
    E10126AndE11E12GravityLine.cRoot8 a = GaugeAnomaliesAndChirality.epsTits a a := by
  rw [epsTits_eq_ite_epsZ2, epsZ2_self_root ha]
  unfold E10126AndE11E12GravityLine.cRoot8
  have hiff : (∑ i : Fin 8, a i) % 2 = 0 ↔ ((∑ i : Fin 8, a i : ℤ) : ZMod 2) = 0 := by
    have hm2 : ((∑ i : Fin 8, a i : ℤ) : ZMod 2) = (((∑ i : Fin 8, a i) % 2 : ℤ) : ZMod 2) :=
      TitsShift.zmod2_eq_of_dvd_sub ⟨(∑ i : Fin 8, a i) / 2, by omega⟩
    rw [hm2]
    rcases Int.emod_two_eq_zero_or_one (∑ i : Fin 8, a i) with h0 | h1
    · simp [h0]
    · simp [h1]
  by_cases hx : ((∑ i : Fin 8, a i : ℤ) : ZMod 2) = 0
  · have hm : ((∑ i : Fin 8, a i) % 2 = 0) ↔ True := iff_true_intro (hiff.mpr hx)
    have h1x : (1 : ZMod 2) + ((∑ i : Fin 8, a i : ℤ) : ZMod 2) ≠ 0 := by rw [hx]; decide
    simp only [hm, h1x, ↓reduceIte]
  · have hm : ((∑ i : Fin 8, a i) % 2 = 0) ↔ False := iff_false_intro (fun h => hx (hiff.mp h))
    have hx1 : ((∑ i : Fin 8, a i : ℤ) : ZMod 2) = 1 := by
      have h2 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
      exact h2 _ hx
    have h1x : (1 : ZMod 2) + ((∑ i : Fin 8, a i : ℤ) : ZMod 2) = 0 := by rw [hx1]; decide
    simp only [hm, h1x, ↓reduceIte]

private lemma epsTits_mul_eq_iff (a1 b1 a2 b2 c1 d1 c2 d2 : Fin 8 → ℤ) :
    (epsZ2 a1 b1 + epsZ2 a2 b2 = epsZ2 c1 d1 + epsZ2 c2 d2 →
      GaugeAnomaliesAndChirality.epsTits a1 b1 * GaugeAnomaliesAndChirality.epsTits a2 b2 =
      GaugeAnomaliesAndChirality.epsTits c1 d1 * GaugeAnomaliesAndChirality.epsTits c2 d2) ∧
    (epsZ2 a1 b1 + epsZ2 a2 b2 = epsZ2 c1 d1 + epsZ2 c2 d2 + 1 →
      GaugeAnomaliesAndChirality.epsTits a1 b1 * GaugeAnomaliesAndChirality.epsTits a2 b2 =
      -(GaugeAnomaliesAndChirality.epsTits c1 d1 * GaugeAnomaliesAndChirality.epsTits c2 d2)) := by
  simp only [epsTits_eq_ite_epsZ2]
  generalize epsZ2 a1 b1 = x1
  generalize epsZ2 a2 b2 = x2
  generalize epsZ2 c1 d1 = y1
  generalize epsZ2 c2 d2 = y2
  constructor <;> intro h <;> fin_cases x1 <;> fin_cases x2 <;> fin_cases y1 <;> fin_cases y2 <;>
    revert h <;> decide

private lemma cRoot8_neg' (a : Fin 8 → ℤ) :
    E10126AndE11E12GravityLine.cRoot8 (-a) = E10126AndE11E12GravityLine.cRoot8 a := by
  unfold E10126AndE11E12GravityLine.cRoot8
  have hs : (∑ i : Fin 8, (-a) i) = -(∑ i : Fin 8, a i) := by
    simp only [Pi.neg_apply, Finset.sum_neg_distrib]
  have hiff : (-(∑ i : Fin 8, a i)) % 2 = 0 ↔ (∑ i : Fin 8, a i) % 2 = 0 := by omega
  simp only [hs, hiff]

private lemma epsTits_ad_cocycle {a b c : Fin 8 → ℤ}
    (ha : a ∈ StandardModelBase.e8Roots) (hc : c ∈ StandardModelBase.e8Roots)
    (hsum : a + b + c = 0) :
    GaugeAnomaliesAndChirality.epsTits a b * E10126AndE11E12GravityLine.cRoot8 c =
      GaugeAnomaliesAndChirality.epsTits b c * E10126AndE11E12GravityLine.cRoot8 a := by
  rw [cRoot8_eq_epsTits_self hc, cRoot8_eq_epsTits_self ha]
  have hcab : c = -(a + b) := by ext i; have hi := congrFun hsum i; simp at hi ⊢; omega
  rw [hcab]
  apply (epsTits_mul_eq_iff a b (-(a + b)) (-(a + b)) b (-(a + b)) a a).1
  simp only [epsZ2_neg_left, epsZ2_neg_right, epsZ2_add_left, epsZ2_add_right]
  have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
  calc _ = (epsZ2 a b + epsZ2 a b) + (epsZ2 b a + epsZ2 b b + epsZ2 a a) := by ring
    _ = epsZ2 b a + epsZ2 b b + epsZ2 a a := by rw [h2, zero_add]

private lemma list_sum_map_add {α : Type} (l : List α) (f g : α → ℂ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_map_zero {α : Type} (l : List α) (g : α → ℂ)
    (hg : ∀ x ∈ l, g x = 0) : (l.map g).sum = 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, hg x List.mem_cons_self, zero_add]
    exact ih fun y hy => hg y (List.mem_cons_of_mem x hy)

private lemma list_sum_flatMap {α β : Type} (l : List α) (f : α → List β) (g : β → ℂ) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

private lemma list_sum_e8Roots (X : HiggsAndPhoton.E8AlgElem)
    (hX : HiggsAndPhoton.ValidE8Roots X) (f : (Fin 8 → ℤ) → ℂ) :
    (X.terms.map fun p => p.2 * f p.1).sum =
      (StandardModelBase.e8Roots.map fun r => HiggsAndPhoton.e8Coeff X r * f r).sum := by
  have hcomm : ∀ (l1 : List (Fin 8 → ℤ)) (l2 : List ((Fin 8 → ℤ) × ℂ))
      (g : (Fin 8 → ℤ) → (Fin 8 → ℤ) × ℂ → ℂ),
      (l1.map fun a => (l2.map fun b => g a b).sum).sum =
        (l2.map fun b => (l1.map fun a => g a b).sum).sum := by
    intro l1 l2 g
    induction l1 with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      clear ih
      induction l2 with
      | nil => simp
      | cons b bs ih2 => simp only [List.map_cons, List.sum_cons]; rw [← ih2]; ring
  have hcongr : ∀ {α : Type} (l : List α) (g1 g2 : α → ℂ),
      (∀ x ∈ l, g1 x = g2 x) → (l.map g1).sum = (l.map g2).sum := by
    intro α l g1 g2 h
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem x hy)]
  have hsmul : ∀ {α : Type} (l : List α) (c : ℂ) (g : α → ℂ),
      (l.map fun x => c * g x).sum = c * (l.map g).sum := by
    intro α l c g
    induction l with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hnodup_pick : ∀ (l : List (Fin 8 → ℤ)) (r0 : Fin 8 → ℤ) (v : ℂ),
      l.Nodup → r0 ∈ l → (l.map fun r => if r0 = r then v else 0).sum = v := by
    intro l r0 v hnd hr0
    induction l with
    | nil => exact absurd hr0 List.not_mem_nil
    | cons x xs ih =>
      rcases List.nodup_cons.mp hnd with ⟨hx_nmem, hxs⟩
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hr0 with rfl | hmem
      · have h0 : (xs.map fun r => if r0 = r then v else 0).sum = 0 := by
          have hc := hcongr xs (fun r => if r0 = r then v else 0) (fun _ => (0 : ℂ)) fun y hy => by
            have hne : r0 ≠ y := fun h => hx_nmem (h ▸ hy)
            simp [hne]
          rw [hc]; simp
        simp [h0]
      · have hne : r0 ≠ x := fun h => hx_nmem (h.symm ▸ hmem)
        simp [hne, ih hxs hmem]
  symm
  calc (StandardModelBase.e8Roots.map fun r => HiggsAndPhoton.e8Coeff X r * f r).sum
      = (StandardModelBase.e8Roots.map fun r =>
          (X.terms.map fun p => if p.1 = r then p.2 * f r else 0).sum).sum := by
        refine hcongr _ _ _ fun r _ => ?_
        unfold HiggsAndPhoton.e8Coeff
        rw [mul_comm _ (f r), ← hsmul]
        refine hcongr _ _ _ fun p _ => by split_ifs <;> ring
    _ = (X.terms.map fun p =>
          (StandardModelBase.e8Roots.map fun r => if p.1 = r then p.2 * f r else 0).sum).sum :=
        hcomm _ _ _
    _ = (X.terms.map fun p => p.2 * f p.1).sum := by
        refine hcongr _ _ _ fun p hp => ?_
        have hpick := hcongr StandardModelBase.e8Roots
          (fun r => if p.1 = r then p.2 * f r else 0)
          (fun r => if p.1 = r then p.2 * f p.1 else 0)
          fun r _ => by split_ifs with h <;> simp [h]
        rw [hpick]
        exact hnodup_pick StandardModelBase.e8Roots p.1 (p.2 * f p.1)
          StandardModelBase.e8Roots_nodup (hX p hp)

private lemma valid_e8Bracket {X Y : HiggsAndPhoton.E8AlgElem}
    (hX : HiggsAndPhoton.ValidE8Roots X) (hY : HiggsAndPhoton.ValidE8Roots Y) :
    HiggsAndPhoton.ValidE8Roots (HiggsAndPhoton.e8Bracket X Y) := by
  intro p hp
  simp only [HiggsAndPhoton.e8Bracket, List.mem_append, List.mem_map, List.mem_flatMap] at hp
  rcases hp with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q1, _, q2, _, hq⟩
  · exact hY q hq
  · exact hX q hq
  · unfold HiggsAndPhoton.e8RootPairBracket at hq
    split_ifs at hq with hmem
    · simp only [List.mem_singleton] at hq
      rw [hq]; exact hmem
    · exact absurd hq List.not_mem_nil

private lemma valid_e8Add {X Y : HiggsAndPhoton.E8AlgElem}
    (hX : HiggsAndPhoton.ValidE8Roots X) (hY : HiggsAndPhoton.ValidE8Roots Y) :
    HiggsAndPhoton.ValidE8Roots (HiggsAndPhoton.e8Add X Y) := by
  intro p hp
  simp only [HiggsAndPhoton.e8Add, List.mem_append] at hp
  rcases hp with hp | hp
  · exact hX p hp
  · exact hY p hp

private lemma valid_e8Smul (c : ℂ) {X : HiggsAndPhoton.E8AlgElem}
    (hX : HiggsAndPhoton.ValidE8Roots X) :
    HiggsAndPhoton.ValidE8Roots (HiggsAndPhoton.e8Smul c X) := by
  intro p hp
  simp only [HiggsAndPhoton.e8Smul, List.mem_map] at hp
  rcases hp with ⟨q, hq, rfl⟩
  exact hX q hq

private lemma e8Bracket_congr_valid {X X' Y Y' : HiggsAndPhoton.E8AlgElem}
    (hX : HiggsAndPhoton.ValidE8Roots X) (hX' : HiggsAndPhoton.ValidE8Roots X')
    (heX : HiggsAndPhoton.E8Eq X X')
    (hY : HiggsAndPhoton.ValidE8Roots Y) (hY' : HiggsAndPhoton.ValidE8Roots Y')
    (heY : HiggsAndPhoton.E8Eq Y Y') :
    HiggsAndPhoton.E8Eq (HiggsAndPhoton.e8Bracket X Y) (HiggsAndPhoton.e8Bracket X' Y') := by
  have hcongr2 : ∀ (A B : HiggsAndPhoton.E8AlgElem),
      HiggsAndPhoton.ValidE8Roots A → HiggsAndPhoton.ValidE8Roots B →
      ∀ g : (Fin 8 → ℤ) → (Fin 8 → ℤ) → ℂ,
      (A.terms.map fun p => (B.terms.map fun q => p.2 * q.2 * g p.1 q.1).sum).sum =
        (StandardModelBase.e8Roots.map fun a => (StandardModelBase.e8Roots.map fun b =>
          HiggsAndPhoton.e8Coeff A a * HiggsAndPhoton.e8Coeff B b * g a b).sum).sum := by
    intro A B hA hB g
    have hinner : ∀ p : (Fin 8 → ℤ) × ℂ,
        (B.terms.map fun q => p.2 * q.2 * g p.1 q.1).sum =
          p.2 * (B.terms.map fun q => q.2 * g p.1 q.1).sum := by
      intro p
      induction B.terms with
      | nil => simp
      | cons q qs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    have h1 : (A.terms.map fun p => (B.terms.map fun q => p.2 * q.2 * g p.1 q.1).sum).sum =
        (A.terms.map fun p => p.2 * (StandardModelBase.e8Roots.map fun b =>
          HiggsAndPhoton.e8Coeff B b * g p.1 b).sum).sum := by
      congr 1
      refine List.map_congr_left fun p _ => ?_
      rw [hinner p, list_sum_e8Roots B hB (fun b => g p.1 b)]
    rw [h1, list_sum_e8Roots A hA
      (fun a => (StandardModelBase.e8Roots.map fun b => HiggsAndPhoton.e8Coeff B b * g a b).sum)]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    induction StandardModelBase.e8Roots with
    | nil => simp
    | cons b bs ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]; ring
  have hcoeff_br : ∀ (A B : HiggsAndPhoton.E8AlgElem) (r : Fin 8 → ℤ),
      HiggsAndPhoton.e8Coeff (HiggsAndPhoton.e8Bracket A B) r =
        (∑ i : Fin 8, A.h i * ((Ten.E8lit *ᵥ r) i : ℂ)) * HiggsAndPhoton.e8Coeff B r -
        (∑ i : Fin 8, B.h i * ((Ten.E8lit *ᵥ r) i : ℂ)) * HiggsAndPhoton.e8Coeff A r +
        (A.terms.map fun p => (B.terms.map fun q => p.2 * q.2 *
          (if p.1 + q.1 ∈ StandardModelBase.e8Roots ∧ p.1 + q.1 = r
            then (GaugeAnomaliesAndChirality.epsTits p.1 q.1 : ℂ) else 0)).sum).sum := by
    intro A B r
    have h1 : ∀ (t : List ((Fin 8 → ℤ) × ℂ)) (h : Fin 8 → ℂ),
        ((t.map fun q => (q.1, (∑ i : Fin 8, h i * ((Ten.E8lit *ᵥ q.1) i : ℂ)) * q.2)).map
          fun p => if p.1 = r then p.2 else 0).sum =
          (∑ i : Fin 8, h i * ((Ten.E8lit *ᵥ r) i : ℂ)) *
            (t.map fun q => if q.1 = r then q.2 else 0).sum := by
      intro t h
      induction t with
      | nil => simp
      | cons q qs ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        split_ifs with hq
        · rw [hq]; ring
        · ring
    have h2 : ∀ (t : List ((Fin 8 → ℤ) × ℂ)) (h : Fin 8 → ℂ),
        ((t.map fun p => (p.1, -(∑ i : Fin 8, h i * ((Ten.E8lit *ᵥ p.1) i : ℂ)) * p.2)).map
          fun s => if s.1 = r then s.2 else 0).sum =
          -(∑ i : Fin 8, h i * ((Ten.E8lit *ᵥ r) i : ℂ)) *
            (t.map fun p => if p.1 = r then p.2 else 0).sum := by
      intro t h
      induction t with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        split_ifs with hp
        · rw [hp]; ring
        · ring
    have h3 : ∀ (t1 t2 : List ((Fin 8 → ℤ) × ℂ)),
        ((t1.flatMap fun p => t2.flatMap fun q =>
            HiggsAndPhoton.e8RootPairBracket p.1 p.2 q.1 q.2).map
          fun s => if s.1 = r then s.2 else 0).sum =
          (t1.map fun p => (t2.map fun q => p.2 * q.2 *
            (if p.1 + q.1 ∈ StandardModelBase.e8Roots ∧ p.1 + q.1 = r
              then (GaugeAnomaliesAndChirality.epsTits p.1 q.1 : ℂ) else 0)).sum).sum := by
      intro t1 t2
      rw [list_sum_flatMap]
      congr 1; refine List.map_congr_left fun p _ => ?_
      rw [list_sum_flatMap]
      congr 1; refine List.map_congr_left fun q _ => ?_
      unfold HiggsAndPhoton.e8RootPairBracket
      by_cases hmem : p.1 + q.1 ∈ StandardModelBase.e8Roots
      · simp only [hmem, ↓reduceIte, true_and, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero]
        split_ifs <;> ring
      · simp only [hmem, ↓reduceIte, false_and, List.map_nil, List.sum_nil, mul_zero]
    unfold HiggsAndPhoton.e8Coeff HiggsAndPhoton.e8Bracket
    simp only [List.map_append, List.sum_append, add_assoc]
    rw [h1, h2, h3]
    ring
  constructor
  · ext i
    have hlhs : (HiggsAndPhoton.e8Bracket X Y).h i =
        (X.terms.map fun p => (Y.terms.map fun q => p.2 * q.2 *
          (if p.1 = -q.1 then (E10126AndE11E12GravityLine.cRoot8 p.1 : ℂ) * (p.1 i : ℂ) else 0)).sum).sum := by
      simp only [HiggsAndPhoton.e8Bracket]
      congr 1; refine List.map_congr_left fun p _ => ?_
      congr 1; refine List.map_congr_left fun q _ => ?_
      split_ifs <;> ring
    have hrhs : (HiggsAndPhoton.e8Bracket X' Y').h i =
        (X'.terms.map fun p => (Y'.terms.map fun q => p.2 * q.2 *
          (if p.1 = -q.1 then (E10126AndE11E12GravityLine.cRoot8 p.1 : ℂ) * (p.1 i : ℂ) else 0)).sum).sum := by
      simp only [HiggsAndPhoton.e8Bracket]
      congr 1; refine List.map_congr_left fun p _ => ?_
      congr 1; refine List.map_congr_left fun q _ => ?_
      split_ifs <;> ring
    rw [hlhs, hrhs,
      hcongr2 X Y hX hY (fun a b =>
        if a = -b then (E10126AndE11E12GravityLine.cRoot8 a : ℂ) * (a i : ℂ) else 0),
      hcongr2 X' Y' hX' hY' (fun a b =>
        if a = -b then (E10126AndE11E12GravityLine.cRoot8 a : ℂ) * (a i : ℂ) else 0)]
    congr 1; refine List.map_congr_left fun a _ => ?_
    congr 1; refine List.map_congr_left fun b _ => ?_
    rw [heX.2 a, heY.2 b]
  · intro r
    rw [hcoeff_br X Y r, hcoeff_br X' Y' r,
      hcongr2 X Y hX hY (fun a b =>
        if a + b ∈ StandardModelBase.e8Roots ∧ a + b = r
          then (GaugeAnomaliesAndChirality.epsTits a b : ℂ) else 0),
      hcongr2 X' Y' hX' hY' (fun a b =>
        if a + b ∈ StandardModelBase.e8Roots ∧ a + b = r
          then (GaugeAnomaliesAndChirality.epsTits a b : ℂ) else 0),
      heX.1, heY.1, heX.2 r, heY.2 r]
    congr 1
    congr 1; refine List.map_congr_left fun a _ => ?_
    congr 1; refine List.map_congr_left fun b _ => ?_
    rw [heX.2 a, heY.2 b]

private lemma e8Coeff_bracket (A B : HiggsAndPhoton.E8AlgElem) (r : Fin 8 → ℤ) :
    HiggsAndPhoton.e8Coeff (HiggsAndPhoton.e8Bracket A B) r =
      (∑ i : Fin 8, A.h i * ((Ten.E8lit *ᵥ r) i : ℂ)) * HiggsAndPhoton.e8Coeff B r -
      (∑ i : Fin 8, B.h i * ((Ten.E8lit *ᵥ r) i : ℂ)) * HiggsAndPhoton.e8Coeff A r +
      (A.terms.map fun p => (B.terms.map fun q => p.2 * q.2 *
        (if p.1 + q.1 ∈ StandardModelBase.e8Roots ∧ p.1 + q.1 = r
          then (GaugeAnomaliesAndChirality.epsTits p.1 q.1 : ℂ) else 0)).sum).sum := by
  have h1 : ∀ (t : List ((Fin 8 → ℤ) × ℂ)) (h : Fin 8 → ℂ),
      ((t.map fun q => (q.1, (∑ i : Fin 8, h i * ((Ten.E8lit *ᵥ q.1) i : ℂ)) * q.2)).map
        fun p => if p.1 = r then p.2 else 0).sum =
        (∑ i : Fin 8, h i * ((Ten.E8lit *ᵥ r) i : ℂ)) *
          (t.map fun q => if q.1 = r then q.2 else 0).sum := by
    intro t h
    induction t with
    | nil => simp
    | cons q qs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      split_ifs with hq
      · rw [hq]; ring
      · ring
  have h2 : ∀ (t : List ((Fin 8 → ℤ) × ℂ)) (h : Fin 8 → ℂ),
      ((t.map fun p => (p.1, -(∑ i : Fin 8, h i * ((Ten.E8lit *ᵥ p.1) i : ℂ)) * p.2)).map
        fun s => if s.1 = r then s.2 else 0).sum =
        -(∑ i : Fin 8, h i * ((Ten.E8lit *ᵥ r) i : ℂ)) *
          (t.map fun p => if p.1 = r then p.2 else 0).sum := by
    intro t h
    induction t with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      split_ifs with hp
      · rw [hp]; ring
      · ring
  have h3 : ∀ (t1 t2 : List ((Fin 8 → ℤ) × ℂ)),
      ((t1.flatMap fun p => t2.flatMap fun q =>
          HiggsAndPhoton.e8RootPairBracket p.1 p.2 q.1 q.2).map
        fun s => if s.1 = r then s.2 else 0).sum =
        (t1.map fun p => (t2.map fun q => p.2 * q.2 *
          (if p.1 + q.1 ∈ StandardModelBase.e8Roots ∧ p.1 + q.1 = r
            then (GaugeAnomaliesAndChirality.epsTits p.1 q.1 : ℂ) else 0)).sum).sum := by
    intro t1 t2
    rw [list_sum_flatMap]
    congr 1; refine List.map_congr_left fun p _ => ?_
    rw [list_sum_flatMap]
    congr 1; refine List.map_congr_left fun q _ => ?_
    unfold HiggsAndPhoton.e8RootPairBracket
    by_cases hmem : p.1 + q.1 ∈ StandardModelBase.e8Roots
    · simp only [hmem, ↓reduceIte, true_and, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      split_ifs <;> ring
    · simp only [hmem, ↓reduceIte, false_and, List.map_nil, List.sum_nil, mul_zero]
  unfold HiggsAndPhoton.e8Coeff HiggsAndPhoton.e8Bracket
  simp only [List.map_append, List.sum_append, add_assoc]
  rw [h1, h2, h3]
  ring

private lemma E8Eq_refl (X : HiggsAndPhoton.E8AlgElem) : HiggsAndPhoton.E8Eq X X :=
  ⟨rfl, fun _ => rfl⟩

private lemma E8Eq_symm {X Y : HiggsAndPhoton.E8AlgElem} (h : HiggsAndPhoton.E8Eq X Y) :
    HiggsAndPhoton.E8Eq Y X :=
  ⟨h.1.symm, fun r => (h.2 r).symm⟩

private lemma E8Eq_trans {X Y Z : HiggsAndPhoton.E8AlgElem}
    (h1 : HiggsAndPhoton.E8Eq X Y) (h2 : HiggsAndPhoton.E8Eq Y Z) :
    HiggsAndPhoton.E8Eq X Z :=
  ⟨h1.1.trans h2.1, fun r => (h1.2 r).trans (h2.2 r)⟩

private lemma E8Eq_add {X1 X2 Y1 Y2 : HiggsAndPhoton.E8AlgElem}
    (h1 : HiggsAndPhoton.E8Eq X1 X2) (h2 : HiggsAndPhoton.E8Eq Y1 Y2) :
    HiggsAndPhoton.E8Eq (HiggsAndPhoton.e8Add X1 Y1) (HiggsAndPhoton.e8Add X2 Y2) := by
  refine ⟨?_, ?_⟩
  · ext i; simp [HiggsAndPhoton.e8Add, congrFun h1.1 i, congrFun h2.1 i]
  · intro r; simp only [HiggsAndPhoton.e8Coeff, HiggsAndPhoton.e8Add, List.map_append,
      List.sum_append]
    rw [show (X1.terms.map fun p => if p.1 = r then p.2 else 0).sum =
      HiggsAndPhoton.e8Coeff X1 r from rfl, h1.2 r,
      show (Y1.terms.map fun p => if p.1 = r then p.2 else 0).sum =
      HiggsAndPhoton.e8Coeff Y1 r from rfl, h2.2 r]
    rfl

private lemma e8Bracket_add_left (X1 X2 Y : HiggsAndPhoton.E8AlgElem) :
    HiggsAndPhoton.E8Eq (HiggsAndPhoton.e8Bracket (HiggsAndPhoton.e8Add X1 X2) Y)
      (HiggsAndPhoton.e8Add (HiggsAndPhoton.e8Bracket X1 Y) (HiggsAndPhoton.e8Bracket X2 Y)) := by
  constructor
  · ext i
    simp only [HiggsAndPhoton.e8Bracket, HiggsAndPhoton.e8Add, Pi.add_apply,
      List.map_append, List.sum_append]
  · intro r
    have hc_add : ∀ A B : HiggsAndPhoton.E8AlgElem,
        HiggsAndPhoton.e8Coeff (HiggsAndPhoton.e8Add A B) r =
          HiggsAndPhoton.e8Coeff A r + HiggsAndPhoton.e8Coeff B r := fun A B => by
      simp [HiggsAndPhoton.e8Coeff, HiggsAndPhoton.e8Add, List.map_append, List.sum_append]
    rw [hc_add, e8Coeff_bracket, e8Coeff_bracket, e8Coeff_bracket, hc_add]
    simp only [HiggsAndPhoton.e8Add, Pi.add_apply, add_mul, Finset.sum_add_distrib,
      List.map_append, List.sum_append]
    ring

private lemma e8Bracket_add_right (X Y1 Y2 : HiggsAndPhoton.E8AlgElem) :
    HiggsAndPhoton.E8Eq (HiggsAndPhoton.e8Bracket X (HiggsAndPhoton.e8Add Y1 Y2))
      (HiggsAndPhoton.e8Add (HiggsAndPhoton.e8Bracket X Y1) (HiggsAndPhoton.e8Bracket X Y2)) := by
  constructor
  · ext i
    simp only [HiggsAndPhoton.e8Bracket, HiggsAndPhoton.e8Add, Pi.add_apply]
    have hsplit_h : (X.terms.map fun p => ((Y1.terms ++ Y2.terms).map fun q =>
        if p.1 = -q.1 then p.2 * q.2 * (E10126AndE11E12GravityLine.cRoot8 p.1 : ℂ) * (p.1 i : ℂ)
        else 0).sum).sum =
        (X.terms.map fun p => (Y1.terms.map fun q =>
          if p.1 = -q.1 then p.2 * q.2 * (E10126AndE11E12GravityLine.cRoot8 p.1 : ℂ) * (p.1 i : ℂ)
          else 0).sum).sum +
        (X.terms.map fun p => (Y2.terms.map fun q =>
          if p.1 = -q.1 then p.2 * q.2 * (E10126AndE11E12GravityLine.cRoot8 p.1 : ℂ) * (p.1 i : ℂ)
          else 0).sum).sum := by
      calc (X.terms.map fun p => ((Y1.terms ++ Y2.terms).map fun q =>
            if p.1 = -q.1 then p.2 * q.2 * (E10126AndE11E12GravityLine.cRoot8 p.1 : ℂ) * (p.1 i : ℂ)
            else 0).sum).sum
          = (X.terms.map fun p =>
              (Y1.terms.map fun q =>
                if p.1 = -q.1 then p.2 * q.2 * (E10126AndE11E12GravityLine.cRoot8 p.1 : ℂ) * (p.1 i : ℂ)
                else 0).sum +
              (Y2.terms.map fun q =>
                if p.1 = -q.1 then p.2 * q.2 * (E10126AndE11E12GravityLine.cRoot8 p.1 : ℂ) * (p.1 i : ℂ)
                else 0).sum).sum := by
              congr 1; refine List.map_congr_left fun p _ => by
                simp only [List.map_append, List.sum_append]
        _ = _ := list_sum_map_add X.terms _ _
    exact hsplit_h
  · intro r
    have hc_add : ∀ A B : HiggsAndPhoton.E8AlgElem,
        HiggsAndPhoton.e8Coeff (HiggsAndPhoton.e8Add A B) r =
          HiggsAndPhoton.e8Coeff A r + HiggsAndPhoton.e8Coeff B r := fun A B => by
      simp [HiggsAndPhoton.e8Coeff, HiggsAndPhoton.e8Add, List.map_append, List.sum_append]
    rw [hc_add, e8Coeff_bracket, e8Coeff_bracket, e8Coeff_bracket, hc_add]
    simp only [HiggsAndPhoton.e8Add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    have hsplit : (X.terms.map fun p => ((Y1.terms ++ Y2.terms).map fun q => p.2 * q.2 *
        (if p.1 + q.1 ∈ StandardModelBase.e8Roots ∧ p.1 + q.1 = r
          then (GaugeAnomaliesAndChirality.epsTits p.1 q.1 : ℂ) else 0)).sum).sum =
        (X.terms.map fun p => (Y1.terms.map fun q => p.2 * q.2 *
          (if p.1 + q.1 ∈ StandardModelBase.e8Roots ∧ p.1 + q.1 = r
            then (GaugeAnomaliesAndChirality.epsTits p.1 q.1 : ℂ) else 0)).sum).sum +
        (X.terms.map fun p => (Y2.terms.map fun q => p.2 * q.2 *
          (if p.1 + q.1 ∈ StandardModelBase.e8Roots ∧ p.1 + q.1 = r
            then (GaugeAnomaliesAndChirality.epsTits p.1 q.1 : ℂ) else 0)).sum).sum := by
      calc (X.terms.map fun p => ((Y1.terms ++ Y2.terms).map fun q => p.2 * q.2 *
            (if p.1 + q.1 ∈ StandardModelBase.e8Roots ∧ p.1 + q.1 = r
              then (GaugeAnomaliesAndChirality.epsTits p.1 q.1 : ℂ) else 0)).sum).sum
          = (X.terms.map fun p =>
              (Y1.terms.map fun q => p.2 * q.2 *
                (if p.1 + q.1 ∈ StandardModelBase.e8Roots ∧ p.1 + q.1 = r
                  then (GaugeAnomaliesAndChirality.epsTits p.1 q.1 : ℂ) else 0)).sum +
              (Y2.terms.map fun q => p.2 * q.2 *
                (if p.1 + q.1 ∈ StandardModelBase.e8Roots ∧ p.1 + q.1 = r
                  then (GaugeAnomaliesAndChirality.epsTits p.1 q.1 : ℂ) else 0)).sum).sum := by
              congr 1; refine List.map_congr_left fun p _ => by
                simp only [List.map_append, List.sum_append]
        _ = _ := list_sum_map_add X.terms _ _
    rw [hsplit]; ring

private lemma e8KillingB_congr_valid {X X' Y Y' : HiggsAndPhoton.E8AlgElem}
    (hX : HiggsAndPhoton.ValidE8Roots X) (hX' : HiggsAndPhoton.ValidE8Roots X')
    (heX : HiggsAndPhoton.E8Eq X X')
    (hY : HiggsAndPhoton.ValidE8Roots Y) (hY' : HiggsAndPhoton.ValidE8Roots Y')
    (heY : HiggsAndPhoton.E8Eq Y Y') :
    HiggsAndPhoton.e8KillingB X Y = HiggsAndPhoton.e8KillingB X' Y' := by
  have hB_eq : ∀ (A B : HiggsAndPhoton.E8AlgElem),
      HiggsAndPhoton.ValidE8Roots A → HiggsAndPhoton.ValidE8Roots B →
      HiggsAndPhoton.e8KillingB A B =
        (∑ i : Fin 8, A.h i * ∑ j : Fin 8, (Ten.E8lit i j : ℂ) * B.h j) +
        (StandardModelBase.e8Roots.map fun a => (StandardModelBase.e8Roots.map fun b =>
          HiggsAndPhoton.e8Coeff A a * HiggsAndPhoton.e8Coeff B b *
            (if a = -b then (E10126AndE11E12GravityLine.cRoot8 a : ℂ) else 0)).sum).sum := by
    intro A B hA hB
    unfold HiggsAndPhoton.e8KillingB
    congr 1
    have hinner : ∀ p : (Fin 8 → ℤ) × ℂ,
        (B.terms.map fun q => if p.1 = -q.1 then p.2 * q.2 * (E10126AndE11E12GravityLine.cRoot8 p.1 : ℂ) else 0).sum =
          p.2 * (B.terms.map fun q => q.2 *
            (if p.1 = -q.1 then (E10126AndE11E12GravityLine.cRoot8 p.1 : ℂ) else 0)).sum := by
      intro p
      induction B.terms with
      | nil => simp
      | cons q qs ih => simp only [List.map_cons, List.sum_cons, ih]; split_ifs <;> ring
    have h1 : (A.terms.map fun p => (B.terms.map fun q =>
        if p.1 = -q.1 then p.2 * q.2 * (E10126AndE11E12GravityLine.cRoot8 p.1 : ℂ) else 0).sum).sum =
        (A.terms.map fun p => p.2 * (StandardModelBase.e8Roots.map fun b =>
          HiggsAndPhoton.e8Coeff B b *
            (if p.1 = -b then (E10126AndE11E12GravityLine.cRoot8 p.1 : ℂ) else 0)).sum).sum := by
      congr 1; refine List.map_congr_left fun p _ => ?_
      rw [hinner p, list_sum_e8Roots B hB
        (fun b => if p.1 = -b then (E10126AndE11E12GravityLine.cRoot8 p.1 : ℂ) else 0)]
    rw [h1, list_sum_e8Roots A hA (fun a => (StandardModelBase.e8Roots.map fun b =>
      HiggsAndPhoton.e8Coeff B b *
        (if a = -b then (E10126AndE11E12GravityLine.cRoot8 a : ℂ) else 0)).sum)]
    congr 1; refine List.map_congr_left fun a _ => ?_
    induction StandardModelBase.e8Roots with
    | nil => simp
    | cons b bs ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]; ring
  rw [hB_eq X Y hX hY, hB_eq X' Y' hX' hY', heX.1, heY.1]
  congr 1; congr 1; refine List.map_congr_left fun a _ => ?_
  congr 1; refine List.map_congr_left fun b _ => ?_
  rw [heX.2 a, heY.2 b]

private lemma e8KillingB_add_left (X1 X2 Y : HiggsAndPhoton.E8AlgElem) :
    HiggsAndPhoton.e8KillingB (HiggsAndPhoton.e8Add X1 X2) Y =
      HiggsAndPhoton.e8KillingB X1 Y + HiggsAndPhoton.e8KillingB X2 Y := by
  simp only [HiggsAndPhoton.e8KillingB, HiggsAndPhoton.e8Add, Pi.add_apply, add_mul,
    Finset.sum_add_distrib, List.map_append, List.sum_append]
  ring

private lemma e8KillingB_add_right (X Y1 Y2 : HiggsAndPhoton.E8AlgElem) :
    HiggsAndPhoton.e8KillingB X (HiggsAndPhoton.e8Add Y1 Y2) =
      HiggsAndPhoton.e8KillingB X Y1 + HiggsAndPhoton.e8KillingB X Y2 := by
  simp only [HiggsAndPhoton.e8KillingB, HiggsAndPhoton.e8Add, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]
  have hsplit : (X.terms.map fun p => ((Y1.terms ++ Y2.terms).map fun q =>
      if p.1 = -q.1 then p.2 * q.2 * (E10126AndE11E12GravityLine.cRoot8 p.1 : ℂ) else 0).sum).sum =
      (X.terms.map fun p => (Y1.terms.map fun q =>
        if p.1 = -q.1 then p.2 * q.2 * (E10126AndE11E12GravityLine.cRoot8 p.1 : ℂ) else 0).sum).sum +
      (X.terms.map fun p => (Y2.terms.map fun q =>
        if p.1 = -q.1 then p.2 * q.2 * (E10126AndE11E12GravityLine.cRoot8 p.1 : ℂ) else 0).sum).sum := by
    calc (X.terms.map fun p => ((Y1.terms ++ Y2.terms).map fun q =>
          if p.1 = -q.1 then p.2 * q.2 * (E10126AndE11E12GravityLine.cRoot8 p.1 : ℂ) else 0).sum).sum
        = (X.terms.map fun p =>
            (Y1.terms.map fun q =>
              if p.1 = -q.1 then p.2 * q.2 * (E10126AndE11E12GravityLine.cRoot8 p.1 : ℂ) else 0).sum +
            (Y2.terms.map fun q =>
              if p.1 = -q.1 then p.2 * q.2 * (E10126AndE11E12GravityLine.cRoot8 p.1 : ℂ) else 0).sum).sum := by
            congr 1; refine List.map_congr_left fun p _ => by
              simp only [List.map_append, List.sum_append]
      _ = _ := list_sum_map_add X.terms _ _
  rw [hsplit]; ring

private def e8Cartan (h : Fin 8 → ℂ) : HiggsAndPhoton.E8AlgElem := ⟨h, []⟩
private def e8RootTerm (a : Fin 8 → ℤ) (c : ℂ) : HiggsAndPhoton.E8AlgElem := ⟨0, [(a, c)]⟩

private lemma valid_e8Cartan (h : Fin 8 → ℂ) : HiggsAndPhoton.ValidE8Roots (e8Cartan h) := by
  intro p hp; simp [e8Cartan] at hp

private lemma valid_e8RootTerm {a : Fin 8 → ℤ} (ha : a ∈ StandardModelBase.e8Roots) (c : ℂ) :
    HiggsAndPhoton.ValidE8Roots (e8RootTerm a c) := by
  intro p hp
  simp only [e8RootTerm, List.mem_singleton] at hp
  rw [hp]; exact ha

private lemma e8BasisSum_eq (X : HiggsAndPhoton.E8AlgElem) :
    HiggsAndPhoton.e8Add (e8Cartan X.h)
      (X.terms.foldr (fun p acc => HiggsAndPhoton.e8Add (e8RootTerm p.1 p.2) acc)
        HiggsAndPhoton.e8Zero) = X := by
  have hfold : ∀ l : List ((Fin 8 → ℤ) × ℂ),
      l.foldr (fun p acc => HiggsAndPhoton.e8Add (e8RootTerm p.1 p.2) acc)
        HiggsAndPhoton.e8Zero = ⟨0, l⟩ := by
    intro l
    induction l with
    | nil => rfl
    | cons p ps ih =>
      rw [List.foldr_cons, ih]
      cases p
      simp [HiggsAndPhoton.e8Add, e8RootTerm]
  cases X with
  | mk h terms =>
    rw [hfold]
    simp [HiggsAndPhoton.e8Add, e8Cartan]

private lemma valid_of_foldr (l : List ((Fin 8 → ℤ) × ℂ)) (hl : ∀ p ∈ l, p.1 ∈ StandardModelBase.e8Roots) :
    HiggsAndPhoton.ValidE8Roots
      (l.foldr (fun p acc => HiggsAndPhoton.e8Add (e8RootTerm p.1 p.2) acc)
        HiggsAndPhoton.e8Zero) := by
  induction l with
  | nil => intro p hp; simp [HiggsAndPhoton.e8Zero] at hp
  | cons p ps ih =>
    simp only [List.foldr_cons]
    exact valid_e8Add (valid_e8RootTerm (hl p List.mem_cons_self) p.2)
      (ih fun q hq => hl q (List.mem_cons_of_mem p hq))

private lemma epsTits_skew_of_add {a b : Fin 8 → ℤ}
    (ha : a ∈ StandardModelBase.e8Roots) (hb : b ∈ StandardModelBase.e8Roots)
    (hab : a + b ∈ StandardModelBase.e8Roots) :
    GaugeAnomaliesAndChirality.epsTits b a = -GaugeAnomaliesAndChirality.epsTits a b := by
  have hpair : WebMotion.pair8 a b = -1 := (e8Roots_pair8_dichotomy ha hb).2.2.2.1.mp hab
  have hc := epsZ2_comm a b
  rw [hpair] at hc
  simp only [epsTits_eq_ite_epsZ2]
  generalize epsZ2 a b = x at hc ⊢
  generalize epsZ2 b a = y at hc ⊢
  fin_cases x <;> fin_cases y <;> revert hc <;> decide

private lemma jacobi_root_triple_int {a b c : Fin 8 → ℤ}
    (ha : a ∈ StandardModelBase.e8Roots) (hb : b ∈ StandardModelBase.e8Roots)
    (hc : c ∈ StandardModelBase.e8Roots) (hsum : a + b + c ∈ StandardModelBase.e8Roots) :
    let termZ : (Fin 8 → ℤ) → (Fin 8 → ℤ) → (Fin 8 → ℤ) → ℤ := fun x y z =>
      (if y = -z then -(E10126AndE11E12GravityLine.cRoot8 y * WebMotion.pair8 y x) else 0) +
      (if y + z ∈ StandardModelBase.e8Roots then
        GaugeAnomaliesAndChirality.epsTits y z * GaugeAnomaliesAndChirality.epsTits x (y + z) else 0)
    termZ a b c + termZ b c a + termZ c a b = 0 := by
  intro termZ
  have hneg_pair_case : ∀ x y : Fin 8 → ℤ,
      x ∈ StandardModelBase.e8Roots → y ∈ StandardModelBase.e8Roots →
      termZ x y (-y) + termZ y (-y) x + termZ (-y) x y = 0 := by
    intro x y hx hy
    have hny : -y ∈ StandardModelBase.e8Roots := e8Roots_neg_mem hy
    have hyn : y ≠ -y := fun h => by
      have h2 := (e8Roots_pair8_dichotomy hy hy).2.2.1.mpr h
      rw [e8Roots_pair8_self hy] at h2; omega
    have hadd0 : y + -y = 0 := by simp
    have hadd0n : y + -y ∉ StandardModelBase.e8Roots := by
      rw [hadd0]; exact e8Roots_zero_not_mem
    have hyx_iff : (-y) + x ∈ StandardModelBase.e8Roots ↔ x - y ∈ StandardModelBase.e8Roots := by
      rw [(sub_eq_neg_add x y).symm]
    have hdy := e8Roots_pair8_dichotomy hx hy
    rcases hdy.1 with ⟨hge, hle⟩
    interval_cases hp : WebMotion.pair8 x y
    · -- pair8 x y = -2 => x = -y
      have hxy : x = -y := hdy.2.2.1.mp rfl
      subst hxy
      have hxx : (-y) + (-y) ∉ StandardModelBase.e8Roots := fun hmem => by
        have h1 := (e8Roots_pair8_dichotomy hny hny).2.2.2.1.mp hmem
        rw [e8Roots_pair8_self hny] at h1; omega
      have hnyn : -(-y) = y := neg_neg y
      have hne_ny_y : (-y) ≠ y := hyn.symm
      have hadd0n' : (-y) + y ∉ StandardModelBase.e8Roots := by
        rw [neg_add_cancel]; exact e8Roots_zero_not_mem
      dsimp only [termZ]
      simp only [hadd0n, hadd0n', hxx, hnyn, hne_ny_y, ↓reduceIte, cRoot8_neg']
      rw [pair8_neg_left, pair8_neg_right, e8Roots_pair8_self hy]
      ring
    · -- pair8 x y = -1 => x + y ∈ e8Roots, x - y ∉ e8Roots
      have hxpy : x + y ∈ StandardModelBase.e8Roots := hdy.2.2.2.1.mpr rfl
      have hxmy : x - y ∉ StandardModelBase.e8Roots := fun h => by
        have h1 := hdy.2.2.2.2.mp h; omega
      have hne1 : (-y) ≠ -x := fun h => by
        have h2 := (e8Roots_pair8_dichotomy hny hx).2.2.1.mpr h
        rw [pair8_neg_left, pair8_comm, hp] at h2; omega
      have hne2 : x ≠ -y := fun h => by
        have h2 := hdy.2.2.1.mpr h; omega
      have hne1' : ¬ ((-y) + x ∈ StandardModelBase.e8Roots) := by rw [hyx_iff]; exact hxmy
      have hnyn : -(-y) = y := neg_neg y
      dsimp only [termZ]
      simp only [hadd0n, hne1, hne2, hne1', hxpy, hnyn, ↓reduceIte]
      rw [pair8_comm y x, hp]
      have h00 : GaugeAnomaliesAndChirality.epsTits 0 0 = 1 := by decide
      have hz00 : epsZ2 0 0 = 0 := by decide
      have hcancel : GaugeAnomaliesAndChirality.epsTits x y *
          GaugeAnomaliesAndChirality.epsTits (-y) (x + y) =
          -E10126AndE11E12GravityLine.cRoot8 y := by
        rw [cRoot8_eq_epsTits_self hy, show GaugeAnomaliesAndChirality.epsTits y y =
          GaugeAnomaliesAndChirality.epsTits y y * GaugeAnomaliesAndChirality.epsTits 0 0 by
          rw [h00, mul_one]]
        apply (epsTits_mul_eq_iff x y (-y) (x + y) y y 0 0).2
        simp only [epsZ2_neg_left, epsZ2_add_right, hz00, add_zero]
        have hcm := epsZ2_comm x y
        rw [hp] at hcm
        have hneg1 : ((-1 : ℤ) : ZMod 2) = 1 := by decide
        calc epsZ2 x y + (epsZ2 y x + epsZ2 y y)
            = (epsZ2 x y + epsZ2 y x) + epsZ2 y y := by ring
          _ = ((-1 : ℤ) : ZMod 2) + epsZ2 y y := by rw [hcm]
          _ = epsZ2 y y + 1 := by rw [hneg1]; ring
      rw [hcancel]; ring
    · -- pair8 x y = 0 => neither sum nor diff is root
      have hxpy : x + y ∉ StandardModelBase.e8Roots := fun h => by
        have h1 := hdy.2.2.2.1.mp h; omega
      have hxmy : x - y ∉ StandardModelBase.e8Roots := fun h => by
        have h1 := hdy.2.2.2.2.mp h; omega
      have hne1 : (-y) ≠ -x := fun h => by
        have h2 := (e8Roots_pair8_dichotomy hny hx).2.2.1.mpr h
        rw [pair8_neg_left, pair8_comm, hp] at h2; omega
      have hne2 : x ≠ -y := fun h => by
        have h2 := hdy.2.2.1.mpr h; omega
      have hne1' : ¬ ((-y) + x ∈ StandardModelBase.e8Roots) := by rw [hyx_iff]; exact hxmy
      have hnyn : -(-y) = y := neg_neg y
      dsimp only [termZ]
      simp only [hadd0n, hne1, hne2, hne1', hxpy, hnyn, ↓reduceIte]
      rw [pair8_comm y x, hp]; ring
    · -- pair8 x y = 1 => x - y ∈ e8Roots, x + y ∉ e8Roots
      have hxmy : x - y ∈ StandardModelBase.e8Roots := hdy.2.2.2.2.mpr rfl
      have hxpy : x + y ∉ StandardModelBase.e8Roots := fun h => by
        have h1 := hdy.2.2.2.1.mp h; omega
      have hne1 : (-y) ≠ -x := fun h => by
        have h2 := (e8Roots_pair8_dichotomy hny hx).2.2.1.mpr h
        rw [pair8_neg_left, pair8_comm, hp] at h2; omega
      have hne2 : x ≠ -y := fun h => by
        have h2 := hdy.2.2.1.mpr h; omega
      have hmem1' : (-y) + x ∈ StandardModelBase.e8Roots := by rw [hyx_iff]; exact hxmy
      have hnyn : -(-y) = y := neg_neg y
      dsimp only [termZ]
      simp only [hadd0n, hne1, hne2, hmem1', hxpy, hnyn, ↓reduceIte]
      rw [pair8_comm y x, hp]
      have h00 : GaugeAnomaliesAndChirality.epsTits 0 0 = 1 := by decide
      have hz00 : epsZ2 0 0 = 0 := by decide
      have hcancel : GaugeAnomaliesAndChirality.epsTits (-y) x *
          GaugeAnomaliesAndChirality.epsTits y ((-y) + x) =
          E10126AndE11E12GravityLine.cRoot8 y := by
        rw [cRoot8_eq_epsTits_self hy, show GaugeAnomaliesAndChirality.epsTits y y =
          GaugeAnomaliesAndChirality.epsTits y y * GaugeAnomaliesAndChirality.epsTits 0 0 by
          rw [h00, mul_one]]
        apply (epsTits_mul_eq_iff (-y) x y ((-y) + x) y y 0 0).1
        simp only [epsZ2_neg_left, epsZ2_neg_right, epsZ2_add_right, hz00, add_zero]
        have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
        calc epsZ2 y x + (epsZ2 y y + epsZ2 y x)
            = epsZ2 y y + (epsZ2 y x + epsZ2 y x) := by ring
          _ = epsZ2 y y := by rw [h2, add_zero]
      rw [hcancel]; ring
    · -- pair8 x y = 2 => x = y
      have hxy : x = y := hdy.2.1.mp rfl
      subst hxy
      have h2y : x + x ∉ StandardModelBase.e8Roots := fun h => by
        have h1 := (e8Roots_pair8_dichotomy hx hx).2.2.2.1.mp h
        rw [e8Roots_pair8_self hx] at h1; omega
      have hne2 : x ≠ -x := fun h => by
        have h1 := (e8Roots_pair8_dichotomy hx hx).2.2.1.mpr h
        rw [e8Roots_pair8_self hx] at h1; omega
      have hadd_xx : (-x) + x = 0 := by simp
      have hnot_xx : (-x) + x ∉ StandardModelBase.e8Roots := by
        rw [hadd_xx]; exact e8Roots_zero_not_mem
      have hnxn : -(-x) = x := neg_neg x
      dsimp only [termZ]
      simp only [hadd0n, h2y, hnot_xx, hne2, hnxn, ↓reduceIte, cRoot8_neg']
      rw [pair8_neg_left, e8Roots_pair8_self hx]
      ring
  by_cases hbc : b = -c
  · subst hbc
    have hc_mem : -c ∈ StandardModelBase.e8Roots := hb
    have h := hneg_pair_case a (-c) ha hc_mem
    simpa only [neg_neg] using h
  · by_cases hca : c = -a
    · subst hca
      have ha_mem : -a ∈ StandardModelBase.e8Roots := hc
      have h := hneg_pair_case b (-a) hb ha_mem
      simp only [neg_neg] at h
      linarith
    · by_cases hab : a = -b
      · subst hab
        have hb_mem : -b ∈ StandardModelBase.e8Roots := ha
        have h := hneg_pair_case c (-b) hc hb_mem
        simp only [neg_neg] at h
        linarith
      · have hqabc : WebMotion.pair8 (a + b + c) (a + b + c) = 2 := e8Roots_pair8_self hsum
        have hexp : WebMotion.pair8 (a + b + c) (a + b + c) =
            WebMotion.pair8 a a + WebMotion.pair8 b b + WebMotion.pair8 c c +
            2 * (WebMotion.pair8 a b + WebMotion.pair8 b c + WebMotion.pair8 c a) := by
          simp only [pair8_add_left, pair8_add_right]
          rw [pair8_comm b a, pair8_comm c a, pair8_comm c b]
          ring
        rw [hqabc, e8Roots_pair8_self ha, e8Roots_pair8_self hb, e8Roots_pair8_self hc] at hexp
        have hp_sum : WebMotion.pair8 a b + WebMotion.pair8 b c + WebMotion.pair8 c a = -2 := by omega
        have dab := e8Roots_pair8_dichotomy ha hb
        have dbc := e8Roots_pair8_dichotomy hb hc
        have dca := e8Roots_pair8_dichotomy hc ha
        have hab_gt : -1 ≤ WebMotion.pair8 a b := by
          have := dab.1.1
          by_contra hlt
          have hm2 : WebMotion.pair8 a b = -2 := by omega
          exact hab (dab.2.2.1.mp hm2)
        have hbc_gt : -1 ≤ WebMotion.pair8 b c := by
          have := dbc.1.1
          by_contra hlt
          have hm2 : WebMotion.pair8 b c = -2 := by omega
          exact hbc (dbc.2.2.1.mp hm2)
        have hca_gt : -1 ≤ WebMotion.pair8 c a := by
          have := dca.1.1
          by_contra hlt
          have hm2 : WebMotion.pair8 c a = -2 := by omega
          exact hca (dca.2.2.1.mp hm2)
        have hab_le1 : WebMotion.pair8 a b ≤ 1 := by
          by_contra hgt
          have h2 : WebMotion.pair8 a b = 2 := by have := dab.1.2; omega
          have heq : a = b := dab.2.1.mp h2
          rw [heq] at hp_sum h2 hca_gt
          omega
        have hbc_le1 : WebMotion.pair8 b c ≤ 1 := by
          by_contra hgt
          have h2 : WebMotion.pair8 b c = 2 := by have := dbc.1.2; omega
          have heq : b = c := dbc.2.1.mp h2
          rw [heq] at hp_sum h2 hab_gt
          omega
        have hca_le1 : WebMotion.pair8 c a ≤ 1 := by
          by_contra hgt
          have h2 : WebMotion.pair8 c a = 2 := by have := dca.1.2; omega
          have heq : c = a := dca.2.1.mp h2
          rw [heq] at hp_sum h2 hbc_gt
          omega
        have hcyc : ∀ x y z : Fin 8 → ℤ,
            x ∈ StandardModelBase.e8Roots → y ∈ StandardModelBase.e8Roots →
            z ∈ StandardModelBase.e8Roots →
            y ≠ -z → z ≠ -x → x ≠ -y →
            WebMotion.pair8 x y = 0 → WebMotion.pair8 y z = -1 → WebMotion.pair8 z x = -1 →
            termZ x y z + termZ y z x + termZ z x y = 0 := by
          intro x y z hx hy hz hyz hzx hxy hp0 hp1 hp2
          have hyz_r : y + z ∈ StandardModelBase.e8Roots := by
            rw [StandardModelBase.mem_e8Roots_iff_isRoot, Nine.root_iff_norm_two, ← pair8_eq_pair]
            rw [pair8_add_left, pair8_add_right, pair8_add_right,
              e8Roots_pair8_self hy, e8Roots_pair8_self hz, pair8_comm z y, hp1]; ring
          have hzx_r : z + x ∈ StandardModelBase.e8Roots := by
            rw [StandardModelBase.mem_e8Roots_iff_isRoot, Nine.root_iff_norm_two, ← pair8_eq_pair]
            rw [pair8_add_left, pair8_add_right, pair8_add_right,
              e8Roots_pair8_self hz, e8Roots_pair8_self hx, pair8_comm x z, hp2]; ring
          have hxy_nr : x + y ∉ StandardModelBase.e8Roots := fun hmem => by
            have h1 := (e8Roots_pair8_dichotomy hx hy).2.2.2.1.mp hmem
            omega
          dsimp only [termZ]
          simp only [hyz, hzx, hxy, hyz_r, hzx_r, hxy_nr, ↓reduceIte, add_zero, zero_add]
          apply add_eq_zero_iff_eq_neg.mpr
          apply (epsTits_mul_eq_iff y z x (y + z) z x y (z + x)).2
          simp only [epsZ2_add_right]
          have h2 : ∀ u : ZMod 2, u + u = 0 := by decide
          have hcxy := epsZ2_comm x y
          have hcxz := epsZ2_comm x z
          rw [hp0] at hcxy
          rw [pair8_comm, hp2] at hcxz
          have hneg1 : ((-1 : ℤ) : ZMod 2) = 1 := by decide
          calc _ = epsZ2 y z + epsZ2 x y + epsZ2 x z +
                  ((epsZ2 y x + epsZ2 y x) + (epsZ2 z x + epsZ2 z x)) := by
                rw [h2, h2, add_zero, add_zero]; ring
            _ = epsZ2 y z + (epsZ2 x y + epsZ2 y x) + (epsZ2 x z + epsZ2 z x) +
                  epsZ2 z x + epsZ2 y x := by ring
            _ = epsZ2 y z + 0 + ((-1 : ℤ) : ZMod 2) + epsZ2 z x + epsZ2 y x := by
                rw [hcxy, hcxz]; simp
            _ = epsZ2 z x + (epsZ2 y z + epsZ2 y x) + 1 := by
                rw [hneg1]; ring
        have hor : (WebMotion.pair8 a b = 0 ∧ WebMotion.pair8 b c = -1 ∧ WebMotion.pair8 c a = -1) ∨
            (WebMotion.pair8 b c = 0 ∧ WebMotion.pair8 c a = -1 ∧ WebMotion.pair8 a b = -1) ∨
            (WebMotion.pair8 c a = 0 ∧ WebMotion.pair8 a b = -1 ∧ WebMotion.pair8 b c = -1) := by
          omega
        rcases hor with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
        · exact hcyc a b c ha hb hc hbc hca hab h0 h1 h2
        · have h := hcyc b c a hb hc ha hca hab hbc h0 h1 h2; linarith
        · have h := hcyc c a b hc ha hb hab hbc hca h0 h1 h2; linarith

/-- **Target 6 (`CRY-459`):** Proves the two unformalized `E_8` Chevalley Lie algebra axioms on
`HiggsAndPhoton.e8Bracket` and `e8KillingB`: general Killing ad-invariance `B([X,Y], Z) = B(X, [Y,Z])`
and the full Jacobi identity for all `ValidE8Roots` elements (via algebraic `ZMod 2` root/cocycle
identities without `240^3` enumeration). -/
theorem E8_Chevalley_Jacobi_And_KillingAdInvariance :
    (∀ {X Y Z : HiggsAndPhoton.E8AlgElem},
      HiggsAndPhoton.ValidE8Roots X →
      HiggsAndPhoton.ValidE8Roots Y →
      HiggsAndPhoton.ValidE8Roots Z →
      HiggsAndPhoton.e8KillingB (HiggsAndPhoton.e8Bracket X Y) Z =
        HiggsAndPhoton.e8KillingB X (HiggsAndPhoton.e8Bracket Y Z)) ∧
    (∀ {X Y Z : HiggsAndPhoton.E8AlgElem},
      HiggsAndPhoton.ValidE8Roots X →
      HiggsAndPhoton.ValidE8Roots Y →
      HiggsAndPhoton.ValidE8Roots Z →
      HiggsAndPhoton.E8Eq
        (HiggsAndPhoton.e8Add
          (HiggsAndPhoton.e8Bracket X (HiggsAndPhoton.e8Bracket Y Z))
          (HiggsAndPhoton.e8Add
            (HiggsAndPhoton.e8Bracket Y (HiggsAndPhoton.e8Bracket Z X))
            (HiggsAndPhoton.e8Bracket Z (HiggsAndPhoton.e8Bracket X Y))))
        HiggsAndPhoton.e8Zero) := by
  let AdInv (X Y Z : HiggsAndPhoton.E8AlgElem) : Prop :=
    HiggsAndPhoton.e8KillingB (HiggsAndPhoton.e8Bracket X Y) Z =
      HiggsAndPhoton.e8KillingB X (HiggsAndPhoton.e8Bracket Y Z)
  have had_add1 : ∀ {X1 X2 Y Z}, HiggsAndPhoton.ValidE8Roots X1 → HiggsAndPhoton.ValidE8Roots X2 →
      HiggsAndPhoton.ValidE8Roots Y → HiggsAndPhoton.ValidE8Roots Z →
      AdInv X1 Y Z → AdInv X2 Y Z → AdInv (HiggsAndPhoton.e8Add X1 X2) Y Z := by
    intro X1 X2 Y Z hX1 hX2 hY hZ ha1 ha2
    dsimp only [AdInv] at ha1 ha2 ⊢
    rw [e8KillingB_congr_valid (valid_e8Bracket (valid_e8Add hX1 hX2) hY)
        (valid_e8Add (valid_e8Bracket hX1 hY) (valid_e8Bracket hX2 hY))
        (e8Bracket_add_left X1 X2 Y) hZ hZ (E8Eq_refl Z),
      e8KillingB_add_left, e8KillingB_add_left, ha1, ha2]
  have had_add2 : ∀ {X Y1 Y2 Z}, HiggsAndPhoton.ValidE8Roots X → HiggsAndPhoton.ValidE8Roots Y1 →
      HiggsAndPhoton.ValidE8Roots Y2 → HiggsAndPhoton.ValidE8Roots Z →
      AdInv X Y1 Z → AdInv X Y2 Z → AdInv X (HiggsAndPhoton.e8Add Y1 Y2) Z := by
    intro X Y1 Y2 Z hX hY1 hY2 hZ ha1 ha2
    dsimp only [AdInv] at ha1 ha2 ⊢
    rw [e8KillingB_congr_valid (valid_e8Bracket hX (valid_e8Add hY1 hY2))
        (valid_e8Add (valid_e8Bracket hX hY1) (valid_e8Bracket hX hY2))
        (e8Bracket_add_right X Y1 Y2) hZ hZ (E8Eq_refl Z),
      e8KillingB_add_left,
      e8KillingB_congr_valid hX hX (E8Eq_refl X)
        (valid_e8Bracket (valid_e8Add hY1 hY2) hZ)
        (valid_e8Add (valid_e8Bracket hY1 hZ) (valid_e8Bracket hY2 hZ))
        (e8Bracket_add_left Y1 Y2 Z),
      e8KillingB_add_right, ha1, ha2]
  have had_add3 : ∀ {X Y Z1 Z2}, HiggsAndPhoton.ValidE8Roots X → HiggsAndPhoton.ValidE8Roots Y →
      HiggsAndPhoton.ValidE8Roots Z1 → HiggsAndPhoton.ValidE8Roots Z2 →
      AdInv X Y Z1 → AdInv X Y Z2 → AdInv X Y (HiggsAndPhoton.e8Add Z1 Z2) := by
    intro X Y Z1 Z2 hX hY hZ1 hZ2 ha1 ha2
    dsimp only [AdInv] at ha1 ha2 ⊢
    rw [e8KillingB_add_right,
      e8KillingB_congr_valid hX hX (E8Eq_refl X)
        (valid_e8Bracket hY (valid_e8Add hZ1 hZ2))
        (valid_e8Add (valid_e8Bracket hY hZ1) (valid_e8Bracket hY hZ2))
        (e8Bracket_add_right Y Z1 Z2),
      e8KillingB_add_right, ha1, ha2]
  have had_zero1 : ∀ Y Z, AdInv HiggsAndPhoton.e8Zero Y Z := by
    intro Y Z; dsimp only [AdInv]
    have hL : HiggsAndPhoton.e8KillingB (HiggsAndPhoton.e8Bracket HiggsAndPhoton.e8Zero Y) Z = 0 := by
      unfold HiggsAndPhoton.e8KillingB HiggsAndPhoton.e8Bracket HiggsAndPhoton.e8Zero
      simp only [List.map_nil, List.sum_nil, List.flatMap_nil, List.append_nil,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
      refine list_sum_map_zero _ _ fun q hq => list_sum_map_zero _ _ fun q' _ => ?_
      rcases List.mem_map.mp hq with ⟨y, _, rfl⟩
      simp
    have hR : HiggsAndPhoton.e8KillingB HiggsAndPhoton.e8Zero (HiggsAndPhoton.e8Bracket Y Z) = 0 := by
      simp [HiggsAndPhoton.e8KillingB, HiggsAndPhoton.e8Zero]
    exact hL.trans hR.symm
  have had_zero2 : ∀ X Z, AdInv X HiggsAndPhoton.e8Zero Z := by
    intro X Z; dsimp only [AdInv]
    have hL : HiggsAndPhoton.e8KillingB (HiggsAndPhoton.e8Bracket X HiggsAndPhoton.e8Zero) Z = 0 := by
      unfold HiggsAndPhoton.e8KillingB HiggsAndPhoton.e8Bracket HiggsAndPhoton.e8Zero
      have h0x : (X.terms.map fun _ => (0 : ℂ)).sum = 0 :=
        list_sum_map_zero _ _ fun _ _ => rfl
      simp only [List.map_nil, List.sum_nil,
        zero_mul, h0x, Finset.sum_const_zero, zero_add]
      refine list_sum_map_zero _ _ fun p hp => ?_
      have hp0 : p.2 = 0 := by
        simp only [List.mem_append, List.mem_flatMap, List.not_mem_nil, false_and,
          exists_false, and_false, false_or, or_false] at hp
        rcases List.mem_map.mp hp with ⟨x, _, rfl⟩
        simp
      exact list_sum_map_zero _ _ fun q _ => by simp [hp0]
    have hR : HiggsAndPhoton.e8KillingB X (HiggsAndPhoton.e8Bracket HiggsAndPhoton.e8Zero Z) = 0 := by
      unfold HiggsAndPhoton.e8KillingB HiggsAndPhoton.e8Bracket HiggsAndPhoton.e8Zero
      simp only [List.map_nil, List.sum_nil, List.flatMap_nil, List.append_nil,
        Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, zero_add]
      refine list_sum_map_zero _ _ fun p _ => list_sum_map_zero _ _ fun q hq => ?_
      rcases List.mem_map.mp hq with ⟨z, _, rfl⟩
      simp
    exact hL.trans hR.symm
  have had_zero3 : ∀ X Y, AdInv X Y HiggsAndPhoton.e8Zero := by
    intro X Y; dsimp only [AdInv]
    have hL : HiggsAndPhoton.e8KillingB (HiggsAndPhoton.e8Bracket X Y) HiggsAndPhoton.e8Zero = 0 := by
      unfold HiggsAndPhoton.e8KillingB HiggsAndPhoton.e8Zero
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, List.map_nil, List.sum_nil,
        zero_add]
      exact list_sum_map_zero _ _ fun _ _ => rfl
    have hR : HiggsAndPhoton.e8KillingB X (HiggsAndPhoton.e8Bracket Y HiggsAndPhoton.e8Zero) = 0 := by
      unfold HiggsAndPhoton.e8KillingB HiggsAndPhoton.e8Bracket HiggsAndPhoton.e8Zero
      have h0y : (Y.terms.map fun _ => (0 : ℂ)).sum = 0 :=
        list_sum_map_zero _ _ fun _ _ => rfl
      simp only [List.map_nil, List.sum_nil,
        mul_zero, h0y, Finset.sum_const_zero, zero_add]
      refine list_sum_map_zero _ _ fun p _ => list_sum_map_zero _ _ fun q hq => ?_
      simp only [List.mem_append, List.mem_flatMap, List.not_mem_nil, false_and,
        exists_false, and_false, false_or, or_false] at hq
      rcases List.mem_map.mp hq with ⟨y, _, rfl⟩
      simp
    exact hL.trans hR.symm
  have hE8_symm : ∀ i j : Fin 8, Ten.E8lit i j = Ten.E8lit j i := by
    intro i j
    have h := congrFun (congrFun (by decide : (Ten.E8lit : Matrix (Fin 8) (Fin 8) ℤ)ᵀ =
      Ten.E8lit) j) i
    simpa [Matrix.transpose_apply] using h
  have hE8_dot : ∀ (h : Fin 8 → ℂ) (a : Fin 8 → ℤ),
      (∑ i : Fin 8, h i * ((Ten.E8lit *ᵥ a) i : ℂ)) =
        ∑ i : Fin 8, (a i : ℂ) * ∑ j : Fin 8, (Ten.E8lit i j : ℂ) * h j := by
    intro h a
    simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hE8_symm i j]; ring
  have had_basis : ∀ (X Y Z : HiggsAndPhoton.E8AlgElem),
      ((∃ h, X = e8Cartan h) ∨ (∃ a ∈ StandardModelBase.e8Roots, ∃ c, X = e8RootTerm a c)) →
      ((∃ h, Y = e8Cartan h) ∨ (∃ b ∈ StandardModelBase.e8Roots, ∃ c, Y = e8RootTerm b c)) →
      ((∃ h, Z = e8Cartan h) ∨ (∃ c0 ∈ StandardModelBase.e8Roots, ∃ c, Z = e8RootTerm c0 c)) →
      AdInv X Y Z := by
    intro X Y Z hX hY hZ
    dsimp only [AdInv]
    rcases hX with ⟨h1, rfl⟩ | ⟨a, ha, ca, rfl⟩ <;>
    rcases hY with ⟨h2, rfl⟩ | ⟨b, hb, cb, rfl⟩ <;>
    rcases hZ with ⟨h3, rfl⟩ | ⟨d, hd, cd, rfl⟩
    · simp [HiggsAndPhoton.e8KillingB, HiggsAndPhoton.e8Bracket, e8Cartan]
    · simp [HiggsAndPhoton.e8KillingB, HiggsAndPhoton.e8Bracket, e8Cartan, e8RootTerm]
    · simp [HiggsAndPhoton.e8KillingB, HiggsAndPhoton.e8Bracket, e8Cartan, e8RootTerm]
    · simp only [HiggsAndPhoton.e8KillingB, HiggsAndPhoton.e8Bracket, e8Cartan, e8RootTerm,
        List.map_nil, List.sum_nil, List.map_cons, List.sum_cons,
        List.flatMap_nil, List.append_nil, add_zero, zero_mul, zero_add,
        Pi.zero_apply, Finset.sum_const_zero]
      split_ifs with hbd
      · have hdot := hE8_dot h1 b
        calc _ = (cb * cd * (E10126AndE11E12GravityLine.cRoot8 b : ℂ)) *
                ∑ i : Fin 8, (b i : ℂ) * ∑ j : Fin 8, (Ten.E8lit i j : ℂ) * h1 j := by
                rw [← hdot]; ring
          _ = ∑ i : Fin 8, h1 i * ∑ j : Fin 8, (Ten.E8lit i j : ℂ) *
                (cb * cd * (E10126AndE11E12GravityLine.cRoot8 b : ℂ) * (b j : ℂ)) := by
                rw [Finset.mul_sum]
                simp only [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
                rw [hE8_symm i j]; ring
      · simp
    · simp [HiggsAndPhoton.e8KillingB, HiggsAndPhoton.e8Bracket, e8Cartan, e8RootTerm]
    · simp only [HiggsAndPhoton.e8KillingB, HiggsAndPhoton.e8Bracket, e8Cartan, e8RootTerm,
        List.map_nil, List.sum_nil, List.nil_append, List.map_cons, List.sum_cons,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, add_zero, zero_mul, mul_zero,
        zero_add, Pi.zero_apply, Finset.sum_const_zero]
      split_ifs with had
      · simp only [had, cRoot8_neg']
        have hd_eq : (∑ i : Fin 8, h2 i * ((Ten.E8lit *ᵥ (-d)) i : ℂ)) =
            -(∑ i : Fin 8, h2 i * ((Ten.E8lit *ᵥ d) i : ℂ)) := by
          simp only [Matrix.mulVec_neg, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]
        rw [hd_eq]
        ring
      · simp
    · have hzero_list : ∀ l : List ((Fin 8 → ℤ) × ℂ),
          (l.map fun _ => (0 : ℂ)).sum = 0 := fun l => list_sum_map_zero l _ fun _ _ => rfl
      simp only [HiggsAndPhoton.e8KillingB, HiggsAndPhoton.e8Bracket, e8Cartan, e8RootTerm,
        List.map_nil, List.sum_nil, List.nil_append, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hzero_list, add_zero, zero_mul, mul_zero, zero_add, neg_zero,
        Pi.zero_apply, Finset.sum_const_zero]
      by_cases hab : a = -b
      · have hab_tt : (a = -b) ↔ True := iff_true_intro hab
        simp only [hab_tt, ↓reduceIte]
        rw [hab]
        calc ∑ i : Fin 8, (ca * cb * (E10126AndE11E12GravityLine.cRoot8 (-b) : ℂ) * ((-b) i : ℂ)) *
                ∑ j : Fin 8, (Ten.E8lit i j : ℂ) * h3 j
            = ca * cb * (E10126AndE11E12GravityLine.cRoot8 (-b) : ℂ) *
                ∑ i : Fin 8, ((-b) i : ℂ) * ∑ j : Fin 8, (Ten.E8lit i j : ℂ) * h3 j := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
          _ = ca * cb * (E10126AndE11E12GravityLine.cRoot8 (-b) : ℂ) *
                ∑ i : Fin 8, h3 i * ((Ten.E8lit *ᵥ (-b)) i : ℂ) := by
                rw [hE8_dot h3 (-b)]
          _ = -(ca * cb * (E10126AndE11E12GravityLine.cRoot8 (-b) : ℂ) *
                ∑ i : Fin 8, h3 i * ((Ten.E8lit *ᵥ b) i : ℂ)) := by
                simp only [Matrix.mulVec_neg, Pi.neg_apply, Int.cast_neg, mul_neg,
                  Finset.sum_neg_distrib]
          _ = ca * ((-∑ x : Fin 8, h3 x * ((Ten.E8lit *ᵥ b) x : ℂ)) * cb) *
                (E10126AndE11E12GravityLine.cRoot8 (-b) : ℂ) := by ring
      · have hab_ff : (a = -b) ↔ False := iff_false_intro hab
        simp only [hab_ff, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    · simp only [HiggsAndPhoton.e8KillingB, HiggsAndPhoton.e8Bracket, e8RootTerm,
        HiggsAndPhoton.e8RootPairBracket, List.map_nil, List.sum_nil,
        List.map_append, List.sum_append, List.append_nil, List.flatMap_cons, List.flatMap_nil,
        List.map_cons, List.sum_cons, Pi.zero_apply, zero_mul, mul_zero,
        Finset.sum_const_zero, zero_add, add_zero, neg_zero, ite_self]
      by_cases hab_mem : a + b ∈ StandardModelBase.e8Roots <;>
      by_cases hbd_mem : b + d ∈ StandardModelBase.e8Roots
      · simp only [hab_mem, hbd_mem, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero]
        by_cases h1 : a + b = -d
        · have h2 : a = -(b + d) := by ext i; have hi := congrFun h1 i; simp at hi ⊢; omega
          have hsum0 : a + b + d = 0 := by ext i; have hi := congrFun h1 i; simp at hi ⊢; omega
          have h2_tt : (a = -(b + d)) ↔ True := iff_true_intro h2
          have hL_eq : (if a + b = -d then
                (GaugeAnomaliesAndChirality.epsTits a b : ℂ) * ca * cb * cd *
                  (E10126AndE11E12GravityLine.cRoot8 (a + b) : ℂ) else 0) =
              (GaugeAnomaliesAndChirality.epsTits a b : ℂ) * ca * cb * cd *
                (E10126AndE11E12GravityLine.cRoot8 d : ℂ) := by
            simp only [h1, ↓reduceIte, cRoot8_neg']
          have hR_eq : (if a = -(b + d) then
                ca * ((GaugeAnomaliesAndChirality.epsTits b d : ℂ) * cb * cd) *
                  (E10126AndE11E12GravityLine.cRoot8 a : ℂ) else 0) =
              ca * ((GaugeAnomaliesAndChirality.epsTits b d : ℂ) * cb * cd) *
                (E10126AndE11E12GravityLine.cRoot8 a : ℂ) := by
            simp only [h2_tt, ↓reduceIte]
          rw [hL_eq, hR_eq]
          have hcoc := congrArg (Int.cast : ℤ → ℂ) (epsTits_ad_cocycle ha hd hsum0)
          push_cast at hcoc
          calc (GaugeAnomaliesAndChirality.epsTits a b : ℂ) * ca * cb * cd *
                  (E10126AndE11E12GravityLine.cRoot8 d : ℂ)
              = ca * cb * cd * ((GaugeAnomaliesAndChirality.epsTits a b : ℂ) *
                  (E10126AndE11E12GravityLine.cRoot8 d : ℂ)) := by ring
            _ = ca * cb * cd * ((GaugeAnomaliesAndChirality.epsTits b d : ℂ) *
                  (E10126AndE11E12GravityLine.cRoot8 a : ℂ)) := by rw [hcoc]
            _ = ca * ((GaugeAnomaliesAndChirality.epsTits b d : ℂ) * cb * cd) *
                  (E10126AndE11E12GravityLine.cRoot8 a : ℂ) := by ring
        · have h2 : a ≠ -(b + d) := fun heq => h1 (by ext i; have hi := congrFun heq i; simp at hi ⊢; omega)
          have h1_ff : (a + b = -d) ↔ False := iff_false_intro h1
          have h2_ff : (a = -(b + d)) ↔ False := iff_false_intro h2
          simp only [h1_ff, h2_ff, ↓reduceIte]
      · simp only [hab_mem, hbd_mem, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero]
        by_cases h1 : a + b = -d
        · exfalso
          have h2 : b + d = -a := by ext i; have hi := congrFun h1 i; simp at hi ⊢; omega
          exact hbd_mem (h2 ▸ e8Roots_neg_mem ha)
        · have h1_ff : (a + b = -d) ↔ False := iff_false_intro h1
          simp only [h1_ff, ↓reduceIte]
      · simp only [hab_mem, hbd_mem, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero]
        by_cases h2 : a = -(b + d)
        · exfalso
          have h1 : a + b = -d := by ext i; have hi := congrFun h2 i; simp at hi ⊢; omega
          exact hab_mem (h1 ▸ e8Roots_neg_mem hd)
        · have h2_ff : (a = -(b + d)) ↔ False := iff_false_intro h2
          simp only [h2_ff, ↓reduceIte]
      · simp [hab_mem, hbd_mem]
  have had_all : ∀ {X Y Z : HiggsAndPhoton.E8AlgElem},
      HiggsAndPhoton.ValidE8Roots X → HiggsAndPhoton.ValidE8Roots Y →
      HiggsAndPhoton.ValidE8Roots Z → AdInv X Y Z := by
    have had_X : ∀ X Y Z, HiggsAndPhoton.ValidE8Roots X →
        ((∃ h, Y = e8Cartan h) ∨ (∃ b ∈ StandardModelBase.e8Roots, ∃ c, Y = e8RootTerm b c)) →
        ((∃ h, Z = e8Cartan h) ∨ (∃ d ∈ StandardModelBase.e8Roots, ∃ c, Z = e8RootTerm d c)) →
        AdInv X Y Z := by
      intro X Y Z hX hY hZ
      have hYv : HiggsAndPhoton.ValidE8Roots Y := by
        rcases hY with ⟨h, rfl⟩ | ⟨b, hb, c, rfl⟩
        · exact valid_e8Cartan h
        · exact valid_e8RootTerm hb c
      have hZv : HiggsAndPhoton.ValidE8Roots Z := by
        rcases hZ with ⟨h, rfl⟩ | ⟨d, hd, c, rfl⟩
        · exact valid_e8Cartan h
        · exact valid_e8RootTerm hd c
      have had_fold : ∀ l : List ((Fin 8 → ℤ) × ℂ),
          (∀ q ∈ l, q.1 ∈ StandardModelBase.e8Roots) →
          AdInv (l.foldr (fun p acc => HiggsAndPhoton.e8Add (e8RootTerm p.1 p.2) acc)
            HiggsAndPhoton.e8Zero) Y Z := by
        intro l hl
        induction l with
        | nil => exact had_zero1 Y Z
        | cons p ps ih =>
          simp only [List.foldr_cons]
          have hp : p.1 ∈ StandardModelBase.e8Roots := hl p List.mem_cons_self
          have hps : ∀ q ∈ ps, q.1 ∈ StandardModelBase.e8Roots := fun q hq =>
            hl q (List.mem_cons_of_mem p hq)
          exact had_add1 (valid_e8RootTerm hp p.2) (valid_of_foldr ps hps) hYv hZv
            (had_basis (e8RootTerm p.1 p.2) Y Z (Or.inr ⟨p.1, hp, p.2, rfl⟩) hY hZ) (ih hps)
      rw [← e8BasisSum_eq X]
      exact had_add1 (valid_e8Cartan X.h) (valid_of_foldr X.terms hX) hYv hZv
        (had_basis (e8Cartan X.h) Y Z (Or.inl ⟨X.h, rfl⟩) hY hZ) (had_fold X.terms hX)
    have had_XY : ∀ X Y Z, HiggsAndPhoton.ValidE8Roots X → HiggsAndPhoton.ValidE8Roots Y →
        ((∃ h, Z = e8Cartan h) ∨ (∃ d ∈ StandardModelBase.e8Roots, ∃ c, Z = e8RootTerm d c)) →
        AdInv X Y Z := by
      intro X Y Z hX hY hZ
      have hZv : HiggsAndPhoton.ValidE8Roots Z := by
        rcases hZ with ⟨h, rfl⟩ | ⟨d, hd, c, rfl⟩
        · exact valid_e8Cartan h
        · exact valid_e8RootTerm hd c
      have had_fold : ∀ l : List ((Fin 8 → ℤ) × ℂ),
          (∀ q ∈ l, q.1 ∈ StandardModelBase.e8Roots) →
          AdInv X (l.foldr (fun p acc => HiggsAndPhoton.e8Add (e8RootTerm p.1 p.2) acc)
            HiggsAndPhoton.e8Zero) Z := by
        intro l hl
        induction l with
        | nil => exact had_zero2 X Z
        | cons p ps ih =>
          simp only [List.foldr_cons]
          have hp : p.1 ∈ StandardModelBase.e8Roots := hl p List.mem_cons_self
          have hps : ∀ q ∈ ps, q.1 ∈ StandardModelBase.e8Roots := fun q hq =>
            hl q (List.mem_cons_of_mem p hq)
          exact had_add2 hX (valid_e8RootTerm hp p.2) (valid_of_foldr ps hps) hZv
            (had_X X (e8RootTerm p.1 p.2) Z hX (Or.inr ⟨p.1, hp, p.2, rfl⟩) hZ) (ih hps)
      rw [← e8BasisSum_eq Y]
      exact had_add2 hX (valid_e8Cartan Y.h) (valid_of_foldr Y.terms hY) hZv
        (had_X X (e8Cartan Y.h) Z hX (Or.inl ⟨Y.h, rfl⟩) hZ) (had_fold Y.terms hY)
    intro X Y Z hX hY hZ
    have had_fold : ∀ l : List ((Fin 8 → ℤ) × ℂ),
        (∀ q ∈ l, q.1 ∈ StandardModelBase.e8Roots) →
        AdInv X Y (l.foldr (fun p acc => HiggsAndPhoton.e8Add (e8RootTerm p.1 p.2) acc)
          HiggsAndPhoton.e8Zero) := by
      intro l hl
      induction l with
      | nil => exact had_zero3 X Y
      | cons p ps ih =>
        simp only [List.foldr_cons]
        have hp : p.1 ∈ StandardModelBase.e8Roots := hl p List.mem_cons_self
        have hps : ∀ q ∈ ps, q.1 ∈ StandardModelBase.e8Roots := fun q hq =>
          hl q (List.mem_cons_of_mem p hq)
        exact had_add3 hX hY (valid_e8RootTerm hp p.2) (valid_of_foldr ps hps)
          (had_XY X Y (e8RootTerm p.1 p.2) hX hY (Or.inr ⟨p.1, hp, p.2, rfl⟩)) (ih hps)
    rw [← e8BasisSum_eq Z]
    exact had_add3 hX hY (valid_e8Cartan Z.h) (valid_of_foldr Z.terms hZ)
      (had_XY X Y (e8Cartan Z.h) hX hY (Or.inl ⟨Z.h, rfl⟩)) (had_fold Z.terms hZ)
  let Jac (X Y Z : HiggsAndPhoton.E8AlgElem) : Prop :=
    HiggsAndPhoton.E8Eq
      (HiggsAndPhoton.e8Add
        (HiggsAndPhoton.e8Bracket X (HiggsAndPhoton.e8Bracket Y Z))
        (HiggsAndPhoton.e8Add
          (HiggsAndPhoton.e8Bracket Y (HiggsAndPhoton.e8Bracket Z X))
          (HiggsAndPhoton.e8Bracket Z (HiggsAndPhoton.e8Bracket X Y))))
      HiggsAndPhoton.e8Zero
  have hc_add : ∀ A B r,
      HiggsAndPhoton.e8Coeff (HiggsAndPhoton.e8Add A B) r =
        HiggsAndPhoton.e8Coeff A r + HiggsAndPhoton.e8Coeff B r := fun A B r => by
    simp [HiggsAndPhoton.e8Coeff, HiggsAndPhoton.e8Add, List.map_append, List.sum_append]
  have hc_zero : ∀ r, HiggsAndPhoton.e8Coeff HiggsAndPhoton.e8Zero r = 0 := fun r => by
    simp [HiggsAndPhoton.e8Coeff, HiggsAndPhoton.e8Zero]
  have hjac_cyc : ∀ {X Y Z}, Jac X Y Z → Jac Y Z X := by
    intro X Y Z h
    constructor
    · ext i
      have hi := congrFun h.1 i
      simp only [HiggsAndPhoton.e8Add, Pi.add_apply, HiggsAndPhoton.e8Zero, Pi.zero_apply] at hi ⊢
      linear_combination hi
    · intro r
      have hr := h.2 r
      simp only [hc_add, hc_zero] at hr ⊢
      linear_combination hr
  have hjac_add1 : ∀ {X1 X2 Y Z}, HiggsAndPhoton.ValidE8Roots X1 → HiggsAndPhoton.ValidE8Roots X2 →
      HiggsAndPhoton.ValidE8Roots Y → HiggsAndPhoton.ValidE8Roots Z →
      Jac X1 Y Z → Jac X2 Y Z → Jac (HiggsAndPhoton.e8Add X1 X2) Y Z := by
    intro X1 X2 Y Z hX1 hX2 hY hZ hj1 hj2
    have h1 := e8Bracket_add_left X1 X2 (HiggsAndPhoton.e8Bracket Y Z)
    have h2 := e8Bracket_congr_valid hY hY (E8Eq_refl Y)
      (valid_e8Bracket hZ (valid_e8Add hX1 hX2))
      (valid_e8Add (valid_e8Bracket hZ hX1) (valid_e8Bracket hZ hX2))
      (e8Bracket_add_right Z X1 X2)
    have h2' := E8Eq_trans h2 (e8Bracket_add_right Y (HiggsAndPhoton.e8Bracket Z X1)
      (HiggsAndPhoton.e8Bracket Z X2))
    have h3 := e8Bracket_congr_valid hZ hZ (E8Eq_refl Z)
      (valid_e8Bracket (valid_e8Add hX1 hX2) hY)
      (valid_e8Add (valid_e8Bracket hX1 hY) (valid_e8Bracket hX2 hY))
      (e8Bracket_add_left X1 X2 Y)
    have h3' := E8Eq_trans h3 (e8Bracket_add_right Z (HiggsAndPhoton.e8Bracket X1 Y)
      (HiggsAndPhoton.e8Bracket X2 Y))
    have hall := E8Eq_add h1 (E8Eq_add h2' h3')
    constructor
    · ext i
      have ha := congrFun hall.1 i
      have ha1 := congrFun hj1.1 i
      have ha2 := congrFun hj2.1 i
      simp only [HiggsAndPhoton.e8Add, Pi.add_apply, HiggsAndPhoton.e8Zero, Pi.zero_apply] at ha ha1 ha2 ⊢
      linear_combination ha + ha1 + ha2
    · intro r
      have ha := hall.2 r
      have ha1 := hj1.2 r
      have ha2 := hj2.2 r
      simp only [hc_add, hc_zero] at ha ha1 ha2 ⊢
      linear_combination ha + ha1 + ha2
  have hjac_zero1 : ∀ Y Z, HiggsAndPhoton.ValidE8Roots Y → HiggsAndPhoton.ValidE8Roots Z →
      Jac HiggsAndPhoton.e8Zero Y Z := by
    intro Y Z hY hZ
    have hv0 : HiggsAndPhoton.ValidE8Roots HiggsAndPhoton.e8Zero := fun p hp =>
      absurd hp List.not_mem_nil
    have hb0_eq : ∀ A, HiggsAndPhoton.E8Eq
        (HiggsAndPhoton.e8Bracket HiggsAndPhoton.e8Zero A) HiggsAndPhoton.e8Zero := by
      intro A
      constructor
      · ext i; simp [HiggsAndPhoton.e8Bracket, HiggsAndPhoton.e8Zero]
      · intro r
        rw [e8Coeff_bracket, hc_zero]
        simp only [HiggsAndPhoton.e8Zero, Pi.zero_apply, zero_mul, mul_zero,
          Finset.sum_const_zero, sub_zero, zero_add]
        refine list_sum_map_zero _ _ fun p hp => ?_
        simp only [List.not_mem_nil] at hp
    have h0b_eq : ∀ A, HiggsAndPhoton.E8Eq
        (HiggsAndPhoton.e8Bracket A HiggsAndPhoton.e8Zero) HiggsAndPhoton.e8Zero := by
      intro A
      constructor
      · ext i; simp [HiggsAndPhoton.e8Bracket, HiggsAndPhoton.e8Zero]
      · intro r
        rw [e8Coeff_bracket, hc_zero]
        simp only [HiggsAndPhoton.e8Zero, Pi.zero_apply, zero_mul, mul_zero,
          Finset.sum_const_zero, sub_zero, List.map_nil, List.sum_nil, zero_add]
        refine list_sum_map_zero _ _ fun p _ => rfl
    have t1 : HiggsAndPhoton.E8Eq
        (HiggsAndPhoton.e8Bracket HiggsAndPhoton.e8Zero (HiggsAndPhoton.e8Bracket Y Z))
        HiggsAndPhoton.e8Zero := hb0_eq (HiggsAndPhoton.e8Bracket Y Z)
    have t2 : HiggsAndPhoton.E8Eq
        (HiggsAndPhoton.e8Bracket Y (HiggsAndPhoton.e8Bracket Z HiggsAndPhoton.e8Zero))
        HiggsAndPhoton.e8Zero :=
      E8Eq_trans (e8Bracket_congr_valid hY hY (E8Eq_refl Y)
        (valid_e8Bracket hZ hv0) hv0 (h0b_eq Z)) (h0b_eq Y)
    have t3 : HiggsAndPhoton.E8Eq
        (HiggsAndPhoton.e8Bracket Z (HiggsAndPhoton.e8Bracket HiggsAndPhoton.e8Zero Y))
        HiggsAndPhoton.e8Zero :=
      E8Eq_trans (e8Bracket_congr_valid hZ hZ (E8Eq_refl Z)
        (valid_e8Bracket hv0 hY) hv0 (hb0_eq Y)) (h0b_eq Z)
    have hall := E8Eq_add t1 (E8Eq_add t2 t3)
    constructor
    · ext i
      have hi := congrFun hall.1 i
      simp only [HiggsAndPhoton.e8Add, Pi.add_apply, HiggsAndPhoton.e8Zero, Pi.zero_apply,
        add_zero] at hi ⊢
      exact hi
    · intro r
      have hr := hall.2 r
      simp only [hc_add, hc_zero, add_zero] at hr ⊢
      exact hr
  have hjac_basis : ∀ (X Y Z : HiggsAndPhoton.E8AlgElem),
      ((∃ h, X = e8Cartan h) ∨ (∃ a ∈ StandardModelBase.e8Roots, ∃ c, X = e8RootTerm a c)) →
      ((∃ h, Y = e8Cartan h) ∨ (∃ b ∈ StandardModelBase.e8Roots, ∃ c, Y = e8RootTerm b c)) →
      ((∃ h, Z = e8Cartan h) ∨ (∃ d ∈ StandardModelBase.e8Roots, ∃ c, Z = e8RootTerm d c)) →
      Jac X Y Z := by
    have hjac_HHC : ∀ (h1 h2 : Fin 8 → ℂ) (c : Fin 8 → ℤ) (cc : ℂ),
        Jac (e8Cartan h1) (e8Cartan h2) (e8RootTerm c cc) := by
      intro h1 h2 c cc
      constructor
      · ext i; simp [HiggsAndPhoton.e8Add, HiggsAndPhoton.e8Bracket, e8Cartan, e8RootTerm,
          HiggsAndPhoton.e8Zero]
      · intro r
        have hh2c : (HiggsAndPhoton.e8Bracket (e8Cartan h2) (e8RootTerm c cc)).h = 0 := by
          ext i; simp [HiggsAndPhoton.e8Bracket, e8Cartan, e8RootTerm]
        have hhc1 : (HiggsAndPhoton.e8Bracket (e8RootTerm c cc) (e8Cartan h1)).h = 0 := by
          ext i; simp [HiggsAndPhoton.e8Bracket, e8Cartan, e8RootTerm]
        have hbr12 : HiggsAndPhoton.e8Bracket (e8Cartan h1) (e8Cartan h2) = HiggsAndPhoton.e8Zero := by
          simp only [HiggsAndPhoton.e8Bracket, e8Cartan, HiggsAndPhoton.e8Zero, List.map_nil,
            List.sum_nil, List.flatMap_nil, List.append_nil]
          rfl
        have hc_123 : HiggsAndPhoton.e8Coeff
            (HiggsAndPhoton.e8Bracket (e8Cartan h1)
              (HiggsAndPhoton.e8Bracket (e8Cartan h2) (e8RootTerm c cc))) r =
            (∑ i : Fin 8, h1 i * ((Ten.E8lit *ᵥ r) i : ℂ)) *
              ((∑ i : Fin 8, h2 i * ((Ten.E8lit *ᵥ r) i : ℂ)) *
                HiggsAndPhoton.e8Coeff (e8RootTerm c cc) r) := by
          rw [e8Coeff_bracket (e8Cartan h1), e8Coeff_bracket (e8Cartan h2), hh2c]
          simp [e8Cartan, e8RootTerm]
        have hc_231 : HiggsAndPhoton.e8Coeff
            (HiggsAndPhoton.e8Bracket (e8Cartan h2)
              (HiggsAndPhoton.e8Bracket (e8RootTerm c cc) (e8Cartan h1))) r =
            -(∑ i : Fin 8, h2 i * ((Ten.E8lit *ᵥ r) i : ℂ)) *
              ((∑ i : Fin 8, h1 i * ((Ten.E8lit *ᵥ r) i : ℂ)) *
                HiggsAndPhoton.e8Coeff (e8RootTerm c cc) r) := by
          rw [e8Coeff_bracket (e8Cartan h2), e8Coeff_bracket (e8RootTerm c cc), hhc1]
          simp [e8Cartan, e8RootTerm]
        have hc_312 : HiggsAndPhoton.e8Coeff
            (HiggsAndPhoton.e8Bracket (e8RootTerm c cc)
              (HiggsAndPhoton.e8Bracket (e8Cartan h1) (e8Cartan h2))) r = 0 := by
          rw [hbr12, e8Coeff_bracket (e8RootTerm c cc), hc_zero]
          simp [e8RootTerm, HiggsAndPhoton.e8Zero]
        rw [hc_add, hc_add, hc_123, hc_231, hc_312, hc_zero]
        ring
    have hjac_HRR : ∀ (h : Fin 8 → ℂ) (b d : Fin 8 → ℤ)
        (hb : b ∈ StandardModelBase.e8Roots) (hd : d ∈ StandardModelBase.e8Roots) (cb cd : ℂ),
        Jac (e8Cartan h) (e8RootTerm b cb) (e8RootTerm d cd) := by
      intro h b d hb hd cb cd
      constructor
      · ext i
        simp only [HiggsAndPhoton.e8Add, Pi.add_apply, HiggsAndPhoton.e8Zero, Pi.zero_apply,
          HiggsAndPhoton.e8Bracket, e8Cartan, e8RootTerm, List.map_nil, List.sum_nil,
          List.nil_append, List.append_nil, List.flatMap_nil, List.flatMap_cons,
          List.map_cons, List.sum_cons, add_zero, zero_mul, zero_add]
        split_ifs with h1 h2 h2
        · have hd_neg : d = -b := by ext k; have hk := congrFun h1 k; simp at hk ⊢; omega
          have hE8neg : ∀ j : Fin 8, (Ten.E8lit *ᵥ (-b)) j = -(Ten.E8lit *ᵥ b) j := by
            intro j; simp [Matrix.mulVec_neg]
          simp only [hd_neg, cRoot8_neg', hE8neg, Pi.neg_apply, Int.cast_neg, mul_neg,
            Finset.sum_neg_distrib]
          ring
        · exfalso; exact h2 (by ext k; have hk := congrFun h1 k; simp at hk ⊢; omega)
        · exfalso; exact h1 (by ext k; have hk := congrFun h2 k; simp at hk ⊢; omega)
        · ring
      · intro r
        have hbr3_c : HiggsAndPhoton.e8Coeff
            (HiggsAndPhoton.e8Bracket (e8RootTerm b cb) (e8RootTerm d cd)) r =
            if b + d ∈ StandardModelBase.e8Roots ∧ b + d = r
              then (GaugeAnomaliesAndChirality.epsTits b d : ℂ) * cb * cd else 0 := by
          rw [e8Coeff_bracket]
          simp [e8RootTerm]
          split_ifs <;> ring
        rw [hc_add, hc_add,
          e8Coeff_bracket (e8Cartan h) (HiggsAndPhoton.e8Bracket (e8RootTerm b cb) (e8RootTerm d cd)),
          e8Coeff_bracket (e8RootTerm b cb) (HiggsAndPhoton.e8Bracket (e8RootTerm d cd) (e8Cartan h)),
          e8Coeff_bracket (e8RootTerm d cd) (HiggsAndPhoton.e8Bracket (e8Cartan h) (e8RootTerm b cb)),
          hbr3_c,
          e8Coeff_bracket (e8RootTerm d cd) (e8Cartan h),
          e8Coeff_bracket (e8Cartan h) (e8RootTerm b cb),
          hc_zero]
        have hch : (e8Cartan h).terms = [] := rfl
        have hdh : (e8RootTerm b cb).h = 0 := rfl
        have hdh2 : (e8RootTerm d cd).h = 0 := rfl
        have hbr1_h : (HiggsAndPhoton.e8Bracket (e8Cartan h) (e8RootTerm b cb)).h = 0 := by
          ext i; simp [HiggsAndPhoton.e8Bracket, e8Cartan]
        have hbr2_h : (HiggsAndPhoton.e8Bracket (e8RootTerm d cd) (e8Cartan h)).h = 0 := by
          ext i; simp [HiggsAndPhoton.e8Bracket, e8Cartan]
        have hbr1_t : (HiggsAndPhoton.e8Bracket (e8Cartan h) (e8RootTerm b cb)).terms =
            [(b, (∑ i : Fin 8, h i * ((Ten.E8lit *ᵥ b) i : ℂ)) * cb)] := by
          simp [HiggsAndPhoton.e8Bracket, e8Cartan, e8RootTerm]
        have hbr2_t : (HiggsAndPhoton.e8Bracket (e8RootTerm d cd) (e8Cartan h)).terms =
            [(d, -(∑ i : Fin 8, h i * ((Ten.E8lit *ᵥ d) i : ℂ)) * cd)] := by
          simp [HiggsAndPhoton.e8Bracket, e8Cartan, e8RootTerm]
        rw [hbr1_h, hbr2_h, hbr1_t, hbr2_t]
        simp only [e8Cartan, e8RootTerm, List.map_nil, List.sum_nil,
          Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, sub_zero, zero_sub,
          HiggsAndPhoton.e8Coeff, List.map_cons, List.sum_cons, add_zero, zero_add]
        by_cases hbd_mem : b + d ∈ StandardModelBase.e8Roots
        · have hdb_mem : d + b ∈ StandardModelBase.e8Roots := by rw [add_comm]; exact hbd_mem
          have hsk := congrArg (Int.cast : ℤ → ℂ) (epsTits_skew_of_add hb hd hbd_mem)
          push_cast at hsk
          by_cases hbr : b + d = r
          · have hdr : d + b = r := by rw [add_comm]; exact hbr
            have h1_tt : (b + d ∈ StandardModelBase.e8Roots ∧ b + d = r) ↔ True :=
              iff_true_intro ⟨hbd_mem, hbr⟩
            have h2_tt : (d + b ∈ StandardModelBase.e8Roots ∧ d + b = r) ↔ True :=
              iff_true_intro ⟨hdb_mem, hdr⟩
            simp only [h1_tt, h2_tt, ↓reduceIte]
            rw [← hbr]
            have hEadd : (∑ i : Fin 8, h i * ((Ten.E8lit *ᵥ (b + d)) i : ℂ)) =
                (∑ i : Fin 8, h i * ((Ten.E8lit *ᵥ b) i : ℂ)) +
                (∑ i : Fin 8, h i * ((Ten.E8lit *ᵥ d) i : ℂ)) := by
              simp only [Matrix.mulVec_add, Pi.add_apply, Int.cast_add, mul_add,
                Finset.sum_add_distrib]
            rw [hEadd, hsk]
            ring
          · have hdr : d + b ≠ r := fun h => hbr (by rw [add_comm]; exact h)
            simp [hbd_mem, hdb_mem, hbr, hdr]
        · have hdb_mem : d + b ∉ StandardModelBase.e8Roots := fun h =>
            hbd_mem (by rw [add_comm]; exact h)
          simp [hbd_mem, hdb_mem]
    have hjac_RRR : ∀ (a b c : Fin 8 → ℤ),
        a ∈ StandardModelBase.e8Roots → b ∈ StandardModelBase.e8Roots → c ∈ StandardModelBase.e8Roots →
        ∀ (ca cb cc : ℂ),
        Jac (e8RootTerm a ca) (e8RootTerm b cb) (e8RootTerm c cc) := by
      intro a b c ha hb hc ca cb cc
      have hterm_h : ∀ (x y z : Fin 8 → ℤ) (cx cy cz : ℂ) (i : Fin 8),
          (HiggsAndPhoton.e8Bracket (e8RootTerm x cx)
            (HiggsAndPhoton.e8Bracket (e8RootTerm y cy) (e8RootTerm z cz))).h i =
            if y + z ∈ StandardModelBase.e8Roots ∧ x = -(y + z)
              then cx * cy * cz * (GaugeAnomaliesAndChirality.epsTits y z : ℂ) *
                (E10126AndE11E12GravityLine.cRoot8 x : ℂ) * (x i : ℂ) else 0 := by
        intro x y z cx cy cz i
        have hyz_t : (HiggsAndPhoton.e8Bracket (e8RootTerm y cy) (e8RootTerm z cz)).terms =
            if y + z ∈ StandardModelBase.e8Roots then
              [(z, 0), (y, 0), (y + z, (GaugeAnomaliesAndChirality.epsTits y z : ℂ) * cy * cz)]
            else [(z, 0), (y, 0)] := by
          unfold HiggsAndPhoton.e8Bracket e8RootTerm HiggsAndPhoton.e8RootPairBracket
          dsimp only
          simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, neg_zero,
            List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          split_ifs <;> rfl
        have he8b_h : ∀ (X Y : HiggsAndPhoton.E8AlgElem) (j : Fin 8),
            (HiggsAndPhoton.e8Bracket X Y).h j =
              (X.terms.map fun p => (Y.terms.map fun q =>
                if p.1 = -q.1 then p.2 * q.2 * (E10126AndE11E12GravityLine.cRoot8 p.1 : ℂ) * (p.1 j : ℂ)
                else 0).sum).sum := fun _ _ _ => rfl
        rw [he8b_h, hyz_t]
        dsimp only [e8RootTerm]
        by_cases h1 : y + z ∈ StandardModelBase.e8Roots
        · simp only [h1, true_and, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, mul_zero, zero_mul, ite_self, zero_add, add_zero]
          by_cases h2 : x = -(y + z)
          · have hx_tt : (x = -(y + z)) ↔ True := iff_true_intro h2
            simp only [hx_tt, ↓reduceIte]
            rw [h2]
            ring
          · simp only [iff_false_intro h2, ↓reduceIte]
        · simp only [h1, false_and, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, mul_zero, zero_mul, ite_self, add_zero]
      have hterm_c : ∀ (x y z : Fin 8 → ℤ),
          x ∈ StandardModelBase.e8Roots → y ∈ StandardModelBase.e8Roots → z ∈ StandardModelBase.e8Roots →
          ∀ (cx cy cz : ℂ) (r : Fin 8 → ℤ),
          HiggsAndPhoton.e8Coeff (HiggsAndPhoton.e8Bracket (e8RootTerm x cx)
            (HiggsAndPhoton.e8Bracket (e8RootTerm y cy) (e8RootTerm z cz))) r =
            if r = x + y + z ∧ r ∈ StandardModelBase.e8Roots then cx * cy * cz *
              (((if y = -z then -(E10126AndE11E12GravityLine.cRoot8 y * WebMotion.pair8 y x) else 0) +
                (if y + z ∈ StandardModelBase.e8Roots then
                  GaugeAnomaliesAndChirality.epsTits y z *
                  GaugeAnomaliesAndChirality.epsTits x (y + z) else 0) : ℤ) : ℂ) else 0 := by
        intro x y z hx _ _ cx cy cz r
        rw [e8Coeff_bracket]
        have hhx : (e8RootTerm x cx).h = 0 := rfl
        have hcx_coeff : HiggsAndPhoton.e8Coeff (e8RootTerm x cx) r = if x = r then cx else 0 := by
          simp [HiggsAndPhoton.e8Coeff, e8RootTerm]
        have hyz_h : ∀ i : Fin 8,
            (HiggsAndPhoton.e8Bracket (e8RootTerm y cy) (e8RootTerm z cz)).h i =
              if y = -z then cy * cz * (E10126AndE11E12GravityLine.cRoot8 y : ℂ) * (y i : ℂ) else 0 := by
          intro i
          simp [HiggsAndPhoton.e8Bracket, e8RootTerm]
        have hyz_coeff : HiggsAndPhoton.e8Coeff
            (HiggsAndPhoton.e8Bracket (e8RootTerm y cy) (e8RootTerm z cz)) r =
            if y + z ∈ StandardModelBase.e8Roots ∧ y + z = r
              then (GaugeAnomaliesAndChirality.epsTits y z : ℂ) * cy * cz else 0 := by
          rw [e8Coeff_bracket]
          simp [e8RootTerm]
          split_ifs <;> ring
        rw [hhx, hcx_coeff, hyz_coeff]
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
        have hdot_y : (∑ i : Fin 8,
            (HiggsAndPhoton.e8Bracket (e8RootTerm y cy) (e8RootTerm z cz)).h i *
              ((Ten.E8lit *ᵥ r) i : ℂ)) =
            if y = -z then cy * cz * (E10126AndE11E12GravityLine.cRoot8 y : ℂ) *
              (WebMotion.pair8 y r : ℂ) else 0 := by
          simp_rw [hyz_h]
          split_ifs
          · simp only [WebMotion.pair8, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
          · simp
        have hterms_pair : ((e8RootTerm x cx).terms.map fun p =>
            ((HiggsAndPhoton.e8Bracket (e8RootTerm y cy) (e8RootTerm z cz)).terms.map fun q =>
              p.2 * q.2 * (if p.1 + q.1 ∈ StandardModelBase.e8Roots ∧ p.1 + q.1 = r
                then (GaugeAnomaliesAndChirality.epsTits p.1 q.1 : ℂ) else 0)).sum).sum =
            if y + z ∈ StandardModelBase.e8Roots then
              (if x + (y + z) ∈ StandardModelBase.e8Roots ∧ x + (y + z) = r then
                cx * cy * cz * ((GaugeAnomaliesAndChirality.epsTits y z *
                  GaugeAnomaliesAndChirality.epsTits x (y + z) : ℤ) : ℂ) else 0)
            else 0 := by
          by_cases hmem : y + z ∈ StandardModelBase.e8Roots
          · simp only [HiggsAndPhoton.e8Bracket, e8RootTerm, HiggsAndPhoton.e8RootPairBracket,
              hmem, ↓reduceIte, Pi.zero_apply, zero_mul, Finset.sum_const_zero, neg_zero,
              List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              List.map_append, List.sum_append, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, mul_zero, zero_add, add_zero]
            by_cases hsum_mem : x + (y + z) ∈ StandardModelBase.e8Roots ∧ x + (y + z) = r
            · have hsm : (x + (y + z) ∈ StandardModelBase.e8Roots ∧ x + (y + z) = r) ↔ True :=
                iff_true_intro hsum_mem
              simp only [hsm, ↓reduceIte]
              push_cast
              ring
            · have hsm : (x + (y + z) ∈ StandardModelBase.e8Roots ∧ x + (y + z) = r) ↔ False :=
                iff_false_intro hsum_mem
              simp only [hsm, ↓reduceIte, mul_zero]
          · simp only [HiggsAndPhoton.e8Bracket, e8RootTerm, HiggsAndPhoton.e8RootPairBracket,
              hmem, ↓reduceIte, Pi.zero_apply, zero_mul, Finset.sum_const_zero, neg_zero,
              List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              List.map_append, List.sum_append, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, mul_zero, add_zero]
        rw [hdot_y, hterms_pair]
        by_cases hr_sum : r = x + y + z
        · by_cases hr_mem : r ∈ StandardModelBase.e8Roots
          · have hr_tt : (r = x + y + z ∧ r ∈ StandardModelBase.e8Roots) ↔ True :=
              iff_true_intro ⟨hr_sum, hr_mem⟩
            have hx_mem : x + y + z ∈ StandardModelBase.e8Roots := hr_sum ▸ hr_mem
            have hx_mem2 : x + (y + z) ∈ StandardModelBase.e8Roots := (add_assoc x y z).symm ▸ hx_mem
            have h2' : x + (y + z) = x + y + z := (add_assoc x y z).symm
            have hxr : x + (y + z) = r := h2'.trans hr_sum.symm
            have hsm_tt : (x + (y + z) ∈ StandardModelBase.e8Roots ∧ x + (y + z) = r) ↔ True :=
              iff_true_intro ⟨hx_mem2, hxr⟩
            simp only [hr_tt, ↓reduceIte]
            by_cases hyz : y = -z <;> by_cases hmem : y + z ∈ StandardModelBase.e8Roots
            · exfalso; rw [hyz] at hmem; simp only [neg_add_cancel] at hmem; exact e8Roots_zero_not_mem hmem
            · have hx_eq : x = r := by rw [hr_sum, hyz]; simp
              have hxy_tt : (x = r) ↔ True := iff_true_intro hx_eq
              have h0yz : y + z = 0 := by rw [hyz, neg_add_cancel]
              have hyz_tt : (y = -z) ↔ True := iff_true_intro hyz
              simp only [h0yz, e8Roots_zero_not_mem, hyz_tt, hxy_tt, ↓reduceIte, add_zero]
              rw [← hx_eq, hyz]
              push_cast
              ring
            · have hne_x : x ≠ r := fun h => by
                have hz0 : y + z = 0 := by
                  have h' : x + (y + z) = x + 0 := by rw [← add_assoc, add_zero, ← hr_sum]; exact h.symm
                  exact add_left_cancel h'
                exact hyz (eq_neg_of_add_eq_zero_left hz0)
              have hxy_ff : (x = r) ↔ False := iff_false_intro hne_x
              simp only [hyz, hmem, hxy_ff, hsm_tt, ↓reduceIte, Int.cast_mul,
                neg_zero, zero_add, zero_sub, mul_zero]
            · simp only [hyz, hmem, ↓reduceIte, Int.cast_zero, mul_zero, zero_mul,
                sub_zero, add_zero]
          · have hr_ff : (r = x + y + z ∧ r ∈ StandardModelBase.e8Roots) ↔ False :=
              iff_false_intro (fun h => hr_mem h.2)
            have hx_ne : x ≠ r := fun h => hr_mem (h ▸ hx)
            have hxyz_nmem : x + (y + z) ∉ StandardModelBase.e8Roots := by
              rw [(add_assoc x y z).symm, ← hr_sum]; exact hr_mem
            have hsm_ff : (x + (y + z) ∈ StandardModelBase.e8Roots ∧ x + (y + z) = r) ↔ False :=
              iff_false_intro (fun h => hxyz_nmem h.1)
            have hx_ff : (x = r) ↔ False := iff_false_intro hx_ne
            simp only [hr_ff, hx_ff, hsm_ff, ↓reduceIte, ite_self, mul_zero,
              sub_zero, add_zero]
        · have hr_neg : ¬ (r = x + y + z ∧ r ∈ StandardModelBase.e8Roots) := fun h => hr_sum h.1
          simp only [hr_neg, ↓reduceIte]
          have hnot1 : ¬ (y = -z ∧ x = r) := fun h => hr_sum (by rw [h.2, h.1]; simp)
          have hnot2 : ¬ (x + (y + z) ∈ StandardModelBase.e8Roots ∧ x + (y + z) = r) := fun h =>
            hr_sum (by rw [← h.2, add_assoc])
          by_cases hxr : x = r
          · have hnyz : y ≠ -z := fun h => hnot1 ⟨h, hxr⟩
            simp [hnyz, hnot2]
          · simp [hxr, hnot2]
      constructor
      · ext i
        simp only [HiggsAndPhoton.e8Add, Pi.add_apply, HiggsAndPhoton.e8Zero, Pi.zero_apply]
        rw [hterm_h a b c ca cb cc i, hterm_h b c a cb cc ca i, hterm_h c a b cc ca cb i]
        by_cases hsum0 : a + b + c = 0
        · have h1 : a = -(b + c) := eq_neg_iff_add_eq_zero.mpr (by rw [← hsum0]; abel)
          have h2 : b = -(c + a) := eq_neg_iff_add_eq_zero.mpr (by rw [← hsum0]; abel)
          have h3 : c = -(a + b) := eq_neg_iff_add_eq_zero.mpr (by rw [← hsum0]; abel)
          have hm1 : b + c ∈ StandardModelBase.e8Roots := by
            rw [← neg_neg (b + c), ← h1]; exact e8Roots_neg_mem ha
          have hm2 : c + a ∈ StandardModelBase.e8Roots := by
            rw [← neg_neg (c + a), ← h2]; exact e8Roots_neg_mem hb
          have hm3 : a + b ∈ StandardModelBase.e8Roots := by
            rw [← neg_neg (a + b), ← h3]; exact e8Roots_neg_mem hc
          have ht1 : (b + c ∈ StandardModelBase.e8Roots ∧ a = -(b + c)) ↔ True :=
            iff_true_intro ⟨hm1, h1⟩
          have ht2 : (c + a ∈ StandardModelBase.e8Roots ∧ b = -(c + a)) ↔ True :=
            iff_true_intro ⟨hm2, h2⟩
          have ht3 : (a + b ∈ StandardModelBase.e8Roots ∧ c = -(a + b)) ↔ True :=
            iff_true_intro ⟨hm3, h3⟩
          simp only [ht1, ht2, ht3, ↓reduceIte]
          have hcoc1 := congrArg (Int.cast : ℤ → ℂ) (epsTits_ad_cocycle ha hc hsum0)
          have hcoc2 := congrArg (Int.cast : ℤ → ℂ)
            (epsTits_ad_cocycle (b := a) hc hb (by rw [← hsum0]; abel))
          push_cast at hcoc1 hcoc2
          have hi0 : (a i : ℂ) + (b i : ℂ) + (c i : ℂ) = 0 := by
            exact_mod_cast (congrFun hsum0 i)
          calc ca * cb * cc * (GaugeAnomaliesAndChirality.epsTits b c : ℂ) *
                (E10126AndE11E12GravityLine.cRoot8 a : ℂ) * (a i : ℂ) +
                (cb * cc * ca * (GaugeAnomaliesAndChirality.epsTits c a : ℂ) *
                  (E10126AndE11E12GravityLine.cRoot8 b : ℂ) * (b i : ℂ) +
                cc * ca * cb * (GaugeAnomaliesAndChirality.epsTits a b : ℂ) *
                  (E10126AndE11E12GravityLine.cRoot8 c : ℂ) * (c i : ℂ))
              = ca * cb * cc * ((GaugeAnomaliesAndChirality.epsTits b c : ℂ) *
                  (E10126AndE11E12GravityLine.cRoot8 a : ℂ) * (a i : ℂ) +
                  (GaugeAnomaliesAndChirality.epsTits c a : ℂ) *
                  (E10126AndE11E12GravityLine.cRoot8 b : ℂ) * (b i : ℂ) +
                  (GaugeAnomaliesAndChirality.epsTits a b : ℂ) *
                  (E10126AndE11E12GravityLine.cRoot8 c : ℂ) * (c i : ℂ)) := by ring
            _ = ca * cb * cc * ((GaugeAnomaliesAndChirality.epsTits a b : ℂ) *
                  (E10126AndE11E12GravityLine.cRoot8 c : ℂ) *
                  ((a i : ℂ) + (b i : ℂ) + (c i : ℂ))) := by
                  rw [← hcoc1, hcoc2]; ring
            _ = 0 := by rw [hi0, mul_zero, mul_zero]
        · have hn1 : a ≠ -(b + c) := fun h => hsum0 (by rw [h]; abel)
          have hn2 : b ≠ -(c + a) := fun h => hsum0 (by rw [h]; abel)
          have hn3 : c ≠ -(a + b) := fun h => hsum0 (by rw [h]; abel)
          have hf1 : (b + c ∈ StandardModelBase.e8Roots ∧ a = -(b + c)) ↔ False :=
            iff_false_intro (fun h => hn1 h.2)
          have hf2 : (c + a ∈ StandardModelBase.e8Roots ∧ b = -(c + a)) ↔ False :=
            iff_false_intro (fun h => hn2 h.2)
          have hf3 : (a + b ∈ StandardModelBase.e8Roots ∧ c = -(a + b)) ↔ False :=
            iff_false_intro (fun h => hn3 h.2)
          simp only [hf1, hf2, hf3, ↓reduceIte, add_zero]
      · intro r
        rw [hc_add, hc_add, hterm_c a b c ha hb hc ca cb cc r,
          hterm_c b c a hb hc ha cb cc ca r, hterm_c c a b hc ha hb cc ca cb r, hc_zero]
        have hperm1 : b + c + a = a + b + c := by abel
        have hperm2 : c + a + b = a + b + c := by abel
        rw [hperm1, hperm2]
        by_cases hr : r = a + b + c ∧ r ∈ StandardModelBase.e8Roots
        · have hr_tt : (r = a + b + c ∧ r ∈ StandardModelBase.e8Roots) ↔ True :=
            iff_true_intro hr
          simp only [hr_tt, ↓reduceIte]
          have hj := congrArg (Int.cast : ℤ → ℂ) (jacobi_root_triple_int ha hb hc (hr.1 ▸ hr.2))
          rw [Int.cast_add, Int.cast_add, Int.cast_zero] at hj
          linear_combination (ca * cb * cc) * hj
        · have hr_ff : (r = a + b + c ∧ r ∈ StandardModelBase.e8Roots) ↔ False :=
            iff_false_intro hr
          simp only [hr_ff, ↓reduceIte, add_zero]
    intro X Y Z hX hY hZ
    rcases hX with ⟨h1, rfl⟩ | ⟨a, ha, ca, rfl⟩ <;>
    rcases hY with ⟨h2, rfl⟩ | ⟨b, hb, cb, rfl⟩ <;>
    rcases hZ with ⟨h3, rfl⟩ | ⟨d, hd, cd, rfl⟩
    · constructor
      · ext i; simp [HiggsAndPhoton.e8Add, HiggsAndPhoton.e8Bracket, e8Cartan, HiggsAndPhoton.e8Zero]
      · intro r; simp [HiggsAndPhoton.e8Coeff, HiggsAndPhoton.e8Add, HiggsAndPhoton.e8Bracket,
          e8Cartan, HiggsAndPhoton.e8Zero]
    · exact hjac_HHC h1 h2 d cd
    · exact hjac_cyc (hjac_HHC h3 h1 b cb)
    · exact hjac_HRR h1 b d hb hd cb cd
    · exact hjac_cyc (hjac_cyc (hjac_HHC h2 h3 a ca))
    · exact hjac_cyc (hjac_cyc (hjac_HRR h2 d a hd ha cd ca))
    · exact hjac_cyc (hjac_HRR h3 a b ha hb ca cb)
    · exact hjac_RRR a b d ha hb hd ca cb cd
  have hjac_all : ∀ {X Y Z : HiggsAndPhoton.E8AlgElem},
      HiggsAndPhoton.ValidE8Roots X → HiggsAndPhoton.ValidE8Roots Y →
      HiggsAndPhoton.ValidE8Roots Z → Jac X Y Z := by
    have hjac_X : ∀ X Y Z, HiggsAndPhoton.ValidE8Roots X →
        ((∃ h, Y = e8Cartan h) ∨ (∃ b ∈ StandardModelBase.e8Roots, ∃ c, Y = e8RootTerm b c)) →
        ((∃ h, Z = e8Cartan h) ∨ (∃ d ∈ StandardModelBase.e8Roots, ∃ c, Z = e8RootTerm d c)) →
        Jac X Y Z := by
      intro X Y Z hX hY hZ
      have hYv : HiggsAndPhoton.ValidE8Roots Y := by
        rcases hY with ⟨h, rfl⟩ | ⟨b, hb, c, rfl⟩
        · exact valid_e8Cartan h
        · exact valid_e8RootTerm hb c
      have hZv : HiggsAndPhoton.ValidE8Roots Z := by
        rcases hZ with ⟨h, rfl⟩ | ⟨d, hd, c, rfl⟩
        · exact valid_e8Cartan h
        · exact valid_e8RootTerm hd c
      have hjac_fold : ∀ l : List ((Fin 8 → ℤ) × ℂ),
          (∀ q ∈ l, q.1 ∈ StandardModelBase.e8Roots) →
          Jac (l.foldr (fun p acc => HiggsAndPhoton.e8Add (e8RootTerm p.1 p.2) acc)
            HiggsAndPhoton.e8Zero) Y Z := by
        intro l hl
        induction l with
        | nil => exact hjac_zero1 Y Z hYv hZv
        | cons p ps ih =>
          simp only [List.foldr_cons]
          have hp : p.1 ∈ StandardModelBase.e8Roots := hl p List.mem_cons_self
          have hps : ∀ q ∈ ps, q.1 ∈ StandardModelBase.e8Roots := fun q hq =>
            hl q (List.mem_cons_of_mem p hq)
          exact hjac_add1 (valid_e8RootTerm hp p.2) (valid_of_foldr ps hps) hYv hZv
            (hjac_basis (e8RootTerm p.1 p.2) Y Z (Or.inr ⟨p.1, hp, p.2, rfl⟩) hY hZ) (ih hps)
      rw [← e8BasisSum_eq X]
      exact hjac_add1 (valid_e8Cartan X.h) (valid_of_foldr X.terms hX) hYv hZv
        (hjac_basis (e8Cartan X.h) Y Z (Or.inl ⟨X.h, rfl⟩) hY hZ) (hjac_fold X.terms hX)
    have hjac_XY : ∀ X Y Z, HiggsAndPhoton.ValidE8Roots X → HiggsAndPhoton.ValidE8Roots Y →
        ((∃ h, Z = e8Cartan h) ∨ (∃ d ∈ StandardModelBase.e8Roots, ∃ c, Z = e8RootTerm d c)) →
        Jac X Y Z := by
      intro X Y Z hX hY hZ
      have hZv : HiggsAndPhoton.ValidE8Roots Z := by
        rcases hZ with ⟨h, rfl⟩ | ⟨d, hd, c, rfl⟩
        · exact valid_e8Cartan h
        · exact valid_e8RootTerm hd c
      have hjac_fold : ∀ l : List ((Fin 8 → ℤ) × ℂ),
          (∀ q ∈ l, q.1 ∈ StandardModelBase.e8Roots) →
          Jac (l.foldr (fun p acc => HiggsAndPhoton.e8Add (e8RootTerm p.1 p.2) acc)
            HiggsAndPhoton.e8Zero) Z X := by
        intro l hl
        induction l with
        | nil => exact hjac_zero1 Z X hZv hX
        | cons p ps ih =>
          simp only [List.foldr_cons]
          have hp : p.1 ∈ StandardModelBase.e8Roots := hl p List.mem_cons_self
          have hps : ∀ q ∈ ps, q.1 ∈ StandardModelBase.e8Roots := fun q hq =>
            hl q (List.mem_cons_of_mem p hq)
          exact hjac_add1 (valid_e8RootTerm hp p.2) (valid_of_foldr ps hps) hZv hX
            (hjac_cyc (hjac_X X (e8RootTerm p.1 p.2) Z hX (Or.inr ⟨p.1, hp, p.2, rfl⟩) hZ))
            (ih hps)
      apply hjac_cyc
      apply hjac_cyc
      rw [← e8BasisSum_eq Y]
      exact hjac_add1 (valid_e8Cartan Y.h) (valid_of_foldr Y.terms hY) hZv hX
        (hjac_cyc (hjac_X X (e8Cartan Y.h) Z hX (Or.inl ⟨Y.h, rfl⟩) hZ)) (hjac_fold Y.terms hY)
    intro X Y Z hX hY hZ
    have hjac_fold : ∀ l : List ((Fin 8 → ℤ) × ℂ),
        (∀ q ∈ l, q.1 ∈ StandardModelBase.e8Roots) →
        Jac (l.foldr (fun p acc => HiggsAndPhoton.e8Add (e8RootTerm p.1 p.2) acc)
          HiggsAndPhoton.e8Zero) X Y := by
      intro l hl
      induction l with
      | nil => exact hjac_zero1 X Y hX hY
      | cons p ps ih =>
        simp only [List.foldr_cons]
        have hp : p.1 ∈ StandardModelBase.e8Roots := hl p List.mem_cons_self
        have hps : ∀ q ∈ ps, q.1 ∈ StandardModelBase.e8Roots := fun q hq =>
          hl q (List.mem_cons_of_mem p hq)
        exact hjac_add1 (valid_e8RootTerm hp p.2) (valid_of_foldr ps hps) hX hY
          (hjac_cyc (hjac_cyc (hjac_XY X Y (e8RootTerm p.1 p.2) hX hY (Or.inr ⟨p.1, hp, p.2, rfl⟩))))
          (ih hps)
    apply hjac_cyc
    rw [← e8BasisSum_eq Z]
    exact hjac_add1 (valid_e8Cartan Z.h) (valid_of_foldr Z.terms hZ) hX hY
      (hjac_cyc (hjac_cyc (hjac_XY X Y (e8Cartan Z.h) hX hY (Or.inl ⟨Z.h, rfl⟩))))
      (hjac_fold Z.terms hZ)
  exact ⟨fun hX hY hZ => had_all hX hY hZ, fun hX hY hZ => hjac_all hX hY hZ⟩


/-- Normalized `su(3)_c` Gell-Mann generators on `ℂ^{10}` (`genSU3_10_norm 7 = (1/sqrt 3) • genSU3_10 7`). -/
noncomputable def genSU3_10_norm (a : Fin 8) : Matrix (Fin 10) (Fin 10) ℂ :=
  if a.val = 7 then ((1 / Real.sqrt 3 : ℝ) : ℂ) • NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU3_10 7
  else NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU3_10 a

private def myEmbed33barZ (Ar Ai : Matrix (Fin 3) (Fin 3) ℤ) :
    Matrix (Fin 10) (Fin 10) ℤ × Matrix (Fin 10) (Fin 10) ℤ :=
  (Matrix.of fun i j =>
      if h : i.val < 3 ∧ j.val < 3 then Ar ⟨i.val, h.1⟩ ⟨j.val, h.2⟩
      else if h' : (3 ≤ i.val ∧ i.val < 6) ∧ (3 ≤ j.val ∧ j.val < 6) then
        -(Ar ⟨j.val - 3, by omega⟩ ⟨i.val - 3, by omega⟩)
      else 0,
   Matrix.of fun i j =>
      if h : i.val < 3 ∧ j.val < 3 then Ai ⟨i.val, h.1⟩ ⟨j.val, h.2⟩
      else if h' : (3 ≤ i.val ∧ i.val < 6) ∧ (3 ≤ j.val ∧ j.val < 6) then
        -(Ai ⟨j.val - 3, by omega⟩ ⟨i.val - 3, by omega⟩)
      else 0)

private def myEmbed22barZ (Ar Ai : Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix (Fin 10) (Fin 10) ℤ × Matrix (Fin 10) (Fin 10) ℤ :=
  (Matrix.of fun i j =>
      if h : (6 ≤ i.val ∧ i.val < 8) ∧ (6 ≤ j.val ∧ j.val < 8) then
        Ar ⟨i.val - 6, by omega⟩ ⟨j.val - 6, by omega⟩
      else if h' : (8 ≤ i.val ∧ i.val < 10) ∧ (8 ≤ j.val ∧ j.val < 10) then
        -(Ar ⟨j.val - 8, by omega⟩ ⟨i.val - 8, by omega⟩)
      else 0,
   Matrix.of fun i j =>
      if h : (6 ≤ i.val ∧ i.val < 8) ∧ (6 ≤ j.val ∧ j.val < 8) then
        Ai ⟨i.val - 6, by omega⟩ ⟨j.val - 6, by omega⟩
      else if h' : (8 ≤ i.val ∧ i.val < 10) ∧ (8 ≤ j.val ∧ j.val < 10) then
        -(Ai ⟨j.val - 8, by omega⟩ ⟨i.val - 8, by omega⟩)
      else 0)

private def mySu3GellMannZ : Fin 8 → Matrix (Fin 3) (Fin 3) ℤ × Matrix (Fin 3) (Fin 3) ℤ
  | 0 => (!![0, 1, 0; 1, 0, 0; 0, 0, 0], 0)
  | 1 => (0, !![0, -1, 0; 1, 0, 0; 0, 0, 0])
  | 2 => (!![1, 0, 0; 0, -1, 0; 0, 0, 0], 0)
  | 3 => (!![0, 0, 1; 0, 0, 0; 1, 0, 0], 0)
  | 4 => (0, !![0, 0, -1; 0, 0, 0; 1, 0, 0])
  | 5 => (!![0, 0, 0; 0, 0, 1; 0, 1, 0], 0)
  | 6 => (0, !![0, 0, 0; 0, 0, -1; 0, 1, 0])
  | 7 => (!![1, 0, 0; 0, 1, 0; 0, 0, -2], 0)

private def mySu2PauliZ : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ
  | 0 => (!![0, 1; 1, 0], 0)
  | 1 => (0, !![0, -1; 1, 0])
  | 2 => (!![1, 0; 0, -1], 0)

private def su3_10Z (a : Fin 8) : Matrix (Fin 10) (Fin 10) ℤ × Matrix (Fin 10) (Fin 10) ℤ :=
  myEmbed33barZ (mySu3GellMannZ a).1 (mySu3GellMannZ a).2

private def su2_10Z (b : Fin 3) : Matrix (Fin 10) (Fin 10) ℤ × Matrix (Fin 10) (Fin 10) ℤ :=
  myEmbed22barZ (mySu2PauliZ b).1 (mySu2PauliZ b).2

private lemma genSU3_10_eq_0 :
    NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU3_10 0 =
      Core.giC (su3_10Z 0).1 (su3_10Z 0).2 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
private lemma genSU3_10_eq_1 :
    NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU3_10 1 =
      Core.giC (su3_10Z 1).1 (su3_10Z 1).2 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
private lemma genSU3_10_eq_2 :
    NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU3_10 2 =
      Core.giC (su3_10Z 2).1 (su3_10Z 2).2 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
private lemma genSU3_10_eq_3 :
    NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU3_10 3 =
      Core.giC (su3_10Z 3).1 (su3_10Z 3).2 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
private lemma genSU3_10_eq_4 :
    NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU3_10 4 =
      Core.giC (su3_10Z 4).1 (su3_10Z 4).2 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
private lemma genSU3_10_eq_5 :
    NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU3_10 5 =
      Core.giC (su3_10Z 5).1 (su3_10Z 5).2 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
private lemma genSU3_10_eq_6 :
    NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU3_10 6 =
      Core.giC (su3_10Z 6).1 (su3_10Z 6).2 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
private lemma genSU3_10_eq_7 :
    NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU3_10 7 =
      Core.giC (su3_10Z 7).1 (su3_10Z 7).2 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma genSU3_10_eq (a : Fin 8) :
    NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU3_10 a =
      Core.giC (su3_10Z a).1 (su3_10Z a).2 := by
  fin_cases a
  · exact genSU3_10_eq_0
  · exact genSU3_10_eq_1
  · exact genSU3_10_eq_2
  · exact genSU3_10_eq_3
  · exact genSU3_10_eq_4
  · exact genSU3_10_eq_5
  · exact genSU3_10_eq_6
  · exact genSU3_10_eq_7

private lemma genSU2_10_eq_0 :
    NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 0 =
      Core.giC (su2_10Z 0).1 (su2_10Z 0).2 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
private lemma genSU2_10_eq_1 :
    NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 1 =
      Core.giC (su2_10Z 1).1 (su2_10Z 1).2 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
private lemma genSU2_10_eq_2 :
    NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 2 =
      Core.giC (su2_10Z 2).1 (su2_10Z 2).2 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma genSU2_10_eq (b : Fin 3) :
    NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 b =
      Core.giC (su2_10Z b).1 (su2_10Z b).2 := by
  fin_cases b
  · exact genSU2_10_eq_0
  · exact genSU2_10_eq_1
  · exact genSU2_10_eq_2

private def myF_su3_raw2q (a b c : ℕ) : ℤ :=
  match a, b, c with
  | 0, 1, 2 => 2
  | 0, 3, 6 => 1 | 0, 4, 5 => -1
  | 1, 3, 5 => 1 | 1, 4, 6 => 1
  | 2, 3, 4 => 1 | 2, 5, 6 => -1
  | _, _, _ => 0

private def myF_su3_raw2r (a b c : ℕ) : ℤ :=
  match a, b, c with
  | 3, 4, 7 => 1 | 5, 6, 7 => 1
  | _, _, _ => 0

private def myF_su3_2q (a b c : Fin 8) : ℤ :=
  myF_su3_raw2q a.val b.val c.val + myF_su3_raw2q b.val c.val a.val +
    myF_su3_raw2q c.val a.val b.val - myF_su3_raw2q b.val a.val c.val -
    myF_su3_raw2q a.val c.val b.val - myF_su3_raw2q c.val b.val a.val

private def myF_su3_2r (a b c : Fin 8) : ℤ :=
  myF_su3_raw2r a.val b.val c.val + myF_su3_raw2r b.val c.val a.val +
    myF_su3_raw2r c.val a.val b.val - myF_su3_raw2r b.val a.val c.val -
    myF_su3_raw2r a.val c.val b.val - myF_su3_raw2r c.val b.val a.val

private noncomputable def myF_su3_raw (a b c : Fin 8) : ℝ :=
  ((myF_su3_raw2q a.val b.val c.val : ℤ) : ℝ) / 2 +
    ((myF_su3_raw2r a.val b.val c.val : ℤ) : ℝ) * (Real.sqrt 3 / 2)

private noncomputable def myF_su3 (a b c : Fin 8) : ℝ :=
  myF_su3_raw a b c + myF_su3_raw b c a + myF_su3_raw c a b -
    myF_su3_raw b a c - myF_su3_raw a c b - myF_su3_raw c b a

private lemma f_su3_eq_0 (b c : Fin 8) : Copy1GaugeAlgebra.f_su3 0 b c = myF_su3 0 b c := by
  fin_cases b <;> fin_cases c <;> rfl
private lemma f_su3_eq_1 (b c : Fin 8) : Copy1GaugeAlgebra.f_su3 1 b c = myF_su3 1 b c := by
  fin_cases b <;> fin_cases c <;> rfl
private lemma f_su3_eq_2 (b c : Fin 8) : Copy1GaugeAlgebra.f_su3 2 b c = myF_su3 2 b c := by
  fin_cases b <;> fin_cases c <;> rfl
private lemma f_su3_eq_3 (b c : Fin 8) : Copy1GaugeAlgebra.f_su3 3 b c = myF_su3 3 b c := by
  fin_cases b <;> fin_cases c <;> rfl
private lemma f_su3_eq_4 (b c : Fin 8) : Copy1GaugeAlgebra.f_su3 4 b c = myF_su3 4 b c := by
  fin_cases b <;> fin_cases c <;> rfl
private lemma f_su3_eq_5 (b c : Fin 8) : Copy1GaugeAlgebra.f_su3 5 b c = myF_su3 5 b c := by
  fin_cases b <;> fin_cases c <;> rfl
private lemma f_su3_eq_6 (b c : Fin 8) : Copy1GaugeAlgebra.f_su3 6 b c = myF_su3 6 b c := by
  fin_cases b <;> fin_cases c <;> rfl
private lemma f_su3_eq_7 (b c : Fin 8) : Copy1GaugeAlgebra.f_su3 7 b c = myF_su3 7 b c := by
  fin_cases b <;> fin_cases c <;> rfl

private lemma f_su3_eq_decomp (a b c : Fin 8) :
    (Copy1GaugeAlgebra.f_su3 a b c : ℂ) =
      (((myF_su3_2q a b c : ℤ) : ℂ) + ((myF_su3_2r a b c : ℤ) : ℂ) * (Real.sqrt 3 : ℂ)) / 2 := by
  have h : Copy1GaugeAlgebra.f_su3 a b c = myF_su3 a b c := by
    fin_cases a
    · exact f_su3_eq_0 b c
    · exact f_su3_eq_1 b c
    · exact f_su3_eq_2 b c
    · exact f_su3_eq_3 b c
    · exact f_su3_eq_4 b c
    · exact f_su3_eq_5 b c
    · exact f_su3_eq_6 b c
    · exact f_su3_eq_7 b c
  rw [h]
  unfold myF_su3 myF_su3_raw myF_su3_2q myF_su3_2r
  push_cast
  ring

private def su3_10_commK (a b c : Fin 8) : ℤ :=
  if a.val = 7 ∨ b.val = 7 then 3 * myF_su3_2r a b c
  else if c.val = 7 then myF_su3_2r a b c
  else myF_su3_2q a b c

private def giPairMul (p q : Matrix (Fin 10) (Fin 10) ℤ × Matrix (Fin 10) (Fin 10) ℤ) :
    Matrix (Fin 10) (Fin 10) ℤ × Matrix (Fin 10) (Fin 10) ℤ :=
  (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1)

private def giPairSmulI (p : Matrix (Fin 10) (Fin 10) ℤ × Matrix (Fin 10) (Fin 10) ℤ) :
    Matrix (Fin 10) (Fin 10) ℤ × Matrix (Fin 10) (Fin 10) ℤ :=
  (-p.2, p.1)

private def su3PairMul (p q : Matrix (Fin 3) (Fin 3) ℤ × Matrix (Fin 3) (Fin 3) ℤ) :
    Matrix (Fin 3) (Fin 3) ℤ × Matrix (Fin 3) (Fin 3) ℤ :=
  (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1)

private def su3Conj (p : Matrix (Fin 3) (Fin 3) ℤ × Matrix (Fin 3) (Fin 3) ℤ) :
    Matrix (Fin 3) (Fin 3) ℤ × Matrix (Fin 3) (Fin 3) ℤ :=
  (-p.1ᵀ, -p.2ᵀ)

private def su2PairMul (p q : Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ :=
  (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1)

private def su2Conj (p : Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ :=
  (-p.1ᵀ, -p.2ᵀ)

private def block33 (U L : Matrix (Fin 3) (Fin 3) ℤ) : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j =>
    if h : i.val < 3 ∧ j.val < 3 then U ⟨i.val, h.1⟩ ⟨j.val, h.2⟩
    else if h' : (3 ≤ i.val ∧ i.val < 6) ∧ (3 ≤ j.val ∧ j.val < 6) then
      L ⟨i.val - 3, by omega⟩ ⟨j.val - 3, by omega⟩
    else 0

private def block22 (U L : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j =>
    if h : (6 ≤ i.val ∧ i.val < 8) ∧ (6 ≤ j.val ∧ j.val < 8) then
      U ⟨i.val - 6, by omega⟩ ⟨j.val - 6, by omega⟩
    else if h' : (8 ≤ i.val ∧ i.val < 10) ∧ (8 ≤ j.val ∧ j.val < 10) then
      L ⟨i.val - 8, by omega⟩ ⟨j.val - 8, by omega⟩
    else 0

private lemma myEmbed33barZ_eq (Ar Ai : Matrix (Fin 3) (Fin 3) ℤ) :
    myEmbed33barZ Ar Ai = (block33 Ar (-Arᵀ), block33 Ai (-Aiᵀ)) := by
  refine Prod.ext (Matrix.ext fun i j => ?_) (Matrix.ext fun i j => ?_) <;>
    simp only [myEmbed33barZ, block33, Matrix.of_apply, Matrix.neg_apply, Matrix.transpose_apply]

private lemma myEmbed22barZ_eq (Ar Ai : Matrix (Fin 2) (Fin 2) ℤ) :
    myEmbed22barZ Ar Ai = (block22 Ar (-Arᵀ), block22 Ai (-Aiᵀ)) := by
  refine Prod.ext (Matrix.ext fun i j => ?_) (Matrix.ext fun i j => ?_) <;>
    simp only [myEmbed22barZ, block22, Matrix.of_apply, Matrix.neg_apply, Matrix.transpose_apply]

private lemma block33_zero : block33 0 0 = 0 := by
  ext i j; simp [block33]

private lemma block22_zero : block22 0 0 = 0 := by
  ext i j; simp [block22]

private lemma block33_add (U₁ L₁ U₂ L₂ : Matrix (Fin 3) (Fin 3) ℤ) :
    block33 U₁ L₁ + block33 U₂ L₂ = block33 (U₁ + U₂) (L₁ + L₂) := by
  ext i j
  simp only [Matrix.add_apply, block33, Matrix.of_apply]
  split_ifs <;> simp

private lemma block33_sub (U₁ L₁ U₂ L₂ : Matrix (Fin 3) (Fin 3) ℤ) :
    block33 U₁ L₁ - block33 U₂ L₂ = block33 (U₁ - U₂) (L₁ - L₂) := by
  ext i j
  simp only [Matrix.sub_apply, block33, Matrix.of_apply]
  split_ifs <;> simp

private lemma block33_neg (U L : Matrix (Fin 3) (Fin 3) ℤ) :
    -block33 U L = block33 (-U) (-L) := by
  ext i j
  simp only [Matrix.neg_apply, block33, Matrix.of_apply]
  split_ifs <;> simp

private lemma block33_smul (c : ℤ) (U L : Matrix (Fin 3) (Fin 3) ℤ) :
    c • block33 U L = block33 (c • U) (c • L) := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, block33, Matrix.of_apply]
  split_ifs <;> simp

private lemma block33_sum {ι : Type} (s : Finset ι)
    (U L : ι → Matrix (Fin 3) (Fin 3) ℤ) :
    (∑ k ∈ s, block33 (U k) (L k)) = block33 (∑ k ∈ s, U k) (∑ k ∈ s, L k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [block33_zero]
  | @insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx, ih,
      block33_add]

private lemma block22_add (U₁ L₁ U₂ L₂ : Matrix (Fin 2) (Fin 2) ℤ) :
    block22 U₁ L₁ + block22 U₂ L₂ = block22 (U₁ + U₂) (L₁ + L₂) := by
  ext i j
  simp only [Matrix.add_apply, block22, Matrix.of_apply]
  split_ifs <;> simp

private lemma block22_sub (U₁ L₁ U₂ L₂ : Matrix (Fin 2) (Fin 2) ℤ) :
    block22 U₁ L₁ - block22 U₂ L₂ = block22 (U₁ - U₂) (L₁ - L₂) := by
  ext i j
  simp only [Matrix.sub_apply, block22, Matrix.of_apply]
  split_ifs <;> simp

private lemma block22_neg (U L : Matrix (Fin 2) (Fin 2) ℤ) :
    -block22 U L = block22 (-U) (-L) := by
  ext i j
  simp only [Matrix.neg_apply, block22, Matrix.of_apply]
  split_ifs <;> simp

private lemma block22_smul (c : ℤ) (U L : Matrix (Fin 2) (Fin 2) ℤ) :
    c • block22 U L = block22 (c • U) (c • L) := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, block22, Matrix.of_apply]
  split_ifs <;> simp

private lemma block22_sum {ι : Type} (s : Finset ι)
    (U L : ι → Matrix (Fin 2) (Fin 2) ℤ) :
    (∑ k ∈ s, block22 (U k) (L k)) = block22 (∑ k ∈ s, U k) (∑ k ∈ s, L k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [block22_zero]
  | @insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx, ih,
      block22_add]

private lemma block33_trace (U L : Matrix (Fin 3) (Fin 3) ℤ) :
    (block33 U L).trace = U.trace + L.trace := by
  simp [Matrix.trace, Matrix.diag, block33, Fin.sum_univ_succ]; ring

private lemma block22_trace (U L : Matrix (Fin 2) (Fin 2) ℤ) :
    (block22 U L).trace = U.trace + L.trace := by
  simp [Matrix.trace, Matrix.diag, block22, Fin.sum_univ_succ]; ring

private lemma sum10_shift (a n : ℕ) (han : a + n ≤ 10) (f : Fin n → ℤ) :
    (∑ k : Fin 10, if hk : a ≤ k.val ∧ k.val < a + n then f ⟨k.val - a, by omega⟩ else 0) =
      ∑ j : Fin n, f j := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k : Fin 10 => a ≤ k.val ∧ k.val < a + n)]
  have hzero : (∑ k ∈ Finset.univ.filter (fun k : Fin 10 => ¬ (a ≤ k.val ∧ k.val < a + n)),
      if hk : a ≤ k.val ∧ k.val < a + n then f ⟨k.val - a, by omega⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun k hk => by
      simp only [(Finset.mem_filter.mp hk).2, ↓reduceDIte]
  rw [hzero, add_zero]
  refine Finset.sum_bij
    (fun k hk => ⟨k.val - a, by have := (Finset.mem_filter.mp hk).2; omega⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro k₁ hk₁ k₂ hk₂ heq
    have h1 := (Finset.mem_filter.mp hk₁).2
    have h2 := (Finset.mem_filter.mp hk₂).2
    ext; simp only [Fin.mk.injEq] at heq; omega
  · intro j _
    have hj := j.isLt
    refine ⟨⟨a + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
    ext; dsimp; omega
  · intro k hk
    have hmem := (Finset.mem_filter.mp hk).2
    split_ifs
    rfl

private lemma sum10_03 (f : Fin 3 → ℤ) :
    (∑ k : Fin 10, if hk : k.val < 3 then f ⟨k.val, hk⟩ else 0) = ∑ k : Fin 3, f k := by
  rw [← sum10_shift 0 3 (by omega) f]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hc1 hc2
  · congr 1
  · omega
  · omega
  · rfl

private lemma sum10_36 (f : Fin 3 → ℤ) :
    (∑ k : Fin 10, if hk : 3 ≤ k.val ∧ k.val < 6 then f ⟨k.val - 3, by omega⟩ else 0) =
      ∑ k : Fin 3, f k :=
  sum10_shift 3 3 (by omega) f

private lemma sum10_68 (f : Fin 2 → ℤ) :
    (∑ k : Fin 10, if hk : 6 ≤ k.val ∧ k.val < 8 then f ⟨k.val - 6, by omega⟩ else 0) =
      ∑ k : Fin 2, f k :=
  sum10_shift 6 2 (by omega) f

private lemma sum10_810 (f : Fin 2 → ℤ) :
    (∑ k : Fin 10, if hk : 8 ≤ k.val ∧ k.val < 10 then f ⟨k.val - 8, by omega⟩ else 0) =
      ∑ k : Fin 2, f k :=
  sum10_shift 8 2 (by omega) f

private lemma block33_mul (U₁ L₁ U₂ L₂ : Matrix (Fin 3) (Fin 3) ℤ) :
    block33 U₁ L₁ * block33 U₂ L₂ = block33 (U₁ * U₂) (L₁ * L₂) := by
  ext i j
  simp only [Matrix.mul_apply, block33, Matrix.of_apply]
  by_cases hi1 : i.val < 3
  · by_cases hj1 : j.val < 3
    · simp only [hi1, hj1, and_self, ↓reduceDIte]
      rw [← sum10_03 (fun k => U₁ ⟨i.val, hi1⟩ k * U₂ k ⟨j.val, hj1⟩)]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k.val < 3
      · split_ifs <;> first | rfl | omega | (exfalso; simp_all)
      · split_ifs <;> first | exact mul_zero 0 | omega
    · have hnij : ¬ (i.val < 3 ∧ j.val < 3) := fun h => hj1 h.2
      have hni2 : ¬ ((3 ≤ i.val ∧ i.val < 6) ∧ (3 ≤ j.val ∧ j.val < 6)) := fun h => by omega
      simp only [hnij, hni2, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs <;> omega
  · by_cases hi2 : 3 ≤ i.val ∧ i.val < 6
    · by_cases hj2 : 3 ≤ j.val ∧ j.val < 6
      · have hnij : ¬ (i.val < 3 ∧ j.val < 3) := fun h => by omega
        simp only [hnij, hi2, hj2, and_self, ↓reduceDIte]
        rw [← sum10_36 (fun k => L₁ ⟨i.val - 3, by omega⟩ k * L₂ k ⟨j.val - 3, by omega⟩)]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : 3 ≤ k.val ∧ k.val < 6
        · split_ifs <;> first | rfl | omega | (exfalso; simp_all)
        · split_ifs <;> first | exact mul_zero 0 | omega
      · have hnij : ¬ (i.val < 3 ∧ j.val < 3) := fun h => by omega
        have hni2 : ¬ ((3 ≤ i.val ∧ i.val < 6) ∧ (3 ≤ j.val ∧ j.val < 6)) := fun h => hj2 h.2
        simp only [hnij, hni2, ↓reduceDIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        split_ifs <;> omega
    · have hnij : ¬ (i.val < 3 ∧ j.val < 3) := fun h => hi1 h.1
      have hni2 : ¬ ((3 ≤ i.val ∧ i.val < 6) ∧ (3 ≤ j.val ∧ j.val < 6)) := fun h => hi2 h.1
      simp only [hnij, hni2, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs <;> omega

private lemma block22_mul (U₁ L₁ U₂ L₂ : Matrix (Fin 2) (Fin 2) ℤ) :
    block22 U₁ L₁ * block22 U₂ L₂ = block22 (U₁ * U₂) (L₁ * L₂) := by
  ext i j
  simp only [Matrix.mul_apply, block22, Matrix.of_apply]
  by_cases hi1 : 6 ≤ i.val ∧ i.val < 8
  · by_cases hj1 : 6 ≤ j.val ∧ j.val < 8
    · simp only [hi1, hj1, and_self, ↓reduceDIte]
      rw [← sum10_68 (fun k => U₁ ⟨i.val - 6, by omega⟩ k * U₂ k ⟨j.val - 6, by omega⟩)]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : 6 ≤ k.val ∧ k.val < 8
      · split_ifs <;> first | rfl | omega | (exfalso; simp_all)
      · split_ifs <;> first | exact mul_zero 0 | omega
    · have hnij : ¬ ((6 ≤ i.val ∧ i.val < 8) ∧ (6 ≤ j.val ∧ j.val < 8)) := fun h => hj1 h.2
      have hni2 : ¬ ((8 ≤ i.val ∧ i.val < 10) ∧ (8 ≤ j.val ∧ j.val < 10)) := fun h => by omega
      simp only [hnij, hni2, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs <;> omega
  · by_cases hi2 : 8 ≤ i.val ∧ i.val < 10
    · by_cases hj2 : 8 ≤ j.val ∧ j.val < 10
      · have hnij : ¬ ((6 ≤ i.val ∧ i.val < 8) ∧ (6 ≤ j.val ∧ j.val < 8)) := fun h => by omega
        simp only [hnij, hi2, hj2, and_self, ↓reduceDIte]
        rw [← sum10_810 (fun k => L₁ ⟨i.val - 8, by omega⟩ k * L₂ k ⟨j.val - 8, by omega⟩)]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : 8 ≤ k.val ∧ k.val < 10
        · split_ifs <;> first | rfl | omega | (exfalso; simp_all)
        · split_ifs <;> first | exact mul_zero 0 | omega
      · have hnij : ¬ ((6 ≤ i.val ∧ i.val < 8) ∧ (6 ≤ j.val ∧ j.val < 8)) := fun h => by omega
        have hni2 : ¬ ((8 ≤ i.val ∧ i.val < 10) ∧ (8 ≤ j.val ∧ j.val < 10)) := fun h => hj2 h.2
        simp only [hnij, hni2, ↓reduceDIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        split_ifs <;> omega
    · have hnij : ¬ ((6 ≤ i.val ∧ i.val < 8) ∧ (6 ≤ j.val ∧ j.val < 8)) := fun h => hi1 h.1
      have hni2 : ¬ ((8 ≤ i.val ∧ i.val < 10) ∧ (8 ≤ j.val ∧ j.val < 10)) := fun h => hi2 h.1
      simp only [hnij, hni2, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs <;> omega

private lemma block33_mul_block22 (U₁ L₁ : Matrix (Fin 3) (Fin 3) ℤ)
    (U₂ L₂ : Matrix (Fin 2) (Fin 2) ℤ) :
    block33 U₁ L₁ * block22 U₂ L₂ = 0 := by
  ext i j
  simp only [Matrix.mul_apply, block33, block22, Matrix.of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  split_ifs <;> omega

private lemma block22_mul_block33 (U₂ L₂ : Matrix (Fin 2) (Fin 2) ℤ)
    (U₁ L₁ : Matrix (Fin 3) (Fin 3) ℤ) :
    block22 U₂ L₂ * block33 U₁ L₁ = 0 := by
  ext i j
  simp only [Matrix.mul_apply, block33, block22, Matrix.of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  split_ifs <;> omega

private lemma diag_comm_of_support (d : Fin 10 → ℤ) (A : Matrix (Fin 10) (Fin 10) ℤ)
    (h : ∀ i j : Fin 10, A i j ≠ 0 → d i = d j) :
    Matrix.diagonal d * A = A * Matrix.diagonal d := by
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hij : A i j = 0
  · simp [hij]
  · rw [h i j hij, mul_comm]

private lemma sixY10_diagZ_piecewise :
    ∀ i : Fin 10, NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.sixY10_diagZ i =
      if i.val < 3 then -2 else if i.val < 6 then 2 else if i.val < 8 then 3 else -3 := by
  decide

private lemma block33_comm_sixY (U L : Matrix (Fin 3) (Fin 3) ℤ) :
    Matrix.diagonal NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.sixY10_diagZ * block33 U L =
      block33 U L * Matrix.diagonal NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.sixY10_diagZ := by
  refine diag_comm_of_support _ _ fun i j hij => ?_
  rw [sixY10_diagZ_piecewise i, sixY10_diagZ_piecewise j]
  simp only [block33, Matrix.of_apply] at hij
  split_ifs at hij with h1 h2
  · simp [h1.1, h1.2]
  · have hni : ¬ i.val < 3 := by omega
    have hnj : ¬ j.val < 3 := by omega
    simp [hni, hnj, h2.1.2, h2.2.2]
  · exact absurd rfl hij

private lemma block22_comm_sixY (U L : Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix.diagonal NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.sixY10_diagZ * block22 U L =
      block22 U L * Matrix.diagonal NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.sixY10_diagZ := by
  refine diag_comm_of_support _ _ fun i j hij => ?_
  rw [sixY10_diagZ_piecewise i, sixY10_diagZ_piecewise j]
  simp only [block22, Matrix.of_apply] at hij
  split_ifs at hij with h1 h2
  · have hi3 : ¬ i.val < 3 := by omega
    have hj3 : ¬ j.val < 3 := by omega
    have hi6 : ¬ i.val < 6 := by omega
    have hj6 : ¬ j.val < 6 := by omega
    simp [hi3, hj3, hi6, hj6, h1.1.2, h1.2.2]
  · have hi3 : ¬ i.val < 3 := by omega
    have hj3 : ¬ j.val < 3 := by omega
    have hi6 : ¬ i.val < 6 := by omega
    have hj6 : ¬ j.val < 6 := by omega
    have hi8 : ¬ i.val < 8 := by omega
    have hj8 : ¬ j.val < 8 := by omega
    simp [hi3, hj3, hi6, hj6, hi8, hj8]
  · exact absurd rfl hij

private lemma giPairMul_block33 (p q : Matrix (Fin 3) (Fin 3) ℤ × Matrix (Fin 3) (Fin 3) ℤ) :
    giPairMul (myEmbed33barZ p.1 p.2) (myEmbed33barZ q.1 q.2) =
      (block33 (su3PairMul p q).1 (su3PairMul (su3Conj p) (su3Conj q)).1,
       block33 (su3PairMul p q).2 (su3PairMul (su3Conj p) (su3Conj q)).2) := by
  rw [myEmbed33barZ_eq, myEmbed33barZ_eq]
  refine Prod.ext ?_ ?_ <;>
    simp only [giPairMul, block33_mul, block33_sub, block33_add, su3PairMul, su3Conj]

private lemma giPairMul_block22 (p q : Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ) :
    giPairMul (myEmbed22barZ p.1 p.2) (myEmbed22barZ q.1 q.2) =
      (block22 (su2PairMul p q).1 (su2PairMul (su2Conj p) (su2Conj q)).1,
       block22 (su2PairMul p q).2 (su2PairMul (su2Conj p) (su2Conj q)).2) := by
  rw [myEmbed22barZ_eq, myEmbed22barZ_eq]
  refine Prod.ext ?_ ?_ <;>
    simp only [giPairMul, block22_mul, block22_sub, block22_add, su2PairMul, su2Conj]

private def so10_10pletBool : Bool :=
  ((List.finRange 8).all fun a => (List.finRange 8).all fun b =>
    let pa := mySu3GellMannZ a
    let pb := mySu3GellMannZ b
    let ab := su3PairMul pa pb
    let ba := su3PairMul pb pa
    let abc := su3PairMul (su3Conj pa) (su3Conj pb)
    let bac := su3PairMul (su3Conj pb) (su3Conj pa)
    matEqBool (ab.1 - ba.1) (∑ c : Fin 8, su3_10_commK a b c • (-(mySu3GellMannZ c).2)) &&
    matEqBool (abc.1 - bac.1) (∑ c : Fin 8, su3_10_commK a b c • (-(-(mySu3GellMannZ c).2)ᵀ)) &&
    matEqBool (ab.2 - ba.2) (∑ c : Fin 8, su3_10_commK a b c • (mySu3GellMannZ c).1) &&
    matEqBool (abc.2 - bac.2) (∑ c : Fin 8, su3_10_commK a b c • (-(mySu3GellMannZ c).1ᵀ))) &&
  ((List.finRange 8).all fun a => (List.finRange 8).all fun b => (List.finRange 8).all fun c =>
    (if a.val = 7 ∨ b.val = 7 then (myF_su3_2q a b c == 0) && (myF_su3_2r a b 7 == 0) else true) &&
    (if a.val ≠ 7 ∧ b.val ≠ 7 ∧ c.val = 7 then myF_su3_2q a b 7 == 0 else true) &&
    (if a.val ≠ 7 ∧ b.val ≠ 7 ∧ c.val ≠ 7 then myF_su3_2r a b c == 0 else true)) &&
  ((List.finRange 3).all fun a => (List.finRange 3).all fun b =>
    if h : a ≠ b then
      let c : Fin 3 := ⟨3 - a.val - b.val, by have := Fin.val_ne_of_ne h; omega⟩
      let sgn : ℤ := if (a.val + 1) % 3 = b.val then 1 else -1
      let pa := mySu2PauliZ a
      let pb := mySu2PauliZ b
      let pc := mySu2PauliZ c
      let ab := su2PairMul pa pb
      let ba := su2PairMul pb pa
      let abc := su2PairMul (su2Conj pa) (su2Conj pb)
      let bac := su2PairMul (su2Conj pb) (su2Conj pa)
      matEqBool (ab.1 - ba.1) ((2 * sgn) • (-pc.2)) &&
      matEqBool (abc.1 - bac.1) ((2 * sgn) • (-(-pc.2ᵀ))) &&
      matEqBool (ab.2 - ba.2) ((2 * sgn) • pc.1) &&
      matEqBool (abc.2 - bac.2) ((2 * sgn) • (-pc.1ᵀ))
    else true) &&
  (matEqBool (∑ b : Fin 3, (su2PairMul (mySu2PauliZ b) (mySu2PauliZ b)).1)
      (Matrix.diagonal fun _ : Fin 2 => 3) &&
    matEqBool (∑ b : Fin 3, (su2PairMul (su2Conj (mySu2PauliZ b)) (su2Conj (mySu2PauliZ b))).1)
      (Matrix.diagonal fun _ : Fin 2 => 3) &&
    matEqBool (∑ b : Fin 3, (su2PairMul (mySu2PauliZ b) (mySu2PauliZ b)).2) 0 &&
    matEqBool (∑ b : Fin 3, (su2PairMul (su2Conj (mySu2PauliZ b)) (su2Conj (mySu2PauliZ b))).2) 0 &&
    matEqBool ((3 : ℤ) • (∑ a ∈ (Finset.univ.filter fun a : Fin 8 => a.val < 7),
        (su3PairMul (mySu3GellMannZ a) (mySu3GellMannZ a)).1) +
        (su3PairMul (mySu3GellMannZ 7) (mySu3GellMannZ 7)).1)
      (Matrix.diagonal fun _ : Fin 3 => 16) &&
    matEqBool ((3 : ℤ) • (∑ a ∈ (Finset.univ.filter fun a : Fin 8 => a.val < 7),
        (su3PairMul (su3Conj (mySu3GellMannZ a)) (su3Conj (mySu3GellMannZ a))).1) +
        (su3PairMul (su3Conj (mySu3GellMannZ 7)) (su3Conj (mySu3GellMannZ 7))).1)
      (Matrix.diagonal fun _ : Fin 3 => 16) &&
    matEqBool ((3 : ℤ) • (∑ a ∈ (Finset.univ.filter fun a : Fin 8 => a.val < 7),
        (su3PairMul (mySu3GellMannZ a) (mySu3GellMannZ a)).2) +
        (su3PairMul (mySu3GellMannZ 7) (mySu3GellMannZ 7)).2) 0 &&
    matEqBool ((3 : ℤ) • (∑ a ∈ (Finset.univ.filter fun a : Fin 8 => a.val < 7),
        (su3PairMul (su3Conj (mySu3GellMannZ a)) (su3Conj (mySu3GellMannZ a))).2) +
        (su3PairMul (su3Conj (mySu3GellMannZ 7)) (su3Conj (mySu3GellMannZ 7))).2) 0 &&
    ((List.finRange 8).all fun a =>
      ((su3PairMul (mySu3GellMannZ a) (mySu3GellMannZ a)).1.trace +
        (su3PairMul (su3Conj (mySu3GellMannZ a)) (su3Conj (mySu3GellMannZ a))).1.trace ==
        (if a.val = 7 then 12 else 4)) &&
      ((su3PairMul (mySu3GellMannZ a) (mySu3GellMannZ a)).2.trace +
        (su3PairMul (su3Conj (mySu3GellMannZ a)) (su3Conj (mySu3GellMannZ a))).2.trace == 0)) &&
    ((List.finRange 3).all fun b =>
      ((su2PairMul (mySu2PauliZ b) (mySu2PauliZ b)).1.trace +
        (su2PairMul (su2Conj (mySu2PauliZ b)) (su2Conj (mySu2PauliZ b))).1.trace == 4) &&
      ((su2PairMul (mySu2PauliZ b) (mySu2PauliZ b)).2.trace +
        (su2PairMul (su2Conj (mySu2PauliZ b)) (su2Conj (mySu2PauliZ b))).2.trace == 0)))

private lemma so10_10pletBool_chk : so10_10pletBool = true := by decide +kernel

private lemma so10_10plet_checks :
    (∀ a b : Fin 8,
      (giPairMul (su3_10Z a) (su3_10Z b)).1 - (giPairMul (su3_10Z b) (su3_10Z a)).1 =
        ∑ c : Fin 8, su3_10_commK a b c • (giPairSmulI (su3_10Z c)).1 ∧
      (giPairMul (su3_10Z a) (su3_10Z b)).2 - (giPairMul (su3_10Z b) (su3_10Z a)).2 =
        ∑ c : Fin 8, su3_10_commK a b c • (giPairSmulI (su3_10Z c)).2) ∧
    (∀ a b c : Fin 8,
      ((a.val = 7 ∨ b.val = 7) → myF_su3_2q a b c = 0 ∧ myF_su3_2r a b 7 = 0) ∧
      ((a.val ≠ 7 ∧ b.val ≠ 7 ∧ c.val = 7) → myF_su3_2q a b 7 = 0) ∧
      ((a.val ≠ 7 ∧ b.val ≠ 7 ∧ c.val ≠ 7) → myF_su3_2r a b c = 0)) ∧
    (∀ (a b : Fin 3) (hab : a ≠ b),
      let c : Fin 3 := ⟨3 - a.val - b.val, by have := Fin.val_ne_of_ne hab; omega⟩
      let sgn : ℤ := if (a.val + 1) % 3 = b.val then 1 else -1
      (giPairMul (su2_10Z a) (su2_10Z b)).1 - (giPairMul (su2_10Z b) (su2_10Z a)).1 =
        (2 * sgn) • (giPairSmulI (su2_10Z c)).1 ∧
      (giPairMul (su2_10Z a) (su2_10Z b)).2 - (giPairMul (su2_10Z b) (su2_10Z a)).2 =
        (2 * sgn) • (giPairSmulI (su2_10Z c)).2) ∧
    (∀ (a : Fin 8) (b : Fin 3),
      giPairMul (su3_10Z a) (su2_10Z b) = giPairMul (su2_10Z b) (su3_10Z a) ∧
      giPairMul (Matrix.diagonal NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.sixY10_diagZ, 0)
        (su3_10Z a) =
        giPairMul (su3_10Z a)
          (Matrix.diagonal NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.sixY10_diagZ, 0) ∧
      giPairMul (Matrix.diagonal NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.sixY10_diagZ, 0)
        (su2_10Z b) =
        giPairMul (su2_10Z b)
          (Matrix.diagonal NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.sixY10_diagZ, 0)) ∧
    ((∑ b : Fin 3, (giPairMul (su2_10Z b) (su2_10Z b)).1) =
        Matrix.diagonal (fun i : Fin 10 => if 6 ≤ i.val then 3 else 0) ∧
     (∑ b : Fin 3, (giPairMul (su2_10Z b) (su2_10Z b)).2) = 0 ∧
     ((3 : ℤ) • (∑ a ∈ (Finset.univ.filter fun a : Fin 8 => a.val < 7),
        (giPairMul (su3_10Z a) (su3_10Z a)).1) +
        (giPairMul (su3_10Z 7) (su3_10Z 7)).1) =
        Matrix.diagonal (fun i : Fin 10 => if i.val < 6 then 16 else 0) ∧
     ((3 : ℤ) • (∑ a ∈ (Finset.univ.filter fun a : Fin 8 => a.val < 7),
        (giPairMul (su3_10Z a) (su3_10Z a)).2) +
        (giPairMul (su3_10Z 7) (su3_10Z 7)).2) = 0 ∧
     (∀ a : Fin 8,
       (giPairMul (su3_10Z a) (su3_10Z a)).1.trace = (if a.val = 7 then 12 else 4) ∧
       (giPairMul (su3_10Z a) (su3_10Z a)).2.trace = 0) ∧
     (∀ b : Fin 3,
       (giPairMul (su2_10Z b) (su2_10Z b)).1.trace = 4 ∧
       (giPairMul (su2_10Z b) (su2_10Z b)).2.trace = 0)) := by
  have h := so10_10pletBool_chk
  simp only [so10_10pletBool, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hp1, hp2⟩, hp3⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨hc1u, hc1l⟩, hc2u⟩, hc2l⟩, hc3u⟩, hc3l⟩, hc4u⟩, hc4l⟩,
    hc5⟩, hc6⟩⟩
  have hdiag2 : Matrix.diagonal (fun i : Fin 10 => if 6 ≤ i.val then (3 : ℤ) else 0) =
      block22 (Matrix.diagonal fun _ : Fin 2 => 3) (Matrix.diagonal fun _ : Fin 2 => 3) := by
    ext i j
    have hi := i.isLt
    simp only [Matrix.diagonal_apply, block22, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      split_ifs <;> first | rfl | omega
    · simp only [hij, ↓reduceIte, Fin.mk.injEq]
      split_ifs <;> first | rfl | (exfalso; apply hij; exact Fin.ext (by omega))
  have hdiag3 : Matrix.diagonal (fun i : Fin 10 => if i.val < 6 then (16 : ℤ) else 0) =
      block33 (Matrix.diagonal fun _ : Fin 3 => 16) (Matrix.diagonal fun _ : Fin 3 => 16) := by
    ext i j
    simp only [Matrix.diagonal_apply, block33, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      split_ifs <;> first | rfl | omega
    · simp only [hij, ↓reduceIte, Fin.mk.injEq]
      split_ifs <;> first | rfl | (exfalso; apply hij; exact Fin.ext (by omega))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    have hx := List.all_eq_true.mp (List.all_eq_true.mp hp1 a (List.mem_finRange a)) b
      (List.mem_finRange b)
    simp only [Bool.and_eq_true, matEqBool_iff] at hx
    rcases hx with ⟨⟨⟨hu1, hl1⟩, hu2⟩, hl2⟩
    have hsm1 : ∀ c : Fin 8, (giPairSmulI (su3_10Z c)).1 =
        block33 (-(mySu3GellMannZ c).2) (-(-(mySu3GellMannZ c).2)ᵀ) := fun c => by
      simp [giPairSmulI, su3_10Z, myEmbed33barZ_eq, block33_neg]
    have hsm2 : ∀ c : Fin 8, (giPairSmulI (su3_10Z c)).2 =
        block33 (mySu3GellMannZ c).1 (-(mySu3GellMannZ c).1ᵀ) := fun c => by
      simp [giPairSmulI, su3_10Z, myEmbed33barZ_eq]
    constructor
    · simp_rw [hsm1]
      simp only [su3_10Z, giPairMul_block33, block33_sub, block33_smul, block33_sum]
      rw [hu1, hl1]
    · simp_rw [hsm2]
      simp only [su3_10Z, giPairMul_block33, block33_sub, block33_smul, block33_sum]
      rw [hu2, hl2]
  · intro a b c
    have hx := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hp2 a
      (List.mem_finRange a)) b (List.mem_finRange b)) c (List.mem_finRange c)
    simp only [Bool.and_eq_true] at hx
    refine ⟨fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
    · simpa [h1, Bool.and_eq_true, beq_iff_eq] using hx.1.1
    · simpa [h2, beq_iff_eq] using hx.1.2
    · simpa [h3, beq_iff_eq] using hx.2
  · intro a b hab c sgn
    have dite_eq_true_of_pos : ∀ {P : Prop} [Decidable P] {f : P → Bool},
        (if hp : P then f hp else true) = true → ∀ hp : P, f hp = true := by
      intro P _ f h hp
      split_ifs at h
      exact h
    have hx := dite_eq_true_of_pos
      (List.all_eq_true.mp (List.all_eq_true.mp hp3 a (List.mem_finRange a)) b
        (List.mem_finRange b)) hab
    simp only [Bool.and_eq_true, matEqBool_iff] at hx
    rcases hx with ⟨⟨⟨hu1, hl1⟩, hu2⟩, hl2⟩
    have hsm1 : (giPairSmulI (su2_10Z c)).1 =
        block22 (-(mySu2PauliZ c).2) (-(-(mySu2PauliZ c).2ᵀ)) := by
      simp [giPairSmulI, su2_10Z, myEmbed22barZ_eq, block22_neg]
    have hsm2 : (giPairSmulI (su2_10Z c)).2 =
        block22 (mySu2PauliZ c).1 (-(mySu2PauliZ c).1ᵀ) := by
      simp [giPairSmulI, su2_10Z, myEmbed22barZ_eq]
    constructor
    · simp_rw [hsm1]
      simp only [su2_10Z, giPairMul_block22, block22_sub, block22_smul]
      rw [hu1, hl1]
    · simp_rw [hsm2]
      simp only [su2_10Z, giPairMul_block22, block22_sub, block22_smul]
      rw [hu2, hl2]
  · intro a b
    refine ⟨?_, ?_, ?_⟩
    · simp only [su3_10Z, su2_10Z, myEmbed33barZ_eq, myEmbed22barZ_eq, giPairMul,
        block33_mul_block22, block22_mul_block33, sub_zero, add_zero]
    · refine Prod.ext ?_ ?_ <;>
        simp only [su3_10Z, myEmbed33barZ_eq, giPairMul, Matrix.mul_zero, Matrix.zero_mul,
          sub_zero, add_zero, zero_add] <;>
        exact block33_comm_sixY _ _
    · refine Prod.ext ?_ ?_ <;>
        simp only [su2_10Z, myEmbed22barZ_eq, giPairMul, Matrix.mul_zero, Matrix.zero_mul,
          sub_zero, add_zero, zero_add] <;>
        exact block22_comm_sixY _ _
  · simp only [su2_10Z, giPairMul_block22, block22_sum]
    rw [(matEqBool_iff _ _).mp hc1u, (matEqBool_iff _ _).mp hc1l, hdiag2]
  · simp only [su2_10Z, giPairMul_block22, block22_sum]
    rw [(matEqBool_iff _ _).mp hc2u, (matEqBool_iff _ _).mp hc2l, block22_zero]
  · simp only [su3_10Z, giPairMul_block33, block33_sum, block33_smul, block33_add]
    rw [(matEqBool_iff _ _).mp hc3u, (matEqBool_iff _ _).mp hc3l, hdiag3]
  · simp only [su3_10Z, giPairMul_block33, block33_sum, block33_smul, block33_add]
    rw [(matEqBool_iff _ _).mp hc4u, (matEqBool_iff _ _).mp hc4l, block33_zero]
  · intro a
    have hx := List.all_eq_true.mp hc5 a (List.mem_finRange a)
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    simp only [su3_10Z, giPairMul_block33, block33_trace]
    exact hx
  · intro b
    have hx := List.all_eq_true.mp hc6 b (List.mem_finRange b)
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    simp only [su2_10Z, giPairMul_block22, block22_trace]
    exact hx

private lemma giC_giPairMul (p q : Matrix (Fin 10) (Fin 10) ℤ × Matrix (Fin 10) (Fin 10) ℤ) :
    Core.giC p.1 p.2 * Core.giC q.1 q.2 = Core.giC (giPairMul p q).1 (giPairMul p q).2 :=
  Core.giC_mul p.1 p.2 q.1 q.2

private lemma giC_giPairSmulI (p : Matrix (Fin 10) (Fin 10) ℤ × Matrix (Fin 10) (Fin 10) ℤ) :
    Core.giC (giPairSmulI p).1 (giPairSmulI p).2 = Complex.I • Core.giC p.1 p.2 :=
  (Core.giC_smul_I p.1 p.2).symm

private lemma giC_sum_smul (f : Fin 8 → ℤ)
    (g : Fin 8 → Matrix (Fin 10) (Fin 10) ℤ × Matrix (Fin 10) (Fin 10) ℤ) :
    (∑ c : Fin 8, (f c : ℂ) • Core.giC (g c).1 (g c).2) =
      Core.giC (∑ c : Fin 8, f c • (g c).1) (∑ c : Fin 8, f c • (g c).2) := by
  have h1 : ∀ S : Finset (Fin 8),
      (∑ c ∈ S, (f c : ℂ) • Core.giC (g c).1 (g c).2) =
        Core.giC (∑ c ∈ S, f c • (g c).1) (∑ c ∈ S, f c • (g c).2) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [Core.giC_zero]
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx, ih,
        Core.giC_smul_int, Core.giC_add]
  exact h1 Finset.univ

private lemma su3_10_commK_77 : ∀ c : Fin 8, su3_10_commK 7 7 c = 0 := by decide

private lemma myF_su3_2r_77 : ∀ c : Fin 8, myF_su3_2r 7 7 c = 0 := by decide

private lemma genSU3_10_norm_7 :
    genSU3_10_norm 7 = ((1 / Real.sqrt 3 : ℝ) : ℂ) •
      NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU3_10 7 := by
  unfold genSU3_10_norm
  simp

private lemma genSU3_10_norm_ne {a : Fin 8} (ha : a.val ≠ 7) :
    genSU3_10_norm a = NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU3_10 a := by
  unfold genSU3_10_norm
  simp [ha]

/-- **Target 7 (`CRY-472`):** Derives full `su(2)_L` and `su(3)_c` Lie algebra closure (matching
`Copy1GaugeAlgebra.f_su3`), mutual commutation across `SU(3)_c`, `SU(2)_L`, and `U(1)_Y`
(`genSU3_10_norm`, `genSU2_10`, and `Y10_C`), exact Casimir eigenvalues `3/4` and `4/3`, and the
canonical `I(10) = 1` / `(3/5) Tr(Y10_C^2) = 1` Dynkin normalization directly on
`NonDegenerateDTFlavorNoGo` 10-plet generators. -/
theorem SO10_10Plet_LieBrackets_Casimirs_And_DynkinIndex :
    (∀ (a b : Fin 3) (hab : a ≠ b),
      let c : Fin 3 := ⟨3 - a.val - b.val, by have := Fin.val_ne_of_ne hab; omega⟩
      let sgn : ℂ := if (a.val + 1) % 3 = b.val then 1 else -1
      NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 a *
          NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 b -
        NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 b *
          NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 a =
        (2 * Complex.I * sgn) • NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 c) ∧
    (∀ a b : Fin 8,
      genSU3_10_norm a * genSU3_10_norm b - genSU3_10_norm b * genSU3_10_norm a =
        ∑ c : Fin 8, (2 * Complex.I * (Copy1GaugeAlgebra.f_su3 a b c : ℂ)) • genSU3_10_norm c) ∧
    (∀ (a : Fin 8) (b : Fin 3),
      genSU3_10_norm a * NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 b =
        NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 b * genSU3_10_norm a ∧
      NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Y10_C * genSU3_10_norm a =
        genSU3_10_norm a * NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Y10_C ∧
      NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Y10_C *
          NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 b =
        NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 b *
          NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Y10_C) ∧
    ((∑ b : Fin 3, ((1 / 2 : ℂ) • NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 b) ^ 2) =
        Matrix.diagonal (fun i : Fin 10 => if 6 ≤ i.val then (3 / 4 : ℂ) else 0) ∧
     (∑ a : Fin 8, ((1 / 2 : ℂ) • genSU3_10_norm a) ^ 2) =
        Matrix.diagonal (fun i : Fin 10 => if i.val < 6 then (4 / 3 : ℂ) else 0) ∧
     (∀ a : Fin 8, Matrix.trace (((1 / 2 : ℂ) • genSU3_10_norm a) ^ 2) = 1) ∧
     (∀ b : Fin 3,
       Matrix.trace (((1 / 2 : ℂ) • NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 b) ^ 2) = 1) ∧
     Matrix.trace (NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Y10_C ^ 2) = (5 / 3 : ℂ) ∧
     (3 / 5 : ℂ) * Matrix.trace (NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Y10_C ^ 2) = 1) := by
  rcases so10_10plet_checks with ⟨hsu3_Z, hf_zero, hsu2_Z, hcomm_Z, hcas_Z⟩
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hs3_sq : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  let invS : ℂ := ((1 / Real.sqrt 3 : ℝ) : ℂ)
  have hinvS_mul : invS * (Real.sqrt 3 : ℂ) = 1 := by
    simp only [invS, one_div]; push_cast; exact inv_mul_cancel₀ hs3_ne
  have hinvS_3 : invS * 3 = (Real.sqrt 3 : ℂ) := by
    calc invS * 3 = invS * ((Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)) := by rw [hs3_sq]
      _ = (invS * (Real.sqrt 3 : ℂ)) * (Real.sqrt 3 : ℂ) := by ring
      _ = 1 * (Real.sqrt 3 : ℂ) := by rw [hinvS_mul]
      _ = (Real.sqrt 3 : ℂ) := one_mul _
  have hsu2_br : ∀ (a b : Fin 3) (hab : a ≠ b),
      let c : Fin 3 := ⟨3 - a.val - b.val, by have := Fin.val_ne_of_ne hab; omega⟩
      let sgn : ℂ := if (a.val + 1) % 3 = b.val then 1 else -1
      NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 a *
          NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 b -
        NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 b *
          NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 a =
        (2 * Complex.I * sgn) • NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 c := by
    intro a b hab c sgn
    rcases hsu2_Z a b hab with ⟨h1, h2⟩
    rw [genSU2_10_eq a, genSU2_10_eq b, genSU2_10_eq c, giC_giPairMul, giC_giPairMul,
      Core.giC_sub, h1, h2, ← Core.giC_smul_int, giC_giPairSmulI, smul_smul]
    congr 1
    dsimp only [sgn]
    split_ifs <;> push_cast <;> ring
  have hsu3_raw_br : ∀ a b : Fin 8,
      NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU3_10 a *
          NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU3_10 b -
        NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU3_10 b *
          NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU3_10 a =
        ∑ c : Fin 8, (Complex.I * (su3_10_commK a b c : ℂ)) •
          NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU3_10 c := by
    intro a b
    rcases hsu3_Z a b with ⟨h1, h2⟩
    rw [genSU3_10_eq a, genSU3_10_eq b, giC_giPairMul, giC_giPairMul, Core.giC_sub, h1, h2,
      ← giC_sum_smul (su3_10_commK a b) (fun c => giPairSmulI (su3_10Z c))]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [genSU3_10_eq c, giC_giPairSmulI, smul_smul, mul_comm]
  have hsu3_br : ∀ a b : Fin 8,
      genSU3_10_norm a * genSU3_10_norm b - genSU3_10_norm b * genSU3_10_norm a =
        ∑ c : Fin 8, (2 * Complex.I * (Copy1GaugeAlgebra.f_su3 a b c : ℂ)) • genSU3_10_norm c := by
    intro a b
    have hcoeff_match : ∀ c : Fin 8,
        ((if a.val = 7 then invS else 1) *
         (if b.val = 7 then invS else 1) *
         (Complex.I * (su3_10_commK a b c : ℂ))) •
           NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU3_10 c =
          (2 * Complex.I * (Copy1GaugeAlgebra.f_su3 a b c : ℂ)) • genSU3_10_norm c := by
      intro c
      have hf := f_su3_eq_decomp a b c
      have hfz := hf_zero a b c
      by_cases ha7 : a.val = 7 <;> by_cases hb7 : b.val = 7
      · have hae : a = 7 := Fin.ext ha7
        have hbe : b = 7 := Fin.ext hb7
        subst hae hbe
        have hself : su3_10_commK 7 7 c = 0 := su3_10_commK_77 c
        have hf0 : Copy1GaugeAlgebra.f_su3 7 7 c = 0 := by
          have hq := (hfz.1 (Or.inl rfl)).1
          have hr : myF_su3_2r 7 7 c = 0 := myF_su3_2r_77 c
          have hc : (Copy1GaugeAlgebra.f_su3 7 7 c : ℂ) = 0 := by
            rw [hf, hq, hr]; simp
          exact Complex.ofReal_eq_zero.mp hc
        simp only [hself, hf0, Int.cast_zero, Complex.ofReal_zero, mul_zero, zero_smul]
      · have hdisj : a.val = 7 ∨ b.val = 7 := Or.inl ha7
        have h_c7 : myF_su3_2q a b c = 0 := (hfz.1 hdisj).1
        have h_r7 : myF_su3_2r a b 7 = 0 := (hfz.1 hdisj).2
        have hk : su3_10_commK a b c = 3 * myF_su3_2r a b c := by
          simp only [su3_10_commK, iff_true_intro hdisj, ↓reduceIte]
        simp only [iff_true_intro ha7, iff_false_intro hb7, ↓reduceIte, hk]
        by_cases hc7 : c.val = 7
        · have hce : c = 7 := Fin.ext hc7
          subst hce
          rw [hf, h_c7, h_r7]
          simp
        · rw [genSU3_10_norm_ne hc7, hf, h_c7]
          congr 1
          push_cast
          linear_combination (Complex.I * (myF_su3_2r a b c : ℂ)) * hinvS_3
      · have hdisj : a.val = 7 ∨ b.val = 7 := Or.inr hb7
        have h_c7 : myF_su3_2q a b c = 0 := (hfz.1 hdisj).1
        have h_r7 : myF_su3_2r a b 7 = 0 := (hfz.1 hdisj).2
        have hk : su3_10_commK a b c = 3 * myF_su3_2r a b c := by
          simp only [su3_10_commK, iff_true_intro hdisj, ↓reduceIte]
        simp only [iff_false_intro ha7, iff_true_intro hb7, ↓reduceIte, hk]
        by_cases hc7 : c.val = 7
        · have hce : c = 7 := Fin.ext hc7
          subst hce
          rw [hf, h_c7, h_r7]
          simp
        · rw [genSU3_10_norm_ne hc7, hf, h_c7]
          congr 1
          push_cast
          linear_combination (Complex.I * (myF_su3_2r a b c : ℂ)) * hinvS_3
      · have hnot7 : ¬ (a.val = 7 ∨ b.val = 7) := by omega
        have hk : su3_10_commK a b c =
            if c.val = 7 then myF_su3_2r a b c else myF_su3_2q a b c := by
          simp only [su3_10_commK, iff_false_intro hnot7, ↓reduceIte]
        simp only [iff_false_intro ha7, iff_false_intro hb7, ↓reduceIte, one_mul, hk]
        by_cases hc7 : c.val = 7
        · have hce : c = 7 := Fin.ext hc7
          subst hce
          have hq7 : myF_su3_2q a b 7 = 0 := hfz.2.1 ⟨ha7, hb7, rfl⟩
          rw [genSU3_10_norm_7, smul_smul]
          congr 1
          rw [hf, hq7]
          calc Complex.I * (myF_su3_2r a b 7 : ℂ)
              = (Complex.I * (myF_su3_2r a b 7 : ℂ)) * 1 := by ring
            _ = (Complex.I * (myF_su3_2r a b 7 : ℂ)) *
                  (((1 / Real.sqrt 3 : ℝ) : ℂ) * (Real.sqrt 3 : ℂ)) := by rw [← hinvS_mul]
            _ = 2 * Complex.I * ((((0 : ℤ) : ℂ) + (myF_su3_2r a b 7 : ℂ) *
                  (Real.sqrt 3 : ℂ)) / 2) * ((1 / Real.sqrt 3 : ℝ) : ℂ) := by
                  push_cast; ring
        · have hr0 : myF_su3_2r a b c = 0 := hfz.2.2 ⟨ha7, hb7, hc7⟩
          have hc7_ff : (c.val = 7) ↔ False := iff_false_intro hc7
          simp only [hc7_ff, ↓reduceIte, genSU3_10_norm_ne hc7, hf, hr0]
          congr 1
          push_cast
          ring
    let sc : Fin 8 → ℂ := fun k => if k.val = 7 then ((1 / Real.sqrt 3 : ℝ) : ℂ) else 1
    have hnorm_sc : ∀ k : Fin 8,
        genSU3_10_norm k = sc k • NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU3_10 k := by
      intro k
      unfold genSU3_10_norm
      dsimp only [sc]
      by_cases hk : k.val = 7
      · have hke : k = 7 := Fin.ext hk
        subst hke
        simp
      · simp [hk]
    rw [hnorm_sc a, hnorm_sc b]
    calc (sc a • NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU3_10 a) *
            (sc b • NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU3_10 b) -
          (sc b • NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU3_10 b) *
            (sc a • NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU3_10 a)
        = (sc a * sc b) •
            (NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU3_10 a *
              NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU3_10 b -
            NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU3_10 b *
              NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU3_10 a) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (sc b) (sc a), ← smul_sub]
      _ = (sc a * sc b) • ∑ c : Fin 8, (Complex.I * (su3_10_commK a b c : ℂ)) •
            NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU3_10 c := by
          rw [hsu3_raw_br a b]
      _ = ∑ c : Fin 8, (sc a * sc b * (Complex.I * (su3_10_commK a b c : ℂ))) •
            NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU3_10 c := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [smul_smul]
      _ = ∑ c : Fin 8, (2 * Complex.I * (Copy1GaugeAlgebra.f_su3 a b c : ℂ)) •
            genSU3_10_norm c := by
          refine Finset.sum_congr rfl fun c _ => ?_
          exact hcoeff_match c
  have hsixY : Core.giC (Matrix.diagonal NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.sixY10_diagZ) 0 =
      (6 : ℂ) • NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Y10_C := by
    ext i j
    by_cases hij : i = j
    · subst hij
      fin_cases i <;>
        (simp [Core.giC, NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.sixY10_diagZ,
          NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Y10_C]; try norm_num)
    · simp [Core.giC, NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Y10_C, hij]
  have hcomm : ∀ (a : Fin 8) (b : Fin 3),
      genSU3_10_norm a * NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 b =
        NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 b * genSU3_10_norm a ∧
      NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Y10_C * genSU3_10_norm a =
        genSU3_10_norm a * NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Y10_C ∧
      NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Y10_C *
          NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 b =
        NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 b *
          NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Y10_C := by
    intro a b
    rcases hcomm_Z a b with ⟨hAB, hYA, hYB⟩
    have hAB_raw : NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU3_10 a *
        NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 b =
        NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 b *
          NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU3_10 a := by
      rw [genSU3_10_eq a, genSU2_10_eq b, giC_giPairMul, giC_giPairMul, hAB]
    have hYA_raw : NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Y10_C *
        NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU3_10 a =
        NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU3_10 a *
          NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Y10_C := by
      have h6 : (6 : ℂ) • (NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Y10_C *
          NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU3_10 a) =
          (6 : ℂ) • (NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU3_10 a *
            NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Y10_C) := by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← hsixY, genSU3_10_eq a,
          giC_giPairMul (Matrix.diagonal NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.sixY10_diagZ, 0)
            (su3_10Z a),
          giC_giPairMul (su3_10Z a)
            (Matrix.diagonal NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.sixY10_diagZ, 0),
          hYA]
      exact smul_right_injective _ (by norm_num : (6 : ℂ) ≠ 0) h6
    have hYB_raw : NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Y10_C *
        NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 b =
        NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 b *
          NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Y10_C := by
      have h6 : (6 : ℂ) • (NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Y10_C *
          NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 b) =
          (6 : ℂ) • (NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 b *
            NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Y10_C) := by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← hsixY, genSU2_10_eq b,
          giC_giPairMul (Matrix.diagonal NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.sixY10_diagZ, 0)
            (su2_10Z b),
          giC_giPairMul (su2_10Z b)
            (Matrix.diagonal NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.sixY10_diagZ, 0),
          hYB]
      exact smul_right_injective _ (by norm_num : (6 : ℂ) ≠ 0) h6
    refine ⟨?_, ?_, hYB_raw⟩
    · unfold genSU3_10_norm
      split_ifs with ha7
      · have hae : a = 7 := Fin.ext ha7
        rw [hae] at hAB_raw
        rw [Matrix.smul_mul, Matrix.mul_smul, hAB_raw]
      · exact hAB_raw
    · unfold genSU3_10_norm
      split_ifs with ha7
      · have hae : a = 7 := Fin.ext ha7
        rw [hae] at hYA_raw
        rw [Matrix.mul_smul, Matrix.smul_mul, hYA_raw]
      · exact hYA_raw
  rcases hcas_Z with ⟨hC2_1, hC2_2, hC3_1, hC3_2, htr3, htr2⟩
  have hcas2 : (∑ b : Fin 3, ((1 / 2 : ℂ) • NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 b) ^ 2) =
      Matrix.diagonal (fun i : Fin 10 => if 6 ≤ i.val then (3 / 4 : ℂ) else 0) := by
    have hsq : ∀ b : Fin 3, ((1 / 2 : ℂ) • NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 b) ^ 2 =
        (1 / 4 : ℂ) • Core.giC (giPairMul (su2_10Z b) (su2_10Z b)).1
          (giPairMul (su2_10Z b) (su2_10Z b)).2 := by
      intro b
      rw [sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, genSU2_10_eq b, giC_giPairMul]
      norm_num
    simp_rw [hsq, ← Finset.smul_sum]
    have hsum_gi : (∑ b : Fin 3, Core.giC (giPairMul (su2_10Z b) (su2_10Z b)).1
        (giPairMul (su2_10Z b) (su2_10Z b)).2) =
        Core.giC (∑ b : Fin 3, (giPairMul (su2_10Z b) (su2_10Z b)).1)
          (∑ b : Fin 3, (giPairMul (su2_10Z b) (su2_10Z b)).2) := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Core.giC_add, Core.giC_add]
    rw [hsum_gi, hC2_1, hC2_2]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Core.giC]; split_ifs <;> norm_num
    · simp [Core.giC, hij]
  have h12inv : ((1 / Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ) = (1 / 3 : ℂ) := by
    push_cast
    rw [one_div_mul_one_div, hs3_sq]
  have hcas3 : (∑ a : Fin 8, ((1 / 2 : ℂ) • genSU3_10_norm a) ^ 2) =
      Matrix.diagonal (fun i : Fin 10 => if i.val < 6 then (4 / 3 : ℂ) else 0) := by
    let S7 : Finset (Fin 8) := Finset.univ.filter fun a : Fin 8 => a.val < 7
    have hsplit : (Finset.univ : Finset (Fin 8)) = insert 7 S7 := by
      ext a; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff, S7]
      have := a.isLt
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ this) with h | h
      · exact Or.inr h
      · exact Or.inl (Fin.ext h)
    have hn7 : (7 : Fin 8) ∉ S7 := by simp [S7]
    have hsq_lt7 : ∀ a ∈ S7, ((1 / 2 : ℂ) • genSU3_10_norm a) ^ 2 =
        (1 / 4 : ℂ) • Core.giC (giPairMul (su3_10Z a) (su3_10Z a)).1
          (giPairMul (su3_10Z a) (su3_10Z a)).2 := by
      intro a ha
      have ha7 : a.val ≠ 7 := by simp only [S7, Finset.mem_filter] at ha; omega
      rw [genSU3_10_norm_ne ha7, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        genSU3_10_eq a, giC_giPairMul]
      norm_num
    have hsq_7 : ((1 / 2 : ℂ) • genSU3_10_norm 7) ^ 2 =
        (1 / 12 : ℂ) • Core.giC (giPairMul (su3_10Z 7) (su3_10Z 7)).1
          (giPairMul (su3_10Z 7) (su3_10Z 7)).2 := by
      rw [genSU3_10_norm_7, smul_smul, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        genSU3_10_eq 7, giC_giPairMul]
      congr 1
      calc ((1 / 2 : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ)) *
              ((1 / 2 : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ))
          = (1 / 4 : ℂ) * (((1 / Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ)) := by ring
        _ = (1 / 4 : ℂ) * (1 / 3 : ℂ) := by rw [h12inv]
        _ = (1 / 12 : ℂ) := by norm_num
    have hsum_gi : ∀ (T : Finset (Fin 8)),
        (∑ a ∈ T, Core.giC (giPairMul (su3_10Z a) (su3_10Z a)).1
          (giPairMul (su3_10Z a) (su3_10Z a)).2) =
          Core.giC (∑ a ∈ T, (giPairMul (su3_10Z a) (su3_10Z a)).1)
            (∑ a ∈ T, (giPairMul (su3_10Z a) (su3_10Z a)).2) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp [Core.giC_zero]
      | @insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx, ih, Core.giC_add]
    rw [hsplit, Finset.sum_insert hn7, hsq_7, Finset.sum_congr rfl hsq_lt7, ← Finset.smul_sum,
      hsum_gi S7]
    calc (1 / 12 : ℂ) • Core.giC (giPairMul (su3_10Z 7) (su3_10Z 7)).1
            (giPairMul (su3_10Z 7) (su3_10Z 7)).2 +
          (1 / 4 : ℂ) • Core.giC (∑ a ∈ S7, (giPairMul (su3_10Z a) (su3_10Z a)).1)
            (∑ a ∈ S7, (giPairMul (su3_10Z a) (su3_10Z a)).2)
        = (1 / 12 : ℂ) • (Core.giC (giPairMul (su3_10Z 7) (su3_10Z 7)).1
            (giPairMul (su3_10Z 7) (su3_10Z 7)).2 +
          (3 : ℂ) • Core.giC (∑ a ∈ S7, (giPairMul (su3_10Z a) (su3_10Z a)).1)
            (∑ a ∈ S7, (giPairMul (su3_10Z a) (su3_10Z a)).2)) := by
          rw [smul_add, smul_smul]; norm_num
      _ = (1 / 12 : ℂ) • Core.giC
            ((3 : ℤ) • (∑ a ∈ S7, (giPairMul (su3_10Z a) (su3_10Z a)).1) +
              (giPairMul (su3_10Z 7) (su3_10Z 7)).1)
            ((3 : ℤ) • (∑ a ∈ S7, (giPairMul (su3_10Z a) (su3_10Z a)).2) +
              (giPairMul (su3_10Z 7) (su3_10Z 7)).2) := by
          congr 1
          rw [show (3 : ℂ) = ((3 : ℤ) : ℂ) by norm_num, Core.giC_smul_int, add_comm, Core.giC_add]
      _ = (1 / 12 : ℂ) • Core.giC (Matrix.diagonal fun i : Fin 10 => if i.val < 6 then 16 else 0) 0 := by
          rw [hC3_1, hC3_2]
      _ = Matrix.diagonal (fun i : Fin 10 => if i.val < 6 then (4 / 3 : ℂ) else 0) := by
          ext i j
          by_cases hij : i = j
          · subst hij; simp [Core.giC]; split_ifs <;> norm_num
          · simp [Core.giC, hij]
  have hgiC_trace : ∀ (A B : Matrix (Fin 10) (Fin 10) ℤ),
      Matrix.trace (Core.giC A B) = (A.trace : ℂ) + Complex.I * (B.trace : ℂ) := by
    intro A B
    simp only [Core.giC, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    have htr : ∀ M : Matrix (Fin 10) (Fin 10) ℤ,
        Matrix.trace (M.map (Int.cast : ℤ → ℂ)) = (M.trace : ℂ) := by
      intro M
      simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, Int.cast_sum]
    rw [htr A, htr B]
  have hdyn3 : ∀ a : Fin 8, Matrix.trace (((1 / 2 : ℂ) • genSU3_10_norm a) ^ 2) = 1 := by
    intro a
    by_cases ha7 : a.val = 7
    · have hae : a = 7 := Fin.ext ha7
      subst hae
      have hsq7 : ((1 / 2 : ℂ) • genSU3_10_norm 7) ^ 2 =
          (1 / 12 : ℂ) • Core.giC (giPairMul (su3_10Z 7) (su3_10Z 7)).1
            (giPairMul (su3_10Z 7) (su3_10Z 7)).2 := by
        rw [genSU3_10_norm_7, smul_smul, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          genSU3_10_eq 7, giC_giPairMul]
        congr 1
        calc ((1 / 2 : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ)) *
                ((1 / 2 : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ))
            = (1 / 4 : ℂ) * (((1 / Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ)) := by ring
          _ = (1 / 4 : ℂ) * (1 / 3 : ℂ) := by rw [h12inv]
          _ = (1 / 12 : ℂ) := by norm_num
      have htr7 : (if (7 : Fin 8).val = 7 then (12 : ℤ) else 4) = 12 := by decide
      rw [hsq7, Matrix.trace_smul, smul_eq_mul, hgiC_trace, (htr3 7).1, (htr3 7).2, htr7]
      norm_num
    · have hsqa : ((1 / 2 : ℂ) • genSU3_10_norm a) ^ 2 =
          (1 / 4 : ℂ) • Core.giC (giPairMul (su3_10Z a) (su3_10Z a)).1
            (giPairMul (su3_10Z a) (su3_10Z a)).2 := by
        rw [genSU3_10_norm_ne ha7, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          genSU3_10_eq a, giC_giPairMul]
        norm_num
      rw [hsqa, Matrix.trace_smul, smul_eq_mul, hgiC_trace, (htr3 a).1, (htr3 a).2]
      simp only [ha7, ↓reduceIte]
      norm_num
  have hdyn2 : ∀ b : Fin 3,
      Matrix.trace (((1 / 2 : ℂ) • NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 b) ^ 2) = 1 := by
    intro b
    have hsqb : ((1 / 2 : ℂ) • NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 b) ^ 2 =
        (1 / 4 : ℂ) • Core.giC (giPairMul (su2_10Z b) (su2_10Z b)).1
          (giPairMul (su2_10Z b) (su2_10Z b)).2 := by
      rw [sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, genSU2_10_eq b, giC_giPairMul]
      norm_num
    rw [hsqb, Matrix.trace_smul, smul_eq_mul, hgiC_trace, (htr2 b).1, (htr2 b).2]
    norm_num
  have hY2_tr : Matrix.trace (NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Y10_C ^ 2) = (5 / 3 : ℂ) := by
    have hD6 : Core.giC (Matrix.diagonal NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.sixY10_diagZ) 0 =
        Matrix.diagonal (fun i : Fin 10 =>
          (NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.sixY10_diagZ i : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Core.giC]
      · simp [Core.giC, hij]
    have h60 : (∑ i : Fin 10, NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.sixY10_diagZ i ^ 2 : ℤ) = 60 := by
      decide
    have h36 : (36 : ℂ) * Matrix.trace (NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Y10_C ^ 2) = 60 := by
      calc (36 : ℂ) * Matrix.trace (NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Y10_C ^ 2)
          = (36 : ℂ) * Matrix.trace (NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Y10_C *
              NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Y10_C) := by rw [sq]
        _ = Matrix.trace (((6 : ℂ) • NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Y10_C) *
              ((6 : ℂ) • NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Y10_C)) := by
              rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
              ring
        _ = Matrix.trace (((6 : ℂ) • NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Y10_C) ^ 2) := by
              rw [← sq]
        _ = Matrix.trace ((Matrix.diagonal (fun i : Fin 10 =>
              (NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.sixY10_diagZ i : ℂ))) ^ 2) := by
            rw [← hsixY, hD6]
        _ = ∑ i : Fin 10, (NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.sixY10_diagZ i : ℂ) ^ 2 := by
            rw [sq, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
        _ = ((∑ i : Fin 10, NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.sixY10_diagZ i ^ 2 : ℤ) : ℂ) := by
            simp only [Int.cast_sum, Int.cast_pow]
        _ = 60 := by rw [h60]; norm_num
    exact mul_left_cancel₀ (by norm_num : (36 : ℂ) ≠ 0) (by rw [h36]; norm_num)
  have hGUT : (3 / 5 : ℂ) * Matrix.trace (NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Y10_C ^ 2) = 1 := by
    rw [hY2_tr]; norm_num
  exact ⟨hsu2_br, hsu3_br, hcomm, hcas2, hcas3, hdyn3, hdyn2, hY2_tr, hGUT⟩

private lemma myF_su3_antisymm : ∀ a b c : Fin 8,
    myF_su3_2q a c b = -myF_su3_2q a b c ∧ myF_su3_2r a c b = -myF_su3_2r a b c := by
  intro a b c
  unfold myF_su3_2q myF_su3_2r
  constructor <;> ring

private def copy1Lit16 : Fin 16 → Fin 8 → ℤ :=
  ![ ![0,0,0,0,0,1,0,0], ![0,0,0,0,1,1,0,0], ![0,0,0,1,1,1,0,0], ![0,0,1,1,1,1,0,0],
     ![0,1,0,1,1,1,0,0], ![0,1,1,1,1,1,0,0], ![1,0,1,1,1,1,0,0], ![0,1,1,2,1,1,0,0],
     ![1,1,1,1,1,1,0,0], ![0,1,1,2,2,1,0,0], ![1,1,1,2,1,1,0,0], ![1,1,1,2,2,1,0,0],
     ![1,1,2,2,1,1,0,0], ![1,1,2,2,2,1,0,0], ![1,1,2,3,2,1,0,0], ![1,2,2,3,2,1,0,0] ]

private lemma copy1Root_eq_lit16 (i : Fin 16) :
    Copy1GaugeAlgebra.copy1Root i = copy1Lit16 i := by
  fin_cases i <;> decide +kernel

private lemma copy1_multiplet_checks :
    (Finset.univ.filter fun i : Fin 16 => EdgeAxes.twoT3 (copy1Lit16 i) ≠ 0).card = 8 ∧
    (Finset.univ.filter fun i : Fin 16 => EdgeAxes.twoT3 (copy1Lit16 i) = 0).card = 8 ∧
    (Finset.univ.filter fun i : Fin 16 => EdgeAxes.c2Col (copy1Lit16 i) ≠ 0).card = 12 ∧
    (Finset.univ.filter fun i : Fin 16 => EdgeAxes.c2Col (copy1Lit16 i) = 0).card = 4 ∧
    (∑ i : Fin 16, if EdgeAxes.twoT3 (copy1Lit16 i) = 0 then (0 : ℚ) else 3 / 4) = 6 ∧
    (∑ i : Fin 16, if EdgeAxes.c2Col (copy1Lit16 i) = 0 then (0 : ℚ) else 4 / 3) = 16 := by
  have hz :
      (Finset.univ.filter fun i : Fin 16 => EdgeAxes.twoT3 (copy1Lit16 i) ≠ 0).card = 8 ∧
      (Finset.univ.filter fun i : Fin 16 => EdgeAxes.twoT3 (copy1Lit16 i) = 0).card = 8 ∧
      (Finset.univ.filter fun i : Fin 16 => EdgeAxes.c2Col (copy1Lit16 i) ≠ 0).card = 12 ∧
      (Finset.univ.filter fun i : Fin 16 => EdgeAxes.c2Col (copy1Lit16 i) = 0).card = 4 ∧
      (∑ i : Fin 16, if EdgeAxes.twoT3 (copy1Lit16 i) = 0 then (0 : ℤ) else 3) = 24 ∧
      (∑ i : Fin 16, if EdgeAxes.c2Col (copy1Lit16 i) = 0 then (0 : ℤ) else 4) = 48 := by
    decide +kernel
  refine ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, ?_, ?_⟩
  · have hq : (4 : ℚ) * (∑ i : Fin 16,
        if EdgeAxes.twoT3 (copy1Lit16 i) = 0 then (0 : ℚ) else 3 / 4) =
        (((∑ i : Fin 16, if EdgeAxes.twoT3 (copy1Lit16 i) = 0 then (0 : ℤ) else 3) : ℤ) : ℚ) := by
      rw [Finset.mul_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> norm_num
    rw [hz.2.2.2.2.1] at hq
    linarith
  · have hq : (3 : ℚ) * (∑ i : Fin 16,
        if EdgeAxes.c2Col (copy1Lit16 i) = 0 then (0 : ℚ) else 4 / 3) =
        (((∑ i : Fin 16, if EdgeAxes.c2Col (copy1Lit16 i) = 0 then (0 : ℤ) else 4) : ℤ) : ℚ) := by
      rw [Finset.mul_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> norm_num
    rw [hz.2.2.2.2.2] at hq
    linarith

/-- **Target 10 (Copy1 Casimirs & Commutation):** Exact diagonal Casimir spectra of
`QuantumFoundations.T_su2_casimir` (`8` doublets at `3/4`, `8` singlets at `0`) and
`QuantumFoundations.L_su3_casimir` (`12` color triplets at `4/3`, `4` singlets at `0`), equivalence
`c2Col x = 0 ↔ c1 x = 0 ∧ c2 x = 0`, Casimir-vanishing characterizations, pure Lie-algebraic
self-commutation and cross-commutation with `SU(3)_c`, `SU(2)_L`, and `U(1)_Y`, and exact Casimir
traces `6`, `16`, and `Tr(T_su2 b ^ 2) = 2` (complementing `Copy1GaugeAlgebra` and
`QuantumFoundations`). -/
theorem Copy1_SU2_And_SU3_Casimir_Spectra_And_FullCommutation :
    (QuantumFoundations.T_su2_casimir = Matrix.diagonal (fun i : Fin 16 =>
      if EdgeAxes.twoT3 (Copy1GaugeAlgebra.copy1Root i) = 0 then (0 : ℂ) else (3 / 4 : ℂ)) ∧
     QuantumFoundations.L_su3_casimir = Matrix.diagonal (fun i : Fin 16 =>
      if EdgeAxes.c2Col (Copy1GaugeAlgebra.copy1Root i) = 0 then (0 : ℂ) else (4 / 3 : ℂ)) ∧
     (∀ x : Fin 8 → ℤ, EdgeAxes.c2Col x = 0 ↔ EdgeAxes.c1 x = 0 ∧ EdgeAxes.c2 x = 0)) ∧
    ((∀ b : Fin 3,
        Copy1GaugeAlgebra.T_su2 b * QuantumFoundations.T_su2_casimir =
          QuantumFoundations.T_su2_casimir * Copy1GaugeAlgebra.T_su2 b) ∧
     (∀ a : Fin 8,
        Copy1GaugeAlgebra.L_su3 a * QuantumFoundations.L_su3_casimir =
          QuantumFoundations.L_su3_casimir * Copy1GaugeAlgebra.L_su3 a) ∧
     (∀ a : Fin 8,
        Copy1GaugeAlgebra.L_su3 a * QuantumFoundations.T_su2_casimir =
          QuantumFoundations.T_su2_casimir * Copy1GaugeAlgebra.L_su3 a) ∧
     (∀ b : Fin 3,
        Copy1GaugeAlgebra.T_su2 b * QuantumFoundations.L_su3_casimir =
          QuantumFoundations.L_su3_casimir * Copy1GaugeAlgebra.T_su2 b) ∧
     Copy1GaugeAlgebra.Y_diag16 * QuantumFoundations.T_su2_casimir =
       QuantumFoundations.T_su2_casimir * Copy1GaugeAlgebra.Y_diag16 ∧
     Copy1GaugeAlgebra.Y_diag16 * QuantumFoundations.L_su3_casimir =
       QuantumFoundations.L_su3_casimir * Copy1GaugeAlgebra.Y_diag16 ∧
     QuantumFoundations.T_su2_casimir * QuantumFoundations.L_su3_casimir =
       QuantumFoundations.L_su3_casimir * QuantumFoundations.T_su2_casimir) ∧
    ((Finset.univ.filter fun i : Fin 16 =>
        EdgeAxes.twoT3 (Copy1GaugeAlgebra.copy1Root i) ≠ 0).card = 8 ∧
     (Finset.univ.filter fun i : Fin 16 =>
        EdgeAxes.twoT3 (Copy1GaugeAlgebra.copy1Root i) = 0).card = 8 ∧
     (Finset.univ.filter fun i : Fin 16 =>
        EdgeAxes.c2Col (Copy1GaugeAlgebra.copy1Root i) ≠ 0).card = 12 ∧
     (Finset.univ.filter fun i : Fin 16 =>
        EdgeAxes.c2Col (Copy1GaugeAlgebra.copy1Root i) = 0).card = 4 ∧
     Matrix.trace QuantumFoundations.T_su2_casimir = (6 : ℂ) ∧
     Matrix.trace QuantumFoundations.L_su3_casimir = (16 : ℂ) ∧
     (∀ b : Fin 3, Matrix.trace (Copy1GaugeAlgebra.T_su2 b ^ 2) = (2 : ℂ))) := by
  rcases Copy1GaugeAlgebra.E8_Copy1_SU2L_Chiral_And_SU3C_Color_Algebras with
    ⟨_, _, hTbr, hTY, _, hTcas_raw, _, hLbr, hLT, hLY, hLcas_raw⟩
  have hTcas : QuantumFoundations.T_su2_casimir = Matrix.diagonal (fun i : Fin 16 =>
      if EdgeAxes.twoT3 (Copy1GaugeAlgebra.copy1Root i) = 0 then (0 : ℂ) else (3 / 4 : ℂ)) :=
    hTcas_raw
  have hLcas : QuantumFoundations.L_su3_casimir = Matrix.diagonal (fun i : Fin 16 =>
      if EdgeAxes.c2Col (Copy1GaugeAlgebra.copy1Root i) = 0 then (0 : ℂ) else (4 / 3 : ℂ)) :=
    hLcas_raw
  have hc2Col_iff : ∀ x : Fin 8 → ℤ,
      EdgeAxes.c2Col x = 0 ↔ EdgeAxes.c1 x = 0 ∧ EdgeAxes.c2 x = 0 := by
    intro x
    unfold EdgeAxes.c2Col
    constructor
    · intro h
      have h4 : (2 * EdgeAxes.c1 x + EdgeAxes.c2 x) ^ 2 + 3 * EdgeAxes.c2 x ^ 2 = 0 := by
        linarith
      have hc2_0 : EdgeAxes.c2 x = 0 := by
        nlinarith [sq_nonneg (2 * EdgeAxes.c1 x + EdgeAxes.c2 x), sq_nonneg (EdgeAxes.c2 x)]
      have hc1_0 : EdgeAxes.c1 x = 0 := by nlinarith
      exact ⟨hc1_0, hc2_0⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
      norm_num
  have h01 : Copy1GaugeAlgebra.T_su2 0 * Copy1GaugeAlgebra.T_su2 1 -
      Copy1GaugeAlgebra.T_su2 1 * Copy1GaugeAlgebra.T_su2 0 =
      Complex.I • Copy1GaugeAlgebra.T_su2 2 := hTbr.1
  have h12 : Copy1GaugeAlgebra.T_su2 1 * Copy1GaugeAlgebra.T_su2 2 -
      Copy1GaugeAlgebra.T_su2 2 * Copy1GaugeAlgebra.T_su2 1 =
      Complex.I • Copy1GaugeAlgebra.T_su2 0 := hTbr.2.1
  have h20 : Copy1GaugeAlgebra.T_su2 2 * Copy1GaugeAlgebra.T_su2 0 -
      Copy1GaugeAlgebra.T_su2 0 * Copy1GaugeAlgebra.T_su2 2 =
      Complex.I • Copy1GaugeAlgebra.T_su2 1 := hTbr.2.2
  have hTcas_self : ∀ b : Fin 3,
      Copy1GaugeAlgebra.T_su2 b * QuantumFoundations.T_su2_casimir =
        QuantumFoundations.T_su2_casimir * Copy1GaugeAlgebra.T_su2 b := by
    intro b
    apply sub_eq_zero.mp
    unfold QuantumFoundations.T_su2_casimir
    fin_cases b
    · calc Copy1GaugeAlgebra.T_su2 0 * (Copy1GaugeAlgebra.T_su2 0 * Copy1GaugeAlgebra.T_su2 0 +
              Copy1GaugeAlgebra.T_su2 1 * Copy1GaugeAlgebra.T_su2 1 +
              Copy1GaugeAlgebra.T_su2 2 * Copy1GaugeAlgebra.T_su2 2) -
            (Copy1GaugeAlgebra.T_su2 0 * Copy1GaugeAlgebra.T_su2 0 +
              Copy1GaugeAlgebra.T_su2 1 * Copy1GaugeAlgebra.T_su2 1 +
              Copy1GaugeAlgebra.T_su2 2 * Copy1GaugeAlgebra.T_su2 2) * Copy1GaugeAlgebra.T_su2 0
          = (Copy1GaugeAlgebra.T_su2 0 * Copy1GaugeAlgebra.T_su2 1 -
                Copy1GaugeAlgebra.T_su2 1 * Copy1GaugeAlgebra.T_su2 0) * Copy1GaugeAlgebra.T_su2 1 +
              Copy1GaugeAlgebra.T_su2 1 * (Copy1GaugeAlgebra.T_su2 0 * Copy1GaugeAlgebra.T_su2 1 -
                Copy1GaugeAlgebra.T_su2 1 * Copy1GaugeAlgebra.T_su2 0) -
              ((Copy1GaugeAlgebra.T_su2 2 * Copy1GaugeAlgebra.T_su2 0 -
                Copy1GaugeAlgebra.T_su2 0 * Copy1GaugeAlgebra.T_su2 2) * Copy1GaugeAlgebra.T_su2 2 +
              Copy1GaugeAlgebra.T_su2 2 * (Copy1GaugeAlgebra.T_su2 2 * Copy1GaugeAlgebra.T_su2 0 -
                Copy1GaugeAlgebra.T_su2 0 * Copy1GaugeAlgebra.T_su2 2)) := by noncomm_ring
        _ = 0 := by rw [h01, h20]; simp only [Matrix.smul_mul, Matrix.mul_smul]; abel
    · calc Copy1GaugeAlgebra.T_su2 1 * (Copy1GaugeAlgebra.T_su2 0 * Copy1GaugeAlgebra.T_su2 0 +
              Copy1GaugeAlgebra.T_su2 1 * Copy1GaugeAlgebra.T_su2 1 +
              Copy1GaugeAlgebra.T_su2 2 * Copy1GaugeAlgebra.T_su2 2) -
            (Copy1GaugeAlgebra.T_su2 0 * Copy1GaugeAlgebra.T_su2 0 +
              Copy1GaugeAlgebra.T_su2 1 * Copy1GaugeAlgebra.T_su2 1 +
              Copy1GaugeAlgebra.T_su2 2 * Copy1GaugeAlgebra.T_su2 2) * Copy1GaugeAlgebra.T_su2 1
          = (Copy1GaugeAlgebra.T_su2 1 * Copy1GaugeAlgebra.T_su2 2 -
                Copy1GaugeAlgebra.T_su2 2 * Copy1GaugeAlgebra.T_su2 1) * Copy1GaugeAlgebra.T_su2 2 +
              Copy1GaugeAlgebra.T_su2 2 * (Copy1GaugeAlgebra.T_su2 1 * Copy1GaugeAlgebra.T_su2 2 -
                Copy1GaugeAlgebra.T_su2 2 * Copy1GaugeAlgebra.T_su2 1) -
              ((Copy1GaugeAlgebra.T_su2 0 * Copy1GaugeAlgebra.T_su2 1 -
                Copy1GaugeAlgebra.T_su2 1 * Copy1GaugeAlgebra.T_su2 0) * Copy1GaugeAlgebra.T_su2 0 +
              Copy1GaugeAlgebra.T_su2 0 * (Copy1GaugeAlgebra.T_su2 0 * Copy1GaugeAlgebra.T_su2 1 -
                Copy1GaugeAlgebra.T_su2 1 * Copy1GaugeAlgebra.T_su2 0)) := by noncomm_ring
        _ = 0 := by rw [h12, h01]; simp only [Matrix.smul_mul, Matrix.mul_smul]; abel
    · calc Copy1GaugeAlgebra.T_su2 2 * (Copy1GaugeAlgebra.T_su2 0 * Copy1GaugeAlgebra.T_su2 0 +
              Copy1GaugeAlgebra.T_su2 1 * Copy1GaugeAlgebra.T_su2 1 +
              Copy1GaugeAlgebra.T_su2 2 * Copy1GaugeAlgebra.T_su2 2) -
            (Copy1GaugeAlgebra.T_su2 0 * Copy1GaugeAlgebra.T_su2 0 +
              Copy1GaugeAlgebra.T_su2 1 * Copy1GaugeAlgebra.T_su2 1 +
              Copy1GaugeAlgebra.T_su2 2 * Copy1GaugeAlgebra.T_su2 2) * Copy1GaugeAlgebra.T_su2 2
          = (Copy1GaugeAlgebra.T_su2 2 * Copy1GaugeAlgebra.T_su2 0 -
                Copy1GaugeAlgebra.T_su2 0 * Copy1GaugeAlgebra.T_su2 2) * Copy1GaugeAlgebra.T_su2 0 +
              Copy1GaugeAlgebra.T_su2 0 * (Copy1GaugeAlgebra.T_su2 2 * Copy1GaugeAlgebra.T_su2 0 -
                Copy1GaugeAlgebra.T_su2 0 * Copy1GaugeAlgebra.T_su2 2) -
              ((Copy1GaugeAlgebra.T_su2 1 * Copy1GaugeAlgebra.T_su2 2 -
                Copy1GaugeAlgebra.T_su2 2 * Copy1GaugeAlgebra.T_su2 1) * Copy1GaugeAlgebra.T_su2 1 +
              Copy1GaugeAlgebra.T_su2 1 * (Copy1GaugeAlgebra.T_su2 1 * Copy1GaugeAlgebra.T_su2 2 -
                Copy1GaugeAlgebra.T_su2 2 * Copy1GaugeAlgebra.T_su2 1)) := by noncomm_ring
        _ = 0 := by rw [h20, h12]; simp only [Matrix.smul_mul, Matrix.mul_smul]; abel
  have f_su3_swap_23 : ∀ a b c : Fin 8,
      (Copy1GaugeAlgebra.f_su3 a c b : ℂ) = -(Copy1GaugeAlgebra.f_su3 a b c : ℂ) := by
    intro a b c
    rw [f_su3_eq_decomp a c b, f_su3_eq_decomp a b c,
      (myF_su3_antisymm a b c).1, (myF_su3_antisymm a b c).2]
    push_cast
    ring
  have hLcas_self : ∀ a : Fin 8,
      Copy1GaugeAlgebra.L_su3 a * QuantumFoundations.L_su3_casimir =
        QuantumFoundations.L_su3_casimir * Copy1GaugeAlgebra.L_su3 a := by
    intro a
    apply sub_eq_zero.mp
    have hsplit :
        Copy1GaugeAlgebra.L_su3 a * QuantumFoundations.L_su3_casimir -
          QuantumFoundations.L_su3_casimir * Copy1GaugeAlgebra.L_su3 a =
          ∑ b : Fin 8,
            ((Copy1GaugeAlgebra.L_su3 a * Copy1GaugeAlgebra.L_su3 b -
                Copy1GaugeAlgebra.L_su3 b * Copy1GaugeAlgebra.L_su3 a) *
              Copy1GaugeAlgebra.L_su3 b +
            Copy1GaugeAlgebra.L_su3 b *
              (Copy1GaugeAlgebra.L_su3 a * Copy1GaugeAlgebra.L_su3 b -
                Copy1GaugeAlgebra.L_su3 b * Copy1GaugeAlgebra.L_su3 a)) := by
      unfold QuantumFoundations.L_su3_casimir
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      noncomm_ring
    have hterm : ∀ b : Fin 8,
        (Copy1GaugeAlgebra.L_su3 a * Copy1GaugeAlgebra.L_su3 b -
            Copy1GaugeAlgebra.L_su3 b * Copy1GaugeAlgebra.L_su3 a) *
          Copy1GaugeAlgebra.L_su3 b +
        Copy1GaugeAlgebra.L_su3 b *
          (Copy1GaugeAlgebra.L_su3 a * Copy1GaugeAlgebra.L_su3 b -
            Copy1GaugeAlgebra.L_su3 b * Copy1GaugeAlgebra.L_su3 a) =
        Complex.I • (∑ c : Fin 8,
          (Copy1GaugeAlgebra.f_su3 a b c : ℂ) •
            (Copy1GaugeAlgebra.L_su3 c * Copy1GaugeAlgebra.L_su3 b) +
          ∑ c : Fin 8,
          (Copy1GaugeAlgebra.f_su3 a b c : ℂ) •
            (Copy1GaugeAlgebra.L_su3 b * Copy1GaugeAlgebra.L_su3 c)) := by
      intro b
      rw [hLbr a b, Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
      congr 1
      rw [Finset.sum_mul, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun c _ => ?_; rw [Matrix.smul_mul]
      · refine Finset.sum_congr rfl fun c _ => ?_; rw [Matrix.mul_smul]
    rw [hsplit, Finset.sum_congr rfl (fun b _ => hterm b), ← Finset.smul_sum, Finset.sum_add_distrib]
    have hcancel :
        (∑ b : Fin 8, ∑ c : Fin 8,
          (Copy1GaugeAlgebra.f_su3 a b c : ℂ) •
            (Copy1GaugeAlgebra.L_su3 c * Copy1GaugeAlgebra.L_su3 b)) +
        (∑ b : Fin 8, ∑ c : Fin 8,
          (Copy1GaugeAlgebra.f_su3 a b c : ℂ) •
            (Copy1GaugeAlgebra.L_su3 b * Copy1GaugeAlgebra.L_su3 c)) = 0 := by
      conv_lhs =>
        rhs
        rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [f_su3_swap_23 a x y, neg_smul, add_neg_cancel]
    rw [hcancel, smul_zero]
  have comm_sum_prod : ∀ (M : Matrix (Fin 16) (Fin 16) ℂ) {ι : Type} [Fintype ι]
      (A : ι → Matrix (Fin 16) (Fin 16) ℂ),
      (∀ i : ι, M * A i = A i * M) →
      M * (∑ i : ι, A i * A i) = (∑ i : ι, A i * A i) * M := by
    intro M ι _ A hMA
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, hMA i, mul_assoc, hMA i, ← mul_assoc]
  have hL_Tcas : ∀ a : Fin 8,
      Copy1GaugeAlgebra.L_su3 a * QuantumFoundations.T_su2_casimir =
        QuantumFoundations.T_su2_casimir * Copy1GaugeAlgebra.L_su3 a := by
    intro a
    unfold QuantumFoundations.T_su2_casimir
    have h0 := hLT a 0; have h1 := hLT a 1; have h2 := hLT a 2
    calc Copy1GaugeAlgebra.L_su3 a * (Copy1GaugeAlgebra.T_su2 0 * Copy1GaugeAlgebra.T_su2 0 +
            Copy1GaugeAlgebra.T_su2 1 * Copy1GaugeAlgebra.T_su2 1 +
            Copy1GaugeAlgebra.T_su2 2 * Copy1GaugeAlgebra.T_su2 2)
        = (Copy1GaugeAlgebra.L_su3 a * Copy1GaugeAlgebra.T_su2 0) * Copy1GaugeAlgebra.T_su2 0 +
          (Copy1GaugeAlgebra.L_su3 a * Copy1GaugeAlgebra.T_su2 1) * Copy1GaugeAlgebra.T_su2 1 +
          (Copy1GaugeAlgebra.L_su3 a * Copy1GaugeAlgebra.T_su2 2) * Copy1GaugeAlgebra.T_su2 2 := by
            noncomm_ring
      _ = (Copy1GaugeAlgebra.T_su2 0 * Copy1GaugeAlgebra.L_su3 a) * Copy1GaugeAlgebra.T_su2 0 +
          (Copy1GaugeAlgebra.T_su2 1 * Copy1GaugeAlgebra.L_su3 a) * Copy1GaugeAlgebra.T_su2 1 +
          (Copy1GaugeAlgebra.T_su2 2 * Copy1GaugeAlgebra.L_su3 a) * Copy1GaugeAlgebra.T_su2 2 := by
            rw [h0, h1, h2]
      _ = Copy1GaugeAlgebra.T_su2 0 * (Copy1GaugeAlgebra.L_su3 a * Copy1GaugeAlgebra.T_su2 0) +
          Copy1GaugeAlgebra.T_su2 1 * (Copy1GaugeAlgebra.L_su3 a * Copy1GaugeAlgebra.T_su2 1) +
          Copy1GaugeAlgebra.T_su2 2 * (Copy1GaugeAlgebra.L_su3 a * Copy1GaugeAlgebra.T_su2 2) := by
            simp only [mul_assoc]
      _ = Copy1GaugeAlgebra.T_su2 0 * (Copy1GaugeAlgebra.T_su2 0 * Copy1GaugeAlgebra.L_su3 a) +
          Copy1GaugeAlgebra.T_su2 1 * (Copy1GaugeAlgebra.T_su2 1 * Copy1GaugeAlgebra.L_su3 a) +
          Copy1GaugeAlgebra.T_su2 2 * (Copy1GaugeAlgebra.T_su2 2 * Copy1GaugeAlgebra.L_su3 a) := by
            rw [h0, h1, h2]
      _ = (Copy1GaugeAlgebra.T_su2 0 * Copy1GaugeAlgebra.T_su2 0 +
            Copy1GaugeAlgebra.T_su2 1 * Copy1GaugeAlgebra.T_su2 1 +
            Copy1GaugeAlgebra.T_su2 2 * Copy1GaugeAlgebra.T_su2 2) * Copy1GaugeAlgebra.L_su3 a := by
            noncomm_ring
  have hT_Lcas : ∀ b : Fin 3,
      Copy1GaugeAlgebra.T_su2 b * QuantumFoundations.L_su3_casimir =
        QuantumFoundations.L_su3_casimir * Copy1GaugeAlgebra.T_su2 b := by
    intro b
    unfold QuantumFoundations.L_su3_casimir
    exact comm_sum_prod (Copy1GaugeAlgebra.T_su2 b) Copy1GaugeAlgebra.L_su3
      (fun a => (hLT a b).symm)
  have hY_Tcas :
      Copy1GaugeAlgebra.Y_diag16 * QuantumFoundations.T_su2_casimir =
        QuantumFoundations.T_su2_casimir * Copy1GaugeAlgebra.Y_diag16 := by
    unfold QuantumFoundations.T_su2_casimir
    have h0 := (hTY 0).symm; have h1 := (hTY 1).symm; have h2 := (hTY 2).symm
    calc Copy1GaugeAlgebra.Y_diag16 * (Copy1GaugeAlgebra.T_su2 0 * Copy1GaugeAlgebra.T_su2 0 +
            Copy1GaugeAlgebra.T_su2 1 * Copy1GaugeAlgebra.T_su2 1 +
            Copy1GaugeAlgebra.T_su2 2 * Copy1GaugeAlgebra.T_su2 2)
        = (Copy1GaugeAlgebra.Y_diag16 * Copy1GaugeAlgebra.T_su2 0) * Copy1GaugeAlgebra.T_su2 0 +
          (Copy1GaugeAlgebra.Y_diag16 * Copy1GaugeAlgebra.T_su2 1) * Copy1GaugeAlgebra.T_su2 1 +
          (Copy1GaugeAlgebra.Y_diag16 * Copy1GaugeAlgebra.T_su2 2) * Copy1GaugeAlgebra.T_su2 2 := by
            noncomm_ring
      _ = (Copy1GaugeAlgebra.T_su2 0 * Copy1GaugeAlgebra.Y_diag16) * Copy1GaugeAlgebra.T_su2 0 +
          (Copy1GaugeAlgebra.T_su2 1 * Copy1GaugeAlgebra.Y_diag16) * Copy1GaugeAlgebra.T_su2 1 +
          (Copy1GaugeAlgebra.T_su2 2 * Copy1GaugeAlgebra.Y_diag16) * Copy1GaugeAlgebra.T_su2 2 := by
            rw [h0, h1, h2]
      _ = Copy1GaugeAlgebra.T_su2 0 * (Copy1GaugeAlgebra.Y_diag16 * Copy1GaugeAlgebra.T_su2 0) +
          Copy1GaugeAlgebra.T_su2 1 * (Copy1GaugeAlgebra.Y_diag16 * Copy1GaugeAlgebra.T_su2 1) +
          Copy1GaugeAlgebra.T_su2 2 * (Copy1GaugeAlgebra.Y_diag16 * Copy1GaugeAlgebra.T_su2 2) := by
            simp only [mul_assoc]
      _ = Copy1GaugeAlgebra.T_su2 0 * (Copy1GaugeAlgebra.T_su2 0 * Copy1GaugeAlgebra.Y_diag16) +
          Copy1GaugeAlgebra.T_su2 1 * (Copy1GaugeAlgebra.T_su2 1 * Copy1GaugeAlgebra.Y_diag16) +
          Copy1GaugeAlgebra.T_su2 2 * (Copy1GaugeAlgebra.T_su2 2 * Copy1GaugeAlgebra.Y_diag16) := by
            rw [h0, h1, h2]
      _ = (Copy1GaugeAlgebra.T_su2 0 * Copy1GaugeAlgebra.T_su2 0 +
            Copy1GaugeAlgebra.T_su2 1 * Copy1GaugeAlgebra.T_su2 1 +
            Copy1GaugeAlgebra.T_su2 2 * Copy1GaugeAlgebra.T_su2 2) * Copy1GaugeAlgebra.Y_diag16 := by
            noncomm_ring
  have hY_Lcas :
      Copy1GaugeAlgebra.Y_diag16 * QuantumFoundations.L_su3_casimir =
        QuantumFoundations.L_su3_casimir * Copy1GaugeAlgebra.Y_diag16 := by
    unfold QuantumFoundations.L_su3_casimir
    exact comm_sum_prod Copy1GaugeAlgebra.Y_diag16 Copy1GaugeAlgebra.L_su3
      (fun a => (hLY a).symm)
  have hcas_comm :
      QuantumFoundations.T_su2_casimir * QuantumFoundations.L_su3_casimir =
        QuantumFoundations.L_su3_casimir * QuantumFoundations.T_su2_casimir := by
    rw [hTcas, hLcas, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; exact mul_comm _ _
  rcases copy1_multiplet_checks with ⟨hc8_ne, hc8_eq, hc12_ne, hc4_eq, hq6, hq16⟩
  have hn8 : (Finset.univ.filter fun i : Fin 16 =>
      EdgeAxes.twoT3 (Copy1GaugeAlgebra.copy1Root i) ≠ 0).card = 8 := by
    simp only [copy1Root_eq_lit16]; exact hc8_ne
  have hz8 : (Finset.univ.filter fun i : Fin 16 =>
      EdgeAxes.twoT3 (Copy1GaugeAlgebra.copy1Root i) = 0).card = 8 := by
    simp only [copy1Root_eq_lit16]; exact hc8_eq
  have hn12 : (Finset.univ.filter fun i : Fin 16 =>
      EdgeAxes.c2Col (Copy1GaugeAlgebra.copy1Root i) ≠ 0).card = 12 := by
    simp only [copy1Root_eq_lit16]; exact hc12_ne
  have hz4 : (Finset.univ.filter fun i : Fin 16 =>
      EdgeAxes.c2Col (Copy1GaugeAlgebra.copy1Root i) = 0).card = 4 := by
    simp only [copy1Root_eq_lit16]; exact hc4_eq
  have htr_Tcas : Matrix.trace QuantumFoundations.T_su2_casimir = (6 : ℂ) := by
    rw [hTcas, Matrix.trace_diagonal]
    simp_rw [copy1Root_eq_lit16]
    have hc : (∑ i : Fin 16,
        if EdgeAxes.twoT3 (copy1Lit16 i) = 0 then (0 : ℂ) else (3 / 4 : ℂ)) =
        (((∑ i : Fin 16,
          if EdgeAxes.twoT3 (copy1Lit16 i) = 0 then (0 : ℚ) else 3 / 4 : ℚ) : ℂ)) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> norm_num
    rw [hc, hq6]
    norm_num
  have htr_Lcas : Matrix.trace QuantumFoundations.L_su3_casimir = (16 : ℂ) := by
    rw [hLcas, Matrix.trace_diagonal]
    simp_rw [copy1Root_eq_lit16]
    have hc : (∑ i : Fin 16,
        if EdgeAxes.c2Col (copy1Lit16 i) = 0 then (0 : ℂ) else (4 / 3 : ℂ)) =
        (((∑ i : Fin 16,
          if EdgeAxes.c2Col (copy1Lit16 i) = 0 then (0 : ℚ) else 4 / 3 : ℚ) : ℂ)) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> norm_num
    rw [hc, hq16]
    norm_num
  have hT_sq_tr : ∀ b : Fin 3, Matrix.trace (Copy1GaugeAlgebra.T_su2 b ^ 2) = (2 : ℂ) := by
    let T0 := Copy1GaugeAlgebra.T_su2 0
    let T1 := Copy1GaugeAlgebra.T_su2 1
    let T2 := Copy1GaugeAlgebra.T_su2 2
    have hT0_eq : T0 = (-Complex.I) • (T1 * T2 - T2 * T1) := by
      rw [h12, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    have hT1_eq : T1 = (-Complex.I) • (T2 * T0 - T0 * T2) := by
      rw [h20, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    have hT2_eq : T2 = (-Complex.I) • (T0 * T1 - T1 * T0) := by
      rw [h01, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    have h0_tr : Matrix.trace (T0 ^ 2) =
        (-Complex.I) * (Matrix.trace (T0 * T1 * T2) - Matrix.trace (T0 * T2 * T1)) := by
      calc Matrix.trace (T0 ^ 2)
          = Matrix.trace (T0 * ((-Complex.I) • (T1 * T2 - T2 * T1))) := by
            rw [sq]; nth_rw 2 [hT0_eq]
        _ = (-Complex.I) * Matrix.trace (T0 * T1 * T2 - T0 * T2 * T1) := by
            rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_sub, ← mul_assoc, ← mul_assoc]
        _ = (-Complex.I) * (Matrix.trace (T0 * T1 * T2) - Matrix.trace (T0 * T2 * T1)) := by
            rw [Matrix.trace_sub]
    have h1_tr : Matrix.trace (T1 ^ 2) =
        (-Complex.I) * (Matrix.trace (T1 * T2 * T0) - Matrix.trace (T1 * T0 * T2)) := by
      calc Matrix.trace (T1 ^ 2)
          = Matrix.trace (T1 * ((-Complex.I) • (T2 * T0 - T0 * T2))) := by
            rw [sq]; nth_rw 2 [hT1_eq]
        _ = (-Complex.I) * Matrix.trace (T1 * T2 * T0 - T1 * T0 * T2) := by
            rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_sub, ← mul_assoc, ← mul_assoc]
        _ = (-Complex.I) * (Matrix.trace (T1 * T2 * T0) - Matrix.trace (T1 * T0 * T2)) := by
            rw [Matrix.trace_sub]
    have h2_tr : Matrix.trace (T2 ^ 2) =
        (-Complex.I) * (Matrix.trace (T2 * T0 * T1) - Matrix.trace (T2 * T1 * T0)) := by
      calc Matrix.trace (T2 ^ 2)
          = Matrix.trace (T2 * ((-Complex.I) • (T0 * T1 - T1 * T0))) := by
            rw [sq]; nth_rw 2 [hT2_eq]
        _ = (-Complex.I) * Matrix.trace (T2 * T0 * T1 - T2 * T1 * T0) := by
            rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_sub, ← mul_assoc, ← mul_assoc]
        _ = (-Complex.I) * (Matrix.trace (T2 * T0 * T1) - Matrix.trace (T2 * T1 * T0)) := by
            rw [Matrix.trace_sub]
    have h012_1 : Matrix.trace (T0 * T1 * T2) = Matrix.trace (T1 * T2 * T0) := by
      rw [mul_assoc, Matrix.trace_mul_comm T0 (T1 * T2)]
    have h012_2 : Matrix.trace (T0 * T1 * T2) = Matrix.trace (T2 * T0 * T1) := by
      rw [Matrix.trace_mul_comm (T0 * T1) T2, ← mul_assoc]
    have h021_1 : Matrix.trace (T0 * T2 * T1) = Matrix.trace (T1 * T0 * T2) := by
      rw [Matrix.trace_mul_comm (T0 * T2) T1, ← mul_assoc]
    have h021_2 : Matrix.trace (T0 * T2 * T1) = Matrix.trace (T2 * T1 * T0) := by
      rw [mul_assoc, Matrix.trace_mul_comm T0 (T2 * T1)]
    have heq01 : Matrix.trace (T0 ^ 2) = Matrix.trace (T1 ^ 2) := by
      rw [h0_tr, h1_tr, h012_1, h021_1]
    have heq02 : Matrix.trace (T0 ^ 2) = Matrix.trace (T2 ^ 2) := by
      rw [h0_tr, h2_tr, h012_2, h021_2]
    have hsum3 : (3 : ℂ) * Matrix.trace (T0 ^ 2) = 6 := by
      calc (3 : ℂ) * Matrix.trace (T0 ^ 2)
          = Matrix.trace (T0 ^ 2) + Matrix.trace (T1 ^ 2) + Matrix.trace (T2 ^ 2) := by
            rw [← heq01, ← heq02]; ring
        _ = Matrix.trace QuantumFoundations.T_su2_casimir := by
            unfold QuantumFoundations.T_su2_casimir
            simp only [sq, Matrix.trace_add]
            rfl
        _ = 6 := htr_Tcas
    have hT0_2 : Matrix.trace (T0 ^ 2) = 2 :=
      mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0) (by rw [hsum3]; norm_num)
    intro b
    fin_cases b
    · exact hT0_2
    · exact heq01.symm.trans hT0_2
    · exact heq02.symm.trans hT0_2
  exact ⟨⟨hTcas, hLcas, hc2Col_iff⟩,
    ⟨hTcas_self, hLcas_self, hL_Tcas, hT_Lcas, hY_Tcas, hY_Lcas, hcas_comm⟩,
    ⟨hn8, hz8, hn12, hz4, htr_Tcas, htr_Lcas, hT_sq_tr⟩⟩

private def a3OffEntryPos (M : Matrix (Fin 4) (Fin 4) ℤ) : Fin 4 × Fin 4 :=
  (((List.finRange 4).flatMap fun i => (List.finRange 4).map fun j => (i, j)).find?
    fun p => decide (M p.1 p.2 ≠ 0)).getD (0, 0)

private def a3RootIdxAt (i j : Fin 4) : Fin 12 :=
  ((List.finRange 12).find? fun k =>
    decide (ThreeGenerations.a3Adj15[k.val]! i j ≠ 0)).getD 0

private def a3Cartan3x3 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i r => ThreeGenerations.a3Cartan3[r.val]! ⟨i.val, by omega⟩ ⟨i.val, by omega⟩

private lemma a3Cartan3x3_det_ne_zero : a3Cartan3x3.det ≠ 0 := by
  have hcart := ThreeGenerations.E8_Copy4_Decoupling_NoGo_And_E10_Escape.2.2.2.1.2.1
  rcases hcart with ⟨hQv5, hQf1, hQf2, _, _⟩
  have hM : a3Cartan3x3 = !![1, -1, -1; 1, 1, -1; 1, 0, 2] := by
    ext i r
    simp only [a3Cartan3x3, ThreeGenerations.a3Cartan3, Matrix.of_apply, hQv5, hQf1, hQf2]
    fin_cases i <;> fin_cases r <;> rfl
  rw [hM, Matrix.det_fin_three]
  decide +kernel

private def a3CheckOne4x4 (X : Matrix (Fin 4) (Fin 4) ℤ) (seen : List (Fin 4 × Fin 4)) :
    Option (List (Fin 4 × Fin 4)) :=
  let p := a3OffEntryPos X
  if !(p ∈ seen) && (p.1 != p.2) && ((X p.1 p.2) ^ 2 == 1) &&
      ((List.finRange 4).all fun i => (List.finRange 4).all fun j =>
        if (i, j) = p then true else X i j == 0)
  then some (p :: seen)
  else none

private def a3CheckRootsList : List (Fin 8 → ℤ) → List (Fin 4 × Fin 4) → Bool
  | [], seen => seen.length == 12
  | a :: as, seen =>
    match a3CheckOne4x4 (ThreeGenerations.a3CopyMat4 a) seen with
    | some seen' => a3CheckRootsList as seen'
    | none => false

private lemma a3RootsList_chk :
    a3CheckRootsList E10126AndE11E12GravityLine.a3Roots12 [] = true := by decide +kernel

private lemma a3CheckRootsList_props : ∀ (l : List (Fin 8 → ℤ)) (seen : List (Fin 4 × Fin 4)),
    a3CheckRootsList l seen = true →
    seen.length + l.length = 12 ∧
    (∀ a ∈ l,
      let X := ThreeGenerations.a3CopyMat4 a
      let p := a3OffEntryPos X
      p ∉ seen ∧ p.1 ≠ p.2 ∧ (X p.1 p.2) ^ 2 = 1 ∧
      ∀ i j : Fin 4, (i, j) ≠ p → X i j = 0) ∧
    (l.map fun a => a3OffEntryPos (ThreeGenerations.a3CopyMat4 a)).Nodup := by
  intro l
  induction l with
  | nil =>
    intro seen h
    simp only [a3CheckRootsList, beq_iff_eq] at h
    exact ⟨by simp [h], fun _ hm => absurd hm List.not_mem_nil, List.nodup_nil⟩
  | cons a as ih =>
    intro seen h
    simp only [a3CheckRootsList] at h
    cases hm : a3CheckOne4x4 (ThreeGenerations.a3CopyMat4 a) seen with
    | none => rw [hm] at h; cases h
    | some seen' =>
      rw [hm] at h
      dsimp only [a3CheckOne4x4] at hm
      split_ifs at hm with hc
      simp only [Option.some.injEq] at hm
      subst hm
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        bne_iff_ne, beq_iff_eq] at hc
      rcases hc with ⟨⟨⟨hns, hne⟩, hsq⟩, hall⟩
      have hzero : ∀ i j : Fin 4, (i, j) ≠ a3OffEntryPos (ThreeGenerations.a3CopyMat4 a) →
          ThreeGenerations.a3CopyMat4 a i j = 0 := fun i j hij => by
        have hx := List.all_eq_true.mp (List.all_eq_true.mp hall i (List.mem_finRange i)) j
          (List.mem_finRange j)
        simpa [hij, beq_iff_eq] using hx
      rcases ih _ h with ⟨hlen, hmem, hnd⟩
      have ha_prop :
          a3OffEntryPos (ThreeGenerations.a3CopyMat4 a) ∉ seen ∧
          (a3OffEntryPos (ThreeGenerations.a3CopyMat4 a)).1 ≠
            (a3OffEntryPos (ThreeGenerations.a3CopyMat4 a)).2 ∧
          (ThreeGenerations.a3CopyMat4 a (a3OffEntryPos (ThreeGenerations.a3CopyMat4 a)).1
            (a3OffEntryPos (ThreeGenerations.a3CopyMat4 a)).2) ^ 2 = 1 ∧
          ∀ i j : Fin 4, (i, j) ≠ a3OffEntryPos (ThreeGenerations.a3CopyMat4 a) →
            ThreeGenerations.a3CopyMat4 a i j = 0 :=
        ⟨hns, hne, hsq, hzero⟩
      refine ⟨by simp only [List.length_cons] at hlen ⊢; omega, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxs
        · exact ha_prop
        · have hx' := hmem x hxs
          exact ⟨fun hs => hx'.1 (List.mem_cons_of_mem _ hs), hx'.2.1, hx'.2.2.1, hx'.2.2.2⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem_a => ?_, hnd⟩
        rcases List.mem_map.mp hmem_a with ⟨x, hxs, hx_eq⟩
        exact (hmem x hxs).1 (by rw [hx_eq]; exact List.mem_cons_self)

private lemma list_find?_spec {α : Type} (l : List α) (p : α → Bool) :
    (∀ y, l.find? p = some y → y ∈ l ∧ p y = true) ∧
    (l.find? p = none → ∀ y ∈ l, p y = false) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.find?_cons]
    cases hx : p x
    · refine ⟨fun y hy => ?_, fun hn y hy => ?_⟩
      · have h1 := ih.1 y hy
        exact ⟨List.mem_cons_of_mem x h1.1, h1.2⟩
      · rcases List.mem_cons.mp hy with rfl | hmem
        · exact hx
        · exact ih.2 hn y hmem
    · simp only [Option.some.injEq]
      refine ⟨?_, fun h => by cases h⟩
      rintro y rfl
      exact ⟨List.mem_cons_self, hx⟩

private lemma a3Q_off_vals : ∀ q1 q2 : Fin 4, q1 ≠ q2 →
    (![1, 1, 1, -3] : Fin 4 → ℤ) q1 - ![1, 1, 1, -3] q2 = 0 ∨
    (![1, 1, 1, -3] : Fin 4 → ℤ) q1 - ![1, 1, 1, -3] q2 = 4 ∨
    (![1, 1, 1, -3] : Fin 4 → ℤ) q1 - ![1, 1, 1, -3] q2 = -4 := by
  decide

private lemma split15_card (P : Fin 15 → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter fun k : Fin 12 => P ⟨k.val, by omega⟩).card +
      (Finset.univ.filter fun r : Fin 3 => P ⟨12 + r.val, by omega⟩).card := by
  have hdisj : Disjoint
      (Finset.univ.filter (fun k : Fin 15 => k.val < 12 ∧ P k))
      (Finset.univ.filter (fun k : Fin 15 => ¬ k.val < 12 ∧ P k)) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Finset.mem_filter] at h1 h2; omega
  have hrewrite :
      Finset.univ.filter P =
        Finset.univ.filter (fun k : Fin 15 => k.val < 12 ∧ P k) ∪
        Finset.univ.filter (fun k : Fin 15 => ¬ k.val < 12 ∧ P k) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hk : k.val < 12 <;> simp [hk]
  rw [hrewrite, Finset.card_union_of_disjoint hdisj]
  congr 1
  · refine Finset.card_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2.1⟩) ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk.2
    · intro a _ b _ h; ext; simp only [Fin.mk.injEq] at h; exact h
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt, hk⟩, rfl⟩
  · refine Finset.card_bij (fun k hk => ⟨k.val - 12, by
        have := (Finset.mem_filter.mp hk).2.1; omega⟩) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have heq : (⟨12 + (k.val - 12), by omega⟩ : Fin 15) = k := by ext; dsimp; omega
      rw [heq]
      exact hk.2
    · intro a ha b hb h
      have h1 := (Finset.mem_filter.mp ha).2.1
      have h2 := (Finset.mem_filter.mp hb).2.1
      ext; simp only [Fin.mk.injEq] at h; omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      refine ⟨⟨12 + r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, hr⟩, ?_⟩
      ext; simp

private lemma a3Adj15_basis_and_grading_checks :
    (E10126AndE11E12GravityLine.a3Roots12.length = 12 ∧
     ThreeGenerations.a3Adj15.length = 15 ∧
     (∀ k : Fin 15, (ThreeGenerations.a3Adj15[k.val]!).trace = 0) ∧
     (∀ r : Fin 3,
       ThreeGenerations.a3Adj15[12 + r.val]! = ThreeGenerations.a3Cartan3[r.val]! ∧
       ∀ i j : Fin 4, i ≠ j → ThreeGenerations.a3Adj15[12 + r.val]! i j = 0) ∧
     (∀ k : Fin 12,
       let X := ThreeGenerations.a3Adj15[k.val]!
       let p := a3OffEntryPos X
       p.1 ≠ p.2 ∧ X p.1 p.2 ≠ 0 ∧ (X p.1 p.2) ^ 2 = 1 ∧
       (∀ i j : Fin 4, (i, j) ≠ p → X i j = 0) ∧
       a3RootIdxAt p.1 p.2 = k) ∧
     (∀ i j : Fin 4, i ≠ j → ThreeGenerations.a3Adj15[(a3RootIdxAt i j).val]! i j ≠ 0)) ∧
    (ThreeGenerations.Q_v5_mat4 = Matrix.diagonal ![1, 1, 1, -3] ∧
     (∀ r₁ r₂ : Fin 3,
       ThreeGenerations.a3Cartan3[r₁.val]! * ThreeGenerations.a3Cartan3[r₂.val]! =
         ThreeGenerations.a3Cartan3[r₂.val]! * ThreeGenerations.a3Cartan3[r₁.val]!) ∧
     (∀ k : Fin 15,
       let X := ThreeGenerations.a3Adj15[k.val]!
       let C := ThreeGenerations.Q_v5_mat4 * X - X * ThreeGenerations.Q_v5_mat4
       C = 0 ∨ C = (4 : ℤ) • X ∨ C = (-4 : ℤ) • X) ∧
     (Finset.univ.filter fun k : Fin 15 =>
       ThreeGenerations.Q_v5_mat4 * ThreeGenerations.a3Adj15[k.val]! -
         ThreeGenerations.a3Adj15[k.val]! * ThreeGenerations.Q_v5_mat4 = 0).card = 9 ∧
     (Finset.univ.filter fun k : Fin 15 =>
       ThreeGenerations.Q_v5_mat4 * ThreeGenerations.a3Adj15[k.val]! -
         ThreeGenerations.a3Adj15[k.val]! * ThreeGenerations.Q_v5_mat4 =
         (4 : ℤ) • ThreeGenerations.a3Adj15[k.val]!).card = 3 ∧
     (Finset.univ.filter fun k : Fin 15 =>
       ThreeGenerations.Q_v5_mat4 * ThreeGenerations.a3Adj15[k.val]! -
         ThreeGenerations.a3Adj15[k.val]! * ThreeGenerations.Q_v5_mat4 =
         (-4 : ℤ) • ThreeGenerations.a3Adj15[k.val]!).card = 3) := by
  have hTG := ThreeGenerations.E8_Copy4_Decoupling_NoGo_And_E10_Escape
  have hlen12 : E10126AndE11E12GravityLine.a3Roots12.length = 12 := hTG.2.2.2.1.1.1
  have hlen15 : ThreeGenerations.a3Adj15.length = 15 := hTG.2.2.2.1.1.2.1
  have hcart := hTG.2.2.2.1.2.1
  rcases hcart with ⟨hQv5, hQf1, hQf2, _, htr_all⟩
  rcases a3CheckRootsList_props E10126AndE11E12GravityLine.a3Roots12 [] a3RootsList_chk with
    ⟨_, hmem12, hnd12⟩
  have htr_Z : ∀ k : Fin 15, (ThreeGenerations.a3Adj15[k.val]!).trace = 0 := by
    intro k
    have hk : k.val < ThreeGenerations.a3Adj15.length := by rw [hlen15]; exact k.isLt
    simp only [hk, getElem!_pos]
    exact htr_all _ (List.getElem_mem hk)
  have hadj_lt12 : ∀ k : Fin 12,
      ThreeGenerations.a3Adj15[k.val]! =
        ThreeGenerations.a3CopyMat4 (E10126AndE11E12GravityLine.a3Roots12[k.val]'(by omega)) := by
    intro k
    have hk : k.val < ((E10126AndE11E12GravityLine.a3Roots12.map ThreeGenerations.a3CopyMat4) ++
        ThreeGenerations.a3Cartan3).length := by
      change k.val < ThreeGenerations.a3Adj15.length; rw [hlen15]; omega
    have hk12 : k.val < (E10126AndE11E12GravityLine.a3Roots12.map ThreeGenerations.a3CopyMat4).length := by
      rw [List.length_map, hlen12]; exact k.isLt
    unfold ThreeGenerations.a3Adj15
    simp only [hk, getElem!_pos]
    rw [List.getElem_append_left hk12, List.getElem_map]
  have hadj_ge12 : ∀ r : Fin 3,
      ThreeGenerations.a3Adj15[12 + r.val]! = ThreeGenerations.a3Cartan3[r.val]! := by
    intro r
    have hk : 12 + r.val < ((E10126AndE11E12GravityLine.a3Roots12.map ThreeGenerations.a3CopyMat4) ++
        ThreeGenerations.a3Cartan3).length := by
      change 12 + r.val < ThreeGenerations.a3Adj15.length; rw [hlen15]; omega
    have hr3 : r.val < ThreeGenerations.a3Cartan3.length := r.isLt
    have hlen_m : (E10126AndE11E12GravityLine.a3Roots12.map ThreeGenerations.a3CopyMat4).length = 12 := by
      rw [List.length_map, hlen12]
    have hge : (E10126AndE11E12GravityLine.a3Roots12.map ThreeGenerations.a3CopyMat4).length ≤
        12 + r.val := by omega
    unfold ThreeGenerations.a3Adj15
    simp only [hk, hr3, getElem!_pos]
    rw [List.getElem_append_right hge]
    simp only [hlen_m, Nat.add_sub_cancel_left]
  have hdiag_r : ∀ r : Fin 3, ∃ f : Fin 4 → ℤ,
      ThreeGenerations.a3Cartan3[r.val]! = Matrix.diagonal f := fun r => by
    fin_cases r
    · exact ⟨_, hQv5⟩
    · exact ⟨_, hQf1⟩
    · exact ⟨_, hQf2⟩
  have hcartan_diag : ∀ r : Fin 3, ∀ i j : Fin 4, i ≠ j →
      ThreeGenerations.a3Adj15[12 + r.val]! i j = 0 := by
    intro r i j hij
    rcases hdiag_r r with ⟨f, hf⟩
    rw [hadj_ge12 r, hf, Matrix.diagonal_apply]
    simp only [hij, ↓reduceIte]
  have hk12_basic : ∀ k : Fin 12,
      let X := ThreeGenerations.a3Adj15[k.val]!
      let p := a3OffEntryPos X
      p.1 ≠ p.2 ∧ X p.1 p.2 ≠ 0 ∧ (X p.1 p.2) ^ 2 = 1 ∧
      (∀ i j : Fin 4, (i, j) ≠ p → X i j = 0) := by
    intro k
    have hmemk := hmem12 (E10126AndE11E12GravityLine.a3Roots12[k.val]'(by omega)) (List.getElem_mem _)
    rw [← hadj_lt12 k] at hmemk
    rcases hmemk with ⟨_, hne, hsq, hzero⟩
    have hnz : ThreeGenerations.a3Adj15[k.val]! (a3OffEntryPos (ThreeGenerations.a3Adj15[k.val]!)).1
        (a3OffEntryPos (ThreeGenerations.a3Adj15[k.val]!)).2 ≠ 0 := by
      intro h0
      rw [h0] at hsq
      norm_num at hsq
    exact ⟨hne, hnz, hsq, hzero⟩
  have hk12_inj : Function.Injective (fun k : Fin 12 =>
      (⟨a3OffEntryPos (ThreeGenerations.a3Adj15[k.val]!), (hk12_basic k).1⟩ :
        {q : Fin 4 × Fin 4 // q.1 ≠ q.2})) := by
    intro k₁ k₂ heq
    have hp_eq : a3OffEntryPos (ThreeGenerations.a3CopyMat4
        (E10126AndE11E12GravityLine.a3Roots12[k₁.val]'(by omega))) =
        a3OffEntryPos (ThreeGenerations.a3CopyMat4
          (E10126AndE11E12GravityLine.a3Roots12[k₂.val]'(by omega))) := by
      rw [← hadj_lt12 k₁, ← hadj_lt12 k₂]
      exact congrArg Subtype.val heq
    have hlen_map : (E10126AndE11E12GravityLine.a3Roots12.map fun a =>
        a3OffEntryPos (ThreeGenerations.a3CopyMat4 a)).length = 12 := by simp [hlen12]
    have hget : (E10126AndE11E12GravityLine.a3Roots12.map fun a =>
        a3OffEntryPos (ThreeGenerations.a3CopyMat4 a))[k₁.val]'(by rw [hlen_map]; exact k₁.isLt) =
        (E10126AndE11E12GravityLine.a3Roots12.map fun a =>
          a3OffEntryPos (ThreeGenerations.a3CopyMat4 a))[k₂.val]'(by rw [hlen_map]; exact k₂.isLt) := by
      simpa [List.getElem_map] using hp_eq
    have hval := (List.Nodup.getElem_inj_iff hnd12).mp hget
    exact Fin.ext hval
  have hcard_off : Fintype.card {q : Fin 4 × Fin 4 // q.1 ≠ q.2} = 12 := by decide
  have hk12_bij : Function.Bijective (fun k : Fin 12 =>
      (⟨a3OffEntryPos (ThreeGenerations.a3Adj15[k.val]!), (hk12_basic k).1⟩ :
        {q : Fin 4 × Fin 4 // q.1 ≠ q.2})) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hk12_inj, by simp [hcard_off]⟩
  have hidx_eq : ∀ k : Fin 12,
      a3RootIdxAt (a3OffEntryPos (ThreeGenerations.a3Adj15[k.val]!)).1
        (a3OffEntryPos (ThreeGenerations.a3Adj15[k.val]!)).2 = k := by
    intro k
    let p := a3OffEntryPos (ThreeGenerations.a3Adj15[k.val]!)
    let pred : Fin 12 → Bool := fun m => decide (ThreeGenerations.a3Adj15[m.val]! p.1 p.2 ≠ 0)
    have hpk : pred k = true := decide_eq_true (hk12_basic k).2.1
    have huniq : ∀ m : Fin 12, pred m = true → m = k := by
      intro m hm
      have hmnz : ThreeGenerations.a3Adj15[m.val]! p.1 p.2 ≠ 0 := of_decide_eq_true hm
      by_contra hmk
      have hpeq : p ≠ a3OffEntryPos (ThreeGenerations.a3Adj15[m.val]!) := fun heq =>
        hmk (hk12_inj (Subtype.ext heq)).symm
      exact hmnz ((hk12_basic m).2.2.2 p.1 p.2 hpeq)
    have hspec := list_find?_spec (List.finRange 12) pred
    unfold a3RootIdxAt
    cases hf : (List.finRange 12).find? pred with
    | none => exact False.elim (by have := hspec.2 hf k (List.mem_finRange k); rw [hpk] at this; cases this)
    | some m =>
      have hm := (hspec.1 m hf).2
      simp only [Option.getD_some]
      exact huniq m hm
  have hk12_full : ∀ k : Fin 12,
      let X := ThreeGenerations.a3Adj15[k.val]!
      let p := a3OffEntryPos X
      p.1 ≠ p.2 ∧ X p.1 p.2 ≠ 0 ∧ (X p.1 p.2) ^ 2 = 1 ∧
      (∀ i j : Fin 4, (i, j) ≠ p → X i j = 0) ∧
      a3RootIdxAt p.1 p.2 = k := fun k =>
    ⟨(hk12_basic k).1, (hk12_basic k).2.1, (hk12_basic k).2.2.1, (hk12_basic k).2.2.2, hidx_eq k⟩
  have hroot_nz : ∀ i j : Fin 4, i ≠ j →
      ThreeGenerations.a3Adj15[(a3RootIdxAt i j).val]! i j ≠ 0 := by
    intro i j hij
    obtain ⟨k, hk⟩ := hk12_bij.2 ⟨(i, j), hij⟩
    have hpeq : a3OffEntryPos (ThreeGenerations.a3Adj15[k.val]!) = (i, j) := congrArg Subtype.val hk
    have hidx : a3RootIdxAt i j = k := by
      have h := hidx_eq k
      rw [hpeq] at h
      exact h
    have hp1 : i = (a3OffEntryPos (ThreeGenerations.a3Adj15[k.val]!)).1 := congrArg Prod.fst hpeq.symm
    have hp2 : j = (a3OffEntryPos (ThreeGenerations.a3Adj15[k.val]!)).2 := congrArg Prod.snd hpeq.symm
    rw [hidx, hp1, hp2]
    exact (hk12_basic k).2.1
  have hC_comm : ∀ r₁ r₂ : Fin 3,
      ThreeGenerations.a3Cartan3[r₁.val]! * ThreeGenerations.a3Cartan3[r₂.val]! =
        ThreeGenerations.a3Cartan3[r₂.val]! * ThreeGenerations.a3Cartan3[r₁.val]! := by
    intro r₁ r₂
    rcases hdiag_r r₁ with ⟨f₁, hf₁⟩
    rcases hdiag_r r₂ with ⟨f₂, hf₂⟩
    rw [hf₁, hf₂, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm (f₁ i) (f₂ i)
  let d : Fin 4 → ℤ := ![1, 1, 1, -3]
  have hQ_comm_single : ∀ (X : Matrix (Fin 4) (Fin 4) ℤ) (p : Fin 4 × Fin 4),
      (∀ i j : Fin 4, (i, j) ≠ p → X i j = 0) →
      ThreeGenerations.Q_v5_mat4 * X - X * ThreeGenerations.Q_v5_mat4 =
        (d p.1 - d p.2) • X := by
    intro X p hz
    rw [hQv5]
    ext i j
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
      smul_eq_mul, d]
    by_cases hij : (i, j) = p
    · rcases hij with rfl
      ring
    · rw [hz i j hij, mul_zero, zero_mul, sub_self, mul_zero]
  have hd_vals : ∀ q : Fin 4 × Fin 4, q.1 ≠ q.2 →
      d q.1 - d q.2 = 0 ∨ d q.1 - d q.2 = 4 ∨ d q.1 - d q.2 = -4 :=
    fun q hq => a3Q_off_vals q.1 q.2 hq
  have hgr_k12 : ∀ k : Fin 12,
      let X := ThreeGenerations.a3Adj15[k.val]!
      let p := a3OffEntryPos X
      ThreeGenerations.Q_v5_mat4 * X - X * ThreeGenerations.Q_v5_mat4 = (d p.1 - d p.2) • X :=
    fun k => hQ_comm_single _ _ (hk12_basic k).2.2.2
  have hgr_r3 : ∀ r : Fin 3,
      ThreeGenerations.Q_v5_mat4 * ThreeGenerations.a3Adj15[12 + r.val]! -
        ThreeGenerations.a3Adj15[12 + r.val]! * ThreeGenerations.Q_v5_mat4 = 0 := by
    intro r
    rw [hadj_ge12 r, hQv5]
    rcases hdiag_r r with ⟨f, hf⟩
    have heq : (fun i : Fin 4 => (![1, 1, 1, -3] : Fin 4 → ℤ) i * f i) =
        fun i : Fin 4 => f i * (![1, 1, 1, -3] : Fin 4 → ℤ) i :=
      funext fun i => mul_comm _ _
    rw [hf, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, heq, sub_self]
  have hgr_cases : ∀ k : Fin 15,
      let X := ThreeGenerations.a3Adj15[k.val]!
      let C := ThreeGenerations.Q_v5_mat4 * X - X * ThreeGenerations.Q_v5_mat4
      C = 0 ∨ C = (4 : ℤ) • X ∨ C = (-4 : ℤ) • X := by
    intro k
    by_cases hk12 : k.val < 12
    · let k12 : Fin 12 := ⟨k.val, hk12⟩
      have heq : k.val = k12.val := rfl
      have hc := hgr_k12 k12
      dsimp only [k12] at hc
      rcases hd_vals _ (hk12_basic k12).1 with h0 | h4 | hm4
      · left; rw [hc, h0, zero_smul]
      · right; left; rw [hc, h4]
      · right; right; rw [hc, hm4]
    · let r : Fin 3 := ⟨k.val - 12, by omega⟩
      have heq : k.val = 12 + r.val := by simp [r]; omega
      left
      simpa only [heq] using hgr_r3 r
  have hgr_eq_smul : ∀ (k : Fin 12) (c : ℤ),
      ((d (a3OffEntryPos (ThreeGenerations.a3Adj15[k.val]!)).1 -
        d (a3OffEntryPos (ThreeGenerations.a3Adj15[k.val]!)).2) •
          ThreeGenerations.a3Adj15[k.val]! = c • ThreeGenerations.a3Adj15[k.val]!) ↔
      d (a3OffEntryPos (ThreeGenerations.a3Adj15[k.val]!)).1 -
        d (a3OffEntryPos (ThreeGenerations.a3Adj15[k.val]!)).2 = c := by
    intro k c
    constructor
    · intro h
      let p := a3OffEntryPos (ThreeGenerations.a3Adj15[k.val]!)
      have hp := congrFun (congrFun h p.1) p.2
      simp only [Matrix.smul_apply, smul_eq_mul] at hp
      exact mul_right_cancel₀ (hk12_basic k).2.1 hp
    · intro hc; rw [hc]
  have hgr_card_help : ∀ c : ℤ,
      ((Finset.univ.filter fun k : Fin 12 =>
        d (a3OffEntryPos (ThreeGenerations.a3Adj15[k.val]!)).1 -
          d (a3OffEntryPos (ThreeGenerations.a3Adj15[k.val]!)).2 = c).card =
      (Finset.univ.filter fun q : {q : Fin 4 × Fin 4 // q.1 ≠ q.2} => d q.1.1 - d q.1.2 = c).card) := by
    intro c
    refine Finset.card_bij (fun k _ =>
        ⟨a3OffEntryPos (ThreeGenerations.a3Adj15[k.val]!), (hk12_basic k).1⟩) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk
    · intro k₁ _ k₂ _ heq; exact hk12_inj heq
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      obtain ⟨k, rfl⟩ := hk12_bij.2 q
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hq⟩, rfl⟩
  have hoff_c0 : (Finset.univ.filter fun q : {q : Fin 4 × Fin 4 // q.1 ≠ q.2} =>
      d q.1.1 - d q.1.2 = 0).card = 6 := by dsimp only [d]; decide
  have hoff_c4 : (Finset.univ.filter fun q : {q : Fin 4 × Fin 4 // q.1 ≠ q.2} =>
      d q.1.1 - d q.1.2 = 4).card = 3 := by dsimp only [d]; decide
  have hoff_cm4 : (Finset.univ.filter fun q : {q : Fin 4 × Fin 4 // q.1 ≠ q.2} =>
      d q.1.1 - d q.1.2 = -4).card = 3 := by dsimp only [d]; decide
  have hgr0 : (Finset.univ.filter fun k : Fin 15 =>
      ThreeGenerations.Q_v5_mat4 * ThreeGenerations.a3Adj15[k.val]! -
        ThreeGenerations.a3Adj15[k.val]! * ThreeGenerations.Q_v5_mat4 = 0).card = 9 := by
    rw [split15_card]
    have h1 : (Finset.univ.filter fun k : Fin 12 =>
        ThreeGenerations.Q_v5_mat4 * ThreeGenerations.a3Adj15[k.val]! -
          ThreeGenerations.a3Adj15[k.val]! * ThreeGenerations.Q_v5_mat4 = 0) =
        Finset.univ.filter fun k : Fin 12 =>
          d (a3OffEntryPos (ThreeGenerations.a3Adj15[k.val]!)).1 -
            d (a3OffEntryPos (ThreeGenerations.a3Adj15[k.val]!)).2 = 0 := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hgr_k12 k, ← zero_smul ℤ (ThreeGenerations.a3Adj15[k.val]!)]
      exact hgr_eq_smul k 0
    have h2 : (Finset.univ.filter fun r : Fin 3 =>
        ThreeGenerations.Q_v5_mat4 * ThreeGenerations.a3Adj15[(⟨12 + r.val, by omega⟩ : Fin 15).val]! -
          ThreeGenerations.a3Adj15[(⟨12 + r.val, by omega⟩ : Fin 15).val]! * ThreeGenerations.Q_v5_mat4 = 0) =
        Finset.univ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hgr_r3 r
    rw [h1, h2, hgr_card_help 0, hoff_c0, Finset.card_univ, Fintype.card_fin]
  have hgrp4 : (Finset.univ.filter fun k : Fin 15 =>
      ThreeGenerations.Q_v5_mat4 * ThreeGenerations.a3Adj15[k.val]! -
        ThreeGenerations.a3Adj15[k.val]! * ThreeGenerations.Q_v5_mat4 =
        (4 : ℤ) • ThreeGenerations.a3Adj15[k.val]!).card = 3 := by
    rw [split15_card]
    have h1 : (Finset.univ.filter fun k : Fin 12 =>
        ThreeGenerations.Q_v5_mat4 * ThreeGenerations.a3Adj15[k.val]! -
          ThreeGenerations.a3Adj15[k.val]! * ThreeGenerations.Q_v5_mat4 =
          (4 : ℤ) • ThreeGenerations.a3Adj15[k.val]!) =
        Finset.univ.filter fun k : Fin 12 =>
          d (a3OffEntryPos (ThreeGenerations.a3Adj15[k.val]!)).1 -
            d (a3OffEntryPos (ThreeGenerations.a3Adj15[k.val]!)).2 = 4 := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hgr_k12 k]; exact hgr_eq_smul k 4
    have h2 : (Finset.univ.filter fun r : Fin 3 =>
        ThreeGenerations.Q_v5_mat4 * ThreeGenerations.a3Adj15[(⟨12 + r.val, by omega⟩ : Fin 15).val]! -
          ThreeGenerations.a3Adj15[(⟨12 + r.val, by omega⟩ : Fin 15).val]! * ThreeGenerations.Q_v5_mat4 =
          (4 : ℤ) • ThreeGenerations.a3Adj15[(⟨12 + r.val, by omega⟩ : Fin 15).val]!) = ∅ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have hr0 := hgr_r3 r
      change _ = (4 : ℤ) • ThreeGenerations.a3Adj15[12 + r.val]! → False
      rw [hr0]
      intro h0
      have hi : ((4 : ℤ) • ThreeGenerations.a3Adj15[12 + r.val]!) r.castSucc r.castSucc = 0 := by
        rw [← h0]; rfl
      rw [hadj_ge12 r] at hi
      fin_cases r
      · have hi' : ((4 : ℤ) • ThreeGenerations.Q_v5_mat4) 0 0 = 0 := hi
        rw [hQv5] at hi'; exact absurd hi' (by decide)
      · have hi' : ((4 : ℤ) • ThreeGenerations.Q_fam1_mat4) 1 1 = 0 := hi
        rw [hQf1] at hi'; exact absurd hi' (by decide)
      · have hi' : ((4 : ℤ) • ThreeGenerations.Q_fam2_mat4) 2 2 = 0 := hi
        rw [hQf2] at hi'; exact absurd hi' (by decide)
    rw [h1, h2, hgr_card_help 4, hoff_c4, Finset.card_empty]
  have hgrm4 : (Finset.univ.filter fun k : Fin 15 =>
      ThreeGenerations.Q_v5_mat4 * ThreeGenerations.a3Adj15[k.val]! -
        ThreeGenerations.a3Adj15[k.val]! * ThreeGenerations.Q_v5_mat4 =
        (-4 : ℤ) • ThreeGenerations.a3Adj15[k.val]!).card = 3 := by
    rw [split15_card]
    have h1 : (Finset.univ.filter fun k : Fin 12 =>
        ThreeGenerations.Q_v5_mat4 * ThreeGenerations.a3Adj15[k.val]! -
          ThreeGenerations.a3Adj15[k.val]! * ThreeGenerations.Q_v5_mat4 =
          (-4 : ℤ) • ThreeGenerations.a3Adj15[k.val]!) =
        Finset.univ.filter fun k : Fin 12 =>
          d (a3OffEntryPos (ThreeGenerations.a3Adj15[k.val]!)).1 -
            d (a3OffEntryPos (ThreeGenerations.a3Adj15[k.val]!)).2 = -4 := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hgr_k12 k]; exact hgr_eq_smul k (-4)
    have h2 : (Finset.univ.filter fun r : Fin 3 =>
        ThreeGenerations.Q_v5_mat4 * ThreeGenerations.a3Adj15[(⟨12 + r.val, by omega⟩ : Fin 15).val]! -
          ThreeGenerations.a3Adj15[(⟨12 + r.val, by omega⟩ : Fin 15).val]! * ThreeGenerations.Q_v5_mat4 =
          (-4 : ℤ) • ThreeGenerations.a3Adj15[(⟨12 + r.val, by omega⟩ : Fin 15).val]!) = ∅ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have hr0 := hgr_r3 r
      change _ = (-4 : ℤ) • ThreeGenerations.a3Adj15[12 + r.val]! → False
      rw [hr0]
      intro h0
      have hi : ((-4 : ℤ) • ThreeGenerations.a3Adj15[12 + r.val]!) r.castSucc r.castSucc = 0 := by
        rw [← h0]; rfl
      rw [hadj_ge12 r] at hi
      fin_cases r
      · have hi' : ((-4 : ℤ) • ThreeGenerations.Q_v5_mat4) 0 0 = 0 := hi
        rw [hQv5] at hi'; exact absurd hi' (by decide)
      · have hi' : ((-4 : ℤ) • ThreeGenerations.Q_fam1_mat4) 1 1 = 0 := hi
        rw [hQf1] at hi'; exact absurd hi' (by decide)
      · have hi' : ((-4 : ℤ) • ThreeGenerations.Q_fam2_mat4) 2 2 = 0 := hi
        rw [hQf2] at hi'; exact absurd hi' (by decide)
    rw [h1, h2, hgr_card_help (-4), hoff_cm4, Finset.card_empty]
  exact ⟨⟨hlen12, hlen15, htr_Z, fun r => ⟨hadj_ge12 r, hcartan_diag r⟩, hk12_full, hroot_nz⟩,
    ⟨hQv5, hC_comm, hgr_cases, hgr0, hgrp4, hgrm4⟩⟩

/-- **Target 11 (`CRY-458`):** Proves complete `sl_4(R)` span (`exists unique c` for every
traceless `4 x 4` real matrix plus linear independence), full Lie bracket closure on both
`ThreeGenerations.a3Adj15` and `sl_4(R)`, mutual Cartan commutativity, and the exact
`15 = 9_0 + 3_{+4} + 3bar_{-4}` eigenspace grading (`card 9` at `0`, `card 3` at `+4`, `card 3`
at `-4`) under `ThreeGenerations.Q_v5_mat4 = diag(1, 1, 1, -3)`. -/
theorem A3Fam_SL4_Completeness_LieClosure_And_SU3FamU1_Grading :
    (E10126AndE11E12GravityLine.a3Roots12.length = 12 ∧
     ThreeGenerations.a3Adj15.length = 15 ∧
     (∀ k : Fin 15, (ThreeGenerations.a3Adj15[k.val]!).trace = 0) ∧
     (∀ c : Fin 15 → ℝ,
       Matrix.trace (∑ k : Fin 15, c k • (ThreeGenerations.a3Adj15[k.val]!).map (Int.cast : ℤ → ℝ)) = 0)) ∧
    ((∀ A : Matrix (Fin 4) (Fin 4) ℝ, Matrix.trace A = 0 →
        ∃! c : Fin 15 → ℝ,
          A = ∑ k : Fin 15, c k • (ThreeGenerations.a3Adj15[k.val]!).map (Int.cast : ℤ → ℝ)) ∧
     (∀ c : Fin 15 → ℝ,
        (∑ k : Fin 15, c k • (ThreeGenerations.a3Adj15[k.val]!).map (Int.cast : ℤ → ℝ)) = 0 →
        ∀ k : Fin 15, c k = 0)) ∧
    ((∀ a b : Fin 15, ∃ c : Fin 15 → ℝ,
        (ThreeGenerations.a3Adj15[a.val]!).map (Int.cast : ℤ → ℝ) *
            (ThreeGenerations.a3Adj15[b.val]!).map (Int.cast : ℤ → ℝ) -
          (ThreeGenerations.a3Adj15[b.val]!).map (Int.cast : ℤ → ℝ) *
            (ThreeGenerations.a3Adj15[a.val]!).map (Int.cast : ℤ → ℝ) =
          ∑ k : Fin 15, c k • (ThreeGenerations.a3Adj15[k.val]!).map (Int.cast : ℤ → ℝ)) ∧
     (∀ A B : Matrix (Fin 4) (Fin 4) ℝ, Matrix.trace A = 0 → Matrix.trace B = 0 →
        ∃ c : Fin 15 → ℝ,
          A * B - B * A =
            ∑ k : Fin 15, c k • (ThreeGenerations.a3Adj15[k.val]!).map (Int.cast : ℤ → ℝ))) ∧
    (ThreeGenerations.Q_v5_mat4 = Matrix.diagonal ![1, 1, 1, -3] ∧
     (∀ r₁ r₂ : Fin 3,
       ThreeGenerations.a3Cartan3[r₁.val]! * ThreeGenerations.a3Cartan3[r₂.val]! =
         ThreeGenerations.a3Cartan3[r₂.val]! * ThreeGenerations.a3Cartan3[r₁.val]!) ∧
     (∀ k : Fin 15,
       let X := ThreeGenerations.a3Adj15[k.val]!
       let C := ThreeGenerations.Q_v5_mat4 * X - X * ThreeGenerations.Q_v5_mat4
       C = 0 ∨ C = (4 : ℤ) • X ∨ C = (-4 : ℤ) • X) ∧
     (Finset.univ.filter fun k : Fin 15 =>
       ThreeGenerations.Q_v5_mat4 * ThreeGenerations.a3Adj15[k.val]! -
         ThreeGenerations.a3Adj15[k.val]! * ThreeGenerations.Q_v5_mat4 = 0).card = 9 ∧
     (Finset.univ.filter fun k : Fin 15 =>
       ThreeGenerations.Q_v5_mat4 * ThreeGenerations.a3Adj15[k.val]! -
         ThreeGenerations.a3Adj15[k.val]! * ThreeGenerations.Q_v5_mat4 =
         (4 : ℤ) • ThreeGenerations.a3Adj15[k.val]!).card = 3 ∧
     (Finset.univ.filter fun k : Fin 15 =>
       ThreeGenerations.Q_v5_mat4 * ThreeGenerations.a3Adj15[k.val]! -
         ThreeGenerations.a3Adj15[k.val]! * ThreeGenerations.Q_v5_mat4 =
         (-4 : ℤ) • ThreeGenerations.a3Adj15[k.val]!).card = 3) := by
  rcases a3Adj15_basis_and_grading_checks.1 with
    ⟨hlen12, hlen15, htr_Z, hcartan, hpos, hroot_nz⟩
  rcases a3Adj15_basis_and_grading_checks.2 with
    ⟨hQv5, hC_comm, hgr_cases, hgr0, hgrp4, hgrm4⟩
  let adjMatR : Fin 15 → Matrix (Fin 4) (Fin 4) ℝ := fun k =>
    (ThreeGenerations.a3Adj15[k.val]!).map (Int.cast : ℤ → ℝ)
  have htr_R : ∀ k : Fin 15, Matrix.trace (adjMatR k) = 0 := by
    intro k
    have hc : Matrix.trace (adjMatR k) = ((ThreeGenerations.a3Adj15[k.val]!).trace : ℝ) := by
      simp only [adjMatR, Matrix.trace, Matrix.diag, Matrix.map_apply, Int.cast_sum]
    rw [hc, htr_Z k, Int.cast_zero]
  have hspan_tr : ∀ c : Fin 15 → ℝ, Matrix.trace (∑ k : Fin 15, c k • adjMatR k) = 0 := by
    intro c
    rw [Matrix.trace_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.trace_smul, smul_eq_mul, htr_R k, mul_zero]
  have hsum_ge12 : ∀ g : Fin 15 → ℝ,
      (∀ k : Fin 15, k.val < 12 → g k = 0) →
      (∑ k : Fin 15, g k) = ∑ r : Fin 3, g ⟨12 + r.val, by omega⟩ := by
    intro g hg
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 15 => k.val < 12)]
    have h0 : (∑ k ∈ Finset.univ.filter (fun k : Fin 15 => k.val < 12), g k) = 0 :=
      Finset.sum_eq_zero fun k hk => hg k (Finset.mem_filter.mp hk).2
    rw [h0, zero_add]
    refine Finset.sum_bij (fun k hk => ⟨k.val - 12, by
        have := (Finset.mem_filter.mp hk).2; omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 := (Finset.mem_filter.mp hk₁).2
      have h2 := (Finset.mem_filter.mp hk₂).2
      ext; simp only [Fin.mk.injEq] at heq; omega
    · intro r _
      refine ⟨⟨12 + r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
      ext; simp
    · intro k hk
      have h1 := (Finset.mem_filter.mp hk).2
      congr 1; ext; dsimp; omega
  have hroot_diag_zero : ∀ k : Fin 15, k.val < 12 → ∀ i : Fin 4,
      ThreeGenerations.a3Adj15[k.val]! i i = 0 := by
    intro k hk i
    rcases hpos ⟨k.val, hk⟩ with ⟨hne, _, _, hzero, _⟩
    have hne_pair : (i, i) ≠ a3OffEntryPos (ThreeGenerations.a3Adj15[k.val]!) := by
      intro heq
      apply hne
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      exact h1.symm.trans h2
    exact hzero i i hne_pair
  have hroot_unique_off : ∀ (k : Fin 12) (k' : Fin 15),
      let p := a3OffEntryPos (ThreeGenerations.a3Adj15[k.val]!)
      k'.val ≠ k.val → ThreeGenerations.a3Adj15[k'.val]! p.1 p.2 = 0 := by
    intro k k' p hk'
    rcases hpos k with ⟨hp_ne, _, _, _, hidx_k⟩
    by_cases hk12 : k'.val < 12
    · let k'12 : Fin 12 := ⟨k'.val, hk12⟩
      rcases hpos k'12 with ⟨_, _, _, hzero', hidx_k'⟩
      by_contra hnz
      have hp_eq : p = a3OffEntryPos (ThreeGenerations.a3Adj15[k'.val]!) := by
        by_contra hne_p
        exact hnz (hzero' p.1 p.2 hne_p)
      have hk_eq : k'12 = k :=
        hidx_k'.symm.trans (by rw [← hp_eq]; exact hidx_k)
      exact hk' (congrArg Fin.val hk_eq)
    · let r : Fin 3 := ⟨k'.val - 12, by omega⟩
      have heq_idx : ThreeGenerations.a3Adj15[k'.val]! =
          ThreeGenerations.a3Adj15[12 + r.val]! := by
        congr 1; simp only [r]; omega
      rw [heq_idx]
      exact (hcartan r).2 p.1 p.2 hp_ne
  let M3R : Matrix (Fin 3) (Fin 3) ℝ := a3Cartan3x3.map (Int.cast : ℤ → ℝ)
  have hM3R_det : M3R.det = (a3Cartan3x3.det : ℝ) := by
    change ((Int.castRingHom ℝ).mapMatrix a3Cartan3x3).det = _
    exact (RingHom.map_det (Int.castRingHom ℝ) a3Cartan3x3).symm
  have hM3R_det_ne : M3R.det ≠ 0 := by
    rw [hM3R_det]
    exact Int.cast_ne_zero.mpr a3Cartan3x3_det_ne_zero
  have hu : IsUnit M3R.det := IsUnit.mk0 M3R.det hM3R_det_ne
  have hbasis : ∀ A : Matrix (Fin 4) (Fin 4) ℝ, Matrix.trace A = 0 →
      ∃! c : Fin 15 → ℝ, A = ∑ k : Fin 15, c k • adjMatR k := by
    intro A hAtr
    let dTop : Fin 3 → ℝ := fun i => A ⟨i.val, by omega⟩ ⟨i.val, by omega⟩
    let vDiag : Fin 3 → ℝ := M3R⁻¹ *ᵥ dTop
    let c0 : Fin 15 → ℝ := fun k =>
      if hk : k.val < 12 then
        let X := ThreeGenerations.a3Adj15[k.val]!
        let p := a3OffEntryPos X
        A p.1 p.2 * (X p.1 p.2 : ℝ)
      else
        vDiag ⟨k.val - 12, by omega⟩
    have hc_entry_eq : ∀ c : Fin 15 → ℝ,
        A = ∑ k : Fin 15, c k • adjMatR k → c = c0 := by
      intro c hAeq
      funext k
      by_cases hk : k.val < 12
      · let k12 : Fin 12 := ⟨k.val, hk⟩
        let X := ThreeGenerations.a3Adj15[k.val]!
        let p := a3OffEntryPos X
        rcases hpos k12 with ⟨_, _, hsq1, _, _⟩
        have hAp := congrFun (congrFun hAeq p.1) p.2
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hAp
        have hsum_single : (∑ k' : Fin 15, c k' * adjMatR k' p.1 p.2) = c k * (X p.1 p.2 : ℝ) := by
          rw [Finset.sum_eq_single k]
          · rfl
          · intro k' _ hk'
            have hz := hroot_unique_off k12 k' (fun h => hk' (Fin.ext h))
            dsimp only [p, k12] at hz ⊢
            simp only [adjMatR, Matrix.map_apply]
            rw [hz]
            simp
          · intro hk_mem; exact False.elim (hk_mem (Finset.mem_univ k))
        rw [hsum_single] at hAp
        have hx2 : (X p.1 p.2 : ℝ) * (X p.1 p.2 : ℝ) = 1 := by
          have : ((X p.1 p.2 ^ 2 : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := congrArg Int.cast hsq1
          push_cast at this
          linear_combination this
        dsimp only [c0]
        simp only [hk, ↓reduceDIte]
        calc c k = (c k * (X p.1 p.2 : ℝ)) * (X p.1 p.2 : ℝ) := by
              rw [mul_assoc, hx2, mul_one]
          _ = A p.1 p.2 * (X p.1 p.2 : ℝ) := by rw [← hAp]
      · have hdiag : ∀ i : Fin 3, (M3R *ᵥ fun r : Fin 3 => c ⟨12 + r.val, by omega⟩) i = dTop i := by
          intro i
          let i4 : Fin 4 := ⟨i.val, by omega⟩
          have hAi := congrFun (congrFun hAeq i4) i4
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hAi
          rw [hsum_ge12 _ (fun k' hk' => by
            simp only [adjMatR, Matrix.map_apply, hroot_diag_zero k' hk' i4, Int.cast_zero, mul_zero])] at hAi
          calc (M3R *ᵥ fun r : Fin 3 => c ⟨12 + r.val, by omega⟩) i
              = ∑ r : Fin 3, M3R i r * c ⟨12 + r.val, by omega⟩ := rfl
            _ = ∑ r : Fin 3, c ⟨12 + r.val, by omega⟩ * adjMatR ⟨12 + r.val, by omega⟩ i4 i4 := by
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [mul_comm]
                congr 1
                dsimp only [M3R, a3Cartan3x3, adjMatR, i4]
                simp only [Matrix.map_apply, Matrix.of_apply]
                rw [(hcartan r).1]
            _ = A i4 i4 := hAi.symm
        have hv_eq : (fun r : Fin 3 => c ⟨12 + r.val, by omega⟩) = vDiag := by
          rw [← Matrix.one_mulVec (fun r : Fin 3 => c ⟨12 + r.val, by omega⟩),
            ← Matrix.nonsing_inv_mul M3R hu, ← Matrix.mulVec_mulVec]
          congr 1
          exact funext hdiag
        let r : Fin 3 := ⟨k.val - 12, by omega⟩
        have hr_eq : (⟨12 + r.val, by omega⟩ : Fin 15) = k := by ext; simp only [r]; omega
        dsimp only [c0]
        simp only [hk, ↓reduceDIte]
        calc c k = (fun r' : Fin 3 => c ⟨12 + r'.val, by omega⟩) r := by
              congr 1; exact hr_eq.symm
          _ = vDiag r := congrFun hv_eq r
    refine ⟨c0, ?_, hc_entry_eq⟩
    let S : Matrix (Fin 4) (Fin 4) ℝ := ∑ k : Fin 15, c0 k • adjMatR k
    have hS_off : ∀ i j : Fin 4, i ≠ j → A i j = S i j := by
      intro i j hij
      let k0 := a3RootIdxAt i j
      let k0' : Fin 15 := ⟨k0.val, by omega⟩
      have hnz0 := hroot_nz i j hij
      rcases hpos k0 with ⟨_, _, hsq0, hzero0, _⟩
      have hp0 : a3OffEntryPos (ThreeGenerations.a3Adj15[k0.val]!) = (i, j) := by
        by_contra hne_p
        exact hnz0 (hzero0 i j (Ne.symm hne_p))
      have hx2 : (ThreeGenerations.a3Adj15[k0.val]! i j : ℝ) *
          (ThreeGenerations.a3Adj15[k0.val]! i j : ℝ) = 1 := by
        have h1 : (ThreeGenerations.a3Adj15[k0.val]! (a3OffEntryPos (ThreeGenerations.a3Adj15[k0.val]!)).1
            (a3OffEntryPos (ThreeGenerations.a3Adj15[k0.val]!)).2) ^ 2 = 1 := hsq0
        rw [hp0] at h1
        have h2 : ((ThreeGenerations.a3Adj15[k0.val]! i j ^ 2 : ℤ) : ℝ) = ((1 : ℤ) : ℝ) :=
          congrArg Int.cast h1
        push_cast at h2
        linear_combination h2
      have hsum_s : S i j = c0 k0' * (ThreeGenerations.a3Adj15[k0.val]! i j : ℝ) := by
        simp only [S, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single k0']
        · rfl
        · intro k' _ hk'
          have hk'_val : k'.val ≠ k0.val := fun h => hk' (Fin.ext h)
          have h0 := hroot_unique_off k0 k' hk'_val
          rw [hp0] at h0
          simp only [adjMatR, Matrix.map_apply, h0, Int.cast_zero, mul_zero]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ k0'))
      have hc0_k0 : c0 k0' = A i j * (ThreeGenerations.a3Adj15[k0.val]! i j : ℝ) := by
        dsimp only [c0, k0']
        simp only [k0.isLt, ↓reduceDIte, hp0]
      rw [hsum_s, hc0_k0, mul_assoc, hx2, mul_one]
    have hS_diag3 : ∀ i : Fin 3, A ⟨i.val, by omega⟩ ⟨i.val, by omega⟩ =
        S ⟨i.val, by omega⟩ ⟨i.val, by omega⟩ := by
      intro i
      let i4 : Fin 4 := ⟨i.val, by omega⟩
      have hM3_v : (M3R *ᵥ vDiag) i = dTop i := by
        dsimp only [vDiag]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M3R hu, Matrix.one_mulVec]
      calc A i4 i4 = (M3R *ᵥ vDiag) i := hM3_v.symm
        _ = ∑ r : Fin 3, M3R i r * vDiag r := rfl
        _ = ∑ r : Fin 3, c0 ⟨12 + r.val, by omega⟩ * adjMatR ⟨12 + r.val, by omega⟩ i4 i4 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [mul_comm]
            have hnot12 : ¬ (12 + r.val < 12) := by omega
            have hc0_r : c0 ⟨12 + r.val, by omega⟩ = vDiag r := by
              dsimp only [c0]
              simp only [hnot12, ↓reduceDIte]
              congr 1; ext; simp
            rw [hc0_r]
            congr 1
            dsimp only [M3R, a3Cartan3x3, adjMatR, i4]
            simp only [Matrix.map_apply, Matrix.of_apply]
            rw [(hcartan r).1]
        _ = S i4 i4 := by
            simp only [S, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
            exact (hsum_ge12 (fun k => c0 k * adjMatR k i4 i4) (fun k' hk' => by
              simp only [adjMatR, Matrix.map_apply, hroot_diag_zero k' hk' i4,
                Int.cast_zero, mul_zero])).symm
    have hStr : Matrix.trace S = 0 := hspan_tr c0
    have hS0 : A 0 0 = S 0 0 := hS_diag3 0
    have hS1 : A 1 1 = S 1 1 := hS_diag3 1
    have hS2 : A 2 2 = S 2 2 := hS_diag3 2
    have hS3 : A 3 3 = S 3 3 := by
      have hta : A 0 0 + A 1 1 + A 2 2 + A 3 3 = 0 := by
        have h := hAtr
        simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four] at h
        linarith
      have hts : S 0 0 + S 1 1 + S 2 2 + S 3 3 = 0 := by
        have h := hStr
        simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four] at h
        linarith
      linarith
    ext i j
    by_cases hij : i = j
    · subst hij
      fin_cases i
      · exact hS0
      · exact hS1
      · exact hS2
      · exact hS3
    · exact hS_off i j hij
  have hlin_indep : ∀ c : Fin 15 → ℝ,
      (∑ k : Fin 15, c k • adjMatR k) = 0 → ∀ k : Fin 15, c k = 0 := by
    intro c hc k
    obtain ⟨c0, _, huniq⟩ := hbasis 0 (by simp)
    have h0_eq : (0 : Matrix (Fin 4) (Fin 4) ℝ) = ∑ k' : Fin 15, (0 : ℝ) • adjMatR k' := by
      simp only [zero_smul, Finset.sum_const_zero]
    have h1 := huniq c hc.symm
    have h2 := huniq (fun _ => 0) h0_eq
    exact congrFun (h1.trans h2.symm) k
  have hlie_gen : ∀ a b : Fin 15, ∃ c : Fin 15 → ℝ,
      adjMatR a * adjMatR b - adjMatR b * adjMatR a = ∑ k : Fin 15, c k • adjMatR k := by
    intro a b
    have htr : Matrix.trace (adjMatR a * adjMatR b - adjMatR b * adjMatR a) = 0 := by
      rw [Matrix.trace_sub, Matrix.trace_mul_comm (adjMatR a) (adjMatR b), sub_self]
    obtain ⟨c, hc, _⟩ := hbasis _ htr
    exact ⟨c, hc⟩
  have hlie_sl4 : ∀ A B : Matrix (Fin 4) (Fin 4) ℝ,
      Matrix.trace A = 0 → Matrix.trace B = 0 →
      ∃ c : Fin 15 → ℝ, A * B - B * A = ∑ k : Fin 15, c k • adjMatR k := by
    intro A B _ _
    have htr : Matrix.trace (A * B - B * A) = 0 := by
      rw [Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self]
    obtain ⟨c, hc, _⟩ := hbasis _ htr
    exact ⟨c, hc⟩
  exact ⟨⟨hlen12, hlen15, htr_Z, hspan_tr⟩, ⟨hbasis, hlin_indep⟩, ⟨hlie_gen, hlie_sl4⟩,
    ⟨hQv5, hC_comm, hgr_cases, hgr0, hgrp4, hgrm4⟩⟩

/-- **Target 12 (`CRY-508`):** Derives the exact Jarlskog invariant factorization
`jarlskogTr (V * diag y_u) (diag y_d) = -6 * delU * delD * I * quartetJ V 0 1 0 1` and
`jarlskogJ (V * diag y_u) (diag y_d) = -6 * delU * delD * quartetJ V 0 1 0 1` for every `3 x 3`
unitary matrix `V` (`Vᴴ * V = 1`) and arbitrary up/down Yukawa eigenvalues (`Fin 3 → ℂ` via
`normSq` and `Fin 3 → ℝ` via squares), together with exact `quartetJ` row/column antisymmetry. -/
theorem Jarlskog_Factorization_Connecting_QuartetJ_And_JarlskogJ :
    (∀ (V : Matrix (Fin 3) (Fin 3) ℂ) (yu yd : Fin 3 → ℂ), Vᴴ * V = 1 →
      let ru : Fin 3 → ℝ := fun k => Complex.normSq (yu k)
      let rd : Fin 3 → ℝ := fun k => Complex.normSq (yd k)
      let delU : ℝ := (ru 0 - ru 1) * (ru 1 - ru 2) * (ru 2 - ru 0)
      let delD : ℝ := (rd 0 - rd 1) * (rd 1 - rd 2) * (rd 2 - rd 0)
      Z5Z6OrbifoldAndNelsonBarrCP.jarlskogTr (V * Matrix.diagonal yu) (Matrix.diagonal yd) =
        -6 * ((delU * delD : ℝ) : ℂ) * Complex.I *
          (DarkEnergyHiggsGenerationsAndQuantumDarwinism.quartetJ V 0 1 0 1 : ℂ) ∧
      Z5Z6OrbifoldAndNelsonBarrCP.jarlskogJ (V * Matrix.diagonal yu) (Matrix.diagonal yd) =
        -6 * delU * delD * DarkEnergyHiggsGenerationsAndQuantumDarwinism.quartetJ V 0 1 0 1) ∧
    (∀ (V : Matrix (Fin 3) (Fin 3) ℂ) (yu yd : Fin 3 → ℝ), Vᴴ * V = 1 →
      let delU : ℝ := (yu 0 ^ 2 - yu 1 ^ 2) * (yu 1 ^ 2 - yu 2 ^ 2) * (yu 2 ^ 2 - yu 0 ^ 2)
      let delD : ℝ := (yd 0 ^ 2 - yd 1 ^ 2) * (yd 1 ^ 2 - yd 2 ^ 2) * (yd 2 ^ 2 - yd 0 ^ 2)
      let yuC : Fin 3 → ℂ := fun k => (yu k : ℂ)
      let ydC : Fin 3 → ℂ := fun k => (yd k : ℂ)
      Z5Z6OrbifoldAndNelsonBarrCP.jarlskogTr (V * Matrix.diagonal yuC) (Matrix.diagonal ydC) =
        -6 * ((delU * delD : ℝ) : ℂ) * Complex.I *
          (DarkEnergyHiggsGenerationsAndQuantumDarwinism.quartetJ V 0 1 0 1 : ℂ) ∧
      Z5Z6OrbifoldAndNelsonBarrCP.jarlskogJ (V * Matrix.diagonal yuC) (Matrix.diagonal ydC) =
        -6 * delU * delD * DarkEnergyHiggsGenerationsAndQuantumDarwinism.quartetJ V 0 1 0 1) ∧
    (∀ (V : Matrix (Fin 3) (Fin 3) ℂ) (i j a b : Fin 3),
      DarkEnergyHiggsGenerationsAndQuantumDarwinism.quartetJ V j i a b =
        -DarkEnergyHiggsGenerationsAndQuantumDarwinism.quartetJ V i j a b ∧
      DarkEnergyHiggsGenerationsAndQuantumDarwinism.quartetJ V i j b a =
        -DarkEnergyHiggsGenerationsAndQuantumDarwinism.quartetJ V i j a b) := by
  have hcpx : ∀ (V : Matrix (Fin 3) (Fin 3) ℂ) (yu yd : Fin 3 → ℂ), Vᴴ * V = 1 →
      let ru : Fin 3 → ℝ := fun k => Complex.normSq (yu k)
      let rd : Fin 3 → ℝ := fun k => Complex.normSq (yd k)
      let delU : ℝ := (ru 0 - ru 1) * (ru 1 - ru 2) * (ru 2 - ru 0)
      let delD : ℝ := (rd 0 - rd 1) * (rd 1 - rd 2) * (rd 2 - rd 0)
      Z5Z6OrbifoldAndNelsonBarrCP.jarlskogTr (V * Matrix.diagonal yu) (Matrix.diagonal yd) =
        -6 * ((delU * delD : ℝ) : ℂ) * Complex.I *
          (DarkEnergyHiggsGenerationsAndQuantumDarwinism.quartetJ V 0 1 0 1 : ℂ) ∧
      Z5Z6OrbifoldAndNelsonBarrCP.jarlskogJ (V * Matrix.diagonal yu) (Matrix.diagonal yd) =
        -6 * delU * delD * DarkEnergyHiggsGenerationsAndQuantumDarwinism.quartetJ V 0 1 0 1 := by
    intro V yu yd hV ru rd delU delD
    have hVVh : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
    have hdiag_sq : ∀ y : Fin 3 → ℂ,
        Matrix.diagonal y * (Matrix.diagonal y)ᴴ =
          Matrix.diagonal fun k => ((Complex.normSq (y k) : ℝ) : ℂ) := by
      intro y
      have hconj : (Matrix.diagonal y)ᴴ = Matrix.diagonal fun k => star (y k) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [Matrix.conjTranspose_apply]
        · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
      rw [hconj, Matrix.diagonal_mul_diagonal]
      congr 1; funext k
      rw [Complex.star_def, Complex.mul_conj]
    have hV_diag_Vh : ∀ (d : Fin 3 → ℂ) (i j : Fin 3),
        (V * Matrix.diagonal d * Vᴴ) i j = ∑ k : Fin 3, d k * (V i k * star (V j k)) := by
      intro d i j
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k (fun l _ hl => by simp [hl])
        (fun hk => False.elim (hk (Finset.mem_univ k)))]
      simp only [↓reduceIte]
      ring
    let A : Matrix (Fin 3) (Fin 3) ℂ := V * Matrix.diagonal yu
    let B : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal yd
    let Hu : Matrix (Fin 3) (Fin 3) ℂ := A * Aᴴ
    let Hd : Matrix (Fin 3) (Fin 3) ℂ := B * Bᴴ
    let C : Matrix (Fin 3) (Fin 3) ℂ := Z5Z6OrbifoldAndNelsonBarrCP.jarlskogComm A B
    have hHu_eq : Hu = V * Matrix.diagonal (fun k => (ru k : ℂ)) * Vᴴ := by
      dsimp only [Hu, A, ru]
      rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc V (Matrix.diagonal yu),
        hdiag_sq yu]
    have hHd_eq : Hd = Matrix.diagonal (fun k => (rd k : ℂ)) := hdiag_sq yd
    have hHu_entry : ∀ i j : Fin 3, Hu i j = ∑ k : Fin 3, (ru k : ℂ) * (V i k * star (V j k)) := by
      intro i j; rw [hHu_eq, hV_diag_Vh]
    have hHu_herm : ∀ i j : Fin 3, Hu j i = star (Hu i j) := by
      intro i j
      rw [hHu_entry j i, hHu_entry i j, star_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [star_mul, star_star]
      simp only [Complex.star_def, Complex.conj_ofReal]
      ring
    have hC_entry : ∀ i j : Fin 3, C i j = Hu i j * ((rd j : ℂ) - (rd i : ℂ)) := by
      intro i j
      dsimp only [C, Z5Z6OrbifoldAndNelsonBarrCP.jarlskogComm]
      rw [show A * Aᴴ = Hu from rfl, show B * Bᴴ = Hd from rfl, hHd_eq]
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk])
        (fun hj => False.elim (hj (Finset.mem_univ j)))]
      rw [Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk])
        (fun hi => False.elim (hi (Finset.mem_univ i)))]
      simp only [↓reduceIte]
      ring
    let z : ℂ := Hu 0 1 * Hu 1 2 * Hu 2 0
    have hC_det : C.det = -2 * ((delD : ℝ) : ℂ) * Complex.I * (z.im : ℂ) := by
      have h10 : Hu 1 0 = star (Hu 0 1) := hHu_herm 0 1
      have h21 : Hu 2 1 = star (Hu 1 2) := hHu_herm 1 2
      have h02 : Hu 0 2 = star (Hu 2 0) := hHu_herm 2 0
      have hstar_z : star z = Hu 0 2 * Hu 1 0 * Hu 2 1 := by
        dsimp only [z]; rw [h10, h21, h02]; simp only [star_mul]; ring
      have hz_diff : z - star z = 2 * Complex.I * (z.im : ℂ) := by
        apply Complex.ext
        · simp
        · simp; ring
      rw [Matrix.det_fin_three]
      simp only [hC_entry, sub_self, mul_zero, zero_mul]
      calc _ = -((delD : ℝ) : ℂ) * (z - star z) := by
            rw [hstar_z]
            dsimp only [z, delD]
            push_cast
            ring
        _ = -2 * ((delD : ℝ) : ℂ) * Complex.I * (z.im : ℂ) := by
            rw [hz_diff]; ring
    have hP_row : ∀ i j : Fin 3, i ≠ j →
        V i 2 * star (V j 2) = -(V i 0 * star (V j 0) + V i 1 * star (V j 1)) := by
      intro i j hij
      have hVV_ij := congrFun (congrFun hVVh i) j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hij,
        ↓reduceIte, Fin.sum_univ_three] at hVV_ij
      linear_combination hVV_ij
    let P : Fin 3 → Fin 3 → Fin 3 → ℂ := fun i j a => V i a * star (V j a)
    let d0 : ℝ := ru 0 - ru 2
    let d1 : ℝ := ru 1 - ru 2
    have hHu_two : ∀ i j : Fin 3, i ≠ j →
        Hu i j = (d0 : ℂ) * P i j 0 + (d1 : ℂ) * P i j 1 := by
      intro i j hij
      rw [hHu_entry i j, Fin.sum_univ_three]
      change (ru 0 : ℂ) * P i j 0 + (ru 1 : ℂ) * P i j 1 + (ru 2 : ℂ) * P i j 2 = _
      have hp2 : P i j 2 = -(P i j 0 + P i j 1) := hP_row i j hij
      rw [hp2]
      dsimp only [d0, d1]
      push_cast
      ring
    have hmul_conj : ∀ w : ℂ, w * star w = ((Complex.normSq w : ℝ) : ℂ) := fun w => by
      rw [Complex.star_def, Complex.mul_conj]
    have hconj_mul : ∀ w : ℂ, star w * w = ((Complex.normSq w : ℝ) : ℂ) := fun w => by
      rw [mul_comm]; exact hmul_conj w
    let n00 : ℂ := ((Complex.normSq (V 0 0) : ℝ) : ℂ)
    let n10 : ℂ := ((Complex.normSq (V 1 0) : ℝ) : ℂ)
    let n20 : ℂ := ((Complex.normSq (V 2 0) : ℝ) : ℂ)
    let n01 : ℂ := ((Complex.normSq (V 0 1) : ℝ) : ℂ)
    let n11 : ℂ := ((Complex.normSq (V 1 1) : ℝ) : ℂ)
    let n21 : ℂ := ((Complex.normSq (V 2 1) : ℝ) : ℂ)
    have hcol0 : Complex.normSq (V 0 0) + Complex.normSq (V 1 0) + Complex.normSq (V 2 0) = 1 := by
      have h00 := congrFun (congrFun hV 0) 0
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Fin.sum_univ_three, hconj_mul] at h00
      have hre := congrArg Complex.re h00
      simpa only [Complex.add_re, Complex.ofReal_re, Complex.one_re] using hre
    have hcol1 : Complex.normSq (V 0 1) + Complex.normSq (V 1 1) + Complex.normSq (V 2 1) = 1 := by
      have h11 := congrFun (congrFun hV 1) 1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Fin.sum_univ_three, hconj_mul] at h11
      have hre := congrArg Complex.re h11
      simpa only [Complex.add_re, Complex.ofReal_re, Complex.one_re] using hre
    have hcol01 : V 2 1 * star (V 2 0) = -(V 0 1 * star (V 0 0)) - V 1 1 * star (V 1 0) := by
      have h01 := congrFun (congrFun hV 0) 1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        Fin.sum_univ_three] at h01
      simp only [show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte] at h01
      linear_combination h01
    have hcol10 : V 2 0 * star (V 2 1) = -(V 0 0 * star (V 0 1)) - V 1 0 * star (V 1 1) := by
      have h10 := congrFun (congrFun hV 1) 0
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        Fin.sum_univ_three] at h10
      simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte] at h10
      linear_combination h10
    let Z : ℂ := V 0 0 * V 1 1 * star (V 0 1) * star (V 1 0)
    have hZ_im : Z.im = DarkEnergyHiggsGenerationsAndQuantumDarwinism.quartetJ V 0 1 0 1 := rfl
    let S000 := P 0 1 0 * P 1 2 0 * P 2 0 0
    let S111 := P 0 1 1 * P 1 2 1 * P 2 0 1
    let S001 := P 0 1 0 * P 1 2 0 * P 2 0 1 + P 0 1 0 * P 1 2 1 * P 2 0 0 +
      P 0 1 1 * P 1 2 0 * P 2 0 0
    let S110 := P 0 1 0 * P 1 2 1 * P 2 0 1 + P 0 1 1 * P 1 2 0 * P 2 0 1 +
      P 0 1 1 * P 1 2 1 * P 2 0 0
    have hS000_im : S000.im = 0 := by
      have hre : S000 = n00 * n10 * n20 := by
        calc P 0 1 0 * P 1 2 0 * P 2 0 0
            = (V 0 0 * star (V 0 0)) * (V 1 0 * star (V 1 0)) * (V 2 0 * star (V 2 0)) := by
              dsimp only [P]; ring
          _ = n00 * n10 * n20 := by simp only [hmul_conj]; rfl
      rw [hre]
      have hreal : n00 * n10 * n20 =
          ((Complex.normSq (V 0 0) * Complex.normSq (V 1 0) * Complex.normSq (V 2 0) : ℝ) : ℂ) := by
        dsimp only [n00, n10, n20]; push_cast; rfl
      rw [hreal, Complex.ofReal_im]
    have hS111_im : S111.im = 0 := by
      have hre : S111 = n01 * n11 * n21 := by
        calc P 0 1 1 * P 1 2 1 * P 2 0 1
            = (V 0 1 * star (V 0 1)) * (V 1 1 * star (V 1 1)) * (V 2 1 * star (V 2 1)) := by
              dsimp only [P]; ring
          _ = n01 * n11 * n21 := by simp only [hmul_conj]; rfl
      rw [hre]
      have hreal : n01 * n11 * n21 =
          ((Complex.normSq (V 0 1) * Complex.normSq (V 1 1) * Complex.normSq (V 2 1) : ℝ) : ℂ) := by
        dsimp only [n01, n11, n21]; push_cast; rfl
      rw [hreal, Complex.ofReal_im]
    have hS001_im : S001.im = -Z.im := by
      have ht1 : P 0 1 0 * P 1 2 0 * P 2 0 1 = -n10 * n00 * n01 - n10 * Z := by
        calc P 0 1 0 * P 1 2 0 * P 2 0 1
            = (star (V 1 0) * V 1 0) * (V 0 0 * star (V 0 1)) * (V 2 1 * star (V 2 0)) := by
              dsimp only [P]; ring
          _ = n10 * (V 0 0 * star (V 0 1)) * (-(V 0 1 * star (V 0 0)) - V 1 1 * star (V 1 0)) := by
              rw [hconj_mul, hcol01]
          _ = -((V 1 0 * star (V 1 0)) * (V 0 0 * star (V 0 0)) * (V 0 1 * star (V 0 1))) -
                n10 * Z := by
              dsimp only [Z, n10]; rw [hmul_conj]; ring
          _ = -n10 * n00 * n01 - n10 * Z := by
              simp only [hmul_conj]; dsimp only [n00, n01, n10]; ring
      have ht2 : P 0 1 0 * P 1 2 1 * P 2 0 0 = -n00 * n10 * n11 - n00 * Z := by
        calc P 0 1 0 * P 1 2 1 * P 2 0 0
            = (V 0 0 * star (V 0 0)) * (star (V 1 0) * V 1 1) * (V 2 0 * star (V 2 1)) := by
              dsimp only [P]; ring
          _ = n00 * (star (V 1 0) * V 1 1) * (-(V 0 0 * star (V 0 1)) - V 1 0 * star (V 1 1)) := by
              rw [hmul_conj, hcol10]
          _ = -n00 * (V 1 0 * star (V 1 0)) * (V 1 1 * star (V 1 1)) - n00 * Z := by
              dsimp only [Z]; ring
          _ = -n00 * n10 * n11 - n00 * Z := by
              simp only [hmul_conj]; rfl
      have ht3 : P 0 1 1 * P 1 2 0 * P 2 0 0 = n20 * star Z := by
        calc P 0 1 1 * P 1 2 0 * P 2 0 0
            = (star (V 2 0) * V 2 0) * (V 0 1 * V 1 0 * star (V 0 0) * star (V 1 1)) := by
              dsimp only [P]; ring
          _ = n20 * star Z := by
              rw [hconj_mul]; dsimp only [Z, n20]; simp only [star_mul, star_star]; ring
      have hcomb : S001 =
          ((-(Complex.normSq (V 1 0) * Complex.normSq (V 0 0) * Complex.normSq (V 0 1) +
            Complex.normSq (V 0 0) * Complex.normSq (V 1 0) * Complex.normSq (V 1 1)) : ℝ) : ℂ) -
            ((Complex.normSq (V 1 0) + Complex.normSq (V 0 0) : ℝ) : ℂ) * Z +
            n20 * star Z := by
        change P 0 1 0 * P 1 2 0 * P 2 0 1 + P 0 1 0 * P 1 2 1 * P 2 0 0 +
          P 0 1 1 * P 1 2 0 * P 2 0 0 = _
        rw [ht1, ht2, ht3]
        dsimp only [n00, n10, n01, n11]
        push_cast
        ring
      rw [hcomb]
      simp [n20]
      calc _ = -(Complex.normSq (V 0 0) + Complex.normSq (V 1 0) + Complex.normSq (V 2 0)) *
            Z.im := by ring
        _ = -1 * Z.im := by rw [hcol0]
        _ = -Z.im := by ring
    have hS110_im : S110.im = Z.im := by
      have ht1 : P 0 1 0 * P 1 2 1 * P 2 0 1 = n21 * Z := by
        calc P 0 1 0 * P 1 2 1 * P 2 0 1
            = (star (V 2 1) * V 2 1) * (V 0 0 * V 1 1 * star (V 0 1) * star (V 1 0)) := by
              dsimp only [P]; ring
          _ = n21 * Z := by rw [hconj_mul]
      have ht2 : P 0 1 1 * P 1 2 0 * P 2 0 1 = -n01 * n11 * n10 - n01 * star Z := by
        calc P 0 1 1 * P 1 2 0 * P 2 0 1
            = (V 0 1 * star (V 0 1)) * (star (V 1 1) * V 1 0) * (V 2 1 * star (V 2 0)) := by
              dsimp only [P]; ring
          _ = n01 * (star (V 1 1) * V 1 0) * (-(V 0 1 * star (V 0 0)) - V 1 1 * star (V 1 0)) := by
              rw [hmul_conj, hcol01]
          _ = -n01 * (V 1 1 * star (V 1 1)) * (V 1 0 * star (V 1 0)) - n01 * star Z := by
              dsimp only [Z]; simp only [star_mul, star_star]; ring
          _ = -n01 * n11 * n10 - n01 * star Z := by
              simp only [hmul_conj]; rfl
      have ht3 : P 0 1 1 * P 1 2 1 * P 2 0 0 = -n11 * n01 * n00 - n11 * star Z := by
        calc P 0 1 1 * P 1 2 1 * P 2 0 0
            = (star (V 1 1) * V 1 1) * (V 0 1 * star (V 0 0)) * (V 2 0 * star (V 2 1)) := by
              dsimp only [P]; ring
          _ = n11 * (V 0 1 * star (V 0 0)) * (-(V 0 0 * star (V 0 1)) - V 1 0 * star (V 1 1)) := by
              rw [hconj_mul, hcol10]
          _ = -n11 * (V 0 1 * star (V 0 1)) * (V 0 0 * star (V 0 0)) - n11 * star Z := by
              dsimp only [Z]; simp only [star_mul, star_star]; ring
          _ = -n11 * n01 * n00 - n11 * star Z := by
              simp only [hmul_conj]; rfl
      have hcomb : S110 =
          ((-(Complex.normSq (V 0 1) * Complex.normSq (V 1 1) * Complex.normSq (V 1 0) +
            Complex.normSq (V 1 1) * Complex.normSq (V 0 1) * Complex.normSq (V 0 0)) : ℝ) : ℂ) -
            ((Complex.normSq (V 0 1) + Complex.normSq (V 1 1) : ℝ) : ℂ) * star Z +
            n21 * Z := by
        change P 0 1 0 * P 1 2 1 * P 2 0 1 + P 0 1 1 * P 1 2 0 * P 2 0 1 +
          P 0 1 1 * P 1 2 1 * P 2 0 0 = _
        rw [ht1, ht2, ht3]
        dsimp only [n01, n11, n10, n00]
        push_cast
        ring
      rw [hcomb]
      simp [n21]
      calc _ = (Complex.normSq (V 0 1) + Complex.normSq (V 1 1) + Complex.normSq (V 2 1)) *
            Z.im := by ring
        _ = 1 * Z.im := by rw [hcol1]
        _ = Z.im := by ring
    have hz_im : z.im = delU * DarkEnergyHiggsGenerationsAndQuantumDarwinism.quartetJ V 0 1 0 1 := by
      have hz_exp : z = ((d0 ^ 3 : ℝ) : ℂ) * S000 + ((d0 ^ 2 * d1 : ℝ) : ℂ) * S001 +
          ((d0 * d1 ^ 2 : ℝ) : ℂ) * S110 + ((d1 ^ 3 : ℝ) : ℂ) * S111 := by
        dsimp only [z]
        rw [hHu_two 0 1 (by decide), hHu_two 1 2 (by decide), hHu_two 2 0 (by decide)]
        dsimp only [S000, S001, S110, S111]
        push_cast
        ring
      rw [hz_exp]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, hS000_im, hS111_im, hS001_im, hS110_im, hZ_im]
      dsimp only [d0, d1, delU]
      ring
    have htr_J := (Jarlskog_Det_Trace_And_U3_Invariance.2.1 A B).1
    have hTr : Z5Z6OrbifoldAndNelsonBarrCP.jarlskogTr A B =
        -6 * ((delU * delD : ℝ) : ℂ) * Complex.I *
          (DarkEnergyHiggsGenerationsAndQuantumDarwinism.quartetJ V 0 1 0 1 : ℂ) := by
      rw [htr_J, show Z5Z6OrbifoldAndNelsonBarrCP.jarlskogComm A B = C from rfl, hC_det, hz_im]
      push_cast
      ring
    refine ⟨hTr, ?_⟩
    rw [Z5Z6OrbifoldAndNelsonBarrCP.jarlskogJ, hTr]
    rw [show (-6 : ℂ) * ((delU * delD : ℝ) : ℂ) * Complex.I *
          (DarkEnergyHiggsGenerationsAndQuantumDarwinism.quartetJ V 0 1 0 1 : ℂ) =
        (((-6 * delU * delD * DarkEnergyHiggsGenerationsAndQuantumDarwinism.quartetJ V 0 1 0 1 : ℝ) : ℂ) *
          Complex.I) by push_cast; ring]
    simp [Complex.mul_im]
  have hreal : ∀ (V : Matrix (Fin 3) (Fin 3) ℂ) (yu yd : Fin 3 → ℝ), Vᴴ * V = 1 →
      let delU : ℝ := (yu 0 ^ 2 - yu 1 ^ 2) * (yu 1 ^ 2 - yu 2 ^ 2) * (yu 2 ^ 2 - yu 0 ^ 2)
      let delD : ℝ := (yd 0 ^ 2 - yd 1 ^ 2) * (yd 1 ^ 2 - yd 2 ^ 2) * (yd 2 ^ 2 - yd 0 ^ 2)
      let yuC : Fin 3 → ℂ := fun k => (yu k : ℂ)
      let ydC : Fin 3 → ℂ := fun k => (yd k : ℂ)
      Z5Z6OrbifoldAndNelsonBarrCP.jarlskogTr (V * Matrix.diagonal yuC) (Matrix.diagonal ydC) =
        -6 * ((delU * delD : ℝ) : ℂ) * Complex.I *
          (DarkEnergyHiggsGenerationsAndQuantumDarwinism.quartetJ V 0 1 0 1 : ℂ) ∧
      Z5Z6OrbifoldAndNelsonBarrCP.jarlskogJ (V * Matrix.diagonal yuC) (Matrix.diagonal ydC) =
        -6 * delU * delD * DarkEnergyHiggsGenerationsAndQuantumDarwinism.quartetJ V 0 1 0 1 := by
    intro V yu yd hV delU delD yuC ydC
    have hnsq : ∀ (y : Fin 3 → ℝ) (k : Fin 3), Complex.normSq (y k : ℂ) = y k ^ 2 := by
      intro y k; rw [Complex.normSq_apply]; simp [sq]
    have h1 := hcpx V yuC ydC hV
    dsimp only at h1
    simp only [yuC, ydC, hnsq] at h1
    exact h1
  have hantisym : ∀ (V : Matrix (Fin 3) (Fin 3) ℂ) (i j a b : Fin 3),
      DarkEnergyHiggsGenerationsAndQuantumDarwinism.quartetJ V j i a b =
        -DarkEnergyHiggsGenerationsAndQuantumDarwinism.quartetJ V i j a b ∧
      DarkEnergyHiggsGenerationsAndQuantumDarwinism.quartetJ V i j b a =
        -DarkEnergyHiggsGenerationsAndQuantumDarwinism.quartetJ V i j a b := by
    intro V i j a b
    constructor
    · unfold DarkEnergyHiggsGenerationsAndQuantumDarwinism.quartetJ
      rw [show V j a * V i b * star (V j b) * star (V i a) =
          star (V i a * V j b * star (V i b) * star (V j a)) by
        simp only [star_mul, star_star]; ring,
        Complex.star_def, Complex.conj_im]
    · unfold DarkEnergyHiggsGenerationsAndQuantumDarwinism.quartetJ
      rw [show V i b * V j a * star (V i a) * star (V j b) =
          star (V i a * V j b * star (V i b) * star (V j a)) by
        simp only [star_mul, star_star]; ring,
        Complex.star_def, Complex.conj_im]
  exact ⟨hcpx, hreal, hantisym⟩

/-! ## Section 4: Master Bundle (`CRY-469, 446, 498, 480, 452, 455, 463, 459, 472, 458, 508`) -/

/-- **Unified Master Theorem (Put-In Reductions Part 3):** Bundles all `13` clean-crystal
headline reductions addressing `10` put-in records (`CRY-469`, `CRY-498` [in-part], `CRY-480`,
`CRY-452`, `CRY-455`, `CRY-463`, `CRY-459`, `CRY-472`, `CRY-458`, `CRY-508`), plus `CRY-446`
(`u_rel_kin`) and Copy1 Casimir/commutation properties (shape, not a result). -/
theorem PutInReductionsPart3_DerivativesIntegralsAndAlgebra_master :
    -- 1. CRY-469: Bernoulli B_4 Appell ODE uniqueness + Fourier-zeta(4)
    ((∀ B1 B2 B3 B4 : ℝ → ℝ,
        (∀ x, HasDerivAt B1 1 x) → (∫ x in (0 : ℝ)..1, B1 x) = 0 →
        (∀ x, HasDerivAt B2 (2 * B1 x) x) → (∫ x in (0 : ℝ)..1, B2 x) = 0 →
        (∀ x, HasDerivAt B3 (3 * B2 x) x) → (∫ x in (0 : ℝ)..1, B3 x) = 0 →
        (∀ x, HasDerivAt B4 (4 * B3 x) x) → (∫ x in (0 : ℝ)..1, B4 x) = 0 →
        ∀ x : ℝ, B4 x = x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30) ∧
      (∀ x : ℚ,
        E11E12ShiftAndDynamicalOrbifoldLeptogenesis.bernoulliB4 x =
          x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30) ∧
      (∀ n : ℕ, 1 ≤ n →
        2 * ∫ x in (0 : ℝ)..1,
          (x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30) * Real.cos (2 * Real.pi * (n : ℝ) * x) =
          -3 / (Real.pi ^ 4 * (n : ℝ) ^ 4)) ∧
      HasSum
        (fun n : ℕ =>
          2 * ∫ x in (0 : ℝ)..1,
            (x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30) * Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * x))
        ((E11E12ShiftAndDynamicalOrbifoldLeptogenesis.bernoulliB4 0 : ℚ) : ℝ)) ∧
    -- 2. CRY-446: Chandrasekhar u_rel_kin arsinh antiderivative + NR/UR asymptotics
    (∀ {m_e c : ℝ}, 0 < m_e → 0 < c →
      (∀ k : ℝ,
        HasDerivAt (F_rel_kin m_e c)
          ((SpecialRelativity.E_rel m_e c ![k, 0, 0] - m_e * c ^ 2) * k ^ 2) k) ∧
      (∀ kF : ℝ, 0 ≤ kF →
        ChandrasekharLimit.u_rel_kin m_e c kF = F_rel_kin m_e c kF / Real.pi ^ 2) ∧
      Filter.Tendsto
        (fun kF : ℝ => ChandrasekharLimit.u_rel_kin m_e c kF / DegeneracyPressure.u_NR_kF 2 m_e kF)
        (𝓝[>] 0) (𝓝 1) ∧
      Filter.Tendsto
        (fun kF : ℝ => ChandrasekharLimit.u_rel_kin m_e c kF / DegeneracyPressure.u_UR_kF 2 c kF)
        Filter.atTop (𝓝 1)) ∧
    -- 3. CRY-498 (in part): FCC12 discrete curl(grad) = 0, div(curl) = 0, and gradFCC12 HasFDerivAt continuum limit
    ((∀ (f : (Fin 3 → ℝ) → ℝ) (h : ℝ) (x : Fin 3 → ℝ),
        KerrVacuumBirkhoffGaugeAndLenseThirring.curlFCC12
          (KerrVacuumBirkhoffGaugeAndLenseThirring.gradFCC12 f h) h x = 0) ∧
      (∀ (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (h : ℝ) (x : Fin 3 → ℝ),
        ∑ j : Fin 3,
          KerrVacuumBirkhoffGaugeAndLenseThirring.gradFCC12
            (fun y => KerrVacuumBirkhoffGaugeAndLenseThirring.curlFCC12 A h y j) h x j = 0) ∧
      (∀ (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (df : (Fin 3 → ℝ) →L[ℝ] ℝ),
        HasFDerivAt f df x →
        ∀ i : Fin 3,
          Filter.Tendsto
            (fun h : ℝ => KerrVacuumBirkhoffGaugeAndLenseThirring.gradFCC12 f h x i)
            (𝓝[≠] 0) (𝓝 (df (Pi.single i (1 : ℝ)))))) ∧
    -- 4. CRY-480: FCC box and cut-links exact polynomials and continuum limits
    ((∀ R : ℕ,
        (CasiniBekensteinSecondLawAndHolography.fccBox R).card =
          4 * R ^ 3 + 6 * R ^ 2 + 3 * R + (if R % 2 = 0 then 1 else 0)) ∧
      (∀ R : ℕ,
        CasiniBekensteinSecondLawAndHolography.fccBoxCutLinks R =
          48 * R ^ 2 + 36 * R + (if R % 2 = 0 then 12 else 0)) ∧
      Filter.Tendsto
        (fun R : ℕ =>
          (CasiniBekensteinSecondLawAndHolography.fccBoxCutLinks R : ℝ) /
            ((CasiniBekensteinSecondLawAndHolography.fccBox R).card : ℝ) ^ ((2 : ℝ) / 3))
        Filter.atTop (𝓝 (12 * (2 : ℝ) ^ ((2 : ℝ) / 3))) ∧
      Filter.Tendsto
        (fun R : ℕ =>
          (CasiniBekensteinSecondLawAndHolography.fccBoxCutLinks R : ℝ) / (24 * (R : ℝ) ^ 2))
        Filter.atTop (𝓝 2)) ∧
    -- 5. CRY-452: c_FCC_nn and c_FCC_site derived from c_FCC_Z3_derived
    (d_nn_FCC = Real.sqrt 2 ∧
      a_site_FCC ^ 3 = 2 ∧
      DeepPutInReductionsAndE1SpinSelection.c_FCC_Z3_derived * d_nn_FCC ^ 2 =
        HorizonThermodynamics.c_FCC_nn ∧
      DeepPutInReductionsAndE1SpinSelection.c_FCC_Z3_derived * a_site_FCC ^ 2 =
        HorizonThermodynamics.c_FCC_site) ∧
    -- 6. CRY-455: E10 electric wall Householder reflection & DeWitt orthogonality
    ((∀ v : Fin 10 → ℝ,
        let aR : Fin 10 → ℝ := fun i => (E10KasnerBilliard.alphaEl 10 i : ℝ)
        let gR : Matrix (Fin 10) (Fin 10) ℝ := (E10KasnerBilliard.dewittG 10).map (algebraMap ℚ ℝ)
        let gInvR : Matrix (Fin 10) (Fin 10) ℝ := (E10KasnerBilliard.dewittGInv 10).map (algebraMap ℚ ℝ)
        let uEl : Fin 10 → ℝ := gInvR *ᵥ aR
        gR *ᵥ uEl = aR ∧
        uEl ⬝ᵥ (gR *ᵥ uEl) = 2 ∧
        E10KasnerBilliard.electricReflectVec v =
          v - (2 * (v ⬝ᵥ (gR *ᵥ uEl)) / (uEl ⬝ᵥ (gR *ᵥ uEl))) • uEl) ∧
      (∀ v : Fin 10 → ℝ,
        (E10KasnerBilliard.threeElectricMat.map (algebraMap ℤ ℝ)) *ᵥ v =
          (3 : ℝ) • E10KasnerBilliard.electricReflectVec v) ∧
      (E10KasnerBilliard.threeElectricMat * E10KasnerBilliard.threeElectricMat = (9 : ℤ) • 1 ∧
        E10KasnerBilliard.threeElectricMat.trace = 24 ∧
        E10KasnerBilliard.threeElectricMat.det = -(3 : ℤ) ^ 10 ∧
        (E10KasnerBilliard.threeElectricMat.map (algebraMap ℤ ℚ))ᵀ * E10KasnerBilliard.dewittG 10 *
            (E10KasnerBilliard.threeElectricMat.map (algebraMap ℤ ℚ)) =
          (9 : ℚ) • E10KasnerBilliard.dewittG 10) ∧
      (∀ a b : Fin 10,
        E10KasnerBilliard.swapMatZ a b * E10KasnerBilliard.swapMatZ a b = 1 ∧
        (E10KasnerBilliard.swapMatZ a b).det = (if a = b then 1 else -1) ∧
        ((E10KasnerBilliard.swapMatZ a b).map (algebraMap ℤ ℚ))ᵀ * E10KasnerBilliard.dewittG 10 *
            ((E10KasnerBilliard.swapMatZ a b).map (algebraMap ℤ ℚ)) =
          E10KasnerBilliard.dewittG 10)) ∧
    -- 7. CRY-463 (Part A): E8 Coxeter exponents from Turn.Mt and Phi_30
    (Matrix.charpoly Turn.Mt = phi30Int ∧
      Polynomial.aeval Turn.Mt phi30Int = 0 ∧
      Turn.Mt ^ 30 = 1 ∧
      ((Finset.Ico 1 30).filter fun m => Nat.Coprime m 30).image (fun m : ℕ => (m : ℤ)) =
        E8DiscreteGleasonBornRule.coxeterExponents8 ∧
      ((phi30Int.map (algebraMap ℤ ℂ)) =
        ∏ m ∈ E8DiscreteGleasonBornRule.coxeterExponents8,
          (Polynomial.X - Polynomial.C (Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) / 30))))) ∧
      (∀ m ∈ E8DiscreteGleasonBornRule.coxeterExponents8,
        (Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) / 30))) ^ 8 +
        (Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) / 30))) ^ 7 -
        (Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) / 30))) ^ 5 -
        (Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) / 30))) ^ 4 -
        (Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) / 30))) ^ 3 +
        Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) / 30)) + 1 = 0)) ∧
    -- 8. CRY-463 (Part B): Jarlskog determinant identity & U(3)^3 invariance
    ((∀ C : Matrix (Fin 3) (Fin 3) ℂ, C.trace = 0 →
        Matrix.trace (C ^ 3) = 3 * C.det) ∧
      (∀ A B : Matrix (Fin 3) (Fin 3) ℂ,
        Z5Z6OrbifoldAndNelsonBarrCP.jarlskogTr A B =
          3 * (Z5Z6OrbifoldAndNelsonBarrCP.jarlskogComm A B).det ∧
        (Z5Z6OrbifoldAndNelsonBarrCP.jarlskogComm A B)ᴴ =
          -(Z5Z6OrbifoldAndNelsonBarrCP.jarlskogComm A B) ∧
        (Z5Z6OrbifoldAndNelsonBarrCP.jarlskogTr A B).re = 0 ∧
        Z5Z6OrbifoldAndNelsonBarrCP.jarlskogTr A B =
          Complex.I * (Z5Z6OrbifoldAndNelsonBarrCP.jarlskogJ A B : ℂ)) ∧
      (∀ (U Va Vb A B : Matrix (Fin 3) (Fin 3) ℂ),
        Uᴴ * U = 1 → U * Uᴴ = 1 →
        Vaᴴ * Va = 1 → Va * Vaᴴ = 1 →
        Vbᴴ * Vb = 1 → Vb * Vbᴴ = 1 →
        Z5Z6OrbifoldAndNelsonBarrCP.jarlskogTr (U * A * Va) (U * B * Vb) =
          Z5Z6OrbifoldAndNelsonBarrCP.jarlskogTr A B ∧
        Z5Z6OrbifoldAndNelsonBarrCP.jarlskogJ (U * A * Va) (U * B * Vb) =
          Z5Z6OrbifoldAndNelsonBarrCP.jarlskogJ A B)) ∧
    -- 9. CRY-459: E8 Chevalley Jacobi identity & Killing ad-invariance
    ((∀ {X Y Z : HiggsAndPhoton.E8AlgElem},
        HiggsAndPhoton.ValidE8Roots X →
        HiggsAndPhoton.ValidE8Roots Y →
        HiggsAndPhoton.ValidE8Roots Z →
        HiggsAndPhoton.e8KillingB (HiggsAndPhoton.e8Bracket X Y) Z =
          HiggsAndPhoton.e8KillingB X (HiggsAndPhoton.e8Bracket Y Z)) ∧
      (∀ {X Y Z : HiggsAndPhoton.E8AlgElem},
        HiggsAndPhoton.ValidE8Roots X →
        HiggsAndPhoton.ValidE8Roots Y →
        HiggsAndPhoton.ValidE8Roots Z →
        HiggsAndPhoton.E8Eq
          (HiggsAndPhoton.e8Add
            (HiggsAndPhoton.e8Bracket X (HiggsAndPhoton.e8Bracket Y Z))
            (HiggsAndPhoton.e8Add
              (HiggsAndPhoton.e8Bracket Y (HiggsAndPhoton.e8Bracket Z X))
              (HiggsAndPhoton.e8Bracket Z (HiggsAndPhoton.e8Bracket X Y))))
          HiggsAndPhoton.e8Zero)) ∧
    -- 10. CRY-472: SO(10) 10-plet Lie brackets, Casimirs, and Dynkin index
    ((∀ (a b : Fin 3) (hab : a ≠ b),
        let c : Fin 3 := ⟨3 - a.val - b.val, by have := Fin.val_ne_of_ne hab; omega⟩
        let sgn : ℂ := if (a.val + 1) % 3 = b.val then 1 else -1
        NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 a *
            NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 b -
          NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 b *
            NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 a =
          (2 * Complex.I * sgn) • NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 c) ∧
      (∀ a b : Fin 8,
        genSU3_10_norm a * genSU3_10_norm b - genSU3_10_norm b * genSU3_10_norm a =
          ∑ c : Fin 8, (2 * Complex.I * (Copy1GaugeAlgebra.f_su3 a b c : ℂ)) • genSU3_10_norm c) ∧
      (∀ (a : Fin 8) (b : Fin 3),
        genSU3_10_norm a * NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 b =
          NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 b * genSU3_10_norm a ∧
        NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Y10_C * genSU3_10_norm a =
          genSU3_10_norm a * NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Y10_C ∧
        NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Y10_C *
            NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 b =
          NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 b *
            NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Y10_C) ∧
      ((∑ b : Fin 3, ((1 / 2 : ℂ) • NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 b) ^ 2) =
          Matrix.diagonal (fun i : Fin 10 => if 6 ≤ i.val then (3 / 4 : ℂ) else 0) ∧
        (∑ a : Fin 8, ((1 / 2 : ℂ) • genSU3_10_norm a) ^ 2) =
          Matrix.diagonal (fun i : Fin 10 => if i.val < 6 then (4 / 3 : ℂ) else 0) ∧
        (∀ a : Fin 8, Matrix.trace (((1 / 2 : ℂ) • genSU3_10_norm a) ^ 2) = 1) ∧
        (∀ b : Fin 3,
          Matrix.trace (((1 / 2 : ℂ) • NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.genSU2_10 b) ^ 2) = 1) ∧
        Matrix.trace (NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Y10_C ^ 2) = (5 / 3 : ℂ) ∧
        (3 / 5 : ℂ) * Matrix.trace (NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Y10_C ^ 2) = 1)) ∧
    -- 11. Copy1 Casimirs & Commutation: SU(2) & SU(3) Casimir spectra and full commutation
    ((QuantumFoundations.T_su2_casimir = Matrix.diagonal (fun i : Fin 16 =>
        if EdgeAxes.twoT3 (Copy1GaugeAlgebra.copy1Root i) = 0 then (0 : ℂ) else (3 / 4 : ℂ)) ∧
       QuantumFoundations.L_su3_casimir = Matrix.diagonal (fun i : Fin 16 =>
        if EdgeAxes.c2Col (Copy1GaugeAlgebra.copy1Root i) = 0 then (0 : ℂ) else (4 / 3 : ℂ)) ∧
       (∀ x : Fin 8 → ℤ, EdgeAxes.c2Col x = 0 ↔ EdgeAxes.c1 x = 0 ∧ EdgeAxes.c2 x = 0)) ∧
      ((∀ b : Fin 3,
          Copy1GaugeAlgebra.T_su2 b * QuantumFoundations.T_su2_casimir =
            QuantumFoundations.T_su2_casimir * Copy1GaugeAlgebra.T_su2 b) ∧
       (∀ a : Fin 8,
          Copy1GaugeAlgebra.L_su3 a * QuantumFoundations.L_su3_casimir =
            QuantumFoundations.L_su3_casimir * Copy1GaugeAlgebra.L_su3 a) ∧
       (∀ a : Fin 8,
          Copy1GaugeAlgebra.L_su3 a * QuantumFoundations.T_su2_casimir =
            QuantumFoundations.T_su2_casimir * Copy1GaugeAlgebra.L_su3 a) ∧
       (∀ b : Fin 3,
          Copy1GaugeAlgebra.T_su2 b * QuantumFoundations.L_su3_casimir =
            QuantumFoundations.L_su3_casimir * Copy1GaugeAlgebra.T_su2 b) ∧
       Copy1GaugeAlgebra.Y_diag16 * QuantumFoundations.T_su2_casimir =
         QuantumFoundations.T_su2_casimir * Copy1GaugeAlgebra.Y_diag16 ∧
       Copy1GaugeAlgebra.Y_diag16 * QuantumFoundations.L_su3_casimir =
         QuantumFoundations.L_su3_casimir * Copy1GaugeAlgebra.Y_diag16 ∧
       QuantumFoundations.T_su2_casimir * QuantumFoundations.L_su3_casimir =
         QuantumFoundations.L_su3_casimir * QuantumFoundations.T_su2_casimir) ∧
      ((Finset.univ.filter fun i : Fin 16 =>
          EdgeAxes.twoT3 (Copy1GaugeAlgebra.copy1Root i) ≠ 0).card = 8 ∧
       (Finset.univ.filter fun i : Fin 16 =>
          EdgeAxes.twoT3 (Copy1GaugeAlgebra.copy1Root i) = 0).card = 8 ∧
       (Finset.univ.filter fun i : Fin 16 =>
          EdgeAxes.c2Col (Copy1GaugeAlgebra.copy1Root i) ≠ 0).card = 12 ∧
       (Finset.univ.filter fun i : Fin 16 =>
          EdgeAxes.c2Col (Copy1GaugeAlgebra.copy1Root i) = 0).card = 4 ∧
       Matrix.trace QuantumFoundations.T_su2_casimir = (6 : ℂ) ∧
       Matrix.trace QuantumFoundations.L_su3_casimir = (16 : ℂ) ∧
       (∀ b : Fin 3, Matrix.trace (Copy1GaugeAlgebra.T_su2 b ^ 2) = (2 : ℂ)))) ∧
    -- 12. CRY-458: A3^{fam} SL(4, R) completeness, Lie closure, and SU(3)_fam x U(1) grading
    ((E10126AndE11E12GravityLine.a3Roots12.length = 12 ∧
       ThreeGenerations.a3Adj15.length = 15 ∧
       (∀ k : Fin 15, (ThreeGenerations.a3Adj15[k.val]!).trace = 0) ∧
       (∀ c : Fin 15 → ℝ,
         Matrix.trace (∑ k : Fin 15, c k • (ThreeGenerations.a3Adj15[k.val]!).map (Int.cast : ℤ → ℝ)) = 0)) ∧
      ((∀ A : Matrix (Fin 4) (Fin 4) ℝ, Matrix.trace A = 0 →
          ∃! c : Fin 15 → ℝ,
            A = ∑ k : Fin 15, c k • (ThreeGenerations.a3Adj15[k.val]!).map (Int.cast : ℤ → ℝ)) ∧
       (∀ c : Fin 15 → ℝ,
          (∑ k : Fin 15, c k • (ThreeGenerations.a3Adj15[k.val]!).map (Int.cast : ℤ → ℝ)) = 0 →
          ∀ k : Fin 15, c k = 0)) ∧
      ((∀ a b : Fin 15, ∃ c : Fin 15 → ℝ,
          (ThreeGenerations.a3Adj15[a.val]!).map (Int.cast : ℤ → ℝ) *
              (ThreeGenerations.a3Adj15[b.val]!).map (Int.cast : ℤ → ℝ) -
            (ThreeGenerations.a3Adj15[b.val]!).map (Int.cast : ℤ → ℝ) *
              (ThreeGenerations.a3Adj15[a.val]!).map (Int.cast : ℤ → ℝ) =
            ∑ k : Fin 15, c k • (ThreeGenerations.a3Adj15[k.val]!).map (Int.cast : ℤ → ℝ)) ∧
       (∀ A B : Matrix (Fin 4) (Fin 4) ℝ, Matrix.trace A = 0 → Matrix.trace B = 0 →
          ∃ c : Fin 15 → ℝ,
            A * B - B * A =
              ∑ k : Fin 15, c k • (ThreeGenerations.a3Adj15[k.val]!).map (Int.cast : ℤ → ℝ))) ∧
      (ThreeGenerations.Q_v5_mat4 = Matrix.diagonal ![1, 1, 1, -3] ∧
       (∀ r₁ r₂ : Fin 3,
         ThreeGenerations.a3Cartan3[r₁.val]! * ThreeGenerations.a3Cartan3[r₂.val]! =
           ThreeGenerations.a3Cartan3[r₂.val]! * ThreeGenerations.a3Cartan3[r₁.val]!) ∧
       (∀ k : Fin 15,
         let X := ThreeGenerations.a3Adj15[k.val]!
         let C := ThreeGenerations.Q_v5_mat4 * X - X * ThreeGenerations.Q_v5_mat4
         C = 0 ∨ C = (4 : ℤ) • X ∨ C = (-4 : ℤ) • X) ∧
       (Finset.univ.filter fun k : Fin 15 =>
         ThreeGenerations.Q_v5_mat4 * ThreeGenerations.a3Adj15[k.val]! -
           ThreeGenerations.a3Adj15[k.val]! * ThreeGenerations.Q_v5_mat4 = 0).card = 9 ∧
       (Finset.univ.filter fun k : Fin 15 =>
         ThreeGenerations.Q_v5_mat4 * ThreeGenerations.a3Adj15[k.val]! -
           ThreeGenerations.a3Adj15[k.val]! * ThreeGenerations.Q_v5_mat4 =
           (4 : ℤ) • ThreeGenerations.a3Adj15[k.val]!).card = 3 ∧
       (Finset.univ.filter fun k : Fin 15 =>
         ThreeGenerations.Q_v5_mat4 * ThreeGenerations.a3Adj15[k.val]! -
           ThreeGenerations.a3Adj15[k.val]! * ThreeGenerations.Q_v5_mat4 =
           (-4 : ℤ) • ThreeGenerations.a3Adj15[k.val]!).card = 3)) ∧
    -- 13. CRY-508: Jarlskog factorization connecting quartetJ and jarlskogJ
    ((∀ (V : Matrix (Fin 3) (Fin 3) ℂ) (yu yd : Fin 3 → ℂ), Vᴴ * V = 1 →
        let ru : Fin 3 → ℝ := fun k => Complex.normSq (yu k)
        let rd : Fin 3 → ℝ := fun k => Complex.normSq (yd k)
        let delU : ℝ := (ru 0 - ru 1) * (ru 1 - ru 2) * (ru 2 - ru 0)
        let delD : ℝ := (rd 0 - rd 1) * (rd 1 - rd 2) * (rd 2 - rd 0)
        Z5Z6OrbifoldAndNelsonBarrCP.jarlskogTr (V * Matrix.diagonal yu) (Matrix.diagonal yd) =
          -6 * ((delU * delD : ℝ) : ℂ) * Complex.I *
            (DarkEnergyHiggsGenerationsAndQuantumDarwinism.quartetJ V 0 1 0 1 : ℂ) ∧
        Z5Z6OrbifoldAndNelsonBarrCP.jarlskogJ (V * Matrix.diagonal yu) (Matrix.diagonal yd) =
          -6 * delU * delD * DarkEnergyHiggsGenerationsAndQuantumDarwinism.quartetJ V 0 1 0 1) ∧
      (∀ (V : Matrix (Fin 3) (Fin 3) ℂ) (yu yd : Fin 3 → ℝ), Vᴴ * V = 1 →
        let delU : ℝ := (yu 0 ^ 2 - yu 1 ^ 2) * (yu 1 ^ 2 - yu 2 ^ 2) * (yu 2 ^ 2 - yu 0 ^ 2)
        let delD : ℝ := (yd 0 ^ 2 - yd 1 ^ 2) * (yd 1 ^ 2 - yd 2 ^ 2) * (yd 2 ^ 2 - yd 0 ^ 2)
        let yuC : Fin 3 → ℂ := fun k => (yu k : ℂ)
        let ydC : Fin 3 → ℂ := fun k => (yd k : ℂ)
        Z5Z6OrbifoldAndNelsonBarrCP.jarlskogTr (V * Matrix.diagonal yuC) (Matrix.diagonal ydC) =
          -6 * ((delU * delD : ℝ) : ℂ) * Complex.I *
            (DarkEnergyHiggsGenerationsAndQuantumDarwinism.quartetJ V 0 1 0 1 : ℂ) ∧
        Z5Z6OrbifoldAndNelsonBarrCP.jarlskogJ (V * Matrix.diagonal yuC) (Matrix.diagonal ydC) =
          -6 * delU * delD * DarkEnergyHiggsGenerationsAndQuantumDarwinism.quartetJ V 0 1 0 1) ∧
      (∀ (V : Matrix (Fin 3) (Fin 3) ℂ) (i j a b : Fin 3),
        DarkEnergyHiggsGenerationsAndQuantumDarwinism.quartetJ V j i a b =
          -DarkEnergyHiggsGenerationsAndQuantumDarwinism.quartetJ V i j a b ∧
        DarkEnergyHiggsGenerationsAndQuantumDarwinism.quartetJ V i j b a =
          -DarkEnergyHiggsGenerationsAndQuantumDarwinism.quartetJ V i j a b)) := by
  exact ⟨BernoulliB4_Appell_Uniqueness_And_FourierZeta4,
    fun hm hc => Chandrasekhar_u_rel_kin_ClosedForm_And_Asymptotics hm hc,
    FCC12_Grad_Curl_ExactIdentities_And_ContinuumLimit,
    FCCBox_And_CutLinks_Exact_Polynomials,
    Horizon_c_FCC_nn_And_site_Derived_From_Z3,
    E10_ElectricWall_Householder_And_DeWitt_Orthogonality,
    E8_CoxeterExponents_From_TurnMt,
    Jarlskog_Det_Trace_And_U3_Invariance,
    E8_Chevalley_Jacobi_And_KillingAdInvariance,
    SO10_10Plet_LieBrackets_Casimirs_And_DynkinIndex,
    Copy1_SU2_And_SU3_Casimir_Spectra_And_FullCommutation,
    A3Fam_SL4_Completeness_LieClosure_And_SU3FamU1_Grading,
    Jarlskog_Factorization_Connecting_QuartetJ_And_JarlskogJ⟩

#print axioms BernoulliB4_Appell_Uniqueness_And_FourierZeta4
#print axioms Chandrasekhar_u_rel_kin_ClosedForm_And_Asymptotics
#print axioms FCC12_Grad_Curl_ExactIdentities_And_ContinuumLimit
#print axioms FCCBox_And_CutLinks_Exact_Polynomials
#print axioms Horizon_c_FCC_nn_And_site_Derived_From_Z3
#print axioms E10_ElectricWall_Householder_And_DeWitt_Orthogonality
#print axioms E8_CoxeterExponents_From_TurnMt
#print axioms Jarlskog_Det_Trace_And_U3_Invariance
#print axioms E8_Chevalley_Jacobi_And_KillingAdInvariance
#print axioms SO10_10Plet_LieBrackets_Casimirs_And_DynkinIndex
#print axioms Copy1_SU2_And_SU3_Casimir_Spectra_And_FullCommutation
#print axioms A3Fam_SL4_Completeness_LieClosure_And_SU3FamU1_Grading
#print axioms Jarlskog_Factorization_Connecting_QuartetJ_And_JarlskogJ
#print axioms PutInReductionsPart3_DerivativesIntegralsAndAlgebra_master

end Reached.PutInReductionsPart3DerivativesIntegralsAndAlgebra
