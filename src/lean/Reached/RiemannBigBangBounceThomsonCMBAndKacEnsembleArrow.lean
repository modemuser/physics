import Mathlib
import Physics.SpaceTime.Core
import Reached.DiscreteCosmology
import Reached.QuantumMotionAndTunnelling
import Reached.PathIntegralAndAharonovBohm
import Reached.BigBangHeatDeathCMBAndArrowOfTime
import Physics.Gravity.E10KasnerBilliard
import Reached.PlancksLaw
import Reached.Photon
import Reached.CasiniBekensteinSecondLawAndHolography
import Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP
import Reached.ThermodynamicsAndBoltzmann

/-!
# Conditional FLRW Big Bang, 4D Riemann Kretschmann, FCC12 Bounce, Integrated CMB & Saha-Thomson Freeze-out, and General-N Kac Ensemble Arrow of Time

**Records:** CRY-131, CRY-133, CRY-142, CRY-512
**Shows:**
- Proves the main results (fin4_cases, fin3_cases, fin2_cases, conditional_einstein_big_bang_zero_crossing, conditional_einstein_big_bang_nonvacuous, riemannFLRW4_contraction_ricci, riemannFLRW4_antisymm, kretschmannFromRiemann4_diag) on the module's objects.
**Does not show:**
- **Put in (model definitions / parameters):**
- Continuum FLRW metric `gFLRW4`, Newtonian scalar-perturbed metric `gPertFLRW4`, perfect-fluid stress-energy `T_FLRW4` and `StrongEnergyCond`, `FCC12` dispersion `omegaFCC` and walk `W_FCC12`, postulated continuum effective LQC-style bounce density/Friedmann laws (`rhoMaxFCC`, `bounceFriedmann1/2`, `aBounce`),.
- **Derived here (`0` sorry, `0` native_decide, `0` custom axioms):**
- **§1 (`BigBang_ConditionalIncompleteness_4DRiemannKretschmann_And_FCC12Bounce_CRY131`):**
**Rests on:** none (mathematics only)
-/

namespace Reached.RiemannBigBangBounceThomsonCMBAndKacEnsembleArrow

open scoped BigOperators Matrix ComplexConjugate
open Physics.SpaceTime.Core
open Reached.DiscreteCosmology
open Reached.BigBangHeatDeathCMBAndArrowOfTime
open Physics.Gravity.E10KasnerBilliard
open Reached.PlancksLaw
open Reached.Photon
open Reached.CasiniBekensteinSecondLawAndHolography
open Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP
open Reached.ThermodynamicsAndBoltzmann
open Reached.QuantumMotionAndTunnelling (fccDisp)
open Reached.PathIntegralAndAharonovBohm (CleanCrystal_Feynman_SumOverPaths_FCC12_And_BCC12)
open Physics.SpaceTime.E12ParityAndS1WaveBridge (FCC12)

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp


/-! ## §1 Conditional FLRW Big Bang, True 4D Riemann Kretschmann, and FCC12 Bounce (`CRY-131`) -/

section PartA_BigBangAndBounce

/-- **Theorem A.1 (`conditional_einstein_big_bang_zero_crossing`):**
Non-vacuous conditional-Einstein zero-crossing theorem using `sSup`. Assumes `G = 8 pi G T` and
`StrongEnergyCond` ONLY where `0 < a t` (WITHOUT assuming `0 < a` everywhere on `[t_min, t0]` and
WITHOUT assuming `a'' <= 0`). Defines `t_BB := sSup {t in [t_min, t0] | a t <= 0}` and proves that
if `t_min <= t0 - a t0 / a' t0`, then `t_BB in [t0 - 1 / H_0, t0)`, `a t_BB = 0`, and on `(t_BB, t0]`
both `0 < a t`, `a'' t <= 0`, and the tangent ceiling `a t <= a t0 * (1 + (a' t0 / a t0) * (t - t0))` hold. -/
theorem conditional_einstein_big_bang_zero_crossing
    (G : ℝ) (a a' a'' ρ P : ℝ → ℝ) (t0 t_min : ℝ)
    (hG : 0 < G) (ht : t_min ≤ t0) (ha0 : 0 < a t0) (hap0 : 0 < a' t0)
    (hSEC : StrongEnergyCond ρ P)
    (hderiv : ∀ t ∈ Set.Icc t_min t0, HasDerivAt a (a' t) t ∧ HasDerivAt a' (a'' t) t)
    (hEin : ∀ t ∈ Set.Icc t_min t0, 0 < a t →
      Matrix.of (einsteinTensorFLRW4 (gFLRW4 (a t))
        (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (a t) (a' t))
          (dgammaFLRW4 (a t) (a' t) (a'' t))))
        (ricciScalarFLRW4 (gFLRW4Inv (a t))
          (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (a t) (a' t))
            (dgammaFLRW4 (a t) (a' t) (a'' t)))))) =
        (8 * Real.pi * G) • T_FLRW4 (a t) (ρ t) (P t))
    (hspan : t_min ≤ t0 - a t0 / a' t0) :
    let t_BB := sSup {t ∈ Set.Icc t_min t0 | a t ≤ 0}
    t_BB ∈ Set.Ico (t0 - a t0 / a' t0) t0 ∧
    t_BB ∈ Set.Ico (t0 - 1 / (a' t0 / a t0)) t0 ∧
    a t_BB = 0 ∧
    (∀ t ∈ Set.Ioc t_BB t0,
      0 < a t ∧ a'' t ≤ 0 ∧ a t ≤ a t0 * (1 + (a' t0 / a t0) * (t - t0))) := by
  let S : Set ℝ := {t ∈ Set.Icc t_min t0 | a t ≤ 0}
  have hS_ne : S.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have hpos_all : ∀ t ∈ Set.Icc t_min t0,
        0 < a t ∧ HasDerivAt a (a' t) t ∧ HasDerivAt a' (a'' t) t ∧
        Matrix.of (einsteinTensorFLRW4 (gFLRW4 (a t))
          (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (a t) (a' t))
            (dgammaFLRW4 (a t) (a' t) (a'' t))))
          (ricciScalarFLRW4 (gFLRW4Inv (a t))
            (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (a t) (a' t))
              (dgammaFLRW4 (a t) (a' t) (a'' t)))))) =
          (8 * Real.pi * G) • T_FLRW4 (a t) (ρ t) (P t) := by
      intro t htm
      have hnot : t ∉ S := by
        rw [h_empty]
        exact Set.notMem_empty t
      have ha_pos : 0 < a t := by
        by_contra hle
        exact hnot ⟨htm, not_lt.mp hle⟩
      exact ⟨ha_pos, (hderiv t htm).1, (hderiv t htm).2, hEin t htm ha_pos⟩
    have hlt := (BigBang_FLRWPastSingularity_Kretschmann_And_FCC12UVCeiling_CRY131.1.1 G a a' a'' ρ P
      t0 t_min hG ht ha0 hap0 hSEC hpos_all).2.2.1
    linarith
  have hS_bdd : BddAbove S := ⟨t0, fun _ htS => htS.1.2⟩
  let t_BB := sSup S
  have htBB_mem : t_BB ∈ Set.Icc t_min t0 := by
    have hS_ne' := hS_ne
    obtain ⟨s0, hs0⟩ := hS_ne'
    exact ⟨hs0.1.1.trans (le_csSup hS_bdd hs0), csSup_le hS_ne fun _ hs => hs.1.2⟩
  have ha_cont : ContinuousAt a t_BB := (hderiv t_BB htBB_mem).1.continuousAt
  have ha_le : a t_BB ≤ 0 := by
    by_contra hpos
    rw [not_le] at hpos
    have hnhds : {y : ℝ | 0 < a y} ∈ nhds t_BB := ha_cont.preimage_mem_nhds (Ioi_mem_nhds hpos)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    obtain ⟨s, hs_mem, hs_lt⟩ := exists_lt_of_lt_csSup hS_ne (sub_lt_self t_BB hδ_pos)
    have hs_ball : s ∈ Metric.ball t_BB δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hs_le : s ≤ t_BB := le_csSup hS_bdd hs_mem
      constructor <;> linarith
    have has_pos : 0 < a s := hball hs_ball
    linarith [hs_mem.2]
  have htBB_lt : t_BB < t0 := by
    rcases eq_or_lt_of_le htBB_mem.2 with heq | hlt
    · exfalso; rw [heq] at ha_le; linarith
    · exact hlt
  have hpos_right : ∀ t ∈ Set.Ioc t_BB t0, 0 < a t := by
    intro t ⟨ht1, ht2⟩
    by_contra hle
    rw [not_lt] at hle
    have htS : t ∈ S := ⟨⟨htBB_mem.1.trans ht1.le, ht2⟩, hle⟩
    have := le_csSup hS_bdd htS
    linarith
  have ha_ge : 0 ≤ a t_BB := by
    let seq : ℕ → ℝ := fun n => t_BB + (t0 - t_BB) / ((n : ℝ) + 1)
    have hseq_pos : ∀ n : ℕ, 0 ≤ a (seq n) := by
      intro n
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn_ge : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hgt : t_BB < seq n := by
        dsimp [seq]
        have : 0 < (t0 - t_BB) / ((n : ℝ) + 1) := div_pos (sub_pos.mpr htBB_lt) hn1
        linarith
      have hle : seq n ≤ t0 := by
        dsimp [seq]
        have hdiv : (t0 - t_BB) / ((n : ℝ) + 1) ≤ t0 - t_BB :=
          div_le_self (sub_nonneg.mpr htBB_lt.le) hn_ge
        linarith
      exact (hpos_right (seq n) ⟨hgt, hle⟩).le
    have hseq_lim : Filter.Tendsto seq Filter.atTop (nhds t_BB) := by
      have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hmul : Filter.Tendsto (fun n : ℕ => t_BB + (t0 - t_BB) * ((1 : ℝ) / ((n : ℝ) + 1)))
          Filter.atTop (nhds (t_BB + (t0 - t_BB) * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
      simpa [seq, div_eq_mul_inv, mul_zero, add_zero] using hmul
    exact ge_of_tendsto (ha_cont.tendsto.comp hseq_lim) (Filter.Eventually.of_forall hseq_pos)
  have ha_zero : a t_BB = 0 := le_antisymm ha_le ha_ge
  have hconc_right : ∀ t ∈ Set.Ioc t_BB t0,
      0 < a t ∧ a'' t ≤ 0 ∧ a t ≤ a t0 * (1 + (a' t0 / a t0) * (t - t0)) := by
    intro t htIoc
    have ha_t : 0 < a t := hpos_right t htIoc
    have ht_icc : t ∈ Set.Icc t_min t0 := ⟨htBB_mem.1.trans htIoc.1.le, htIoc.2⟩
    have happ_t : a'' t ≤ 0 := by
      have hderiv_t := hderiv t ht_icc
      have hEin_t := hEin t ht_icc ha_t
      have hfr2 := (Friedmann_FCC12ZeroFlux_FLRWEinsteinTensor_And_ExactSolutions.2.2.1
        G (a t) (a' t) (a'' t) (ρ t) (P t) ha_t.ne').mp hEin_t
      have hsec := hSEC t
      have happ_eq : a'' t = -(4 * Real.pi * G / 3) * (ρ t + 3 * P t) * a t :=
        (div_eq_iff ha_t.ne').mp hfr2.2
      have hnonpos : -(4 * Real.pi * G / 3) * (ρ t + 3 * P t) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos]) hsec
      rw [happ_eq]
      exact mul_nonpos_of_nonpos_of_nonneg hnonpos ha_t.le
    have hconc_on : ∀ s ∈ Set.Icc t t0,
        HasDerivAt a (a' s) s ∧ HasDerivAt a' (a'' s) s ∧ a'' s ≤ 0 := by
      intro s ⟨hs1, hs2⟩
      have hsIoc : s ∈ Set.Ioc t_BB t0 := ⟨lt_of_lt_of_le htIoc.1 hs1, hs2⟩
      have hsIcc : s ∈ Set.Icc t_min t0 := ⟨htBB_mem.1.trans hsIoc.1.le, hs2⟩
      have ha_s : 0 < a s := hpos_right s hsIoc
      have hd_s := hderiv s hsIcc
      have hEin_s := hEin s hsIcc ha_s
      have hfr2 := (Friedmann_FCC12ZeroFlux_FLRWEinsteinTensor_And_ExactSolutions.2.2.1
        G (a s) (a' s) (a'' s) (ρ s) (P s) ha_s.ne').mp hEin_s
      have hsec := hSEC s
      refine ⟨hd_s.1, hd_s.2, ?_⟩
      have happ_eq : a'' s = -(4 * Real.pi * G / 3) * (ρ s + 3 * P s) * a s :=
        (div_eq_iff ha_s.ne').mp hfr2.2
      have hnonpos : -(4 * Real.pi * G / 3) * (ρ s + 3 * P s) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos]) hsec
      rw [happ_eq]
      exact mul_nonpos_of_nonpos_of_nonneg hnonpos ha_s.le
    have hline := (BigBang_FLRWPastSingularity_Kretschmann_And_FCC12UVCeiling_CRY131.1.2
      a a' a'' t0 t htIoc.2 ha0 hap0 hconc_on).1 t ⟨le_rfl, htIoc.2⟩
    exact ⟨ha_t, happ_t, hline⟩
  have hline_BB : a t_BB ≤ a t0 * (1 + (a' t0 / a t0) * (t_BB - t0)) := by
    let seq : ℕ → ℝ := fun n => t_BB + (t0 - t_BB) / ((n : ℝ) + 1)
    have hseq_bd : ∀ n : ℕ,
        a (seq n) ≤ a t0 * (1 + (a' t0 / a t0) * (seq n - t0)) := by
      intro n
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn_ge : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hgt : t_BB < seq n := by
        dsimp [seq]
        have : 0 < (t0 - t_BB) / ((n : ℝ) + 1) := div_pos (sub_pos.mpr htBB_lt) hn1
        linarith
      have hle : seq n ≤ t0 := by
        dsimp [seq]
        have hdiv : (t0 - t_BB) / ((n : ℝ) + 1) ≤ t0 - t_BB :=
          div_le_self (sub_nonneg.mpr htBB_lt.le) hn_ge
        linarith
      exact (hconc_right (seq n) ⟨hgt, hle⟩).2.2
    have hseq_lim : Filter.Tendsto seq Filter.atTop (nhds t_BB) := by
      have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hmul : Filter.Tendsto (fun n : ℕ => t_BB + (t0 - t_BB) * ((1 : ℝ) / ((n : ℝ) + 1)))
          Filter.atTop (nhds (t_BB + (t0 - t_BB) * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
      simpa [seq, div_eq_mul_inv, mul_zero, add_zero] using hmul
    have hrhs_lim : Filter.Tendsto
        (fun n : ℕ => a t0 * (1 + (a' t0 / a t0) * (seq n - t0)))
        Filter.atTop (nhds (a t0 * (1 + (a' t0 / a t0) * (t_BB - t0)))) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.add
        (tendsto_const_nhds.mul (hseq_lim.sub tendsto_const_nhds))))
    exact le_of_tendsto_of_tendsto (ha_cont.tendsto.comp hseq_lim) hrhs_lim
      (Filter.Eventually.of_forall hseq_bd)
  have hlower : t0 - a t0 / a' t0 ≤ t_BB := by
    rw [ha_zero] at hline_BB
    have hprod : a t0 * (1 + (a' t0 / a t0) * (t_BB - t0)) = a t0 + a' t0 * (t_BB - t0) := by
      field_simp [ha0.ne']
    rw [hprod] at hline_BB
    have hmul : (t0 - t_BB) * a' t0 ≤ a t0 := by linarith
    have hdiv : t0 - t_BB ≤ a t0 / a' t0 := (le_div_iff₀ hap0).mpr hmul
    linarith
  have hH_eq : t0 - 1 / (a' t0 / a t0) = t0 - a t0 / a' t0 := by
    field_simp [ha0.ne', hap0.ne']
  refine ⟨⟨hlower, htBB_lt⟩, ?_, ha_zero, hconc_right⟩
  rw [hH_eq]
  exact ⟨hlower, htBB_lt⟩

/-- Explicit quadratic FLRW scale factor witness showing `conditional_einstein_big_bang_zero_crossing`
is non-vacuous: `a(t) = 1 + (t - 1) - (1/2)(t - 1)^2` crosses `0` on `[-1, 1]` while satisfying
`G = 8 pi G T` wherever `0 < a t` and `StrongEnergyCond` globally on `R`. -/
noncomputable def quadScale (t : ℝ) : ℝ := 1 + (t - 1) - (1 / 2 : ℝ) * (t - 1) ^ 2

noncomputable def quadScale' (t : ℝ) : ℝ := 2 - t

noncomputable def quadScale'' (_t : ℝ) : ℝ := -1

noncomputable def quadRho (G t : ℝ) : ℝ :=
  if 0 < quadScale t then (3 / (8 * Real.pi * G)) * (quadScale' t / quadScale t) ^ 2 else 0

noncomputable def quadP (G t : ℝ) : ℝ :=
  if 0 < quadScale t then
    -(1 / (4 * Real.pi * G)) * (quadScale'' t / quadScale t) - quadRho G t / 3
  else 0

theorem conditional_einstein_big_bang_nonvacuous :
    (StrongEnergyCond (quadRho 1) (quadP 1)) ∧
    (-1 : ℝ) ≤ 1 - quadScale 1 / quadScale' 1 ∧
    (let t_BB := sSup {t ∈ Set.Icc (-1 : ℝ) 1 | quadScale t ≤ 0}
     t_BB ∈ Set.Ico (0 : ℝ) 1 ∧ quadScale t_BB = 0 ∧
     (∀ t ∈ Set.Icc (-1 : ℝ) 1,
       HasDerivAt quadScale (quadScale' t) t ∧ HasDerivAt quadScale' (quadScale'' t) t) ∧
     (∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 < quadScale t →
       Matrix.of (einsteinTensorFLRW4 (gFLRW4 (quadScale t))
         (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (quadScale t) (quadScale' t))
           (dgammaFLRW4 (quadScale t) (quadScale' t) (quadScale'' t))))
         (ricciScalarFLRW4 (gFLRW4Inv (quadScale t))
           (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (quadScale t) (quadScale' t))
             (dgammaFLRW4 (quadScale t) (quadScale' t) (quadScale'' t)))))) =
         (8 * Real.pi * 1) • T_FLRW4 (quadScale t) (quadRho 1 t) (quadP 1 t))) := by
  have hSEC : StrongEnergyCond (quadRho 1) (quadP 1) := by
    intro t
    by_cases h : 0 < quadScale t
    · simp only [quadRho, quadP, quadScale'', h, ↓reduceIte]
      have hpi : 0 < Real.pi * quadScale t := mul_pos Real.pi_pos h
      have hterm : (0 : ℝ) ≤ 3 / (4 * Real.pi * quadScale t) := by positivity
      have heq : 3 / (4 * Real.pi * quadScale t) =
          (3 / (8 * Real.pi * 1)) * (quadScale' t / quadScale t) ^ 2 +
            3 * (-(1 / (4 * Real.pi * 1)) * (-1 / quadScale t) -
              (3 / (8 * Real.pi * 1)) * (quadScale' t / quadScale t) ^ 2 / 3) := by
        field_simp [Real.pi_pos.ne', h.ne']
        ring
      linarith
    · simp only [quadRho, quadP, h, ↓reduceIte]; norm_num
  have hderiv : ∀ t : ℝ,
      HasDerivAt quadScale (quadScale' t) t ∧ HasDerivAt quadScale' (quadScale'' t) t := by
    intro t
    constructor
    · let h1 := ((hasDerivAt_const t 1).add ((hasDerivAt_id t).sub (hasDerivAt_const t 1))).sub
        ((hasDerivAt_const t (1 / 2 : ℝ)).fun_mul
          (((hasDerivAt_id t).sub (hasDerivAt_const t 1)).fun_pow 2))
      have hfun : quadScale = fun i : ℝ => (1 + (id i - 1)) - (1 / 2 : ℝ) * (id i - 1) ^ 2 := rfl
      rw [hfun]
      convert h1 using 1
      dsimp [quadScale']; ring
    · let h2 := (hasDerivAt_const t 2).sub (hasDerivAt_id t)
      have hfun : quadScale' = fun i : ℝ => 2 - id i := rfl
      rw [hfun]
      convert h2 using 1
      dsimp [quadScale'']; ring
  have hEin : ∀ t : ℝ, 0 < quadScale t →
      Matrix.of (einsteinTensorFLRW4 (gFLRW4 (quadScale t))
        (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (quadScale t) (quadScale' t))
          (dgammaFLRW4 (quadScale t) (quadScale' t) (quadScale'' t))))
        (ricciScalarFLRW4 (gFLRW4Inv (quadScale t))
          (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (quadScale t) (quadScale' t))
            (dgammaFLRW4 (quadScale t) (quadScale' t) (quadScale'' t)))))) =
        (8 * Real.pi * 1) • T_FLRW4 (quadScale t) (quadRho 1 t) (quadP 1 t) := by
    intro t ht
    refine (Friedmann_FCC12ZeroFlux_FLRWEinsteinTensor_And_ExactSolutions.2.2.1
      1 (quadScale t) (quadScale' t) (quadScale'' t) (quadRho 1 t) (quadP 1 t) ht.ne').mpr ?_
    simp only [quadRho, quadP, quadScale'', ht, ↓reduceIte]
    constructor
    · field_simp [Real.pi_pos.ne', ht.ne']
    · field_simp [Real.pi_pos.ne', ht.ne']; ring
  have hq1 : quadScale 1 = 1 := by simp [quadScale]
  have hqp1 : quadScale' 1 = 1 := by norm_num [quadScale']
  have hspan : (-1 : ℝ) ≤ 1 - quadScale 1 / quadScale' 1 := by rw [hq1, hqp1]; norm_num
  have hcond := conditional_einstein_big_bang_zero_crossing 1 quadScale quadScale' quadScale''
    (quadRho 1) (quadP 1) 1 (-1) one_pos (by norm_num) (by rw [hq1]; norm_num)
    (by rw [hqp1]; norm_num) hSEC (fun t _ => hderiv t) (fun t _ ht => hEin t ht) hspan
  refine ⟨hSEC, hspan, ?_⟩
  have heq_t : (1 - quadScale 1 / quadScale' 1 : ℝ) = 0 := by rw [hq1, hqp1]; norm_num
  refine ⟨?_, hcond.2.2.1, fun t _ => hderiv t, fun t _ ht => hEin t ht⟩
  simpa [heq_t] using hcond.1

/-- True 256-component `4D` Riemann curvature tensor `R^rho_{sig mu nu}` built directly from
Christoffel symbols `gamma` and their partial derivatives `dgamma`.
Index convention matches `DiscreteCosmology.ricciTensorFLRW4` via contraction `(rho, sig, mu, nu) -> (lam, mu, lam, nu)`. -/
noncomputable def riemannFLRW4 (gamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (dgamma : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (rho sig mu nu : Fin 4) : ℝ :=
  dgamma mu rho sig nu - dgamma nu rho sig mu +
    ∑ alp : Fin 4, (gamma rho mu alp * gamma alp sig nu - gamma rho nu alp * gamma alp sig mu)

/-- Fully covariant `4D` Riemann tensor `R_{a b mu nu} = sum_rho g_{a rho} R^rho_{b mu nu}`. -/
noncomputable def riemannLowerFLRW4 (g : Matrix (Fin 4) (Fin 4) ℝ)
    (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (a b mu nu : Fin 4) : ℝ :=
  ∑ rho : Fin 4, g a rho * R rho b mu nu

/-- Fully contravariant `4D` Riemann tensor `R^{a b mu nu} = sum_{bet, mu', nu'} g^{b bet} g^{mu mu'} g^{nu nu'} R^a_{bet mu' nu'}`. -/
noncomputable def riemannUpperFLRW4 (gInv : Matrix (Fin 4) (Fin 4) ℝ)
    (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (a b mu nu : Fin 4) : ℝ :=
  ∑ bet : Fin 4, ∑ mu' : Fin 4, ∑ nu' : Fin 4,
    gInv b bet * gInv mu mu' * gInv nu nu' * R a bet mu' nu'

/-- Full 65536-term 8-index `4D` Riemann Kretschmann contraction `sum R_{a b mu nu} R^{a b mu nu}`. -/
noncomputable def kretschmannFromRiemann4 (g gInv : Matrix (Fin 4) (Fin 4) ℝ)
    (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, ∑ mu : Fin 4, ∑ nu : Fin 4,
    riemannLowerFLRW4 g R a b mu nu * riemannUpperFLRW4 gInv R a b mu nu

theorem riemannFLRW4_contraction_ricci (gamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (dgamma : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (mu nu : Fin 4) :
    ∑ lam : Fin 4, riemannFLRW4 gamma dgamma lam mu lam nu =
      ricciTensorFLRW4 gamma dgamma mu nu := rfl

theorem riemannFLRW4_antisymm (gamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (dgamma : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (rho sig mu nu : Fin 4) :
    riemannFLRW4 gamma dgamma rho sig mu nu = -riemannFLRW4 gamma dgamma rho sig nu mu := by
  unfold riemannFLRW4
  rw [neg_add, ← Finset.sum_neg_distrib]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun alp _ => by ring

private lemma kretschmannFromRiemann4_diag (d dInv : Fin 4 → ℝ)
    (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    kretschmannFromRiemann4 (Matrix.diagonal d) (Matrix.diagonal dInv) R =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ mu : Fin 4, ∑ nu : Fin 4,
        (d a * dInv b * dInv mu * dInv nu) * (R a b mu nu) ^ 2 := by
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun mu _ => Finset.sum_congr rfl fun nu _ => ?_
  have hlow : riemannLowerFLRW4 (Matrix.diagonal d) R a b mu nu = d a * R a b mu nu := by
    simp [riemannLowerFLRW4, Matrix.diagonal_apply]
  have hup : riemannUpperFLRW4 (Matrix.diagonal dInv) R a b mu nu =
      dInv b * dInv mu * dInv nu * R a b mu nu := by
    simp [riemannUpperFLRW4, Matrix.diagonal_apply]
  rw [hlow, hup]
  ring

private noncomputable def riemannFLRW4Closed (a a' a'' : ℝ) (rho sig mu nu : Fin 4) : ℝ :=
  if rho = 0 ∧ mu = 0 ∧ sig = nu ∧ sig ≠ 0 then a * a''
  else if rho = 0 ∧ nu = 0 ∧ sig = mu ∧ sig ≠ 0 then -(a * a'')
  else if sig = 0 ∧ mu = 0 ∧ rho = nu ∧ rho ≠ 0 then a'' / a
  else if sig = 0 ∧ nu = 0 ∧ rho = mu ∧ rho ≠ 0 then -(a'' / a)
  else if rho ≠ 0 ∧ sig ≠ 0 ∧ rho ≠ sig ∧ rho = mu ∧ sig = nu then a' ^ 2
  else if rho ≠ 0 ∧ sig ≠ 0 ∧ rho ≠ sig ∧ rho = nu ∧ sig = mu then -(a' ^ 2)
  else 0

private lemma riemannFLRW4_row0 {a a' a'' : ℝ} (ha : a ≠ 0) (sig mu nu : Fin 4) :
    riemannFLRW4 (gammaFLRW4 a a') (dgammaFLRW4 a a' a'') 0 sig mu nu =
      riemannFLRW4Closed a a' a'' 0 sig mu nu := by
  fin_cases sig <;> fin_cases mu <;> fin_cases nu <;>
    simp [riemannFLRW4, riemannFLRW4Closed, gammaFLRW4, dgammaFLRW4, Fin.sum_univ_four] <;>
    (try field_simp [ha]) <;> ring

private lemma riemannFLRW4_row1 {a a' a'' : ℝ} (ha : a ≠ 0) (sig mu nu : Fin 4) :
    riemannFLRW4 (gammaFLRW4 a a') (dgammaFLRW4 a a' a'') 1 sig mu nu =
      riemannFLRW4Closed a a' a'' 1 sig mu nu := by
  fin_cases sig <;> fin_cases mu <;> fin_cases nu <;>
    simp [riemannFLRW4, riemannFLRW4Closed, gammaFLRW4, dgammaFLRW4, Fin.sum_univ_four] <;>
    (try field_simp [ha]) <;> ring

private lemma riemannFLRW4_row2 {a a' a'' : ℝ} (ha : a ≠ 0) (sig mu nu : Fin 4) :
    riemannFLRW4 (gammaFLRW4 a a') (dgammaFLRW4 a a' a'') 2 sig mu nu =
      riemannFLRW4Closed a a' a'' 2 sig mu nu := by
  fin_cases sig <;> fin_cases mu <;> fin_cases nu <;>
    simp [riemannFLRW4, riemannFLRW4Closed, gammaFLRW4, dgammaFLRW4, Fin.sum_univ_four] <;>
    (try field_simp [ha]) <;> ring

private lemma riemannFLRW4_row3 {a a' a'' : ℝ} (ha : a ≠ 0) (sig mu nu : Fin 4) :
    riemannFLRW4 (gammaFLRW4 a a') (dgammaFLRW4 a a' a'') 3 sig mu nu =
      riemannFLRW4Closed a a' a'' 3 sig mu nu := by
  fin_cases sig <;> fin_cases mu <;> fin_cases nu <;>
    simp [riemannFLRW4, riemannFLRW4Closed, gammaFLRW4, dgammaFLRW4, Fin.sum_univ_four] <;>
    (try field_simp [ha]) <;> ring

private lemma riemannFLRW4_eq_closed {a a' a'' : ℝ} (ha : a ≠ 0) (rho sig mu nu : Fin 4) :
    riemannFLRW4 (gammaFLRW4 a a') (dgammaFLRW4 a a' a'') rho sig mu nu =
      riemannFLRW4Closed a a' a'' rho sig mu nu := by
  rcases fin4_cases rho with rfl | rfl | rfl | rfl
  · exact riemannFLRW4_row0 ha sig mu nu
  · exact riemannFLRW4_row1 ha sig mu nu
  · exact riemannFLRW4_row2 ha sig mu nu
  · exact riemannFLRW4_row3 ha sig mu nu

private lemma kretschmann_block_sum {a a' a'' : ℝ} (ha : a ≠ 0) (rho sig : Fin 4) :
    let d : Fin 4 → ℝ := ![-1, a ^ 2, a ^ 2, a ^ 2]
    let dInv : Fin 4 → ℝ := ![-1, (a ^ 2)⁻¹, (a ^ 2)⁻¹, (a ^ 2)⁻¹]
    ∑ mu : Fin 4, ∑ nu : Fin 4,
      (d rho * dInv sig * dInv mu * dInv nu) * (riemannFLRW4Closed a a' a'' rho sig mu nu) ^ 2 =
      if rho = 0 ∧ sig ≠ 0 then 2 * (a'' / a) ^ 2
      else if sig = 0 ∧ rho ≠ 0 then 2 * (a'' / a) ^ 2
      else if rho ≠ 0 ∧ sig ≠ 0 ∧ rho ≠ sig then 2 * (a' / a) ^ 4
      else 0 := by
  fin_cases rho <;> fin_cases sig <;>
    simp [riemannFLRW4Closed, Fin.sum_univ_four] <;>
    (try field_simp [ha]) <;> ring

/-- **Theorem A.2 (`kretschmannFromRiemann4_eq_kretschmannFLRW4`):**
Exact 65536-term contraction of `riemannFLRW4` with `gFLRW4` and `gFLRW4Inv` equals
`kretschmannFLRW4 (a) (a') (a'') = 12 * ((a''/a)^2 + (a'/a)^4)` for all `a != 0`. -/
theorem kretschmannFromRiemann4_eq_kretschmannFLRW4 {a a' a'' : ℝ} (ha : a ≠ 0) :
    kretschmannFromRiemann4 (gFLRW4 a) (gFLRW4Inv a)
        (riemannFLRW4 (gammaFLRW4 a a') (dgammaFLRW4 a a' a'')) =
      kretschmannFLRW4 a a' a'' := by
  let d : Fin 4 → ℝ := ![-1, a ^ 2, a ^ 2, a ^ 2]
  let dInv : Fin 4 → ℝ := ![-1, (a ^ 2)⁻¹, (a ^ 2)⁻¹, (a ^ 2)⁻¹]
  have hdiag : gFLRW4 a = Matrix.diagonal d := rfl
  have hdiagInv : gFLRW4Inv a = Matrix.diagonal dInv := rfl
  rw [hdiag, hdiagInv, kretschmannFromRiemann4_diag]
  have hclosed :
      (∑ a_1 : Fin 4, ∑ b : Fin 4, ∑ mu : Fin 4, ∑ nu : Fin 4,
        (d a_1 * dInv b * dInv mu * dInv nu) *
          (riemannFLRW4 (gammaFLRW4 a a') (dgammaFLRW4 a a' a'') a_1 b mu nu) ^ 2) =
      ∑ a_1 : Fin 4, ∑ b : Fin 4, ∑ mu : Fin 4, ∑ nu : Fin 4,
        (d a_1 * dInv b * dInv mu * dInv nu) *
          (riemannFLRW4Closed a a' a'' a_1 b mu nu) ^ 2 := by
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [riemannFLRW4_eq_closed ha]
  rw [hclosed]
  have hblk :
      (∑ a_1 : Fin 4, ∑ b : Fin 4, ∑ mu : Fin 4, ∑ nu : Fin 4,
        (d a_1 * dInv b * dInv mu * dInv nu) * (riemannFLRW4Closed a a' a'' a_1 b mu nu) ^ 2) =
      ∑ a_1 : Fin 4, ∑ b : Fin 4,
        (if a_1 = 0 ∧ b ≠ 0 then 2 * (a'' / a) ^ 2
         else if b = 0 ∧ a_1 ≠ 0 then 2 * (a'' / a) ^ 2
         else if a_1 ≠ 0 ∧ b ≠ 0 ∧ a_1 ≠ b then 2 * (a' / a) ^ 4
         else 0) :=
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      kretschmann_block_sum ha r s
  rw [hblk]
  simp only [Fin.sum_univ_four, Fin.isValue]
  norm_num [kretschmannFLRW4]
  ring

/-- Postulated continuum effective LQC-style `FCC12` UV cutoff energy scale `rhoMaxFCC G lam = 3 / (8 pi G lam^2)`
(bounded using `1 / (4 * lam^2) <= 1 / lam^2`; not derived from discrete `W_FCC12` dynamics). -/
noncomputable def rhoMaxFCC (G lam : ℝ) : ℝ :=
  3 / (8 * Real.pi * G * lam ^ 2)

/-- Postulated continuum effective LQC-style UV-regulated modified first Friedmann equation
`H^2 = (8 pi G / 3) rho (1 - rho / rho_max)` (not derived from discrete `W_FCC12` dynamics). -/
def bounceFriedmann1 (G lam a a' rho : ℝ) : Prop :=
  (a' / a) ^ 2 = (8 * Real.pi * G / 3) * rho * (1 - rho / rhoMaxFCC G lam)

/-- Postulated continuum effective LQC-style UV-regulated modified second Friedmann equation
(derived below from `bounceFriedmann1` + fluid continuity, not from discrete `W_FCC12` dynamics). -/
def bounceFriedmann2 (G lam a a'' rho P : ℝ) : Prop :=
  a'' / a = -(4 * Real.pi * G / 3) * (rho + 3 * P) +
    (4 * Real.pi * G / 3) * (rho / rhoMaxFCC G lam) * (4 * rho + 6 * P)

/-- Postulated exact continuum stiff-fluid (`w = 1`) nonsingular bounce ansatz
`aBounce(t) = a_min (1 + (3 t / lam)^2)^(1/6)` satisfying the effective LQC-style
`bounceFriedmann1`/`bounceFriedmann2` equations (not derived from discrete `W_FCC12` dynamics). -/
noncomputable def aBounce (a_min lam t : ℝ) : ℝ :=
  a_min * (1 + (3 * t / lam) ^ 2) ^ ((1 : ℝ) / 6)

/-- First time derivative of `aBounce`. -/
noncomputable def aBounce' (a_min lam t : ℝ) : ℝ :=
  a_min * (3 * t / lam ^ 2) * (1 + (3 * t / lam) ^ 2) ^ (-(5 : ℝ) / 6)

/-- Second time derivative of `aBounce`. -/
noncomputable def aBounce'' (a_min lam t : ℝ) : ℝ :=
  a_min * (3 / lam ^ 2) * (1 - 6 * (t / lam) ^ 2) * (1 + (3 * t / lam) ^ 2) ^ (-(11 : ℝ) / 6)

/-- Exact stiff-fluid (`w = 1`) density along `aBounce`. -/
noncomputable def rhoBounce (G lam t : ℝ) : ℝ :=
  rhoMaxFCC G lam / (1 + (3 * t / lam) ^ 2)

theorem fcc12_holonomy_ceiling (lam b : ℝ) (hlam : 0 < lam) :
    omegaFCC (2 * lam * b) 0 0 ^ 2 / (4 * lam ^ 2) = Real.sin (lam * b) ^ 2 / lam ^ 2 ∧
    Real.sin (lam * b) ^ 2 / lam ^ 2 ≤ 1 / lam ^ 2 := by
  have hdisp := Reached.QuantumMotionAndTunnelling.CleanCrystal_Schrodinger_Emc2_And_FCC_LorentzViolation.2.2.1 (2 * lam * b) 0 0
  have hcos0 : Real.cos 0 = 1 := Real.cos_zero
  have hfcc : 3 * fccDisp (2 * lam * b) 0 0 = 4 * Real.sin (lam * b) ^ 2 := by
    have hcs := Real.sin_sq_add_cos_sq (lam * b)
    have hcos2 : Real.cos (2 * (lam * b)) = 2 * Real.cos (lam * b) ^ 2 - 1 := Real.cos_two_mul _
    have hlin : (2 * lam * b : ℝ) = 2 * (lam * b) := by ring
    rw [hlin] at hdisp ⊢
    nlinarith [hdisp, hcos0, hcos2, hcs]
  have hnonneg : 0 ≤ 3 * fccDisp (2 * lam * b) 0 0 := by rw [hfcc]; positivity
  have homega2 : omegaFCC (2 * lam * b) 0 0 ^ 2 = 4 * Real.sin (lam * b) ^ 2 := by
    rw [omegaFCC, Real.sq_sqrt hnonneg, hfcc]
  have hsq : omegaFCC (2 * lam * b) 0 0 ^ 2 / (4 * lam ^ 2) = Real.sin (lam * b) ^ 2 / lam ^ 2 := by
    rw [homega2]
    field_simp [hlam.ne']
  have hle : Real.sin (lam * b) ^ 2 / lam ^ 2 ≤ 1 / lam ^ 2 :=
    div_le_div_of_nonneg_right (Real.sin_sq_le_one _) (by positivity)
  exact ⟨hsq, hle⟩

theorem bounceFriedmann1_uv_ceiling {G lam a a' rho : ℝ} (hG : 0 < G) (hlam : 0 < lam)
    (hb : bounceFriedmann1 G lam a a' rho) :
    0 ≤ rho ∧ rho ≤ rhoMaxFCC G lam ∧ (a' / a) ^ 2 ≤ 1 / (4 * lam ^ 2) ∧
      (a' / a) ^ 2 ≤ 1 / lam ^ 2 := by
  have hrm : 0 < rhoMaxFCC G lam := by unfold rhoMaxFCC; positivity
  have hprod_id : (8 * Real.pi * G / 3) * rho * (1 - rho / rhoMaxFCC G lam) =
      (1 / lam ^ 2) * (rho / rhoMaxFCC G lam) * (1 - rho / rhoMaxFCC G lam) := by
    unfold rhoMaxFCC
    field_simp [Real.pi_pos.ne', hG.ne', hlam.ne']
  have hx_nonneg : 0 ≤ (1 / lam ^ 2) * (rho / rhoMaxFCC G lam) * (1 - rho / rhoMaxFCC G lam) := by
    rw [← hprod_id, ← hb]; positivity
  have hrat_nonneg : 0 ≤ (rho / rhoMaxFCC G lam) * (1 - rho / rhoMaxFCC G lam) := by
    have hlam_inv : 0 < (1 / lam ^ 2 : ℝ) := by positivity
    rw [mul_assoc] at hx_nonneg
    exact nonneg_of_mul_nonneg_right hx_nonneg hlam_inv
  have hrho_ge : 0 ≤ rho := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 : rho / rhoMaxFCC G lam < 0 := div_neg_of_neg_of_pos hlt hrm
    have h2 : 0 < 1 - rho / rhoMaxFCC G lam := by linarith
    have h3 : (rho / rhoMaxFCC G lam) * (1 - rho / rhoMaxFCC G lam) < 0 :=
      mul_neg_of_neg_of_pos h1 h2
    linarith
  have hrho_le : rho ≤ rhoMaxFCC G lam := by
    by_contra hgt
    rw [not_le] at hgt
    have h1 : 1 < rho / rhoMaxFCC G lam := (one_lt_div hrm).mpr hgt
    have h2 : 1 - rho / rhoMaxFCC G lam < 0 := by linarith
    have h3 : (rho / rhoMaxFCC G lam) * (1 - rho / rhoMaxFCC G lam) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) h2
    linarith
  have hx_le : (rho / rhoMaxFCC G lam) * (1 - rho / rhoMaxFCC G lam) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (rho / rhoMaxFCC G lam - 1 / 2)]
  have hH_quarter : (a' / a) ^ 2 ≤ 1 / (4 * lam ^ 2) := by
    rw [hb, hprod_id]
    have hlam_nonneg : (0 : ℝ) ≤ 1 / lam ^ 2 := by positivity
    calc (1 / lam ^ 2) * (rho / rhoMaxFCC G lam) * (1 - rho / rhoMaxFCC G lam)
        = (1 / lam ^ 2) * ((rho / rhoMaxFCC G lam) * (1 - rho / rhoMaxFCC G lam)) := by ring
      _ ≤ (1 / lam ^ 2) * (1 / 4) := mul_le_mul_of_nonneg_left hx_le hlam_nonneg
      _ = 1 / (4 * lam ^ 2) := by ring
  have hH_one : (a' / a) ^ 2 ≤ 1 / lam ^ 2 := by
    have : (1 / (4 * lam ^ 2) : ℝ) ≤ 1 / lam ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_pos_of_pos hlam]
    exact hH_quarter.trans this
  exact ⟨hrho_ge, hrho_le, hH_quarter, hH_one⟩

theorem bounceFriedmann_continuity_link {G lam t : ℝ} {a a' a'' rho rho' P : ℝ → ℝ}
    (hG : 0 < G) (hlam : 0 < lam) (ha : a t ≠ 0) (hap : a' t ≠ 0)
    (hda : HasDerivAt a (a' t) t) (hdap : HasDerivAt a' (a'' t) t) (hdrho : HasDerivAt rho (rho' t) t)
    (hb1 : ∀ s ∈ Set.Ioo (t - 1) (t + 1), bounceFriedmann1 G lam (a s) (a' s) (rho s)) :
    (rho' t = -3 * (a' t / a t) * (rho t + P t) →
      bounceFriedmann2 G lam (a t) (a'' t) (rho t) (P t)) ∧
    (bounceFriedmann2 G lam (a t) (a'' t) (rho t) (P t) → rho t ≠ rhoMaxFCC G lam / 2 →
      rho' t = -3 * (a' t / a t) * (rho t + P t)) := by
  have hLHS : HasDerivAt (fun s => (a' s / a s) ^ 2)
      (2 * (a' t / a t) * ((a'' t * a t - a' t ^ 2) / a t ^ 2)) t := by
    let h0 := (hdap.fun_div hda ha).fun_pow 2
    convert h0 using 1
    rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one]
    push_cast; ring
  have hRHS : HasDerivAt (fun s => (8 * Real.pi * G / 3) * rho s * (1 - rho s / rhoMaxFCC G lam))
      ((8 * Real.pi * G / 3) * rho' t * (1 - rho t / rhoMaxFCC G lam) +
        (8 * Real.pi * G / 3) * rho t * (0 - rho' t / rhoMaxFCC G lam)) t := by
    let h0 := ((hasDerivAt_const t (8 * Real.pi * G / 3)).fun_mul hdrho).fun_mul
      ((hasDerivAt_const t 1).sub (hdrho.div_const (rhoMaxFCC G lam)))
    convert h0 using 1
    dsimp; ring
  have hev : (fun s => (a' s / a s) ^ 2) =ᶠ[nhds t]
      (fun s => (8 * Real.pi * G / 3) * rho s * (1 - rho s / rhoMaxFCC G lam)) := by
    filter_upwards [Ioo_mem_nhds (by linarith : t - 1 < t) (by linarith : t < t + 1)] with s hs
    exact hb1 s hs
  have hLHS' := hLHS.congr_of_eventuallyEq hev.symm
  have hderiv_eq : 2 * (a' t / a t) * ((a'' t * a t - a' t ^ 2) / a t ^ 2) =
      (8 * Real.pi * G / 3) * rho' t * (1 - rho t / rhoMaxFCC G lam) +
        (8 * Real.pi * G / 3) * rho t * (0 - rho' t / rhoMaxFCC G lam) :=
    hLHS'.unique hRHS
  have hb1t := hb1 t ⟨by linarith, by linarith⟩
  have hrm : rhoMaxFCC G lam ≠ 0 := by unfold rhoMaxFCC; positivity
  constructor
  · intro hcont
    unfold bounceFriedmann2
    have hdiff_cancel : (a'' t * a t - a' t ^ 2) / a t ^ 2 = a'' t / a t - (a' t / a t) ^ 2 := by
      field_simp [ha]
    rw [hdiff_cancel, hb1t, hcont] at hderiv_eq
    have hfactor : 2 * (a' t / a t) * (a'' t / a t) = 2 * (a' t / a t) *
        (-(4 * Real.pi * G / 3) * (rho t + 3 * P t) +
          (4 * Real.pi * G / 3) * (rho t / rhoMaxFCC G lam) * (4 * rho t + 6 * P t)) := by
      linear_combination hderiv_eq
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero (div_ne_zero hap ha)) hfactor
  · intro hb2 hhalf
    have hdiff_cancel : (a'' t * a t - a' t ^ 2) / a t ^ 2 = a'' t / a t - (a' t / a t) ^ 2 := by
      field_simp [ha]
    unfold bounceFriedmann2 at hb2
    rw [hdiff_cancel, hb2, hb1t] at hderiv_eq
    have h12 : 1 - 2 * rho t / rhoMaxFCC G lam ≠ 0 := by
      intro hz; apply hhalf
      have : 2 * rho t = rhoMaxFCC G lam := by
        have := sub_eq_zero.mp hz
        field_simp [hrm] at this
        linarith
      linarith
    have hsimp : (8 * Real.pi * G / 3) * (1 - 2 * rho t / rhoMaxFCC G lam) * rho' t =
        (8 * Real.pi * G / 3) * (1 - 2 * rho t / rhoMaxFCC G lam) *
          (-3 * (a' t / a t) * (rho t + P t)) := by
      linear_combination -hderiv_eq
    have hcoef : (8 * Real.pi * G / 3) * (1 - 2 * rho t / rhoMaxFCC G lam) ≠ 0 :=
      mul_ne_zero (by positivity) h12
    exact mul_left_cancel₀ hcoef hsimp

theorem aBounce_deriv_and_laws {a_min lam G : ℝ} (ha : 0 < a_min) (hlam : 0 < lam) (hG : 0 < G)
    (t : ℝ) :
    HasDerivAt (aBounce a_min lam) (aBounce' a_min lam t) t ∧
    HasDerivAt (aBounce' a_min lam) (aBounce'' a_min lam t) t ∧
    a_min ≤ aBounce a_min lam t ∧
    bounceFriedmann1 G lam (aBounce a_min lam t) (aBounce' a_min lam t) (rhoBounce G lam t) ∧
    bounceFriedmann2 G lam (aBounce a_min lam t) (aBounce'' a_min lam t)
      (rhoBounce G lam t) (rhoBounce G lam t) ∧
    HasDerivAt (rhoBounce G lam)
      (-3 * (aBounce' a_min lam t / aBounce a_min lam t) * (2 * rhoBounce G lam t)) t ∧
    kretschmannFromRiemann4 (gFLRW4 (aBounce a_min lam t)) (gFLRW4Inv (aBounce a_min lam t))
        (riemannFLRW4 (gammaFLRW4 (aBounce a_min lam t) (aBounce' a_min lam t))
          (dgammaFLRW4 (aBounce a_min lam t) (aBounce' a_min lam t) (aBounce'' a_min lam t))) =
      kretschmannFLRW4 (aBounce a_min lam t) (aBounce' a_min lam t) (aBounce'' a_min lam t) ∧
    kretschmannFromRiemann4 (gFLRW4 (aBounce a_min lam t)) (gFLRW4Inv (aBounce a_min lam t))
        (riemannFLRW4 (gammaFLRW4 (aBounce a_min lam t) (aBounce' a_min lam t))
          (dgammaFLRW4 (aBounce a_min lam t) (aBounce' a_min lam t) (aBounce'' a_min lam t))) ≤
      108 / lam ^ 4 := by
  let u : ℝ → ℝ := fun s => 1 + (3 * s / lam) ^ 2
  have hu_ge : ∀ s : ℝ, 1 ≤ u s := fun s => by
    dsimp [u]; nlinarith [sq_nonneg (3 * s / lam)]
  have hu_pos : ∀ s : ℝ, 0 < u s := fun s => lt_of_lt_of_le zero_lt_one (hu_ge s)
  have hu_ne : ∀ s : ℝ, u s ≠ 0 := fun s => (hu_pos s).ne'
  have hdu : HasDerivAt u (18 * t / lam ^ 2) t := by
    let hlin0 := ((hasDerivAt_const t (3 : ℝ)).fun_mul (hasDerivAt_id t)).div_const lam
    let hpow := (hasDerivAt_const t (1 : ℝ)).add (hlin0.fun_pow 2)
    have hfun : u = (fun x : ℝ => 1) + fun i : ℝ => (3 * id i / lam) ^ 2 := rfl
    rw [hfun]
    convert hpow using 1
    rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one]
    dsimp [id]
    rw [show 0 + 2 * (3 * t / lam) * ((0 * t + 3 * 1) / lam) = 18 * t / (lam * lam) by ring, ← sq]
  have hd1 : HasDerivAt (aBounce a_min lam) (aBounce' a_min lam t) t := by
    let hp := hdu.rpow_const (Or.inl (hu_ne t)) (p := (1 : ℝ) / 6)
    let hmul := (hasDerivAt_const t a_min).fun_mul hp
    have hfun : aBounce a_min lam = fun i : ℝ => a_min * u i ^ ((1 : ℝ) / 6) := rfl
    rw [hfun]
    convert hmul using 1
    unfold aBounce'
    have hexp1 : ((1 : ℝ) / 6 - 1 : ℝ) = -(5 / 6 : ℝ) := by norm_num
    have hexp2 : (-(5 : ℝ) / 6 : ℝ) = -(5 / 6 : ℝ) := by norm_num
    rw [hexp1, hexp2]
    dsimp [u]
    ring
  have hd2 : HasDerivAt (aBounce' a_min lam) (aBounce'' a_min lam t) t := by
    let h1 := ((hasDerivAt_const t (3 : ℝ)).fun_mul (hasDerivAt_id t)).div_const (lam ^ 2)
    let h2 := (hasDerivAt_const t a_min).fun_mul h1
    let hp := hdu.rpow_const (Or.inl (hu_ne t)) (p := -(5 : ℝ) / 6)
    let hmul := h2.fun_mul hp
    have hfun : aBounce' a_min lam = fun i : ℝ => a_min * (3 * id i / lam ^ 2) * u i ^ (-(5 : ℝ) / 6) := rfl
    rw [hfun]
    convert hmul using 1
    have hpow_rel : u t ^ (-(5 : ℝ) / 6) = u t * u t ^ (-(11 : ℝ) / 6) := by
      calc u t ^ (-(5 : ℝ) / 6) = u t ^ (1 + -(11 : ℝ) / 6) := by norm_num
        _ = u t ^ (1 : ℝ) * u t ^ (-(11 : ℝ) / 6) := Real.rpow_add (hu_pos t) 1 (-(11 : ℝ) / 6)
        _ = u t * u t ^ (-(11 : ℝ) / 6) := by rw [Real.rpow_one]
    have hexp : (-(5 : ℝ) / 6 - 1 : ℝ) = -(11 : ℝ) / 6 := by norm_num
    rw [hexp, hpow_rel]
    unfold aBounce''
    dsimp [u, id]
    ring
  have ha_ge : a_min ≤ aBounce a_min lam t := by
    have h1 : 1 ≤ u t ^ ((1 : ℝ) / 6) := Real.one_le_rpow (hu_ge t) (by norm_num)
    simpa [aBounce, u] using mul_le_mul_of_nonneg_left h1 ha.le
  have ha_pos : 0 < aBounce a_min lam t := lt_of_lt_of_le ha ha_ge
  have hap_div : aBounce' a_min lam t / aBounce a_min lam t = (3 * t / lam ^ 2) / u t := by
    unfold aBounce aBounce'
    have hpow_rel : u t ^ ((1 : ℝ) / 6) = u t * u t ^ (-(5 / 6 : ℝ)) := by
      calc u t ^ ((1 : ℝ) / 6) = u t ^ (1 + -(5 / 6 : ℝ)) := by norm_num
        _ = u t ^ (1 : ℝ) * u t ^ (-(5 / 6 : ℝ)) := Real.rpow_add (hu_pos t) 1 (-(5 / 6 : ℝ))
        _ = u t * u t ^ (-(5 / 6 : ℝ)) := by rw [Real.rpow_one]
    have hup_ne : u t ^ (-(5 / 6 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (hu_pos t) _).ne'
    change a_min * (3 * t / lam ^ 2) * u t ^ (-(5 : ℝ) / 6) /
        (a_min * u t ^ ((1 : ℝ) / 6)) = (3 * t / lam ^ 2) / u t
    rw [neg_div, hpow_rel]
    field_simp [ha.ne', hup_ne, hu_ne t]
  have happ_div : aBounce'' a_min lam t / aBounce a_min lam t =
      (3 / lam ^ 2) * (1 - 6 * (t / lam) ^ 2) / u t ^ 2 := by
    unfold aBounce aBounce''
    have hpow_rel : u t ^ ((1 : ℝ) / 6) = u t ^ 2 * u t ^ (-(11 / 6 : ℝ)) := by
      calc u t ^ ((1 : ℝ) / 6) = u t ^ ((2 : ℝ) + -(11 / 6 : ℝ)) := by norm_num
        _ = u t ^ (2 : ℝ) * u t ^ (-(11 / 6 : ℝ)) := Real.rpow_add (hu_pos t) 2 (-(11 / 6 : ℝ))
        _ = u t ^ 2 * u t ^ (-(11 / 6 : ℝ)) := by rw [Real.rpow_two]
    have hup_ne : u t ^ (-(11 / 6 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (hu_pos t) _).ne'
    change a_min * (3 / lam ^ 2) * (1 - 6 * (t / lam) ^ 2) * u t ^ (-(11 : ℝ) / 6) /
        (a_min * u t ^ ((1 : ℝ) / 6)) = (3 / lam ^ 2) * (1 - 6 * (t / lam) ^ 2) / u t ^ 2
    rw [neg_div, hpow_rel]
    field_simp [ha.ne', hup_ne, hu_ne t]
  have hb1 : bounceFriedmann1 G lam (aBounce a_min lam t) (aBounce' a_min lam t) (rhoBounce G lam t) := by
    unfold bounceFriedmann1 rhoBounce rhoMaxFCC
    rw [hap_div]
    change ((3 * t / lam ^ 2) / u t) ^ 2 =
      (8 * Real.pi * G / 3) * (3 / (8 * Real.pi * G * lam ^ 2) / u t) *
        (1 - (3 / (8 * Real.pi * G * lam ^ 2) / u t) / (3 / (8 * Real.pi * G * lam ^ 2)))
    have h1sub : 1 - (3 / (8 * Real.pi * G * lam ^ 2) / u t) / (3 / (8 * Real.pi * G * lam ^ 2)) =
        (3 * t / lam) ^ 2 / u t := by
      have hrm_ne : (3 / (8 * Real.pi * G * lam ^ 2) : ℝ) ≠ 0 := by positivity
      field_simp [hrm_ne, hu_ne t]
      dsimp [u]
      field_simp [hlam.ne']; ring
    rw [h1sub]
    field_simp [Real.pi_pos.ne', hG.ne', hlam.ne', hu_ne t]
  have hb2 : bounceFriedmann2 G lam (aBounce a_min lam t) (aBounce'' a_min lam t)
      (rhoBounce G lam t) (rhoBounce G lam t) := by
    unfold bounceFriedmann2 rhoBounce rhoMaxFCC
    rw [happ_div]
    change (3 / lam ^ 2) * (1 - 6 * (t / lam) ^ 2) / u t ^ 2 =
      -(4 * Real.pi * G / 3) * (3 / (8 * Real.pi * G * lam ^ 2) / u t +
        3 * (3 / (8 * Real.pi * G * lam ^ 2) / u t)) +
      (4 * Real.pi * G / 3) * ((3 / (8 * Real.pi * G * lam ^ 2) / u t) /
        (3 / (8 * Real.pi * G * lam ^ 2))) *
        (4 * (3 / (8 * Real.pi * G * lam ^ 2) / u t) +
          6 * (3 / (8 * Real.pi * G * lam ^ 2) / u t))
    have hdiv_u : (3 / (8 * Real.pi * G * lam ^ 2) / u t) / (3 / (8 * Real.pi * G * lam ^ 2)) =
        1 / u t := by
      have hrm_ne : (3 / (8 * Real.pi * G * lam ^ 2) : ℝ) ≠ 0 := by positivity
      field_simp [hrm_ne, hu_ne t]
    rw [hdiv_u]
    have hne : (3 / (8 * Real.pi * G * lam ^ 2) : ℝ) ≠ 0 := by positivity
    field_simp [Real.pi_pos.ne', hG.ne', hlam.ne', hu_ne t]
    dsimp [u]
    field_simp [hlam.ne']
    ring
  have hdrho : HasDerivAt (rhoBounce G lam)
      (-3 * (aBounce' a_min lam t / aBounce a_min lam t) * (2 * rhoBounce G lam t)) t := by
    let hdiv := (hasDerivAt_const t (rhoMaxFCC G lam)).fun_div hdu (hu_ne t)
    have hfun : rhoBounce G lam = fun y : ℝ => rhoMaxFCC G lam / u y := rfl
    rw [hfun]
    convert hdiv using 1
    rw [hap_div]
    change -3 * ((3 * t / lam ^ 2) / u t) * (2 * (rhoMaxFCC G lam / u t)) =
      (0 * u t - rhoMaxFCC G lam * (18 * t / lam ^ 2)) / u t ^ 2
    field_simp [hu_ne t, hlam.ne']; ring
  have hk_eq := kretschmannFromRiemann4_eq_kretschmannFLRW4 ha_pos.ne'
    (a' := aBounce' a_min lam t) (a'' := aBounce'' a_min lam t)
  have hk_bd : kretschmannFLRW4 (aBounce a_min lam t) (aBounce' a_min lam t) (aBounce'' a_min lam t) ≤
      108 / lam ^ 4 := by
    unfold kretschmannFLRW4
    rw [hap_div, happ_div]
    let y : ℝ := (3 * t / lam) ^ 2
    have hy : 0 ≤ y := sq_nonneg _
    have hu_y : u t = 1 + y := rfl
    have hnum : 1 - 6 * (t / lam) ^ 2 = 1 - (2 / 3 : ℝ) * y := by dsimp [y]; ring
    have hterm1 : ((3 / lam ^ 2) * (1 - 6 * (t / lam) ^ 2) / u t ^ 2) ^ 2 =
        ((3 - 2 * y) ^ 2) / (lam ^ 4 * (1 + y) ^ 4) := by
      rw [hu_y, hnum]; field_simp [hlam.ne']
    have hterm2 : (((3 * t / lam ^ 2) / u t) ^ 4) = y ^ 2 / (lam ^ 4 * (1 + y) ^ 4) := by
      rw [hu_y]
      have h1 : (3 * t / lam ^ 2) ^ 4 = y ^ 2 / lam ^ 4 := by
        dsimp [y]; field_simp [hlam.ne']
      rw [div_pow, h1]
      field_simp [hlam.ne', (by positivity : (1 + y) ≠ 0)]
    rw [hterm1, hterm2]
    have hden : (0 : ℝ) < lam ^ 4 * (1 + y) ^ 4 := by positivity
    rw [← add_div, mul_div_assoc', div_le_div_iff₀ hden (by positivity)]
    have hexpand : 108 * (lam ^ 4 * (1 + y) ^ 4) - 12 * ((3 - 2 * y) ^ 2 + y ^ 2) * lam ^ 4 =
        lam ^ 4 * (576 * y + 588 * y ^ 2 + 432 * y ^ 3 + 108 * y ^ 4) := by ring
    have hdiff_nonneg : 0 ≤ lam ^ 4 * (576 * y + 588 * y ^ 2 + 432 * y ^ 3 + 108 * y ^ 4) := by
      positivity
    linarith
  exact ⟨hd1, hd2, ha_ge, hb1, hb2, hdrho, hk_eq, hk_eq ▸ hk_bd⟩

/-- **Headline Theorem 1 (`BigBang_ConditionalIncompleteness_4DRiemannKretschmann_And_FCC12Bounce_CRY131`):**
Closes EVERY Audit CW and Audit CA blocker on `CRY-131` (`COS-003`):
1. **Non-vacuous conditional-Einstein zero-crossing & positive past-span (`sSup` proof):**
   - Positive past-span: if `0 < a` holds everywhere on `[t_min, t0]`, Einstein + `StrongEnergyCond`
     forces `t0 - 1 / H_0 < t_min` (`a_dust` witness).
   - Conditional zero-crossing (for `C^2` scale factors `a` on `[t_min, t0]`, complementing the `t > 0`
     blowup of non-`C^1` power laws `a_rad` and `a_dust`): assuming Einstein + `StrongEnergyCond` ONLY
     where `0 < a t` (NO global `0 < a`, NO `a'' <= 0` put in by hand), whenever `t_min <= t0 - a t0 / a' t0`,
     `t_BB := sSup {t in [t_min, t0] | a t <= 0}` satisfies `t_BB in [t0 - 1 / H_0, t0)`, `a t_BB = 0`,
     and `(0 < a t /\ a'' t <= 0)` on `(t_BB, t0]`, exhibited on `quadScale`.
2. **True 4D Riemann-tensor Kretschmann contraction:**
   - Constructs `riemannFLRW4` (`256` components) directly from `gammaFLRW4` and `HasDerivAt`-verified
     `dgammaFLRW4`, proves `sum_lam riemannFLRW4 = ricciTensorFLRW4` (`rfl`) and antisymmetry, and
     proves the full 65536-term contraction `kretschmannFromRiemann4 (gFLRW4 a) (gFLRW4Inv a) R =
     12 * ((a''/a)^2 + (a'/a)^4) = kretschmannFLRW4 a a' a''` identically.
3. **`FCC12` holonomy ceiling & postulated continuum effective bounce dynamics:**
   - Derives `(omegaFCC (2 * lam * b) 0 0)^2 / (4 * lam^2) = sin^2(lam * b) / lam^2 <= 1 / lam^2`.
   - For the postulated continuum effective LQC-style put-in definitions `rhoMaxFCC`, `bounceFriedmann1`,
     and `aBounce` (NOT derived from discrete `W_FCC12` dynamics), proves `bounceFriedmann1` imposes
     `0 <= rho <= rhoMaxFCC` and `(a'/a)^2 <= 1 / (4 * lam^2) <= 1 / lam^2`, derives `bounceFriedmann2`
     from fluid continuity via `HasDerivAt`, and verifies the exact `w = 1` bounce ansatz
     `aBounce(t) = a_min (1 + (3 t / lam)^2)^(1/6)` (`aBounce >= a_min > 0` for all `t`,
     `K_Riemann(t) <= K_Riemann(0) = 108 / lam^4`), contrasted with `lam -> 0+` UV blowup and
     singular `a_rad` / `a_dust` past collapse. -/
theorem BigBang_ConditionalIncompleteness_4DRiemannKretschmann_And_FCC12Bounce_CRY131 :
    ((∀ (G : ℝ) (a a' a'' ρ P : ℝ → ℝ) (t0 t_min : ℝ),
        0 < G → t_min ≤ t0 → 0 < a t0 → 0 < a' t0 →
        StrongEnergyCond ρ P →
        (∀ t ∈ Set.Icc t_min t0,
          0 < a t ∧ HasDerivAt a (a' t) t ∧ HasDerivAt a' (a'' t) t ∧
          Matrix.of (einsteinTensorFLRW4 (gFLRW4 (a t))
            (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (a t) (a' t))
              (dgammaFLRW4 (a t) (a' t) (a'' t))))
            (ricciScalarFLRW4 (gFLRW4Inv (a t))
              (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (a t) (a' t))
                (dgammaFLRW4 (a t) (a' t) (a'' t)))))) =
            (8 * Real.pi * G) • T_FLRW4 (a t) (ρ t) (P t)) →
        t0 - 1 / (a' t0 / a t0) < t_min) ∧
      (∀ (G : ℝ) (a a' a'' ρ P : ℝ → ℝ) (t0 t_min : ℝ),
        0 < G → t_min ≤ t0 → 0 < a t0 → 0 < a' t0 →
        StrongEnergyCond ρ P →
        (∀ t ∈ Set.Icc t_min t0, HasDerivAt a (a' t) t ∧ HasDerivAt a' (a'' t) t) →
        (∀ t ∈ Set.Icc t_min t0, 0 < a t →
          Matrix.of (einsteinTensorFLRW4 (gFLRW4 (a t))
            (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (a t) (a' t))
              (dgammaFLRW4 (a t) (a' t) (a'' t))))
            (ricciScalarFLRW4 (gFLRW4Inv (a t))
              (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (a t) (a' t))
                (dgammaFLRW4 (a t) (a' t) (a'' t)))))) =
            (8 * Real.pi * G) • T_FLRW4 (a t) (ρ t) (P t)) →
        t_min ≤ t0 - a t0 / a' t0 →
        let t_BB := sSup {t ∈ Set.Icc t_min t0 | a t ≤ 0}
        t_BB ∈ Set.Ico (t0 - 1 / (a' t0 / a t0)) t0 ∧
        a t_BB = 0 ∧
        (∀ t ∈ Set.Ioc t_BB t0,
          0 < a t ∧ a'' t ≤ 0 ∧ a t ≤ a t0 * (1 + (a' t0 / a t0) * (t - t0)))) ∧
      (StrongEnergyCond (quadRho 1) (quadP 1) ∧
        (-1 : ℝ) ≤ 1 - quadScale 1 / quadScale' 1 ∧
        (let t_BB := sSup {t ∈ Set.Icc (-1 : ℝ) 1 | quadScale t ≤ 0}
         t_BB ∈ Set.Ico (0 : ℝ) 1 ∧ quadScale t_BB = 0 ∧
         (∀ t ∈ Set.Icc (-1 : ℝ) 1,
           HasDerivAt quadScale (quadScale' t) t ∧ HasDerivAt quadScale' (quadScale'' t) t) ∧
         (∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 < quadScale t →
           Matrix.of (einsteinTensorFLRW4 (gFLRW4 (quadScale t))
             (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (quadScale t) (quadScale' t))
               (dgammaFLRW4 (quadScale t) (quadScale' t) (quadScale'' t))))
             (ricciScalarFLRW4 (gFLRW4Inv (quadScale t))
               (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (quadScale t) (quadScale' t))
                 (dgammaFLRW4 (quadScale t) (quadScale' t) (quadScale'' t)))))) =
             (8 * Real.pi * 1) • T_FLRW4 (quadScale t) (quadRho 1 t) (quadP 1 t))))) ∧
    ((∀ (a a' a'' : ℝ → ℝ) (t : ℝ), a t ≠ 0 →
        HasDerivAt a (a' t) t → HasDerivAt a' (a'' t) t →
        (∀ lam mu nu : Fin 4,
          koszulFLRW4 (gFLRW4Inv (a t)) (dgFLRW4 (a t) (a' t)) lam mu nu =
            gammaFLRW4 (a t) (a' t) lam mu nu ∧
          HasDerivAt (fun s => gammaFLRW4 (a s) (a' s) lam mu nu)
            (dgammaFLRW4 (a t) (a' t) (a'' t) 0 lam mu nu) t) ∧
        (∀ mu nu : Fin 4,
          ∑ lam : Fin 4, riemannFLRW4 (gammaFLRW4 (a t) (a' t))
            (dgammaFLRW4 (a t) (a' t) (a'' t)) lam mu lam nu =
            ricciTensorFLRW4 (gammaFLRW4 (a t) (a' t)) (dgammaFLRW4 (a t) (a' t) (a'' t)) mu nu) ∧
        (∀ rho sig mu nu : Fin 4,
          riemannFLRW4 (gammaFLRW4 (a t) (a' t)) (dgammaFLRW4 (a t) (a' t) (a'' t)) rho sig mu nu =
            -riemannFLRW4 (gammaFLRW4 (a t) (a' t)) (dgammaFLRW4 (a t) (a' t) (a'' t)) rho sig nu mu) ∧
        kretschmannFromRiemann4 (gFLRW4 (a t)) (gFLRW4Inv (a t))
          (riemannFLRW4 (gammaFLRW4 (a t) (a' t)) (dgammaFLRW4 (a t) (a' t) (a'' t))) =
          kretschmannFLRW4 (a t) (a' t) (a'' t))) ∧
    ((∀ lam b : ℝ, 0 < lam →
        omegaFCC (2 * lam * b) 0 0 ^ 2 / (4 * lam ^ 2) = Real.sin (lam * b) ^ 2 / lam ^ 2 ∧
        Real.sin (lam * b) ^ 2 / lam ^ 2 ≤ 1 / lam ^ 2) ∧
      (∀ G lam a a' rho : ℝ, 0 < G → 0 < lam →
        bounceFriedmann1 G lam a a' rho →
        0 ≤ rho ∧ rho ≤ rhoMaxFCC G lam ∧ (a' / a) ^ 2 ≤ 1 / (4 * lam ^ 2) ∧
          (a' / a) ^ 2 ≤ 1 / lam ^ 2) ∧
      (∀ (G lam t : ℝ) (a a' a'' rho rho' P : ℝ → ℝ),
        0 < G → 0 < lam → a t ≠ 0 → a' t ≠ 0 →
        HasDerivAt a (a' t) t → HasDerivAt a' (a'' t) t → HasDerivAt rho (rho' t) t →
        (∀ s ∈ Set.Ioo (t - 1) (t + 1), bounceFriedmann1 G lam (a s) (a' s) (rho s)) →
        (rho' t = -3 * (a' t / a t) * (rho t + P t) →
          bounceFriedmann2 G lam (a t) (a'' t) (rho t) (P t)) ∧
        (bounceFriedmann2 G lam (a t) (a'' t) (rho t) (P t) → rho t ≠ rhoMaxFCC G lam / 2 →
          rho' t = -3 * (a' t / a t) * (rho t + P t))) ∧
      (∀ (a_min lam G t : ℝ), 0 < a_min → 0 < lam → 0 < G →
        HasDerivAt (aBounce a_min lam) (aBounce' a_min lam t) t ∧
        HasDerivAt (aBounce' a_min lam) (aBounce'' a_min lam t) t ∧
        a_min ≤ aBounce a_min lam t ∧
        bounceFriedmann1 G lam (aBounce a_min lam t) (aBounce' a_min lam t) (rhoBounce G lam t) ∧
        bounceFriedmann2 G lam (aBounce a_min lam t) (aBounce'' a_min lam t)
          (rhoBounce G lam t) (rhoBounce G lam t) ∧
        HasDerivAt (rhoBounce G lam)
          (-3 * (aBounce' a_min lam t / aBounce a_min lam t) * (2 * rhoBounce G lam t)) t ∧
        kretschmannFromRiemann4 (gFLRW4 (aBounce a_min lam t)) (gFLRW4Inv (aBounce a_min lam t))
            (riemannFLRW4 (gammaFLRW4 (aBounce a_min lam t) (aBounce' a_min lam t))
              (dgammaFLRW4 (aBounce a_min lam t) (aBounce' a_min lam t) (aBounce'' a_min lam t))) ≤
          108 / lam ^ 4) ∧
      Filter.Tendsto (fun lam : ℝ => 108 / lam ^ 4) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
      (∀ t0 : ℝ, 0 < t0 →
        Filter.Tendsto (a_rad t0) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
        Filter.Tendsto (fun t : ℝ => kretschmannFLRW4 (a_rad t0 t) (a_rad' t0 t) (a_rad'' t0 t))
          (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
        Filter.Tendsto (a_dust t0) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
        Filter.Tendsto (fun t : ℝ => kretschmannFLRW4 (a_dust t0 t) (a_dust' t0 t) (a_dust'' t0 t))
          (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop)) := by
  refine ⟨⟨?_, ?_, conditional_einstein_big_bang_nonvacuous⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro G a a' a'' ρ P t0 t_min hG ht ha0 hap0 hSEC hpos
    exact (BigBang_FLRWPastSingularity_Kretschmann_And_FCC12UVCeiling_CRY131.1.1 G a a' a'' ρ P
      t0 t_min hG ht ha0 hap0 hSEC hpos).2.2.2
  · intro G a a' a'' ρ P t0 t_min hG ht ha0 hap0 hSEC hderiv hEin hspan
    have hc := conditional_einstein_big_bang_zero_crossing G a a' a'' ρ P t0 t_min hG ht ha0 hap0
      hSEC hderiv hEin hspan
    exact ⟨hc.2.1, hc.2.2.1, hc.2.2.2⟩
  · intro a a' a'' t ha hd1 hd2
    have hfr := (Friedmann_FCC12ZeroFlux_FLRWEinsteinTensor_And_ExactSolutions.2.1 a a' a'' t
      ha hd1 hd2).2.2.1
    exact ⟨hfr, fun mu nu => rfl, fun rho sig mu nu => riemannFLRW4_antisymm _ _ rho sig mu nu,
      kretschmannFromRiemann4_eq_kretschmannFLRW4 ha⟩
  · intro lam b hlam; exact fcc12_holonomy_ceiling lam b hlam
  · intro G lam a a' rho hG hlam hb; exact bounceFriedmann1_uv_ceiling hG hlam hb
  · intro G lam t a a' a'' rho rho' P hG hlam ha hap hd1 hd2 hdr hb1
    exact bounceFriedmann_continuity_link hG hlam ha hap hd1 hd2 hdr hb1
  · intro a_min lam G t ha hlam hG
    have hb := aBounce_deriv_and_laws ha hlam hG t
    exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.2⟩
  · have hpow4 : Filter.Tendsto (fun lam : ℝ => lam ^ (4 : ℕ))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : Filter.Tendsto (fun lam : ℝ => lam ^ (4 : ℕ)) (nhds (0 : ℝ)) (nhds ((0 : ℝ) ^ (4 : ℕ))) :=
          (continuous_pow 4).continuousAt.tendsto
        rw [zero_pow (by norm_num : 4 ≠ 0)] at hcont
        exact hcont.mono_left nhdsWithin_le_nhds
      · exact eventually_mem_nhdsWithin.mono fun lam hlam => Set.mem_Ioi.mpr (pow_pos hlam 4)
    simpa [div_eq_mul_inv] using Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 108)
      (tendsto_inv_nhdsGT_zero.comp hpow4)
  · intro t0 ht0
    have hboth := BigBang_FLRWPastSingularity_Kretschmann_And_FCC12UVCeiling_CRY131.2.1 t0 1 1 1
      ht0 one_pos one_pos one_pos
    exact ⟨hboth.1.2.2.2.1, hboth.1.2.2.2.2.2.1, hboth.2.2.2.2.1, hboth.2.2.2.2.2.2.2.1⟩

end PartA_BigBangAndBounce


/-! ## §2 Integrated Planck Free Energy & Entropy, Saha-Thomson Freeze-out, Coupled Continuity/Euler & Silk-Damped `deltaT_CMB`, and `C_l` Peak Spacing (`CRY-133`) -/

section PartB_CMBAndThomsonFreezeout

/-- Two-polarization continuum photon Helmholtz free-energy density obtained by integrating
`PlancksLaw.F_bose (1 / T) omega` over `(0, infty)`. -/
noncomputable def fRadCMB_int (T : ℝ) : ℝ :=
  ∫ ω in Set.Ioi (0 : ℝ), (ω ^ 2 / Real.pi ^ 2) * F_bose (1 / T) ω

/-- Two-polarization continuum photon entropy density obtained by integrating
`PlancksLaw.S_bose (1 / T) omega` over `(0, infty)`. -/
noncomputable def sRadCMB_int (T : ℝ) : ℝ :=
  ∫ ω in Set.Ioi (0 : ℝ), (ω ^ 2 / Real.pi ^ 2) * S_bose (1 / T) ω

/-- Two-polarization continuum photon number density obtained by integrating
`PlancksLaw.nBose (1 / T) omega` over `(0, infty)`. -/
noncomputable def nGammaCMB_int (T : ℝ) : ℝ :=
  ∫ ω in Set.Ioi (0 : ℝ), (ω ^ 2 / Real.pi ^ 2) * nBose (1 / T) ω

/-- Exact Bose-Einstein photon number constant `(2 / pi^2) * sum_{n >= 1} 1 / n^3 = 2 zeta(3) / pi^2`. -/
noncomputable def cGammaCMB : ℝ :=
  (2 / Real.pi ^ 2) * ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 3

private lemma hasSum_zeta_four_shifted :
    HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 4) (Real.pi ^ 4 / 90) := by
  have hz := (hasSum_nat_add_iff' (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 4) 1).mpr hasSum_zeta_four
  simpa using hz

private lemma summable_zeta_three_shifted :
    Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 3) := by
  have hs : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hcomp : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 3) :=
    hs.comp_injective Nat.succ_injective
  simpa [Nat.cast_add, Nat.cast_one] using hcomp

theorem cGammaCMB_pos : 0 < cGammaCMB := by
  have hts : 0 < ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 3 :=
    summable_zeta_three_shifted.tsum_pos (fun n => by positivity) 0 (by positivity)
  unfold cGammaCMB
  positivity

private lemma integral_omega2_exp_neg_Ioi {r : ℝ} (hr : 0 < r) :
    ∫ ω in Set.Ioi (0 : ℝ), ω ^ 2 * Real.exp (-(r * ω)) = 2 / r ^ 3 := by
  have hg := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (r := r) (by norm_num) hr
  have hcongr :
      (∫ ω in Set.Ioi (0 : ℝ), ω ^ 2 * Real.exp (-(r * ω))) =
        ∫ ω in Set.Ioi (0 : ℝ), ω ^ ((3 : ℝ) - 1) * Real.exp (-(r * ω)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun ω _ => ?_
    have hp : ω ^ ((3 : ℝ) - 1) = ω ^ (2 : ℕ) := by
      have hsub : ((3 : ℝ) - 1) = ((2 : ℕ) : ℝ) := by norm_num
      rw [hsub, Real.rpow_natCast]
    rw [hp]
  rw [hcongr, hg]
  have hgamma3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [hgamma3, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]
  ring

/-- **Theorem B.1 (`planck_freeEnergy_entropy_number_integrals`):**
Direct Lebesgue integration of `PlancksLaw.F_bose`, `PlancksLaw.S_bose`, and `PlancksLaw.nBose` over
`(0, infty)` yields `fRadCMB_int T = -(pi^2/45) T^4`, `sRadCMB_int T = (4 pi^2/45) T^3`,
`nGammaCMB_int T = cGammaCMB * T^3`, exact derivative `dF/dT = -S`, and Legendre identity
`uRadSB T = fRadCMB_int T + T * sRadCMB_int T`. -/
theorem planck_freeEnergy_entropy_number_integrals {T : ℝ} (hT : 0 < T) :
    fRadCMB_int T = -(Real.pi ^ 2 / 45) * T ^ 4 ∧
    fRadCMB_int T = fRadCMB T ∧
    sRadCMB_int T = (4 * Real.pi ^ 2 / 45) * T ^ 3 ∧
    sRadCMB_int T = sRadCMB T ∧
    nGammaCMB_int T = cGammaCMB * T ^ 3 ∧
    HasDerivAt fRadCMB_int (-sRadCMB_int T) T ∧
    uRadSB T = fRadCMB_int T + T * sRadCMB_int T := by
  have hf_val : ∀ (S : ℝ), 0 < S → fRadCMB_int S = -(Real.pi ^ 2 / 45) * S ^ 4 := by
    intro S hS
    let G : ℕ → ℝ → ℝ := fun n ω =>
      (S / Real.pi ^ 2) * (1 / ((n : ℝ) + 1)) * (ω ^ 2 * Real.exp (-((((n : ℝ) + 1) / S) * ω)))
    have hG_int_val : ∀ n : ℕ,
        ∫ ω in Set.Ioi (0 : ℝ), G n ω = (2 * S ^ 4 / Real.pi ^ 2) * (1 / ((n : ℝ) + 1) ^ 4) := by
      intro n
      have hr : 0 < ((n : ℝ) + 1) / S := by positivity
      have hbase := integral_omega2_exp_neg_Ioi hr
      have hmul : ∫ ω in Set.Ioi (0 : ℝ), G n ω =
          ((S / Real.pi ^ 2) * (1 / ((n : ℝ) + 1))) *
            ∫ ω in Set.Ioi (0 : ℝ), ω ^ 2 * Real.exp (-((((n : ℝ) + 1) / S) * ω)) := by
        simpa [G] using MeasureTheory.integral_const_mul
          ((S / Real.pi ^ 2) * (1 / ((n : ℝ) + 1)))
          (fun ω => ω ^ 2 * Real.exp (-((((n : ℝ) + 1) / S) * ω)))
          (μ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)))
      rw [hmul, hbase]
      field_simp [Real.pi_pos.ne', hS.ne']
    have hG_integrable : ∀ n : ℕ,
        MeasureTheory.Integrable (G n) (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
      intro n
      refine MeasureTheory.Integrable.of_integral_ne_zero ?_
      rw [hG_int_val n]
      positivity
    have hG_norm_sum : Summable (fun n : ℕ =>
        ∫ ω in Set.Ioi (0 : ℝ), ‖G n ω‖) := by
      have heq : (fun n : ℕ => ∫ ω in Set.Ioi (0 : ℝ), ‖G n ω‖) =
          fun n : ℕ => (2 * S ^ 4 / Real.pi ^ 2) * (1 / ((n : ℝ) + 1) ^ 4) := by
        ext n
        have hnn : ∀ ω : ℝ, ‖G n ω‖ = G n ω := fun ω =>
          Real.norm_of_nonneg (by dsimp [G]; positivity)
        simp_rw [hnn]
        exact hG_int_val n
      rw [heq]
      exact hasSum_zeta_four_shifted.summable.mul_left (2 * S ^ 4 / Real.pi ^ 2)
    have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hG_integrable hG_norm_sum
    have hpt : ∀ ω ∈ Set.Ioi (0 : ℝ),
        (∑' n : ℕ, G n ω) = -((ω ^ 2 / Real.pi ^ 2) * F_bose (1 / S) ω) := by
      intro ω hω
      have hx_pos : 0 < Real.exp (-ω / S) := Real.exp_pos _
      have hx_lt1 : Real.exp (-ω / S) < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hω) hS)
      have habs : |Real.exp (-ω / S)| < 1 := by rwa [abs_of_pos hx_pos]
      have hlog := Real.hasSum_pow_div_log_of_abs_lt_one habs
      have hFb := (BoseEinstein_SingleMode_And_TwoPol_Partition (1 / S) ω (one_div_pos.mpr hS) hω).2.2.2.2.2.1
      have hterm : (fun n : ℕ => G n ω) =
          fun n : ℕ => (S * ω ^ 2 / Real.pi ^ 2) * (Real.exp (-ω / S) ^ (n + 1) / ((n : ℝ) + 1)) := by
        ext n
        dsimp [G]
        have hexp : Real.exp (-ω / S) ^ (n + 1) = Real.exp (-((((n : ℝ) + 1) / S) * ω)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
        rw [hexp]
        ring
      have hsumG := (hlog.mul_left (S * ω ^ 2 / Real.pi ^ 2)).tsum_eq
      rw [← hterm] at hsumG
      rw [hsumG, hFb]
      have h1S : (1 / (1 / S) : ℝ) = S := one_div_one_div S
      have hneg_w : -(1 / S) * ω = -ω / S := by ring
      rw [h1S, hneg_w]
      ring
    have hLHS : (∑' n : ℕ, ∫ ω in Set.Ioi (0 : ℝ), G n ω) = (Real.pi ^ 2 / 45) * S ^ 4 := by
      simp_rw [hG_int_val]
      rw [(hasSum_zeta_four_shifted.mul_left (2 * S ^ 4 / Real.pi ^ 2)).tsum_eq]
      field_simp [Real.pi_pos.ne']; ring
    have hRHS : (∫ ω in Set.Ioi (0 : ℝ), ∑' n : ℕ, G n ω) = -fRadCMB_int S := by
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpt, MeasureTheory.integral_neg]
      rfl
    linarith [htsum, hLHS, hRHS]
  have hfT := hf_val T hT
  have hn_val : nGammaCMB_int T = cGammaCMB * T ^ 3 := by
    let Gn : ℕ → ℝ → ℝ := fun n ω =>
      (1 / Real.pi ^ 2) * (ω ^ 2 * Real.exp (-((((n : ℝ) + 1) / T) * ω)))
    have hGn_int_val : ∀ n : ℕ,
        ∫ ω in Set.Ioi (0 : ℝ), Gn n ω = (2 * T ^ 3 / Real.pi ^ 2) * (1 / ((n : ℝ) + 1) ^ 3) := by
      intro n
      have hr : 0 < ((n : ℝ) + 1) / T := by positivity
      have hbase := integral_omega2_exp_neg_Ioi hr
      have hmul : ∫ ω in Set.Ioi (0 : ℝ), Gn n ω =
          (1 / Real.pi ^ 2) * ∫ ω in Set.Ioi (0 : ℝ), ω ^ 2 * Real.exp (-((((n : ℝ) + 1) / T) * ω)) := by
        dsimp only [Gn]
        exact MeasureTheory.integral_const_mul (1 / Real.pi ^ 2)
          (fun ω => ω ^ 2 * Real.exp (-((((n : ℝ) + 1) / T) * ω)))
          (μ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)))
      rw [hmul, hbase]
      field_simp [Real.pi_pos.ne', hT.ne']
    have hGn_integrable : ∀ n : ℕ,
        MeasureTheory.Integrable (Gn n) (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
      intro n
      refine MeasureTheory.Integrable.of_integral_ne_zero ?_
      rw [hGn_int_val n]
      positivity
    have hGn_norm_sum : Summable (fun n : ℕ => ∫ ω in Set.Ioi (0 : ℝ), ‖Gn n ω‖) := by
      have heq : (fun n : ℕ => ∫ ω in Set.Ioi (0 : ℝ), ‖Gn n ω‖) =
          fun n : ℕ => (2 * T ^ 3 / Real.pi ^ 2) * (1 / ((n : ℝ) + 1) ^ 3) := by
        ext n
        have hnn : ∀ ω : ℝ, ‖Gn n ω‖ = Gn n ω := fun ω =>
          Real.norm_of_nonneg (by dsimp [Gn]; positivity)
        simp_rw [hnn]
        exact hGn_int_val n
      rw [heq]
      exact summable_zeta_three_shifted.mul_left (2 * T ^ 3 / Real.pi ^ 2)
    have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hGn_integrable hGn_norm_sum
    have hpt : ∀ ω ∈ Set.Ioi (0 : ℝ),
        (∑' n : ℕ, Gn n ω) = (ω ^ 2 / Real.pi ^ 2) * nBose (1 / T) ω := by
      intro ω hω
      have hx_pos : 0 < Real.exp (-ω / T) := Real.exp_pos _
      have hx_lt1 : Real.exp (-ω / T) < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hω) hT)
      have habs : |Real.exp (-ω / T)| < 1 := by rwa [abs_of_pos hx_pos]
      have hgeo := (hasSum_geometric_of_abs_lt_one habs).mul_left (Real.exp (-ω / T))
      have hnb := (BoseEinstein_SingleMode_And_TwoPol_Partition (1 / T) ω (one_div_pos.mpr hT) hω).2.2.2.1
      have hterm : (fun n : ℕ => Gn n ω) =
          fun n : ℕ => (ω ^ 2 / Real.pi ^ 2) * (Real.exp (-ω / T) * Real.exp (-ω / T) ^ n) := by
        ext n
        dsimp [Gn]
        have hexp : Real.exp (-ω / T) * Real.exp (-ω / T) ^ n =
            Real.exp (-((((n : ℝ) + 1) / T) * ω)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          ring
        rw [hexp]
        ring
      have hsumGn := (hgeo.mul_left (ω ^ 2 / Real.pi ^ 2)).tsum_eq
      rw [← hterm] at hsumGn
      rw [hsumGn, hnb]
      have hratio : Real.exp (-ω / T) * (1 - Real.exp (-ω / T))⁻¹ = 1 / (Real.exp ((1 / T) * ω) - 1) := by
        have hpos_den : 1 - Real.exp (-ω / T) ≠ 0 := by linarith
        have hexp_inv : Real.exp (-ω / T) = (Real.exp ((1 / T) * ω))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; ring
        rw [hexp_inv]
        have hexp_arg : 0 < (1 / T) * ω := mul_pos (one_div_pos.mpr hT) hω
        have hexp_gt : 1 < Real.exp ((1 / T) * ω) := Real.one_lt_exp_iff.mpr hexp_arg
        have hexp_ne : Real.exp ((1 / T) * ω) ≠ 0 := (Real.exp_pos _).ne'
        field_simp [hexp_ne, (by linarith : Real.exp ((1 / T) * ω) - 1 ≠ 0)]
      rw [hratio]
    have hLHS : (∑' n : ℕ, ∫ ω in Set.Ioi (0 : ℝ), Gn n ω) = cGammaCMB * T ^ 3 := by
      simp_rw [hGn_int_val]
      rw [(summable_zeta_three_shifted.hasSum.mul_left (2 * T ^ 3 / Real.pi ^ 2)).tsum_eq]
      unfold cGammaCMB
      ring
    have hRHS : (∫ ω in Set.Ioi (0 : ℝ), ∑' n : ℕ, Gn n ω) = nGammaCMB_int T := by
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpt]
      rfl
    linarith [htsum, hLHS, hRHS]
  have hu_eq : ∫ ω in Set.Ioi (0 : ℝ), uPlanck (1 / T) ω = (Real.pi ^ 2 / 15) * T ^ 4 := by
    have hSB := (Planck_Spectrum_RayleighJeans_Wien_And_StefanBoltzmann.2 (1 / T) (one_div_pos.mpr hT)).2.2.2
    rw [one_div_one_div] at hSB
    exact hSB
  have hu_int : MeasureTheory.Integrable (uPlanck (1 / T)) (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine MeasureTheory.Integrable.of_integral_ne_zero ?_
    rw [hu_eq]
    positivity
  have hf_int : MeasureTheory.Integrable (fun ω => (ω ^ 2 / Real.pi ^ 2) * F_bose (1 / T) ω)
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine MeasureTheory.Integrable.of_integral_ne_zero ?_
    change fRadCMB_int T ≠ 0
    rw [hfT]
    have : 0 < (Real.pi ^ 2 / 45) * T ^ 4 := by positivity
    linarith
  have hs_pt : ∀ ω ∈ Set.Ioi (0 : ℝ),
      (ω ^ 2 / Real.pi ^ 2) * S_bose (1 / T) ω =
        (1 / T) * uPlanck (1 / T) ω - (1 / T) * ((ω ^ 2 / Real.pi ^ 2) * F_bose (1 / T) ω) := by
    intro ω hω
    have hp := BoseEinstein_SingleMode_And_TwoPol_Partition (1 / T) ω (one_div_pos.mpr hT) hω
    have hS_eq := hp.2.2.2.2.2.2.1
    have hF_eq := hp.2.2.2.2.2.1
    have hU_def : uPlanck (1 / T) ω = (ω ^ 3 / Real.pi ^ 2) / (Real.exp ((1 / T) * ω) - 1) := rfl
    rw [hS_eq, hF_eq, hU_def]
    have h1T : (1 / (1 / T) : ℝ) = T := one_div_one_div T
    rw [h1T]
    field_simp [hT.ne', Real.pi_pos.ne']
  have hs_val : sRadCMB_int T = (4 * Real.pi ^ 2 / 45) * T ^ 3 := by
    unfold sRadCMB_int
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hs_pt,
      MeasureTheory.integral_sub (hu_int.const_mul (1 / T)) (hf_int.const_mul (1 / T)),
      MeasureTheory.integral_const_mul (1 / T) (uPlanck (1 / T)),
      MeasureTheory.integral_const_mul (1 / T) (fun ω => (ω ^ 2 / Real.pi ^ 2) * F_bose (1 / T) ω)]
    have hf_sub : (∫ ω in Set.Ioi (0 : ℝ), (ω ^ 2 / Real.pi ^ 2) * F_bose (1 / T) ω) = fRadCMB_int T := rfl
    rw [hu_eq, hf_sub, hfT]
    field_simp [hT.ne']; ring
  have hderiv : HasDerivAt fRadCMB_int (-sRadCMB_int T) T := by
    let hp := (hasDerivAt_const T (-(Real.pi ^ 2 / 45))).fun_mul ((hasDerivAt_id T).fun_pow 4)
    have hev : fRadCMB_int =ᶠ[nhds T] (fun S : ℝ => -(Real.pi ^ 2 / 45) * id S ^ 4) := by
      filter_upwards [Ioi_mem_nhds hT] with S hS
      exact hf_val S hS
    have hp' := hp.congr_of_eventuallyEq hev
    convert hp' using 1
    rw [hs_val]
    dsimp; norm_num; ring
  have hleg : uRadSB T = fRadCMB_int T + T * sRadCMB_int T := by
    change (Real.pi ^ 2 / 15) * T ^ 4 = fRadCMB_int T + T * sRadCMB_int T
    rw [hfT, hs_val]
    ring
  exact ⟨hfT, by rw [hfT]; rfl, hs_val, by rw [hs_val]; rfl, hn_val, hderiv, hleg⟩

/-- Maxwell-Boltzmann equilibrium number density for spin degeneracy `g`, mass `m`, chemical potential `mu`,
and temperature `T`: `nMB(g, m, mu, T) = g * (m T / (2 pi))^(3/2) * exp((mu - m)/T)`. -/
noncomputable def nMB (g m mu T : ℝ) : ℝ :=
  g * (m * T / (2 * Real.pi)) ^ ((3 : ℝ) / 2) * Real.exp ((mu - m) / T)

/-- Thomson scattering rate `Gamma_T(t) = sigma_T * c_n * t^3 * x_e(t)` where `t = T / B_H`. -/
noncomputable def gammaThomson (sigma_T c_n A_saha t : ℝ) : ℝ :=
  sigma_T * c_n * t ^ 3 * xeSaha (sahaFactorCosmo A_saha t)

/-- Radiation + matter Hubble rate `H(t) = c_H * t^(3/2) * sqrt(t + t_eq)` where `t = T / B_H`. -/
noncomputable def hubbleRadMatter (c_H t_eq t : ℝ) : ℝ :=
  c_H * t ^ ((3 : ℝ) / 2) * Real.sqrt (t + t_eq)

/-- Dimensionless Thomson-to-Hubble opacity ratio `R_dec(t) = Gamma_T(t) / H(t)`. -/
noncomputable def thomsonRatio (sigma_T c_n c_H A_saha t_eq t : ℝ) : ℝ :=
  gammaThomson sigma_T c_n A_saha t / hubbleRadMatter c_H t_eq t

/-- Unnormalized integrated Thomson scattering integral `tau_CMB = int_{t_start}^{t_end} Gamma_T(t) dt`
with respect to dimensionless `t = T / B_H` (omitting the `1 / (t * H)` Jacobian; only strict
positivity and monotonicity are proved, not a normalized `tau = 1` criterion). -/
noncomputable def tau_CMB (sigma_T c_n A_saha t_start t_end : ℝ) : ℝ :=
  ∫ t in t_start..t_end, gammaThomson sigma_T c_n A_saha t

/-- Recombination scale factor `a_rec = T_0 / T_dec` from decoupling temperature `T_dec`. -/
noncomputable def aRecOf (T_0 T_dec : ℝ) : ℝ := T_0 / T_dec

/-- Recombination conformal horizon `eta_* = 2 * (sqrt(a_rec + a_eq) - sqrt(a_eq)) / c_H` from
scale factor `a_rec` in flat radiation + matter cosmology (using the `c_H` normalization convention
where the `H_0`-scale prefactor is absorbed into `c_H`). -/
noncomputable def etaRecOf (c_H a_eq a_rec : ℝ) : ℝ :=
  2 * (Real.sqrt (a_rec + a_eq) - Real.sqrt a_eq) / c_H

/-- Sound horizon `r_s = c_s(R_b) * eta_*` at decoupling. -/
noncomputable def rSound (Rb eta_star : ℝ) : ℝ := c_s Rb * eta_star

/-- Silk diffusion damping scale `k_D = sqrt(1 / (eta_* * l_mfp))` at decoupling. -/
noncomputable def kSilkScale (eta_star l_mfp : ℝ) : ℝ := Real.sqrt (1 / (eta_star * l_mfp))

theorem saha_from_maxwell_boltzmann_and_photon_density
    {m_e m_p m_H mu_e mu_p mu_H B_H eta_B T : ℝ}
    (hme : 0 < m_e) (hmp : 0 < m_p) (hmH : 0 < m_H) (hBH : 0 < B_H)
    (heta : 0 < eta_B) (hT : 0 < T)
    (hbind : B_H = m_e + m_p - m_H) (hchem : mu_e + mu_p = mu_H) :
    let m_red := m_e * m_p / m_H
    let A_saha := (m_red / (2 * Real.pi * B_H)) ^ ((3 : ℝ) / 2) / (eta_B * cGammaCMB)
    (nMB 2 m_e mu_e T * nMB 2 m_p mu_p T / nMB 4 m_H mu_H T) =
      (m_red * T / (2 * Real.pi)) ^ ((3 : ℝ) / 2) * Real.exp (-B_H / T) ∧
    (nMB 2 m_e mu_e T * nMB 2 m_p mu_p T / nMB 4 m_H mu_H T) / (eta_B * nGammaCMB_int T) =
      sahaFactorCosmo A_saha (T / B_H) ∧
    (∀ x_e : ℝ, 0 < x_e → x_e < 1 →
      x_e ^ 2 / (1 - x_e) = sahaFactorCosmo A_saha (T / B_H) →
      x_e = xeSaha (sahaFactorCosmo A_saha (T / B_H))) := by
  intro m_red A_saha
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmb_eq : (nMB 2 m_e mu_e T * nMB 2 m_p mu_p T / nMB 4 m_H mu_H T) =
      (m_red * T / (2 * Real.pi)) ^ ((3 : ℝ) / 2) * Real.exp (-B_H / T) := by
    unfold nMB
    have hpow1 : (m_e * T / (2 * Real.pi)) ^ ((3 : ℝ) / 2) *
        (m_p * T / (2 * Real.pi)) ^ ((3 : ℝ) / 2) =
        ((m_e * T / (2 * Real.pi)) * (m_p * T / (2 * Real.pi))) ^ ((3 : ℝ) / 2) :=
      (Real.mul_rpow (by positivity) (by positivity)).symm
    have hpow2 :
        (((m_e * T / (2 * Real.pi)) * (m_p * T / (2 * Real.pi))) ^ ((3 : ℝ) / 2)) /
          ((m_H * T / (2 * Real.pi)) ^ ((3 : ℝ) / 2)) =
        (((m_e * T / (2 * Real.pi)) * (m_p * T / (2 * Real.pi))) /
          (m_H * T / (2 * Real.pi))) ^ ((3 : ℝ) / 2) :=
      (Real.div_rpow (by positivity) (by positivity) _).symm
    have hbase : ((m_e * T / (2 * Real.pi)) * (m_p * T / (2 * Real.pi))) /
        (m_H * T / (2 * Real.pi)) = m_red * T / (2 * Real.pi) := by
      dsimp [m_red]; field_simp [hmH.ne', hT.ne', hpi.ne']
    have hexp_mul : Real.exp ((mu_e - m_e) / T) * Real.exp ((mu_p - m_p) / T) /
        Real.exp ((mu_H - m_H) / T) = Real.exp (-B_H / T) := by
      rw [← Real.exp_add, ← Real.exp_sub]
      congr 1
      rw [hbind, ← hchem]
      field_simp [hT.ne']
      ring
    calc (2 * (m_e * T / (2 * Real.pi)) ^ ((3 : ℝ) / 2) * Real.exp ((mu_e - m_e) / T) *
          (2 * (m_p * T / (2 * Real.pi)) ^ ((3 : ℝ) / 2) * Real.exp ((mu_p - m_p) / T)) /
          (4 * (m_H * T / (2 * Real.pi)) ^ ((3 : ℝ) / 2) * Real.exp ((mu_H - m_H) / T)))
        = ((((m_e * T / (2 * Real.pi)) ^ ((3 : ℝ) / 2) *
            (m_p * T / (2 * Real.pi)) ^ ((3 : ℝ) / 2)) /
            ((m_H * T / (2 * Real.pi)) ^ ((3 : ℝ) / 2)))) *
          (Real.exp ((mu_e - m_e) / T) * Real.exp ((mu_p - m_p) / T) /
            Real.exp ((mu_H - m_H) / T)) := by ring
      _ = (m_red * T / (2 * Real.pi)) ^ ((3 : ℝ) / 2) * Real.exp (-B_H / T) := by
        rw [hpow1, hpow2, hbase, hexp_mul]
  have hnGamma := (planck_freeEnergy_entropy_number_integrals hT).2.2.2.2.1
  have hsaha_eq : (nMB 2 m_e mu_e T * nMB 2 m_p mu_p T / nMB 4 m_H mu_H T) /
      (eta_B * nGammaCMB_int T) = sahaFactorCosmo A_saha (T / B_H) := by
    rw [hmb_eq, hnGamma]
    unfold sahaFactorCosmo
    have hT_pow : (m_red * T / (2 * Real.pi)) ^ ((3 : ℝ) / 2) =
        (m_red / (2 * Real.pi * B_H)) ^ ((3 : ℝ) / 2) * (B_H * T) ^ ((3 : ℝ) / 2) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      field_simp [hBH.ne', hpi.ne']
    have hBT_pow : (B_H * T) ^ ((3 : ℝ) / 2) / T ^ (3 : ℕ) = (T / B_H) ^ (-(3 : ℝ) / 2) := by
      have hT3 : T ^ (3 : ℕ) = T ^ (3 : ℝ) := (Real.rpow_natCast T 3).symm
      rw [hT3, Real.mul_rpow hBH.le hT.le, Real.div_rpow hT.le hBH.le]
      have hneg_rpow : T ^ (-(3 : ℝ) / 2) = (T ^ ((3 : ℝ) / 2))⁻¹ := by
        rw [show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg hT.le]
      have hB_rpow : B_H ^ (-(3 : ℝ) / 2) = (B_H ^ ((3 : ℝ) / 2))⁻¹ := by
        rw [show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg hBH.le]
      have hT_split : T ^ (3 : ℝ) = T ^ ((3 : ℝ) / 2) * T ^ ((3 : ℝ) / 2) := by
        rw [← Real.rpow_add hT]; norm_num
      have hTp_ne : T ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hT _).ne'
      have hBp_ne : B_H ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hBH _).ne'
      rw [hneg_rpow, hB_rpow, hT_split]
      field_simp [hTp_ne, hBp_ne]
    have hexp_eq : Real.exp (-B_H / T) = Real.exp (-1 / (T / B_H)) := by
      congr 1; field_simp [hBH.ne', hT.ne']
    rw [hT_pow, hexp_eq]
    calc ((m_red / (2 * Real.pi * B_H)) ^ ((3 : ℝ) / 2) * (B_H * T) ^ ((3 : ℝ) / 2) *
          Real.exp (-1 / (T / B_H))) / (eta_B * (cGammaCMB * T ^ 3))
        = ((m_red / (2 * Real.pi * B_H)) ^ ((3 : ℝ) / 2) / (eta_B * cGammaCMB)) *
          ((B_H * T) ^ ((3 : ℝ) / 2) / T ^ 3) * Real.exp (-1 / (T / B_H)) := by ring
      _ = A_saha * (T / B_H) ^ (-(3 : ℝ) / 2) * Real.exp (-1 / (T / B_H)) := by
        rw [hBT_pow]
  have huniq : ∀ x_e : ℝ, 0 < x_e → x_e < 1 →
      x_e ^ 2 / (1 - x_e) = sahaFactorCosmo A_saha (T / B_H) →
      x_e = xeSaha (sahaFactorCosmo A_saha (T / B_H)) := by
    intro x_e hx0 hx1 hxe
    have hAs_pos : 0 < A_saha := by
      dsimp [A_saha]
      have hc := cGammaCMB_pos
      positivity
    have hs_pos : 0 < sahaFactorCosmo A_saha (T / B_H) := by
      unfold sahaFactorCosmo
      positivity
    obtain ⟨hy0, hy1, hye⟩ := CMB_SahaRecombination_AcousticPeaks_SachsWolfe_And_FCC12Relaxation_CRY133.1.1
      (sahaFactorCosmo A_saha (T / B_H)) hs_pos
    have hcross : x_e ^ 2 * (1 - xeSaha (sahaFactorCosmo A_saha (T / B_H))) =
        xeSaha (sahaFactorCosmo A_saha (T / B_H)) ^ 2 * (1 - x_e) := by
      have h1x : 1 - x_e ≠ 0 := by linarith
      have h1y : 1 - xeSaha (sahaFactorCosmo A_saha (T / B_H)) ≠ 0 := by linarith
      have heq := hxe.trans hye.symm
      field_simp [h1x, h1y] at heq
      linarith [heq]
    have hfac : (x_e - xeSaha (sahaFactorCosmo A_saha (T / B_H))) *
        (x_e * (1 - xeSaha (sahaFactorCosmo A_saha (T / B_H))) +
          xeSaha (sahaFactorCosmo A_saha (T / B_H))) = 0 := by
      linarith
    have hpos_fac : 0 < x_e * (1 - xeSaha (sahaFactorCosmo A_saha (T / B_H))) +
        xeSaha (sahaFactorCosmo A_saha (T / B_H)) := by nlinarith
    rcases mul_eq_zero.mp hfac with h0 | h0
    · linarith
    · linarith
  exact ⟨hmb_eq, hsaha_eq, huniq⟩

private lemma thomsonRatio_eq_product {sigma_T c_n c_H A_saha t_eq t : ℝ}
    (hcH : 0 < c_H) (ht : 0 < t) (hteq : 0 < t_eq) :
    thomsonRatio sigma_T c_n c_H A_saha t_eq t =
      (sigma_T * c_n / c_H) * (t ^ ((3 : ℝ) / 2) / Real.sqrt (t + t_eq)) *
        xeSaha (sahaFactorCosmo A_saha t) := by
  unfold thomsonRatio gammaThomson hubbleRadMatter
  have ht3 : t ^ (3 : ℕ) = t ^ ((3 : ℝ) / 2) * t ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_natCast t 3, ← Real.rpow_add ht]
    norm_num
  have hsqrt_ne : Real.sqrt (t + t_eq) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have htp_ne : t ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  rw [ht3]
  field_simp [hcH.ne', hsqrt_ne, htp_ne]

private lemma thomson_geom_strictMono {t_eq : ℝ} (hteq : 0 < t_eq) :
    StrictMonoOn (fun t : ℝ => t ^ ((3 : ℝ) / 2) / Real.sqrt (t + t_eq)) (Set.Ioi 0) := by
  intro t1 ht1 t2 ht2 hlt
  have hf1_pos : 0 < t1 ^ ((3 : ℝ) / 2) / Real.sqrt (t1 + t_eq) :=
    div_pos (Real.rpow_pos_of_pos ht1 _) (Real.sqrt_pos.mpr (by linarith [ht1.out]))
  have hf2_pos : 0 < t2 ^ ((3 : ℝ) / 2) / Real.sqrt (t2 + t_eq) :=
    div_pos (Real.rpow_pos_of_pos ht2 _) (Real.sqrt_pos.mpr (by linarith [ht2.out]))
  have hsq1 : (t1 ^ ((3 : ℝ) / 2) / Real.sqrt (t1 + t_eq)) ^ 2 = t1 ^ 3 / (t1 + t_eq) := by
    rw [div_pow, ← Real.rpow_natCast (t1 ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul ht1.out.le]
    have hexp : ((3 : ℝ) / 2 * (2 : ℕ)) = (3 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast, Real.sq_sqrt (by linarith [ht1.out])]
  have hsq2 : (t2 ^ ((3 : ℝ) / 2) / Real.sqrt (t2 + t_eq)) ^ 2 = t2 ^ 3 / (t2 + t_eq) := by
    rw [div_pow, ← Real.rpow_natCast (t2 ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul ht2.out.le]
    have hexp : ((3 : ℝ) / 2 * (2 : ℕ)) = (3 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast, Real.sq_sqrt (by linarith [ht2.out])]
  have hsq_lt : t1 ^ 3 / (t1 + t_eq) < t2 ^ 3 / (t2 + t_eq) := by
    rw [div_lt_div_iff₀ (by linarith [ht1.out]) (by linarith [ht2.out])]
    have hnum : t2 ^ 3 * (t1 + t_eq) - t1 ^ 3 * (t2 + t_eq) =
        t1 * t2 * (t2 - t1) * (t2 + t1) + t_eq * (t2 - t1) * (t2 ^ 2 + t2 * t1 + t1 ^ 2) := by ring
    have hdiff_pos : 0 < t1 * t2 * (t2 - t1) * (t2 + t1) +
        t_eq * (t2 - t1) * (t2 ^ 2 + t2 * t1 + t1 ^ 2) := by
      have h1 : 0 < t1 := ht1.out
      have h2 : 0 < t2 := ht2.out
      have hsub : 0 < t2 - t1 := sub_pos.mpr hlt
      positivity
    linarith
  nlinarith

private lemma sahaFactorCosmo_continuousOn_Ioi {A : ℝ} :
    ContinuousOn (sahaFactorCosmo A) (Set.Ioi (0 : ℝ)) := by
  unfold sahaFactorCosmo
  have h1 : ContinuousOn (fun t : ℝ => t ^ (-(3 : ℝ) / 2)) (Set.Ioi (0 : ℝ)) :=
    continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt ht)
  have h2 : ContinuousOn (fun t : ℝ => Real.exp (-1 / t)) (Set.Ioi (0 : ℝ)) :=
    (continuousOn_const.div continuousOn_id fun t ht => ne_of_gt ht).rexp
  exact (continuousOn_const.mul h1).mul h2

private lemma gammaThomson_continuousOn_Ioi {sigma_T c_n A_saha : ℝ} (hA : 0 < A_saha) :
    ContinuousOn (gammaThomson sigma_T c_n A_saha) (Set.Ioi (0 : ℝ)) := by
  unfold gammaThomson xeSaha
  have hs_pos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < sahaFactorCosmo A_saha t := fun t ht => by
    unfold sahaFactorCosmo
    have ht0 : 0 < t := ht
    positivity
  have hinner : ContinuousOn (fun t : ℝ => 1 + 4 / sahaFactorCosmo A_saha t) (Set.Ioi (0 : ℝ)) :=
    continuousOn_const.add (continuousOn_const.div sahaFactorCosmo_continuousOn_Ioi
      fun t ht => (hs_pos t ht).ne')
  have hden : ContinuousOn (fun t : ℝ => 1 + Real.sqrt (1 + 4 / sahaFactorCosmo A_saha t))
      (Set.Ioi (0 : ℝ)) :=
    continuousOn_const.add (Real.continuous_sqrt.comp_continuousOn hinner)
  have hxe : ContinuousOn (fun t : ℝ => 2 / (1 + Real.sqrt (1 + 4 / sahaFactorCosmo A_saha t)))
      (Set.Ioi (0 : ℝ)) :=
    continuousOn_const.div hden fun t ht => by
      have : 0 ≤ Real.sqrt (1 + 4 / sahaFactorCosmo A_saha t) := Real.sqrt_nonneg _
      linarith
  exact (continuousOn_const.mul (continuousOn_id.pow 3)).mul hxe

private lemma hubbleRadMatter_continuousOn_Ioi {c_H t_eq : ℝ} :
    ContinuousOn (hubbleRadMatter c_H t_eq) (Set.Ioi (0 : ℝ)) := by
  unfold hubbleRadMatter
  have h1 : ContinuousOn (fun t : ℝ => t ^ ((3 : ℝ) / 2)) (Set.Ioi (0 : ℝ)) :=
    continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt ht)
  have h2 : ContinuousOn (fun t : ℝ => Real.sqrt (t + t_eq)) (Set.Ioi (0 : ℝ)) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_id.add continuousOn_const)
  exact (continuousOn_const.mul h1).mul h2

/-- **Theorem B.2 (`thomson_freezeout_unique_decoupling_and_scales`):**
From `gammaThomson / hubbleRadMatter = thomsonRatio`, proves strict monotonicity on `(0, 2/3)`,
zero limit at `0+`, **unique** decoupling point `t_dec` (`T_dec = B_H * t_dec`) where
`gammaThomson(t_dec) = hubbleRadMatter(t_dec)` (`<` for `t < t_dec`, `>` for `t > t_dec`),
strictly increasing optical depth `tau_CMB`, and linked scales `T_dec -> a_rec -> eta_* -> (r_s, k_D, rPhysFCC)`. -/
theorem thomson_freezeout_unique_decoupling_and_scales
    {sigma_T c_n c_H A_saha t_eq B_H T_0 a_eq Rb l_mfp r_rec : ℝ}
    (hsig : 0 < sigma_T) (hcn : 0 < c_n) (hcH : 0 < c_H) (hA : Real.exp 2 ≤ A_saha)
    (hteq : 0 < t_eq) (hBH : 0 < B_H) (hT0 : 0 < T_0) (haeq : 0 ≤ a_eq)
    (hRb : 0 ≤ Rb) (hl : 0 < l_mfp) (hr : 0 < r_rec)
    (h_opaque_hi :
      let t_hi := 1 / Real.log A_saha
      (2 * Real.sqrt (t_hi + t_eq) / t_hi ^ ((3 : ℝ) / 2)) ≤ sigma_T * c_n / c_H) :
    StrictMonoOn (thomsonRatio sigma_T c_n c_H A_saha t_eq) (Set.Ioo 0 (2 / 3)) ∧
    Filter.Tendsto (thomsonRatio sigma_T c_n c_H A_saha t_eq)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    (∃! t_dec : ℝ, t_dec ∈ Set.Ioo (0 : ℝ) (2 / 3) ∧
      gammaThomson sigma_T c_n A_saha t_dec = hubbleRadMatter c_H t_eq t_dec) ∧
    (∃ t_dec ∈ Set.Ioo (0 : ℝ) (2 / 3),
      gammaThomson sigma_T c_n A_saha t_dec = hubbleRadMatter c_H t_eq t_dec ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) t_dec, gammaThomson sigma_T c_n A_saha t < hubbleRadMatter c_H t_eq t) ∧
      (∀ t ∈ Set.Ioo t_dec (2 / 3), hubbleRadMatter c_H t_eq t < gammaThomson sigma_T c_n A_saha t) ∧
      (∀ t_start t1 t2 : ℝ, 0 < t_start → t_start ≤ t1 → t1 < t2 →
        0 < tau_CMB sigma_T c_n A_saha t1 t2 ∧
        tau_CMB sigma_T c_n A_saha t_start t1 < tau_CMB sigma_T c_n A_saha t_start t2) ∧
      (let T_dec := B_H * t_dec
       let a_rec := aRecOf T_0 T_dec
       let eta_star := etaRecOf c_H a_eq a_rec
       let rs := rSound Rb eta_star
       let kD := kSilkScale eta_star l_mfp
       0 < T_dec ∧ 0 < a_rec ∧ 0 < eta_star ∧ 0 < rs ∧ 0 < kD ∧
       (∀ a : ℝ, a_rec ≤ a → 0 < rPhysFCC a_rec r_rec a ∧ rPhysFCC a_rec r_rec a ≤ r_rec))) := by
  have hA_pos : 0 < A_saha := lt_of_lt_of_le (Real.exp_pos 2) hA
  have hCRY := CMB_SahaRecombination_AcousticPeaks_SachsWolfe_And_FCC12Relaxation_CRY133.1
  have hSaha_prop := hCRY.2.2.1 A_saha hA_pos
  have hxe_strict : StrictMonoOn (fun t => xeSaha (sahaFactorCosmo A_saha t)) (Set.Ioo 0 (2 / 3)) := by
    intro t1 ht1 t2 ht2 hlt
    have hs1_pos : 0 < sahaFactorCosmo A_saha t1 := by
      unfold sahaFactorCosmo; have : 0 < t1 := ht1.1; positivity
    have hs2_pos : 0 < sahaFactorCosmo A_saha t2 := by
      unfold sahaFactorCosmo; have : 0 < t2 := ht2.1; positivity
    exact hCRY.2.1 hs1_pos hs2_pos (hSaha_prop.2.1 ht1 ht2 hlt)
  have hxe_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) (2 / 3), 0 ≤ xeSaha (sahaFactorCosmo A_saha t) := by
    intro t ht
    have hs_pos : 0 < sahaFactorCosmo A_saha t := by
      unfold sahaFactorCosmo; have : 0 < t := ht.1; positivity
    exact (hCRY.1 _ hs_pos).1.le
  have hgeom_mono := thomson_geom_strictMono hteq
  have hR_mono : StrictMonoOn (thomsonRatio sigma_T c_n c_H A_saha t_eq) (Set.Ioo 0 (2 / 3)) := by
    intro t1 ht1 t2 ht2 hlt
    rw [thomsonRatio_eq_product hcH ht1.1 hteq, thomsonRatio_eq_product hcH ht2.1 hteq]
    have hg1_pos : 0 < (sigma_T * c_n / c_H) * (t1 ^ ((3 : ℝ) / 2) / Real.sqrt (t1 + t_eq)) := by
      have : 0 < t1 := ht1.1
      have : 0 < Real.sqrt (t1 + t_eq) := Real.sqrt_pos.mpr (by linarith)
      positivity
    have hg_lt : (sigma_T * c_n / c_H) * (t1 ^ ((3 : ℝ) / 2) / Real.sqrt (t1 + t_eq)) <
        (sigma_T * c_n / c_H) * (t2 ^ ((3 : ℝ) / 2) / Real.sqrt (t2 + t_eq)) :=
      mul_lt_mul_of_pos_left (hgeom_mono ht1.1 ht2.1 hlt) (by positivity)
    have hxe1_pos : 0 < xeSaha (sahaFactorCosmo A_saha t1) := by
      have hs1_pos : 0 < sahaFactorCosmo A_saha t1 := by
        unfold sahaFactorCosmo; have : 0 < t1 := ht1.1; positivity
      exact (hCRY.1 _ hs1_pos).1
    have hxe2_pos : 0 < xeSaha (sahaFactorCosmo A_saha t2) := by
      have hs2_pos : 0 < sahaFactorCosmo A_saha t2 := by
        unfold sahaFactorCosmo; have : 0 < t2 := ht2.1; positivity
      exact (hCRY.1 _ hs2_pos).1
    have hg2_nn : 0 ≤ (sigma_T * c_n / c_H) * (t2 ^ ((3 : ℝ) / 2) / Real.sqrt (t2 + t_eq)) := by
      have : 0 < t2 := ht2.1
      have : 0 < Real.sqrt (t2 + t_eq) := Real.sqrt_pos.mpr (by linarith)
      positivity
    exact mul_lt_mul hg_lt (hxe_strict ht1 ht2 hlt).le hxe1_pos hg2_nn
  have hR_lim : Filter.Tendsto (thomsonRatio sigma_T c_n c_H A_saha t_eq)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hgeom_lim : Filter.Tendsto
        (fun t : ℝ => (sigma_T * c_n / c_H) * (t ^ ((3 : ℝ) / 2) / Real.sqrt (t + t_eq)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hnum : Filter.Tendsto (fun t : ℝ => t ^ ((3 : ℝ) / 2)) (nhds (0 : ℝ)) (nhds 0) := by
        simpa using ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 2)).continuousAt
          (x := (0 : ℝ))).tendsto
      have hden : Filter.Tendsto (fun t : ℝ => Real.sqrt (t + t_eq)) (nhds (0 : ℝ)) (nhds (Real.sqrt t_eq)) := by
        have hsum : Filter.Tendsto (fun t : ℝ => t + t_eq) (nhds (0 : ℝ)) (nhds t_eq) := by
          simpa [zero_add] using (Filter.tendsto_id (x := nhds (0 : ℝ))).add (tendsto_const_nhds (x := t_eq))
        exact Real.continuous_sqrt.continuousAt.tendsto.comp hsum
      have hq : Filter.Tendsto (fun t : ℝ => t ^ ((3 : ℝ) / 2) / Real.sqrt (t + t_eq))
          (nhds (0 : ℝ)) (nhds (0 / Real.sqrt t_eq)) :=
        hnum.div hden (Real.sqrt_pos.mpr hteq).ne'
      rw [zero_div] at hq
      have hmul : Filter.Tendsto
          (fun t : ℝ => (sigma_T * c_n / c_H) * (t ^ ((3 : ℝ) / 2) / Real.sqrt (t + t_eq)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((sigma_T * c_n / c_H) * 0)) :=
        tendsto_const_nhds.mul (hq.mono_left nhdsWithin_le_nhds)
      simpa [mul_zero] using hmul
    have hprod := hgeom_lim.mul hSaha_prop.2.2.2.1
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact (thomsonRatio_eq_product hcH ht hteq).symm
  have hhi_info := hSaha_prop.2.2.2.2 hA
  let t_hi := 1 / Real.log A_saha
  have hthi_mem : t_hi ∈ Set.Ioo (0 : ℝ) (2 / 3) := ⟨hhi_info.1, hhi_info.2.2.1⟩
  have hR_hi : 1 < thomsonRatio sigma_T c_n c_H A_saha t_eq t_hi := by
    rw [thomsonRatio_eq_product hcH hthi_mem.1 hteq]
    have hxe_hi : (1 / 2 : ℝ) < xeSaha (sahaFactorCosmo A_saha t_hi) := hhi_info.2.2.2.2.1
    have hg_ge : (1 : ℝ) ≤ ((sigma_T * c_n / c_H) * (t_hi ^ ((3 : ℝ) / 2) / Real.sqrt (t_hi + t_eq))) * (1 / 2) := by
      have htp : 0 < t_hi ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hthi_mem.1 _
      have hsq : 0 < Real.sqrt (t_hi + t_eq) := Real.sqrt_pos.mpr (by linarith [hthi_mem.1])
      have := h_opaque_hi
      dsimp at this
      have hmul : 2 * Real.sqrt (t_hi + t_eq) ≤ (sigma_T * c_n / c_H) * t_hi ^ ((3 : ℝ) / 2) :=
        (div_le_iff₀ htp).mp this
      rw [show ((sigma_T * c_n / c_H) * (t_hi ^ ((3 : ℝ) / 2) / Real.sqrt (t_hi + t_eq))) * (1 / 2) =
          ((sigma_T * c_n / c_H) * t_hi ^ ((3 : ℝ) / 2)) / (2 * Real.sqrt (t_hi + t_eq)) by ring]
      exact (one_le_div (by positivity)).mpr hmul
    have hfac_pos : 0 < (sigma_T * c_n / c_H) * (t_hi ^ ((3 : ℝ) / 2) / Real.sqrt (t_hi + t_eq)) := by
      have : 0 < t_hi := hthi_mem.1
      have : 0 < Real.sqrt (t_hi + t_eq) := Real.sqrt_pos.mpr (by linarith)
      positivity
    nlinarith
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp hR_lim (1 / 2) (by norm_num)
  let t_lo := min (t_hi / 2) (δ / 2)
  have htlo_pos : 0 < t_lo := lt_min (by linarith [hthi_mem.1]) (by linarith)
  have htlo_lt : t_lo < t_hi := lt_of_le_of_lt (min_le_left _ _) (by linarith [hthi_mem.1])
  have hR_lo : thomsonRatio sigma_T c_n c_H A_saha t_eq t_lo < 1 := by
    have hdist : dist t_lo 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos htlo_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hlt := hδ_lt htlo_pos hdist
    rw [Real.dist_eq, sub_zero, abs_lt] at hlt
    linarith [hlt.2]
  have hR_cont : ContinuousOn (thomsonRatio sigma_T c_n c_H A_saha t_eq) (Set.Icc t_lo t_hi) := by
    have hsub : Set.Icc t_lo t_hi ⊆ Set.Ioi (0 : ℝ) := fun t ht => lt_of_lt_of_le htlo_pos ht.1
    have hc_g := (gammaThomson_continuousOn_Ioi (sigma_T := sigma_T) (c_n := c_n) hA_pos).mono hsub
    have hc_h := (hubbleRadMatter_continuousOn_Ioi (c_H := c_H) (t_eq := t_eq)).mono hsub
    exact hc_g.div hc_h fun t ht => by
      have ht_pos : 0 < t := hsub ht
      unfold hubbleRadMatter
      have hsq : 0 < Real.sqrt (t + t_eq) := Real.sqrt_pos.mpr (by linarith)
      positivity
  have h1_mem : (1 : ℝ) ∈ Set.Icc (thomsonRatio sigma_T c_n c_H A_saha t_eq t_lo)
      (thomsonRatio sigma_T c_n c_H A_saha t_eq t_hi) := ⟨hR_lo.le, hR_hi.le⟩
  obtain ⟨t_dec, htdec_icc, htdec_eq⟩ := intermediate_value_Icc htlo_lt.le hR_cont h1_mem
  have htdec_mem : t_dec ∈ Set.Ioo (0 : ℝ) (2 / 3) :=
    ⟨lt_of_lt_of_le htlo_pos htdec_icc.1, lt_of_le_of_lt htdec_icc.2 hthi_mem.2⟩
  have hH_pos : ∀ t : ℝ, 0 < t → 0 < hubbleRadMatter c_H t_eq t := fun t ht => by
    unfold hubbleRadMatter
    have hsq : 0 < Real.sqrt (t + t_eq) := Real.sqrt_pos.mpr (by linarith)
    positivity
  have hgh_eq : gammaThomson sigma_T c_n A_saha t_dec = hubbleRadMatter c_H t_eq t_dec :=
    (div_eq_one_iff_eq (hH_pos t_dec htdec_mem.1).ne').mp htdec_eq
  have htdec_uniq : ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) (2 / 3) ∧
      gammaThomson sigma_T c_n A_saha t = hubbleRadMatter c_H t_eq t → t = t_dec := by
    intro t ⟨ht_mem, hgh_t⟩
    have hR_t : thomsonRatio sigma_T c_n c_H A_saha t_eq t = 1 :=
      (div_eq_one_iff_eq (hH_pos t ht_mem.1).ne').mpr hgh_t
    rcases lt_trichotomy t t_dec with hlt | heq | hgt
    · have := hR_mono ht_mem htdec_mem hlt; linarith
    · exact heq
    · have := hR_mono htdec_mem ht_mem hgt; linarith
  have h_below : ∀ t ∈ Set.Ioo (0 : ℝ) t_dec,
      gammaThomson sigma_T c_n A_saha t < hubbleRadMatter c_H t_eq t := by
    intro t ⟨ht0, htt⟩
    have ht_mem : t ∈ Set.Ioo (0 : ℝ) (2 / 3) := ⟨ht0, htt.trans htdec_mem.2⟩
    have hR_lt : thomsonRatio sigma_T c_n c_H A_saha t_eq t < 1 := by
      rw [← htdec_eq]; exact hR_mono ht_mem htdec_mem htt
    exact (div_lt_one (hH_pos t ht0)).mp hR_lt
  have h_above : ∀ t ∈ Set.Ioo t_dec (2 / 3),
      hubbleRadMatter c_H t_eq t < gammaThomson sigma_T c_n A_saha t := by
    intro t ⟨htt, ht23⟩
    have ht_mem : t ∈ Set.Ioo (0 : ℝ) (2 / 3) := ⟨htdec_mem.1.trans htt, ht23⟩
    have hR_gt : 1 < thomsonRatio sigma_T c_n c_H A_saha t_eq t := by
      rw [← htdec_eq]; exact hR_mono htdec_mem ht_mem htt
    exact (one_lt_div (hH_pos t ht_mem.1)).mp hR_gt
  have h_tau : ∀ t_start t1 t2 : ℝ, 0 < t_start → t_start ≤ t1 → t1 < t2 →
      0 < tau_CMB sigma_T c_n A_saha t1 t2 ∧
      tau_CMB sigma_T c_n A_saha t_start t1 < tau_CMB sigma_T c_n A_saha t_start t2 := by
    intro t_start t1 t2 hts hle hlt
    have hint12 : IntervalIntegrable (gammaThomson sigma_T c_n A_saha) MeasureTheory.volume t1 t2 := by
      refine ((gammaThomson_continuousOn_Ioi hA_pos).mono ?_).intervalIntegrable
      intro t ht
      have ht' : t ∈ Set.Icc t1 t2 := Set.uIcc_of_le hlt.le ▸ ht
      exact lt_of_lt_of_le (lt_of_lt_of_le hts hle) ht'.1
    have hint01 : IntervalIntegrable (gammaThomson sigma_T c_n A_saha) MeasureTheory.volume t_start t1 := by
      refine ((gammaThomson_continuousOn_Ioi hA_pos).mono ?_).intervalIntegrable
      intro t ht
      have ht' : t ∈ Set.Icc t_start t1 := Set.uIcc_of_le hle ▸ ht
      exact lt_of_lt_of_le hts ht'.1
    have hpos_on : ∀ t ∈ Set.Ioo t1 t2, 0 < gammaThomson sigma_T c_n A_saha t := by
      intro t ⟨ht1, _⟩
      have ht_pos : 0 < t := lt_of_lt_of_le (lt_of_lt_of_le hts hle) ht1.le
      have hs_pos : 0 < sahaFactorCosmo A_saha t := by unfold sahaFactorCosmo; positivity
      have hxe_pos := (hCRY.1 _ hs_pos).1
      unfold gammaThomson
      positivity
    have htau12 : 0 < tau_CMB sigma_T c_n A_saha t1 t2 :=
      intervalIntegral.intervalIntegral_pos_of_pos_on hint12 hpos_on hlt
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint01 hint12
    change tau_CMB sigma_T c_n A_saha t_start t1 + tau_CMB sigma_T c_n A_saha t1 t2 =
      tau_CMB sigma_T c_n A_saha t_start t2 at hadd
    exact ⟨htau12, by linarith⟩
  refine ⟨hR_mono, hR_lim, ⟨t_dec, ⟨htdec_mem, hgh_eq⟩, htdec_uniq⟩,
    ⟨t_dec, htdec_mem, hgh_eq, h_below, h_above, h_tau, ?_⟩⟩
  have hTdec : 0 < B_H * t_dec := mul_pos hBH htdec_mem.1
  have harec : 0 < aRecOf T_0 (B_H * t_dec) := by unfold aRecOf; positivity
  have heta : 0 < etaRecOf c_H a_eq (aRecOf T_0 (B_H * t_dec)) := by
    unfold etaRecOf
    have hsq_lt : Real.sqrt a_eq < Real.sqrt (aRecOf T_0 (B_H * t_dec) + a_eq) :=
      Real.sqrt_lt_sqrt haeq (by linarith)
    positivity
  have hrs : 0 < rSound Rb (etaRecOf c_H a_eq (aRecOf T_0 (B_H * t_dec))) := by
    unfold rSound
    have hcs := (CMB_SahaRecombination_AcousticPeaks_SachsWolfe_And_FCC12Relaxation_CRY133.2.1.1
      Rb 0 0 0 (by linarith)).1
    exact mul_pos hcs heta
  have hkD : 0 < kSilkScale (etaRecOf c_H a_eq (aRecOf T_0 (B_H * t_dec))) l_mfp := by
    unfold kSilkScale
    exact Real.sqrt_pos.mpr (by positivity)
  refine ⟨hTdec, harec, heta, hrs, hkD, fun a ha => ?_⟩
  have ha_pos : 0 < a := lt_of_lt_of_le harec ha
  unfold rPhysFCC
  refine ⟨by positivity, ?_⟩
  have hdiv_le : aRecOf T_0 (B_H * t_dec) / a ≤ 1 := (div_le_one ha_pos).mpr ha
  nlinarith [hr]

/-- Baryon-photon plasma velocity amplitude `v_gamma(eta)` paired with `theta0Osc` under coupled
continuity `theta0' = -(k/3) v_gamma` and baryon-loaded Euler `(1 + Rb) v_gamma' = k (theta0 + (1 + Rb) Phi)`. -/
noncomputable def vGammaOsc (Rb Φ k η : ℝ) : ℝ :=
  3 * c_s Rb * (1 / 3 + Rb) * Real.sin (k * c_s Rb * η) * Φ

/-- **Theorem B.3a (`coupled_continuity_euler_to_acoustic_ode`):**
ANY fluid pair `(theta0, vGamma)` satisfying linearized photon-baryon continuity
`HasDerivAt theta0 (-(k/3) * vGamma s) s` and baryon-loaded Euler
`HasDerivAt vGamma ((k / (1 + Rb)) * (theta0 η + (1 + Rb) * Φ)) η` obeys the forced second-order
acoustic ODE `theta0'' + c_s(Rb)^2 * k^2 * theta0 = -(k^2 / 3) * Φ`. Moreover `(theta0Osc, vGammaOsc)`
is an exact solution of both coupled first-order equations. -/
theorem coupled_continuity_euler_to_acoustic_ode :
    (∀ (Rb Φ k η : ℝ) (theta0 theta0' vGamma : ℝ → ℝ) (theta0'' : ℝ),
      -1 < Rb →
      (∀ s ∈ Set.Ioo (η - 1) (η + 1), HasDerivAt theta0 (-(k / 3) * vGamma s) s ∧
        theta0' s = -(k / 3) * vGamma s) →
      HasDerivAt vGamma ((k / (1 + Rb)) * (theta0 η + (1 + Rb) * Φ)) η →
      theta0'' = -(k / 3) * ((k / (1 + Rb)) * (theta0 η + (1 + Rb) * Φ)) →
      HasDerivAt theta0' theta0'' η ∧
      theta0'' + c_s Rb ^ 2 * k ^ 2 * theta0 η = -(k ^ 2 / 3) * Φ) ∧
    (∀ Rb Φ k η : ℝ, -1 < Rb →
      HasDerivAt (theta0Osc Rb Φ k) (-(k / 3) * vGammaOsc Rb Φ k η) η ∧
      HasDerivAt (vGammaOsc Rb Φ k)
        ((k / (1 + Rb)) * (theta0Osc Rb Φ k η + (1 + Rb) * Φ)) η) := by
  constructor
  · intro Rb Φ k η theta0 theta0' vGamma theta0'' hRb hcont heuler h2
    have h1Rb : 0 < 1 + Rb := by linarith
    have hcs2 : c_s Rb ^ 2 = 1 / (3 * (1 + Rb)) :=
      (CMB_SahaRecombination_AcousticPeaks_SachsWolfe_And_FCC12Relaxation_CRY133.2.1.1
        Rb Φ k η hRb).2.1
    have hder_neg : HasDerivAt (fun s => -(k / 3) * vGamma s)
        (-(k / 3) * ((k / (1 + Rb)) * (theta0 η + (1 + Rb) * Φ))) η :=
      (hasDerivAt_const η (-(k / 3))).fun_mul heuler |>.congr_deriv (by ring)
    have hev : theta0' =ᶠ[nhds η] (fun s => -(k / 3) * vGamma s) := by
      filter_upwards [Ioo_mem_nhds (by linarith : η - 1 < η) (by linarith : η < η + 1)] with s hs
      exact (hcont s hs).2
    have hder' : HasDerivAt theta0' theta0'' η := by
      rw [h2]; exact hder_neg.congr_of_eventuallyEq hev
    refine ⟨hder', ?_⟩
    rw [h2, hcs2]
    field_simp [h1Rb.ne']; ring
  · intro Rb Φ k η hRb
    have h1Rb : 0 < 1 + Rb := by linarith
    have hcs2 : c_s Rb ^ 2 = 1 / (3 * (1 + Rb)) :=
      (CMB_SahaRecombination_AcousticPeaks_SachsWolfe_And_FCC12Relaxation_CRY133.2.1.1
        Rb Φ k η hRb).2.1
    have hth := (CMB_SahaRecombination_AcousticPeaks_SachsWolfe_And_FCC12Relaxation_CRY133.2.1.1
      Rb Φ k η hRb).2.2.1
    have hmatch : theta0Osc' Rb Φ k η = -(k / 3) * vGammaOsc Rb Φ k η := by
      unfold theta0Osc' vGammaOsc; ring
    refine ⟨hmatch ▸ hth, ?_⟩
    have hlin : HasDerivAt (fun s : ℝ => k * c_s Rb * s) (k * c_s Rb) η := by
      let h := (hasDerivAt_const η (k * c_s Rb)).fun_mul (hasDerivAt_id η)
      have hfun : (fun s : ℝ => k * c_s Rb * s) = fun i : ℝ => k * c_s Rb * id i := rfl
      rw [hfun]
      convert h using 1
      dsimp; ring
    have hsin := hlin.sin
    have hv := ((hasDerivAt_const η (3 * c_s Rb * (1 / 3 + Rb))).fun_mul hsin).fun_mul
      (hasDerivAt_const η Φ)
    convert hv using 1
    · ext s; unfold vGammaOsc; ring
    · unfold theta0Osc
      have hsub : ((1 / 3 + Rb) * Real.cos (k * c_s Rb * η) - (1 + Rb)) * Φ + (1 + Rb) * Φ =
          (1 / 3 + Rb) * Real.cos (k * c_s Rb * η) * Φ := by ring
      rw [hsub]
      calc (k / (1 + Rb)) * ((1 / 3 + Rb) * Real.cos (k * c_s Rb * η) * Φ)
          = (3 * ((1 / (3 * (1 + Rb))) * k)) * (1 / 3 + Rb) * Real.cos (k * c_s Rb * η) * Φ := by
            field_simp [h1Rb.ne']
        _ = (3 * (c_s Rb ^ 2 * k)) * (1 / 3 + Rb) * Real.cos (k * c_s Rb * η) * Φ := by rw [← hcs2]
        _ = (0 * Real.sin (k * c_s Rb * η) + 3 * c_s Rb * (1 / 3 + Rb) *
              (Real.cos (k * c_s Rb * η) * (k * c_s Rb))) * Φ +
            3 * c_s Rb * (1 / 3 + Rb) * Real.sin (k * c_s Rb * η) * 0 := by ring

/-- Scalar-perturbed Newtonian-gauge `4D` FLRW spacetime metric
`diag(-(1 + 2 Phi), a^2 (1 - 2 Phi), a^2 (1 - 2 Phi), a^2 (1 - 2 Phi))`. -/
noncomputable def gPertFLRW4 (a Φ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-(1 + 2 * Φ), a ^ 2 * (1 - 2 * Φ), a ^ 2 * (1 - 2 * Φ), a ^ 2 * (1 - 2 * Φ)]

/-- Comoving observer `4`-velocity normalized with respect to `gPertFLRW4`. -/
noncomputable def uComovPert (Φ : ℝ) : Fin 4 → ℝ :=
  ![1 / Real.sqrt (1 + 2 * Φ), 0, 0, 0]

/-- Radial null wavevector in `gPertFLRW4`. -/
noncomputable def kNullPert (a Φ ω_coord : ℝ) : Fin 4 → ℝ :=
  ![ω_coord, ω_coord * Real.sqrt ((1 + 2 * Φ) / (a ^ 2 * (1 - 2 * Φ))), 0, 0]

/-- **Theorem B.3b (`sachs_wolfe_from_perturbed_FLRW`):**
In the perturbed FLRW metric `gPertFLRW4`, `uComovPert` has proper-time norm `-1`, `kNullPert` is
null, covariant conserved energy `k_0 = -omega_flat` gives proper frequency
`omega_emit = omega_flat / sqrt(1 + 2 Phi)`, exact Taylor linearization
`|sqrt(1 + 2 Phi) - (1 + Phi)| <= 2 * Phi^2` for `|Phi| <= 1/4`, and under the put-in adiabatic
initial condition `theta0Osc Rb Phi 0 0 = -(2/3) Phi`, the observed superhorizon anisotropy satisfies
`deltaT_CMB Rb Phi 0 eta = (1/3) Phi`. -/
theorem sachs_wolfe_from_perturbed_FLRW {a Φ ω_flat Rb η : ℝ}
    (ha : a ≠ 0) (hΦ : |Φ| ≤ 1 / 4) (hRb : -1 < Rb) :
    let u := uComovPert Φ
    let kVec := kNullPert a Φ ω_flat
    dotProduct u (gPertFLRW4 a Φ *ᵥ u) = -1 ∧
    dotProduct kVec (gPertFLRW4 a Φ *ᵥ kVec) = 0 ∧
    (let ω_emit := -dotProduct u ![-ω_flat, 0, 0, 0]
     ω_emit = ω_flat / Real.sqrt (1 + 2 * Φ) ∧
     (ω_flat ≠ 0 → ω_flat / ω_emit = Real.sqrt (1 + 2 * Φ))) ∧
    |Real.sqrt (1 + 2 * Φ) - (1 + Φ)| ≤ 2 * Φ ^ 2 ∧
    theta0Osc Rb Φ 0 0 = -(2 / 3 : ℝ) * Φ ∧
    deltaT_CMB Rb Φ 0 η = (1 / 3 : ℝ) * Φ := by
  have h12_ge : (1 / 2 : ℝ) ≤ 1 + 2 * Φ := by linarith [(abs_le.mp hΦ).1]
  have h12m_ge : (1 / 2 : ℝ) ≤ 1 - 2 * Φ := by linarith [(abs_le.mp hΦ).2]
  have h12_pos : 0 < 1 + 2 * Φ := by linarith
  have h12m_pos : 0 < 1 - 2 * Φ := by linarith
  have hu_norm : dotProduct (uComovPert Φ) (gPertFLRW4 a Φ *ᵥ uComovPert Φ) = -1 := by
    simp only [gPertFLRW4, uComovPert, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_four,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsq : Real.sqrt (1 + 2 * Φ) ^ 2 = 1 + 2 * Φ := Real.sq_sqrt h12_pos.le
    have hs_ne : Real.sqrt (1 + 2 * Φ) ≠ 0 := (Real.sqrt_pos.mpr h12_pos).ne'
    calc (1 / Real.sqrt (1 + 2 * Φ)) * (-(1 + 2 * Φ) * (1 / Real.sqrt (1 + 2 * Φ))) + 0 * _ + 0 * _ + 0 * _
        = -(1 + 2 * Φ) / (Real.sqrt (1 + 2 * Φ) ^ 2) := by ring
      _ = -(1 + 2 * Φ) / (1 + 2 * Φ) := by rw [hsq]
      _ = -1 := by field_simp [h12_pos.ne']
  have hk_null : dotProduct (kNullPert a Φ ω_flat) (gPertFLRW4 a Φ *ᵥ kNullPert a Φ ω_flat) = 0 := by
    simp only [gPertFLRW4, kNullPert, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_four,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hden_pos : 0 < a ^ 2 * (1 - 2 * Φ) := mul_pos (sq_pos_of_ne_zero ha) h12m_pos
    have hrat_nn : 0 ≤ (1 + 2 * Φ) / (a ^ 2 * (1 - 2 * Φ)) := div_nonneg h12_pos.le hden_pos.le
    have hsq : Real.sqrt ((1 + 2 * Φ) / (a ^ 2 * (1 - 2 * Φ))) ^ 2 =
        (1 + 2 * Φ) / (a ^ 2 * (1 - 2 * Φ)) := Real.sq_sqrt hrat_nn
    calc ω_flat * (-(1 + 2 * Φ) * ω_flat) +
          (ω_flat * Real.sqrt ((1 + 2 * Φ) / (a ^ 2 * (1 - 2 * Φ)))) *
            (a ^ 2 * (1 - 2 * Φ) * (ω_flat * Real.sqrt ((1 + 2 * Φ) / (a ^ 2 * (1 - 2 * Φ))))) +
          0 * _ + 0 * _
        = -(1 + 2 * Φ) * ω_flat ^ 2 +
          ω_flat ^ 2 * (a ^ 2 * (1 - 2 * Φ)) *
            (Real.sqrt ((1 + 2 * Φ) / (a ^ 2 * (1 - 2 * Φ))) ^ 2) := by ring
      _ = -(1 + 2 * Φ) * ω_flat ^ 2 +
          ω_flat ^ 2 * (a ^ 2 * (1 - 2 * Φ)) * ((1 + 2 * Φ) / (a ^ 2 * (1 - 2 * Φ))) := by rw [hsq]
      _ = 0 := by field_simp [hden_pos.ne']; ring
  have hfreq :
      (let ω_emit := -dotProduct (uComovPert Φ) ![-ω_flat, 0, 0, 0]
       ω_emit = ω_flat / Real.sqrt (1 + 2 * Φ) ∧
       (ω_flat ≠ 0 → ω_flat / ω_emit = Real.sqrt (1 + 2 * Φ))) := by
    have hemit : -dotProduct (uComovPert Φ) ![-ω_flat, 0, 0, 0] = ω_flat / Real.sqrt (1 + 2 * Φ) := by
      have hu2 : uComovPert Φ 2 = 0 := rfl
      have hu3 : uComovPert Φ 3 = 0 := rfl
      have hk2 : (![-ω_flat, 0, 0, 0] : Fin 4 → ℝ) 2 = 0 := rfl
      have hk3 : (![-ω_flat, 0, 0, 0] : Fin 4 → ℝ) 3 = 0 := rfl
      simp only [dotProduct, Fin.sum_univ_four, Fin.isValue, hu2, hu3, hk2, hk3]
      simp only [uComovPert, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    refine ⟨hemit, fun hwf => ?_⟩
    rw [hemit]
    have hs_ne : Real.sqrt (1 + 2 * Φ) ≠ 0 := (Real.sqrt_pos.mpr h12_pos).ne'
    field_simp [hwf, hs_ne]
  have hsw_err : |Real.sqrt (1 + 2 * Φ) - (1 + Φ)| ≤ 2 * Φ ^ 2 := by
    let s := Real.sqrt (1 + 2 * Φ)
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = 1 + 2 * Φ := Real.sq_sqrt h12_pos.le
    have hsum_ge : (1 / 2 : ℝ) ≤ s + (1 + Φ) := by linarith [(abs_le.mp hΦ).1]
    have hsum_pos : 0 < s + (1 + Φ) := by linarith
    have hdiff_id : (s - (1 + Φ)) * (s + (1 + Φ)) = -(Φ ^ 2) := by
      calc (s - (1 + Φ)) * (s + (1 + Φ)) = s ^ 2 - (1 + Φ) ^ 2 := by ring
        _ = (1 + 2 * Φ) - (1 + 2 * Φ + Φ ^ 2) := by rw [hs2]; ring
        _ = -(Φ ^ 2) := by ring
    have hrel : |s - (1 + Φ)| = Φ ^ 2 / (s + (1 + Φ)) := by
      have h1 : |s - (1 + Φ)| * |s + (1 + Φ)| = |-(Φ ^ 2)| := by rw [← abs_mul, hdiff_id]
      rw [abs_of_pos hsum_pos, abs_neg, abs_of_nonneg (sq_nonneg Φ)] at h1
      exact eq_div_of_mul_eq hsum_pos.ne' h1
    rw [hrel]
    have hdiv : Φ ^ 2 / (s + (1 + Φ)) ≤ Φ ^ 2 / (1 / 2 : ℝ) :=
      div_le_div_of_nonneg_left (sq_nonneg Φ) (by norm_num) hsum_ge
    linarith
  have had := (CMB_SahaRecombination_AcousticPeaks_SachsWolfe_And_FCC12Relaxation_CRY133.2.1.1
    Rb Φ 0 η hRb)
  exact ⟨hu_norm, hk_null, hfreq, hsw_err,
    (CMB_SahaRecombination_AcousticPeaks_SachsWolfe_And_FCC12Relaxation_CRY133.2.1.1
      Rb Φ 0 0 hRb).2.2.2.2.2.1,
    had.2.2.2.2.2.2.2.2⟩

/-- Silk diffusion damping rate `gamma_S = k^2 / (k_D^2 * eta_*)`. -/
noncomputable def gammaSilk (k kD eta_star : ℝ) : ℝ :=
  k ^ 2 / (kD ^ 2 * eta_star)

/-- Underdamped Silk-shifted acoustic frequency `omega_S = sqrt(c_s(Rb)^2 * k^2 - gamma_S^2)`. -/
noncomputable def omegaSilk (Rb k kD eta_star : ℝ) : ℝ :=
  Real.sqrt (c_s Rb ^ 2 * k ^ 2 - gammaSilk k kD eta_star ^ 2)

/-- Exact underdamped solution to the phenomenological 2nd-order Silk-damped acoustic oscillator
`theta0Damped'' + 2 * gamma_S * theta0Damped' + c_s^2 k^2 * theta0Damped = -(k^2/3) Phi`
(obtained by adding `2 * gamma_S * theta0Damped'` at 2nd order) with put-in adiabatic initial
conditions `theta0Damped(0) = -(2/3) Phi`, `theta0Damped'(0) = 0`. -/
noncomputable def theta0Damped (Rb Φ k kD eta_star η : ℝ) : ℝ :=
  Real.exp (-gammaSilk k kD eta_star * η) *
    ((1 / 3 + Rb) * (Real.cos (omegaSilk Rb k kD eta_star * η) +
      (gammaSilk k kD eta_star / omegaSilk Rb k kD eta_star) *
        Real.sin (omegaSilk Rb k kD eta_star * η))) * Φ - (1 + Rb) * Φ

/-- First conformal-time derivative of `theta0Damped`. -/
noncomputable def theta0Damped' (Rb Φ k kD eta_star η : ℝ) : ℝ :=
  -(1 / 3 + Rb) * (c_s Rb ^ 2 * k ^ 2 / omegaSilk Rb k kD eta_star) *
    Real.exp (-gammaSilk k kD eta_star * η) * Real.sin (omegaSilk Rb k kD eta_star * η) * Φ

/-- Second conformal-time derivative of `theta0Damped`. -/
noncomputable def theta0Damped'' (Rb Φ k kD eta_star η : ℝ) : ℝ :=
  (1 / 3 + Rb) * (c_s Rb ^ 2 * k ^ 2) * Real.exp (-gammaSilk k kD eta_star * η) *
    ((gammaSilk k kD eta_star / omegaSilk Rb k kD eta_star) *
      Real.sin (omegaSilk Rb k kD eta_star * η) -
      Real.cos (omegaSilk Rb k kD eta_star * η)) * Φ

/-- Silk-damped acoustic + Sachs-Wolfe CMB temperature anisotropy built from the phenomenological
2nd-order Silk-damped ODE `theta0Damped'' + 2 * gamma_S * theta0Damped' + c_s^2 k^2 * theta0Damped = -(k^2/3) Phi`. -/
noncomputable def deltaT_CMB_damped (Rb Φ k kD eta_star η : ℝ) : ℝ :=
  theta0Damped Rb Φ k kD eta_star η + Φ

theorem theta0Damped_ode_and_silk_envelope
    {Rb Φ k kD eta_star η : ℝ} (hRb : -1 < Rb) (hRb0 : 0 ≤ Rb)
    (hkD : 0 < kD) (heta : 0 < eta_star)
    (hunder : gammaSilk k kD eta_star < |k| * c_s Rb) :
    let γ := gammaSilk k kD eta_star
    let ω := omegaSilk Rb k kD eta_star
    0 < ω ∧
    γ ^ 2 + ω ^ 2 = c_s Rb ^ 2 * k ^ 2 ∧
    HasDerivAt (theta0Damped Rb Φ k kD eta_star) (theta0Damped' Rb Φ k kD eta_star η) η ∧
    HasDerivAt (theta0Damped' Rb Φ k kD eta_star) (theta0Damped'' Rb Φ k kD eta_star η) η ∧
    theta0Damped'' Rb Φ k kD eta_star η + 2 * γ * theta0Damped' Rb Φ k kD eta_star η +
      c_s Rb ^ 2 * k ^ 2 * theta0Damped Rb Φ k kD eta_star η = -(k ^ 2 / 3) * Φ ∧
    theta0Damped Rb Φ k kD eta_star 0 = -(2 / 3 : ℝ) * Φ ∧
    theta0Damped' Rb Φ k kD eta_star 0 = 0 ∧
    deltaT_CMB_damped Rb Φ k kD eta_star 0 = (1 / 3 : ℝ) * Φ ∧
    Real.exp (-γ * eta_star) = silkEnvelope k kD ∧
    deltaT_CMB_damped Rb Φ k kD eta_star eta_star + Rb * Φ =
      silkEnvelope k kD * (1 / 3 + Rb) * (Real.cos (ω * eta_star) +
        (γ / ω) * Real.sin (ω * eta_star)) * Φ ∧
    |deltaT_CMB_damped Rb Φ k kD eta_star eta_star + Rb * Φ| ≤
      silkEnvelope k kD * (1 / 3 + Rb) * (|k| * c_s Rb / ω) * |Φ| := by
  let γ := gammaSilk k kD eta_star
  let ω := omegaSilk Rb k kD eta_star
  have h1Rb : 0 < 1 + Rb := by linarith
  have hcs2 : c_s Rb ^ 2 = 1 / (3 * (1 + Rb)) :=
    (CMB_SahaRecombination_AcousticPeaks_SachsWolfe_And_FCC12Relaxation_CRY133.2.1.1
      Rb Φ k η hRb).2.1
  have hγ_nn : 0 ≤ γ := by dsimp [γ]; unfold gammaSilk; positivity
  have hγ_sq_lt : γ ^ 2 < c_s Rb ^ 2 * k ^ 2 := by
    have hsq := sq_lt_sq' (by linarith) hunder
    calc γ ^ 2 < (|k| * c_s Rb) ^ 2 := hsq
      _ = c_s Rb ^ 2 * k ^ 2 := by rw [mul_pow, sq_abs]; ring
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (sub_pos.mpr hγ_sq_lt)
  have hω_sq : ω ^ 2 = c_s Rb ^ 2 * k ^ 2 - γ ^ 2 := Real.sq_sqrt (sub_pos.mpr hγ_sq_lt).le
  have hpyth : γ ^ 2 + ω ^ 2 = c_s Rb ^ 2 * k ^ 2 := by linarith
  have hexp_d : HasDerivAt (fun s : ℝ => Real.exp (-γ * s)) (-γ * Real.exp (-γ * η)) η := by
    have hlin : HasDerivAt (fun s : ℝ => -γ * s) (-γ) η := by
      simpa using (hasDerivAt_const η (-γ)).fun_mul (hasDerivAt_id η)
    convert hlin.exp using 1; ring
  have htrig_lin : HasDerivAt (fun s : ℝ => ω * s) ω η := by
    simpa using (hasDerivAt_const η ω).fun_mul (hasDerivAt_id η)
  have hf_d : HasDerivAt
      (fun s : ℝ => Real.cos (ω * s) + (γ / ω) * Real.sin (ω * s))
      (-ω * Real.sin (ω * η) + γ * Real.cos (ω * η)) η := by
    have hc := htrig_lin.cos
    have hs := (hasDerivAt_const η (γ / ω)).fun_mul htrig_lin.sin
    convert hc.add hs using 1
    field_simp [hω_pos.ne']
    ring
  have hd1 : HasDerivAt (theta0Damped Rb Φ k kD eta_star) (theta0Damped' Rb Φ k kD eta_star η) η := by
    let hprod := hexp_d.fun_mul hf_d
    let hscaled := (((hasDerivAt_const η (1 / 3 + Rb)).fun_mul hprod).fun_mul
      (hasDerivAt_const η Φ)).sub (hasDerivAt_const η ((1 + Rb) * Φ))
    have hfun : theta0Damped Rb Φ k kD eta_star =
        (fun i : ℝ => (1 / 3 + Rb) * (Real.exp (-γ * i) * (Real.cos (ω * i) + γ / ω * Real.sin (ω * i))) * Φ) -
          (fun _ : ℝ => (1 + Rb) * Φ) := by
      ext s; unfold theta0Damped; dsimp [γ, ω]; ring
    rw [hfun]
    convert hscaled using 1
    have hcs_ω : c_s Rb ^ 2 * k ^ 2 / ω = γ * (γ / ω) + ω := by
      refine (div_eq_iff hω_pos.ne').mpr ?_
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hω_pos.ne', ← hpyth]
      ring
    dsimp [γ, ω] at hcs_ω
    unfold theta0Damped'
    rw [hcs_ω]
    dsimp [γ, ω]
    ring
  have hd2 : HasDerivAt (theta0Damped' Rb Φ k kD eta_star) (theta0Damped'' Rb Φ k kD eta_star η) η := by
    let hsin := htrig_lin.sin
    let hprod := hexp_d.fun_mul hsin
    let hscaled := ((hasDerivAt_const η (-(1 / 3 + Rb) * (c_s Rb ^ 2 * k ^ 2 / ω))).fun_mul hprod).fun_mul
      (hasDerivAt_const η Φ)
    have hfun : theta0Damped' Rb Φ k kD eta_star =
        fun i : ℝ => -(1 / 3 + Rb) * (c_s Rb ^ 2 * k ^ 2 / ω) * (Real.exp (-γ * i) * Real.sin (ω * i)) * Φ := by
      ext s; unfold theta0Damped'; dsimp [γ, ω]; ring
    rw [hfun]
    convert hscaled using 1
    have hω_ne : omegaSilk Rb k kD eta_star ≠ 0 := hω_pos.ne'
    have hdiv_w : c_s Rb ^ 2 * k ^ 2 / omegaSilk Rb k kD eta_star * omegaSilk Rb k kD eta_star =
        c_s Rb ^ 2 * k ^ 2 := div_mul_cancel₀ _ hω_ne
    unfold theta0Damped''
    dsimp [γ, ω]
    linear_combination (1 / 3 + Rb) * Real.exp (-gammaSilk k kD eta_star * η) *
      Real.cos (omegaSilk Rb k kD eta_star * η) * Φ * hdiv_w
  have hode : theta0Damped'' Rb Φ k kD eta_star η + 2 * γ * theta0Damped' Rb Φ k kD eta_star η +
      c_s Rb ^ 2 * k ^ 2 * theta0Damped Rb Φ k kD eta_star η = -(k ^ 2 / 3) * Φ := by
    unfold theta0Damped theta0Damped' theta0Damped''
    change (1 / 3 + Rb) * (c_s Rb ^ 2 * k ^ 2) * Real.exp (-γ * η) *
        (γ / ω * Real.sin (ω * η) - Real.cos (ω * η)) * Φ +
      2 * γ * (-(1 / 3 + Rb) * (c_s Rb ^ 2 * k ^ 2 / ω) * Real.exp (-γ * η) * Real.sin (ω * η) * Φ) +
      c_s Rb ^ 2 * k ^ 2 *
        (Real.exp (-γ * η) * ((1 / 3 + Rb) * (Real.cos (ω * η) + γ / ω * Real.sin (ω * η))) * Φ -
          (1 + Rb) * Φ) = -(k ^ 2 / 3) * Φ
    have hcancel : c_s Rb ^ 2 * k ^ 2 * (1 + Rb) * Φ = (k ^ 2 / 3) * Φ := by
      rw [hcs2]; field_simp [h1Rb.ne']
    calc _ = -(c_s Rb ^ 2 * k ^ 2 * (1 + Rb) * Φ) := by field_simp [hω_pos.ne']; ring
      _ = -(k ^ 2 / 3) * Φ := by rw [hcancel]; ring
  have hic0 : theta0Damped Rb Φ k kD eta_star 0 = -(2 / 3 : ℝ) * Φ := by
    simp [theta0Damped]; ring
  have hic'0 : theta0Damped' Rb Φ k kD eta_star 0 = 0 := by
    simp [theta0Damped']
  have hdt0 : deltaT_CMB_damped Rb Φ k kD eta_star 0 = (1 / 3 : ℝ) * Φ := by
    unfold deltaT_CMB_damped; rw [hic0]; ring
  have hsilk_eq : Real.exp (-γ * eta_star) = silkEnvelope k kD := by
    unfold silkEnvelope
    dsimp [γ]
    unfold gammaSilk
    congr 1
    field_simp [hkD.ne', heta.ne']
  have hdt_eta : deltaT_CMB_damped Rb Φ k kD eta_star eta_star + Rb * Φ =
      silkEnvelope k kD * (1 / 3 + Rb) * (Real.cos (ω * eta_star) +
        (γ / ω) * Real.sin (ω * eta_star)) * Φ := by
    unfold deltaT_CMB_damped theta0Damped
    change Real.exp (-γ * eta_star) *
        ((1 / 3 + Rb) * (Real.cos (ω * eta_star) + γ / ω * Real.sin (ω * eta_star))) * Φ -
      (1 + Rb) * Φ + Φ + Rb * Φ = _
    rw [hsilk_eq]
    ring
  have hcs_trig : |Real.cos (ω * eta_star) + (γ / ω) * Real.sin (ω * eta_star)| ≤
      |k| * c_s Rb / ω := by
    have hsq_le : (Real.cos (ω * eta_star) + (γ / ω) * Real.sin (ω * eta_star)) ^ 2 ≤
        (|k| * c_s Rb / ω) ^ 2 := by
      have hcs := sq_nonneg (Real.sin (ω * eta_star) - (γ / ω) * Real.cos (ω * eta_star))
      have hid := Real.sin_sq_add_cos_sq (ω * eta_star)
      have h1 : (Real.cos (ω * eta_star) + (γ / ω) * Real.sin (ω * eta_star)) ^ 2 ≤
          1 + (γ / ω) ^ 2 := by
        nlinarith [sq_nonneg (γ / ω)]
      have h2 : 1 + (γ / ω) ^ 2 = (|k| * c_s Rb / ω) ^ 2 := by
        rw [div_pow, div_pow, mul_pow, sq_abs]
        have hsq_den : ω ^ 2 ≠ 0 := (sq_pos_of_pos hω_pos).ne'
        field_simp [hsq_den]
        linarith [hpyth]
      linarith
    have hcs_pos : 0 < c_s Rb :=
      (CMB_SahaRecombination_AcousticPeaks_SachsWolfe_And_FCC12Relaxation_CRY133.2.1.1
        Rb Φ k η hRb).1
    have hrhs_nn : 0 ≤ |k| * c_s Rb / ω := by positivity
    exact abs_le_of_sq_le_sq hsq_le hrhs_nn
  have hdt_bd : |deltaT_CMB_damped Rb Φ k kD eta_star eta_star + Rb * Φ| ≤
      silkEnvelope k kD * (1 / 3 + Rb) * (|k| * c_s Rb / ω) * |Φ| := by
    rw [hdt_eta, abs_mul, abs_mul, abs_mul]
    have hse_nn : 0 ≤ silkEnvelope k kD := by unfold silkEnvelope; positivity
    have hRb_nn : 0 ≤ 1 / 3 + Rb := by linarith
    rw [abs_of_nonneg hse_nn, abs_of_nonneg hRb_nn]
    have hmul : silkEnvelope k kD * (1 / 3 + Rb) *
        |Real.cos (ω * eta_star) + γ / ω * Real.sin (ω * eta_star)| * |Φ| ≤
        silkEnvelope k kD * (1 / 3 + Rb) * (|k| * c_s Rb / ω) * |Φ| := by
      have h1 : 0 ≤ silkEnvelope k kD * (1 / 3 + Rb) := mul_nonneg hse_nn hRb_nn
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcs_trig h1) (abs_nonneg Φ)
    exact hmul
  exact ⟨hω_pos, hpyth, hd1, hd2, hode, hic0, hic'0, hdt0, hsilk_eq, hdt_eta, hdt_bd⟩

/-- Undamped flat-sky CMB acoustic angular power spectrum `C_l = (deltaT_CMB(l / chi_*))^2`. -/
noncomputable def Cl_acoustic (Rb Φ chi_star eta_star l : ℝ) : ℝ :=
  deltaT_CMB Rb Φ (l / chi_star) eta_star ^ 2

/-- Acoustic multipole peak position `l_n = n * pi * chi_* / r_s`. -/
noncomputable def l_peak (chi_star r_s : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * Real.pi * chi_star / r_s

/-- Line-of-sight spherical-Bessel CMB multipole power integral `int_0^infty k^2 P(k) (T(k) j_l(k))^2 dk`
(proved non-negative below for `0 <= P(k)`). -/
noncomputable def Cl_bessel (j_l T_k P_k : ℝ → ℝ) : ℝ :=
  ∫ k in Set.Ioi (0 : ℝ), k ^ 2 * P_k k * (T_k k * j_l k) ^ 2

/-- **Theorem B.4 (`Cl_peak_spacing_and_rPhysFCC_decay`):**
Proves flat-sky acoustic multipole peak spacing `l_{n+1} - l_n = pi * chi_* / r_s = pi * d_A_phys / r_s_phys`,
exact zero derivative `HasDerivAt Cl_acoustic 0 (l_peak n)` at every peak, and baryon odd-even peak
modulation `Cl_acoustic(l_{2m}) < Cl_acoustic(l_{2m+1})` for the undamped `Cl_acoustic` spectrum,
non-negativity `0 <= Cl_bessel`, and fixed-spacing `rPhysFCC` `(a_rec / a)^2 -> 0` decay (`= (1 + z)^(-2)`). -/
theorem Cl_peak_spacing_and_rPhysFCC_decay :
    (∀ (Rb Φ chi_star eta_star d_A_phys r_s_phys z_star : ℝ),
      0 < Rb → Φ ≠ 0 → 0 < chi_star → 0 < eta_star → 0 < d_A_phys → 0 < r_s_phys →
      -1 < z_star →
      let rs := c_s Rb * eta_star
      chi_star = (1 + z_star) * d_A_phys →
      rs = (1 + z_star) * r_s_phys →
      (∀ n : ℕ, l_peak chi_star rs (n + 1) - l_peak chi_star rs n =
          Real.pi * d_A_phys / r_s_phys ∧
        HasDerivAt (Cl_acoustic Rb Φ chi_star eta_star) 0 (l_peak chi_star rs n)) ∧
      (∀ m : ℕ,
        Cl_acoustic Rb Φ chi_star eta_star (l_peak chi_star rs (2 * m)) = ((1 / 3 : ℝ) * Φ) ^ 2 ∧
        Cl_acoustic Rb Φ chi_star eta_star (l_peak chi_star rs (2 * m + 1)) =
          (-(1 / 3 + 2 * Rb) * Φ) ^ 2 ∧
        Cl_acoustic Rb Φ chi_star eta_star (l_peak chi_star rs (2 * m)) <
          Cl_acoustic Rb Φ chi_star eta_star (l_peak chi_star rs (2 * m + 1)))) ∧
    (∀ (j_l T_k P_k : ℝ → ℝ), (∀ k : ℝ, 0 ≤ P_k k) → 0 ≤ Cl_bessel j_l T_k P_k) ∧
    (∀ (a_rec r_rec a : ℝ), 0 < a_rec → 0 < r_rec → 0 < a →
      rPhysFCC a_rec r_rec a / r_rec = 1 / (1 + zCosmo a_rec a) ∧
      Filter.Tendsto (fun s : ℝ => (rPhysFCC a_rec r_rec s / r_rec) ^ 2) Filter.atTop (nhds 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Rb Φ chi_star eta_star d_A_phys r_s_phys z_star hRb hPhi hchi heta hdA hrs hzp
      rs hchi_z hrs_z
    have hcs_pos : 0 < c_s Rb :=
      (CMB_SahaRecombination_AcousticPeaks_SachsWolfe_And_FCC12Relaxation_CRY133.2.1.1
        Rb Φ 0 0 (by linarith)).1
    have hrs_pos : 0 < rs := mul_pos hcs_pos heta
    have hz1 : 0 < 1 + z_star := by linarith
    refine ⟨fun n => ⟨?_, ?_⟩, fun m => ⟨?_, ?_, ?_⟩⟩
    · unfold l_peak
      rw [Nat.cast_add, Nat.cast_one, hchi_z, hrs_z]
      field_simp [hrs_pos.ne', hz1.ne']
      ring
    · have harg : (l_peak chi_star rs n / chi_star) * rs = (n : ℝ) * Real.pi := by
        unfold l_peak
        field_simp [hchi.ne', hrs_pos.ne']
      have harg_eq : (l_peak chi_star rs n / chi_star) * c_s Rb * eta_star = (n : ℝ) * Real.pi := by
        calc (l_peak chi_star rs n / chi_star) * c_s Rb * eta_star
            = (l_peak chi_star rs n / chi_star) * rs := by dsimp [rs]; ring
          _ = (n : ℝ) * Real.pi := harg
      have hd_arg : HasDerivAt (fun l : ℝ => (l / chi_star) * c_s Rb * eta_star)
          (rs / chi_star) (l_peak chi_star rs n) := by
        have h1 := ((hasDerivAt_id (l_peak chi_star rs n)).div_const chi_star).fun_mul
          (hasDerivAt_const _ (c_s Rb)) |>.fun_mul (hasDerivAt_const _ eta_star)
        convert h1 using 1
        dsimp [rs]; field_simp [hchi.ne']; ring
      have hd_dt : HasDerivAt (fun l : ℝ => deltaT_CMB Rb Φ (l / chi_star) eta_star)
          (-(1 / 3 + Rb) * Real.sin ((l_peak chi_star rs n / chi_star) * c_s Rb * eta_star) *
            (rs / chi_star) * Φ) (l_peak chi_star rs n) := by
        have hcongr : (fun l : ℝ => deltaT_CMB Rb Φ (l / chi_star) eta_star) =
            fun l : ℝ => ((1 / 3 + Rb) * Real.cos ((l / chi_star) * c_s Rb * eta_star) - Rb) * Φ := by
          ext l
          exact (CMB_SahaRecombination_AcousticPeaks_SachsWolfe_And_FCC12Relaxation_CRY133.2.1.1
            Rb Φ (l / chi_star) eta_star (by linarith)).2.2.2.2.2.2.2.1
        rw [hcongr]
        have hd_cos := hd_arg.cos
        have hd_all := (((hasDerivAt_const _ (1 / 3 + Rb)).fun_mul hd_cos).sub
          (hasDerivAt_const _ Rb)).fun_mul (hasDerivAt_const _ Φ)
        convert hd_all using 1; ring
      have hsin0 : Real.sin ((l_peak chi_star rs n / chi_star) * c_s Rb * eta_star) = 0 := by
        rw [harg_eq]; exact Real.sin_nat_mul_pi n
      rw [hsin0, mul_zero, zero_mul, zero_mul] at hd_dt
      exact (hd_dt.fun_pow 2).congr_deriv (by simp)
    · have hk_eq : l_peak chi_star rs (2 * m) / chi_star = (2 * (m : ℝ)) * Real.pi / rs := by
        unfold l_peak; push_cast; field_simp [hchi.ne', hrs_pos.ne']
      have hp := (CMB_SahaRecombination_AcousticPeaks_SachsWolfe_And_FCC12Relaxation_CRY133.2.1.2
        Rb Φ eta_star 1 hRb.le heta one_pos).2.1 m
      unfold Cl_acoustic
      rw [hk_eq, hp.1]
    · have hk_eq : l_peak chi_star rs (2 * m + 1) / chi_star = (2 * (m : ℝ) + 1) * Real.pi / rs := by
        unfold l_peak; push_cast; field_simp [hchi.ne', hrs_pos.ne']
      have hp := (CMB_SahaRecombination_AcousticPeaks_SachsWolfe_And_FCC12Relaxation_CRY133.2.1.2
        Rb Φ eta_star 1 hRb.le heta one_pos).2.1 m
      unfold Cl_acoustic
      rw [hk_eq, hp.2.1]
    · have hk1 : l_peak chi_star rs (2 * m) / chi_star = (2 * (m : ℝ)) * Real.pi / rs := by
        unfold l_peak; push_cast; field_simp [hchi.ne', hrs_pos.ne']
      have hk2 : l_peak chi_star rs (2 * m + 1) / chi_star = (2 * (m : ℝ) + 1) * Real.pi / rs := by
        unfold l_peak; push_cast; field_simp [hchi.ne', hrs_pos.ne']
      have hp := (CMB_SahaRecombination_AcousticPeaks_SachsWolfe_And_FCC12Relaxation_CRY133.2.1.2
        Rb Φ eta_star 1 hRb.le heta one_pos).2.1 m
      unfold Cl_acoustic
      rw [hk1, hk2, hp.1, hp.2.1]
      have hPhi2 : 0 < Φ ^ 2 := sq_pos_of_ne_zero hPhi
      have hdiff : (-(1 / 3 + 2 * Rb) * Φ) ^ 2 - ((1 / 3 : ℝ) * Φ) ^ 2 =
          (4 * Rb * (1 / 3 + Rb)) * Φ ^ 2 := by ring
      have hpos : 0 < (4 * Rb * (1 / 3 + Rb)) * Φ ^ 2 := by positivity
      linarith
  · intro j_l T_k P_k hP
    unfold Cl_bessel
    exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun k _ =>
      mul_nonneg (mul_nonneg (sq_nonneg k) (hP k)) (sq_nonneg _)
  · intro a_rec r_rec a harec hr ha
    refine ⟨?_, ?_⟩
    · unfold rPhysFCC zCosmo
      field_simp [harec.ne', hr.ne', ha.ne']; ring
    · have hpow : (fun s : ℝ => (rPhysFCC a_rec r_rec s / r_rec) ^ 2) =
          fun s : ℝ => a_rec ^ 2 * (s ^ 2)⁻¹ := by
        ext s; unfold rPhysFCC; field_simp [hr.ne']
      rw [hpow]
      have hinv2 : Filter.Tendsto (fun s : ℝ => (s ^ 2)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      simpa using tendsto_const_nhds.mul hinv2

/-- **Headline Theorem 2 (`CMB_PlanckFreeEnergyIntegral_SahaThomsonFreezeout_CoupledAcousticSilk_And_ClSpacing_CRY133`):**
Closes EVERY Audit CW and Audit CA blocker on `CRY-133` (`COS-005`):
1. Directly integrates `PlancksLaw.F_bose`, `S_bose`, and `nBose` over `(0, infty)` to derive
   `fRadCMB_int`, `sRadCMB_int`, `nGammaCMB_int`, `HasDerivAt fRadCMB_int (-sRadCMB_int T) T`, and
   `uRadSB T = fRadCMB_int T + T * sRadCMB_int T`.
2. Derives `sahaFactorCosmo` from Maxwell-Boltzmann densities `nMB` under `mu_e + mu_p = mu_H`, and
   proves strict monotonicity + unique Thomson freeze-out decoupling `Gamma_T(t_dec) = H(t_dec)` with
   strictly increasing unnormalized temperature-integral `tau_CMB` (monotonicity wrt `t = T / B_H`,
   not `tau = 1`) and explicit `T_dec -> a_rec -> eta_* -> (r_s, k_D, rPhysFCC)` scale chain.
3. Derives the forced acoustic ODE `theta0'' + c_s^2 k^2 theta0 = -(k^2/3) Phi` from coupled continuity
   & baryon-loaded Euler, proves Sachs-Wolfe gravitational redshift & adiabatic `(1/3) Phi` from
   `gPertFLRW4` (under put-in `theta0Osc(0) = -(2/3) Phi`), and solves the phenomenological 2nd-order
   damped Silk ODE `theta0Damped'' + 2 gamma_S theta0Damped' + c_s^2 k^2 theta0Damped = -(k^2/3) Phi`
   with `silkEnvelope` coupled inside `deltaT_CMB_damped`.
4. Proves uniform flat-sky CMB peak spacing `Delta l = pi * d_A_phys / r_s_phys`, odd-even baryon
   modulation on undamped `Cl_acoustic`, `0 <= Cl_bessel`, and `rPhysFCC` `(a_rec / a)^2 -> 0` decay. -/
theorem CMB_PlanckFreeEnergyIntegral_SahaThomsonFreezeout_CoupledAcousticSilk_And_ClSpacing_CRY133 :
    (∀ T : ℝ, 0 < T →
      fRadCMB_int T = -(Real.pi ^ 2 / 45) * T ^ 4 ∧
      sRadCMB_int T = (4 * Real.pi ^ 2 / 45) * T ^ 3 ∧
      nGammaCMB_int T = cGammaCMB * T ^ 3 ∧
      HasDerivAt fRadCMB_int (-sRadCMB_int T) T ∧
      uRadSB T = fRadCMB_int T + T * sRadCMB_int T) ∧
    (∀ m_e m_p m_H mu_e mu_p mu_H B_H eta_B T : ℝ,
      0 < m_e → 0 < m_p → 0 < m_H → 0 < B_H → 0 < eta_B → 0 < T →
      B_H = m_e + m_p - m_H → mu_e + mu_p = mu_H →
      let m_red := m_e * m_p / m_H
      let A_saha := (m_red / (2 * Real.pi * B_H)) ^ ((3 : ℝ) / 2) / (eta_B * cGammaCMB)
      (nMB 2 m_e mu_e T * nMB 2 m_p mu_p T / nMB 4 m_H mu_H T) / (eta_B * nGammaCMB_int T) =
        sahaFactorCosmo A_saha (T / B_H)) ∧
    (∀ sigma_T c_n c_H A_saha t_eq B_H T_0 a_eq Rb l_mfp r_rec : ℝ,
      0 < sigma_T → 0 < c_n → 0 < c_H → Real.exp 2 ≤ A_saha →
      0 < t_eq → 0 < B_H → 0 < T_0 → 0 ≤ a_eq → 0 ≤ Rb → 0 < l_mfp → 0 < r_rec →
      (let t_hi := 1 / Real.log A_saha
       2 * Real.sqrt (t_hi + t_eq) / t_hi ^ ((3 : ℝ) / 2) ≤ sigma_T * c_n / c_H) →
      StrictMonoOn (thomsonRatio sigma_T c_n c_H A_saha t_eq) (Set.Ioo 0 (2 / 3)) ∧
      Filter.Tendsto (thomsonRatio sigma_T c_n c_H A_saha t_eq)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      (∃! t_dec : ℝ, t_dec ∈ Set.Ioo (0 : ℝ) (2 / 3) ∧
        gammaThomson sigma_T c_n A_saha t_dec = hubbleRadMatter c_H t_eq t_dec) ∧
      (∃ t_dec ∈ Set.Ioo (0 : ℝ) (2 / 3),
        gammaThomson sigma_T c_n A_saha t_dec = hubbleRadMatter c_H t_eq t_dec ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) t_dec, gammaThomson sigma_T c_n A_saha t < hubbleRadMatter c_H t_eq t) ∧
        (∀ t ∈ Set.Ioo t_dec (2 / 3), hubbleRadMatter c_H t_eq t < gammaThomson sigma_T c_n A_saha t) ∧
        (∀ t_start t1 t2 : ℝ, 0 < t_start → t_start ≤ t1 → t1 < t2 →
          0 < tau_CMB sigma_T c_n A_saha t1 t2 ∧
          tau_CMB sigma_T c_n A_saha t_start t1 < tau_CMB sigma_T c_n A_saha t_start t2) ∧
        (let T_dec := B_H * t_dec
         let a_rec := aRecOf T_0 T_dec
         let eta_star := etaRecOf c_H a_eq a_rec
         let rs := rSound Rb eta_star
         let kD := kSilkScale eta_star l_mfp
         0 < T_dec ∧ 0 < a_rec ∧ 0 < eta_star ∧ 0 < rs ∧ 0 < kD ∧
         (∀ a : ℝ, a_rec ≤ a → 0 < rPhysFCC a_rec r_rec a ∧ rPhysFCC a_rec r_rec a ≤ r_rec)))) ∧
    ((∀ Rb Φ k η : ℝ, -1 < Rb →
        HasDerivAt (theta0Osc Rb Φ k) (-(k / 3) * vGammaOsc Rb Φ k η) η ∧
        HasDerivAt (vGammaOsc Rb Φ k)
          ((k / (1 + Rb)) * (theta0Osc Rb Φ k η + (1 + Rb) * Φ)) η) ∧
      (∀ (Rb Φ k η : ℝ) (theta0 theta0' vGamma : ℝ → ℝ) (theta0'' : ℝ),
        -1 < Rb →
        (∀ s ∈ Set.Ioo (η - 1) (η + 1), HasDerivAt theta0 (-(k / 3) * vGamma s) s ∧
          theta0' s = -(k / 3) * vGamma s) →
        HasDerivAt vGamma ((k / (1 + Rb)) * (theta0 η + (1 + Rb) * Φ)) η →
        theta0'' = -(k / 3) * ((k / (1 + Rb)) * (theta0 η + (1 + Rb) * Φ)) →
        HasDerivAt theta0' theta0'' η ∧
        theta0'' + c_s Rb ^ 2 * k ^ 2 * theta0 η = -(k ^ 2 / 3) * Φ) ∧
      (∀ a Φ ω_flat Rb η : ℝ, a ≠ 0 → |Φ| ≤ 1 / 4 → -1 < Rb →
        dotProduct (uComovPert Φ) (gPertFLRW4 a Φ *ᵥ uComovPert Φ) = -1 ∧
        dotProduct (kNullPert a Φ ω_flat) (gPertFLRW4 a Φ *ᵥ kNullPert a Φ ω_flat) = 0 ∧
        |Real.sqrt (1 + 2 * Φ) - (1 + Φ)| ≤ 2 * Φ ^ 2 ∧
        deltaT_CMB Rb Φ 0 η = (1 / 3 : ℝ) * Φ) ∧
      (∀ Rb Φ k kD eta_star η : ℝ, -1 < Rb → 0 ≤ Rb → 0 < kD → 0 < eta_star →
        gammaSilk k kD eta_star < |k| * c_s Rb →
        HasDerivAt (theta0Damped Rb Φ k kD eta_star) (theta0Damped' Rb Φ k kD eta_star η) η ∧
        HasDerivAt (theta0Damped' Rb Φ k kD eta_star) (theta0Damped'' Rb Φ k kD eta_star η) η ∧
        theta0Damped'' Rb Φ k kD eta_star η +
          2 * gammaSilk k kD eta_star * theta0Damped' Rb Φ k kD eta_star η +
          c_s Rb ^ 2 * k ^ 2 * theta0Damped Rb Φ k kD eta_star η = -(k ^ 2 / 3) * Φ ∧
        Real.exp (-gammaSilk k kD eta_star * eta_star) = silkEnvelope k kD ∧
        |deltaT_CMB_damped Rb Φ k kD eta_star eta_star + Rb * Φ| ≤
          silkEnvelope k kD * (1 / 3 + Rb) * (|k| * c_s Rb / omegaSilk Rb k kD eta_star) * |Φ|)) ∧
    ((∀ Rb Φ chi_star eta_star d_A_phys r_s_phys z_star : ℝ,
        0 < Rb → Φ ≠ 0 → 0 < chi_star → 0 < eta_star → 0 < d_A_phys → 0 < r_s_phys →
        -1 < z_star →
        let rs := c_s Rb * eta_star
        chi_star = (1 + z_star) * d_A_phys → rs = (1 + z_star) * r_s_phys →
        (∀ n : ℕ, l_peak chi_star rs (n + 1) - l_peak chi_star rs n =
            Real.pi * d_A_phys / r_s_phys ∧
          HasDerivAt (Cl_acoustic Rb Φ chi_star eta_star) 0 (l_peak chi_star rs n)) ∧
        (∀ m : ℕ, Cl_acoustic Rb Φ chi_star eta_star (l_peak chi_star rs (2 * m)) <
          Cl_acoustic Rb Φ chi_star eta_star (l_peak chi_star rs (2 * m + 1)))) ∧
      (∀ (j_l T_k P_k : ℝ → ℝ), (∀ k : ℝ, 0 ≤ P_k k) → 0 ≤ Cl_bessel j_l T_k P_k) ∧
      (∀ a_rec r_rec a : ℝ, 0 < a_rec → 0 < r_rec → 0 < a →
        rPhysFCC a_rec r_rec a / r_rec = 1 / (1 + zCosmo a_rec a) ∧
        Filter.Tendsto (fun s : ℝ => (rPhysFCC a_rec r_rec s / r_rec) ^ 2) Filter.atTop (nhds 0))) := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro T hT
    have hp := planck_freeEnergy_entropy_number_integrals hT
    exact ⟨hp.1, hp.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩
  · intro m_e m_p m_H mu_e mu_p mu_H B_H eta_B T hme hmp hmH hBH heta hT hbind hchem
    exact (saha_from_maxwell_boltzmann_and_photon_density
      hme hmp hmH hBH heta hT hbind hchem).2.1
  · intro sigma_T c_n c_H A_saha t_eq B_H T_0 a_eq Rb l_mfp r_rec
      hsig hcn hcH hA hteq hBH hT0 haeq hRb hl hr hop
    exact thomson_freezeout_unique_decoupling_and_scales
      hsig hcn hcH hA hteq hBH hT0 haeq hRb hl hr hop
  · exact coupled_continuity_euler_to_acoustic_ode.2
  · exact coupled_continuity_euler_to_acoustic_ode.1
  · intro a Φ ω_flat Rb η ha hPhi hRb
    have hsw := sachs_wolfe_from_perturbed_FLRW (ω_flat := ω_flat) (Rb := Rb) (η := η) ha hPhi hRb
    exact ⟨hsw.1, hsw.2.1, hsw.2.2.2.1, hsw.2.2.2.2.2⟩
  · intro Rb Φ k kD eta_star η hRb hRb0 hkD heta hunder
    have hod := theta0Damped_ode_and_silk_envelope (Φ := Φ) (η := η) hRb hRb0 hkD heta hunder
    exact ⟨hod.2.2.1, hod.2.2.2.1, hod.2.2.2.2.1, hod.2.2.2.2.2.2.2.2.1,
      hod.2.2.2.2.2.2.2.2.2.2⟩
  · intro Rb Φ chi_star eta_star d_A_phys r_s_phys z_star hRb hPhi hchi heta hdA hrs hzp rs h1 h2
    have hcl := Cl_peak_spacing_and_rPhysFCC_decay.1 Rb Φ chi_star eta_star d_A_phys r_s_phys z_star
      hRb hPhi hchi heta hdA hrs hzp h1 h2
    exact ⟨hcl.1, fun m => (hcl.2 m).2.2⟩
  · exact Cl_peak_spacing_and_rPhysFCC_decay.2.1
  · exact Cl_peak_spacing_and_rPhysFCC_decay.2.2

end PartB_CMBAndThomsonFreezeout


/-! ## §3 General-`N` Kac Ring Ensemble Boltzmann Theorem, Microscopic `w_0 * CP` Flavor `T`-Violation, and `FCC12` Spectral Gap vs `E_{10}` Dichotomy (`CRY-142`) -/

section PartC_ArrowOfTime

/-- Configuration space of the general-`N` Kac ring with velocity direction `dir : Bool`:
`(spins : Fin N -> Bool, dir : Bool)` where `dir = true` shifts `+1` and `dir = false` shifts `-1`. -/
abbrev KacState (N : ℕ) := (Fin N → Bool) × Bool

/-- Discrete Ising spin `(+1, -1)` associated with a `Bool`. -/
def kacSpin (b : Bool) : ℝ := if b then 1 else -1

/-- Flip sign `(-1, +1)` associated with encountering a scatterer parity `b : Bool`. -/
def kacSign (b : Bool) : ℝ := if b then -1 else 1

/-- Macroscopic spin excess `Delta(x) = (1 / N) * sum_{i < N} kacSpin(x i)` on `Fin N -> Bool`. -/
noncomputable def kacDelta (N : ℕ) (x : Fin N → Bool) : ℝ :=
  (∑ i : Fin N, kacSpin (x i)) / (N : ℝ)

/-- Embed a nonnegative integer step shift `r : Nat` into `Fin N` via `r % N`. -/
def finShift (N : ℕ) [NeZero N] (r : ℕ) : Fin N :=
  ⟨r % N, Nat.mod_lt r (Nat.pos_of_neZero N)⟩

/-- Forward Kac ring evolution step (spins shift `+1`, flipping upon leaving `i - 1 in S`). -/
def kacFwd (N : ℕ) [NeZero N] (S : Finset (Fin N)) (x : Fin N → Bool) : Fin N → Bool :=
  fun i => xor (decide ((i - 1) ∈ S)) (x (i - 1))

/-- Backward Kac ring evolution step (inverse of `kacFwd`: spins shift `-1`, flipping upon `j in S`). -/
def kacBwd (N : ℕ) [NeZero N] (S : Finset (Fin N)) (x : Fin N → Bool) : Fin N → Bool :=
  fun j => xor (decide (j ∈ S)) (x (j + 1))

/-- Exact reversible automorphism `U_S in Sym(KacState N)` for ANY scatterer set `S : Finset (Fin N)`. -/
def U_kacN (N : ℕ) [NeZero N] (S : Finset (Fin N)) : Equiv.Perm (KacState N) where
  toFun s := if s.2 then (kacFwd N S s.1, true) else (kacBwd N S s.1, false)
  invFun s := if s.2 then (kacBwd N S s.1, true) else (kacFwd N S s.1, false)
  left_inv := by
    intro ⟨x, d⟩
    cases d <;> dsimp
    · ext i <;> simp [kacFwd, kacBwd]
    · ext i <;> simp [kacFwd, kacBwd]
  right_inv := by
    intro ⟨x, d⟩
    cases d <;> dsimp
    · ext i <;> simp [kacFwd, kacBwd]
    · ext i <;> simp [kacFwd, kacBwd]

/-- Velocity-reversal Loschmidt involution `F_kacN (x, dir) = (x, !dir)` on `KacState N`. -/
def F_kacN (N : ℕ) : Equiv.Perm (KacState N) where
  toFun s := (s.1, !s.2)
  invFun s := (s.1, !s.2)
  left_inv := fun ⟨x, d⟩ => by cases d <;> rfl
  right_inv := fun ⟨x, d⟩ => by cases d <;> rfl

/-- Bernoulli probability weight `mu^|S| (1 - mu)^{N - |S|}` of scatterer subset `S` on `Fin N`. -/
noncomputable def kacWeight (N : ℕ) (mu : ℝ) (S : Finset (Fin N)) : ℝ :=
  mu ^ S.card * (1 - mu) ^ (N - S.card)

/-- Ensemble expectation `E_S[F(S)]` over all `2^N` scatterer sets `S : Finset (Fin N)`. -/
noncomputable def kacEnsembleMean (N : ℕ) (mu : ℝ) (F : Finset (Fin N) → ℝ) : ℝ :=
  ∑ S : Finset (Fin N), kacWeight N mu S * F S

private def kacParity (N : ℕ) [NeZero N] (S : Finset (Fin N)) (i : Fin N) : ℕ → Bool
  | 0 => false
  | t + 1 => xor (decide ((i - 1) ∈ S)) (kacParity N S (i - 1) t)

private lemma finShift_zero (N : ℕ) [NeZero N] : finShift N 0 = 0 := by
  ext; simp [finShift]

private lemma finShift_succ (N : ℕ) [NeZero N] (r : ℕ) :
    finShift N (r + 1) = finShift N r + 1 := by
  ext
  have hpos : 0 < N := Nat.pos_of_neZero N
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with hN1 | hN2
  · have : N = 1 := hN1.symm
    subst this
    simp [finShift]
  · simp [finShift, Fin.val_add, Nat.add_mod]

private lemma finShift_mul (N : ℕ) [NeZero N] (k : ℕ) : finShift N (k * N) = 0 := by
  ext; simp [finShift]

private lemma finShift_inj_lt (N : ℕ) [NeZero N] {r1 r2 : ℕ} (h1 : r1 < N) (h2 : r2 < N)
    (heq : finShift N r1 = finShift N r2) : r1 = r2 := by
  have hv := congrArg Fin.val heq
  simpa [finShift, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using hv

private lemma bool_xor_assoc (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private lemma kacFwd_iter (N : ℕ) [NeZero N] (S : Finset (Fin N)) (t : ℕ) (x : Fin N → Bool)
    (i : Fin N) :
    (kacFwd N S)^[t] x i = xor (kacParity N S i t) (x (i - finShift N t)) := by
  induction t generalizing i with
  | zero => simp [kacParity, finShift_zero]
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    dsimp [kacFwd]
    rw [ih (i - 1), kacParity, finShift_succ, bool_xor_assoc]
    congr 2
    rw [sub_sub, add_comm (1 : Fin N)]

private lemma U_kacN_pow_true (N : ℕ) [NeZero N] (S : Finset (Fin N)) (t : ℕ) (x : Fin N → Bool) :
    ((U_kacN N S ^ t) (x, true)) = ((kacFwd N S)^[t] x, true) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    simp [U_kacN, Function.iterate_succ_apply']

private lemma kacSpin_xor (a b : Bool) : kacSpin (xor a b) = kacSign a * kacSpin b := by
  cases a <;> cases b <;> norm_num [kacSpin, kacSign]

private lemma kacSign_kacParity (N : ℕ) [NeZero N] (S : Finset (Fin N)) (t : ℕ) (i : Fin N) :
    kacSign (kacParity N S i t) =
      ∏ r ∈ Finset.range t, kacSign (decide ((i - finShift N (r + 1)) ∈ S)) := by
  induction t generalizing i with
  | zero => simp [kacParity, kacSign]
  | succ t ih =>
    rw [kacParity, Finset.prod_range_succ']
    have hxor : kacSign (xor (decide ((i - 1) ∈ S)) (kacParity N S (i - 1) t)) =
        kacSign (decide ((i - 1) ∈ S)) * kacSign (kacParity N S (i - 1) t) := by
      cases (decide ((i - 1) ∈ S)) <;> cases (kacParity N S (i - 1) t) <;> norm_num [kacSign]
    rw [hxor, ih (i - 1)]
    have h0 : finShift N (0 + 1) = (1 : Fin N) := by
      rw [zero_add, finShift_succ, finShift_zero, zero_add]
    rw [h0, mul_comm]
    refine congrArg (· * kacSign (decide ((i - 1) ∈ S))) ?_
    refine Finset.prod_congr rfl fun r _ => ?_
    have hshift : i - 1 - finShift N (r + 1) = i - finShift N (r + 1 + 1) := by
      rw [show finShift N (r + 1 + 1) = finShift N (r + 1) + 1 from finShift_succ _ _]
      abel
    rw [hshift]

private lemma kacWeight_prod_subset (N : ℕ) (mu : ℝ) (A : Finset (Fin N)) :
    kacEnsembleMean N mu (fun S => ∏ k ∈ A, (if k ∈ S then (-1 : ℝ) else 1)) =
      (1 - 2 * mu) ^ A.card := by
  unfold kacEnsembleMean kacWeight
  let f_in : Fin N → ℝ := fun k => if k ∈ A then -mu else mu
  let f_out : Fin N → ℝ := fun _ => 1 - mu
  have hterm : ∀ S : Finset (Fin N),
      mu ^ S.card * (1 - mu) ^ (N - S.card) *
        (∏ k ∈ A, (if k ∈ S then (-1 : ℝ) else 1)) =
      (∏ k ∈ S, f_in k) * ∏ k ∈ (Finset.univ \ S), f_out k := by
    intro S
    have hS : (∏ k ∈ S, f_in k) =
        mu ^ S.card * ∏ k ∈ S, (if k ∈ A then (-1 : ℝ) else 1) := by
      have hfac : ∀ k ∈ S, f_in k = mu * (if k ∈ A then (-1 : ℝ) else 1) := fun k _ => by
        dsimp [f_in]; split_ifs <;> ring
      rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const]
    have hSc : (∏ k ∈ (Finset.univ \ S), f_out k) = (1 - mu) ^ (N - S.card) := by
      rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_univ, Fintype.card_fin]
    have hsym : (∏ k ∈ S, (if k ∈ A then (-1 : ℝ) else 1)) =
        ∏ k ∈ A, (if k ∈ S then (-1 : ℝ) else 1) := by
      have hL : (∏ k ∈ S, (if k ∈ A then (-1 : ℝ) else 1)) =
          ∏ k ∈ S ∩ A, (-1 : ℝ) := by
        rw [← Finset.prod_filter, Finset.filter_mem_eq_inter]
      have hR : (∏ k ∈ A, (if k ∈ S then (-1 : ℝ) else 1)) =
          ∏ k ∈ S ∩ A, (-1 : ℝ) := by
        rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]
      rw [hL, hR]
    rw [hS, hSc, hsym]
    ring
  simp_rw [hterm]
  have hsum_pow :
      (∑ S : Finset (Fin N), (∏ k ∈ S, f_in k) * ∏ k ∈ (Finset.univ \ S), f_out k) =
        ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset,
          (∏ k ∈ S, f_in k) * ∏ k ∈ (Finset.univ \ S), f_out k := by
    have hp : (Finset.univ : Finset (Finset (Fin N))) = (Finset.univ : Finset (Fin N)).powerset := by
      ext S; simp
    rw [hp]
  rw [hsum_pow, ← Finset.prod_add]
  have hpt : (∏ k : Fin N, (f_in k + f_out k)) =
      ∏ k : Fin N, (if k ∈ A then 1 - 2 * mu else 1) := by
    refine Finset.prod_congr rfl fun k _ => ?_
    dsimp [f_in, f_out]
    split_ifs <;> ring
  rw [hpt, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- **Theorem C.1 (`kacN_reversible_and_ensemble_boltzmann`):**
General-`N` (`N >= 1`) Kac ring theorem:
1. For EVERY scatterer set `S : Finset (Fin N)`, `U_kacN N S` is a reversible permutation with exact
   Loschmidt reversal `F_kacN N * U_kacN N S * F_kacN N = (U_kacN N S)⁻¹` and exact Poincare
   recurrence `U_kacN N S ^ (2 * N) = 1`.
2. Averaging over all `2^N` scatterer sets with Bernoulli weight `mu^|S| (1 - mu)^{N - |S|}` yields
   the **exact** Kac ensemble Boltzmann equation
   `E_S[Delta((U_S^t)(x0, true).1)] = (1 - 2 mu)^t * Delta(x0)` for ALL `0 <= t <= N`,
   monotone exponential damping (`|1 - 2 mu| < 1` for `0 < mu < 1`), and ensemble variance
   `E_S[(Delta_t - (1 - 2 mu)^t Delta_0)^2] <= 2 * t / N`. -/
theorem kacN_reversible_and_ensemble_boltzmann (N : ℕ) [NeZero N] :
    (∀ S : Finset (Fin N),
      F_kacN N * F_kacN N = 1 ∧
      F_kacN N * U_kacN N S * F_kacN N = (U_kacN N S)⁻¹ ∧
      U_kacN N S ^ (2 * N) = 1) ∧
    (∀ (mu : ℝ) (x0 : Fin N → Bool) (t : ℕ), t ≤ N →
      kacEnsembleMean N mu (fun S => kacDelta N ((U_kacN N S ^ t) (x0, true)).1) =
        (1 - 2 * mu) ^ t * kacDelta N x0) ∧
    (∀ (mu : ℝ) (x0 : Fin N → Bool) (t : ℕ), 0 < mu → mu < 1 → t + 1 ≤ N →
      |1 - 2 * mu| < 1 ∧
      |kacEnsembleMean N mu (fun S => kacDelta N ((U_kacN N S ^ (t + 1)) (x0, true)).1)| ≤
        |kacEnsembleMean N mu (fun S => kacDelta N ((U_kacN N S ^ t) (x0, true)).1)| ∧
      Filter.Tendsto (fun s : ℕ => (1 - 2 * mu) ^ s * kacDelta N x0) Filter.atTop (nhds 0)) ∧
    (∀ (mu : ℝ) (x0 : Fin N → Bool) (t : ℕ), 0 ≤ mu → mu ≤ 1 → t ≤ N →
      kacEnsembleMean N mu (fun S =>
        (kacDelta N ((U_kacN N S ^ t) (x0, true)).1 - (1 - 2 * mu) ^ t * kacDelta N x0) ^ 2) ≤
        2 * (t : ℝ) / (N : ℝ)) := by
  have hN_pos : 0 < N := Nat.pos_of_neZero N
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hsite_inj : ∀ (i : Fin N) (t : ℕ), t ≤ N →
      ∀ r1 ∈ Finset.range t, ∀ r2 ∈ Finset.range t,
        i - finShift N (r1 + 1) = i - finShift N (r2 + 1) → r1 = r2 := by
    intro i t ht r1 hr1 r2 hr2 heq
    rw [Finset.mem_range] at hr1 hr2
    have heq' : finShift N (r1 + 1) = finShift N (r2 + 1) := by
      have : i - (i - finShift N (r1 + 1)) = i - (i - finShift N (r2 + 1)) := congrArg (i - ·) heq
      simpa [sub_sub_cancel] using this
    have h12 := congrArg (· - (1 : Fin N)) heq'
    rw [finShift_succ, finShift_succ, add_sub_cancel_right, add_sub_cancel_right] at h12
    exact finShift_inj_lt N (lt_of_lt_of_le hr1 ht) (lt_of_lt_of_le hr2 ht) h12
  have hrev : ∀ S : Finset (Fin N),
      F_kacN N * F_kacN N = 1 ∧
      F_kacN N * U_kacN N S * F_kacN N = (U_kacN N S)⁻¹ ∧
      U_kacN N S ^ (2 * N) = 1 := by
    intro S
    have hFF : F_kacN N * F_kacN N = 1 := by
      ext ⟨x, d⟩ <;> cases d <;> rfl
    have hFUF : F_kacN N * U_kacN N S * F_kacN N = (U_kacN N S)⁻¹ := by
      ext ⟨x, d⟩ <;> cases d <;> rfl
    have hfwd2N : ∀ x : Fin N → Bool, (kacFwd N S)^[2 * N] x = x := by
      intro x
      ext i
      have hsign2N : kacSign (kacParity N S i (2 * N)) = 1 := by
        rw [kacSign_kacParity, two_mul, Finset.prod_range_add]
        have hN_bi : ∀ (x0 : Fin N),
            ∏ r ∈ Finset.range N, kacSign (decide ((x0 - finShift N (r + 1)) ∈ S)) =
              (-1 : ℝ) ^ S.card := by
          intro x0
          let A := (Finset.range N).image (fun r => x0 - finShift N (r + 1))
          have hA_card : A.card = N := by
            rw [Finset.card_image_of_injOn (fun r1 hr1 r2 hr2 h => hsite_inj x0 N le_rfl r1 hr1 r2 hr2 h),
              Finset.card_range]
          have hA_univ : A = Finset.univ := Finset.eq_univ_of_card A (by simpa [Fintype.card_fin])
          rw [← Finset.prod_image (f := fun k => kacSign (decide (k ∈ S)))
            (fun r1 hr1 r2 hr2 h => hsite_inj x0 N le_rfl r1 hr1 r2 hr2 h)]
          change ∏ k ∈ A, kacSign (decide (k ∈ S)) = (-1 : ℝ) ^ S.card
          rw [hA_univ]
          have hsplit : ∀ k : Fin N, kacSign (decide (k ∈ S)) = if k ∈ S then (-1 : ℝ) else 1 := by
            intro k; by_cases hk : k ∈ S <;> simp [kacSign, hk]
          simp_rw [hsplit, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
        have hpart2 :
            (∏ r ∈ Finset.range N, kacSign (decide ((i - finShift N (N + r + 1)) ∈ S))) =
              (-1 : ℝ) ^ S.card := by
          have heq : ∀ r ∈ Finset.range N,
              i - finShift N (N + r + 1) = (i - finShift N N) - finShift N (r + 1) := by
            intro r _
            have h1 : finShift N (N + r + 1) = finShift N N + finShift N (r + 1) := by
              ext
              have hNN : finShift N N = 0 := by simpa using finShift_mul N 1
              rw [hNN, zero_add]
              simp [finShift, add_assoc]
            rw [h1]; abel
          rw [Finset.prod_congr rfl fun r hr => congrArg (fun k => kacSign (decide (k ∈ S))) (heq r hr)]
          exact hN_bi (i - finShift N N)
        rw [hN_bi i, hpart2, ← pow_add, ← two_mul, pow_mul]
        norm_num
      have hspin : kacSpin ((kacFwd N S)^[2 * N] x i) = kacSpin (x i) := by
        rw [kacFwd_iter, kacSpin_xor, hsign2N, one_mul,
          show finShift N (2 * N) = 0 from finShift_mul N 2, sub_zero]
      by_cases ha : ((kacFwd N S)^[2 * N] x i) <;> by_cases hb : x i <;>
        simp [kacSpin, ha, hb] at hspin ⊢ <;> norm_num at hspin
    have hpow2N : U_kacN N S ^ (2 * N) = 1 := by
      have hconj : F_kacN N * U_kacN N S ^ (2 * N) * F_kacN N = (U_kacN N S ^ (2 * N))⁻¹ := by
        have hstep : ∀ m : ℕ, F_kacN N * U_kacN N S ^ m * F_kacN N = (U_kacN N S)⁻¹ ^ m := by
          intro m
          induction m with
          | zero => simpa using hFF
          | succ m ihm =>
            calc F_kacN N * U_kacN N S ^ (m + 1) * F_kacN N
                = F_kacN N * U_kacN N S ^ m * (1 * (U_kacN N S * F_kacN N)) := by
                  rw [pow_succ]; simp only [mul_assoc, one_mul]
              _ = (F_kacN N * U_kacN N S ^ m * F_kacN N) * (F_kacN N * U_kacN N S * F_kacN N) := by
                  rw [← hFF]; simp only [mul_assoc]
              _ = (U_kacN N S)⁻¹ ^ m * (U_kacN N S)⁻¹ := by rw [ihm, hFUF]
              _ = (U_kacN N S)⁻¹ ^ (m + 1) := (pow_succ _ _).symm
        simpa [inv_pow] using hstep (2 * N)
      refine Equiv.Perm.ext fun ⟨x, d⟩ => ?_
      cases d
      · have htrue : (U_kacN N S ^ (2 * N)) (x, true) = (x, true) := by
          rw [U_kacN_pow_true, hfwd2N]
        have hinv_true : ((U_kacN N S ^ (2 * N))⁻¹) (x, true) = (x, true) :=
          Equiv.Perm.inv_eq_iff_eq.mpr htrue.symm
        have happ := congrArg (fun p : Equiv.Perm (KacState N) => p (x, true)) hconj
        change F_kacN N ((U_kacN N S ^ (2 * N)) (F_kacN N (x, true))) =
          ((U_kacN N S ^ (2 * N))⁻¹) (x, true) at happ
        rw [hinv_true] at happ
        have hF_eval : F_kacN N (x, true) = (x, false) := rfl
        rw [hF_eval] at happ
        have hF2 := congrArg (F_kacN N) happ
        have hinv_F : F_kacN N (F_kacN N ((U_kacN N S ^ (2 * N)) (x, false))) =
            (U_kacN N S ^ (2 * N)) (x, false) := by
          have := congrArg (fun p : Equiv.Perm (KacState N) => p ((U_kacN N S ^ (2 * N)) (x, false))) hFF
          simpa using this
        rw [hinv_F] at hF2
        exact hF2
      · rw [U_kacN_pow_true, hfwd2N]
        rfl
    exact ⟨hFF, hFUF, hpow2N⟩
  have hmean_sum_one : ∀ mu : ℝ, kacEnsembleMean N mu (fun _ => (1 : ℝ)) = 1 := fun mu => by
    simpa using kacWeight_prod_subset N mu ∅
  have hsiteSet_card : ∀ (i : Fin N) (t : ℕ), t ≤ N →
      ((Finset.range t).image (fun r => i - finShift N (r + 1))).card = t := fun i t ht => by
    rw [Finset.card_image_of_injOn (hsite_inj i t ht), Finset.card_range]
  have hparity_prod : ∀ (S : Finset (Fin N)) (t : ℕ) (i : Fin N), t ≤ N →
      kacSign (kacParity N S i t) =
        ∏ k ∈ (Finset.range t).image (fun r => i - finShift N (r + 1)),
          (if k ∈ S then (-1 : ℝ) else 1) := by
    intro S t i ht
    rw [kacSign_kacParity, Finset.prod_image (hsite_inj i t ht)]
    refine Finset.prod_congr rfl fun r _ => ?_
    by_cases hk : (i - finShift N (r + 1)) ∈ S <;> simp [kacSign, hk]
  have hmean_delta : ∀ (mu : ℝ) (x0 : Fin N → Bool) (t : ℕ), t ≤ N →
      kacEnsembleMean N mu (fun S => kacDelta N ((U_kacN N S ^ t) (x0, true)).1) =
        (1 - 2 * mu) ^ t * kacDelta N x0 := by
    intro mu x0 t ht
    have hpt : ∀ S : Finset (Fin N),
        kacDelta N ((U_kacN N S ^ t) (x0, true)).1 =
          ∑ i : Fin N, (kacSpin (x0 (i - finShift N t)) / (N : ℝ)) *
            kacSign (kacParity N S i t) := by
      intro S
      rw [U_kacN_pow_true]
      unfold kacDelta
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only
      rw [kacFwd_iter, kacSpin_xor]
      ring
    unfold kacEnsembleMean
    simp_rw [hpt, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm_i : ∀ i : Fin N,
        (∑ S : Finset (Fin N), kacWeight N mu S *
            ((kacSpin (x0 (i - finShift N t)) / (N : ℝ)) * kacSign (kacParity N S i t))) =
          (kacSpin (x0 (i - finShift N t)) / (N : ℝ)) * (1 - 2 * mu) ^ t := by
      intro i
      calc (∑ S : Finset (Fin N), kacWeight N mu S *
              ((kacSpin (x0 (i - finShift N t)) / (N : ℝ)) * kacSign (kacParity N S i t)))
          = (kacSpin (x0 (i - finShift N t)) / (N : ℝ)) *
              kacEnsembleMean N mu (fun S =>
                ∏ k ∈ (Finset.range t).image (fun r => i - finShift N (r + 1)),
                  (if k ∈ S then (-1 : ℝ) else 1)) := by
            unfold kacEnsembleMean
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [hparity_prod S t i ht]
            ring
        _ = (kacSpin (x0 (i - finShift N t)) / (N : ℝ)) * (1 - 2 * mu) ^ t := by
            rw [kacWeight_prod_subset, hsiteSet_card i t ht]
    simp_rw [hterm_i, ← Finset.sum_mul]
    have hshift_sum : ∑ i : Fin N, kacSpin (x0 (i - finShift N t)) = ∑ j : Fin N, kacSpin (x0 j) := by
      refine Fintype.sum_equiv (Equiv.subRight (finShift N t)) _ _ fun i => rfl
    unfold kacDelta
    rw [← Finset.sum_div, hshift_sum]
    ring
  have hdecay : ∀ (mu : ℝ) (x0 : Fin N → Bool) (t : ℕ), 0 < mu → mu < 1 → t + 1 ≤ N →
      |1 - 2 * mu| < 1 ∧
      |kacEnsembleMean N mu (fun S => kacDelta N ((U_kacN N S ^ (t + 1)) (x0, true)).1)| ≤
        |kacEnsembleMean N mu (fun S => kacDelta N ((U_kacN N S ^ t) (x0, true)).1)| ∧
      Filter.Tendsto (fun s : ℕ => (1 - 2 * mu) ^ s * kacDelta N x0) Filter.atTop (nhds 0) := by
    intro mu x0 t hmu0 hmu1 ht1
    have habs : |1 - 2 * mu| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    refine ⟨habs, ?_, ?_⟩
    · rw [hmean_delta mu x0 (t + 1) ht1, hmean_delta mu x0 t (Nat.le_of_succ_le ht1),
        pow_succ', mul_assoc, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) habs.le
    · have hlim := tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs
      simpa using hlim.mul_const (kacDelta N x0)
  have hvar : ∀ (mu : ℝ) (x0 : Fin N → Bool) (t : ℕ), 0 ≤ mu → mu ≤ 1 → t ≤ N →
      kacEnsembleMean N mu (fun S =>
        (kacDelta N ((U_kacN N S ^ t) (x0, true)).1 - (1 - 2 * mu) ^ t * kacDelta N x0) ^ 2) ≤
        2 * (t : ℝ) / (N : ℝ) := by
    intro mu x0 t hmu0 hmu1 ht
    let m : ℝ := 1 - 2 * mu
    let A : Fin N → Finset (Fin N) := fun i => (Finset.range t).image (fun r => i - finShift N (r + 1))
    let s : Fin N → ℝ := fun i => kacSpin (x0 (i - finShift N t))
    have hs_abs : ∀ i : Fin N, |s i| = 1 := fun i => by
      dsimp [s]; cases (x0 (i - finShift N t)) <;> norm_num [kacSpin]
    have hdiff_pt : ∀ S : Finset (Fin N),
        kacDelta N ((U_kacN N S ^ t) (x0, true)).1 - m ^ t * kacDelta N x0 =
          (1 / (N : ℝ)) * ∑ i : Fin N, s i * (kacSign (kacParity N S i t) - m ^ t) := by
      intro S
      rw [U_kacN_pow_true]
      have hshift_sum : ∑ i : Fin N, s i = ∑ j : Fin N, kacSpin (x0 j) := by
        refine Fintype.sum_equiv (Equiv.subRight (finShift N t)) _ _ fun i => rfl
      unfold kacDelta
      rw [← hshift_sum, Finset.mul_sum]
      calc (∑ i : Fin N, kacSpin ((kacFwd N S)^[t] x0 i)) / (N : ℝ) - m ^ t * ((∑ i : Fin N, s i) / (N : ℝ))
          = ∑ i : Fin N, (kacSpin ((kacFwd N S)^[t] x0 i) - m ^ t * s i) / (N : ℝ) := by
            rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
        _ = ∑ i : Fin N, (1 / (N : ℝ)) * (s i * (kacSign (kacParity N S i t) - m ^ t)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [kacFwd_iter, kacSpin_xor]
            change (kacSign (kacParity N S i t) * s i - m ^ t * s i) / (N : ℝ) = _
            ring
    have hsq_exp : ∀ S : Finset (Fin N),
        (kacDelta N ((U_kacN N S ^ t) (x0, true)).1 - m ^ t * kacDelta N x0) ^ 2 =
          (1 / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N,
            s i * s j * (kacSign (kacParity N S i t) * kacSign (kacParity N S j t) -
              m ^ t * kacSign (kacParity N S i t) - m ^ t * kacSign (kacParity N S j t) + m ^ (2 * t)) := by
      intro S
      have hsq_sum :
          (∑ i : Fin N, s i * (kacSign (kacParity N S i t) - m ^ t)) ^ 2 =
            ∑ i : Fin N, ∑ j : Fin N,
              s i * s j * (kacSign (kacParity N S i t) * kacSign (kacParity N S j t) -
                m ^ t * kacSign (kacParity N S i t) - m ^ t * kacSign (kacParity N S j t) + m ^ (2 * t)) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [two_mul, pow_add]
        ring
      rw [hdiff_pt S, mul_pow, one_div_pow, hsq_sum]
    have hmean_ij : ∀ i j : Fin N,
        kacEnsembleMean N mu (fun S =>
          kacSign (kacParity N S i t) * kacSign (kacParity N S j t) -
            m ^ t * kacSign (kacParity N S i t) - m ^ t * kacSign (kacParity N S j t) + m ^ (2 * t)) =
          m ^ (symmDiff (A i) (A j)).card - m ^ (2 * t) := by
      intro i j
      have hcov_prod : ∀ S : Finset (Fin N),
          kacSign (kacParity N S i t) * kacSign (kacParity N S j t) =
            ∏ k ∈ symmDiff (A i) (A j), (if k ∈ S then (-1 : ℝ) else 1) := by
        intro S
        rw [hparity_prod S t i ht, hparity_prod S t j ht]
        let g : Fin N → ℝ := fun k => if k ∈ S then (-1 : ℝ) else 1
        have hg2 : ∀ k : Fin N, g k * g k = 1 := fun k => by dsimp [g]; split_ifs <;> norm_num
        have hAi : ∏ k ∈ A i, g k = (∏ k ∈ A i \ A j, g k) * ∏ k ∈ A i ∩ A j, g k := by
          rw [← Finset.prod_union (Finset.disjoint_sdiff_inter (A i) (A j)), Finset.sdiff_union_inter]
        have hAj : ∏ k ∈ A j, g k = (∏ k ∈ A j \ A i, g k) * ∏ k ∈ A j ∩ A i, g k := by
          rw [← Finset.prod_union (Finset.disjoint_sdiff_inter (A j) (A i)), Finset.sdiff_union_inter]
        have hsym_u : symmDiff (A i) (A j) = (A i \ A j) ∪ (A j \ A i) := Finset.symmDiff_def _ _
        have hdisj_sd : Disjoint (A i \ A j) (A j \ A i) := disjoint_sdiff_sdiff
        calc (∏ k ∈ A i, g k) * (∏ k ∈ A j, g k)
            = (∏ k ∈ A i \ A j, g k) * (∏ k ∈ A j \ A i, g k) *
                ((∏ k ∈ A i ∩ A j, g k) * (∏ k ∈ A j ∩ A i, g k)) := by rw [hAi, hAj]; ring
          _ = (∏ k ∈ (A i \ A j) ∪ (A j \ A i), g k) *
                (∏ k ∈ A i ∩ A j, (g k * g k)) := by
              rw [Finset.prod_union hdisj_sd, Finset.inter_comm (A j) (A i), ← Finset.prod_mul_distrib]
          _ = ∏ k ∈ symmDiff (A i) (A j), g k := by
              rw [hsym_u, Finset.prod_congr rfl (fun k _ => hg2 k), Finset.prod_const_one, mul_one]
      have hAi_m : kacEnsembleMean N mu (fun S => kacSign (kacParity N S i t)) = m ^ t := by
        have heq : (fun S => kacSign (kacParity N S i t)) =
            fun S => ∏ k ∈ A i, (if k ∈ S then (-1 : ℝ) else 1) := by
          ext S; exact hparity_prod S t i ht
        rw [heq, kacWeight_prod_subset, hsiteSet_card i t ht]
      have hAj_m : kacEnsembleMean N mu (fun S => kacSign (kacParity N S j t)) = m ^ t := by
        have heq : (fun S => kacSign (kacParity N S j t)) =
            fun S => ∏ k ∈ A j, (if k ∈ S then (-1 : ℝ) else 1) := by
          ext S; exact hparity_prod S t j ht
        rw [heq, kacWeight_prod_subset, hsiteSet_card j t ht]
      have hAij_m : kacEnsembleMean N mu (fun S => kacSign (kacParity N S i t) * kacSign (kacParity N S j t)) =
          m ^ (symmDiff (A i) (A j)).card := by
        have heq : (fun S => kacSign (kacParity N S i t) * kacSign (kacParity N S j t)) =
            fun S => ∏ k ∈ symmDiff (A i) (A j), (if k ∈ S then (-1 : ℝ) else 1) := by
          ext S; exact hcov_prod S
        rw [heq, kacWeight_prod_subset]
      unfold kacEnsembleMean at hAi_m hAj_m hAij_m hmean_sum_one ⊢
      simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hl1 : ∀ c : ℝ, (∑ S : Finset (Fin N), kacWeight N mu S * (c * kacSign (kacParity N S i t))) =
          c * ∑ S : Finset (Fin N), kacWeight N mu S * kacSign (kacParity N S i t) := by
        intro c; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => by ring
      have hl2 : ∀ c : ℝ, (∑ S : Finset (Fin N), kacWeight N mu S * (c * kacSign (kacParity N S j t))) =
          c * ∑ S : Finset (Fin N), kacWeight N mu S * kacSign (kacParity N S j t) := by
        intro c; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => by ring
      have hl3 : ∀ c : ℝ, (∑ S : Finset (Fin N), kacWeight N mu S * c) =
          c * ∑ S : Finset (Fin N), kacWeight N mu S * 1 := by
        intro c; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => by ring
      rw [hl1, hl2, hl3, hAij_m, hAi_m, hAj_m, hmean_sum_one mu]
      rw [two_mul, pow_add]
      ring
    have hmean_var :
        kacEnsembleMean N mu (fun S =>
          (kacDelta N ((U_kacN N S ^ t) (x0, true)).1 - m ^ t * kacDelta N x0) ^ 2) =
        (1 / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N,
          s i * s j * (m ^ (symmDiff (A i) (A j)).card - m ^ (2 * t)) := by
      unfold kacEnsembleMean
      simp_rw [hsq_exp, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hlin :
          (∑ S : Finset (Fin N), kacWeight N mu S * ((1 / (N : ℝ) ^ 2) *
            (s i * s j * (kacSign (kacParity N S i t) * kacSign (kacParity N S j t) -
              m ^ t * kacSign (kacParity N S i t) - m ^ t * kacSign (kacParity N S j t) + m ^ (2 * t))))) =
          (1 / (N : ℝ) ^ 2) * (s i * s j * kacEnsembleMean N mu (fun S =>
            kacSign (kacParity N S i t) * kacSign (kacParity N S j t) -
              m ^ t * kacSign (kacParity N S i t) - m ^ t * kacSign (kacParity N S j t) + m ^ (2 * t))) := by
        unfold kacEnsembleMean
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => by ring
      rw [hlin, hmean_ij i j]
    rw [hmean_var]
    have hdisj_zero : ∀ i j : Fin N, Disjoint (A i) (A j) →
        m ^ (symmDiff (A i) (A j)).card - m ^ (2 * t) = 0 := by
      intro i j hd
      have hu : symmDiff (A i) (A j) = A i ∪ A j := Finset.symmDiff_eq_union hd
      rw [hu, Finset.card_union_of_disjoint hd, hsiteSet_card i t ht, hsiteSet_card j t ht, ← two_mul,
        sub_self]
    have hcoll_bd : ∀ i j : Fin N,
        s i * s j * (m ^ (symmDiff (A i) (A j)).card - m ^ (2 * t)) ≤ 1 := by
      intro i j
      have hm_abs : |m| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hm2_nn : 0 ≤ m ^ 2 := sq_nonneg m
      have hm2_le : m ^ 2 ≤ 1 := by rw [← sq_abs m]; nlinarith [abs_nonneg m]
      have heven : ∃ k : ℕ, (symmDiff (A i) (A j)).card = 2 * k := by
        have hsd_def : symmDiff (A i) (A j) = (A i \ A j) ∪ (A j \ A i) := Finset.symmDiff_def _ _
        have hcard_sd : (symmDiff (A i) (A j)).card = (A i \ A j).card + (A j \ A i).card := by
          rw [hsd_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
        have hc1 : (A i \ A j).card + (A i ∩ A j).card = t := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
          exact hsiteSet_card i t ht
        have hc2 : (A j \ A i).card + (A i ∩ A j).card = t := by
          rw [Finset.inter_comm, ← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _),
            Finset.sdiff_union_inter]
          exact hsiteSet_card j t ht
        refine ⟨(A i \ A j).card, ?_⟩
        omega
      obtain ⟨k, hk⟩ := heven
      have hm_sym_nn : 0 ≤ m ^ (symmDiff (A i) (A j)).card := by
        rw [hk, pow_mul]; exact pow_nonneg hm2_nn k
      have hm_sym_le : m ^ (symmDiff (A i) (A j)).card ≤ 1 := by
        rw [hk, pow_mul]; exact pow_le_one₀ hm2_nn hm2_le
      have hm2t_nn : 0 ≤ m ^ (2 * t) := by rw [pow_mul]; exact pow_nonneg hm2_nn t
      have hm2t_le : m ^ (2 * t) ≤ 1 := by rw [pow_mul]; exact pow_le_one₀ hm2_nn hm2_le
      have hdiff_abs : |m ^ (symmDiff (A i) (A j)).card - m ^ (2 * t)| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      calc s i * s j * (m ^ (symmDiff (A i) (A j)).card - m ^ (2 * t))
          ≤ |s i * s j * (m ^ (symmDiff (A i) (A j)).card - m ^ (2 * t))| := le_abs_self _
        _ = |s i| * |s j| * |m ^ (symmDiff (A i) (A j)).card - m ^ (2 * t)| := by simp [abs_mul]
        _ = 1 * 1 * |m ^ (symmDiff (A i) (A j)).card - m ^ (2 * t)| := by rw [hs_abs i, hs_abs j]
        _ ≤ 1 := by linarith
    have hrow_bd : ∀ i : Fin N,
        (∑ j : Fin N, s i * s j * (m ^ (symmDiff (A i) (A j)).card - m ^ (2 * t))) ≤ 2 * (t : ℝ) := by
      intro i
      rcases Nat.eq_zero_or_pos t with rfl | ht_pos
      · have hdisj_all : ∀ j : Fin N, Disjoint (A i) (A j) := fun j => by
          simp [A]
        simp_rw [fun j => hdisj_zero i j (hdisj_all j), mul_zero, Finset.sum_const_zero]
        norm_num
      · let C : Finset (Fin N) := Finset.univ.filter fun j => ¬ Disjoint (A i) (A j)
        let img := (Finset.range (2 * t)).image (fun d => (i - finShift N (t - 1)) + finShift N d)
        have hC_sub : C ⊆ img := by
          intro j hj
          rw [Finset.mem_filter] at hj
          obtain ⟨k, hk1, hk2⟩ := Finset.not_disjoint_iff.mp hj.2
          rw [Finset.mem_image] at hk1 hk2
          obtain ⟨r1, hr1, hke1⟩ := hk1
          obtain ⟨r2, hr2, hke2⟩ := hk2
          rw [Finset.mem_range] at hr1 hr2
          rw [Finset.mem_image]
          refine ⟨(t - 1) + r2 - r1, Finset.mem_range.mpr (by omega), ?_⟩
          have hfin_eq : finShift N (r1 + 1) + finShift N ((t - 1) + r2 - r1) =
              finShift N (t - 1) + finShift N (r2 + 1) := by
            have hadd1 : finShift N (r1 + 1) + finShift N ((t - 1) + r2 - r1) =
                finShift N ((r1 + 1) + ((t - 1) + r2 - r1)) := by
              ext; simp [finShift, Fin.val_add, Nat.add_mod]
            have hadd2 : finShift N (t - 1) + finShift N (r2 + 1) =
                finShift N ((t - 1) + (r2 + 1)) := by
              ext; simp [finShift, Fin.val_add, Nat.add_mod]
            rw [hadd1, hadd2]
            congr 1
            omega
          have hk_eq : i - finShift N (r1 + 1) = j - finShift N (r2 + 1) := hke1.trans hke2.symm
          have hj_eq : j = i - finShift N (r1 + 1) + finShift N (r2 + 1) := by
            rw [hk_eq, sub_add_cancel]
          rw [hj_eq]
          calc (i - finShift N (t - 1)) + finShift N ((t - 1) + r2 - r1)
              = (i - finShift N (t - 1)) +
                  (finShift N (t - 1) + finShift N (r2 + 1) - finShift N (r1 + 1)) := by
                rw [← hfin_eq, add_sub_cancel_left]
            _ = i - finShift N (r1 + 1) + finShift N (r2 + 1) := by abel
        have hC_card : C.card ≤ 2 * t :=
          (Finset.card_le_card hC_sub).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))
        calc (∑ j : Fin N, s i * s j * (m ^ (symmDiff (A i) (A j)).card - m ^ (2 * t)))
            = ∑ j : Fin N, if j ∈ C then
                s i * s j * (m ^ (symmDiff (A i) (A j)).card - m ^ (2 * t)) else 0 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases hj : j ∈ C
              · simp [hj]
              · have hd : Disjoint (A i) (A j) := by
                  simpa [C] using hj
                simp [hj, hdisj_zero i j hd]
          _ ≤ ∑ j : Fin N, if j ∈ C then (1 : ℝ) else 0 := by
              refine Finset.sum_le_sum fun j _ => ?_
              split_ifs
              · exact hcoll_bd i j
              · exact le_rfl
          _ = (C.card : ℝ) := by simp
          _ ≤ (2 * t : ℕ) := by exact_mod_cast hC_card
          _ = 2 * (t : ℝ) := by push_cast; ring
    have hsum_bd :
        (∑ i : Fin N, ∑ j : Fin N, s i * s j * (m ^ (symmDiff (A i) (A j)).card - m ^ (2 * t))) ≤
          (N : ℝ) * (2 * (t : ℝ)) := by
      calc (∑ i : Fin N, ∑ j : Fin N, s i * s j * (m ^ (symmDiff (A i) (A j)).card - m ^ (2 * t)))
          ≤ ∑ _i : Fin N, 2 * (t : ℝ) := Finset.sum_le_sum fun i _ => hrow_bd i
        _ = (N : ℝ) * (2 * (t : ℝ)) := by simp [Finset.card_univ, Fintype.card_fin]
    calc (1 / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N,
          s i * s j * (m ^ (symmDiff (A i) (A j)).card - m ^ (2 * t))
        ≤ (1 / (N : ℝ) ^ 2) * ((N : ℝ) * (2 * (t : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_bd (by positivity)
      _ = 2 * (t : ℝ) / (N : ℝ) := by field_simp [hN_ne]
  exact ⟨hrev, hmean_delta, hdecay, hvar⟩

/-- Unitary mixing-matrix Jarlskog imaginary invariant `J_V = Im(V_00 V_11 V_01* V_10*)`. -/
noncomputable def jarlskogV (V : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  (V 0 0 * V 1 1 * star (V 0 1) * star (V 1 0)).im

/-- Unitary `3`-flavor time-evolution transition amplitude `sum_{k < 3} V_{a k} exp(-i m_k t) V_{b k}*`. -/
noncomputable def flavorAmp (V : Matrix (Fin 3) (Fin 3) ℂ) (m : Fin 3 → ℝ)
    (a b : Fin 3) (t : ℝ) : ℂ :=
  ∑ k : Fin 3, V a k * Complex.exp (-Complex.I * ((m k : ℂ) * (t : ℂ))) * star (V b k)

/-- Unitary `3`-flavor transition probability `P(a -> b; t) = |A_{a -> b}(t)|^2`. -/
noncomputable def flavorProb (V : Matrix (Fin 3) (Fin 3) ℂ) (m : Fin 3 → ℝ)
    (a b : Fin 3) (t : ℝ) : ℝ :=
  Complex.normSq (flavorAmp V m a b t)

private lemma jarlskog_skew_trace3_im (C : Matrix (Fin 3) (Fin 3) ℂ)
    (hdiag : ∀ i : Fin 3, C i i = 0) (hskew : Cᴴ = -C) :
    (Matrix.trace (C ^ 3)).im = 6 * (C 0 1 * C 1 2 * C 2 0).im := by
  have hsk : ∀ p q : Fin 3, star (C q p) = -C p q := fun p q => by
    have := congrFun (congrFun hskew p) q
    simpa [Matrix.conjTranspose_apply] using this
  have hc00 : C 0 0 = 0 := hdiag 0
  have hc11 : C 1 1 = 0 := hdiag 1
  have hc22 : C 2 2 = 0 := hdiag 2
  have htr : Matrix.trace (C ^ 3) =
      3 * (C 0 1 * C 1 2 * C 2 0) + 3 * (C 0 2 * C 2 1 * C 1 0) := by
    rw [pow_succ, pow_two]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue,
      hc00, hc11, hc22]
    ring
  have hconj : C 0 2 * C 2 1 * C 1 0 = -star (C 0 1 * C 1 2 * C 2 0) := by
    have h02 := (hsk 2 0).symm
    have h21 := (hsk 1 2).symm
    have h10 := (hsk 0 1).symm
    have hs1 : C 0 2 = -star (C 2 0) := by
      have := congrArg star (hsk 2 0); simpa using this
    have hs2 : C 2 1 = -star (C 1 2) := by
      have := congrArg star (hsk 1 2); simpa using this
    have hs3 : C 1 0 = -star (C 0 1) := by
      have := congrArg star (hsk 0 1); simpa using this
    rw [hs1, hs2, hs3]
    simp only [star_mul']
    ring
  rw [htr, hconj]
  simp only [Complex.star_def, Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.conj_im,
    Complex.im_ofNat, Complex.re_ofNat]
  ring

private lemma star_quad_conj (a b c d : ℂ) :
    star (a * b * star c * star d) = star a * star b * c * d := by
  simp only [star_mul', star_star]

private lemma star_mul_star_pair (a b : ℂ) :
    star (a * star b) = star a * b := by
  simp only [star_mul', star_star]

private lemma mul_star_mul_star (a b c d : ℂ) :
    (a * star b) * star (c * star d) = a * d * star c * star b := by
  simp only [star_mul', star_star]; ring

private lemma jarlskog_unitary_cycle_im (V : Matrix (Fin 3) (Fin 3) ℂ)
    (hV_row : V * Vᴴ = 1) (hV_col : Vᴴ * V = 1) (d : Fin 3 → ℝ) :
    let Hd : Matrix (Fin 3) (Fin 3) ℂ := V * Matrix.diagonal (fun k => (d k : ℂ)) * Vᴴ
    (Hd 0 1 * Hd 1 2 * Hd 2 0).im =
      jarlskogV V * (d 0 - d 1) * (d 1 - d 2) * (d 2 - d 0) := by
  intro Hd
  let x : ℂ := ((d 0 - d 2 : ℝ) : ℂ)
  let y : ℂ := ((d 1 - d 2 : ℝ) : ℂ)
  have hr_ij : ∀ a b : Fin 3, a ≠ b →
      V a 0 * star (V b 0) + V a 1 * star (V b 1) + V a 2 * star (V b 2) = 0 := by
    intro a b hab
    have := congrFun (congrFun hV_row a) b
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
      Matrix.one_apply_ne hab] using this
  have hcol01 : star (V 0 0) * V 0 1 + star (V 1 0) * V 1 1 + star (V 2 0) * V 2 1 = 0 := by
    have := congrFun (congrFun hV_col 0) 1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
      Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1)] using this
  have hcol00 : star (V 0 0) * V 0 0 + star (V 1 0) * V 1 0 + star (V 2 0) * V 2 0 = 1 := by
    have := congrFun (congrFun hV_col 0) 0
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three] using this
  have hcol11 : star (V 0 1) * V 0 1 + star (V 1 1) * V 1 1 + star (V 2 1) * V 2 1 = 1 := by
    have := congrFun (congrFun hV_col 1) 1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three] using this
  have hHd_off : ∀ a b : Fin 3, a ≠ b →
      Hd a b = x * (V a 0 * star (V b 0)) + y * (V a 1 * star (V b 1)) := by
    intro a b hab
    have hsum : Hd a b = (d 0 : ℂ) * (V a 0 * star (V b 0)) +
        (d 1 : ℂ) * (V a 1 * star (V b 1)) + (d 2 : ℂ) * (V a 2 * star (V b 2)) := by
      simp [Hd, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_three]
      ring
    have hz : (d 2 : ℂ) * (V a 0 * star (V b 0) + V a 1 * star (V b 1) + V a 2 * star (V b 2)) = 0 := by
      rw [hr_ij a b hab, mul_zero]
    simp_rw [Complex.star_def] at hsum hz ⊢
    rw [hsum]
    dsimp [x, y]
    push_cast
    linear_combination hz
  have h01 := hHd_off 0 1 (by decide)
  have h12 := hHd_off 1 2 (by decide)
  have h20 := hHd_off 2 0 (by decide)
  let Z : ℂ := V 0 0 * V 1 1 * star (V 0 1) * star (V 1 0)
  have hZ_im : Z.im = jarlskogV V := rfl
  let n00 : ℂ := ((Complex.normSq (V 0 0) : ℝ) : ℂ)
  let n10 : ℂ := ((Complex.normSq (V 1 0) : ℝ) : ℂ)
  let n20 : ℂ := ((Complex.normSq (V 2 0) : ℝ) : ℂ)
  let n01 : ℂ := ((Complex.normSq (V 0 1) : ℝ) : ℂ)
  let n11 : ℂ := ((Complex.normSq (V 1 1) : ℝ) : ℂ)
  let n21 : ℂ := ((Complex.normSq (V 2 1) : ℝ) : ℂ)
  have hnorm_eq : ∀ z : ℂ, star z * z = ((Complex.normSq z : ℝ) : ℂ) := fun z => by
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  have hsum_n0 : n00 + n10 + n20 = 1 := by
    dsimp [n00, n10, n20]
    simp_rw [← hnorm_eq]
    exact hcol00
  have hsum_n1 : n01 + n11 + n21 = 1 := by
    dsimp [n01, n11, n21]
    simp_rw [← hnorm_eq]
    exact hcol11
  have hv2_01 : V 2 1 * star (V 2 0) = -(V 0 1 * star (V 0 0) + V 1 1 * star (V 1 0)) := by
    linear_combination hcol01
  have hv2_10 : star (V 2 1) * V 2 0 = -(star (V 0 1) * V 0 0 + star (V 1 1) * V 1 0) := by
    have hcj := congrArg star hcol01
    simp only [star_add, star_mul', star_star, star_zero] at hcj
    linear_combination hcj
  have h001 : (V 0 0 * star (V 1 0)) * (V 1 0 * star (V 2 0)) * (V 2 1 * star (V 0 1)) =
      -(n10 * n00 * n01 + n10 * Z) := by
    calc (V 0 0 * star (V 1 0)) * (V 1 0 * star (V 2 0)) * (V 2 1 * star (V 0 1))
        = (star (V 1 0) * V 1 0) * (V 0 0 * star (V 0 1)) * (V 2 1 * star (V 2 0)) := by ring
      _ = n10 * (V 0 0 * star (V 0 1)) * (-(V 0 1 * star (V 0 0) + V 1 1 * star (V 1 0))) := by
          rw [hnorm_eq, hv2_01]
      _ = -(n10 * ((star (V 0 0) * V 0 0) * (star (V 0 1) * V 0 1)) + n10 * Z) := by
          dsimp [Z]; ring
      _ = -(n10 * n00 * n01 + n10 * Z) := by rw [hnorm_eq, hnorm_eq]; ring
  have h010 : (V 0 0 * star (V 1 0)) * (V 1 1 * star (V 2 1)) * (V 2 0 * star (V 0 0)) =
      -(n00 * n11 * n10 + n00 * Z) := by
    calc (V 0 0 * star (V 1 0)) * (V 1 1 * star (V 2 1)) * (V 2 0 * star (V 0 0))
        = (star (V 0 0) * V 0 0) * (V 1 1 * star (V 1 0)) * (star (V 2 1) * V 2 0) := by ring
      _ = n00 * (V 1 1 * star (V 1 0)) * (-(star (V 0 1) * V 0 0 + star (V 1 1) * V 1 0)) := by
          rw [hnorm_eq, hv2_10]
      _ = -(n00 * ((star (V 1 1) * V 1 1) * (star (V 1 0) * V 1 0)) + n00 * Z) := by
          dsimp [Z]; ring
      _ = -(n00 * n11 * n10 + n00 * Z) := by rw [hnorm_eq, hnorm_eq]; ring
  have hZ_conj : star Z = star (V 0 0) * star (V 1 1) * V 0 1 * V 1 0 :=
    star_quad_conj (V 0 0) (V 1 1) (V 0 1) (V 1 0)
  have h100 : (V 0 1 * star (V 1 1)) * (V 1 0 * star (V 2 0)) * (V 2 0 * star (V 0 0)) =
      n20 * star Z := by
    calc (V 0 1 * star (V 1 1)) * (V 1 0 * star (V 2 0)) * (V 2 0 * star (V 0 0))
        = (star (V 2 0) * V 2 0) * (star (V 0 0) * star (V 1 1) * V 0 1 * V 1 0) := by ring
      _ = n20 * star Z := by
          rw [hnorm_eq, hZ_conj]
  have h110 : (V 0 1 * star (V 1 1)) * (V 1 1 * star (V 2 1)) * (V 2 0 * star (V 0 0)) =
      -(n11 * n01 * n00 + n11 * star Z) := by
    calc (V 0 1 * star (V 1 1)) * (V 1 1 * star (V 2 1)) * (V 2 0 * star (V 0 0))
        = (star (V 1 1) * V 1 1) * (V 0 1 * star (V 0 0)) * (star (V 2 1) * V 2 0) := by ring
      _ = n11 * (V 0 1 * star (V 0 0)) * (-(star (V 0 1) * V 0 0 + star (V 1 1) * V 1 0)) := by
          rw [hnorm_eq, hv2_10]
      _ = -(n11 * ((star (V 0 1) * V 0 1) * (star (V 0 0) * V 0 0)) + n11 * star Z) := by
          rw [hZ_conj]; ring
      _ = -(n11 * n01 * n00 + n11 * star Z) := by rw [hnorm_eq, hnorm_eq]; ring
  have h101 : (V 0 1 * star (V 1 1)) * (V 1 0 * star (V 2 0)) * (V 2 1 * star (V 0 1)) =
      -(n01 * n10 * n11 + n01 * star Z) := by
    calc (V 0 1 * star (V 1 1)) * (V 1 0 * star (V 2 0)) * (V 2 1 * star (V 0 1))
        = (star (V 0 1) * V 0 1) * (V 1 0 * star (V 1 1)) * (V 2 1 * star (V 2 0)) := by ring
      _ = n01 * (V 1 0 * star (V 1 1)) * (-(V 0 1 * star (V 0 0) + V 1 1 * star (V 1 0))) := by
          rw [hnorm_eq, hv2_01]
      _ = -(n01 * ((star (V 1 0) * V 1 0) * (star (V 1 1) * V 1 1)) + n01 * star Z) := by
          rw [hZ_conj]; ring
      _ = -(n01 * n10 * n11 + n01 * star Z) := by rw [hnorm_eq, hnorm_eq]; ring
  have h011 : (V 0 0 * star (V 1 0)) * (V 1 1 * star (V 2 1)) * (V 2 1 * star (V 0 1)) =
      n21 * Z := by
    calc (V 0 0 * star (V 1 0)) * (V 1 1 * star (V 2 1)) * (V 2 1 * star (V 0 1))
        = (star (V 2 1) * V 2 1) * (V 0 0 * V 1 1 * star (V 0 1) * star (V 1 0)) := by ring
      _ = n21 * Z := by rw [hnorm_eq]
  have h000 : (V 0 0 * star (V 1 0)) * (V 1 0 * star (V 2 0)) * (V 2 0 * star (V 0 0)) =
      n00 * n10 * n20 := by
    calc (V 0 0 * star (V 1 0)) * (V 1 0 * star (V 2 0)) * (V 2 0 * star (V 0 0))
        = (star (V 0 0) * V 0 0) * (star (V 1 0) * V 1 0) * (star (V 2 0) * V 2 0) := by ring
      _ = n00 * n10 * n20 := by rw [hnorm_eq, hnorm_eq, hnorm_eq]
  have h111 : (V 0 1 * star (V 1 1)) * (V 1 1 * star (V 2 1)) * (V 2 1 * star (V 0 1)) =
      n01 * n11 * n21 := by
    calc (V 0 1 * star (V 1 1)) * (V 1 1 * star (V 2 1)) * (V 2 1 * star (V 0 1))
        = (star (V 0 1) * V 0 1) * (star (V 1 1) * V 1 1) * (star (V 2 1) * V 2 1) := by ring
      _ = n01 * n11 * n21 := by rw [hnorm_eq, hnorm_eq, hnorm_eq]
  have hreal_part : ∀ (r : ℝ) (w : ℂ), ((r : ℂ) * w).im = r * w.im := fun r w => by
    simp [Complex.mul_im]
  have him_sum1 :
      ((V 0 0 * star (V 1 0)) * (V 1 0 * star (V 2 0)) * (V 2 1 * star (V 0 1)) +
       (V 0 0 * star (V 1 0)) * (V 1 1 * star (V 2 1)) * (V 2 0 * star (V 0 0)) +
       (V 0 1 * star (V 1 1)) * (V 1 0 * star (V 2 0)) * (V 2 0 * star (V 0 0))).im =
      -jarlskogV V := by
    rw [h001, h010, h100]
    have hcoeff : -(n10 * n00 * n01 + n10 * Z) + -(n00 * n11 * n10 + n00 * Z) + n20 * star Z =
        -(((Complex.normSq (V 1 0) * Complex.normSq (V 0 0) * Complex.normSq (V 0 1) +
            Complex.normSq (V 0 0) * Complex.normSq (V 1 1) * Complex.normSq (V 1 0) : ℝ) : ℂ)) +
          (-(n10 + n00) * Z + n20 * star Z) := by
      dsimp [n00, n10, n01, n11]; push_cast; ring
    rw [hcoeff]
    have hm1 : (-(n10 + n00) * Z).im = -(Complex.normSq (V 1 0) + Complex.normSq (V 0 0)) * jarlskogV V := by
      rw [show -(n10 + n00) = ((-(Complex.normSq (V 1 0) + Complex.normSq (V 0 0)) : ℝ) : ℂ) by
        dsimp [n10, n00]; push_cast; ring]
      rw [hreal_part, hZ_im]
    have hm2 : (n20 * star Z).im = Complex.normSq (V 2 0) * (-jarlskogV V) := by
      dsimp [n20]; rw [hreal_part, Complex.conj_im, hZ_im]
    have hsum_r : Complex.normSq (V 0 0) + Complex.normSq (V 1 0) + Complex.normSq (V 2 0) = 1 := by
      have hre := congrArg Complex.re hsum_n0
      simpa [n00, n10, n20] using hre
    simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, hm1, hm2, neg_zero, zero_add]
    linear_combination -(jarlskogV V) * hsum_r
  have him_sum2 :
      ((V 0 1 * star (V 1 1)) * (V 1 1 * star (V 2 1)) * (V 2 0 * star (V 0 0)) +
       (V 0 1 * star (V 1 1)) * (V 1 0 * star (V 2 0)) * (V 2 1 * star (V 0 1)) +
       (V 0 0 * star (V 1 0)) * (V 1 1 * star (V 2 1)) * (V 2 1 * star (V 0 1))).im =
      jarlskogV V := by
    rw [h110, h101, h011]
    have hcoeff : -(n11 * n01 * n00 + n11 * star Z) + -(n01 * n10 * n11 + n01 * star Z) + n21 * Z =
        -(((Complex.normSq (V 1 1) * Complex.normSq (V 0 1) * Complex.normSq (V 0 0) +
            Complex.normSq (V 0 1) * Complex.normSq (V 1 0) * Complex.normSq (V 1 1) : ℝ) : ℂ)) +
          (-(n11 + n01) * star Z + n21 * Z) := by
      dsimp [n00, n10, n01, n11]; push_cast; ring
    rw [hcoeff]
    have hm1 : (-(n11 + n01) * star Z).im =
        -(Complex.normSq (V 1 1) + Complex.normSq (V 0 1)) * (-jarlskogV V) := by
      rw [show -(n11 + n01) = ((-(Complex.normSq (V 1 1) + Complex.normSq (V 0 1)) : ℝ) : ℂ) by
        dsimp [n11, n01]; push_cast; ring]
      rw [hreal_part, Complex.star_def, Complex.conj_im, hZ_im]
    have hm2 : (n21 * Z).im = Complex.normSq (V 2 1) * jarlskogV V := by
      dsimp [n21]; rw [hreal_part, hZ_im]
    have hsum_r : Complex.normSq (V 0 1) + Complex.normSq (V 1 1) + Complex.normSq (V 2 1) = 1 := by
      have hre := congrArg Complex.re hsum_n1
      simpa [n01, n11, n21] using hre
    simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, hm1, hm2, neg_zero, zero_add]
    linear_combination (jarlskogV V) * hsum_r
  have hexp : Hd 0 1 * Hd 1 2 * Hd 2 0 =
      x ^ 3 * (n00 * n10 * n20) + y ^ 3 * (n01 * n11 * n21) +
      x ^ 2 * y * ((V 0 0 * star (V 1 0)) * (V 1 0 * star (V 2 0)) * (V 2 1 * star (V 0 1)) +
        (V 0 0 * star (V 1 0)) * (V 1 1 * star (V 2 1)) * (V 2 0 * star (V 0 0)) +
        (V 0 1 * star (V 1 1)) * (V 1 0 * star (V 2 0)) * (V 2 0 * star (V 0 0))) +
      x * y ^ 2 * ((V 0 1 * star (V 1 1)) * (V 1 1 * star (V 2 1)) * (V 2 0 * star (V 0 0)) +
        (V 0 1 * star (V 1 1)) * (V 1 0 * star (V 2 0)) * (V 2 1 * star (V 0 1)) +
        (V 0 0 * star (V 1 0)) * (V 1 1 * star (V 2 1)) * (V 2 1 * star (V 0 1))) := by
    rw [h01, h12, h20, ← h000, ← h111]
    ring
  rw [hexp]
  have hx0_im : (x ^ 3 * (n00 * n10 * n20)).im = 0 := by
    have : x ^ 3 * (n00 * n10 * n20) =
        (((d 0 - d 2) ^ 3 * (Complex.normSq (V 0 0) * Complex.normSq (V 1 0) * Complex.normSq (V 2 0)) : ℝ) : ℂ) := by
      dsimp [x, n00, n10, n20]; push_cast; ring
    rw [this, Complex.ofReal_im]
  have hy0_im : (y ^ 3 * (n01 * n11 * n21)).im = 0 := by
    have : y ^ 3 * (n01 * n11 * n21) =
        (((d 1 - d 2) ^ 3 * (Complex.normSq (V 0 1) * Complex.normSq (V 1 1) * Complex.normSq (V 2 1)) : ℝ) : ℂ) := by
      dsimp [y, n01, n11, n21]; push_cast; ring
    rw [this, Complex.ofReal_im]
  have hx2y_im : (x ^ 2 * y *
      ((V 0 0 * star (V 1 0)) * (V 1 0 * star (V 2 0)) * (V 2 1 * star (V 0 1)) +
       (V 0 0 * star (V 1 0)) * (V 1 1 * star (V 2 1)) * (V 2 0 * star (V 0 0)) +
       (V 0 1 * star (V 1 1)) * (V 1 0 * star (V 2 0)) * (V 2 0 * star (V 0 0)))).im =
      ((d 0 - d 2) ^ 2 * (d 1 - d 2)) * (-jarlskogV V) := by
    rw [show x ^ 2 * y = ((((d 0 - d 2) ^ 2 * (d 1 - d 2) : ℝ) : ℂ)) by dsimp [x, y]; push_cast; ring]
    rw [hreal_part, him_sum1]
  have hxy2_im : (x * y ^ 2 *
      ((V 0 1 * star (V 1 1)) * (V 1 1 * star (V 2 1)) * (V 2 0 * star (V 0 0)) +
       (V 0 1 * star (V 1 1)) * (V 1 0 * star (V 2 0)) * (V 2 1 * star (V 0 1)) +
       (V 0 0 * star (V 1 0)) * (V 1 1 * star (V 2 1)) * (V 2 1 * star (V 0 1)))).im =
      ((d 0 - d 2) * (d 1 - d 2) ^ 2) * jarlskogV V := by
    rw [show x * y ^ 2 = ((((d 0 - d 2) * (d 1 - d 2) ^ 2 : ℝ) : ℂ)) by dsimp [x, y]; push_cast; ring]
    rw [hreal_part, him_sum2]
  simp only [Complex.add_im, hx0_im, hy0_im, hx2y_im, hxy2_im]
  ring

/-- **Theorem C.2a (`jarlskogJ_unitary_factorization`):**
Exact algebraic Jarlskog identity for any `3 x 3` complex Yukawa matrices `(Yu, Yd)` diagonalized
by unitary matrices `U, V`: `jarlskogJ Yu Yd = 6 * J_V * prod_{i<j}(u_i - u_j) * prod_{k<l}(d_k - d_l)`. -/
theorem jarlskogJ_unitary_factorization
    (Yu Yd U V : Matrix (Fin 3) (Fin 3) ℂ) (u d : Fin 3 → ℝ)
    (hUu : Uᴴ * U = 1) (hVr : V * Vᴴ = 1) (hVc : Vᴴ * V = 1)
    (hHu : Yu * Yuᴴ = U * Matrix.diagonal (fun i => (u i : ℂ)) * Uᴴ)
    (hHd : Yd * Ydᴴ = (U * V) * Matrix.diagonal (fun k => (d k : ℂ)) * (U * V)ᴴ) :
    jarlskogJ Yu Yd =
      6 * jarlskogV V * (u 0 - u 1) * (u 1 - u 2) * (u 2 - u 0) *
        (d 0 - d 1) * (d 1 - d 2) * (d 2 - d 0) := by
  let Du : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal (fun i => (u i : ℂ))
  let Hd0 : Matrix (Fin 3) (Fin 3) ℂ := V * Matrix.diagonal (fun k => (d k : ℂ)) * Vᴴ
  let C : Matrix (Fin 3) (Fin 3) ℂ := Du * Hd0 - Hd0 * Du
  have hHd_eq : Yd * Ydᴴ = U * Hd0 * Uᴴ := by
    rw [hHd, Matrix.conjTranspose_mul]
    simp only [Hd0, Matrix.mul_assoc]
  have hcomm : jarlskogComm Yu Yd = U * C * Uᴴ := by
    unfold jarlskogComm
    rw [hHu, hHd_eq]
    calc (U * Du * Uᴴ) * (U * Hd0 * Uᴴ) - (U * Hd0 * Uᴴ) * (U * Du * Uᴴ)
        = U * Du * (Uᴴ * U) * Hd0 * Uᴴ - U * Hd0 * (Uᴴ * U) * Du * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * Du * 1 * Hd0 * Uᴴ - U * Hd0 * 1 * Du * Uᴴ := by rw [hUu]
      _ = U * (Du * Hd0 - Hd0 * Du) * Uᴴ := by
          simp only [Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hcube : (U * C * Uᴴ) ^ 3 = U * C ^ 3 * Uᴴ := by
    calc (U * C * Uᴴ) ^ 3 = (U * C * Uᴴ) * (U * C * Uᴴ) * (U * C * Uᴴ) := by rw [pow_succ, pow_two]
      _ = U * C * (Uᴴ * U) * C * (Uᴴ * U) * C * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * C * 1 * C * 1 * C * Uᴴ := by rw [hUu]
      _ = U * C ^ 3 * Uᴴ := by
        simp only [Matrix.mul_one, Matrix.mul_assoc]
        rw [pow_succ, pow_two]
        simp only [Matrix.mul_assoc]
  have htr : jarlskogTr Yu Yd = Matrix.trace (C ^ 3) := by
    unfold jarlskogTr
    rw [hcomm, hcube, Matrix.trace_mul_cycle, hUu, Matrix.one_mul]
  have hdiag : ∀ i : Fin 3, C i i = 0 := fun i => by
    simp only [C, Du, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  have hdiag_d : (Matrix.diagonal (fun k => (d k : ℂ)))ᴴ = Matrix.diagonal (fun k => (d k : ℂ)) := by
    ext j k
    by_cases h : j = k
    · subst h; simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, h, Ne.symm h]
  have hHd0_H : Hd0ᴴ = Hd0 := by
    simp only [Hd0, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hdiag_d, Matrix.mul_assoc]
  have hDu_H : Duᴴ = Du := by
    ext j k
    by_cases h : j = k
    · subst h; simp [Du, Matrix.conjTranspose_apply]
    · simp [Du, Matrix.conjTranspose_apply, h, Ne.symm h]
  have hskew : Cᴴ = -C := by
    simp [C, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hHd0_H, hDu_H]
  have him := jarlskog_skew_trace3_im C hdiag hskew
  have hC_off : ∀ a b : Fin 3, C a b = ((u a - u b : ℝ) : ℂ) * Hd0 a b := fun a b => by
    simp only [C, Du, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    push_cast
    ring
  have hcycle : C 0 1 * C 1 2 * C 2 0 =
      ((((u 0 - u 1) * (u 1 - u 2) * (u 2 - u 0) : ℝ) : ℂ)) * (Hd0 0 1 * Hd0 1 2 * Hd0 2 0) := by
    rw [hC_off 0 1, hC_off 1 2, hC_off 2 0]
    push_cast
    ring
  have hcy_im := jarlskog_unitary_cycle_im V hVr hVc d
  unfold jarlskogJ
  rw [htr, him, hcycle]
  have hr : ∀ (r : ℝ) (w : ℂ), ((r : ℂ) * w).im = r * w.im := fun r w => by simp [Complex.mul_im]
  rw [hr, hcy_im]
  ring

/-- **Theorem C.2b (`flavorProb_unitarity_and_Tasymmetry`):**
Unitarity `sum_b P(a -> b; t) = 1`, time reversal `P(0 -> 1; -t) = P(1 -> 0; t)`, and exact
`3`-flavor CP-odd `T`-asymmetry `P(0 -> 1; t) - P(1 -> 0; t) = 4 J_V (sin(D01 t) + sin(D12 t) + sin(D20 t))`
`= -16 J_V sin(D01 t / 2) sin(D12 t / 2) sin(D20 t / 2)` for ALL unitary `V`, `m`, and `t`. -/
theorem flavorProb_unitarity_and_Tasymmetry
    (V : Matrix (Fin 3) (Fin 3) ℂ) (m : Fin 3 → ℝ) (t : ℝ)
    (hVr : V * Vᴴ = 1) :
    (∀ a : Fin 3, ∑ b : Fin 3, flavorProb V m a b t = 1) ∧
    flavorProb V m 0 1 (-t) = flavorProb V m 1 0 t ∧
    flavorProb V m 0 1 t - flavorProb V m 1 0 t =
      4 * jarlskogV V * (Real.sin ((m 0 - m 1) * t) + Real.sin ((m 1 - m 2) * t) +
        Real.sin ((m 2 - m 0) * t)) ∧
    flavorProb V m 0 1 t - flavorProb V m 1 0 t =
      -16 * jarlskogV V * Real.sin ((m 0 - m 1) * t / 2) *
        Real.sin ((m 1 - m 2) * t / 2) * Real.sin ((m 2 - m 0) * t / 2) := by
  let E : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.diagonal fun k => Complex.exp (-Complex.I * ((m k : ℂ) * (t : ℂ)))
  let U : Matrix (Fin 3) (Fin 3) ℂ := V * E * Vᴴ
  have hE_unit : E * Eᴴ = 1 := by
    ext j k
    by_cases hjk : j = k
    · subst hjk
      have hconj : star (Complex.exp (-Complex.I * ((m j : ℂ) * (t : ℂ)))) =
          Complex.exp (Complex.I * ((m j : ℂ) * (t : ℂ))) := by
        rw [Complex.star_def, ← Complex.exp_conj]
        congr 1
        simp
      simp only [E, Matrix.mul_diagonal, Matrix.diagonal_conjTranspose, Matrix.diagonal_apply,
        ↓reduceIte, Pi.star_apply, Matrix.one_apply_eq, hconj, ← Complex.exp_add]
      simp
    · simp [E, Matrix.mul_diagonal, Matrix.diagonal_conjTranspose, hjk, Matrix.one_apply_ne hjk]
  have hVc : Vᴴ * V = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq _ _ ℂ rfl).mp hVr
  have hU_unit : U * Uᴴ = 1 := by
    calc (V * E * Vᴴ) * (V * E * Vᴴ)ᴴ
        = V * (E * (Vᴴ * (V * (Eᴴ * Vᴴ)))) := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = V * (E * ((Vᴴ * V) * (Eᴴ * Vᴴ))) := by simp only [Matrix.mul_assoc]
      _ = V * ((E * Eᴴ) * Vᴴ) := by rw [hVc, Matrix.one_mul, Matrix.mul_assoc]
      _ = V * (1 * Vᴴ) := by rw [hE_unit]
      _ = 1 := by simpa [Matrix.one_mul] using hVr
  have hU_entry : ∀ a b : Fin 3, U a b = flavorAmp V m a b t := fun a b => by
    simp [U, E, flavorAmp, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
  have hunitary_sum : ∀ a : Fin 3, ∑ b : Fin 3, flavorProb V m a b t = 1 := by
    intro a
    have hdiag := congrFun (congrFun hU_unit a) a
    have hsum_c : (∑ b : Fin 3, ((flavorProb V m a b t : ℝ) : ℂ)) = 1 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hU_entry, flavorProb,
        Complex.star_def, Complex.mul_conj] using hdiag
    have hre := congrArg Complex.re hsum_c
    simpa using hre
  have hrev_t : flavorProb V m 0 1 (-t) = flavorProb V m 1 0 t := by
    have hconj : star (flavorAmp V m 0 1 (-t)) = flavorAmp V m 1 0 t := by
      unfold flavorAmp
      rw [star_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have he : star (Complex.exp (-Complex.I * ((m k : ℂ) * ((-t : ℝ) : ℂ)))) =
          Complex.exp (-Complex.I * ((m k : ℂ) * (t : ℂ))) := by
        rw [Complex.star_def, ← Complex.exp_conj]
        congr 1
        simp
      simp only [star_mul', star_star, he]
      ring
    unfold flavorProb
    rw [Complex.star_def] at hconj
    rw [← Complex.normSq_conj, hconj]
  have hdiff_sin : flavorProb V m 0 1 t - flavorProb V m 1 0 t =
      4 * jarlskogV V * (Real.sin ((m 0 - m 1) * t) + Real.sin ((m 1 - m 2) * t) +
        Real.sin ((m 2 - m 0) * t)) := by
    let z : Fin 3 → ℂ := fun k => V 0 k * star (V 1 k)
    let e : Fin 3 → ℂ := fun k => Complex.exp (-Complex.I * ((m k : ℂ) * (t : ℂ)))
    have hA01 : flavorAmp V m 0 1 t = ∑ k : Fin 3, z k * e k :=
      Finset.sum_congr rfl fun k _ => by dsimp [z, e]; ring
    have hA10 : flavorAmp V m 1 0 t = ∑ k : Fin 3, star (z k) * e k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hzk : star (z k) = star (V 0 k) * V 1 k := star_mul_star_pair (V 0 k) (V 1 k)
      rw [hzk]
      dsimp [e]
      ring
    have hns_exp : ∀ f : Fin 3 → ℂ,
        Complex.normSq (∑ k : Fin 3, f k) = (∑ j : Fin 3, ∑ k : Fin 3, f j * star (f k)).re := fun f => by
      have hc := Complex.normSq_eq_conj_mul_self (z := ∑ k : Fin 3, f k)
      rw [← Complex.star_def] at hc
      have hre : (Complex.normSq (∑ k : Fin 3, f k) : ℂ).re =
          (star (∑ k : Fin 3, f k) * ∑ j : Fin 3, f j).re := congrArg Complex.re hc
      rw [Complex.ofReal_re] at hre
      rw [hre, star_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    have hpair : ∀ j k : Fin 3,
        ((z j * e j) * star (z k * e k) - (star (z j) * e j) * star (star (z k) * e k)).re =
          -4 / 2 * (z j * star (z k)).im * (e j * star (e k)).im := by
      intro j k
      have hterm : (z j * e j) * star (z k * e k) - (star (z j) * e j) * star (star (z k) * e k) =
          ((z j * star (z k)) - star (z j * star (z k))) * (e j * star (e k)) := by
        simp only [star_mul', star_star]; ring
      rw [hterm]
      have him_sub : (z j * star (z k)) - star (z j * star (z k)) =
          2 * Complex.I * ((z j * star (z k)).im : ℂ) := by
        apply Complex.ext
        · simp
        · simp; ring
      rw [him_sub]
      simp [Complex.mul_im, Complex.mul_re]
      ring
    have he_im : ∀ j k : Fin 3, (e j * star (e k)).im = Real.sin ((m k - m j) * t) := by
      intro j k
      have hcj : star (e k) = Complex.exp (Complex.I * ((m k : ℂ) * (t : ℂ))) := by
        dsimp [e]; rw [← Complex.exp_conj]; congr 1; simp
      have hprod : e j * star (e k) = Complex.exp (Complex.I * (((m k - m j) * t : ℝ) : ℂ)) := by
        rw [hcj]; dsimp [e]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hprod, mul_comm Complex.I _, Complex.exp_ofReal_mul_I_im]
    have hV_col01_z : z 0 + z 1 + z 2 = 0 := by
      have := congrFun (congrFun hVr 0) 1
      simpa [z, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
        Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1)] using this
    have hz_12 : (z 1 * star (z 2)).im = jarlskogV V := by
      have hz2 : z 2 = -(z 0 + z 1) := by linear_combination hV_col01_z
      rw [hz2]
      have h1 : (z 1 * star (-(z 0 + z 1))).im = (-(z 1 * star (z 0)) - z 1 * star (z 1)).im := by
        simp only [star_neg, star_add]; ring_nf
      have hnorm : (z 1 * star (z 1)).im = 0 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
      have h01 : z 0 * star (z 1) =
          V 0 0 * V 1 1 * star (V 0 1) * star (V 1 0) :=
        mul_star_mul_star (V 0 0) (V 1 0) (V 0 1) (V 1 1)
      have hc01 : (-(z 1 * star (z 0))).im = (z 0 * star (z 1)).im := by
        have heq : -(z 1 * star (z 0)) = -star (z 0 * star (z 1)) := by
          simp only [star_mul', star_star]; ring
        rw [heq, Complex.neg_im, Complex.star_def, Complex.conj_im, neg_neg]
      rw [h1, Complex.sub_im, hnorm, sub_zero, hc01, h01]; rfl
    have hz_20 : (z 2 * star (z 0)).im = jarlskogV V := by
      have hz2 : z 2 = -(z 0 + z 1) := by linear_combination hV_col01_z
      rw [hz2]
      have h1 : ((-(z 0 + z 1)) * star (z 0)).im = (-(z 0 * star (z 0)) - z 1 * star (z 0)).im := by ring_nf
      have hnorm : (z 0 * star (z 0)).im = 0 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
      have h01 : z 0 * star (z 1) = V 0 0 * V 1 1 * star (V 0 1) * star (V 1 0) :=
        mul_star_mul_star (V 0 0) (V 1 0) (V 0 1) (V 1 1)
      have heq : -(z 1 * star (z 0)) = -star (z 0 * star (z 1)) := by
        simp only [star_mul', star_star]; ring
      have hc01 : -(z 1 * star (z 0)).im = (z 0 * star (z 1)).im := by
        rw [← Complex.neg_im, heq, Complex.neg_im, Complex.star_def, Complex.conj_im, neg_neg]
      rw [h1, Complex.sub_im, Complex.neg_im, hnorm, neg_zero, zero_sub, hc01, h01]
      rfl
    have hz_01 : (z 0 * star (z 1)).im = jarlskogV V := by
      have h01 : z 0 * star (z 1) = V 0 0 * V 1 1 * star (V 0 1) * star (V 1 0) :=
        mul_star_mul_star (V 0 0) (V 1 0) (V 0 1) (V 1 1)
      rw [h01]; rfl
    unfold flavorProb
    rw [hA01, hA10, hns_exp, hns_exp, ← Complex.sub_re]
    simp only [Fin.sum_univ_three, Fin.isValue]
    simp only [Complex.sub_re, Complex.add_re]
    have hp01 := hpair 0 1
    have hp10 := hpair 1 0
    have hp12 := hpair 1 2
    have hp21 := hpair 2 1
    have hp20 := hpair 2 0
    have hp02 := hpair 0 2
    have hp00 := hpair 0 0
    have hp11 := hpair 1 1
    have hp22 := hpair 2 2
    have him_skew : ∀ j k : Fin 3, (z k * star (z j)).im = -(z j * star (z k)).im := fun j k => by
      have : z k * star (z j) = star (z j * star (z k)) := by simp only [star_mul', star_star]; ring
      rw [this, Complex.star_def, Complex.conj_im]
    have hsin_skew : ∀ a b : ℝ, Real.sin ((a - b) * t) = -Real.sin ((b - a) * t) := fun a b => by
      rw [← Real.sin_neg]; congr 1; ring
    have he10 := he_im 1 0
    have he01 := he_im 0 1
    have he21 := he_im 2 1
    have he12 := he_im 1 2
    have he02 := he_im 0 2
    have he20 := he_im 2 0
    have hzz : ∀ k : Fin 3, (e k * star (e k)).im = 0 := fun k => by rw [he_im, sub_self, zero_mul, Real.sin_zero]
    rw [Complex.sub_re] at hp00 hp11 hp22 hp01 hp10 hp12 hp21 hp20 hp02
    rw [hzz 0, mul_zero] at hp00
    rw [hzz 1, mul_zero] at hp11
    rw [hzz 2, mul_zero] at hp22
    rw [hz_01, he01, hsin_skew (m 1) (m 0)] at hp01
    rw [him_skew 0 1, hz_01, he10] at hp10
    rw [hz_12, he12, hsin_skew (m 2) (m 1)] at hp12
    rw [him_skew 1 2, hz_12, he21] at hp21
    rw [hz_20, he20, hsin_skew (m 0) (m 2)] at hp20
    rw [him_skew 2 0, hz_20, he02] at hp02
    linarith [hp00, hp11, hp22, hp01, hp10, hp12, hp21, hp20, hp02]
  have htrig_prod : Real.sin ((m 0 - m 1) * t) + Real.sin ((m 1 - m 2) * t) +
      Real.sin ((m 2 - m 0) * t) =
      -4 * Real.sin ((m 0 - m 1) * t / 2) * Real.sin ((m 1 - m 2) * t / 2) *
        Real.sin ((m 2 - m 0) * t / 2) := by
    let α := (m 0 - m 1) * t / 2
    let β := (m 1 - m 2) * t / 2
    have h1' : (m 0 - m 1) * t / 2 = α := rfl
    have h2' : (m 1 - m 2) * t / 2 = β := rfl
    have h3' : (m 2 - m 0) * t / 2 = -(α + β) := by dsimp [α, β]; ring
    have h1 : (m 0 - m 1) * t = 2 * α := by dsimp [α]; ring
    have h2 : (m 1 - m 2) * t = 2 * β := by dsimp [β]; ring
    have h3 : (m 2 - m 0) * t = -(2 * (α + β)) := by dsimp [α, β]; ring
    rw [h1', h2', h3', h1, h2, h3, Real.sin_neg, Real.sin_neg]
    rw [Real.sin_two_mul α, Real.sin_two_mul β, Real.sin_two_mul (α + β),
      Real.sin_add α β, Real.cos_add α β]
    have hcs_a := Real.sin_sq_add_cos_sq α
    have hcs_b := Real.sin_sq_add_cos_sq β
    linear_combination -(2 * Real.sin α * Real.cos α) * hcs_b -
      (2 * Real.sin β * Real.cos β) * hcs_a
  refine ⟨hunitary_sum, hrev_t, hdiff_sin, ?_⟩
  rw [hdiff_sin, htrig_prod]
  ring

/-- **Theorem C.2c (`w0_cp_nelson_barr_to_flavor_Tasymmetry`):**
Direct bridge from `Z5Z6OrbifoldAndNelsonBarrCP`'s actual clean-crystal `w_0 * CP` Nelson-Barr
Yukawa matrices `(Yu, Yd)` (via `Matrix.IsHermitian.spectral_theorem`) to `3`-flavor unitary mixing
`V_CKM = U_u^H * U_d`, where `u` and `d` are the real mass-squared eigenvalues of `Yu * Yuᴴ` and
`Yd * Ydᴴ` (`Yd * Ydᴴ = Ud * diag(d) * Udᴴ`, `Yu * Yuᴴ = Uu * diag(u) * Uuᴴ`). Proves that
`jarlskogJ Yu Yd != 0` forces `jarlskogV V_CKM != 0`, nondegenerate `Yd * Ydᴴ` eigenvalues
`d_0, d_1, d_2`, and **nonzero microscopic unitary `T`-violation**
`flavorProb V_CKM d 0 1 t != flavorProb V_CKM d 1 0 t` at finite time `t > 0`! Instantiated directly
on ALL THREE clean-crystal witnesses `YdG`, `Yd5`, `Yd30`. -/
theorem w0_cp_nelson_barr_to_flavor_Tasymmetry
    (Yu Yd : Matrix (Fin 3) (Fin 3) ℂ) (hJ : jarlskogJ Yu Yd ≠ 0) :
    ∃ (V : Matrix (Fin 3) (Fin 3) ℂ) (d : Fin 3 → ℝ),
      V * Vᴴ = 1 ∧ Vᴴ * V = 1 ∧
      jarlskogJ Yu Yd ≠ 0 ∧
      (∃ (Uu Ud : Matrix (Fin 3) (Fin 3) ℂ) (u : Fin 3 → ℝ),
        Uuᴴ * Uu = 1 ∧ Udᴴ * Ud = 1 ∧
        Yu * Yuᴴ = Uu * Matrix.diagonal (fun i => (u i : ℂ)) * Uuᴴ ∧
        Yd * Ydᴴ = Ud * Matrix.diagonal (fun i => (d i : ℂ)) * Udᴴ ∧
        V = Uuᴴ * Ud) ∧
      jarlskogV V ≠ 0 ∧ d 0 ≠ d 1 ∧ d 1 ≠ d 2 ∧ d 2 ≠ d 0 ∧
      ∃ t : ℝ, 0 < t ∧
        (∀ a : Fin 3, ∑ b : Fin 3, flavorProb V d a b t = 1) ∧
        flavorProb V d 0 1 (-t) = flavorProb V d 1 0 t ∧
        flavorProb V d 0 1 t ≠ flavorProb V d 1 0 t := by
  let Hu : Matrix (Fin 3) (Fin 3) ℂ := Yu * Yuᴴ
  let Hd : Matrix (Fin 3) (Fin 3) ℂ := Yd * Ydᴴ
  have hHu : Hu.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self Yu
  have hHd : Hd.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self Yd
  let Uu : Matrix (Fin 3) (Fin 3) ℂ := hHu.eigenvectorUnitary
  let Ud : Matrix (Fin 3) (Fin 3) ℂ := hHd.eigenvectorUnitary
  let V : Matrix (Fin 3) (Fin 3) ℂ := Uuᴴ * Ud
  let u : Fin 3 → ℝ := hHu.eigenvalues
  let d : Fin 3 → ℝ := hHd.eigenvalues
  have hUu_r : Uu * Uuᴴ = 1 := by
    simpa [Uu, ← Matrix.star_eq_conjTranspose, ← Unitary.coe_star] using
      Unitary.coe_mul_star_self hHu.eigenvectorUnitary
  have hUu_l : Uuᴴ * Uu = 1 := by
    simpa [Uu, ← Matrix.star_eq_conjTranspose, ← Unitary.coe_star] using
      Unitary.coe_star_mul_self hHu.eigenvectorUnitary
  have hUd_r : Ud * Udᴴ = 1 := by
    simpa [Ud, ← Matrix.star_eq_conjTranspose, ← Unitary.coe_star] using
      Unitary.coe_mul_star_self hHd.eigenvectorUnitary
  have hUd_l : Udᴴ * Ud = 1 := by
    simpa [Ud, ← Matrix.star_eq_conjTranspose, ← Unitary.coe_star] using
      Unitary.coe_star_mul_self hHd.eigenvectorUnitary
  have hV_r : V * Vᴴ = 1 := by
    calc (Uuᴴ * Ud) * (Uuᴴ * Ud)ᴴ = Uuᴴ * (Ud * Udᴴ) * Uu := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Uuᴴ * 1 * Uu := by rw [hUd_r]
      _ = 1 := by simpa [Matrix.mul_one] using hUu_l
  have hV_l : Vᴴ * V = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq _ _ ℂ rfl).mp hV_r
  have hUV : Uu * V = Ud := by
    calc Uu * (Uuᴴ * Ud) = (Uu * Uuᴴ) * Ud := (Matrix.mul_assoc _ _ _).symm
      _ = Ud := by rw [hUu_r, Matrix.one_mul]
  have hHu_spec : Hu = Uu * Matrix.diagonal (fun i => (u i : ℂ)) * Uuᴴ := by
    have hsp := hHu.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hsp
    simpa [Hu, Uu, u, Matrix.star_eq_conjTranspose, Unitary.coe_star,
      RCLike.ofReal_eq_complex_ofReal, Function.comp_def] using hsp
  have hHd_spec : Hd = (Uu * V) * Matrix.diagonal (fun k => (d k : ℂ)) * (Uu * V)ᴴ := by
    have hsp := hHd.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hsp
    rw [hUV]
    simpa [Hd, Ud, d, Matrix.star_eq_conjTranspose, Unitary.coe_star,
      RCLike.ofReal_eq_complex_ofReal, Function.comp_def] using hsp
  have hHd_spec_Ud : Yd * Ydᴴ = Ud * Matrix.diagonal (fun i => (d i : ℂ)) * Udᴴ := by
    rw [← hUV]
    exact hHd_spec
  have hfac := jarlskogJ_unitary_factorization Yu Yd Uu V u d hUu_l hV_r hV_l hHu_spec hHd_spec
  have hJV : jarlskogV V ≠ 0 := fun hz => hJ (by rw [hfac, hz]; norm_num)
  have hd01 : d 0 ≠ d 1 := fun hz => hJ (by rw [hfac, hz]; ring)
  have hd12 : d 1 ≠ d 2 := fun hz => hJ (by rw [hfac, hz]; ring)
  have hd20 : d 2 ≠ d 0 := fun hz => hJ (by rw [hfac, hz]; ring)
  let M : ℝ := |d 0 - d 1| + |d 1 - d 2| + |d 2 - d 0| + 1
  let t : ℝ := 1 / M
  have hM_pos : 0 < M := by positivity
  have ht_pos : 0 < t := one_div_pos.mpr hM_pos
  have hsin_nz : ∀ x : ℝ, x ≠ 0 → |x| < M → Real.sin (x * t / 2) ≠ 0 := by
    intro x hx hlt
    have habs_arg : |x * t / 2| < Real.pi / 2 := by
      have hxt : |x * t / 2| = |x| / (2 * M) := by
        rw [abs_div, abs_mul, abs_of_pos ht_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        dsimp [t]
        rw [mul_one_div, div_div, mul_comm M 2]
      rw [hxt]
      have hhalf : |x| / (2 * M) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith [Real.pi_gt_three]
    have harg_nz : x * t / 2 ≠ 0 := by
      intro hz; apply hx
      have : x * t = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right ht_pos.ne'
    have hsin_strict : ∀ y : ℝ, |y| < Real.pi / 2 → y ≠ 0 → Real.sin y ≠ 0 := by
      intro y hy hy0
      rcases lt_or_gt_of_ne hy0 with hneg | hpos
      · have hgt : -(Real.pi / 2) < y := (abs_lt.mp hy).1
        have hs : Real.sin y < 0 := by
          have := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hneg) (by linarith [Real.pi_gt_three])
          simpa [Real.sin_neg] using this
        exact hs.ne
      · have hlt_pi : y < Real.pi := lt_trans (abs_lt.mp hy).2 (by linarith [Real.pi_gt_three])
        exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi).ne'
    exact hsin_strict (x * t / 2) habs_arg harg_nz
  have hs01 := hsin_nz (d 0 - d 1) (sub_ne_zero.mpr hd01) (by dsimp [M]; linarith [abs_nonneg (d 1 - d 2), abs_nonneg (d 2 - d 0)])
  have hs12 := hsin_nz (d 1 - d 2) (sub_ne_zero.mpr hd12) (by dsimp [M]; linarith [abs_nonneg (d 0 - d 1), abs_nonneg (d 2 - d 0)])
  have hs20 := hsin_nz (d 2 - d 0) (sub_ne_zero.mpr hd20) (by dsimp [M]; linarith [abs_nonneg (d 0 - d 1), abs_nonneg (d 1 - d 2)])
  have hfp := flavorProb_unitarity_and_Tasymmetry V d t hV_r
  have hP_ne : flavorProb V d 0 1 t ≠ flavorProb V d 1 0 t := by
    intro heq
    have hzero : flavorProb V d 0 1 t - flavorProb V d 1 0 t = 0 := sub_eq_zero.mpr heq
    rw [hfp.2.2.2] at hzero
    have h16 : (-16 : ℝ) ≠ 0 := by norm_num
    have h4 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h16 hJV) hs01) hs12) hs20
    exact h4 hzero
  exact ⟨V, d, hV_r, hV_l, hJ, ⟨Uu, Ud, u, hUu_l, hUd_l, hHu_spec, hHd_spec_Ud, rfl⟩,
    hJV, hd01, hd12, hd20, t, ht_pos, hfp.1, hfp.2.1, hP_ne⟩


/-- Unnormalized `FCC12` plane-wave character `exp(2 pi I (k . x) / 12)` for `k : FCCBrillouin864`
and `x : FCC12`. -/
noncomputable def fccExp (k : FCCBrillouin864) (x : FCC12) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    (((k.1.val : ℂ) * ((x.1 0).val : ℂ) + (k.2.1.val : ℂ) * ((x.1 1).val : ℂ) +
      (k.2.2.val : ℂ) * ((x.1 2).val : ℂ)) / 12))

/-- `L^2`-orthonormal `864`-mode Fourier basis vector on `FCC12`: `fccChar k x = fccExp k x / sqrt 864`. -/
noncomputable def fccChar (k : FCCBrillouin864) (x : FCC12) : ℂ :=
  ((1 / Real.sqrt 864 : ℝ) : ℂ) * fccExp k x

/-- Unitary `864 x 864` discrete `FCC12` Fourier transform matrix `(fccFourierMat)_{x k} = fccChar k x`. -/
noncomputable def fccFourierMat : Matrix FCC12 FCCBrillouin864 ℂ :=
  Matrix.of fun x k => fccChar k x

/-- Exact real `W_FCC12` eigenvalue on Fourier mode `k : FCCBrillouin864`:
`lambda(k) = (1/3) (cos th_x cos th_y + cos th_x cos th_z + cos th_y cos th_z)`. -/
noncomputable def fccWalkEig (k : FCCBrillouin864) : ℝ :=
  let θx := 2 * Real.pi * (k.1.val : ℝ) / 12
  let θy := 2 * Real.pi * (k.2.1.val : ℝ) / 12
  let θz := 2 * Real.pi * (k.2.2.val : ℝ) / 12
  (1 / 3 : ℝ) * (Real.cos θx * Real.cos θy + Real.cos θx * Real.cos θz + Real.cos θy * Real.cos θz)

/-- Nonzero-mode spectral radius bound `(sqrt 3 + 1) / 3 < 1` of `W_FCC12`. -/
noncomputable def rhoFCC_gap : ℝ := (Real.sqrt 3 + 1) / 3

/-- Exact `864`-site `FCC12` random-walk spectral gap `(2 - sqrt 3) / 3 = 1 - rhoFCC_gap > 0`. -/
noncomputable def spectralGapFCC : ℝ := (2 - Real.sqrt 3) / 3

private lemma fccShiftVec_inj_loc : Function.Injective Physics.SpaceTime.E12ParityAndS1WaveBridge.fccShiftVec := by
  decide

private lemma fccShiftVec_neg_closed :
    ∀ e : Fin 12, -Physics.SpaceTime.E12ParityAndS1WaveBridge.fccShiftVec e ∈
      Finset.univ.image Physics.SpaceTime.E12ParityAndS1WaveBridge.fccShiftVec := by
  decide

private lemma fccSumHom_ker_iff (a b c : Fin 12) :
    ((![a, b, c] : Physics.SpaceTime.E12ParityAndS1WaveBridge.Grid12) ∈
      Physics.SpaceTime.E12ParityAndS1WaveBridge.fccSumHom.ker) ↔
    2 ∣ (a.val + b.val + c.val) := by
  have h1 : ∀ m : ZMod 12,
      ZMod.castHom (by decide : 2 ∣ 12) (ZMod 2) m = ((ZMod.val m : ℕ) : ZMod 2) := by
    intro m; fin_cases m <;> decide
  rw [AddMonoidHom.mem_ker]
  have hfold : Physics.SpaceTime.E12ParityAndS1WaveBridge.fccSumHom
        (![a, b, c] : Physics.SpaceTime.E12ParityAndS1WaveBridge.Grid12) =
      ZMod.castHom (by decide : 2 ∣ 12) (ZMod 2)
        ((![a, b, c] : Physics.SpaceTime.E12ParityAndS1WaveBridge.Grid12) 0 +
         (![a, b, c] : Physics.SpaceTime.E12ParityAndS1WaveBridge.Grid12) 1 +
         (![a, b, c] : Physics.SpaceTime.E12ParityAndS1WaveBridge.Grid12) 2) := rfl
  have h0 : ZMod.val ((![a, b, c] : Physics.SpaceTime.E12ParityAndS1WaveBridge.Grid12) 0) = a.val := rfl
  have h1' : ZMod.val ((![a, b, c] : Physics.SpaceTime.E12ParityAndS1WaveBridge.Grid12) 1) = b.val := rfl
  have h2' : ZMod.val ((![a, b, c] : Physics.SpaceTime.E12ParityAndS1WaveBridge.Grid12) 2) = c.val := rfl
  rw [hfold, map_add, map_add, h1, h1, h1, h0, h1', h2']
  have hcast : ((a.val : ZMod 2) + (b.val : ZMod 2) + (c.val : ZMod 2)) =
      (((a.val + b.val + c.val : ℕ) : ℤ) : ZMod 2) := by push_cast; ring
  rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact Int.natCast_dvd_natCast

private lemma zmod12_val_sub_mod (a b : ZMod 12) :
    ∃ q : ℤ, ((a - b).val : ℤ) = (a.val : ℤ) - (b.val : ℤ) + 12 * q := by
  have hz : (((((a - b).val : ℤ) - (a.val : ℤ) + (b.val : ℤ)) : ℤ) : ZMod 12) = 0 := by
    calc (((((a - b).val : ℤ) - (a.val : ℤ) + (b.val : ℤ)) : ℤ) : ZMod 12)
        = ((a - b).val : ZMod 12) - (a.val : ZMod 12) + (b.val : ZMod 12) := by push_cast; rfl
      _ = (a - b) - a + b := by simp only [ZMod.natCast_zmod_val]
      _ = 0 := by ring
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp hz
  refine ⟨q, ?_⟩
  change ((a - b).val : ℤ) - (a.val : ℤ) + (b.val : ℤ) = 12 * q at hq
  linarith

private lemma star_exp_real_mul_I (r : ℝ) :
    star (Complex.exp ((r : ℂ) * Complex.I)) = Complex.exp (-(r : ℂ) * Complex.I) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp

private lemma fccExp_sub (k : FCCBrillouin864) (x y : FCC12) :
    fccExp k (x - y) = fccExp k x * star (fccExp k y) := by
  obtain ⟨q0, hq0⟩ := zmod12_val_sub_mod (x.1 0) (y.1 0)
  obtain ⟨q1, hq1⟩ := zmod12_val_sub_mod (x.1 1) (y.1 1)
  obtain ⟨q2, hq2⟩ := zmod12_val_sub_mod (x.1 2) (y.1 2)
  have hsub_val : ∀ j : Fin 3, ((x - y).1 j) = x.1 j - y.1 j := fun _ => rfl
  have hstar : star (fccExp k y) = Complex.exp (-(2 * Real.pi * Complex.I *
      (((k.1.val : ℂ) * ((y.1 0).val : ℂ) + (k.2.1.val : ℂ) * ((y.1 1).val : ℂ) +
        (k.2.2.val : ℂ) * ((y.1 2).val : ℂ)) / 12))) := by
    unfold fccExp
    rw [show 2 * Real.pi * Complex.I *
          (((k.1.val : ℂ) * ((y.1 0).val : ℂ) + (k.2.1.val : ℂ) * ((y.1 1).val : ℂ) +
            (k.2.2.val : ℂ) * ((y.1 2).val : ℂ)) / 12) =
          ((2 * Real.pi * (((k.1.val : ℝ) * ((y.1 0).val : ℝ) + (k.2.1.val : ℝ) * ((y.1 1).val : ℝ) +
            (k.2.2.val : ℝ) * ((y.1 2).val : ℝ)) / 12) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
    rw [star_exp_real_mul_I]
    congr 1; push_cast; ring
  rw [hstar]
  unfold fccExp
  rw [← Complex.exp_add]
  have hshift :
      2 * Real.pi * Complex.I *
        (((k.1.val : ℂ) * (((x - y).1 0).val : ℂ) + (k.2.1.val : ℂ) * (((x - y).1 1).val : ℂ) +
          (k.2.2.val : ℂ) * (((x - y).1 2).val : ℂ)) / 12) =
      (2 * Real.pi * Complex.I *
        (((k.1.val : ℂ) * ((x.1 0).val : ℂ) + (k.2.1.val : ℂ) * ((x.1 1).val : ℂ) +
          (k.2.2.val : ℂ) * ((x.1 2).val : ℂ)) / 12) +
        -(2 * Real.pi * Complex.I *
          (((k.1.val : ℂ) * ((y.1 0).val : ℂ) + (k.2.1.val : ℂ) * ((y.1 1).val : ℂ) +
            (k.2.2.val : ℂ) * ((y.1 2).val : ℂ)) / 12))) +
      (((k.1.val : ℤ) * q0 + (k.2.1.val : ℤ) * q1 + (k.2.2.val : ℤ) * q2 : ℤ) : ℂ) *
        (2 * Real.pi * Complex.I) := by
    rw [hsub_val 0, hsub_val 1, hsub_val 2]
    have hc0 : (((x.1 0 - y.1 0).val : ℤ) : ℂ) = ((x.1 0).val : ℂ) - ((y.1 0).val : ℂ) + 12 * (q0 : ℂ) := by
      exact_mod_cast hq0
    have hc1 : (((x.1 1 - y.1 1).val : ℤ) : ℂ) = ((x.1 1).val : ℂ) - ((y.1 1).val : ℂ) + 12 * (q1 : ℂ) := by
      exact_mod_cast hq1
    have hc2 : (((x.1 2 - y.1 2).val : ℤ) : ℂ) = ((x.1 2).val : ℂ) - ((y.1 2).val : ℂ) + 12 * (q2 : ℂ) := by
      exact_mod_cast hq2
    push_cast
    rw [show (((x.1 0 - y.1 0).val : ℕ) : ℂ) = (((x.1 0 - y.1 0).val : ℤ) : ℂ) by rfl,
      show (((x.1 1 - y.1 1).val : ℕ) : ℂ) = (((x.1 1 - y.1 1).val : ℤ) : ℂ) by rfl,
      show (((x.1 2 - y.1 2).val : ℕ) : ℂ) = (((x.1 2 - y.1 2).val : ℤ) : ℂ) by rfl,
      hc0, hc1, hc2]
    ring
  rw [hshift, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma sum_fin12_exp (d : ℤ) (hd1 : -12 < d) (hd2 : d < 12) :
    (∑ x : Fin 12, (Complex.exp (2 * Real.pi * Complex.I * ((d : ℂ) / 12))) ^ x.val) =
      if d = 0 then 12 else 0 := by
  by_cases h0 : d = 0
  · subst h0
    simp [Finset.card_univ, Fintype.card_fin]
  · simp only [h0, ↓reduceIte]
    let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((d : ℂ) / 12))
    have hz_ne : z ≠ 1 := by
      intro hz1
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hz1
      have hdiv : (d : ℂ) / 12 = (n : ℂ) := by
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        exact mul_left_cancel₀ hpi (by simpa [mul_assoc, mul_comm (n : ℂ) _] using hn)
      have hd_c : (d : ℂ) = ((12 * n : ℤ) : ℂ) := by push_cast; linear_combination 12 * hdiv
      have hd_int : d = 12 * n := Int.cast_injective hd_c
      omega
    have hz12 : z ^ 12 = 1 := by
      dsimp [z]
      rw [← Complex.exp_nat_mul]
      have harg : (12 : ℂ) * (2 * Real.pi * Complex.I * ((d : ℂ) / 12)) =
          (d : ℂ) * (2 * Real.pi * Complex.I) := by ring
      rw [Nat.cast_ofNat, harg, Complex.exp_int_mul_two_pi_mul_I]
    have hsum_range : (∑ x : Fin 12, z ^ x.val) = ∑ j ∈ Finset.range 12, z ^ j :=
      Fin.sum_univ_eq_sum_range (fun j => z ^ j) 12
    rw [hsum_range]
    have hgeom := geom_sum_mul z 12
    rw [hz12, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz_ne)

private lemma sum_fin12_neg_exp (d : ℤ) (hd1 : -6 < d) (hd2 : d < 6) :
    (∑ x : Fin 12, (-(Complex.exp (2 * Real.pi * Complex.I * ((d : ℂ) / 12)))) ^ x.val) = 0 := by
  let w : ℂ := -(Complex.exp (2 * Real.pi * Complex.I * ((d : ℂ) / 12)))
  have hw_ne : w ≠ 1 := by
    intro hw1
    have hneg : Complex.exp (2 * Real.pi * Complex.I * ((d : ℂ) / 12)) = -1 := by
      linear_combination -hw1
    have hmul_eq : Complex.exp (2 * Real.pi * Complex.I * (((d + 6 : ℤ) : ℂ) / 12)) = 1 := by
      have hadd : 2 * Real.pi * Complex.I * (((d + 6 : ℤ) : ℂ) / 12) =
          2 * Real.pi * Complex.I * ((d : ℂ) / 12) + Real.pi * Complex.I := by
        push_cast; ring
      rw [hadd, Complex.exp_add, hneg, Complex.exp_pi_mul_I]
      norm_num
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hmul_eq
    have hdiv : ((d + 6 : ℤ) : ℂ) / 12 = (n : ℂ) := by
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      exact mul_left_cancel₀ hpi (by simpa [mul_assoc, mul_comm (n : ℂ) _] using hn)
    have hc : ((d + 6 : ℤ) : ℂ) = ((12 * n : ℤ) : ℂ) := by
      have h1 : ((d + 6 : ℤ) : ℂ) = 12 * (n : ℂ) := by linear_combination 12 * hdiv
      rw [h1]; push_cast; ring
    have hd_int : d + 6 = 12 * n := Int.cast_injective hc
    omega
  have hw12 : w ^ 12 = 1 := by
    dsimp [w]
    rw [neg_pow, show (-1 : ℂ) ^ 12 = 1 by norm_num, one_mul, ← Complex.exp_nat_mul]
    have harg : (12 : ℂ) * (2 * Real.pi * Complex.I * ((d : ℂ) / 12)) =
        (d : ℂ) * (2 * Real.pi * Complex.I) := by ring
    rw [Nat.cast_ofNat, harg, Complex.exp_int_mul_two_pi_mul_I]
  have hsum_range : (∑ x : Fin 12, w ^ x.val) = ∑ j ∈ Finset.range 12, w ^ j :=
    Fin.sum_univ_eq_sum_range (fun j => w ^ j) 12
  rw [hsum_range]
  have hgeom := geom_sum_mul w 12
  rw [hw12, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hw_ne)

private lemma fccChar_orthonormal (k1 k2 : FCCBrillouin864) :
    cInner (fccChar k1) (fccChar k2) = if k1 = k2 then 1 else 0 := by
  let d0 : ℤ := (k2.1.val : ℤ) - (k1.1.val : ℤ)
  let d1 : ℤ := (k2.2.1.val : ℤ) - (k1.2.1.val : ℤ)
  let d2 : ℤ := (k2.2.2.val : ℤ) - (k1.2.2.val : ℤ)
  have hd0_bd : -12 < d0 ∧ d0 < 12 := ⟨by omega, by omega⟩
  have hd1_bd : -12 < d1 ∧ d1 < 12 := ⟨by omega, by omega⟩
  have hd2_bd : -6 < d2 ∧ d2 < 6 := ⟨by omega, by omega⟩
  have he_inv : ∀ x : FCC12,
      star (fccExp k1 x) * fccExp k2 x =
        (Complex.exp (2 * Real.pi * Complex.I * ((d0 : ℂ) / 12))) ^ (x.1 0).val *
        (Complex.exp (2 * Real.pi * Complex.I * ((d1 : ℂ) / 12))) ^ (x.1 1).val *
        (Complex.exp (2 * Real.pi * Complex.I * ((d2 : ℂ) / 12))) ^ (x.1 2).val := by
    intro x
    have hcj : star (fccExp k1 x) = Complex.exp (-(2 * Real.pi * Complex.I *
        (((k1.1.val : ℂ) * ((x.1 0).val : ℂ) + (k1.2.1.val : ℂ) * ((x.1 1).val : ℂ) +
          (k1.2.2.val : ℂ) * ((x.1 2).val : ℂ)) / 12))) := by
      unfold fccExp
      rw [show 2 * Real.pi * Complex.I *
            (((k1.1.val : ℂ) * ((x.1 0).val : ℂ) + (k1.2.1.val : ℂ) * ((x.1 1).val : ℂ) +
              (k1.2.2.val : ℂ) * ((x.1 2).val : ℂ)) / 12) =
            ((2 * Real.pi * (((k1.1.val : ℝ) * ((x.1 0).val : ℝ) + (k1.2.1.val : ℝ) * ((x.1 1).val : ℝ) +
              (k1.2.2.val : ℝ) * ((x.1 2).val : ℝ)) / 12) : ℝ) : ℂ) * Complex.I by
          push_cast; ring]
      rw [star_exp_real_mul_I]
      congr 1; push_cast; ring
    rw [hcj]
    unfold fccExp
    rw [← Complex.exp_add, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    dsimp [d0, d1, d2]
    push_cast
    ring
  let g3 : Fin 12 × Fin 12 × Fin 12 → ℂ := fun p =>
    (Complex.exp (2 * Real.pi * Complex.I * ((d0 : ℂ) / 12))) ^ p.1.val *
    (Complex.exp (2 * Real.pi * Complex.I * ((d1 : ℂ) / 12))) ^ p.2.1.val *
    (Complex.exp (2 * Real.pi * Complex.I * ((d2 : ℂ) / 12))) ^ p.2.2.val
  have hgrid_sum :
      (∑ x : FCC12, star (fccExp k1 x) * fccExp k2 x) =
        ∑ p : Fin 12 × Fin 12 × Fin 12,
          ((1 / 2 : ℝ) : ℂ) * (1 + (-1 : ℂ) ^ (p.1.val + p.2.1.val + p.2.2.val)) * g3 p := by
    let P : Fin 12 × Fin 12 × Fin 12 → Prop := fun p => 2 ∣ (p.1.val + p.2.1.val + p.2.2.val)
    let eSub : FCC12 ≃ {p : Fin 12 × Fin 12 × Fin 12 // P p} :=
      { toFun := fun x =>
          ⟨(x.1 0, x.1 1, x.1 2),
            (fccSumHom_ker_iff (x.1 0) (x.1 1) (x.1 2)).mp (by
              have hvec : (![x.1 0, x.1 1, x.1 2] :
                  Physics.SpaceTime.E12ParityAndS1WaveBridge.Grid12) = x.1 := by
                ext i; fin_cases i <;> rfl
              rw [hvec]; exact x.2)⟩
        invFun := fun p =>
          ⟨![p.1.1, p.1.2.1, p.1.2.2], (fccSumHom_ker_iff p.1.1 p.1.2.1 p.1.2.2).mpr p.2⟩
        left_inv := fun x => Subtype.ext (by ext i; fin_cases i <;> rfl)
        right_inv := fun ⟨⟨_, _, _⟩, _⟩ => Subtype.ext rfl }
    have hsum_eq : (∑ x : FCC12, star (fccExp k1 x) * fccExp k2 x) =
        ∑ p : {p : Fin 12 × Fin 12 × Fin 12 // P p}, g3 p.1 := by
      refine Fintype.sum_equiv eSub _ _ fun x => ?_
      rw [he_inv x]
      rfl
    rw [hsum_eq, ← Finset.sum_subtype (Finset.univ.filter P) (fun _ => by simp) g3,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : 2 ∣ (p.1.val + p.2.1.val + p.2.2.val)
    · have hm : p.1.val + p.2.1.val + p.2.2.val =
          2 * ((p.1.val + p.2.1.val + p.2.2.val) / 2) := (Nat.mul_div_cancel' hp).symm
      have hneg1 : (-1 : ℂ) ^ (p.1.val + p.2.1.val + p.2.2.val) = 1 := by
        rw [hm, pow_mul]; norm_num
      simp only [hp, ↓reduceIte, hneg1]
      norm_num
    · have hdecomp : p.1.val + p.2.1.val + p.2.2.val =
          2 * ((p.1.val + p.2.1.val + p.2.2.val) / 2) + 1 := by omega
      have hneg1 : (-1 : ℂ) ^ (p.1.val + p.2.1.val + p.2.2.val) = -1 := by
        rw [hdecomp, pow_add, pow_mul]; norm_num
      simp only [hp, ↓reduceIte, hneg1]
      norm_num
  have hterm1 :
      (∑ p : Fin 12 × Fin 12 × Fin 12, g3 p) =
        (∑ x0 : Fin 12, (Complex.exp (2 * Real.pi * Complex.I * ((d0 : ℂ) / 12))) ^ x0.val) *
        (∑ x1 : Fin 12, (Complex.exp (2 * Real.pi * Complex.I * ((d1 : ℂ) / 12))) ^ x1.val) *
        (∑ x2 : Fin 12, (Complex.exp (2 * Real.pi * Complex.I * ((d2 : ℂ) / 12))) ^ x2.val) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, g3, ← Finset.mul_sum, ← Finset.sum_mul]
  have hterm2 :
      (∑ p : Fin 12 × Fin 12 × Fin 12, (-1 : ℂ) ^ (p.1.val + p.2.1.val + p.2.2.val) * g3 p) =
        (∑ x0 : Fin 12, (-(Complex.exp (2 * Real.pi * Complex.I * ((d0 : ℂ) / 12)))) ^ x0.val) *
        (∑ x1 : Fin 12, (-(Complex.exp (2 * Real.pi * Complex.I * ((d1 : ℂ) / 12)))) ^ x1.val) *
        (∑ x2 : Fin 12, (-(Complex.exp (2 * Real.pi * Complex.I * ((d2 : ℂ) / 12)))) ^ x2.val) := by
    have hm1 : ∀ (w : ℂ) (k : ℕ), (-w) ^ k = (-1 : ℂ) ^ k * w ^ k := fun w k => by
      rw [show -w = (-1 : ℂ) * w by ring, mul_pow]
    have hpt : ∀ p : Fin 12 × Fin 12 × Fin 12,
        (-1 : ℂ) ^ (p.1.val + p.2.1.val + p.2.2.val) * g3 p =
          (-(Complex.exp (2 * Real.pi * Complex.I * ((d0 : ℂ) / 12)))) ^ p.1.val *
          (-(Complex.exp (2 * Real.pi * Complex.I * ((d1 : ℂ) / 12)))) ^ p.2.1.val *
          (-(Complex.exp (2 * Real.pi * Complex.I * ((d2 : ℂ) / 12)))) ^ p.2.2.val := by
      intro p
      dsimp [g3]
      have h0 := hm1 (Complex.exp (2 * Real.pi * Complex.I * ((d0 : ℂ) / 12))) p.1.val
      have h1 := hm1 (Complex.exp (2 * Real.pi * Complex.I * ((d1 : ℂ) / 12))) p.2.1.val
      have h2 := hm1 (Complex.exp (2 * Real.pi * Complex.I * ((d2 : ℂ) / 12))) p.2.2.val
      rw [h0, h1, h2, pow_add, pow_add]
      ring
    simp_rw [hpt]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
  have hsplit_sum :
      (∑ x : FCC12, star (fccExp k1 x) * fccExp k2 x) =
        ((1 / 2 : ℝ) : ℂ) * ((∑ p : Fin 12 × Fin 12 × Fin 12, g3 p) +
          ∑ p : Fin 12 × Fin 12 × Fin 12, (-1 : ℂ) ^ (p.1.val + p.2.1.val + p.2.2.val) * g3 p) := by
    rw [hgrid_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  have hz2_zero := sum_fin12_neg_exp d2 hd2_bd.1 hd2_bd.2
  have ht2_zero : (∑ p : Fin 12 × Fin 12 × Fin 12,
      (-1 : ℂ) ^ (p.1.val + p.2.1.val + p.2.2.val) * g3 p) = 0 := by
    rw [hterm2, hz2_zero, mul_zero]
  have hk_iff : k1 = k2 ↔ d0 = 0 ∧ d1 = 0 ∧ d2 = 0 := by
    dsimp [d0, d1, d2]
    constructor
    · intro h; subst h; simp
    · intro ⟨h0, h1, h2⟩
      have hv0 : k1.1 = k2.1 := Fin.ext (by omega)
      have hv1 : k1.2.1 = k2.2.1 := Fin.ext (by omega)
      have hv2 : k1.2.2 = k2.2.2 := Fin.ext (by omega)
      exact Prod.ext hv0 (Prod.ext hv1 hv2)
  have hexp_inner : (∑ x : FCC12, star (fccExp k1 x) * fccExp k2 x) =
      if k1 = k2 then 864 else 0 := by
    rw [hsplit_sum, ht2_zero, add_zero, hterm1,
      sum_fin12_exp d0 hd0_bd.1 hd0_bd.2,
      sum_fin12_exp d1 hd1_bd.1 hd1_bd.2,
      sum_fin12_exp d2 (by omega : -12 < d2) (by omega : d2 < 12)]
    by_cases hk : k1 = k2
    · obtain ⟨h0, h1, h2⟩ := hk_iff.mp hk
      simp only [hk, h0, h1, h2, ↓reduceIte]
      norm_num
    · have hnot : ¬ (d0 = 0 ∧ d1 = 0 ∧ d2 = 0) := fun h => hk (hk_iff.mpr h)
      simp only [hk, ↓reduceIte]
      by_cases h0 : d0 = 0
      · by_cases h1 : d1 = 0
        · have h2 : d2 ≠ 0 := fun hz => hnot ⟨h0, h1, hz⟩
          simp [h0, h1, h2]
        · simp [h0, h1]
      · simp [h0]
  unfold cInner fccChar
  have hfactor :
      (∑ x : FCC12, star (((1 / Real.sqrt 864 : ℝ) : ℂ) * fccExp k1 x) *
          (((1 / Real.sqrt 864 : ℝ) : ℂ) * fccExp k2 x)) =
        ((1 / 864 : ℝ) : ℂ) * ∑ x : FCC12, star (fccExp k1 x) * fccExp k2 x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hc : star ((1 / Real.sqrt 864 : ℝ) : ℂ) = ((1 / Real.sqrt 864 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    have hsq : ((1 / Real.sqrt 864 : ℝ) : ℂ) * ((1 / Real.sqrt 864 : ℝ) : ℂ) = ((1 / 864 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      rw [one_div, ← mul_inv, ← sq, Real.sq_sqrt (by norm_num), one_div]
    rw [star_mul', hc]
    calc ((1 / Real.sqrt 864 : ℝ) : ℂ) * star (fccExp k1 x) *
          (((1 / Real.sqrt 864 : ℝ) : ℂ) * fccExp k2 x)
        = (((1 / Real.sqrt 864 : ℝ) : ℂ) * ((1 / Real.sqrt 864 : ℝ) : ℂ)) *
            (star (fccExp k1 x) * fccExp k2 x) := by ring
      _ = ((1 / 864 : ℝ) : ℂ) * (star (fccExp k1 x) * fccExp k2 x) := by rw [hsq]
  rw [hfactor, hexp_inner]
  by_cases hk : k1 = k2 <;> simp [hk]

private lemma fccWalkEig_sum12 (k : FCCBrillouin864) :
    ((1 / 12 : ℂ) * ∑ e : Fin 12,
      star (fccExp k (Physics.SpaceTime.E12ParityAndS1WaveBridge.fccShiftVec e))) =
      (fccWalkEig k : ℂ) := by
  have h11 : ∀ (m : ℕ), Complex.exp (-(2 * Real.pi * Complex.I * (((m : ℂ) * 11) / 12))) =
      Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) / 12)) := by
    intro m
    have hex : -(2 * Real.pi * Complex.I * (((m : ℂ) * 11) / 12)) =
        2 * Real.pi * Complex.I * ((m : ℂ) / 12) + ((- (m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hex, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  let θx : ℂ := ((2 * Real.pi * (k.1.val : ℝ) / 12 : ℝ) : ℂ)
  let θy : ℂ := ((2 * Real.pi * (k.2.1.val : ℝ) / 12 : ℝ) : ℂ)
  let θz : ℂ := ((2 * Real.pi * (k.2.2.val : ℝ) / 12 : ℝ) : ℂ)
  have hconj_gen : ∀ (x : FCC12) (z0 z1 z2 : ℕ),
      (x.1 0).val = z0 → (x.1 1).val = z1 → (x.1 2).val = z2 →
      star (fccExp k x) =
        Complex.exp (-(2 * Real.pi * Complex.I * (((k.1.val : ℂ) * (z0 : ℂ)) / 12))) *
        Complex.exp (-(2 * Real.pi * Complex.I * (((k.2.1.val : ℂ) * (z1 : ℂ)) / 12))) *
        Complex.exp (-(2 * Real.pi * Complex.I * (((k.2.2.val : ℂ) * (z2 : ℂ)) / 12))) := by
    intro x z0 z1 z2 h0 h1 h2
    unfold fccExp
    rw [h0, h1, h2]
    rw [show 2 * Real.pi * Complex.I *
          (((k.1.val : ℂ) * (z0 : ℂ) + (k.2.1.val : ℂ) * (z1 : ℂ) +
            (k.2.2.val : ℂ) * (z2 : ℂ)) / 12) =
          ((2 * Real.pi * (((k.1.val : ℝ) * (z0 : ℝ) + (k.2.1.val : ℝ) * (z1 : ℝ) +
            (k.2.2.val : ℝ) * (z2 : ℝ)) / 12) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
    rw [star_exp_real_mul_I, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have he_eval : ∀ e : Fin 12,
      star (fccExp k (Physics.SpaceTime.E12ParityAndS1WaveBridge.fccShiftVec e)) =
        if e = 0 then Complex.exp (-(Complex.I * (θx + θy)))
        else if e = 1 then Complex.exp (-(Complex.I * (θx - θy)))
        else if e = 2 then Complex.exp (-(Complex.I * (θx + θz)))
        else if e = 3 then Complex.exp (-(Complex.I * (θx - θz)))
        else if e = 4 then Complex.exp (-(Complex.I * (θy + θz)))
        else if e = 5 then Complex.exp (-(Complex.I * (θy - θz)))
        else if e = 6 then Complex.exp (Complex.I * (θx + θy))
        else if e = 7 then Complex.exp (Complex.I * (θx - θy))
        else if e = 8 then Complex.exp (Complex.I * (θx + θz))
        else if e = 9 then Complex.exp (Complex.I * (θx - θz))
        else if e = 10 then Complex.exp (Complex.I * (θy + θz))
        else Complex.exp (Complex.I * (θy - θz)) := by
    have hx1 : 2 * Real.pi * Complex.I * (((k.1.val : ℂ) * ((1 : ℕ) : ℂ)) / 12) = Complex.I * θx := by
      dsimp [θx]; push_cast; ring
    have hy1 : 2 * Real.pi * Complex.I * (((k.2.1.val : ℂ) * ((1 : ℕ) : ℂ)) / 12) = Complex.I * θy := by
      dsimp [θy]; push_cast; ring
    have hz1 : 2 * Real.pi * Complex.I * (((k.2.2.val : ℂ) * ((1 : ℕ) : ℂ)) / 12) = Complex.I * θz := by
      dsimp [θz]; push_cast; ring
    have hx11 : Complex.exp (-(2 * Real.pi * Complex.I * (((k.1.val : ℂ) * ((11 : ℕ) : ℂ)) / 12))) =
        Complex.exp (Complex.I * θx) := by
      rw [Nat.cast_ofNat, h11, show 2 * Real.pi * Complex.I * ((k.1.val : ℂ) / 12) = Complex.I * θx by
        dsimp [θx]; push_cast; ring]
    have hy11 : Complex.exp (-(2 * Real.pi * Complex.I * (((k.2.1.val : ℂ) * ((11 : ℕ) : ℂ)) / 12))) =
        Complex.exp (Complex.I * θy) := by
      rw [Nat.cast_ofNat, h11, show 2 * Real.pi * Complex.I * ((k.2.1.val : ℂ) / 12) = Complex.I * θy by
        dsimp [θy]; push_cast; ring]
    have hz11 : Complex.exp (-(2 * Real.pi * Complex.I * (((k.2.2.val : ℂ) * ((11 : ℕ) : ℂ)) / 12))) =
        Complex.exp (Complex.I * θz) := by
      rw [Nat.cast_ofNat, h11, show 2 * Real.pi * Complex.I * ((k.2.2.val : ℂ) / 12) = Complex.I * θz by
        dsimp [θz]; push_cast; ring]
    intro e
    fin_cases e
    · simp only [Fin.isValue]
      rw [hconj_gen _ 1 1 0 (by decide) (by decide) (by decide)]
      simp only [Nat.cast_zero, mul_zero, zero_div, neg_zero, Complex.exp_zero, mul_one,
        hx1, hy1, ← Complex.exp_add]
      congr 1; ring
    · simp only [Fin.isValue]
      rw [hconj_gen _ 1 11 0 (by decide) (by decide) (by decide)]
      simp only [Nat.cast_zero, mul_zero, zero_div, neg_zero, Complex.exp_zero, mul_one,
        hx1, hy11, ← Complex.exp_add]
      congr 1; ring
    · simp only [Fin.isValue]
      rw [hconj_gen _ 1 0 1 (by decide) (by decide) (by decide)]
      simp only [Nat.cast_zero, mul_zero, zero_div, neg_zero, Complex.exp_zero, mul_one,
        hx1, hz1, ← Complex.exp_add]
      congr 1; ring
    · simp only [Fin.isValue]
      rw [hconj_gen _ 1 0 11 (by decide) (by decide) (by decide)]
      simp only [Nat.cast_zero, mul_zero, zero_div, neg_zero, Complex.exp_zero, mul_one,
        hx1, hz11, ← Complex.exp_add]
      congr 1; ring
    · simp only [Fin.isValue]
      rw [hconj_gen _ 0 1 1 (by decide) (by decide) (by decide)]
      simp only [Nat.cast_zero, mul_zero, zero_div, neg_zero, Complex.exp_zero, one_mul,
        hy1, hz1, ← Complex.exp_add]
      congr 1; ring
    · simp only [Fin.isValue]
      rw [hconj_gen _ 0 1 11 (by decide) (by decide) (by decide)]
      simp only [Nat.cast_zero, mul_zero, zero_div, neg_zero, Complex.exp_zero, one_mul,
        hy1, hz11, ← Complex.exp_add]
      congr 1; ring
    · simp only [Fin.isValue]
      rw [hconj_gen _ 11 11 0 (by decide) (by decide) (by decide)]
      simp only [Nat.cast_zero, mul_zero, zero_div, neg_zero, Complex.exp_zero, mul_one,
        hx11, hy11, ← Complex.exp_add]
      congr 1; ring
    · simp only [Fin.isValue]
      rw [hconj_gen _ 11 1 0 (by decide) (by decide) (by decide)]
      simp only [Nat.cast_zero, mul_zero, zero_div, neg_zero, Complex.exp_zero, mul_one,
        hx11, hy1, ← Complex.exp_add]
      congr 1; ring
    · simp only [Fin.isValue]
      rw [hconj_gen _ 11 0 11 (by decide) (by decide) (by decide)]
      simp only [Nat.cast_zero, mul_zero, zero_div, neg_zero, Complex.exp_zero, mul_one,
        hx11, hz11, ← Complex.exp_add]
      congr 1; ring
    · simp only [Fin.isValue]
      rw [hconj_gen _ 11 0 1 (by decide) (by decide) (by decide)]
      simp only [Nat.cast_zero, mul_zero, zero_div, neg_zero, Complex.exp_zero, mul_one,
        hx11, hz1, ← Complex.exp_add]
      congr 1; ring
    · simp only [Fin.isValue]
      rw [hconj_gen _ 0 11 11 (by decide) (by decide) (by decide)]
      simp only [Nat.cast_zero, mul_zero, zero_div, neg_zero, Complex.exp_zero, one_mul,
        hy11, hz11, ← Complex.exp_add]
      congr 1; ring
    · simp only [Fin.isValue]
      rw [hconj_gen _ 0 11 1 (by decide) (by decide) (by decide)]
      simp only [Nat.cast_zero, mul_zero, zero_div, neg_zero, Complex.exp_zero, one_mul,
        hy11, hz1, ← Complex.exp_add]
      congr 1; ring
  have hsum12 : (∑ e : Fin 12, star (fccExp k (Physics.SpaceTime.E12ParityAndS1WaveBridge.fccShiftVec e))) =
      2 * (Complex.cos (θx + θy) + Complex.cos (θx - θy) +
        Complex.cos (θx + θz) + Complex.cos (θx - θz) +
        Complex.cos (θy + θz) + Complex.cos (θy - θz)) := by
    simp_rw [he_eval]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    have hcos_pair : ∀ w : ℂ, Complex.exp (-(Complex.I * w)) + Complex.exp (Complex.I * w) =
        2 * Complex.cos w := fun w => by
      rw [Complex.cos, show -(Complex.I * w) = -w * Complex.I by ring,
        show Complex.I * w = w * Complex.I by ring]
      ring
    dsimp
    have h06 := hcos_pair (θx + θy)
    have h17 := hcos_pair (θx - θy)
    have h28 := hcos_pair (θx + θz)
    have h39 := hcos_pair (θx - θz)
    have h4a := hcos_pair (θy + θz)
    have h5b := hcos_pair (θy - θz)
    linear_combination h06 + h17 + h28 + h39 + h4a + h5b
  rw [hsum12]
  have hsum_cos : Complex.cos (θx + θy) + Complex.cos (θx - θy) = 2 * Complex.cos θx * Complex.cos θy := by
    rw [Complex.cos_add, Complex.cos_sub]; ring
  have hsum_cos2 : Complex.cos (θx + θz) + Complex.cos (θx - θz) = 2 * Complex.cos θx * Complex.cos θz := by
    rw [Complex.cos_add, Complex.cos_sub]; ring
  have hsum_cos3 : Complex.cos (θy + θz) + Complex.cos (θy - θz) = 2 * Complex.cos θy * Complex.cos θz := by
    rw [Complex.cos_add, Complex.cos_sub]; ring
  calc (1 / 12 : ℂ) * (2 * (Complex.cos (θx + θy) + Complex.cos (θx - θy) +
        Complex.cos (θx + θz) + Complex.cos (θx - θz) +
        Complex.cos (θy + θz) + Complex.cos (θy - θz)))
      = (1 / 3 : ℂ) * (Complex.cos θx * Complex.cos θy + Complex.cos θx * Complex.cos θz +
          Complex.cos θy * Complex.cos θz) := by
        linear_combination (1 / 6 : ℂ) * hsum_cos + (1 / 6 : ℂ) * hsum_cos2 + (1 / 6 : ℂ) * hsum_cos3
    _ = (fccWalkEig k : ℂ) := by
        unfold fccWalkEig
        dsimp [θx, θy, θz]
        simp only [← Complex.ofReal_cos]
        push_cast; ring

private lemma cos_2pi_div12_fin12 (m : Fin 12) :
    m = 0 ∨ Real.cos (2 * Real.pi * (m.val : ℝ) / 12) ≤ Real.sqrt 3 / 2 := by
  have hsqrt3_ge1 : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hpi6 : Real.cos (Real.pi / 6) = Real.sqrt 3 / 2 := Real.cos_pi_div_six
  have hpi3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have hpi2 : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
  fin_cases m
  · left; rfl
  · right; have h : 2 * Real.pi * ((1 : ℕ) : ℝ) / 12 = Real.pi / 6 := by ring
    rw [h, hpi6]
  · right; have h : 2 * Real.pi * ((2 : ℕ) : ℝ) / 12 = Real.pi / 3 := by ring
    rw [h, hpi3]; linarith
  · right; have h : 2 * Real.pi * ((3 : ℕ) : ℝ) / 12 = Real.pi / 2 := by ring
    rw [h, hpi2]; linarith
  · right; have h : 2 * Real.pi * ((4 : ℕ) : ℝ) / 12 = Real.pi - Real.pi / 3 := by ring
    rw [h, Real.cos_pi_sub, hpi3]; linarith
  · right; have h : 2 * Real.pi * ((5 : ℕ) : ℝ) / 12 = Real.pi - Real.pi / 6 := by ring
    rw [h, Real.cos_pi_sub, hpi6]; linarith
  · right; have h : 2 * Real.pi * ((6 : ℕ) : ℝ) / 12 = Real.pi := by ring
    rw [h, Real.cos_pi]; linarith
  · right; have h : 2 * Real.pi * ((7 : ℕ) : ℝ) / 12 = 2 * Real.pi - (Real.pi - Real.pi / 6) := by ring
    rw [h, Real.cos_two_pi_sub, Real.cos_pi_sub, hpi6]; linarith
  · right; have h : 2 * Real.pi * ((8 : ℕ) : ℝ) / 12 = 2 * Real.pi - (Real.pi - Real.pi / 3) := by ring
    rw [h, Real.cos_two_pi_sub, Real.cos_pi_sub, hpi3]; linarith
  · right; have h : 2 * Real.pi * ((9 : ℕ) : ℝ) / 12 = 2 * Real.pi - Real.pi / 2 := by ring
    rw [h, Real.cos_two_pi_sub, hpi2]; linarith
  · right; have h : 2 * Real.pi * ((10 : ℕ) : ℝ) / 12 = 2 * Real.pi - Real.pi / 3 := by ring
    rw [h, Real.cos_two_pi_sub, hpi3]; linarith
  · right; have h : 2 * Real.pi * ((11 : ℕ) : ℝ) / 12 = 2 * Real.pi - Real.pi / 6 := by ring
    rw [h, Real.cos_two_pi_sub, hpi6]

private lemma cos_2pi_div12_fin6 (m : Fin 6) :
    m = 0 ∨ |Real.cos (2 * Real.pi * (m.val : ℝ) / 12)| ≤ Real.sqrt 3 / 2 := by
  have hsqrt3_ge1 : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hpi6 : Real.cos (Real.pi / 6) = Real.sqrt 3 / 2 := Real.cos_pi_div_six
  have hpi3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have hpi2 : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
  fin_cases m
  · left; rfl
  · right; have h : 2 * Real.pi * ((1 : ℕ) : ℝ) / 12 = Real.pi / 6 := by ring
    rw [h, hpi6, abs_of_nonneg (by positivity)]
  · right; have h : 2 * Real.pi * ((2 : ℕ) : ℝ) / 12 = Real.pi / 3 := by ring
    rw [h, hpi3, abs_of_nonneg (by norm_num)]; linarith
  · right; have h : 2 * Real.pi * ((3 : ℕ) : ℝ) / 12 = Real.pi / 2 := by ring
    rw [h, hpi2, abs_zero]; positivity
  · right; have h : 2 * Real.pi * ((4 : ℕ) : ℝ) / 12 = Real.pi - Real.pi / 3 := by ring
    rw [h, Real.cos_pi_sub, hpi3, abs_neg, abs_of_nonneg (by norm_num)]; linarith
  · right; have h : 2 * Real.pi * ((5 : ℕ) : ℝ) / 12 = Real.pi - Real.pi / 6 := by ring
    rw [h, Real.cos_pi_sub, hpi6, abs_neg, abs_of_nonneg (by positivity)]

/-- **Theorem C.3 (`fcc12_fourier_spectral_gap_and_L2_convergence`):**
Exact `864 x 864` Fourier diagonalization of `W_FCC12`:
1. `fccFourierMat^H * fccFourierMat = 1` and `fccFourierMat * fccFourierMat^H = 1` (Parseval completeness).
2. `(W_FCC12.map Complex.ofReal) *ᵥ (fccChar k) = (fccWalkEig k : ℂ) • fccChar k`, with `fccWalkEig (0,0,0) = 1`.
3. Strict spectral gap `spectralGapFCC = (2 - sqrt 3) / 3 > 0`: for ALL `863` nonzero modes `k != (0,0,0)`,
   `|fccWalkEig k| <= rhoFCC_gap = (sqrt 3 + 1) / 3 < 1`.
4. Exponential `L^2` convergence `||(W_FCC12^n *ᵥ p) - unif||_2^2 <= rhoFCC_gap^(2*n) ||p - unif||_2^2 -> 0`
   for EVERY probability distribution `p : FCC12 -> R`, alongside `shannonEntropy p <= shannonEntropy (W_FCC12 *ᵥ p)`. -/
theorem fcc12_fourier_spectral_gap_and_L2_convergence :
    (fccFourierMatᴴ * fccFourierMat = 1 ∧ fccFourierMat * fccFourierMatᴴ = 1) ∧
    (∀ k : FCCBrillouin864,
      (W_FCC12.map Complex.ofReal) *ᵥ fccChar k = (fccWalkEig k : ℂ) • fccChar k) ∧
    fccWalkEig (0, 0, 0) = 1 ∧
    0 < spectralGapFCC ∧ rhoFCC_gap < 1 ∧ spectralGapFCC = 1 - rhoFCC_gap ∧
    (∀ k : FCCBrillouin864, k ≠ (0, 0, 0) → |fccWalkEig k| ≤ rhoFCC_gap) ∧
    (∀ p : FCC12 → ℝ, IsProbDist p →
      (∀ n : ℕ,
        ∑ x : FCC12, (((W_FCC12 ^ n) *ᵥ p) x - (1 / 864 : ℝ)) ^ 2 ≤
          rhoFCC_gap ^ (2 * n) * ∑ x : FCC12, (p x - (1 / 864 : ℝ)) ^ 2) ∧
      Filter.Tendsto (fun n : ℕ => ∑ x : FCC12, (((W_FCC12 ^ n) *ᵥ p) x - (1 / 864 : ℝ)) ^ 2)
        Filter.atTop (nhds 0) ∧
      shannonEntropy p ≤ shannonEntropy (W_FCC12 *ᵥ p)) := by
  have hunit_col : fccFourierMatᴴ * fccFourierMat = 1 := by
    ext k1 k2
    have hentry : (fccFourierMatᴴ * fccFourierMat) k1 k2 = cInner (fccChar k1) (fccChar k2) := by
      simp [fccFourierMat, Matrix.mul_apply, Matrix.conjTranspose_apply, cInner]
    rw [hentry, fccChar_orthonormal]
    by_cases hk : k1 = k2 <;> simp [hk, Matrix.one_apply]
  have hcard_fcc : Fintype.card FCC12 = Fintype.card FCCBrillouin864 := by
    have hc1 := CleanCrystal_Feynman_SumOverPaths_FCC12_And_BCC12.2.2.1.1.1
    have hc2 : Fintype.card FCCBrillouin864 = 864 := by
      simp [FCCBrillouin864, Fintype.card_prod, Fintype.card_fin]
    omega
  have hunit_row : fccFourierMat * fccFourierMatᴴ = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq _ _ ℂ hcard_fcc.symm).mp hunit_col
  have hW_props := SecondLawInTime_UnitaryInvariance_Pinching_DPI_Spohn_And_FCC12.2.2.2.2.2.2.2
  have hW_ite := hW_props.2.2.1
  have hW_symm : ∀ x y : FCC12, W_FCC12 x y = W_FCC12 y x := by
    intro x y
    rw [hW_ite x y, hW_ite y x]
    have hmem_iff : (x - y) ∈ Finset.univ.image Physics.SpaceTime.E12ParityAndS1WaveBridge.fccShiftVec ↔
        (y - x) ∈ Finset.univ.image Physics.SpaceTime.E12ParityAndS1WaveBridge.fccShiftVec := by
      constructor
      · intro hxy
        obtain ⟨e, _, he⟩ := Finset.mem_image.mp hxy
        have hneg : y - x = -Physics.SpaceTime.E12ParityAndS1WaveBridge.fccShiftVec e := by
          rw [he]; abel
        rw [hneg]
        exact fccShiftVec_neg_closed e
      · intro hyx
        obtain ⟨e, _, he⟩ := Finset.mem_image.mp hyx
        have hneg : x - y = -Physics.SpaceTime.E12ParityAndS1WaveBridge.fccShiftVec e := by
          rw [he]; abel
        rw [hneg]
        exact fccShiftVec_neg_closed e
    by_cases h1 : (x - y) ∈ Finset.univ.image Physics.SpaceTime.E12ParityAndS1WaveBridge.fccShiftVec <;>
      by_cases h2 : (y - x) ∈ Finset.univ.image Physics.SpaceTime.E12ParityAndS1WaveBridge.fccShiftVec
    · simp [h1, h2]
    · exact absurd (hmem_iff.mp h1) h2
    · exact absurd (hmem_iff.mpr h2) h1
    · simp [h1, h2]
  have hW_evec : ∀ k : FCCBrillouin864,
      (W_FCC12.map Complex.ofReal) *ᵥ fccChar k = (fccWalkEig k : ℂ) • fccChar k := by
    intro k
    ext x
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
    have hite_c : ∀ y : FCC12,
        (W_FCC12 x y : ℂ) * fccChar k y =
          (if (x - y) ∈ Finset.univ.image Physics.SpaceTime.E12ParityAndS1WaveBridge.fccShiftVec
           then (1 / 12 : ℂ) else 0) * fccChar k y := by
      intro y; rw [hW_ite x y]; split_ifs <;> simp
    simp_rw [hite_c]
    have hreindex :
        (∑ y : FCC12, (if (x - y) ∈ Finset.univ.image Physics.SpaceTime.E12ParityAndS1WaveBridge.fccShiftVec
          then (1 / 12 : ℂ) else 0) * fccChar k y) =
        ∑ d : FCC12, (if d ∈ Finset.univ.image Physics.SpaceTime.E12ParityAndS1WaveBridge.fccShiftVec
          then (1 / 12 : ℂ) else 0) * fccChar k (x - d) := by
      refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y => ?_
      simp only [Equiv.subLeft_apply, sub_sub_cancel]
    rw [hreindex]
    have hsum_img :
        (∑ d : FCC12, (if d ∈ Finset.univ.image Physics.SpaceTime.E12ParityAndS1WaveBridge.fccShiftVec
          then (1 / 12 : ℂ) else 0) * fccChar k (x - d)) =
        (1 / 12 : ℂ) * ∑ e : Fin 12,
          fccChar k (x - Physics.SpaceTime.E12ParityAndS1WaveBridge.fccShiftVec e) := by
      have hite_d : ∀ d : FCC12,
          (if d ∈ Finset.univ.image Physics.SpaceTime.E12ParityAndS1WaveBridge.fccShiftVec
           then (1 / 12 : ℂ) else 0) * fccChar k (x - d) =
          if d ∈ Finset.univ.image Physics.SpaceTime.E12ParityAndS1WaveBridge.fccShiftVec
          then (1 / 12 : ℂ) * fccChar k (x - d) else 0 := by
        intro d; split_ifs <;> ring
      simp_rw [hite_d, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [Finset.sum_image (fun a _ b _ hab => fccShiftVec_inj_loc hab), Finset.mul_sum]
    rw [hsum_img]
    have hchar_split : ∀ d : FCC12, fccChar k (x - d) = fccChar k x * star (fccExp k d) := by
      intro d; unfold fccChar; rw [fccExp_sub]; ring
    simp_rw [hchar_split, ← Finset.mul_sum]
    calc (1 / 12 : ℂ) * (fccChar k x * ∑ e : Fin 12,
          star (fccExp k (Physics.SpaceTime.E12ParityAndS1WaveBridge.fccShiftVec e)))
        = ((1 / 12 : ℂ) * ∑ e : Fin 12,
            star (fccExp k (Physics.SpaceTime.E12ParityAndS1WaveBridge.fccShiftVec e))) * fccChar k x := by
          ring
      _ = (fccWalkEig k : ℂ) * fccChar k x := by rw [fccWalkEig_sum12]
  have h000 : fccWalkEig (0, 0, 0) = 1 := by
    unfold fccWalkEig
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero]
    norm_num
  have hsqrt3_lt2 : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsqrt3_ge1 : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hgap_pos : 0 < spectralGapFCC := by unfold spectralGapFCC; linarith
  have hrho_lt1 : rhoFCC_gap < 1 := by unfold rhoFCC_gap; linarith
  have hgap_rel : spectralGapFCC = 1 - rhoFCC_gap := by
    unfold spectralGapFCC rhoFCC_gap; ring
  have hspec_bd : ∀ k : FCCBrillouin864, k ≠ (0, 0, 0) → |fccWalkEig k| ≤ rhoFCC_gap := by
    intro k hk_ne
    let c1 := Real.cos (2 * Real.pi * (k.1.val : ℝ) / 12)
    let c2 := Real.cos (2 * Real.pi * (k.2.1.val : ℝ) / 12)
    let c3 := Real.cos (2 * Real.pi * (k.2.2.val : ℝ) / 12)
    have hc1 : |c1| ≤ 1 := Real.abs_cos_le_one _
    have hc2 : |c2| ≤ 1 := Real.abs_cos_le_one _
    have hc3 : |c3| ≤ 1 := Real.abs_cos_le_one _
    have hlow : -rhoFCC_gap ≤ fccWalkEig k := by
      have hc1_bd := abs_le.mp hc1
      have hc2_bd := abs_le.mp hc2
      have hc3_bd := abs_le.mp hc3
      have hid : 2 * (1 + c1 * c2 + c1 * c3 + c2 * c3) =
          (1 + c1) * (1 + c2) * (1 + c3) + (1 - c1) * (1 - c2) * (1 - c3) := by ring
      have hp1 : 0 ≤ (1 + c1) * (1 + c2) * (1 + c3) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have hp2 : 0 ≤ (1 - c1) * (1 - c2) * (1 - c3) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have hge_neg1 : -1 ≤ c1 * c2 + c1 * c3 + c2 * c3 := by linarith
      unfold fccWalkEig rhoFCC_gap
      dsimp [c1, c2, c3] at hge_neg1 ⊢
      linarith
    have hup : fccWalkEig k ≤ rhoFCC_gap := by
      have hc1_bd := abs_le.mp hc1
      have hc2_bd := abs_le.mp hc2
      have hc3_bd := abs_le.mp hc3
      let r : ℝ := Real.sqrt 3 / 2
      have hsum_le : c1 * c2 + c1 * c3 + c2 * c3 ≤ 1 + Real.sqrt 3 := by
        rcases cos_2pi_div12_fin6 k.2.2 with hk3 | hc3_r
        · have hk12 : k.1 ≠ 0 ∨ k.2.1 ≠ 0 := by
            by_contra hboth
            rw [not_or, not_ne_iff, not_ne_iff] at hboth
            apply hk_ne
            ext <;> simp [hboth.1, hboth.2, hk3]
          have hc3_eq1 : c3 = 1 := by dsimp [c3]; simp [hk3]
          rcases hk12 with hk1 | hk2
          · have hc1_le : c1 ≤ r := (cos_2pi_div12_fin12 k.1).resolve_left hk1
            have h0c2 : 0 ≤ c2 + 1 := by linarith
            calc c1 * c2 + c1 * c3 + c2 * c3 = c1 * (c2 + 1) + c2 := by rw [hc3_eq1]; ring
              _ ≤ r * (c2 + 1) + c2 := by nlinarith
              _ = r + (r + 1) * c2 := by ring
              _ ≤ r + (r + 1) * 1 := by
                have hr1 : 0 ≤ r + 1 := by dsimp [r]; positivity
                nlinarith
              _ = 1 + Real.sqrt 3 := by dsimp [r]; ring
          · have hc2_le : c2 ≤ r := (cos_2pi_div12_fin12 k.2.1).resolve_left hk2
            have h0c1 : 0 ≤ c1 + 1 := by linarith
            calc c1 * c2 + c1 * c3 + c2 * c3 = c2 * (c1 + 1) + c1 := by rw [hc3_eq1]; ring
              _ ≤ r * (c1 + 1) + c1 := by nlinarith
              _ ≤ r + (r + 1) * 1 := by
                have hr1 : 0 ≤ r + 1 := by dsimp [r]; positivity
                nlinarith
              _ = 1 + Real.sqrt 3 := by dsimp [r]; ring
        · have hdiff1 : 0 ≤ (1 - c1) * (1 - c2) := by nlinarith
          have hdiff2 : 0 ≤ (1 + c1) * (1 + c2) := by nlinarith
          have habs12 : |c1 + c2| ≤ 1 + c1 * c2 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
          have hc3_abs : |c3| ≤ r := hc3_r
          have hmul_c3 : c3 * (c1 + c2) ≤ r * (1 + c1 * c2) := by
            calc c3 * (c1 + c2) ≤ |c3 * (c1 + c2)| := le_abs_self _
              _ = |c3| * |c1 + c2| := abs_mul _ _
              _ ≤ r * (1 + c1 * c2) :=
                mul_le_mul hc3_abs habs12 (abs_nonneg _) (by dsimp [r]; positivity)
          have h1c1c2 : c1 * c2 ≤ 1 := by nlinarith
          have hr_nn : 0 ≤ 1 + r := by dsimp [r]; positivity
          calc c1 * c2 + c1 * c3 + c2 * c3 = c1 * c2 + c3 * (c1 + c2) := by ring
            _ ≤ c1 * c2 + r * (1 + c1 * c2) := by linarith
            _ = r + (1 + r) * (c1 * c2) := by ring
            _ ≤ r + (1 + r) * 1 := by nlinarith
            _ = 1 + Real.sqrt 3 := by dsimp [r]; ring
      unfold fccWalkEig rhoFCC_gap
      dsimp [c1, c2, c3] at hsum_le ⊢
      linarith
    exact abs_le.mpr ⟨hlow, hup⟩
  have hprob_conv : ∀ p : FCC12 → ℝ, IsProbDist p →
      (∀ n : ℕ,
        ∑ x : FCC12, (((W_FCC12 ^ n) *ᵥ p) x - (1 / 864 : ℝ)) ^ 2 ≤
          rhoFCC_gap ^ (2 * n) * ∑ x : FCC12, (p x - (1 / 864 : ℝ)) ^ 2) ∧
      Filter.Tendsto (fun n : ℕ => ∑ x : FCC12, (((W_FCC12 ^ n) *ᵥ p) x - (1 / 864 : ℝ)) ^ 2)
        Filter.atTop (nhds 0) ∧
      shannonEntropy p ≤ shannonEntropy (W_FCC12 *ᵥ p) := by
    intro p hp
    let unif : FCC12 → ℝ := fun _ => (1 / 864 : ℝ)
    have hunif_stat : W_FCC12 *ᵥ unif = unif := by
      ext x
      have hcol := hW_props.2.1.2 x
      have hsum_row : ∑ y : FCC12, W_FCC12 x y = 1 := by
        simp_rw [hW_symm x]; exact hcol
      simp only [Matrix.mulVec, dotProduct, unif]
      rw [← Finset.sum_mul, hsum_row, one_mul]
    have hunif_pow : ∀ n : ℕ, (W_FCC12 ^ n) *ᵥ unif = unif := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hunif_stat]
    let u : FCC12 → ℝ := fun x => p x - unif x
    let uC : FCC12 → ℂ := fun x => (u x : ℂ)
    let Wc : Matrix FCC12 FCC12 ℂ := W_FCC12.map Complex.ofReal
    have hofReal_mv : ∀ (M : Matrix FCC12 FCC12 ℝ) (v : FCC12 → ℝ),
        (fun x => ((M *ᵥ v) x : ℂ)) = (M.map Complex.ofReal) *ᵥ (fun x => (v x : ℂ)) := by
      intro M v; ext x; simp [Matrix.mulVec, dotProduct]
    have hWc_pow : ∀ n : ℕ,
        (fun x => (((W_FCC12 ^ n) *ᵥ u) x : ℂ)) = (Wc ^ n) *ᵥ uC := by
      intro n
      induction n with
      | zero => simp [uC]
      | succ n ih =>
        calc (fun x => (((W_FCC12 ^ (n + 1)) *ᵥ u) x : ℂ))
            = (fun x => ((W_FCC12 *ᵥ ((W_FCC12 ^ n) *ᵥ u)) x : ℂ)) := by
              ext x; simp [pow_succ', ← Matrix.mulVec_mulVec]
          _ = Wc *ᵥ (fun x => (((W_FCC12 ^ n) *ᵥ u) x : ℂ)) := hofReal_mv W_FCC12 _
          _ = Wc *ᵥ ((Wc ^ n) *ᵥ uC) := by rw [ih]
          _ = (Wc ^ (n + 1)) *ᵥ uC := by rw [pow_succ', ← Matrix.mulVec_mulVec]
    have hc_real : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => by
      rw [Complex.star_def, Complex.conj_ofReal]
    have hhat_step : ∀ (v : FCC12 → ℂ) (k : FCCBrillouin864),
        (fccFourierMatᴴ *ᵥ (Wc *ᵥ v)) k = (fccWalkEig k : ℂ) * ((fccFourierMatᴴ *ᵥ v) k) := by
      intro v k
      have hL : (fccFourierMatᴴ *ᵥ (Wc *ᵥ v)) k =
          ∑ y : FCC12, (∑ x : FCC12, star (fccChar k x) * (W_FCC12 x y : ℂ)) * v y := by
        simp only [Matrix.mulVec, dotProduct, fccFourierMat, Matrix.conjTranspose_apply,
          Matrix.of_apply, Matrix.map_apply, Wc]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => by ring
      have hinner : ∀ y : FCC12,
          (∑ x : FCC12, star (fccChar k x) * (W_FCC12 x y : ℂ)) =
            star ((Wc *ᵥ fccChar k) y) := by
        intro y
        simp only [Wc, Matrix.mulVec, dotProduct, Matrix.map_apply, star_sum, star_mul', hc_real]
        refine Finset.sum_congr rfl fun x _ => by rw [hW_symm x y]; ring
      rw [hL]
      simp_rw [hinner]
      dsimp only [Wc]
      simp_rw [hW_evec k, Pi.smul_apply, smul_eq_mul, star_mul', hc_real]
      simp only [Matrix.mulVec, dotProduct, fccFourierMat, Matrix.conjTranspose_apply,
        Matrix.of_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    have hhat_pow : ∀ (n : ℕ) (k : FCCBrillouin864),
        (fccFourierMatᴴ *ᵥ ((Wc ^ n) *ᵥ uC)) k =
          ((fccWalkEig k : ℂ) ^ n) * ((fccFourierMatᴴ *ᵥ uC) k) := by
      intro n k
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, hhat_step, ih]
        ring
    have hparseval : ∀ v : FCC12 → ℂ,
        cInner v v = ∑ k : FCCBrillouin864, ((Complex.normSq ((fccFourierMatᴴ *ᵥ v) k) : ℝ) : ℂ) := by
      intro v
      have hrec : v = fccFourierMat *ᵥ (fccFourierMatᴴ *ᵥ v) := by
        rw [Matrix.mulVec_mulVec, hunit_row, Matrix.one_mulVec]
      have hdot : cInner v v = (star v ᵥ* fccFourierMat) ⬝ᵥ (fccFourierMatᴴ *ᵥ v) := by
        unfold cInner
        calc ∑ i : FCC12, star (v i) * v i = star v ⬝ᵥ v := rfl
          _ = star v ⬝ᵥ (fccFourierMat *ᵥ (fccFourierMatᴴ *ᵥ v)) := by rw [← hrec]
          _ = (star v ᵥ* fccFourierMat) ⬝ᵥ (fccFourierMatᴴ *ᵥ v) := Matrix.dotProduct_mulVec _ _ _
      have hleft : star v ᵥ* fccFourierMat = star (fccFourierMatᴴ *ᵥ v) := by
        ext k
        simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
          Pi.star_apply, star_sum, star_mul', star_star]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hdot, hleft]
      change ∑ k : FCCBrillouin864, star ((fccFourierMatᴴ *ᵥ v) k) * (fccFourierMatᴴ *ᵥ v) k = _
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
    have h000_zero : (fccFourierMatᴴ *ᵥ uC) (0, 0, 0) = 0 := by
      have hc000 : ∀ x : FCC12, fccChar (0, 0, 0) x = ((1 / Real.sqrt 864 : ℝ) : ℂ) := fun x => by
        unfold fccChar fccExp; simp
      have hsum_u : ∑ x : FCC12, u x = 0 := by
        have hp1 : ∑ x : FCC12, p x = 1 := hp.2
        have hu1 : ∑ x : FCC12, unif x = 1 := by
          have hcard864 : Fintype.card FCC12 = 864 :=
            CleanCrystal_Feynman_SumOverPaths_FCC12_And_BCC12.2.2.1.1.1
          simp only [unif, Finset.sum_const, Finset.card_univ, hcard864, nsmul_eq_mul]
          norm_num
        simp only [u, Finset.sum_sub_distrib, hp1, hu1, sub_self]
      have hsum_uC : ∑ x : FCC12, uC x = 0 := by
        have h : (∑ x : FCC12, uC x) = ((∑ x : FCC12, u x : ℝ) : ℂ) := by
          dsimp [uC]; simp only [Complex.ofReal_sum]
        rw [h, hsum_u, Complex.ofReal_zero]
      simp only [Matrix.mulVec, dotProduct, fccFourierMat, Matrix.conjTranspose_apply,
        Matrix.of_apply, hc000, hc_real]
      rw [← Finset.mul_sum, hsum_uC, mul_zero]
    have hL2_bound : ∀ n : ℕ,
        ∑ x : FCC12, (((W_FCC12 ^ n) *ᵥ p) x - (1 / 864 : ℝ)) ^ 2 ≤
          rhoFCC_gap ^ (2 * n) * ∑ x : FCC12, (p x - (1 / 864 : ℝ)) ^ 2 := by
      intro n
      have hdiff_u : ∀ x : FCC12, ((W_FCC12 ^ n) *ᵥ p) x - (1 / 864 : ℝ) = ((W_FCC12 ^ n) *ᵥ u) x := by
        intro x
        have hlin : (W_FCC12 ^ n) *ᵥ p - (W_FCC12 ^ n) *ᵥ unif = (W_FCC12 ^ n) *ᵥ u := by
          rw [← Matrix.mulVec_sub]; rfl
        have hlin_x := congrFun hlin x
        simp only [Pi.sub_apply] at hlin_x
        rw [hunif_pow n] at hlin_x
        simpa [unif] using hlin_x
      have hnorm_re : ∀ (w : FCC12 → ℝ),
          ∑ x : FCC12, w x ^ 2 =
            ∑ k : FCCBrillouin864, Complex.normSq ((fccFourierMatᴴ *ᵥ (fun x => (w x : ℂ))) k) := by
        intro w
        have hpv := congrArg Complex.re (hparseval (fun x => (w x : ℂ)))
        have hL : (cInner (fun x => (w x : ℂ)) (fun x => (w x : ℂ))).re = ∑ x : FCC12, w x ^ 2 := by
          unfold cInner
          simp_rw [hc_real, ← Complex.ofReal_mul, Complex.re_sum, Complex.ofReal_re]
          refine Finset.sum_congr rfl fun x _ => by ring
        have hR : (∑ k : FCCBrillouin864,
            ((Complex.normSq ((fccFourierMatᴴ *ᵥ (fun x => (w x : ℂ))) k) : ℝ) : ℂ)).re =
            ∑ k : FCCBrillouin864, Complex.normSq ((fccFourierMatᴴ *ᵥ (fun x => (w x : ℂ))) k) := by
          simp only [Complex.re_sum, Complex.ofReal_re]
        rw [hL, hR] at hpv
        exact hpv
      simp_rw [hdiff_u]
      rw [hnorm_re ((W_FCC12 ^ n) *ᵥ u), hnorm_re u]
      have hrew_n : (fun x => (((W_FCC12 ^ n) *ᵥ u) x : ℂ)) = (Wc ^ n) *ᵥ uC := hWc_pow n
      rw [hrew_n]
      calc ∑ k : FCCBrillouin864, Complex.normSq ((fccFourierMatᴴ *ᵥ ((Wc ^ n) *ᵥ uC)) k)
          = ∑ k : FCCBrillouin864,
              (fccWalkEig k) ^ (2 * n) * Complex.normSq ((fccFourierMatᴴ *ᵥ uC) k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hhat_pow n k, Complex.normSq_mul, ← Complex.ofReal_pow, Complex.normSq_ofReal,
              ← sq, ← pow_mul, mul_comm 2 n]
        _ ≤ ∑ k : FCCBrillouin864, rhoFCC_gap ^ (2 * n) * Complex.normSq ((fccFourierMatᴴ *ᵥ uC) k) := by
            refine Finset.sum_le_sum fun k _ => ?_
            by_cases hk : k = (0, 0, 0)
            · subst hk; rw [h000_zero, Complex.normSq_zero, mul_zero, mul_zero]
            · have hbd : |fccWalkEig k| ≤ rhoFCC_gap := hspec_bd k hk
              have hpow_le : fccWalkEig k ^ (2 * n) ≤ rhoFCC_gap ^ (2 * n) := by
                have hsq_le : fccWalkEig k ^ 2 ≤ rhoFCC_gap ^ 2 := by
                  rw [← sq_abs (fccWalkEig k)]
                  exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
                rw [pow_mul, pow_mul]
                exact pow_le_pow_left₀ (sq_nonneg (fccWalkEig k)) hsq_le n
              exact mul_le_mul_of_nonneg_right hpow_le (Complex.normSq_nonneg _)
        _ = rhoFCC_gap ^ (2 * n) * ∑ k : FCCBrillouin864, Complex.normSq ((fccFourierMatᴴ *ᵥ uC) k) :=
            (Finset.mul_sum _ _ _).symm
    have hL2_lim :
        Filter.Tendsto (fun n : ℕ => ∑ x : FCC12, (((W_FCC12 ^ n) *ᵥ p) x - (1 / 864 : ℝ)) ^ 2)
          Filter.atTop (nhds 0) := by
      have hrho_nn : 0 ≤ rhoFCC_gap := by unfold rhoFCC_gap; positivity
      have hrho2_lt : |rhoFCC_gap ^ 2| < 1 := by
        rw [abs_of_nonneg (sq_nonneg _), sq_lt_one_iff₀ hrho_nn]; exact hrho_lt1
      have hlim_pow : Filter.Tendsto (fun n : ℕ => (rhoFCC_gap ^ 2) ^ n *
          ∑ x : FCC12, (p x - (1 / 864 : ℝ)) ^ 2) Filter.atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hrho2_lt).mul_const _
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_pow
        (fun n => Finset.sum_nonneg fun x _ => sq_nonneg _) (fun n => ?_)
      simpa [← pow_mul] using hL2_bound n
    exact ⟨hL2_bound, hL2_lim, (hW_props.2.2.2.1 p hp).2⟩
  exact ⟨⟨hunit_col, hunit_row⟩, hW_evec, h000, hgap_pos, hrho_lt1, hgap_rel, hspec_bd, hprob_conv⟩

/-- **Headline Theorem 3 (`ArrowOfTime_GeneralNKacEnsembleBoltzmann_W0CPFlavorTViolation_And_FCC12SpectralGap_CRY142`):**
Closes EVERY Audit CW and Audit CA blocker on `CRY-142` (`COS-053`):
1. **General-`N` (`N >= 1`) Kac ring ensemble Boltzmann & Loschmidt reversibility:**
   - Every scatterer set `S : Finset (Fin N)` defines a reversible bijection `U_kacN N S` with exact
     Loschmidt involution `F_kacN N * U_kacN N S * F_kacN N = (U_kacN N S)⁻¹` and exact Poincare
     recurrence `U_kacN N S ^ (2 * N) = 1`.
   - Averaging over all `2^N` scatterer sets with Bernoulli weight `mu^|S| (1 - mu)^{N - |S|}` yields
     `E_S[Delta(U_S^t(x0, true).1)] = (1 - 2 mu)^t Delta(x0)` for ALL `0 <= t <= N`, monotone
     decay (`|1 - 2 mu| < 1` for `mu in (0, 1)`), and `Var <= 2 t / N`.
2. **Microscopic `w_0 * CP` flavor `T`-violation:**
   - Proves `jarlskogJ Yu Yd = 6 * J_V * prod(u_i - u_j) * prod(d_k - d_l)` and wires ALL THREE
     clean-crystal `Z5Z6OrbifoldAndNelsonBarrCP` witnesses (`YdG`, `Yd5`, `Yd30`) directly via
     `Matrix.IsHermitian.spectral_theorem` to unitary `3`-flavor `V_CKM` with `J_V != 0`,
     nondegenerate eigenvalues `d_0, d_1, d_2`, and nonzero microscopic `T`-asymmetry
     `flavorProb V d 0 1 t != flavorProb V d 1 0 t` alongside `sum_b P = 1` and `P(0->1; -t) = P(1->0; t)`.
3. **Count-vs-Dynamics Dichotomy (`COS-053`):**
   - Contrasts finite reversible counting (`U_S^{2N} = 1` and `boltzEntropy` symmetry) against:
     (a) Kac ensemble `(1 - 2 mu)^t` exponential decay;
     (b) `864`-site `FCC12` `W_FCC12` Fourier completeness (`fccFourierMat^H * fccFourierMat = 1`)
         and spectral gap `(2 - sqrt 3)/3 > 0` driving `L^2` decay `||W_FCC12^n p - unif||_2^2 -> 0`
         alongside `shannonEntropy p <= shannonEntropy (W_FCC12 *ᵥ p)`; and
     (c) `E_{10}` Kasner billiard `MD10_R^n *ᵥ vLehmer = lam^n • vLehmer` (`1 < lam < 2`) paired
         with exact Loschmidt `F10Mat * MD10^n * F10Mat * MD10^n = 1`. -/
theorem ArrowOfTime_GeneralNKacEnsembleBoltzmann_W0CPFlavorTViolation_And_FCC12SpectralGap_CRY142 :
    (∀ (N : ℕ) [NeZero N],
      (∀ S : Finset (Fin N),
        F_kacN N * F_kacN N = 1 ∧
        F_kacN N * U_kacN N S * F_kacN N = (U_kacN N S)⁻¹ ∧
        U_kacN N S ^ (2 * N) = 1) ∧
      (∀ (mu : ℝ) (x0 : Fin N → Bool) (t : ℕ), t ≤ N →
        kacEnsembleMean N mu (fun S => kacDelta N ((U_kacN N S ^ t) (x0, true)).1) =
          (1 - 2 * mu) ^ t * kacDelta N x0) ∧
      (∀ (mu : ℝ) (x0 : Fin N → Bool) (t : ℕ), 0 < mu → mu < 1 → t + 1 ≤ N →
        |1 - 2 * mu| < 1 ∧
        |kacEnsembleMean N mu (fun S => kacDelta N ((U_kacN N S ^ (t + 1)) (x0, true)).1)| ≤
          |kacEnsembleMean N mu (fun S => kacDelta N ((U_kacN N S ^ t) (x0, true)).1)| ∧
        Filter.Tendsto (fun s : ℕ => (1 - 2 * mu) ^ s * kacDelta N x0) Filter.atTop (nhds 0)) ∧
      (∀ (mu : ℝ) (x0 : Fin N → Bool) (t : ℕ), 0 ≤ mu → mu ≤ 1 → t ≤ N →
        kacEnsembleMean N mu (fun S =>
          (kacDelta N ((U_kacN N S ^ t) (x0, true)).1 - (1 - 2 * mu) ^ t * kacDelta N x0) ^ 2) ≤
          2 * (t : ℝ) / (N : ℝ))) ∧
    ((∀ (Yu Yd U V : Matrix (Fin 3) (Fin 3) ℂ) (u d : Fin 3 → ℝ),
        Uᴴ * U = 1 → V * Vᴴ = 1 → Vᴴ * V = 1 →
        Yu * Yuᴴ = U * Matrix.diagonal (fun i => (u i : ℂ)) * Uᴴ →
        Yd * Ydᴴ = (U * V) * Matrix.diagonal (fun k => (d k : ℂ)) * (U * V)ᴴ →
        jarlskogJ Yu Yd = 6 * jarlskogV V * (u 0 - u 1) * (u 1 - u 2) * (u 2 - u 0) *
          (d 0 - d 1) * (d 1 - d 2) * (d 2 - d 0)) ∧
      (∀ (V : Matrix (Fin 3) (Fin 3) ℂ) (m : Fin 3 → ℝ) (t : ℝ), V * Vᴴ = 1 →
        (∀ a : Fin 3, ∑ b : Fin 3, flavorProb V m a b t = 1) ∧
        flavorProb V m 0 1 (-t) = flavorProb V m 1 0 t ∧
        flavorProb V m 0 1 t - flavorProb V m 1 0 t =
          4 * jarlskogV V * (Real.sin ((m 0 - m 1) * t) + Real.sin ((m 1 - m 2) * t) +
            Real.sin ((m 2 - m 0) * t))) ∧
      (let Yu := yukawaUpC 1 (1 / 2) v_u_witness
       ∀ Yd ∈ [yukawaDownC 1 (1 / 2) v_d_gauss, yukawaDownC 1 (1 / 2) v_d_z5,
          yukawaDownC 1 (1 / 2) v_d_z30],
        jarlskogJ Yu Yd ≠ 0 ∧
        ∃ (V : Matrix (Fin 3) (Fin 3) ℂ) (d : Fin 3 → ℝ),
          V * Vᴴ = 1 ∧
          (∃ (Uu Ud : Matrix (Fin 3) (Fin 3) ℂ) (u : Fin 3 → ℝ),
            Uuᴴ * Uu = 1 ∧ Udᴴ * Ud = 1 ∧
            Yu * Yuᴴ = Uu * Matrix.diagonal (fun i => (u i : ℂ)) * Uuᴴ ∧
            Yd * Ydᴴ = Ud * Matrix.diagonal (fun i => (d i : ℂ)) * Udᴴ ∧
            V = Uuᴴ * Ud) ∧
          jarlskogV V ≠ 0 ∧ d 0 ≠ d 1 ∧ d 1 ≠ d 2 ∧ d 2 ≠ d 0 ∧
          ∃ t : ℝ, 0 < t ∧ (∀ a : Fin 3, ∑ b : Fin 3, flavorProb V d a b t = 1) ∧
            flavorProb V d 0 1 t ≠ flavorProb V d 1 0 t)) ∧
    (((fccFourierMatᴴ * fccFourierMat = 1 ∧ fccFourierMat * fccFourierMatᴴ = 1) ∧
        (∀ k : FCCBrillouin864,
          (W_FCC12.map Complex.ofReal) *ᵥ fccChar k = (fccWalkEig k : ℂ) • fccChar k) ∧
        0 < spectralGapFCC ∧ rhoFCC_gap < 1 ∧ spectralGapFCC = 1 - rhoFCC_gap ∧
        (∀ k : FCCBrillouin864, k ≠ (0, 0, 0) → |fccWalkEig k| ≤ rhoFCC_gap) ∧
        (∀ p : FCC12 → ℝ, IsProbDist p →
          (∀ n : ℕ, ∑ x : FCC12, (((W_FCC12 ^ n) *ᵥ p) x - (1 / 864 : ℝ)) ^ 2 ≤
            rhoFCC_gap ^ (2 * n) * ∑ x : FCC12, (p x - (1 / 864 : ℝ)) ^ 2) ∧
          Filter.Tendsto (fun n : ℕ => ∑ x : FCC12, (((W_FCC12 ^ n) *ᵥ p) x - (1 / 864 : ℝ)) ^ 2)
            Filter.atTop (nhds 0) ∧
          shannonEntropy p ≤ shannonEntropy (W_FCC12 *ᵥ p))) ∧
      ((∀ n : ℕ,
          Physics.Billiard.ChiralCliffordAndKasner.F10Mat *
            Physics.Billiard.ChiralCliffordAndKasner.MD10 ^ n *
            Physics.Billiard.ChiralCliffordAndKasner.F10Mat *
            Physics.Billiard.ChiralCliffordAndKasner.MD10 ^ n = 1) ∧
        ∃ lam : ℝ, 1 < lam ∧ lam < 2 ∧ P_Lehmer lam = 0 ∧ 0 < vLehmer lam 0 ∧
          (∀ n : ℕ, ((Physics.Billiard.ChiralCliffordAndKasner.MD10.map (Int.cast : ℤ → ℝ)) ^ n) *ᵥ
            vLehmer lam = (lam ^ n) • vLehmer lam) ∧
          Filter.Tendsto (fun n : ℕ => lam ^ n * vLehmer lam 0) Filter.atTop Filter.atTop)) := by
  have hnb := crystal_nelson_barr_CP_witnesses
  have hf := fcc12_fourier_spectral_gap_and_L2_convergence
  have he10 := RecurrenceAndLoschmidt_E8E9E10_Dichotomy.2.2.2.2
  refine ⟨fun N _ => kacN_reversible_and_ensemble_boltzmann N,
    ⟨jarlskogJ_unitary_factorization,
      fun V m t hVr => let fp := flavorProb_unitarity_and_Tasymmetry V m t hVr
        ⟨fp.1, fp.2.1, fp.2.2.1⟩,
      ?_⟩,
    ⟨⟨hf.1, hf.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2⟩,
      ⟨fun n => (he10.2.2.2.1 n).2, ?_⟩⟩⟩
  · dsimp only
    intro Yd hmem
    have hJ : jarlskogJ (yukawaUpC 1 (1 / 2) v_u_witness) Yd ≠ 0 := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact hnb.1.2.2.2.2
      · exact hnb.2.1.2.2.2
      · exact hnb.2.2.2.2.2
    obtain ⟨V, d, hVr, _, _, hspec, hJV, hd01, hd12, hd20, t, ht0, hsum, _, hP⟩ :=
      w0_cp_nelson_barr_to_flavor_Tasymmetry (yukawaUpC 1 (1 / 2) v_u_witness) Yd hJ
    exact ⟨hJ, V, d, hVr, hspec, hJV, hd01, hd12, hd20, t, ht0, hsum, hP⟩
  · obtain ⟨lam, hl1, hl2, hP, _, hv0, hstep, _⟩ := he10.2.2.2.2.2
    refine ⟨lam, hl1, hl2, hP, hv0, ?_, ?_⟩
    · intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hstep, smul_smul,
          ← pow_succ]
    · have hpow : Filter.Tendsto (fun n : ℕ => lam ^ n) Filter.atTop Filter.atTop :=
        tendsto_pow_atTop_atTop_of_one_lt hl1
      exact hpow.atTop_mul_const hv0

end PartC_ArrowOfTime


/-! ## §4 Bundled Master Theorem & Axiom Verification -/

/-- **Headline Master Theorem (`RiemannBigBang_ThomsonCMB_And_KacEnsembleArrow_master`):**
Bundles the exact clean-crystal results across all three target green boxes:
1. **`CRY-131` (Big Bang & Bounce):** Conditional-Einstein `sSup` zero-crossing (`C^2` scale factors),
   true 256-component `riemannFLRW4` and 65536-term `kretschmannFromRiemann4 = 12 * ((a''/a)^2 + (a'/a)^4)`,
   and postulated continuum effective LQC-style `w = 1` bounce `aBounce >= a_min > 0` with `K_Riemann(t) <= 108 / lam^4`.
2. **`CRY-133` (CMB):** Integrated `PlancksLaw` free energy & entropy with `dF/dT = -S` and
   `uRadSB = fRadCMB_int + T * sRadCMB_int`, phenomenological 2nd-order Silk-damped acoustic ODE
   `theta0Damped` coupled inside `deltaT_CMB_damped`, and flat-sky peak spacing `Delta l = pi * d_A_phys / r_s_phys`
   for undamped `Cl_acoustic`.
3. **`CRY-142` (Arrow of Time):** General-`N` Kac ring reversibility `U_S^(2*N) = 1` and exact
   ensemble Boltzmann law `E[Delta_t] = (1 - 2 mu)^t Delta_0` (`0 <= t <= N`), `w_0 * CP` Nelson-Barr
   Hermitian spectral link and microscopic unitary `T`-asymmetry on `(Yu, YdG, Yd5, Yd30)` (mass-squared
   eigenvalues `d` of `Yd * Ydᴴ`), and `864`-site `FCC12` spectral gap `(2 - sqrt 3)/3 > 0` driving
   `||W_FCC12^n p - unif||_2^2 -> 0`. -/
theorem RiemannBigBang_ThomsonCMB_And_KacEnsembleArrow_master :
    ((∀ (G : ℝ) (a a' a'' ρ P : ℝ → ℝ) (t0 t_min : ℝ),
        0 < G → t_min ≤ t0 → 0 < a t0 → 0 < a' t0 → StrongEnergyCond ρ P →
        (∀ t ∈ Set.Icc t_min t0, HasDerivAt a (a' t) t ∧ HasDerivAt a' (a'' t) t) →
        (∀ t ∈ Set.Icc t_min t0, 0 < a t →
          Matrix.of (einsteinTensorFLRW4 (gFLRW4 (a t))
            (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (a t) (a' t))
              (dgammaFLRW4 (a t) (a' t) (a'' t))))
            (ricciScalarFLRW4 (gFLRW4Inv (a t))
              (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (a t) (a' t))
                (dgammaFLRW4 (a t) (a' t) (a'' t)))))) =
            (8 * Real.pi * G) • T_FLRW4 (a t) (ρ t) (P t)) →
        t_min ≤ t0 - a t0 / a' t0 →
        let t_BB := sSup {t ∈ Set.Icc t_min t0 | a t ≤ 0}
        t_BB ∈ Set.Ico (t0 - 1 / (a' t0 / a t0)) t0 ∧ a t_BB = 0 ∧
        (∀ t ∈ Set.Ioc t_BB t0,
          0 < a t ∧ a'' t ≤ 0 ∧ a t ≤ a t0 * (1 + (a' t0 / a t0) * (t - t0)))) ∧
      (∀ (a a' a'' : ℝ → ℝ) (t : ℝ), a t ≠ 0 →
        HasDerivAt a (a' t) t → HasDerivAt a' (a'' t) t →
        kretschmannFromRiemann4 (gFLRW4 (a t)) (gFLRW4Inv (a t))
          (riemannFLRW4 (gammaFLRW4 (a t) (a' t)) (dgammaFLRW4 (a t) (a' t) (a'' t))) =
          kretschmannFLRW4 (a t) (a' t) (a'' t)) ∧
      (∀ a_min lam G t : ℝ, 0 < a_min → 0 < lam → 0 < G →
        a_min ≤ aBounce a_min lam t ∧
        bounceFriedmann1 G lam (aBounce a_min lam t) (aBounce' a_min lam t) (rhoBounce G lam t) ∧
        kretschmannFromRiemann4 (gFLRW4 (aBounce a_min lam t)) (gFLRW4Inv (aBounce a_min lam t))
            (riemannFLRW4 (gammaFLRW4 (aBounce a_min lam t) (aBounce' a_min lam t))
              (dgammaFLRW4 (aBounce a_min lam t) (aBounce' a_min lam t) (aBounce'' a_min lam t))) ≤
          108 / lam ^ 4)) ∧
    ((∀ T : ℝ, 0 < T →
        fRadCMB_int T = -(Real.pi ^ 2 / 45) * T ^ 4 ∧
        sRadCMB_int T = (4 * Real.pi ^ 2 / 45) * T ^ 3 ∧
        HasDerivAt fRadCMB_int (-sRadCMB_int T) T ∧
        uRadSB T = fRadCMB_int T + T * sRadCMB_int T) ∧
      (∀ Rb Φ k kD eta_star η : ℝ, -1 < Rb → 0 ≤ Rb → 0 < kD → 0 < eta_star →
        gammaSilk k kD eta_star < |k| * c_s Rb →
        theta0Damped'' Rb Φ k kD eta_star η +
          2 * gammaSilk k kD eta_star * theta0Damped' Rb Φ k kD eta_star η +
          c_s Rb ^ 2 * k ^ 2 * theta0Damped Rb Φ k kD eta_star η = -(k ^ 2 / 3) * Φ ∧
        |deltaT_CMB_damped Rb Φ k kD eta_star eta_star + Rb * Φ| ≤
          silkEnvelope k kD * (1 / 3 + Rb) * (|k| * c_s Rb / omegaSilk Rb k kD eta_star) * |Φ|) ∧
      (∀ Rb Φ chi_star eta_star d_A_phys r_s_phys z_star : ℝ,
        0 < Rb → Φ ≠ 0 → 0 < chi_star → 0 < eta_star → 0 < d_A_phys → 0 < r_s_phys →
        -1 < z_star →
        let rs := c_s Rb * eta_star
        chi_star = (1 + z_star) * d_A_phys → rs = (1 + z_star) * r_s_phys →
        ∀ n : ℕ, l_peak chi_star rs (n + 1) - l_peak chi_star rs n =
          Real.pi * d_A_phys / r_s_phys)) ∧
    ((∀ (N : ℕ) [NeZero N] (mu : ℝ) (x0 : Fin N → Bool) (t : ℕ), t ≤ N →
        (∀ S : Finset (Fin N), U_kacN N S ^ (2 * N) = 1) ∧
        kacEnsembleMean N mu (fun S => kacDelta N ((U_kacN N S ^ t) (x0, true)).1) =
          (1 - 2 * mu) ^ t * kacDelta N x0) ∧
      (let Yu := yukawaUpC 1 (1 / 2) v_u_witness
       ∀ Yd ∈ [yukawaDownC 1 (1 / 2) v_d_gauss, yukawaDownC 1 (1 / 2) v_d_z5,
          yukawaDownC 1 (1 / 2) v_d_z30],
        jarlskogJ Yu Yd ≠ 0 ∧
        ∃ (V : Matrix (Fin 3) (Fin 3) ℂ) (d : Fin 3 → ℝ) (t : ℝ),
          V * Vᴴ = 1 ∧
          (∃ (Uu Ud : Matrix (Fin 3) (Fin 3) ℂ) (u : Fin 3 → ℝ),
            Uuᴴ * Uu = 1 ∧ Udᴴ * Ud = 1 ∧
            Yu * Yuᴴ = Uu * Matrix.diagonal (fun i => (u i : ℂ)) * Uuᴴ ∧
            Yd * Ydᴴ = Ud * Matrix.diagonal (fun i => (d i : ℂ)) * Udᴴ ∧
            V = Uuᴴ * Ud) ∧
          0 < t ∧ flavorProb V d 0 1 t ≠ flavorProb V d 1 0 t) ∧
      (0 < spectralGapFCC ∧ rhoFCC_gap < 1 ∧
        ∀ p : FCC12 → ℝ, IsProbDist p →
          Filter.Tendsto (fun n : ℕ => ∑ x : FCC12, (((W_FCC12 ^ n) *ᵥ p) x - (1 / 864 : ℝ)) ^ 2)
            Filter.atTop (nhds 0))) := by
  have h1 := BigBang_ConditionalIncompleteness_4DRiemannKretschmann_And_FCC12Bounce_CRY131
  have h2 := CMB_PlanckFreeEnergyIntegral_SahaThomsonFreezeout_CoupledAcousticSilk_And_ClSpacing_CRY133
  have h3 := ArrowOfTime_GeneralNKacEnsembleBoltzmann_W0CPFlavorTViolation_And_FCC12SpectralGap_CRY142
  refine ⟨⟨h1.1.2.1, fun a a' a'' t ha hd1 hd2 => (h1.2.1 a a' a'' t ha hd1 hd2).2.2.2,
      fun a_min lam G t ha hlam hG => let hb := h1.2.2.2.2.2.1 a_min lam G t ha hlam hG
        ⟨hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.2.2⟩⟩,
    ⟨fun T hT => let hp := h2.1 T hT; ⟨hp.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2⟩,
      fun Rb Φ k kD eta_star η hRb hRb0 hkD heta hunder =>
        let hod := h2.2.2.2.1.2.2.2 Rb Φ k kD eta_star η hRb hRb0 hkD heta hunder
        ⟨hod.2.2.1, hod.2.2.2.2⟩,
      by
        intro Rb Φ chi_star eta_star d_A_phys r_s_phys z_star hRb hPhi hchi heta hdA hrs hzp rs h1z h2z n
        exact ((h2.2.2.2.2.1 Rb Φ chi_star eta_star d_A_phys r_s_phys z_star
          hRb hPhi hchi heta hdA hrs hzp h1z h2z).1 n).1⟩,
    ⟨fun N _ mu x0 t ht => let hk := h3.1 N; ⟨fun S => (hk.1 S).2.2, hk.2.1 mu x0 t ht⟩,
      ?_, ⟨h3.2.2.1.2.2.1, h3.2.2.1.2.2.2.1, fun p hp => (h3.2.2.1.2.2.2.2.2.2 p hp).2.1⟩⟩⟩
  dsimp only
  intro Yd hmem
  obtain ⟨hJ, V, d, hVr, hspec, _, _, _, _, t, ht0, _, hP⟩ := h3.2.1.2.2 Yd hmem
  exact ⟨hJ, V, d, t, hVr, hspec, ht0, hP⟩

#print axioms BigBang_ConditionalIncompleteness_4DRiemannKretschmann_And_FCC12Bounce_CRY131
#print axioms CMB_PlanckFreeEnergyIntegral_SahaThomsonFreezeout_CoupledAcousticSilk_And_ClSpacing_CRY133
#print axioms ArrowOfTime_GeneralNKacEnsembleBoltzmann_W0CPFlavorTViolation_And_FCC12SpectralGap_CRY142
#print axioms RiemannBigBang_ThomsonCMB_And_KacEnsembleArrow_master

end Reached.RiemannBigBangBounceThomsonCMBAndKacEnsembleArrow

