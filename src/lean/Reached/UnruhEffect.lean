import Mathlib
import Physics.SpaceTime.BellAndSpeedLimit
import Physics.SpaceTime.PauliAndOscillator
import Reached.ThermodynamicsAndBoltzmann
import Physics.SpaceTime.WebBoostAndDwell
import Reached.SpecialRelativity
import Reached.PlancksLaw

/-!
# The Unruh Effect (`CRY-113` / `WAL-042`): Rindler Boost Kinematics, KMS Periodicity, `SU(1,1)` Bogoliubov Squeezing, and `E_{12}` Detector Thermalization

**Records:** CRY-113, CRY-445
**Shows:**
- **`RindlerWorldline_BoostIsometry_KMSPeriodicity_And_UnruhTemperature` (`CRY-113` kinematics & KMS):**
- Uniformly accelerated Rindler worldline `rindlerPos a tau` (`a > 0`) as an exact `SO^+(1, 3)` `boostX` orbit and `E_{10}` `B_lc` light-cone boost orbit (`to Minkowski`), with exponential Doppler redshift `omega * exp (-a * tau)`.
- Exact derivatives via `HasDerivAt`: hyperbola `minkQuad (rindlerPos a tau) = 1 / a^2`, unit timelike 4-velocity `minkQuad (rindlerVel a tau) = -1`, constant proper acceleration `minkQuad (rindlerAcc a tau) = a^2`, and orthogonality `minkDot (rindlerVel a tau) (rindlerAcc a tau) = 0`.
- Exact boost-stationary chordal interval `-(4 / a^2) sinh^2 (a (tau2 - tau1) / 2)`, strict timelike separation for `tau1 != tau2`, and right Rindler wedge confinement `|t| < x` with future/past null horizon asymptotes `x - t = exp(-a tau) / a` and `x + t = exp(a tau) / a`.
- Exact imaginary-time KMS periodicity of the complexified Wightman denominator `wightmanDenom a (z + (2 * pi / a : R) * I) = wightmanDenom a z` (and `wightmanW`), with minimal positive imaginary period `betaUnruh a = 2 * pi / a` and Unruh temperature `tempUnruh a = a / (2 * pi)` strictly linear in `a`.
**Does not show:**
- Continuum Minkowski Wightman distributions and the Bogoliubov overlap integral fixing `tanh r = exp(-pi * omega / a)` are bridged from continuum QFT kinematics rather than derived from a discrete `FCC12`/`DwellFlip_8D` quantum field walk; `WAL-042`'s horizon turn remains open.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/UnruhEffect] is a top-down target specification (continuum GR/QFT/thermo template or put-in FCC12/DwellFlip lattice model), NOT a bottom-up derivation from the bottom-up.
**Rests on:** none (mathematics only)
-/

namespace Reached.UnruhEffect

open Matrix BigOperators Filter Topology
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.SpaceTime.BellAndSpeedLimit
open Physics.SpaceTime.PauliAndOscillator
open Reached.ThermodynamicsAndBoltzmann
open Physics.SpaceTime.WebBoostAndDwell
open Reached.Photon
open Reached.PlancksLaw
open Reached.SpecialRelativity

/-! ## §0 Minkowski Inner Product & Finite-Index Helpers -/

/-- Minkowski inner product `u ·_η v = -u_0 v_0 + u_1 v_1 + u_2 v_2 + u_3 v_3` on `Fin 4 → ℝ`. -/
def minkDot (u v : Fin 4 → ℝ) : ℝ :=
  u ⬝ᵥ (eta4 *ᵥ v)

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma minkDot_eq (u v : Fin 4 → ℝ) :
    minkDot u v = -u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  simp only [minkDot, dotProduct, Matrix.mulVec, eta4, Matrix.diagonal_apply, Fin.sum_univ_four]
  simp

private lemma minkQuad_eq_unruh (v : Fin 4 → ℝ) :
    minkQuad v = -(v 0 ^ 2) + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  simpa [minkDot, minkQuad, sq] using minkDot_eq v v

/-! ## §1 Rindler Worldline, `SO^+(1,3)` / `E_{10}` Boost Orbit, KMS Periodicity, and Unruh Temperature (`CRY-113`) -/

/-- Uniformly accelerated Rindler worldline with proper acceleration `a` (`c = 1`):
`x(τ) = ((1/a) sinh(a τ), (1/a) cosh(a τ), 0, 0)`. -/
noncomputable def rindlerPos (a τ : ℝ) : Fin 4 → ℝ :=
  ![(1 / a) * Real.sinh (a * τ), (1 / a) * Real.cosh (a * τ), 0, 0]

/-- Rindler 4-velocity `u(τ) = dx/dτ = (cosh(a τ), sinh(a τ), 0, 0)`. -/
noncomputable def rindlerVel (a τ : ℝ) : Fin 4 → ℝ :=
  ![Real.cosh (a * τ), Real.sinh (a * τ), 0, 0]

/-- Rindler 4-acceleration `α(τ) = du/dτ = (a sinh(a τ), a cosh(a τ), 0, 0)`. -/
noncomputable def rindlerAcc (a τ : ℝ) : Fin 4 → ℝ :=
  ![a * Real.sinh (a * τ), a * Real.cosh (a * τ), 0, 0]

/-- Complexified Rindler geodesic-interval denominator `-(4 / a^2) sinh^2(a z / 2)`. -/
noncomputable def wightmanDenom (a : ℝ) (z : ℂ) : ℂ :=
  -(4 / (a : ℂ) ^ 2) * Complex.sinh ((a : ℂ) * z / 2) ^ 2

/-- Complexified scalar Wightman two-point kernel `1 / wightmanDenom a z`. -/
noncomputable def wightmanW (a : ℝ) (z : ℂ) : ℂ :=
  1 / wightmanDenom a z

/-- Unruh KMS inverse temperature `β_U = 2 π / a` (`ħ = c = k_B = 1`). -/
noncomputable def betaUnruh (a : ℝ) : ℝ :=
  2 * Real.pi / a

/-- Unruh temperature `T_U = a / (2 π)` (`ħ = c = k_B = 1`). -/
noncomputable def tempUnruh (a : ℝ) : ℝ :=
  a / (2 * Real.pi)

private lemma rindler_chordal_eq (a τ₁ τ₂ : ℝ) :
    minkQuad (rindlerPos a τ₂ - rindlerPos a τ₁) =
      -(4 / a ^ 2) * Real.sinh (a * (τ₂ - τ₁) / 2) ^ 2 := by
  set u : ℝ := a * (τ₂ - τ₁) / 2
  set v : ℝ := a * (τ₂ + τ₁) / 2
  have hcv := Real.cosh_sq_sub_sinh_sq v
  rw [minkQuad_eq_unruh]
  simp only [Pi.sub_apply, rindlerPos, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, sub_self]
  rw [show a * τ₂ = v + u by dsimp only [u, v]; ring,
      show a * τ₁ = v - u by dsimp only [u, v]; ring,
      Real.sinh_add, Real.sinh_sub, Real.cosh_add, Real.cosh_sub]
  linear_combination -(4 / a ^ 2 * Real.sinh u ^ 2) * hcv

/-- **Theorem 1 (`RindlerWorldline_BoostIsometry_KMSPeriodicity_And_UnruhTemperature`, `CRY-113`):**
1. **Exact `SO^+(1,3)` & `E_{10}` Boost Orbit:** `rindlerPos a τ` is the `boostX (a * τ)` orbit of
   `![0, 1/a, 0, 0]`, advances by `boostX (a * Δτ)`, matches `Part1`'s `E_{10}` light-cone boost
   `B_lc (a * τ)` under `toMinkowski`, and gives exponential Doppler redshift `ω * exp (-a * τ)`.
2. **Hyperbola & Proper Kinematical Invariants:** Via `HasDerivAt`, `rindlerPos` has 4-velocity
   `rindlerVel` (`u^2 = -1`) and 4-acceleration `rindlerAcc` (`α^2 = a^2`, `u ·_η α = 0`), with
   hyperbola `minkQuad (rindlerPos a τ) = 1 / a^2`.
3. **Chordal Interval & Rindler Horizon:** `minkQuad (rindlerPos a τ₂ - rindlerPos a τ₁) = -(4/a^2) sinh^2(a(τ₂-τ₁)/2)`
   is boost-stationary, strictly timelike for `τ₁ ≠ τ₂`, and strictly confined inside the right
   Rindler wedge `|t| < x` with null-horizon asymptotes `x - t → 0` (`τ → +∞`) and `x + t → 0` (`τ → -∞`).
4. **Complex KMS Periodicity & Unruh Temperature:** `wightmanDenom a` and `wightmanW a` match the
   real-time Minkowski interval and are exactly periodic in imaginary proper time with minimal
   positive period `β_U = 2 π / a` and Unruh temperature `T_U = a / (2 π)` strictly linear in `a`. -/
theorem RindlerWorldline_BoostIsometry_KMSPeriodicity_And_UnruhTemperature :
    ∀ a : ℝ, 0 < a →
      (∀ τ Δτ : ℝ,
        IsSOPlus13 (boostX (a * τ)) ∧
        rindlerPos a τ = boostX (a * τ) *ᵥ ![0, 1 / a, 0, 0] ∧
        rindlerPos a (τ + Δτ) = boostX (a * Δτ) *ᵥ rindlerPos a τ ∧
        toMinkowski (B_lc (a * τ) (1 / (a * Real.sqrt 2), -1 / (a * Real.sqrt 2))) =
          (rindlerPos a τ 0, rindlerPos a τ 1) ∧
        boostX (a * τ) *ᵥ
          ![(toMinkowski (1 / (a * Real.sqrt 2), -1 / (a * Real.sqrt 2))).1,
            (toMinkowski (1 / (a * Real.sqrt 2), -1 / (a * Real.sqrt 2))).2, 0, 0] =
          rindlerPos a τ ∧
        (∀ ω : ℝ, 0 < ω →
          -minkDot (rindlerVel a τ) ![ω, ω, 0, 0] = ω * Real.exp (-a * τ) ∧
          (boostX (-(a * τ)) *ᵥ ![ω, ω, 0, 0]) 0 = Real.exp (-(a * τ)) * ω)) ∧
      (∀ τ : ℝ,
        HasDerivAt (rindlerPos a) (rindlerVel a τ) τ ∧
        HasDerivAt (rindlerVel a) (rindlerAcc a τ) τ ∧
        minkQuad (rindlerPos a τ) = 1 / a ^ 2 ∧
        minkQuad (rindlerVel a τ) = -1 ∧
        minkQuad (rindlerAcc a τ) = a ^ 2 ∧
        minkDot (rindlerVel a τ) (rindlerAcc a τ) = 0) ∧
      ((∀ τ₁ τ₂ : ℝ,
          minkQuad (rindlerPos a τ₂ - rindlerPos a τ₁) =
            -(4 / a ^ 2) * Real.sinh (a * (τ₂ - τ₁) / 2) ^ 2) ∧
        (∀ τ₁ τ₂ Δ : ℝ,
          minkQuad (rindlerPos a (τ₂ + Δ) - rindlerPos a (τ₁ + Δ)) =
            minkQuad (rindlerPos a τ₂ - rindlerPos a τ₁)) ∧
        (∀ τ₁ τ₂ : ℝ, τ₁ ≠ τ₂ → minkQuad (rindlerPos a τ₂ - rindlerPos a τ₁) < 0) ∧
        (∀ τ : ℝ, |rindlerPos a τ 0| < rindlerPos a τ 1 ∧
          rindlerPos a τ 1 - rindlerPos a τ 0 = Real.exp (-a * τ) / a ∧
          rindlerPos a τ 1 + rindlerPos a τ 0 = Real.exp (a * τ) / a) ∧
        Tendsto (fun τ => rindlerPos a τ 1 - rindlerPos a τ 0) atTop (𝓝 0) ∧
        Tendsto (fun τ => rindlerPos a τ 1 + rindlerPos a τ 0) atBot (𝓝 0)) ∧
      ((∀ τ₁ τ₂ : ℝ,
          wightmanDenom a ((τ₂ - τ₁ : ℝ) : ℂ) =
            (minkQuad (rindlerPos a τ₂ - rindlerPos a τ₁) : ℂ)) ∧
        (∀ z : ℂ,
          wightmanDenom a (z + ((2 * Real.pi / a : ℝ) : ℂ) * Complex.I) = wightmanDenom a z ∧
          wightmanW a (z + ((2 * Real.pi / a : ℝ) : ℂ) * Complex.I) = wightmanW a z) ∧
        (∀ β : ℝ, 0 < β → β < betaUnruh a →
          wightmanDenom a ((β : ℂ) * Complex.I) ≠ wightmanDenom a 0) ∧
        (0 < betaUnruh a ∧ 0 < tempUnruh a ∧ betaUnruh a * tempUnruh a = 1 ∧
          tempUnruh a = a / (2 * Real.pi) ∧ ∀ c : ℝ, tempUnruh (c * a) = c * tempUnruh a)) := by
  intro a ha
  have hSR := Lorentz31D_SO13_Group_SharedLightCone_And_VelocityAddition
  have hfrom : ∀ s : ℝ, rindlerPos a s = boostX (a * s) *ᵥ ![0, 1 / a, 0, 0] := by
    intro s; ext i; fin_cases i <;>
      simp [rindlerPos, boostX, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring
  have hwedge : ∀ τ : ℝ, |rindlerPos a τ 0| < rindlerPos a τ 1 ∧
      rindlerPos a τ 1 - rindlerPos a τ 0 = Real.exp (-a * τ) / a ∧
      rindlerPos a τ 1 + rindlerPos a τ 0 = Real.exp (a * τ) / a := by
    intro τ
    have hx_pos : 0 < rindlerPos a τ 1 := by
      change 0 < (1 / a) * Real.cosh (a * τ)
      exact mul_pos (one_div_pos.mpr ha) (Real.cosh_pos _)
    have hcs := Real.cosh_sq_sub_sinh_sq (a * τ)
    have hq : -(rindlerPos a τ 0 ^ 2) + rindlerPos a τ 1 ^ 2 = 1 / a ^ 2 := by
      change -(((1 / a) * Real.sinh (a * τ)) ^ 2) + ((1 / a) * Real.cosh (a * τ)) ^ 2 = 1 / a ^ 2
      linear_combination (1 / a ^ 2) * hcs
    have hsq_lt : |rindlerPos a τ 0| ^ 2 < rindlerPos a τ 1 ^ 2 := by
      rw [sq_abs]
      have ha2 : 0 < 1 / a ^ 2 := by positivity
      linarith
    have hlt : |rindlerPos a τ 0| < rindlerPos a τ 1 := by
      nlinarith [abs_nonneg (rindlerPos a τ 0), hx_pos]
    have hm : rindlerPos a τ 1 - rindlerPos a τ 0 = Real.exp (-a * τ) / a := by
      change (1 / a) * Real.cosh (a * τ) - (1 / a) * Real.sinh (a * τ) = Real.exp (-a * τ) / a
      have hex := Real.cosh_sub_sinh (a * τ)
      rw [show -(a * τ) = -a * τ by ring] at hex
      rw [← mul_sub, hex]; ring
    have hp : rindlerPos a τ 1 + rindlerPos a τ 0 = Real.exp (a * τ) / a := by
      change (1 / a) * Real.cosh (a * τ) + (1 / a) * Real.sinh (a * τ) = Real.exp (a * τ) / a
      have hex := Real.cosh_add_sinh (a * τ)
      rw [← mul_add, hex]; ring
    exact ⟨hlt, hm, hp⟩
  refine ⟨fun τ Δτ => ?_, fun τ => ?_, ⟨rindler_chordal_eq a, ?_, ?_, hwedge, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_⟩⟩
  · have hso : IsSOPlus13 (boostX (a * τ)) := (hSR.2.1.2.1 (a * τ) 0).1
    have hstep : rindlerPos a (τ + Δτ) = boostX (a * Δτ) *ᵥ rindlerPos a τ := by
      rw [hfrom τ, hfrom (τ + Δτ), Matrix.mulVec_mulVec,
        (hSR.2.1.2.2.1 (a * Δτ) (a * τ) 0 0).1, show a * Δτ + a * τ = a * (τ + Δτ) by ring]
    let p0 : ℝ × ℝ := (1 / (a * Real.sqrt 2), -1 / (a * Real.sqrt 2))
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hp0_eq : ![(toMinkowski p0).1, (toMinkowski p0).2, 0, 0] = ![0, 1 / a, 0, 0] := by
      have h0 : (toMinkowski p0).1 = 0 := by dsimp only [p0, toMinkowski]; ring
      have h1 : (toMinkowski p0).2 = 1 / a := by
        calc (toMinkowski p0).2
            = 2 / (a * Real.sqrt 2 ^ 2) := by dsimp only [p0, toMinkowski]; ring
          _ = 2 / (a * 2) := by rw [hsq2]
          _ = 1 / a := (div_eq_div_iff (mul_ne_zero ha.ne' two_ne_zero) ha.ne').mpr (by ring)
      rw [h0, h1]
    have hbx_lc := hSR.1.2.2.2.2.2.2 (a * τ) 0 0 p0
    have hbx_r : boostX (a * τ) *ᵥ ![(toMinkowski p0).1, (toMinkowski p0).2, 0, 0] =
        rindlerPos a τ := by rw [hp0_eq, ← hfrom τ]
    have hlc : toMinkowski (B_lc (a * τ) p0) = (rindlerPos a τ 0, rindlerPos a τ 1) := by
      have heq := hbx_lc.symm.trans hbx_r
      exact Prod.ext (congrFun heq 0) (congrFun heq 1)
    have hdop : ∀ ω : ℝ, 0 < ω →
        -minkDot (rindlerVel a τ) ![ω, ω, 0, 0] = ω * Real.exp (-a * τ) ∧
        (boostX (-(a * τ)) *ᵥ ![ω, ω, 0, 0]) 0 = Real.exp (-(a * τ)) * ω := by
      intro ω _
      refine ⟨?_, ?_⟩
      · rw [minkDot_eq]
        simp only [rindlerVel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        have hex := Real.cosh_sub_sinh (a * τ)
        rw [show -(a * τ) = -a * τ by ring] at hex
        linear_combination ω * hex
      · simp [boostX, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Real.cosh_eq, Real.sinh_eq]
        ring
    exact ⟨hso, hfrom τ, hstep, hlc, hbx_r, hdop⟩
  · have hid : HasDerivAt (fun s : ℝ => s) 1 τ := hasDerivAt_id τ
    have hlin : HasDerivAt (fun s : ℝ => a * s) a τ := by simpa using hid.const_mul a
    have hsinh : HasDerivAt (fun s => (1 / a) * Real.sinh (a * s)) (Real.cosh (a * τ)) τ := by
      convert (hlin.sinh.const_mul (1 / a)) using 1; field_simp [ha.ne']
    have hcosh : HasDerivAt (fun s => (1 / a) * Real.cosh (a * s)) (Real.sinh (a * τ)) τ := by
      convert (hlin.cosh.const_mul (1 / a)) using 1; field_simp [ha.ne']
    have hv0 : HasDerivAt (fun s => Real.cosh (a * s)) (a * Real.sinh (a * τ)) τ := by
      convert hlin.cosh using 1; ring
    have hv1 : HasDerivAt (fun s => Real.sinh (a * s)) (a * Real.cosh (a * τ)) τ := by
      convert hlin.sinh using 1; ring
    have hpos_i : ∀ i : Fin 4, HasDerivAt (fun s => rindlerPos a s i) (rindlerVel a τ i) τ := by
      intro i; fin_cases i
      · simpa [rindlerPos, rindlerVel] using hsinh
      · simpa [rindlerPos, rindlerVel] using hcosh
      · simpa [rindlerPos, rindlerVel] using hasDerivAt_const τ (0 : ℝ)
      · simpa [rindlerPos, rindlerVel] using hasDerivAt_const τ (0 : ℝ)
    have hvel_i : ∀ i : Fin 4, HasDerivAt (fun s => rindlerVel a s i) (rindlerAcc a τ i) τ := by
      intro i; fin_cases i
      · simpa [rindlerVel, rindlerAcc] using hv0
      · simpa [rindlerVel, rindlerAcc] using hv1
      · simpa [rindlerVel, rindlerAcc] using hasDerivAt_const τ (0 : ℝ)
      · simpa [rindlerVel, rindlerAcc] using hasDerivAt_const τ (0 : ℝ)
    have hcs := Real.cosh_sq_sub_sinh_sq (a * τ)
    refine ⟨hasDerivAt_pi.mpr hpos_i, hasDerivAt_pi.mpr hvel_i, ?_, ?_, ?_, ?_⟩
    · rw [minkQuad_eq_unruh]
      simp only [rindlerPos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      linear_combination (1 / a ^ 2) * hcs
    · rw [minkQuad_eq_unruh]
      simp only [rindlerVel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      linear_combination -hcs
    · rw [minkQuad_eq_unruh]
      simp only [rindlerAcc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      linear_combination (a ^ 2) * hcs
    · rw [minkDot_eq]
      simp only [rindlerVel, rindlerAcc, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      ring
  · intro τ₁ τ₂ Δ
    rw [rindler_chordal_eq a (τ₁ + Δ) (τ₂ + Δ), rindler_chordal_eq a τ₁ τ₂,
      show (τ₂ + Δ) - (τ₁ + Δ) = τ₂ - τ₁ by ring]
  · intro τ₁ τ₂ hne
    rw [rindler_chordal_eq a τ₁ τ₂]
    have harg : a * (τ₂ - τ₁) / 2 ≠ 0 :=
      div_ne_zero (mul_ne_zero ha.ne' (sub_ne_zero.mpr (Ne.symm hne))) two_ne_zero
    have hsh2 : 0 < Real.sinh (a * (τ₂ - τ₁) / 2) ^ 2 :=
      sq_pos_iff.mpr (Real.sinh_ne_zero.mpr harg)
    have hc4 : 0 < 4 / a ^ 2 := by positivity
    nlinarith
  · have h1 : Tendsto (fun τ : ℝ => Real.exp (-(a * τ)) / a) atTop (𝓝 0) := by
      have h0 : Tendsto (fun τ : ℝ => Real.exp (-(a * τ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop ha))
      simpa [zero_div] using h0.div_const a
    exact h1.congr fun τ => by rw [(hwedge τ).2.1, show -(a * τ) = -a * τ by ring]
  · have h1 : Tendsto (fun τ : ℝ => Real.exp (a * τ) / a) atBot (𝓝 0) := by
      have h0 : Tendsto (fun τ : ℝ => Real.exp (a * τ)) atBot (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot ha)
      simpa [zero_div] using h0.div_const a
    exact h1.congr fun τ => by rw [(hwedge τ).2.2]
  · intro τ₁ τ₂
    rw [rindler_chordal_eq a τ₁ τ₂]
    unfold wightmanDenom
    rw [show (a : ℂ) * ((τ₂ - τ₁ : ℝ) : ℂ) / 2 = ((a * (τ₂ - τ₁) / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sinh]
    push_cast; ring
  · intro z
    have hD : wightmanDenom a (z + ((2 * Real.pi / a : ℝ) : ℂ) * Complex.I) = wightmanDenom a z := by
      unfold wightmanDenom
      have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      have harg : (a : ℂ) * (z + ((2 * Real.pi / a : ℝ) : ℂ) * Complex.I) / 2 =
          (a : ℂ) * z / 2 + (Real.pi : ℂ) * Complex.I := by
        push_cast; field_simp [haC]
      rw [harg, Complex.sinh_add_pi_mul_I]; ring
    exact ⟨hD, by unfold wightmanW; rw [hD]⟩
  · intro β hβ hlt
    have h0 : wightmanDenom a 0 = 0 := by unfold wightmanDenom; simp [Complex.sinh_zero]
    have hval : wightmanDenom a ((β : ℂ) * Complex.I) =
        ((4 / a ^ 2 * Real.sin (a * β / 2) ^ 2 : ℝ) : ℂ) := by
      unfold wightmanDenom
      rw [show (a : ℂ) * ((β : ℂ) * Complex.I) / 2 = ((a * β / 2 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.sinh_mul_I, ← Complex.ofReal_sin, mul_pow, Complex.I_sq]
      push_cast; ring
    have hab_lt : a * β / 2 < Real.pi := by
      have h1 : a * β < 2 * Real.pi := by
        unfold betaUnruh at hlt
        calc a * β < a * (2 * Real.pi / a) := mul_lt_mul_of_pos_left hlt ha
          _ = 2 * Real.pi := mul_div_cancel₀ _ ha.ne'
      linarith
    have hsin : 0 < Real.sin (a * β / 2) := Real.sin_pos_of_pos_of_lt_pi (by positivity) hab_lt
    have hpos : (4 / a ^ 2 * Real.sin (a * β / 2) ^ 2 : ℝ) ≠ 0 := by positivity
    rw [h0, hval]; exact_mod_cast hpos
  · have hpi := Real.pi_pos
    refine ⟨by unfold betaUnruh; positivity, by unfold tempUnruh; positivity, ?_, rfl, ?_⟩
    · unfold betaUnruh tempUnruh; field_simp [ha.ne', hpi.ne']
    · intro c; unfold tempUnruh; ring


/-! ## §2 `SU(1,1)` Bogoliubov Squeezing, Planck Spectrum, and `E_{12}` Detector Detailed Balance (`CRY-113`) -/

/-- `2 x 2` canonical bosonic / Bogoliubov signature metric `diag(1, -1)`. -/
def eta2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, -1]

/-- Complex `2 x 2` canonical signature metric `diag(1, -1)` for `SU(1, 1)`. -/
def eta2C : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, -1]

/-- `SU(1, 1)` hyperbolic Bogoliubov squeeze matrix `[[cosh r, sinh r], [sinh r, cosh r]]`. -/
noncomputable def B_bogo (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cosh r, Real.sinh r; Real.sinh r, Real.cosh r]

/-- Complexified `SU(1, 1)` Bogoliubov squeeze matrix. -/
noncomputable def B_bogoC (r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (B_bogo r).map Complex.ofReal

/-- Single-mode Bogoliubov-squeezed annihilator `b_r = cosh r · a + sinh r · a†` on `ℕ → ℂ`. -/
noncomputable def bogoOp (r : ℝ) (ψ : ℕ → ℂ) : ℕ → ℂ :=
  (Real.cosh r : ℂ) • aOp ψ + (Real.sinh r : ℂ) • aDagOp ψ

/-- Single-mode Bogoliubov-squeezed creator `b_r† = sinh r · a + cosh r · a†` on `ℕ → ℂ`. -/
noncomputable def bogoDagOp (r : ℝ) (ψ : ℕ → ℂ) : ℕ → ℂ :=
  (Real.sinh r : ℂ) • aOp ψ + (Real.cosh r : ℂ) • aDagOp ψ

/-- Two-mode Rindler-Right Bogoliubov annihilator `b_R = cosh r · a_0 + sinh r · a_1†` on `TTPhotonFock`. -/
noncomputable def bogoRightTT (r : ℝ) (ψ : TTPhotonFock) : TTPhotonFock :=
  (Real.cosh r : ℂ) • aTT 0 ψ + (Real.sinh r : ℂ) • aDagTT 1 ψ

/-- Two-mode Rindler-Right Bogoliubov creator `b_R† = cosh r · a_0† + sinh r · a_1` on `TTPhotonFock`. -/
noncomputable def bogoRightDagTT (r : ℝ) (ψ : TTPhotonFock) : TTPhotonFock :=
  (Real.cosh r : ℂ) • aDagTT 0 ψ + (Real.sinh r : ℂ) • aTT 1 ψ

/-- Two-mode Rindler-Left Bogoliubov annihilator `b_L = cosh r · a_1 + sinh r · a_0†` on `TTPhotonFock`. -/
noncomputable def bogoLeftTT (r : ℝ) (ψ : TTPhotonFock) : TTPhotonFock :=
  (Real.cosh r : ℂ) • aTT 1 ψ + (Real.sinh r : ℂ) • aDagTT 0 ψ

/-- Two-mode Rindler-Left Bogoliubov creator `b_L† = cosh r · a_1† + sinh r · a_0` on `TTPhotonFock`. -/
noncomputable def bogoLeftDagTT (r : ℝ) (ψ : TTPhotonFock) : TTPhotonFock :=
  (Real.cosh r : ℂ) • aDagTT 1 ψ + (Real.sinh r : ℂ) • aTT 0 ψ

/-- Thermal Bogoliubov squeeze parameter `r = artanh(exp(-π ω / a))` (`tanh r = exp(-π ω / a)`). -/
noncomputable def unruhSqueezeParam (a ω : ℝ) : ℝ :=
  Real.artanh (Real.exp (-Real.pi * ω / a))

/-- Two-level `E_{12}` detector energy spectrum `{0, ω}` matching `H_spin_E12 ω` on `Fin 2`. -/
def detectorSpec (ω : ℝ) : Fin 2 → ℝ :=
  ![0, ω]

/-- Stationary detailed-balance predicate for a two-level detector with transition rates
`Γ_up` and `Γ_down`: `IsProbDist p ∧ Γ_up * p 0 = Γ_down * p 1`. -/
def IsDetectorSteadyState (Γ_up Γ_down : ℝ) (p : Fin 2 → ℝ) : Prop :=
  IsProbDist p ∧ Γ_up * p 0 = Γ_down * p 1

private lemma aOp_smul_u (c : ℂ) (ψ : ℕ → ℂ) : aOp (c • ψ) = c • aOp ψ := by
  funext n; simp [aOp]; ring

private lemma aOp_add_u (u v : ℕ → ℂ) : aOp (u + v) = aOp u + aOp v := by
  funext n; simp [aOp]; ring

private lemma aDagOp_smul_u (c : ℂ) (ψ : ℕ → ℂ) : aDagOp (c • ψ) = c • aDagOp ψ := by
  funext n; cases n with
  | zero => simp [aDagOp]
  | succ k => simp [aDagOp]; ring

private lemma aDagOp_add_u (u v : ℕ → ℂ) : aDagOp (u + v) = aDagOp u + aDagOp v := by
  funext n; cases n with
  | zero => simp [aDagOp]
  | succ k => simp [aDagOp]; ring

private lemma aTT_smul_u (p : Fin 2) (c : ℂ) (ψ : TTPhotonFock) : aTT p (c • ψ) = c • aTT p ψ := by
  ext n1 n2; rcases fin2_cases p with rfl | rfl <;> simp [aTT] <;> ring

private lemma aTT_add_u (p : Fin 2) (u v : TTPhotonFock) : aTT p (u + v) = aTT p u + aTT p v := by
  ext n1 n2; rcases fin2_cases p with rfl | rfl <;> simp [aTT] <;> ring

private lemma aDagTT_smul_u (p : Fin 2) (c : ℂ) (ψ : TTPhotonFock) :
    aDagTT p (c • ψ) = c • aDagTT p ψ := by
  ext n1 n2; rcases fin2_cases p with rfl | rfl
  · cases n1 with | zero => simp [aDagTT] | succ k => simp [aDagTT]; ring
  · cases n2 with | zero => simp [aDagTT] | succ k => simp [aDagTT]; ring

private lemma aDagTT_add_u (p : Fin 2) (u v : TTPhotonFock) :
    aDagTT p (u + v) = aDagTT p u + aDagTT p v := by
  ext n1 n2; rcases fin2_cases p with rfl | rfl
  · cases n1 with | zero => simp [aDagTT] | succ k => simp [aDagTT]; ring
  · cases n2 with | zero => simp [aDagTT] | succ k => simp [aDagTT]; ring

private lemma fockInnerN_ket0 (M : ℕ) (hM : 1 ≤ M) (v : ℕ → ℂ) :
    fockInnerN M (fockKet 0) v = v 0 := by
  unfold fockInnerN
  let k0 : Fin M := ⟨0, by omega⟩
  rw [Finset.sum_eq_single k0]
  · simp [k0, fockKet, Pi.single_eq_same]
  · intro k _ hk
    have hne : k.val ≠ 0 := fun h => hk (Fin.ext h)
    simp [fockKet, Pi.single_eq_of_ne hne]
  · intro hm; exact absurd (Finset.mem_univ k0) hm

private lemma fockTTInner_ket00 (M : ℕ) (v : TTPhotonFock) :
    fockTTInner M (ketTT 0 0) v = v 0 0 := by
  unfold fockTTInner
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp [ketTT]
    · intro n2 _ hn2; simp [ketTT, hn2]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ M)) h0
  · intro n1 _ hn1
    refine Finset.sum_eq_zero fun n2 _ => ?_
    simp [ketTT, hn1]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ M)) h0

private lemma unruh_planck_core (a ω : ℝ) (ha : 0 < a) (hω : 0 < ω) :
    0 < unruhSqueezeParam a ω ∧
    Real.tanh (unruhSqueezeParam a ω) = Real.exp (-Real.pi * ω / a) ∧
    Real.sinh (unruhSqueezeParam a ω) ^ 2 = nBose (betaUnruh a) ω ∧
    Real.sinh (unruhSqueezeParam a ω) ^ 2 = 1 / (Real.exp (2 * Real.pi * ω / a) - 1) ∧
    Real.cosh (unruhSqueezeParam a ω) ^ 2 = Z_bose (betaUnruh a) ω ∧
    ω * Real.sinh (unruhSqueezeParam a ω) ^ 2 = meanModeE (betaUnruh a) ω ∧
    ∀ n : ℕ, Real.tanh (unruhSqueezeParam a ω) ^ (2 * n) /
      Real.cosh (unruhSqueezeParam a ω) ^ 2 =
        Real.exp (-betaUnruh a * ω * (n : ℝ)) / Z_bose (betaUnruh a) ω := by
  set x : ℝ := Real.exp (-Real.pi * ω / a)
  have hx_pos : 0 < x := Real.exp_pos _
  have hx_lt1 : x < 1 := Real.exp_lt_one_iff.mpr (by
    have : 0 < Real.pi * ω / a := by positivity
    have heq : -Real.pi * ω / a = -(Real.pi * ω / a) := by ring
    linarith)
  have hx_Ioo : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hx_lt1⟩
  have hr_pos : 0 < unruhSqueezeParam a ω := Real.artanh_pos ⟨hx_pos, hx_lt1⟩
  have htanh : Real.tanh (unruhSqueezeParam a ω) = x := Real.tanh_artanh hx_Ioo
  have hsh : Real.sinh (unruhSqueezeParam a ω) = x / Real.sqrt (1 - x ^ 2) := Real.sinh_artanh hx_Ioo
  have hch : Real.cosh (unruhSqueezeParam a ω) = 1 / Real.sqrt (1 - x ^ 2) := Real.cosh_artanh hx_Ioo
  have h1x2 : 0 < 1 - x ^ 2 := by nlinarith
  have hx2 : x ^ 2 = Real.exp (-2 * Real.pi * ω / a) := by
    dsimp only [x]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hsh2_exp : Real.sinh (unruhSqueezeParam a ω) ^ 2 = 1 / (Real.exp (2 * Real.pi * ω / a) - 1) := by
    rw [hsh, div_pow, Real.sq_sqrt h1x2.le, hx2]
    have hneg : Real.exp (-2 * Real.pi * ω / a) = (Real.exp (2 * Real.pi * ω / a))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have he : Real.exp (2 * Real.pi * ω / a) ≠ 0 := (Real.exp_pos _).ne'
    have hgt1 : 1 < Real.exp (2 * Real.pi * ω / a) := Real.one_lt_exp_iff.mpr (by positivity)
    have hm1 : Real.exp (2 * Real.pi * ω / a) - 1 ≠ 0 := by linarith
    have hm2 : 1 - (Real.exp (2 * Real.pi * ω / a))⁻¹ ≠ 0 := by rw [← hneg, hx2.symm]; exact h1x2.ne'
    rw [hneg]; field_simp [he, hm1, hm2]
  have hβ : 0 < betaUnruh a := by unfold betaUnruh; positivity
  have hBE := BoseEinstein_SingleMode_And_TwoPol_Partition (betaUnruh a) ω hβ hω
  have harg : betaUnruh a * ω = 2 * Real.pi * ω / a := by unfold betaUnruh; ring
  have hnB : Real.sinh (unruhSqueezeParam a ω) ^ 2 = nBose (betaUnruh a) ω := by
    rw [hBE.2.2.2.1, harg, hsh2_exp]
  have hZ : Real.cosh (unruhSqueezeParam a ω) ^ 2 = Z_bose (betaUnruh a) ω := by
    unfold Z_bose
    rw [hBE.1.tsum_eq, hch, div_pow, one_pow, Real.sq_sqrt h1x2.le, hx2,
      show -betaUnruh a * ω = -2 * Real.pi * ω / a by unfold betaUnruh; ring]
  have hgeom : ∀ n : ℕ, Real.tanh (unruhSqueezeParam a ω) ^ (2 * n) /
      Real.cosh (unruhSqueezeParam a ω) ^ 2 =
        Real.exp (-betaUnruh a * ω * (n : ℝ)) / Z_bose (betaUnruh a) ω := by
    intro n
    rw [hZ, pow_mul, htanh, hx2, ← Real.exp_nat_mul,
      show (n : ℝ) * (-2 * Real.pi * ω / a) = -betaUnruh a * ω * (n : ℝ) by
        unfold betaUnruh; ring]
  exact ⟨hr_pos, htanh, hnB, hsh2_exp, hZ, by rw [hnB]; rfl, hgeom⟩

private lemma e12_detector_core (a ω : ℝ) (ha : 0 < a) (hω : 0 < ω) :
    (H_spin_E12 ω *ᵥ ![1, 0] = ((detectorSpec ω 0 : ℝ) : ℂ) • ![1, 0] ∧
     H_spin_E12 ω *ᵥ ![0, 1] = ((detectorSpec ω 1 : ℝ) : ℂ) • ![0, 1]) ∧
    IsProbDist (gibbsDist (detectorSpec ω) (betaUnruh a)) ∧
    gibbsDist (detectorSpec ω) (betaUnruh a) 0 = 1 / (1 + Real.exp (-betaUnruh a * ω)) ∧
    gibbsDist (detectorSpec ω) (betaUnruh a) 1 =
      Real.exp (-betaUnruh a * ω) / (1 + Real.exp (-betaUnruh a * ω)) ∧
    gibbsDist (detectorSpec ω) (betaUnruh a) 1 / gibbsDist (detectorSpec ω) (betaUnruh a) 0 =
      Real.exp (-2 * Real.pi * ω / a) ∧
    meanEnergy (gibbsDist (detectorSpec ω) (betaUnruh a)) (detectorSpec ω) =
      ω / (Real.exp (2 * Real.pi * ω / a) + 1) ∧
    (∀ Γ_up Γ_down : ℝ, 0 < Γ_down → Γ_up / Γ_down = Real.exp (-betaUnruh a * ω) →
      ∀ p : Fin 2 → ℝ, IsDetectorSteadyState Γ_up Γ_down p ↔
        p = gibbsDist (detectorSpec ω) (betaUnruh a)) ∧
    (∀ p : Fin 2 → ℝ, IsProbDist p →
      -(1 / betaUnruh a) * Real.log (Z_part (detectorSpec ω) (betaUnruh a)) ≤
        meanEnergy p (detectorSpec ω) - tempUnruh a * shannonEntropy p ∧
      (meanEnergy p (detectorSpec ω) - tempUnruh a * shannonEntropy p =
        -(1 / betaUnruh a) * Real.log (Z_part (detectorSpec ω) (betaUnruh a)) ↔
          p = gibbsDist (detectorSpec ω) (betaUnruh a))) := by
  have hML := CleanCrystal_MargolusLevitin_Bound_And_E12Spin_Saturation.2.2.1 ω hω
  have hTh := CleanCrystal_BoltzmannDistribution_MaxEntropy_And_LawsOfThermodynamics
  have hSpinTh := (hTh.1.2.2 ω 0 0 (betaUnruh a)).1
  have hZ : Z_part (detectorSpec ω) (betaUnruh a) = 1 + Real.exp (-betaUnruh a * ω) := hSpinTh.1
  have hZ_pos : 0 < 1 + Real.exp (-betaUnruh a * ω) := by positivity
  have hg0 : gibbsDist (detectorSpec ω) (betaUnruh a) 0 = 1 / (1 + Real.exp (-betaUnruh a * ω)) := by
    unfold gibbsDist; rw [hZ]; simp [detectorSpec]
  have hg1 : gibbsDist (detectorSpec ω) (betaUnruh a) 1 =
      Real.exp (-betaUnruh a * ω) / (1 + Real.exp (-betaUnruh a * ω)) := by
    unfold gibbsDist; rw [hZ]; simp [detectorSpec]
  have hgProb : IsProbDist (gibbsDist (detectorSpec ω) (betaUnruh a)) := by
    refine ⟨fun i => ?_, ?_⟩
    · rcases fin2_cases i with rfl | rfl <;> [rw [hg0]; rw [hg1]] <;> positivity
    · rw [Fin.sum_univ_two, hg0, hg1, ← add_div, div_self hZ_pos.ne']
  have hrat : gibbsDist (detectorSpec ω) (betaUnruh a) 1 /
      gibbsDist (detectorSpec ω) (betaUnruh a) 0 = Real.exp (-2 * Real.pi * ω / a) := by
    rw [hg1, hg0, div_div_div_cancel_right₀ hZ_pos.ne', div_one]
    rw [show -betaUnruh a * ω = -2 * Real.pi * ω / a by unfold betaUnruh; ring]
  have hmE : meanEnergy (gibbsDist (detectorSpec ω) (betaUnruh a)) (detectorSpec ω) =
      ω / (Real.exp (2 * Real.pi * ω / a) + 1) := by
    have h2 : meanEnergy (gibbsDist (detectorSpec ω) (betaUnruh a)) (detectorSpec ω) =
        ω / (Real.exp (betaUnruh a * ω) + 1) := hSpinTh.2
    rw [h2, show betaUnruh a * ω = 2 * Real.pi * ω / a by unfold betaUnruh; ring]
  have hsteady : ∀ Γ_up Γ_down : ℝ, 0 < Γ_down →
      Γ_up / Γ_down = Real.exp (-betaUnruh a * ω) →
      ∀ p : Fin 2 → ℝ, IsDetectorSteadyState Γ_up Γ_down p ↔
        p = gibbsDist (detectorSpec ω) (betaUnruh a) := by
    intro Γ_up Γ_down hGd hbal p
    have hGu : Γ_up = Γ_down * Real.exp (-betaUnruh a * ω) := by
      rw [(div_eq_iff hGd.ne').mp hbal, mul_comm]
    constructor
    · rintro ⟨hpP, hdb⟩
      rw [hGu, mul_assoc] at hdb
      have hp1 : Real.exp (-betaUnruh a * ω) * p 0 = p 1 := mul_left_cancel₀ hGd.ne' hdb
      have hsum : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hpP.2
      have hp0_mul : (1 + Real.exp (-betaUnruh a * ω)) * p 0 = 1 := by linarith
      have hp0 : p 0 = 1 / (1 + Real.exp (-betaUnruh a * ω)) :=
        (eq_div_iff hZ_pos.ne').mpr (by rw [mul_comm]; exact hp0_mul)
      have hp1_eq : p 1 = Real.exp (-betaUnruh a * ω) / (1 + Real.exp (-betaUnruh a * ω)) := by
        rw [← hp1, hp0]; ring
      ext i; rcases fin2_cases i with rfl | rfl <;> [rw [hp0, hg0]; rw [hp1_eq, hg1]]
    · rintro rfl; refine ⟨hgProb, ?_⟩; rw [hGu, hg0, hg1]; ring
  have hfe : ∀ p : Fin 2 → ℝ, IsProbDist p →
      -(1 / betaUnruh a) * Real.log (Z_part (detectorSpec ω) (betaUnruh a)) ≤
        meanEnergy p (detectorSpec ω) - tempUnruh a * shannonEntropy p ∧
      (meanEnergy p (detectorSpec ω) - tempUnruh a * shannonEntropy p =
        -(1 / betaUnruh a) * Real.log (Z_part (detectorSpec ω) (betaUnruh a)) ↔
          p = gibbsDist (detectorSpec ω) (betaUnruh a)) := by
    intro p hp
    have hβ : 0 < betaUnruh a := by unfold betaUnruh; positivity
    have hinv : 1 / betaUnruh a = tempUnruh a := by unfold betaUnruh tempUnruh; rw [one_div_div]
    have hf := (hTh.1.2.1 p (detectorSpec ω) (betaUnruh a) hp).2 hβ
    rw [hinv] at hf ⊢
    exact hf
  exact ⟨⟨by simp [detectorSpec, hML.2.1], by simp [detectorSpec, hML.2.2.1]⟩,
    hgProb, hg0, hg1, hrat, hmE, hsteady, hfe⟩

/-- **Theorem 2 (`Unruh_SU11BogoliubovSqueeze_PlanckSpectrum_And_E12DetectorDetailedBalance`, `CRY-113`):**
1. **`SU(1,1)` Canonical Squeezing & Bosonic Commutators:** `B_bogo r` has `det = 1`, group composition,
   and preserves `eta2 = diag(1, -1)` (and `B_bogoC r` preserves `eta2C`). The induced Bogoliubov
   transforms preserve `[b, b†] = I` on both single-mode `ℕ → ℂ` (`aOp, aDagOp`) and two-mode
   `TTPhotonFock` (`aTT, aDagTT`), yielding Minkowski vacuum squeeze occupation `sinh^2 r`.
2. **Exact Planck Spectrum (`PlancksLaw.nBose`):** For `tanh r = exp(-π ω / a)` (`r > 0`),
   `sinh^2 r = nBose (2 π / a) ω = 1 / (exp(2 π ω / a) - 1)`, `cosh^2 r = Z_bose (2 π / a) ω`,
   and the geometric Fock weights match `exp(-n β_U ω) / Z_bose`.
3. **`E_{12}` Spin-`1/2` Unruh-DeWitt Detector Thermalization (`H_spin_E12` & `Part5.gibbsDist`):**
   Coupling `H_spin_E12 ω` (spectrum `{0, ω}`) to KMS rates `Γ_up / Γ_down = exp(-β_U ω)` uniquely
   selects `gibbsDist ![0, ω] (2 π / a)` as the unique steady state and Helmholtz free-energy minimizer,
   with excitation ratio `exp(-2 π ω / a)` vanishing as `a → 0⁺` and approaching `1` (`p₀, p₁ → 1/2`)
   as `a → +∞`. -/
theorem Unruh_SU11BogoliubovSqueeze_PlanckSpectrum_And_E12DetectorDetailedBalance :
    (∀ r r₁ r₂ : ℝ,
      (B_bogo r).det = 1 ∧
      B_bogo 0 = 1 ∧
      B_bogo r₁ * B_bogo r₂ = B_bogo (r₁ + r₂) ∧
      B_bogo r * eta2 * (B_bogo r)ᵀ = eta2 ∧
      (B_bogo r)ᵀ * eta2 * B_bogo r = eta2 ∧
      (B_bogoC r)ᴴ * eta2C * B_bogoC r = eta2C ∧
      (B_bogoC r).det = 1) ∧
    (∀ r : ℝ,
      (∀ (ψ : ℕ → ℂ) (n : ℕ),
        (B_bogoC r *ᵥ ![aOp ψ n, aDagOp ψ n]) 0 = bogoOp r ψ n ∧
        (B_bogoC r *ᵥ ![aOp ψ n, aDagOp ψ n]) 1 = bogoDagOp r ψ n) ∧
      (∀ ψ : ℕ → ℂ, bogoOp r (bogoDagOp r ψ) - bogoDagOp r (bogoOp r ψ) = ψ) ∧
      (∀ M : ℕ, 1 ≤ M →
        fockInnerN M (fockKet 0) (bogoDagOp r (bogoOp r (fockKet 0))) =
          ((Real.sinh r ^ 2 : ℝ) : ℂ)) ∧
      (∀ ψ : TTPhotonFock,
        bogoRightTT r (bogoRightDagTT r ψ) - bogoRightDagTT r (bogoRightTT r ψ) = ψ ∧
        bogoLeftTT r (bogoLeftDagTT r ψ) - bogoLeftDagTT r (bogoLeftTT r ψ) = ψ ∧
        bogoRightTT r (bogoLeftTT r ψ) - bogoLeftTT r (bogoRightTT r ψ) = 0 ∧
        bogoRightTT r (bogoLeftDagTT r ψ) - bogoLeftDagTT r (bogoRightTT r ψ) = 0) ∧
      (∀ M : ℕ,
        fockTTInner M (ketTT 0 0) (bogoRightDagTT r (bogoRightTT r (ketTT 0 0))) =
          ((Real.sinh r ^ 2 : ℝ) : ℂ))) ∧
    (∀ a ω : ℝ, 0 < a → 0 < ω →
      0 < unruhSqueezeParam a ω ∧
      Real.tanh (unruhSqueezeParam a ω) = Real.exp (-Real.pi * ω / a) ∧
      Real.sinh (unruhSqueezeParam a ω) ^ 2 = nBose (betaUnruh a) ω ∧
      Real.sinh (unruhSqueezeParam a ω) ^ 2 = 1 / (Real.exp (2 * Real.pi * ω / a) - 1) ∧
      Real.cosh (unruhSqueezeParam a ω) ^ 2 = Z_bose (betaUnruh a) ω ∧
      ω * Real.sinh (unruhSqueezeParam a ω) ^ 2 = meanModeE (betaUnruh a) ω ∧
      (∀ n : ℕ, Real.tanh (unruhSqueezeParam a ω) ^ (2 * n) /
        Real.cosh (unruhSqueezeParam a ω) ^ 2 =
          Real.exp (-betaUnruh a * ω * (n : ℝ)) / Z_bose (betaUnruh a) ω)) ∧
    (∀ a ω : ℝ, 0 < a → 0 < ω →
      (H_spin_E12 ω *ᵥ ![1, 0] = ((detectorSpec ω 0 : ℝ) : ℂ) • ![1, 0] ∧
       H_spin_E12 ω *ᵥ ![0, 1] = ((detectorSpec ω 1 : ℝ) : ℂ) • ![0, 1]) ∧
      IsProbDist (gibbsDist (detectorSpec ω) (betaUnruh a)) ∧
      gibbsDist (detectorSpec ω) (betaUnruh a) 0 = 1 / (1 + Real.exp (-betaUnruh a * ω)) ∧
      gibbsDist (detectorSpec ω) (betaUnruh a) 1 =
        Real.exp (-betaUnruh a * ω) / (1 + Real.exp (-betaUnruh a * ω)) ∧
      gibbsDist (detectorSpec ω) (betaUnruh a) 1 / gibbsDist (detectorSpec ω) (betaUnruh a) 0 =
        Real.exp (-2 * Real.pi * ω / a) ∧
      meanEnergy (gibbsDist (detectorSpec ω) (betaUnruh a)) (detectorSpec ω) =
        ω / (Real.exp (2 * Real.pi * ω / a) + 1) ∧
      (∀ Γ_up Γ_down : ℝ, 0 < Γ_down → Γ_up / Γ_down = Real.exp (-betaUnruh a * ω) →
        ∀ p : Fin 2 → ℝ, IsDetectorSteadyState Γ_up Γ_down p ↔
          p = gibbsDist (detectorSpec ω) (betaUnruh a)) ∧
      (∀ p : Fin 2 → ℝ, IsProbDist p →
        -(1 / betaUnruh a) * Real.log (Z_part (detectorSpec ω) (betaUnruh a)) ≤
          meanEnergy p (detectorSpec ω) - tempUnruh a * shannonEntropy p ∧
        (meanEnergy p (detectorSpec ω) - tempUnruh a * shannonEntropy p =
          -(1 / betaUnruh a) * Real.log (Z_part (detectorSpec ω) (betaUnruh a)) ↔
            p = gibbsDist (detectorSpec ω) (betaUnruh a)))) ∧
    (∀ ω : ℝ, 0 < ω →
      Tendsto (fun a : ℝ => Real.exp (-2 * Real.pi * ω / a)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun a : ℝ => gibbsDist (detectorSpec ω) (betaUnruh a) 1) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun a : ℝ => gibbsDist (detectorSpec ω) (betaUnruh a) 0) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun a : ℝ => nBose (betaUnruh a) ω) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun a : ℝ => Real.exp (-2 * Real.pi * ω / a)) atTop (𝓝 1) ∧
      Tendsto (fun a : ℝ => gibbsDist (detectorSpec ω) (betaUnruh a) 1) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun a : ℝ => gibbsDist (detectorSpec ω) (betaUnruh a) 0) atTop (𝓝 (1 / 2))) := by
  refine ⟨fun r r₁ r₂ => ?_, fun r => ?_, unruh_planck_core, e12_detector_core, fun ω hω => ?_⟩
  · have hcs := Real.cosh_sq_sub_sinh_sq r
    have hcsC : (Real.cosh r : ℂ) ^ 2 - (Real.sinh r : ℂ) ^ 2 = 1 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub, hcs, Complex.ofReal_one]
    have heta2_R : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2),
        (M * eta2 * Mᵀ) i j = M i 0 * M j 0 - M i 1 * M j 1 := by
      intro M i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, eta2, Matrix.diagonal_apply, Fin.sum_univ_two]
      simp; ring
    have heta2_L : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2),
        (Mᵀ * eta2 * M) i j = M 0 i * M 0 j - M 1 i * M 1 j := by
      intro M i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, eta2, Matrix.diagonal_apply, Fin.sum_univ_two]
      simp; ring
    have hsymL : B_bogo r * eta2 * (B_bogo r)ᵀ = eta2 := by
      ext i j; rw [heta2_R]; fin_cases i <;> fin_cases j <;>
        simp [B_bogo, eta2] <;> first | linear_combination hcs | linear_combination -hcs | ring
    have hsymR : (B_bogo r)ᵀ * eta2 * B_bogo r = eta2 := by
      ext i j; rw [heta2_L]; fin_cases i <;> fin_cases j <;>
        simp [B_bogo, eta2] <;> first | linear_combination hcs | linear_combination -hcs | ring
    have hBdag : (B_bogoC r)ᴴ = (B_bogo r)ᵀ.map Complex.ofReal := by
      ext i j; simp [B_bogoC]
    have hetaC : eta2C = eta2.map Complex.ofReal := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [eta2, eta2C]
    have hmap_mul : ∀ A B : Matrix (Fin 2) (Fin 2) ℝ,
        (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
      intro A B; ext i j; simp [Matrix.mul_apply]
    refine ⟨by unfold B_bogo; rw [Matrix.det_fin_two_of, ← sq, ← sq]; exact hcs,
      by ext i j; fin_cases i <;> fin_cases j <;> simp [B_bogo],
      by ext i j; fin_cases i <;> fin_cases j <;>
          simp [B_bogo, Matrix.mul_apply, Fin.sum_univ_two, Real.cosh_add, Real.sinh_add] <;> ring,
      hsymL, hsymR,
      by rw [hBdag, hetaC, B_bogoC, ← hmap_mul, ← hmap_mul, hsymR],
      by rw [Matrix.det_fin_two]
         simp only [B_bogoC, B_bogo, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
           Matrix.cons_val_one]
         linear_combination hcsC⟩
  · have hcsh : (Real.cosh r : ℂ) ^ 2 - (Real.sinh r : ℂ) ^ 2 = 1 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
        Real.cosh_sq_sub_sinh_sq, Complex.ofReal_one]
    refine ⟨fun ψ n => ?_, fun ψ => ?_, fun M hM => ?_, fun ψ => ?_, fun M => ?_⟩
    · refine ⟨by simp [B_bogoC, B_bogo, bogoOp, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
        by simp [B_bogoC, B_bogo, bogoDagOp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
    · have hccr := (CleanCrystal_HarmonicOscillator_BosonicFockLadder_And_Cl10FermionicOscillator.1 1 ψ).2.2.1
      simp only [bogoOp, bogoDagOp, aOp_add_u, aDagOp_add_u, aOp_smul_u, aDagOp_smul_u,
        smul_add, smul_smul]
      funext n
      have hpt := congrFun hccr n
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hpt ⊢
      linear_combination ((Real.cosh r : ℂ) ^ 2 - (Real.sinh r : ℂ) ^ 2) * hpt + ψ n * hcsh
    · rw [fockInnerN_ket0 M hM]
      have hHO := CleanCrystal_HarmonicOscillator_BosonicFockLadder_And_Cl10FermionicOscillator.2.1 1
      have ha0 : aOp (fockKet 0) = 0 := hHO.1
      have had0 : aDagOp (fockKet 0) = fockKet 1 := by simpa using hHO.2.2.1 0
      have ha1 : aOp (fockKet 1) = fockKet 0 := by simpa using hHO.2.1 0
      have had1 : aDagOp (fockKet 1) = ((Real.sqrt 2 : ℝ) : ℂ) • fockKet 2 := by
        simpa using hHO.2.2.1 1
      rw [show bogoOp r (fockKet 0) = (Real.sinh r : ℂ) • fockKet 1 by simp [bogoOp, ha0, had0]]
      simp only [bogoDagOp, aOp_smul_u, aDagOp_smul_u, ha1, had1]
      simp [fockKet]; push_cast; ring
    · have hccr := FCC12_TTPhoton_Fock_Quantization.2.2.1
      have h00 := hccr 0 0 ψ; have h11 := hccr 1 1 ψ
      have h01 := hccr 0 1 ψ
      simp only [↓reduceIte, (by decide : (0 : Fin 2) ≠ 1)] at h00 h11 h01
      have ha_comm : aTT 0 (aTT 1 ψ) = aTT 1 (aTT 0 ψ) := by ext n1 n2; simp [aTT]; ring
      have hd_comm : aDagTT 1 (aDagTT 0 ψ) = aDagTT 0 (aDagTT 1 ψ) := by
        ext n1 n2; cases n1 <;> cases n2 <;> simp [aDagTT] <;> ring
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [bogoRightTT, bogoRightDagTT, aTT_add_u, aDagTT_add_u, aTT_smul_u,
          aDagTT_smul_u, smul_add, smul_smul, ha_comm, hd_comm]
        ext n1 n2
        have p00 := congrFun (congrFun h00 n1) n2; have p11 := congrFun (congrFun h11 n1) n2
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at p00 p11 ⊢
        linear_combination (Real.cosh r : ℂ) ^ 2 * p00 - (Real.sinh r : ℂ) ^ 2 * p11 + ψ n1 n2 * hcsh
      · simp only [bogoLeftTT, bogoLeftDagTT, aTT_add_u, aDagTT_add_u, aTT_smul_u,
          aDagTT_smul_u, smul_add, smul_smul, ha_comm, hd_comm]
        ext n1 n2
        have p00 := congrFun (congrFun h00 n1) n2; have p11 := congrFun (congrFun h11 n1) n2
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at p00 p11 ⊢
        linear_combination (Real.cosh r : ℂ) ^ 2 * p11 - (Real.sinh r : ℂ) ^ 2 * p00 + ψ n1 n2 * hcsh
      · simp only [bogoRightTT, bogoLeftTT, aTT_add_u, aDagTT_add_u, aTT_smul_u,
          aDagTT_smul_u, smul_add, smul_smul, ha_comm, hd_comm]
        ext n1 n2
        have p00 := congrFun (congrFun h00 n1) n2; have p11 := congrFun (congrFun h11 n1) n2
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at p00 p11 ⊢
        linear_combination ((Real.cosh r : ℂ) * (Real.sinh r : ℂ)) * (p00 - p11)
      · simp only [bogoRightTT, bogoLeftDagTT, aTT_add_u, aDagTT_add_u, aTT_smul_u,
          aDagTT_smul_u, smul_add, smul_smul]
        ext n1 n2
        have p01 := congrFun (congrFun h01 n1) n2
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at p01 ⊢
        linear_combination ((Real.cosh r : ℂ) ^ 2 - (Real.sinh r : ℂ) ^ 2) * p01
    · rw [fockTTInner_ket00]
      have ha0 : aTT 0 (ketTT 0 0) = 0 := by ext n1 n2; simp [aTT, ketTT]
      have had1 : aDagTT 1 (ketTT 0 0) = ketTT 0 1 := by
        ext n1 n2; cases n2 with
        | zero => simp [aDagTT, ketTT]
        | succ k => by_cases h : n1 = 0 ∧ k = 0 <;> simp [aDagTT, ketTT, h]
      have had0 : aDagTT 0 (ketTT 0 1) = ketTT 1 1 := by
        ext n1 n2; cases n1 with
        | zero => simp [aDagTT, ketTT]
        | succ k => by_cases h : k = 0 ∧ n2 = 1 <;> simp [aDagTT, ketTT, h]
      have ha1 : aTT 1 (ketTT 0 1) = ketTT 0 0 := by
        ext n1 n2; by_cases h : n1 = 0 ∧ n2 = 0 <;> simp [aTT, ketTT, h]
      rw [show bogoRightTT r (ketTT 0 0) = (Real.sinh r : ℂ) • ketTT 0 1 by
        simp [bogoRightTT, ha0, had1]]
      simp [bogoRightDagTT, aDagTT_smul_u, aTT_smul_u, had0, ha1, ketTT]; ring
  · have hc : 0 < 2 * Real.pi * ω := by positivity
    have hexp0 : Tendsto (fun a : ℝ => Real.exp (-2 * Real.pi * ω / a)) (𝓝[>] 0) (𝓝 0) := by
      have h0 := Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp ((tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop hc))
      exact h0.congr fun a => by dsimp only [Function.comp_apply]; congr 1; ring
    have hden0 : Tendsto (fun a : ℝ => 1 + Real.exp (-2 * Real.pi * ω / a)) (𝓝[>] 0) (𝓝 ((1 : ℝ) + 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).add hexp0
    have hg1_lim0 : Tendsto (fun a : ℝ => gibbsDist (detectorSpec ω) (betaUnruh a) 1) (𝓝[>] 0) (𝓝 0) := by
      have hd : Tendsto (fun a : ℝ => Real.exp (-2 * Real.pi * ω / a) / (1 + Real.exp (-2 * Real.pi * ω / a)))
          (𝓝[>] 0) (𝓝 0) := by
        have h := hexp0.div hden0 (by norm_num)
        rw [show (0 : ℝ) / (1 + 0) = 0 by norm_num] at h
        exact h
      refine hd.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
      rw [(e12_detector_core a ω ha hω).2.2.2.1,
        show -betaUnruh a * ω = -2 * Real.pi * ω / a by unfold betaUnruh; ring]
    have hg0_lim0 : Tendsto (fun a : ℝ => gibbsDist (detectorSpec ω) (betaUnruh a) 0) (𝓝[>] 0) (𝓝 1) := by
      have hd : Tendsto (fun a : ℝ => 1 / (1 + Real.exp (-2 * Real.pi * ω / a))) (𝓝[>] 0) (𝓝 1) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).div hden0 (by norm_num)
        rw [show (1 : ℝ) / (1 + 0) = 1 by norm_num] at h
        exact h
      refine hd.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
      rw [(e12_detector_core a ω ha hω).2.2.1,
        show -betaUnruh a * ω = -2 * Real.pi * ω / a by unfold betaUnruh; ring]
    have hnB_lim0 : Tendsto (fun a : ℝ => nBose (betaUnruh a) ω) (𝓝[>] 0) (𝓝 0) := by
      have hden_sub : Tendsto (fun a : ℝ => 1 - Real.exp (-2 * Real.pi * ω / a)) (𝓝[>] 0) (𝓝 ((1 : ℝ) - 0)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).sub hexp0
      have hd : Tendsto (fun a : ℝ => Real.exp (-2 * Real.pi * ω / a) / (1 - Real.exp (-2 * Real.pi * ω / a)))
          (𝓝[>] 0) (𝓝 0) := by
        have h := hexp0.div hden_sub (by norm_num)
        rw [show (0 : ℝ) / (1 - 0) = 0 by norm_num] at h
        exact h
      refine hd.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
      obtain ⟨_, _, hnB, hsh2, _⟩ := unruh_planck_core a ω ha hω
      rw [← hnB, hsh2]
      have hpos : 0 < Real.exp (2 * Real.pi * ω / a) - 1 := by
        have := Real.one_lt_exp_iff.mpr (by positivity : 0 < 2 * Real.pi * ω / a); linarith
      have hneg : Real.exp (-2 * Real.pi * ω / a) = (Real.exp (2 * Real.pi * ω / a))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      have he : Real.exp (2 * Real.pi * ω / a) ≠ 0 := (Real.exp_pos _).ne'
      have hm2 : 1 - (Real.exp (2 * Real.pi * ω / a))⁻¹ ≠ 0 := by
        have hlt1 : (Real.exp (2 * Real.pi * ω / a))⁻¹ < 1 := by
          rw [← hneg]
          exact Real.exp_lt_one_iff.mpr (by
            have : 0 < 2 * Real.pi * ω / a := by positivity
            have heq : -2 * Real.pi * ω / a = -(2 * Real.pi * ω / a) := by ring
            linarith)
        linarith
      rw [hneg]; field_simp [he, hpos.ne', hm2]
    have hexp1 : Tendsto (fun a : ℝ => Real.exp (-2 * Real.pi * ω / a)) atTop (𝓝 1) := by
      have hmul : Tendsto (fun a : ℝ => (-2 * Real.pi * ω) * a⁻¹) atTop (𝓝 0) := by
        have h := (tendsto_const_nhds (x := -2 * Real.pi * ω)).mul tendsto_inv_atTop_zero
        rw [mul_zero] at h
        exact h
      have hcomp : Tendsto (fun a : ℝ => Real.exp ((-2 * Real.pi * ω) * a⁻¹)) atTop (𝓝 1) := by
        have h := Real.continuous_exp.continuousAt.tendsto.comp hmul
        rw [Real.exp_zero] at h
        exact h
      exact hcomp
    have hden1 : Tendsto (fun a : ℝ => 1 + Real.exp (-2 * Real.pi * ω / a)) atTop (𝓝 ((1 : ℝ) + 1)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).add hexp1
    have hg1_lim1 : Tendsto (fun a : ℝ => gibbsDist (detectorSpec ω) (betaUnruh a) 1) atTop (𝓝 (1 / 2)) := by
      have hd : Tendsto (fun a : ℝ => Real.exp (-2 * Real.pi * ω / a) / (1 + Real.exp (-2 * Real.pi * ω / a)))
          atTop (𝓝 (1 / 2)) := by
        have h := hexp1.div hden1 (by norm_num)
        rw [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num] at h
        exact h
      refine hd.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      rw [(e12_detector_core a ω ha hω).2.2.2.1,
        show -betaUnruh a * ω = -2 * Real.pi * ω / a by unfold betaUnruh; ring]
    have hg0_lim1 : Tendsto (fun a : ℝ => gibbsDist (detectorSpec ω) (betaUnruh a) 0) atTop (𝓝 (1 / 2)) := by
      have hd : Tendsto (fun a : ℝ => 1 / (1 + Real.exp (-2 * Real.pi * ω / a))) atTop (𝓝 (1 / 2)) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).div hden1 (by norm_num)
        rw [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num] at h
        exact h
      refine hd.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      rw [(e12_detector_core a ω ha hω).2.2.1,
        show -betaUnruh a * ω = -2 * Real.pi * ω / a by unfold betaUnruh; ring]
    exact ⟨hexp0, hg1_lim0, hg0_lim0, hnB_lim0, hexp1, hg1_lim1, hg0_lim1⟩


/-! ## §3 Combined Headline Theorem (`CRY-113` / `WAL-042`) -/

/-- **Combined Headline Theorem (`UnruhEffect_RindlerBoostKMS_SU11BogoliubovPlanck_And_E12ThermalDetector`, `CRY-113`, `shape, not a result`):**
Combines Rindler boost kinematics and complex KMS periodicity (`β_U = 2 π / a`, `T_U = a / (2 π)`)
with `SU(1, 1)` Bogoliubov squeezing (`[b, b†] = I`, `sinh^2 r = nBose (2 π / a) ω`) and
`E_{12}` spin-`1/2` detector thermalization to `Part5.gibbsDist ![0, ω] (2 π / a)`. -/
theorem UnruhEffect_RindlerBoostKMS_SU11BogoliubovPlanck_And_E12ThermalDetector :
    (∀ a : ℝ, 0 < a →
      (∀ τ Δτ : ℝ,
        IsSOPlus13 (boostX (a * τ)) ∧
        rindlerPos a τ = boostX (a * τ) *ᵥ ![0, 1 / a, 0, 0] ∧
        rindlerPos a (τ + Δτ) = boostX (a * Δτ) *ᵥ rindlerPos a τ ∧
        toMinkowski (B_lc (a * τ) (1 / (a * Real.sqrt 2), -1 / (a * Real.sqrt 2))) =
          (rindlerPos a τ 0, rindlerPos a τ 1)) ∧
      (∀ τ : ℝ,
        HasDerivAt (rindlerPos a) (rindlerVel a τ) τ ∧
        HasDerivAt (rindlerVel a) (rindlerAcc a τ) τ ∧
        minkQuad (rindlerPos a τ) = 1 / a ^ 2 ∧
        minkQuad (rindlerVel a τ) = -1 ∧
        minkQuad (rindlerAcc a τ) = a ^ 2 ∧
        minkDot (rindlerVel a τ) (rindlerAcc a τ) = 0 ∧
        |rindlerPos a τ 0| < rindlerPos a τ 1) ∧
      (∀ τ₁ τ₂ : ℝ,
        minkQuad (rindlerPos a τ₂ - rindlerPos a τ₁) =
          -(4 / a ^ 2) * Real.sinh (a * (τ₂ - τ₁) / 2) ^ 2 ∧
        (τ₁ ≠ τ₂ → minkQuad (rindlerPos a τ₂ - rindlerPos a τ₁) < 0)) ∧
      (∀ z : ℂ,
        wightmanDenom a (z + ((2 * Real.pi / a : ℝ) : ℂ) * Complex.I) = wightmanDenom a z ∧
        wightmanW a (z + ((2 * Real.pi / a : ℝ) : ℂ) * Complex.I) = wightmanW a z) ∧
      (∀ β : ℝ, 0 < β → β < betaUnruh a →
        wightmanDenom a ((β : ℂ) * Complex.I) ≠ wightmanDenom a 0) ∧
      tempUnruh a = a / (2 * Real.pi)) ∧
    ((∀ r : ℝ,
        (B_bogo r).det = 1 ∧
        B_bogo r * eta2 * (B_bogo r)ᵀ = eta2 ∧
        (∀ ψ : ℕ → ℂ, bogoOp r (bogoDagOp r ψ) - bogoDagOp r (bogoOp r ψ) = ψ) ∧
        (∀ ψ : TTPhotonFock, bogoRightTT r (bogoRightDagTT r ψ) - bogoRightDagTT r (bogoRightTT r ψ) = ψ) ∧
        (∀ M : ℕ, fockTTInner M (ketTT 0 0) (bogoRightDagTT r (bogoRightTT r (ketTT 0 0))) =
          ((Real.sinh r ^ 2 : ℝ) : ℂ))) ∧
      (∀ a ω : ℝ, 0 < a → 0 < ω →
        Real.tanh (unruhSqueezeParam a ω) = Real.exp (-Real.pi * ω / a) ∧
        Real.sinh (unruhSqueezeParam a ω) ^ 2 = nBose (2 * Real.pi / a) ω ∧
        Real.sinh (unruhSqueezeParam a ω) ^ 2 = 1 / (Real.exp (2 * Real.pi * ω / a) - 1) ∧
        (∀ Γ_up Γ_down : ℝ, 0 < Γ_down → Γ_up / Γ_down = Real.exp (-(2 * Real.pi / a) * ω) →
          ∀ p : Fin 2 → ℝ, IsDetectorSteadyState Γ_up Γ_down p ↔
            p = gibbsDist ![0, ω] (2 * Real.pi / a)) ∧
        gibbsDist ![0, ω] (2 * Real.pi / a) 1 / gibbsDist ![0, ω] (2 * Real.pi / a) 0 =
          Real.exp (-2 * Real.pi * ω / a)) ∧
      (∀ ω : ℝ, 0 < ω →
        Tendsto (fun a : ℝ => gibbsDist ![0, ω] (2 * Real.pi / a) 1) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun a : ℝ => nBose (2 * Real.pi / a) ω) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun a : ℝ => Real.exp (-2 * Real.pi * ω / a)) atTop (𝓝 1) ∧
        Tendsto (fun a : ℝ => gibbsDist ![0, ω] (2 * Real.pi / a) 1) atTop (𝓝 (1 / 2)))) := by
  have h1 := RindlerWorldline_BoostIsometry_KMSPeriodicity_And_UnruhTemperature
  obtain ⟨hBogo, hLadder, hPlanck, hDet, hLim⟩ :=
    Unruh_SU11BogoliubovSqueeze_PlanckSpectrum_And_E12DetectorDetailedBalance
  refine ⟨fun a ha => ?_, ⟨fun r => ?_, fun a ω ha hω => ?_, fun ω hω => ?_⟩⟩
  · obtain ⟨ho, hd, hc, hk⟩ := h1 a ha
    obtain ⟨hchord, _, htime, hwedge, _⟩ := hc
    obtain ⟨_, hper, hmin, ⟨_, _, _, htemp, _⟩⟩ := hk
    refine ⟨fun τ Δτ => ?_, fun τ => ?_, fun τ₁ τ₂ => ⟨hchord τ₁ τ₂, htime τ₁ τ₂⟩,
      hper, hmin, htemp⟩
    · obtain ⟨hso, hfrom, hstep, hlc, _⟩ := ho τ Δτ
      exact ⟨hso, hfrom, hstep, hlc⟩
    · obtain ⟨hp, hv, hqp, hqv, hqa, hort⟩ := hd τ
      exact ⟨hp, hv, hqp, hqv, hqa, hort, (hwedge τ).1⟩
  · obtain ⟨hdet, _, _, hsym, _⟩ := hBogo r r r
    obtain ⟨_, h1m, _, h2m, hvac⟩ := hLadder r
    exact ⟨hdet, hsym, h1m, fun ψ => (h2m ψ).1, hvac⟩
  · obtain ⟨_, htanh, hnB, hsh2, _⟩ := hPlanck a ω ha hω
    obtain ⟨_, _, _, _, hrat, _, hsteady, _⟩ := hDet a ω ha hω
    refine ⟨htanh, ?_, hsh2, ?_, ?_⟩
    · simpa [betaUnruh] using hnB
    · simpa [betaUnruh, detectorSpec] using hsteady
    · simpa [betaUnruh, detectorSpec] using hrat
  · obtain ⟨_, hg1_0, _, hnB_0, hexp_1, hg1_1, _⟩ := hLim ω hω
    refine ⟨?_, ?_, hexp_1, ?_⟩
    · simpa [betaUnruh, detectorSpec] using hg1_0
    · simpa [betaUnruh] using hnB_0
    · simpa [betaUnruh, detectorSpec] using hg1_1

#print axioms RindlerWorldline_BoostIsometry_KMSPeriodicity_And_UnruhTemperature
#print axioms Unruh_SU11BogoliubovSqueeze_PlanckSpectrum_And_E12DetectorDetailedBalance

end Reached.UnruhEffect

#print axioms Reached.UnruhEffect.UnruhEffect_RindlerBoostKMS_SU11BogoliubovPlanck_And_E12ThermalDetector
