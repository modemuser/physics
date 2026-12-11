import Mathlib
import Physics.PutIns
import Physics.SpaceTime.WalkOnLinksLaw
import Physics.SpaceTime.DispersionFromRule
import Physics.SpaceTime.WaveEquationOnLinks
import Reached.TargetsAttachFirst
import Reached.QuantumMotionAndTunnelling

/-!
# Tunnelling on the model's Walk

**Records:** CRY-798
**Shows:**
- **Forbidden band (`F_line_max`, `below_band_iff`, `no_real_momentum_below_band`):** On a coordinate line (`b = c = 0`), `WalkOnLinksLaw.F a 0 0 ν = cos ν * cos a`. When `0 < cos ν`, the exact maximum over all real momenta `a : ℝ` is `cos ν = F 0 0 0 ν` (`IsGreatest`).
- **Imaginary-momentum continuation and unique `κ > 0` (`FComplex_imag_line`, `kappaWalk_spec`, `kappaWalk_unique`):** Substituting `a = i κ` into the complex extension `FComplex` of `WalkOnLinksLaw.F` yields the purely real cosh-type dispersion `FComplex (i κ) 0 0 ν = cosh κ * cos ν`.
- **Decaying solutions solve `DispersionFromRule.Rule` (`liftWave_rule_residual`, `decayWave_obeys_rule_iff`, `evanescentWave_obeys_rule`, `decayWave_rule_determines_kappa`):** With the integer link-step `x`-coordinate `xStep v = v 0 + v 1 - v 2 - v 3 = 2 * xx v 0` (`WaveEquationOnLinks.xx`, `Tt`):
- Any lifted wave `liftWave ω ν ψ t v = Re (exp(i ω t) ψ(xStep v) exp(i ν Tt v))` satisfies the exact pointwise `DR.Rule` residual identity reducing `DR.Rule` on `ℤ × (Fin 4 → ℤ)` to `cos ν * (ψ(j + 1) + ψ(j - 1)) = 2 * cos ω * ψ(j)`.
- Both the purely decaying wave `decayWave ω κ ν φ t v = cos(ω t) * exp(-κ * xStep v) * cos(ν Tt v + φ) = cos(ω t) * exp(-2 κ * xx v 0) * cos(ν Tt v + φ)` and general evanescent superpositions `A exp(-κ xStep v) + B exp(κ xStep v)` solve `DispersionFromRule.Rule` on all of `ℤ × (Fin 4 → ℤ)` iff `cos ω = cosh κ * cos ν`.
**Does not show:**
- A single `DR.Rule` solution across a discontinuous `ν(x)` jump at `j = 0` and `j = L` (because `DispersionFromRule.Rule` is the constant-parameter lattice wave rule with no position-dependent clock `ν(x)` in the operator itself; here constant-`ν` regions obey `DR.Rule` exactly and the `ν₀ ↔ ν₁` slab interfaces are.
- Off-axis 3D incidence (`b ≠ 0` or `c ≠ 0`), where `F` has `- sin a sin b sin c sin ν`.
- Derivation of `WalkOnLinksLaw.F` from the model's 8×8 coin matrix, or physical readings of `ν` as mass, `t` as time (`CRY-780`), and squared amplitude as intensity (`CRY-777`).
- `hω_inc : Real.cos ω = F a₀ 0 0 ν₀`: exterior propagating wave satisfies the walk law.
**Rests on:** WalkDispersion3D
-/

namespace Reached.TunnellingOnTheWalk

open Real Complex Filter Topology Matrix Physics.PutIns
open Physics.SpaceTime.WalkOnLinksLaw
open Physics.SpaceTime.DispersionFromRule
open Physics.SpaceTime.WaveEquationOnLinks
open Reached.TargetsAttachFirst
open Reached.QuantumMotionAndTunnelling

/-! ### 1. Forbidden Band of the Walk Law `F a 0 0 ν` -/

theorem F_line_eq (a ν : ℝ) : F a 0 0 ν = Real.cos ν * Real.cos a :=
  F_line a ν

/-- When `0 < cos ν`, the maximum of `F a 0 0 ν` over all real momenta `a : ℝ` is `cos ν`,
attained at `a = 0`. -/
theorem F_line_max (ν : ℝ) (hν : 0 < Real.cos ν) :
    IsGreatest (Set.range fun a : ℝ => F a 0 0 ν) (Real.cos ν) := by
  refine ⟨⟨0, by dsimp only; rw [F_line_eq, Real.cos_zero, mul_one]⟩, ?_⟩
  rintro _ ⟨a, rfl⟩
  dsimp only
  rw [F_line_eq]
  nlinarith [Real.cos_le_one a]

/-- `cos ω` exceeds all real-momentum values `F a 0 0 ν` iff `cos ν < cos ω` (for `0 < cos ν`). -/
theorem below_band_iff (ν ω : ℝ) (hν : 0 < Real.cos ν) :
    (∀ a : ℝ, F a 0 0 ν < Real.cos ω) ↔ Real.cos ν < Real.cos ω := by
  constructor
  · intro h
    simpa [F_line_eq] using h 0
  · intro hlt a
    have hle : F a 0 0 ν ≤ Real.cos ν := (F_line_max ν hν).2 ⟨a, rfl⟩
    linarith

/-- Below the band (`cos ν < cos ω`, `0 < cos ν`), no real momentum `a` solves `cos ω = F a 0 0 ν`. -/
theorem no_real_momentum_below_band (ν ω : ℝ) (hν : 0 < Real.cos ν)
    (hforb : Real.cos ν < Real.cos ω) (a : ℝ) :
    F a 0 0 ν ≠ Real.cos ω :=
  ((below_band_iff ν ω hν).2 hforb a).ne

/-! ### 2. Imaginary-Momentum Continuation `F(i κ, 0, 0, ν)` and Unique `κ > 0` -/

/-- Complex continuation of `WalkOnLinksLaw.F` (`(1/4) ∑ cos pᵢ` with complex link momenta). -/
noncomputable def FComplex (a b c ν : ℂ) : ℂ :=
  (Complex.cos (a + b + c - ν) + Complex.cos (a - b - c - ν) +
   Complex.cos (-a + b - c - ν) + Complex.cos (-a - b + c - ν)) / 4

theorem FComplex_ofReal (a b c ν : ℝ) :
    FComplex (a : ℂ) (b : ℂ) (c : ℂ) (ν : ℂ) = (F a b c ν : ℂ) := by
  unfold FComplex F p1 p2 p3 p4
  push_cast
  rfl

/-- Substituting `a = i κ` (`b = c = 0`) into `FComplex` gives the purely real cosh-type dispersion
`cosh κ * cos ν`. -/
theorem FComplex_imag_line (κ ν : ℝ) :
    FComplex (Complex.I * (κ : ℂ)) 0 0 (ν : ℂ) = ((Real.cosh κ * Real.cos ν : ℝ) : ℂ) := by
  unfold FComplex
  simp only [add_zero, sub_zero]
  have h1 : Complex.I * (κ : ℂ) - (ν : ℂ) = (κ : ℂ) * Complex.I - (ν : ℂ) := by ring
  have h2 : -(Complex.I * (κ : ℂ)) - (ν : ℂ) = -((κ : ℂ) * Complex.I + (ν : ℂ)) := by ring
  rw [h1, h2, Complex.cos_neg, Complex.cos_sub, Complex.cos_add,
    Complex.cos_mul_I, Complex.sin_mul_I]
  push_cast
  ring

/-- The unique decay rate `κ > 0` determined by the walk law `cos ω = cosh κ * cos ν`. -/
noncomputable def kappaWalk (ω ν : ℝ) : ℝ :=
  Real.arcosh (Real.cos ω / Real.cos ν)

theorem kappaWalk_spec (ν ω : ℝ) (hν : 0 < Real.cos ν) (hforb : Real.cos ν < Real.cos ω) :
    0 < kappaWalk ω ν ∧
    Real.cos ω = Real.cosh (kappaWalk ω ν) * Real.cos ν ∧
    (Real.cos ω : ℂ) = FComplex (Complex.I * (kappaWalk ω ν : ℂ)) 0 0 (ν : ℂ) := by
  have hgt : 1 < Real.cos ω / Real.cos ν := (one_lt_div hν).2 hforb
  have hpos : 0 < kappaWalk ω ν := Real.arcosh_pos hgt
  have hch : Real.cosh (kappaWalk ω ν) = Real.cos ω / Real.cos ν :=
    Real.cosh_arcosh hgt.le
  have hrel : Real.cos ω = Real.cosh (kappaWalk ω ν) * Real.cos ν := by
    rw [hch]
    field_simp [hν.ne']
  refine ⟨hpos, hrel, ?_⟩
  rw [FComplex_imag_line]
  exact_mod_cast hrel

theorem kappaWalk_unique (ν ω : ℝ) (hν : 0 < Real.cos ν) (hforb : Real.cos ν < Real.cos ω) :
    ∃! κ : ℝ, 0 < κ ∧ Real.cos ω = Real.cosh κ * Real.cos ν := by
  refine ⟨kappaWalk ω ν, ⟨(kappaWalk_spec ν ω hν hforb).1, (kappaWalk_spec ν ω hν hforb).2.1⟩, ?_⟩
  rintro κ ⟨hκpos, hrel⟩
  have hch : Real.cosh κ = Real.cos ω / Real.cos ν := by
    rw [hrel]
    field_simp [hν.ne']
  unfold kappaWalk
  rw [← hch, Real.arcosh_cosh hκpos.le]

/-! ### 3. Integer `x`-Step Coordinate and Exact `DR.Rule` Reduction -/

/-- Integer `x`-step coordinate `v 0 + v 1 - v 2 - v 3 = 2 * xx v 0` (each link step changes
`xStep` by `± 1`). -/
def xStep (v : Fin 4 → ℤ) : ℤ := v 0 + v 1 - v 2 - v 3

theorem xStep_eq_two_xx (v : Fin 4 → ℤ) : (xStep v : ℝ) = 2 * xx v 0 := by
  unfold xStep xx s
  simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  push_cast
  ring

private lemma xStep_add_e (v : Fin 4 → ℤ) (j : Fin 4) :
    xStep (v + e j) = xStep v + if j = 0 ∨ j = 1 then 1 else -1 := by
  unfold xStep e
  fin_cases j <;> simp <;> ring

private lemma xStep_sub_e (v : Fin 4 → ℤ) (j : Fin 4) :
    xStep (v - e j) = xStep v - if j = 0 ∨ j = 1 then 1 else -1 := by
  unfold xStep e
  fin_cases j <;> simp <;> ring

private lemma Tt_add_e (v : Fin 4 → ℤ) (j : Fin 4) : Tt (v + e j) = Tt v + 1 := by
  unfold Tt e
  simp only [Fin.sum_univ_four, Pi.add_apply, Pi.single_apply]
  fin_cases j <;> simp <;> ring

private lemma Tt_sub_e (v : Fin 4 → ℤ) (j : Fin 4) : Tt (v - e j) = Tt v - 1 := by
  unfold Tt e
  simp only [Fin.sum_univ_four, Pi.sub_apply, Pi.single_apply]
  fin_cases j <;> simp <;> ring

/-- Real space-time wave lifted from a 1D spatial amplitude `ψ : ℤ → ℂ` along `xStep v`,
oscillating at tick frequency `ω` and lattice-time frequency `ν`. -/
noncomputable def liftWave (ω ν : ℝ) (ψ : ℤ → ℂ) (t : ℤ) (v : Fin 4 → ℤ) : ℝ :=
  (Complex.exp (Complex.I * ((ω * (t : ℝ) : ℝ) : ℂ)) * ψ (xStep v) *
    Complex.exp (Complex.I * ((ν * Tt v : ℝ) : ℂ))).re

private lemma exp_I_add_exp_neg_I (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ))) =
      ((2 * Real.cos θ : ℝ) : ℂ) := by
  have hpos : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := by ring
  have hneg : -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hpos, hneg]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    ring
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    ring

/-- Exact pointwise identity relating `DR.Rule` on `liftWave ω ν ψ` to the 1D spatial
three-term walk recurrence `cos ν * (ψ(j+1) + ψ(j-1)) = 2 * cos ω * ψ(j)`. -/
theorem liftWave_rule_residual (ω ν : ℝ) (ψ : ℤ → ℂ) (t : ℤ) (v : Fin 4 → ℤ) :
    liftWave ω ν ψ (t + 1) v + liftWave ω ν ψ (t - 1) v -
      2 * nbMean (liftWave ω ν ψ t) v =
    (Complex.exp (Complex.I * ((ω * (t : ℝ) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((ν * Tt v : ℝ) : ℂ)) *
      (((2 * Real.cos ω : ℝ) : ℂ) * ψ (xStep v) -
        (Real.cos ν : ℂ) * (ψ (xStep v + 1) + ψ (xStep v - 1)))).re := by
  set Eω : ℂ := Complex.exp (Complex.I * ((ω * (t : ℝ) : ℝ) : ℂ))
  set Eν : ℂ := Complex.exp (Complex.I * ((ν * Tt v : ℝ) : ℂ))
  set eωp : ℂ := Complex.exp (Complex.I * (ω : ℂ))
  set eωm : ℂ := Complex.exp (-(Complex.I * (ω : ℂ)))
  set eνp : ℂ := Complex.exp (Complex.I * (ν : ℂ))
  set eνm : ℂ := Complex.exp (-(Complex.I * (ν : ℂ)))
  have htp : liftWave ω ν ψ (t + 1) v = (Eω * eωp * ψ (xStep v) * Eν).re := by
    unfold liftWave
    have he : Complex.exp (Complex.I * (((ω * ((t + 1 : ℤ) : ℝ) : ℝ) : ℂ))) = Eω * eωp := by
      dsimp only [Eω, eωp]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [he]
  have htm : liftWave ω ν ψ (t - 1) v = (Eω * eωm * ψ (xStep v) * Eν).re := by
    unfold liftWave
    have he : Complex.exp (Complex.I * (((ω * ((t - 1 : ℤ) : ℝ) : ℝ) : ℂ))) = Eω * eωm := by
      dsimp only [Eω, eωm]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [he]
  have hnb : ∀ i : Fin 4,
      liftWave ω ν ψ t (v + e i) + liftWave ω ν ψ t (v - e i) =
      (Eω * Eν * (ψ (xStep (v + e i)) * eνp + ψ (xStep (v - e i)) * eνm)).re := by
    intro i
    unfold liftWave
    have hep : Complex.exp (Complex.I * ((ν * Tt (v + e i) : ℝ) : ℂ)) = Eν * eνp := by
      rw [Tt_add_e]
      dsimp only [Eν, eνp]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hem : Complex.exp (Complex.I * ((ν * Tt (v - e i) : ℝ) : ℂ)) = Eν * eνm := by
      rw [Tt_sub_e]
      dsimp only [Eν, eνm]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hep, hem, ← Complex.add_re]
    congr 1
    ring
  have hsum :
      ∑ i : Fin 4, (ψ (xStep (v + e i)) * eνp + ψ (xStep (v - e i)) * eνm) =
      2 * (eνp + eνm) * (ψ (xStep v + 1) + ψ (xStep v - 1)) := by
    rw [Fin.sum_univ_four]
    have h0p : xStep (v + e 0) = xStep v + 1 := by simp [xStep_add_e]
    have h0m : xStep (v - e 0) = xStep v - 1 := by simp [xStep_sub_e]
    have h1p : xStep (v + e 1) = xStep v + 1 := by simp [xStep_add_e]
    have h1m : xStep (v - e 1) = xStep v - 1 := by simp [xStep_sub_e]
    have h2p : xStep (v + e 2) = xStep v - 1 := by simp [xStep_add_e]; ring
    have h2m : xStep (v - e 2) = xStep v + 1 := by simp [xStep_sub_e]
    have h3p : xStep (v + e 3) = xStep v - 1 := by simp [xStep_add_e]; ring
    have h3m : xStep (v - e 3) = xStep v + 1 := by simp [xStep_sub_e]
    rw [h0p, h0m, h1p, h1m, h2p, h2m, h3p, h3m]
    ring
  have hmean : 2 * nbMean (liftWave ω ν ψ t) v =
      ((1 / 4 : ℝ) * (Eω * Eν * (2 * (eνp + eνm) * (ψ (xStep v + 1) + ψ (xStep v - 1))))).re := by
    unfold nbMean
    simp only [hnb]
    have hmul : 2 * ((1 / 8 : ℝ) * ∑ i : Fin 4,
        (Eω * Eν * (ψ (xStep (v + e i)) * eνp + ψ (xStep (v - e i)) * eνm)).re) =
        (1 / 4 : ℝ) * (∑ i : Fin 4,
          (Eω * Eν * (ψ (xStep (v + e i)) * eνp + ψ (xStep (v - e i)) * eνm))).re := by
      rw [Complex.re_sum]
      ring
    rw [hmul, ← Finset.mul_sum, hsum]
    norm_num
  rw [htp, htm, hmean]
  rw [← Complex.add_re, ← Complex.sub_re]
  congr 1
  have hω_id : eωp + eωm = ((2 * Real.cos ω : ℝ) : ℂ) := exp_I_add_exp_neg_I ω
  have hν_id : eνp + eνm = ((2 * Real.cos ν : ℝ) : ℂ) := exp_I_add_exp_neg_I ν
  calc Eω * eωp * ψ (xStep v) * Eν + Eω * eωm * ψ (xStep v) * Eν -
        ((1 / 4 : ℝ) : ℂ) * (Eω * Eν * (2 * (eνp + eνm) * (ψ (xStep v + 1) + ψ (xStep v - 1))))
      = Eω * Eν * ((eωp + eωm) * ψ (xStep v) -
          (1 / 2 : ℂ) * (eνp + eνm) * (ψ (xStep v + 1) + ψ (xStep v - 1))) := by
        push_cast; ring
    _ = Eω * Eν * (((2 * Real.cos ω : ℝ) : ℂ) * ψ (xStep v) -
          (Real.cos ν : ℂ) * (ψ (xStep v + 1) + ψ (xStep v - 1))) := by
        rw [hω_id, hν_id]
        push_cast
        ring

/-- Local `DR.Rule` step at `(t, v)` from the 1D spatial walk recurrence at `xStep v`. -/
theorem liftWave_rule_at (ω ν : ℝ) (ψ : ℤ → ℂ) (t : ℤ) (v : Fin 4 → ℤ)
    (hrec : (Real.cos ν : ℂ) * (ψ (xStep v + 1) + ψ (xStep v - 1)) =
      ((2 * Real.cos ω : ℝ) : ℂ) * ψ (xStep v)) :
    liftWave ω ν ψ (t + 1) v + liftWave ω ν ψ (t - 1) v =
      2 * nbMean (liftWave ω ν ψ t) v := by
  have h := liftWave_rule_residual ω ν ψ t v
  rw [hrec, sub_self, mul_zero, Complex.zero_re] at h
  linarith

/-- Global `DispersionFromRule.Rule` from the uniform 1D spatial walk recurrence. -/
theorem liftWave_obeys_rule (ω ν : ℝ) (ψ : ℤ → ℂ)
    (hrec : ∀ j : ℤ, (Real.cos ν : ℂ) * (ψ (j + 1) + ψ (j - 1)) =
      ((2 * Real.cos ω : ℝ) : ℂ) * ψ j) :
    Rule (liftWave ω ν ψ) :=
  fun t v => liftWave_rule_at ω ν ψ t v (hrec (xStep v))

/-! ### 4. Decaying and Evanescent `DR.Rule` Solutions in the Forbidden Region -/

/-- Purely decaying wave along `+xStep` (`= 2 * xx v 0`) at frequency `ω` and lattice-time turn `ν`. -/
noncomputable def decayWave (ω κ ν φ : ℝ) (t : ℤ) (v : Fin 4 → ℤ) : ℝ :=
  Real.cos (ω * (t : ℝ)) * Real.exp (-κ * (xStep v : ℝ)) * Real.cos (ν * Tt v + φ)

/-- General evanescent wave `A exp(-κ xStep v) + B exp(κ xStep v)` at `(ω, ν)`. -/
noncomputable def evanescentWave (A B ω κ ν φ : ℝ) (t : ℤ) (v : Fin 4 → ℤ) : ℝ :=
  Real.cos (ω * (t : ℝ)) *
    (A * Real.exp (-κ * (xStep v : ℝ)) + B * Real.exp (κ * (xStep v : ℝ))) *
    Real.cos (ν * Tt v + φ)

theorem decayWave_eq_cube (ω κ ν φ : ℝ) (t : ℤ) (v : Fin 4 → ℤ) :
    decayWave ω κ ν φ t v =
      Real.cos (ω * (t : ℝ)) * Real.exp (-2 * κ * xx v 0) * Real.cos (ν * Tt v + φ) := by
  unfold decayWave
  rw [xStep_eq_two_xx]
  congr 2
  ring_nf

theorem decayWave_eq_evanescent (ω κ ν φ : ℝ) :
    decayWave ω κ ν φ = evanescentWave 1 0 ω κ ν φ := by
  funext t v
  unfold decayWave evanescentWave
  ring

private lemma evanescent_spatial_recurrence (A B κ : ℝ) (j : ℤ) :
    (A * Real.exp (-κ * ((j + 1 : ℤ) : ℝ)) + B * Real.exp (κ * ((j + 1 : ℤ) : ℝ))) +
      (A * Real.exp (-κ * ((j - 1 : ℤ) : ℝ)) + B * Real.exp (κ * ((j - 1 : ℤ) : ℝ))) =
    (2 * Real.cosh κ) * (A * Real.exp (-κ * (j : ℝ)) + B * Real.exp (κ * (j : ℝ))) := by
  push_cast
  have hch : 2 * Real.cosh κ = Real.exp κ + Real.exp (-κ) := by
    rw [Real.cosh_eq]; ring
  have ha1 : Real.exp (-κ * ((j : ℝ) + 1)) = Real.exp (-κ) * Real.exp (-κ * (j : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have ha2 : Real.exp (-κ * ((j : ℝ) - 1)) = Real.exp κ * Real.exp (-κ * (j : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hb1 : Real.exp (κ * ((j : ℝ) + 1)) = Real.exp κ * Real.exp (κ * (j : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hb2 : Real.exp (κ * ((j : ℝ) - 1)) = Real.exp (-κ) * Real.exp (κ * (j : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [ha1, ha2, hb1, hb2, hch]
  ring

private lemma evanescent_lift_identity (A B ω κ ν φ : ℝ) (t : ℤ) (v : Fin 4 → ℤ) :
    evanescentWave A B ω κ ν φ t v =
      (1 / 2 : ℝ) * liftWave ω ν
        (fun j => ((A * Real.exp (-κ * (j : ℝ)) + B * Real.exp (κ * (j : ℝ)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (φ : ℂ))) t v +
      (1 / 2 : ℝ) * liftWave (-ω) ν
        (fun j => ((A * Real.exp (-κ * (j : ℝ)) + B * Real.exp (κ * (j : ℝ)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (φ : ℂ))) t v := by
  unfold evanescentWave liftWave
  set R : ℝ := A * Real.exp (-κ * (xStep v : ℝ)) + B * Real.exp (κ * (xStep v : ℝ))
  have hid : ∀ s : ℝ,
      (Complex.exp (Complex.I * (s : ℂ)) * ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
        Complex.exp (Complex.I * ((ν * Tt v : ℝ) : ℂ))).re =
      R * Real.cos (s + ν * Tt v + φ) := by
    intro s
    have he : Complex.exp (Complex.I * (s : ℂ)) * ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
        Complex.exp (Complex.I * ((ν * Tt v : ℝ) : ℂ)) =
        (R : ℂ) * Complex.exp (((s + ν * Tt v + φ : ℝ) : ℂ) * Complex.I) := by
      calc Complex.exp (Complex.I * (s : ℂ)) * ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
            Complex.exp (Complex.I * ((ν * Tt v : ℝ) : ℂ))
          = (R : ℂ) * (Complex.exp (Complex.I * (s : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) *
              Complex.exp (Complex.I * ((ν * Tt v : ℝ) : ℂ))) := by ring
        _ = (R : ℂ) * Complex.exp (((s + ν * Tt v + φ : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 2
            push_cast
            ring
    rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
    ring
  rw [hid (ω * (t : ℝ)), hid ((-ω) * (t : ℝ))]
  have hcos : Real.cos (ω * (t : ℝ) + ν * Tt v + φ) +
      Real.cos ((-ω) * (t : ℝ) + ν * Tt v + φ) =
      2 * Real.cos (ω * (t : ℝ)) * Real.cos (ν * Tt v + φ) := by
    rw [show ω * (t : ℝ) + ν * Tt v + φ = (ν * Tt v + φ) + ω * (t : ℝ) by ring,
        show (-ω) * (t : ℝ) + ν * Tt v + φ = (ν * Tt v + φ) - ω * (t : ℝ) by ring,
        Real.cos_add, Real.cos_sub]
    ring
  linear_combination -((1 / 2 : ℝ) * R) * hcos

/-- Any evanescent superposition `A exp(-κ xStep v) + B exp(κ xStep v)` solves
`DispersionFromRule.Rule` whenever `cos ω = cosh κ * cos ν`. -/
theorem evanescentWave_obeys_rule (A B ω κ ν φ : ℝ)
    (h : Real.cos ω = Real.cosh κ * Real.cos ν) :
    Rule (evanescentWave A B ω κ ν φ) := by
  set ψ : ℤ → ℂ := fun j =>
    ((A * Real.exp (-κ * (j : ℝ)) + B * Real.exp (κ * (j : ℝ)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (φ : ℂ))
  have hrec : ∀ (s : ℝ), Real.cos s = Real.cosh κ * Real.cos ν →
      ∀ j : ℤ, (Real.cos ν : ℂ) * (ψ (j + 1) + ψ (j - 1)) = ((2 * Real.cos s : ℝ) : ℂ) * ψ j := by
    intro s hs j
    dsimp only [ψ]
    have hsp := congrArg (Complex.ofReal : ℝ → ℂ) (evanescent_spatial_recurrence A B κ j)
    have h1 : (Real.cos ν : ℂ) *
        ((((A * Real.exp (-κ * ((j + 1 : ℤ) : ℝ)) + B * Real.exp (κ * ((j + 1 : ℤ) : ℝ)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (φ : ℂ))) +
         (((A * Real.exp (-κ * ((j - 1 : ℤ) : ℝ)) + B * Real.exp (κ * ((j - 1 : ℤ) : ℝ)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (φ : ℂ)))) =
        (Real.cos ν : ℂ) *
          (((A * Real.exp (-κ * ((j + 1 : ℤ) : ℝ)) + B * Real.exp (κ * ((j + 1 : ℤ) : ℝ)) +
            (A * Real.exp (-κ * ((j - 1 : ℤ) : ℝ)) + B * Real.exp (κ * ((j - 1 : ℤ) : ℝ))) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (φ : ℂ)) := by
      push_cast; ring
    rw [h1, hsp]
    have hsC : (Real.cos s : ℂ) = ((Real.cosh κ * Real.cos ν : ℝ) : ℂ) := congrArg Complex.ofReal hs
    rw [show ((2 * Real.cos s : ℝ) : ℂ) = (2 : ℂ) * (Real.cos s : ℂ) by push_cast; ring, hsC]
    push_cast
    ring
  have hr1 : Rule (liftWave ω ν ψ) := liftWave_obeys_rule ω ν ψ (hrec ω h)
  have hr2 : Rule (liftWave (-ω) ν ψ) :=
    liftWave_obeys_rule (-ω) ν ψ (hrec (-ω) (by rw [Real.cos_neg]; exact h))
  have hlin := rule_add_smul hr1 hr2 (1 / 2) (1 / 2)
  have hfun : (fun t v => (1 / 2 : ℝ) * liftWave ω ν ψ t v + (1 / 2 : ℝ) * liftWave (-ω) ν ψ t v) =
      evanescentWave A B ω κ ν φ := by
    funext t v
    exact (evanescent_lift_identity A B ω κ ν φ t v).symm
  rw [← hfun]
  exact hlin

/-- The purely decaying wave `decayWave ω κ ν φ` solves `DispersionFromRule.Rule` whenever
`cos ω = cosh κ * cos ν`. -/
theorem decayWave_obeys_rule (ω κ ν φ : ℝ) (h : Real.cos ω = Real.cosh κ * Real.cos ν) :
    Rule (decayWave ω κ ν φ) := by
  rw [decayWave_eq_evanescent]
  exact evanescentWave_obeys_rule 1 0 ω κ ν φ h

/-- Converse: `Rule (decayWave ω κ ν 0)` holds **if and only if** `cos ω = cosh κ * cos ν`. -/
theorem decayWave_obeys_rule_iff (ω κ ν : ℝ) :
    Rule (decayWave ω κ ν 0) ↔ Real.cos ω = Real.cosh κ * Real.cos ν := by
  constructor
  · intro hr
    have h0 := hr 0 0
    have hmean : nbMean (decayWave ω κ ν 0 0) 0 = Real.cosh κ * Real.cos ν := by
      unfold nbMean decayWave
      have hx0 : xStep (0 : Fin 4 → ℤ) = 0 := by simp [xStep]
      have hT0 : Tt (0 : Fin 4 → ℤ) = 0 := by simp [Tt]
      have hx_add : ∀ i : Fin 4, xStep ((0 : Fin 4 → ℤ) + e i) = if i = 0 ∨ i = 1 then 1 else -1 := by
        intro i; rw [xStep_add_e, hx0]; simp
      have hx_sub : ∀ i : Fin 4, xStep ((0 : Fin 4 → ℤ) - e i) = -(if i = 0 ∨ i = 1 then 1 else -1) := by
        intro i; rw [xStep_sub_e, hx0]; ring
      have hT_add : ∀ i : Fin 4, Tt ((0 : Fin 4 → ℤ) + e i) = 1 := by
        intro i; rw [Tt_add_e, hT0]; ring
      have hT_sub : ∀ i : Fin 4, Tt ((0 : Fin 4 → ℤ) - e i) = -1 := by
        intro i; rw [Tt_sub_e, hT0]; ring
      simp only [Fin.sum_univ_four, hx_add, hx_sub, hT_add, hT_sub]
      norm_num [Real.cos_neg, Real.cosh_eq]
      ring
    have h0' : decayWave ω κ ν 0 1 0 + decayWave ω κ ν 0 (-1) 0 =
        2 * Real.cos ω := by
      unfold decayWave
      have hx0 : xStep (0 : Fin 4 → ℤ) = 0 := by simp [xStep]
      have hT0 : Tt (0 : Fin 4 → ℤ) = 0 := by simp [Tt]
      simp [hx0, hT0, Real.cos_neg]
      ring
    rw [show (0 + 1 : ℤ) = 1 by rfl, show (0 - 1 : ℤ) = -1 by rfl] at h0
    rw [hmean, h0'] at h0
    linarith
  · exact decayWave_obeys_rule ω κ ν 0

/-- `DR.Rule` on `decayWave` with `κ > 0` uniquely determines `κ = kappaWalk ω ν` (not free). -/
theorem decayWave_rule_determines_kappa (ν ω κ : ℝ) (hν : 0 < Real.cos ν)
    (hforb : Real.cos ν < Real.cos ω) (hκ : 0 < κ) (hr : Rule (decayWave ω κ ν 0)) :
    κ = kappaWalk ω ν := by
  have hrel := (decayWave_obeys_rule_iff ω κ ν).1 hr
  exact (kappaWalk_unique ν ω hν hforb).unique ⟨hκ, hrel⟩
    ⟨(kappaWalk_spec ν ω hν hforb).1, (kappaWalk_spec ν ω hν hforb).2.1⟩

/-- Across `L` `xStep`-steps (`L / 2` cube sides), `decayWave` attenuates by `exp(-κ L)`. -/
theorem decayWave_step_ratio (ω κ ν φ : ℝ) (t : ℤ) (u v : Fin 4 → ℤ) (L : ℤ)
    (hx : xStep u = xStep v + L) (hT : Tt u = Tt v) :
    decayWave ω κ ν φ t u = Real.exp (-κ * (L : ℝ)) * decayWave ω κ ν φ t v := by
  unfold decayWave
  rw [hx, hT]
  push_cast
  have hexp : Real.exp (-κ * ((xStep v : ℝ) + (L : ℝ))) =
      Real.exp (-κ * (L : ℝ)) * Real.exp (-κ * (xStep v : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

/-! ### 5. Slab of Width `L ≥ 1` and Transmitted/Incident Ratio -/

/-- `L`-step transfer matrix inside the forbidden slab (`z = 2 cosh κ`). -/
noncomputable def slabMatrix (κ : ℝ) (L : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  M_step (2 * Real.cosh κ) ^ L

/-- Reflected amplitude on the left of the slab. -/
noncomputable def rSlab (a₀ κ : ℝ) (L : ℕ) : ℂ :=
  reflectAmp (slabMatrix κ L) a₀

/-- Transmitted amplitude coefficient `t_phys` such that `ψ(j) = t_phys exp(i a₀ j)` for `j ≥ L`. -/
noncomputable def tSlabAmp (a₀ κ : ℝ) (L : ℕ) : ℂ :=
  tunnellingAmp (slabMatrix κ L) a₀ * Complex.exp (-(((a₀ * (L : ℝ) : ℝ) : ℂ) * Complex.I))

/-- Evanescent decaying amplitude inside the slab (`0 ≤ j ≤ L + 1`). -/
noncomputable def ASlab (a₀ κ : ℝ) (L : ℕ) : ℂ :=
  (Complex.exp (κ : ℂ) * (1 + rSlab a₀ κ L) -
    (Complex.exp ((a₀ : ℂ) * Complex.I) + rSlab a₀ κ L * Complex.exp (-((a₀ : ℂ) * Complex.I)))) /
    ((2 * Real.sinh κ : ℝ) : ℂ)

/-- Evanescent growing amplitude inside the slab (`0 ≤ j ≤ L + 1`). -/
noncomputable def BSlab (a₀ κ : ℝ) (L : ℕ) : ℂ :=
  ((Complex.exp ((a₀ : ℂ) * Complex.I) + rSlab a₀ κ L * Complex.exp (-((a₀ : ℂ) * Complex.I))) -
    Complex.exp (-(κ : ℂ)) * (1 + rSlab a₀ κ L)) /
    ((2 * Real.sinh κ : ℝ) : ℂ)

/-- Global matched 1D spatial wave across a slab of width `L` at `1 ≤ j ≤ L`. -/
noncomputable def slabPsi (a₀ κ : ℝ) (L : ℕ) (j : ℤ) : ℂ :=
  if j ≤ 0 then
    Complex.exp (((a₀ * (j : ℝ) : ℝ) : ℂ) * Complex.I) +
      rSlab a₀ κ L * Complex.exp (-(((a₀ * (j : ℝ) : ℝ) : ℂ) * Complex.I))
  else if j ≤ (L : ℤ) then
    ASlab a₀ κ L * Complex.exp (-((κ * (j : ℝ) : ℝ) : ℂ)) +
      BSlab a₀ κ L * Complex.exp (((κ * (j : ℝ) : ℝ) : ℂ))
  else
    tSlabAmp a₀ κ L * Complex.exp (((a₀ * (j : ℝ) : ℝ) : ℂ) * Complex.I)

private lemma evanescent_transfer_pow (κ : ℝ) (hκ : κ ≠ 0) (y₀ y₁ : ℂ) (m : ℕ) :
    let A := (Complex.exp (κ : ℂ) * y₀ - y₁) / ((2 * Real.sinh κ : ℝ) : ℂ)
    let B := (y₁ - Complex.exp (-(κ : ℂ)) * y₀) / ((2 * Real.sinh κ : ℝ) : ℂ)
    ((M_step (2 * Real.cosh κ) ^ m).map Complex.ofReal *ᵥ ![y₁, y₀]) 0 =
      A * Complex.exp (-((κ * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ)) +
      B * Complex.exp (((κ * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ)) ∧
    ((M_step (2 * Real.cosh κ) ^ m).map Complex.ofReal *ᵥ ![y₁, y₀]) 1 =
      A * Complex.exp (-((κ * (m : ℝ) : ℝ) : ℂ)) +
      B * Complex.exp (((κ * (m : ℝ) : ℝ) : ℂ)) := by
  intro A B
  have hsh_ne : ((2 * Real.sinh κ : ℝ) : ℂ) ≠ 0 := by
    have hsh : Real.sinh κ ≠ 0 := by
      rcases lt_trichotomy κ 0 with hlt | rfl | hgt
      · exact (Real.sinh_neg_iff.mpr hlt).ne
      · exact absurd rfl hκ
      · exact (Real.sinh_pos_iff.mpr hgt).ne'
    exact_mod_cast mul_ne_zero two_ne_zero hsh
  have hexp_diff : Complex.exp (κ : ℂ) - Complex.exp (-(κ : ℂ)) = ((2 * Real.sinh κ : ℝ) : ℂ) := by
    have h : ((2 * Real.sinh κ : ℝ) : ℂ) = ((Real.exp κ - Real.exp (-κ) : ℝ) : ℂ) := by
      rw [Real.sinh_eq]; ring_nf
    rw [h]
    push_cast
    rfl
  have h2cosh : ((2 * Real.cosh κ : ℝ) : ℂ) = Complex.exp (κ : ℂ) + Complex.exp (-(κ : ℂ)) := by
    have h : ((2 * Real.cosh κ : ℝ) : ℂ) = ((Real.exp κ + Real.exp (-κ) : ℝ) : ℂ) := by
      rw [Real.cosh_eq]; ring_nf
    rw [h]
    push_cast
    rfl
  have hbase0 : A * Complex.exp (-((κ * ((0 : ℕ) : ℝ) : ℝ) : ℂ)) +
      B * Complex.exp (((κ * ((0 : ℕ) : ℝ) : ℝ) : ℂ)) = y₀ := by
    simp only [Nat.cast_zero, mul_zero, Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one]
    dsimp only [A, B]
    field_simp [hsh_ne]
    rw [← hexp_diff]
    ring
  have hbase1 : A * Complex.exp (-((κ * ((1 : ℕ) : ℝ) : ℝ) : ℂ)) +
      B * Complex.exp (((κ * ((1 : ℕ) : ℝ) : ℝ) : ℂ)) = y₁ := by
    simp only [Nat.cast_one, mul_one]
    dsimp only [A, B]
    have h1 : Complex.exp (κ : ℂ) * Complex.exp (-(κ : ℂ)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have h2 : Complex.exp (-(κ : ℂ)) * Complex.exp (κ : ℂ) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    field_simp [hsh_ne]
    rw [← hexp_diff]
    linear_combination y₀ * (h1 - h2)
  induction m with
  | zero =>
      simp only [pow_zero, Matrix.map_one (Complex.ofReal : ℝ → ℂ) Complex.ofReal_zero
        Complex.ofReal_one, Matrix.one_mulVec, Nat.zero_add]
      exact ⟨by simpa using hbase1.symm, by simpa using hbase0.symm⟩
  | succ m ih =>
      have hpow : M_step (2 * Real.cosh κ) ^ (m + 1) =
          M_step (2 * Real.cosh κ) * M_step (2 * Real.cosh κ) ^ m := pow_succ' _ _
      have hmap : (M_step (2 * Real.cosh κ) ^ (m + 1)).map Complex.ofReal =
          (M_step (2 * Real.cosh κ)).map Complex.ofReal *
            (M_step (2 * Real.cosh κ) ^ m).map Complex.ofReal := by
        rw [hpow]
        ext i j
        simp [Matrix.mul_apply]
      rw [hmap, ← Matrix.mulVec_mulVec]
      set u := (M_step (2 * Real.cosh κ) ^ m).map Complex.ofReal *ᵥ ![y₁, y₀]
      have hu0 : u 0 = A * Complex.exp (-((κ * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ)) +
          B * Complex.exp (((κ * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ)) := ih.1
      have hu1 : u 1 = A * Complex.exp (-((κ * (m : ℝ) : ℝ) : ℂ)) +
          B * Complex.exp (((κ * (m : ℝ) : ℝ) : ℂ)) := ih.2
      have hstep0 : ((M_step (2 * Real.cosh κ)).map Complex.ofReal *ᵥ u) 0 =
          ((2 * Real.cosh κ : ℝ) : ℂ) * u 0 - u 1 := by
        simp [M_step, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
      have hstep1 : ((M_step (2 * Real.cosh κ)).map Complex.ofReal *ᵥ u) 1 = u 0 := by
        simp [M_step, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      refine ⟨?_, ?_⟩
      · rw [hstep0, hu0, hu1, h2cosh]
        have ha1 : Complex.exp (-(κ : ℂ)) * Complex.exp (-((κ * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ)) =
            Complex.exp (-((κ * (((m + 1) + 1 : ℕ) : ℝ) : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        have ha2 : Complex.exp (κ : ℂ) * Complex.exp (-((κ * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ)) =
            Complex.exp (-((κ * (m : ℝ) : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        have hb1 : Complex.exp (κ : ℂ) * Complex.exp (((κ * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ)) =
            Complex.exp (((κ * (((m + 1) + 1 : ℕ) : ℝ) : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        have hb2 : Complex.exp (-(κ : ℂ)) * Complex.exp (((κ * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ)) =
            Complex.exp (((κ * (m : ℝ) : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        linear_combination A * ha1 + A * ha2 + B * hb1 + B * hb2
      · rw [hstep1, hu0]

private lemma slabPsi_overlap (a₀ κ : ℝ) (hκ : 0 < κ) (hsin : Real.sin a₀ ≠ 0) (L : ℕ) (_hL : 1 ≤ L) :
    (ASlab a₀ κ L * Complex.exp (-((κ * (0 : ℝ) : ℝ) : ℂ)) +
      BSlab a₀ κ L * Complex.exp (((κ * (0 : ℝ) : ℝ) : ℂ)) = 1 + rSlab a₀ κ L) ∧
    (ASlab a₀ κ L * Complex.exp (-((κ * (1 : ℝ) : ℝ) : ℂ)) +
      BSlab a₀ κ L * Complex.exp (((κ * (1 : ℝ) : ℝ) : ℂ)) =
      Complex.exp ((a₀ : ℂ) * Complex.I) + rSlab a₀ κ L * Complex.exp (-((a₀ : ℂ) * Complex.I))) ∧
    (ASlab a₀ κ L * Complex.exp (-((κ * (L : ℝ) : ℝ) : ℂ)) +
      BSlab a₀ κ L * Complex.exp (((κ * (L : ℝ) : ℝ) : ℂ)) =
      tSlabAmp a₀ κ L * Complex.exp (((a₀ * (L : ℝ) : ℝ) : ℂ) * Complex.I)) ∧
    (ASlab a₀ κ L * Complex.exp (-((κ * ((L + 1 : ℕ) : ℝ) : ℝ) : ℂ)) +
      BSlab a₀ κ L * Complex.exp (((κ * ((L + 1 : ℕ) : ℝ) : ℝ) : ℂ)) =
      tSlabAmp a₀ κ L * Complex.exp (((a₀ * ((L + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)) := by
  have hT := CleanCrystal_QuantumTunnelling_DiscreteBarrier_TransferMatrix_And_GapDecay
  have hdet : Matrix.det (slabMatrix κ L) = 1 :=
    (hT.1.1 (2 * Real.cosh κ) L).2
  have hscatt := hT.2.1.1 (slabMatrix κ L) hdet a₀ hsin
  set y₀ : ℂ := 1 + rSlab a₀ κ L
  set y₁ : ℂ := Complex.exp ((a₀ : ℂ) * Complex.I) + rSlab a₀ κ L * Complex.exp (-((a₀ : ℂ) * Complex.I))
  have hpow0 := evanescent_transfer_pow κ hκ.ne' y₀ y₁ 0
  have hpowL := evanescent_transfer_pow κ hκ.ne' y₀ y₁ L
  have hmat0 : ((M_step (2 * Real.cosh κ) ^ 0).map Complex.ofReal *ᵥ ![y₁, y₀]) 0 = y₁ := by
    simp [Matrix.map_one (Complex.ofReal : ℝ → ℂ) Complex.ofReal_zero Complex.ofReal_one]
  have hmat1 : ((M_step (2 * Real.cosh κ) ^ 0).map Complex.ofReal *ᵥ ![y₁, y₀]) 1 = y₀ := by
    simp [Matrix.map_one (Complex.ofReal : ℝ → ℂ) Complex.ofReal_zero Complex.ofReal_one]
  have hA : ASlab a₀ κ L = (Complex.exp (κ : ℂ) * y₀ - y₁) / ((2 * Real.sinh κ : ℝ) : ℂ) := rfl
  have hB : BSlab a₀ κ L = (y₁ - Complex.exp (-(κ : ℂ)) * y₀) / ((2 * Real.sinh κ : ℝ) : ℂ) := rfl
  have h0 : ASlab a₀ κ L * Complex.exp (-((κ * (0 : ℝ) : ℝ) : ℂ)) +
      BSlab a₀ κ L * Complex.exp (((κ * (0 : ℝ) : ℝ) : ℂ)) = y₀ := by
    have hpow0_2 := hpow0.2
    simp only [Nat.cast_zero, mul_zero] at hpow0_2 ⊢
    rw [hA, hB, ← hpow0_2, hmat1]
  have h1 : ASlab a₀ κ L * Complex.exp (-((κ * (1 : ℝ) : ℝ) : ℂ)) +
      BSlab a₀ κ L * Complex.exp (((κ * (1 : ℝ) : ℝ) : ℂ)) = y₁ := by
    have hpow0_1 := hpow0.1
    simp only [Nat.cast_one, zero_add, mul_one] at hpow0_1 ⊢
    rw [hA, hB, ← hpow0_1, hmat0]
  have hs0 := hscatt.2 0
  have hs1 := hscatt.2 1
  change ((slabMatrix κ L).map Complex.ofReal *ᵥ ![y₁, y₀]) 0 =
      tunnellingAmp (slabMatrix κ L) a₀ * Complex.exp ((a₀ : ℂ) * Complex.I) at hs0
  change ((slabMatrix κ L).map Complex.ofReal *ᵥ ![y₁, y₀]) 1 =
      tunnellingAmp (slabMatrix κ L) a₀ * 1 at hs1
  have hexpL : Complex.exp (-(((a₀ * (L : ℝ) : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (((a₀ * (L : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hexpL1 : Complex.exp (-(((a₀ * (L : ℝ) : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (((a₀ * ((L + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((a₀ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hL_eq : ASlab a₀ κ L * Complex.exp (-((κ * (L : ℝ) : ℝ) : ℂ)) +
      BSlab a₀ κ L * Complex.exp (((κ * (L : ℝ) : ℝ) : ℂ)) =
      tSlabAmp a₀ κ L * Complex.exp (((a₀ * (L : ℝ) : ℝ) : ℂ) * Complex.I) := by
    have hpowL1 := hpowL.2
    change ((slabMatrix κ L).map Complex.ofReal *ᵥ ![y₁, y₀]) 1 = _ at hpowL1
    rw [← hA, ← hB] at hpowL1
    rw [← hpowL1, hs1, mul_one]
    unfold tSlabAmp
    rw [mul_assoc, hexpL, mul_one]
  have hL1_eq : ASlab a₀ κ L * Complex.exp (-((κ * ((L + 1 : ℕ) : ℝ) : ℝ) : ℂ)) +
      BSlab a₀ κ L * Complex.exp (((κ * ((L + 1 : ℕ) : ℝ) : ℝ) : ℂ)) =
      tSlabAmp a₀ κ L * Complex.exp (((a₀ * ((L + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
    have hpowL0 := hpowL.1
    change ((slabMatrix κ L).map Complex.ofReal *ᵥ ![y₁, y₀]) 0 = _ at hpowL0
    rw [← hA, ← hB] at hpowL0
    rw [← hpowL0, hs0]
    unfold tSlabAmp
    rw [mul_assoc, hexpL1]
  exact ⟨h0, h1, hL_eq, hL1_eq⟩

private lemma free_prop_recurrence (a₀ : ℝ) (C₁ C₂ : ℂ) (j : ℤ) :
    (C₁ * Complex.exp (((a₀ * ((j + 1 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) +
      C₂ * Complex.exp (-(((a₀ * ((j + 1 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I))) +
    (C₁ * Complex.exp (((a₀ * ((j - 1 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) +
      C₂ * Complex.exp (-(((a₀ * ((j - 1 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I))) =
    ((2 * Real.cos a₀ : ℝ) : ℂ) *
      (C₁ * Complex.exp (((a₀ * (j : ℝ) : ℝ) : ℂ) * Complex.I) +
        C₂ * Complex.exp (-(((a₀ * (j : ℝ) : ℝ) : ℂ) * Complex.I))) := by
  have hp1 : Complex.exp (((a₀ * ((j + 1 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (Complex.I * (a₀ : ℂ)) *
        Complex.exp (((a₀ * (j : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hm1 : Complex.exp (((a₀ * ((j - 1 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-(Complex.I * (a₀ : ℂ))) *
        Complex.exp (((a₀ * (j : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hp2 : Complex.exp (-(((a₀ * ((j + 1 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (-(Complex.I * (a₀ : ℂ))) *
        Complex.exp (-(((a₀ * (j : ℝ) : ℝ) : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hm2 : Complex.exp (-(((a₀ * ((j - 1 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (Complex.I * (a₀ : ℂ)) *
        Complex.exp (-(((a₀ * (j : ℝ) : ℝ) : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hp1, hm1, hp2, hm2, ← exp_I_add_exp_neg_I a₀]
  ring

private lemma evanescent_complex_recurrence (κ : ℝ) (A B : ℂ) (j : ℤ) :
    (A * Complex.exp (-((κ * ((j + 1 : ℤ) : ℝ) : ℝ) : ℂ)) +
      B * Complex.exp (((κ * ((j + 1 : ℤ) : ℝ) : ℝ) : ℂ))) +
    (A * Complex.exp (-((κ * ((j - 1 : ℤ) : ℝ) : ℝ) : ℂ)) +
      B * Complex.exp (((κ * ((j - 1 : ℤ) : ℝ) : ℝ) : ℂ))) =
    ((2 * Real.cosh κ : ℝ) : ℂ) *
      (A * Complex.exp (-((κ * (j : ℝ) : ℝ) : ℂ)) +
        B * Complex.exp (((κ * (j : ℝ) : ℝ) : ℂ))) := by
  have h2c : ((2 * Real.cosh κ : ℝ) : ℂ) = Complex.exp (κ : ℂ) + Complex.exp (-(κ : ℂ)) := by
    have h : ((2 * Real.cosh κ : ℝ) : ℂ) = ((Real.exp κ + Real.exp (-κ) : ℝ) : ℂ) := by
      rw [Real.cosh_eq]; ring_nf
    rw [h]
    push_cast
    rfl
  have hp1 : Complex.exp (-((κ * ((j + 1 : ℤ) : ℝ) : ℝ) : ℂ)) =
      Complex.exp (-(κ : ℂ)) * Complex.exp (-((κ * (j : ℝ) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hm1 : Complex.exp (-((κ * ((j - 1 : ℤ) : ℝ) : ℝ) : ℂ)) =
      Complex.exp (κ : ℂ) * Complex.exp (-((κ * (j : ℝ) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hp2 : Complex.exp (((κ * ((j + 1 : ℤ) : ℝ) : ℝ) : ℂ)) =
      Complex.exp (κ : ℂ) * Complex.exp (((κ * (j : ℝ) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hm2 : Complex.exp (((κ * ((j - 1 : ℤ) : ℝ) : ℝ) : ℂ)) =
      Complex.exp (-(κ : ℂ)) * Complex.exp (((κ * (j : ℝ) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hp1, hm1, hp2, hm2, h2c]
  ring

/-- Global `slabPsi` satisfies the walk's 1D recurrence at every site `j : ℤ`:
`2 cos a₀` outside (`j ≤ 0` or `L + 1 ≤ j`) and `2 cosh κ` inside the slab (`1 ≤ j ≤ L`). -/
theorem slabPsi_recurrence (a₀ κ : ℝ) (hκ : 0 < κ) (hsin : Real.sin a₀ ≠ 0)
    (L : ℕ) (hL : 1 ≤ L) (j : ℤ) :
    (j ≤ 0 ∨ (L : ℤ) + 1 ≤ j →
      slabPsi a₀ κ L (j + 1) + slabPsi a₀ κ L (j - 1) =
        ((2 * Real.cos a₀ : ℝ) : ℂ) * slabPsi a₀ κ L j) ∧
    (1 ≤ j ∧ j ≤ (L : ℤ) →
      slabPsi a₀ κ L (j + 1) + slabPsi a₀ κ L (j - 1) =
        ((2 * Real.cosh κ : ℝ) : ℂ) * slabPsi a₀ κ L j) := by
  obtain ⟨ho0, ho1, hoL, hoL1⟩ := slabPsi_overlap a₀ κ hκ hsin L hL
  have hL_pos : (1 : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL
  have h_left_at : ∀ m : ℤ, m ≤ 1 →
      slabPsi a₀ κ L m =
        1 * Complex.exp (((a₀ * (m : ℝ) : ℝ) : ℂ) * Complex.I) +
          rSlab a₀ κ L * Complex.exp (-(((a₀ * (m : ℝ) : ℝ) : ℂ) * Complex.I)) := by
    intro m hm
    unfold slabPsi
    by_cases hm0 : m ≤ 0
    · simp [hm0]
    · have hm1 : m = 1 := by omega
      subst hm1
      have hn0 : ¬((1 : ℤ) ≤ 0) := by omega
      have h1L : (1 : ℤ) ≤ (L : ℤ) := hL_pos
      simp [hn0, h1L]
      simpa using ho1
  have h_mid_at : ∀ m : ℤ, 0 ≤ m → m ≤ (L : ℤ) + 1 →
      slabPsi a₀ κ L m =
        ASlab a₀ κ L * Complex.exp (-((κ * (m : ℝ) : ℝ) : ℂ)) +
          BSlab a₀ κ L * Complex.exp (((κ * (m : ℝ) : ℝ) : ℂ)) := by
    intro m hm0 hmL
    unfold slabPsi
    by_cases hle0 : m ≤ 0
    · have hm_eq : m = 0 := by omega
      subst hm_eq
      simp only [hle0, ↓reduceIte, Int.cast_zero]
      simpa only [mul_zero, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero,
        mul_one] using ho0.symm
    · by_cases hleL : m ≤ (L : ℤ)
      · simp only [hle0, hleL, ↓reduceIte]
      · have hm_eq : m = (L : ℤ) + 1 := by omega
        subst hm_eq
        simp only [hle0, hleL, ↓reduceIte]
        simpa [Int.cast_add, Int.cast_one] using hoL1.symm
  have h_right_at : ∀ m : ℤ, (L : ℤ) ≤ m →
      slabPsi a₀ κ L m =
        tSlabAmp a₀ κ L * Complex.exp (((a₀ * (m : ℝ) : ℝ) : ℂ) * Complex.I) +
          0 * Complex.exp (-(((a₀ * (m : ℝ) : ℝ) : ℂ) * Complex.I)) := by
    intro m hm
    unfold slabPsi
    by_cases hmL : m ≤ (L : ℤ)
    · have hm_eq : m = (L : ℤ) := by omega
      subst hm_eq
      have hn0 : ¬((L : ℤ) ≤ 0) := by omega
      simp only [hn0, hmL, ↓reduceIte, zero_mul, add_zero]
      exact hoL
    · have hn0 : ¬(m ≤ 0) := by omega
      simp only [hn0, hmL, ↓reduceIte, zero_mul, add_zero]
  refine ⟨?_, ?_⟩
  · rintro (hj0 | hjR)
    · rw [h_left_at (j + 1) (by omega), h_left_at (j - 1) (by omega), h_left_at j (by omega)]
      exact free_prop_recurrence a₀ 1 (rSlab a₀ κ L) j
    · rw [h_right_at (j + 1) (by omega), h_right_at (j - 1) (by omega), h_right_at j (by omega)]
      exact free_prop_recurrence a₀ (tSlabAmp a₀ κ L) 0 j
  · rintro ⟨hj1, hjL⟩
    rw [h_mid_at (j + 1) (by omega) (by omega), h_mid_at (j - 1) (by omega) (by omega),
      h_mid_at j (by omega) (by omega)]
    exact evanescent_complex_recurrence κ (ASlab a₀ κ L) (BSlab a₀ κ L) j

/-- Lifted 4D lattice waves `liftWave ω ν₀ (slabPsi a₀ κ L)` (outside) and
`liftWave ω ν₁ (slabPsi a₀ κ L)` (inside) obey `DR.Rule`'s equation at every `(t, v)` in their
respective regions. -/
theorem slab_rule_regions (ν₀ ν₁ a₀ ω : ℝ)
    (hω_inc : WalkDispersion3D (F a₀ 0 0 ν₀) ω) (ha₀ : Real.sin a₀ ≠ 0)
    (hν₁ : 0 < Real.cos ν₁) (hforb : Real.cos ν₁ < Real.cos ω)
    (L : ℕ) (hL : 1 ≤ L) :
    let κ := kappaWalk ω ν₁
    (∀ t : ℤ, ∀ v : Fin 4 → ℤ, xStep v ≤ 0 ∨ (L : ℤ) + 1 ≤ xStep v →
      liftWave ω ν₀ (slabPsi a₀ κ L) (t + 1) v + liftWave ω ν₀ (slabPsi a₀ κ L) (t - 1) v =
        2 * nbMean (liftWave ω ν₀ (slabPsi a₀ κ L) t) v) ∧
    (∀ t : ℤ, ∀ v : Fin 4 → ℤ, 1 ≤ xStep v ∧ xStep v ≤ (L : ℤ) →
      liftWave ω ν₁ (slabPsi a₀ κ L) (t + 1) v + liftWave ω ν₁ (slabPsi a₀ κ L) (t - 1) v =
        2 * nbMean (liftWave ω ν₁ (slabPsi a₀ κ L) t) v) := by
  intro κ
  have hκ : 0 < κ := (kappaWalk_spec ν₁ ω hν₁ hforb).1
  have hκ_rel : Real.cos ω = Real.cosh κ * Real.cos ν₁ := (kappaWalk_spec ν₁ ω hν₁ hforb).2.1
  have hω_eq : Real.cos ω = Real.cos ν₀ * Real.cos a₀ := by rw [hω_inc, F_line_eq]
  refine ⟨fun t v hv => ?_, fun t v hv => ?_⟩
  · apply liftWave_rule_at
    have hrec := (slabPsi_recurrence a₀ κ hκ ha₀ L hL (xStep v)).1 hv
    rw [hrec]
    have hC : (Real.cos ν₀ : ℂ) * ((2 * Real.cos a₀ : ℝ) : ℂ) = ((2 * Real.cos ω : ℝ) : ℂ) := by
      exact_mod_cast (by linarith [hω_eq] : Real.cos ν₀ * (2 * Real.cos a₀) = 2 * Real.cos ω)
    rw [← mul_assoc, hC]
  · apply liftWave_rule_at
    have hrec := (slabPsi_recurrence a₀ κ hκ ha₀ L hL (xStep v)).2 hv
    rw [hrec]
    have hC : (Real.cos ν₁ : ℂ) * ((2 * Real.cosh κ : ℝ) : ℂ) = ((2 * Real.cos ω : ℝ) : ℂ) := by
      exact_mod_cast (by linarith [hκ_rel] : Real.cos ν₁ * (2 * Real.cosh κ) = 2 * Real.cos ω)
    rw [← mul_assoc, hC]

/-- Exact unitarity and closed-form transmitted/incident ratio across a slab of width `L ≥ 1`. -/
theorem slab_tunnelling_ratio (a₀ κ : ℝ) (hκ : 0 < κ) (hsin : Real.sin a₀ ≠ 0)
    (L : ℕ) (hL : 1 ≤ L) :
    ‖tSlabAmp a₀ κ L‖ = ‖tunnellingAmp (slabMatrix κ L) a₀‖ ∧
    ‖tSlabAmp a₀ κ L‖ ^ 2 + ‖rSlab a₀ κ L‖ ^ 2 = 1 ∧
    ‖tSlabAmp a₀ κ L‖ ^ 2 = tunnellingT L κ a₀ ∧
    0 < tunnellingT L κ a₀ ∧ tunnellingT L κ a₀ < 1 ∧
    tunnellingT (L + 1) κ a₀ < tunnellingT L κ a₀ := by
  have hnorm_exp : ‖Complex.exp (-(((a₀ * (L : ℝ) : ℝ) : ℂ) * Complex.I))‖ = 1 := by
    have hneg : -(((a₀ * (L : ℝ) : ℝ) : ℂ) * Complex.I) = ((-(a₀ * (L : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hneg, Complex.norm_exp_ofReal_mul_I]
  have hnorm : ‖tSlabAmp a₀ κ L‖ = ‖tunnellingAmp (slabMatrix κ L) a₀‖ := by
    unfold tSlabAmp
    rw [norm_mul, hnorm_exp, mul_one]
  have hT := CleanCrystal_QuantumTunnelling_DiscreteBarrier_TransferMatrix_And_GapDecay
  have hdet : Matrix.det (slabMatrix κ L) = 1 := (hT.1.1 (2 * Real.cosh κ) L).2
  have hrt := (hT.2.1.1 (slabMatrix κ L) hdet a₀ hsin).1
  obtain ⟨m, hm⟩ : ∃ m : ℕ, L = m + 1 := ⟨L - 1, by omega⟩
  subst hm
  have hq := hT.2.1.2 m κ a₀ hκ hsin
  refine ⟨hnorm, ?_, ?_, hq.2.1, hq.2.2.1, hq.2.2.2.1⟩
  · rw [hnorm]; exact hrt
  · rw [hnorm]; exact hq.1

/-- Two-sided `exp(-κ L)` bounds on the transmitted/incident amplitude ratio `‖tSlabAmp‖`
and `exp(-2 κ L)` bounds on the squared ratio `‖tSlabAmp‖² = tunnellingT L κ a₀`. -/
theorem slab_tunnelling_bounds (a₀ κ : ℝ) (hκ : 0 < κ) (hsin : Real.sin a₀ ≠ 0)
    (L : ℕ) (hL : 1 ≤ L) :
    let C := ((Real.cosh κ - Real.cos a₀) / (Real.sinh κ * Real.sin a₀)) ^ 2
    0 < C ∧
    (4 / (4 + C)) * Real.exp (-2 * κ * (L : ℝ)) ≤ ‖tSlabAmp a₀ κ L‖ ^ 2 ∧
    ‖tSlabAmp a₀ κ L‖ ^ 2 ≤
      (4 / (C * (1 - Real.exp (-2 * κ)) ^ 2)) * Real.exp (-2 * κ * (L : ℝ)) ∧
    (2 / Real.sqrt (4 + C)) * Real.exp (-κ * (L : ℝ)) ≤ ‖tSlabAmp a₀ κ L‖ ∧
    ‖tSlabAmp a₀ κ L‖ ≤
      (2 / (Real.sqrt C * (1 - Real.exp (-2 * κ)))) * Real.exp (-κ * (L : ℝ)) := by
  intro C
  have hsh_pos : 0 < Real.sinh κ := Real.sinh_pos_iff.mpr hκ
  have hch_gt : 1 < Real.cosh κ := Real.one_lt_cosh.mpr hκ.ne'
  have hgap : 0 < Real.cosh κ - Real.cos a₀ := by linarith [Real.cos_le_one a₀]
  have hC_pos : 0 < C :=
    sq_pos_of_ne_zero (div_ne_zero hgap.ne' (mul_ne_zero hsh_pos.ne' hsin))
  have h1e_pos : 0 < 1 - Real.exp (-2 * κ) := by
    have : Real.exp (-2 * κ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  obtain ⟨_, _, hTeq, hTpos, _, _⟩ := slab_tunnelling_ratio a₀ κ hκ hsin L hL
  obtain ⟨m, hm⟩ : ∃ m : ℕ, L = m + 1 := ⟨L - 1, by omega⟩
  have hT_ub_raw :=
    (CleanCrystal_QuantumTunnelling_DiscreteBarrier_TransferMatrix_And_GapDecay.2.1.2 m κ a₀ hκ hsin).2.2.2.2
  rw [← hm] at hT_ub_raw
  have hT_ub : ‖tSlabAmp a₀ κ L‖ ^ 2 ≤
      (4 / (C * (1 - Real.exp (-2 * κ)) ^ 2)) * Real.exp (-2 * κ * (L : ℝ)) := by
    rw [hTeq]
    exact hT_ub_raw
  have hT_lb : (4 / (4 + C)) * Real.exp (-2 * κ * (L : ℝ)) ≤ ‖tSlabAmp a₀ κ L‖ ^ 2 := by
    rw [hTeq]
    unfold tunnellingT
    have hLk_nn : 0 ≤ (L : ℝ) * κ := by positivity
    have hsh_nn : 0 ≤ Real.sinh ((L : ℝ) * κ) := Real.sinh_nonneg_iff.mpr hLk_nn
    have hsh_ub : Real.sinh ((L : ℝ) * κ) ≤ Real.exp ((L : ℝ) * κ) / 2 := by
      rw [Real.sinh_eq]
      have : 0 < Real.exp (-((L : ℝ) * κ)) := Real.exp_pos _
      linarith
    have hsh_sq_ub : Real.sinh ((L : ℝ) * κ) ^ 2 ≤ Real.exp (2 * κ * (L : ℝ)) / 4 := by
      have hsq := sq_le_sq' (by linarith) hsh_ub
      have hexp2 : Real.exp ((L : ℝ) * κ) ^ 2 = Real.exp (2 * κ * (L : ℝ)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [div_pow, hexp2] at hsq
      linarith
    have hone_le : 1 ≤ Real.exp (2 * κ * (L : ℝ)) := by
      rw [Real.one_le_exp_iff]
      positivity
    have hden_ub : 1 + C * Real.sinh ((L : ℝ) * κ) ^ 2 ≤
        ((4 + C) / 4) * Real.exp (2 * κ * (L : ℝ)) := by
      nlinarith [hC_pos]
    have hden_pos : 0 < 1 + C * Real.sinh ((L : ℝ) * κ) ^ 2 := by positivity
    have hdiv := div_le_div_of_nonneg_left zero_le_one hden_pos hden_ub
    have hlhs : 1 / (((4 + C) / 4) * Real.exp (2 * κ * (L : ℝ))) =
        (4 / (4 + C)) * Real.exp (-2 * κ * (L : ℝ)) := by
      rw [show -2 * κ * (L : ℝ) = -(2 * κ * (L : ℝ)) by ring, Real.exp_neg]
      have hene : Real.exp (2 * κ * (L : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
      have h4C : (4 + C) ≠ 0 := by linarith
      field_simp [hene, h4C]
    exact hlhs.symm.trans_le hdiv
  have hnorm_nn : 0 ≤ ‖tSlabAmp a₀ κ L‖ := norm_nonneg _
  have hexp_sq : Real.exp (-2 * κ * (L : ℝ)) = Real.exp (-κ * (L : ℝ)) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hamp_lb : (2 / Real.sqrt (4 + C)) * Real.exp (-κ * (L : ℝ)) ≤ ‖tSlabAmp a₀ κ L‖ := by
    have hsq := Real.sqrt_le_sqrt hT_lb
    rw [Real.sqrt_sq hnorm_nn, Real.sqrt_mul (by positivity), hexp_sq,
      Real.sqrt_sq (Real.exp_pos _).le, Real.sqrt_div (by norm_num), hsqrt4] at hsq
    exact hsq
  have hamp_ub : ‖tSlabAmp a₀ κ L‖ ≤
      (2 / (Real.sqrt C * (1 - Real.exp (-2 * κ)))) * Real.exp (-κ * (L : ℝ)) := by
    have hsq := Real.sqrt_le_sqrt hT_ub
    rw [Real.sqrt_sq hnorm_nn, Real.sqrt_mul (by positivity), hexp_sq,
      Real.sqrt_sq (Real.exp_pos _).le, Real.sqrt_div (by norm_num),
      Real.sqrt_mul hC_pos.le, Real.sqrt_sq h1e_pos.le, hsqrt4] at hsq
    exact hsq
  exact ⟨hC_pos, hT_lb, hT_ub, hamp_lb, hamp_ub⟩

/-- Thick-slab asymptotic limit (`L → ∞`): `‖tSlabAmp‖ / exp(-κ L)` converges to the exact
transmission prefactor `2 sinh κ |sin a₀| / (cosh κ - cos a₀)`. -/
theorem slab_tunnelling_limit (a₀ κ : ℝ) (hκ : 0 < κ) (hsin : Real.sin a₀ ≠ 0) :
    Tendsto (fun N : ℕ => ‖tSlabAmp a₀ κ (N + 1)‖ / Real.exp (-κ * ((N + 1 : ℕ) : ℝ)))
      atTop (𝓝 (2 * Real.sinh κ * |Real.sin a₀| / (Real.cosh κ - Real.cos a₀))) := by
  set C : ℝ := ((Real.cosh κ - Real.cos a₀) / (Real.sinh κ * Real.sin a₀)) ^ 2
  have hsh_pos : 0 < Real.sinh κ := Real.sinh_pos_iff.mpr hκ
  have hch_gt : 1 < Real.cosh κ := Real.one_lt_cosh.mpr hκ.ne'
  have hgap : 0 < Real.cosh κ - Real.cos a₀ := by linarith [Real.cos_le_one a₀]
  have hC_pos : 0 < C :=
    sq_pos_of_ne_zero (div_ne_zero hgap.ne' (mul_ne_zero hsh_pos.ne' hsin))
  have hexp_lim : Tendsto (fun N : ℕ => Real.exp (-2 * κ * ((N + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have hmul : Tendsto (fun N : ℕ => (-2 * κ) * ((N + 1 : ℕ) : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith)
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    exact Real.tendsto_exp_atBot.comp hmul
  have hden_lim : Tendsto
      (fun N : ℕ => Real.exp (-2 * κ * ((N + 1 : ℕ) : ℝ)) +
        C * (1 - Real.exp (-2 * κ * ((N + 1 : ℕ) : ℝ))) ^ 2 / 4)
      atTop (𝓝 (C / 4)) := by
    have h1 := hexp_lim.add (((tendsto_const_nhds (x := C)).mul
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_lim).pow 2)).div_const 4)
    simpa using h1
  have hsq_lim : Tendsto
      (fun N : ℕ => ‖tSlabAmp a₀ κ (N + 1)‖ ^ 2 / Real.exp (-2 * κ * ((N + 1 : ℕ) : ℝ)))
      atTop (𝓝 (4 / C)) := by
    have hinv := hden_lim.inv₀ (by positivity)
    rw [show (C / 4)⁻¹ = 4 / C by field_simp] at hinv
    refine hinv.congr' ?_
    filter_upwards with N
    obtain ⟨_, _, hTeq, _, _, _⟩ := slab_tunnelling_ratio a₀ κ hκ hsin (N + 1) (by omega)
    rw [hTeq]
    unfold tunnellingT
    set Lr : ℝ := ((N + 1 : ℕ) : ℝ)
    have hsh_fac : Real.sinh (Lr * κ) =
        Real.exp (Lr * κ) * (1 - Real.exp (-2 * κ * Lr)) / 2 := by
      rw [Real.sinh_eq]
      have he_inv : Real.exp (-(Lr * κ)) = Real.exp (Lr * κ) * Real.exp (-2 * κ * Lr) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [he_inv]; ring
    have hexp2 : Real.exp (Lr * κ) ^ 2 = Real.exp (2 * κ * Lr) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have he_inv2 : Real.exp (-2 * κ * Lr) = (Real.exp (2 * κ * Lr))⁻¹ := by
      rw [show -2 * κ * Lr = -(2 * κ * Lr) by ring, Real.exp_neg]
    have he_ne : Real.exp (2 * κ * Lr) ≠ 0 := (Real.exp_pos _).ne'
    have hsh_sq : Real.sinh (Lr * κ) ^ 2 =
        Real.exp (2 * κ * Lr) * (1 - Real.exp (-2 * κ * Lr)) ^ 2 / 4 := by
      rw [hsh_fac, div_pow, mul_pow, hexp2, show (2 : ℝ) ^ 2 = 4 by norm_num]
    rw [hsh_sq, he_inv2]
    dsimp only [C]
    field_simp [he_ne, hsh_pos.ne', hsin]
  have hsqrt_lim := hsq_lim.sqrt
  have hsqrt_eq : Real.sqrt (4 / C) = 2 * Real.sinh κ * |Real.sin a₀| / (Real.cosh κ - Real.cos a₀) := by
    dsimp only [C]
    rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hgap, abs_mul, abs_of_pos hsh_pos]
    field_simp [hgap.ne', hsh_pos.ne', abs_ne_zero.mpr hsin]
  rw [hsqrt_eq] at hsqrt_lim
  refine hsqrt_lim.congr' ?_
  filter_upwards with N
  have hexp_sq : Real.exp (-2 * κ * ((N + 1 : ℕ) : ℝ)) =
      Real.exp (-κ * ((N + 1 : ℕ) : ℝ)) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hexp_sq, ← div_pow, Real.sqrt_sq]
  positivity

/-! ### 6. Collecting Theorem (`tunnelling_on_the_walk`, `CRY-164`) -/

/-- Collecting theorem (`CRY-164`): Tunnelling on the tower's walk.
Given an exterior propagating mode `(a₀, ν₀)` (`cos ω = F a₀ 0 0 ν₀`, `sin a₀ ≠ 0`) and a
forbidden region (`0 < cos ν₁ < cos ω`, e.g. `ν₁` raised in a slab of width `L ≥ 1`):
1. **Forbidden band:** `cos ν₁` is the maximum of `F a 0 0 ν₁` over all real momenta `a : ℝ`,
   and no real momentum `a` solves `cos ω = F a 0 0 ν₁`.
2. **Imaginary continuation & unique `κ > 0`:** `FComplex (i κ) 0 0 ν₁ = cosh κ * cos ν₁`, and
   there is a unique `κ > 0` solving `cos ω = cosh κ * cos ν₁`, namely
   `κ = kappaWalk ω ν₁ = arcosh (cos ω / cos ν₁)` (determined by the walk law, not free).
3. **Decaying `DR.Rule` solutions:** `decayWave ω κ ν₁ φ` (equal to
   `cos(ω t) * exp(-2 κ * xx v 0) * cos(ν₁ Tt v + φ)` = `cos(ω t) * exp(-κ * xStep v) * cos(ν₁ Tt v + φ)`)
   and general `evanescentWave A B ω κ ν₁ φ` solve `DispersionFromRule.Rule` everywhere on
   `ℤ × (Fin 4 → ℤ)`; conversely `Rule (decayWave ω κ' ν₁ 0)` with `κ' > 0` forces `κ' = κ`;
   and across `L` `xStep`-steps `decayWave` attenuates by `exp(-κ L)`.
4. **Slab of width `L ≥ 1` & transmitted/incident ratio:** the matched global wave `slabPsi a₀ κ L`
   obeys the walk's 1D recurrence at every `j : ℤ` and `DR.Rule` via `liftWave` on each region
   (`xStep v ≤ 0`, `1 ≤ xStep v ≤ L`, `L + 1 ≤ xStep v`), with unitarity `‖t‖² + ‖r‖² = 1`, exact
   transmitted/incident ratio `‖t‖² = tunnellingT L κ a₀ = 1 / (1 + C sinh²(κ L))`, strict decay
   in `L`, exact two-sided `exp(-κ L)` / `exp(-2 κ L)` bounds, and the exact thick-slab limit
   `‖t‖ / exp(-κ L) → 2 sinh κ |sin a₀| / (cosh κ - cos a₀)`. -/
theorem tunnelling_on_the_walk (ν₀ ν₁ a₀ ω : ℝ)
    (hω_inc : WalkDispersion3D (F a₀ 0 0 ν₀) ω) (ha₀ : Real.sin a₀ ≠ 0)
    (hν₁ : 0 < Real.cos ν₁) (hforb : Real.cos ν₁ < Real.cos ω)
    (L : ℕ) (hL : 1 ≤ L) :
    let κ := kappaWalk ω ν₁
    let C := ((Real.cosh κ - Real.cos a₀) / (Real.sinh κ * Real.sin a₀)) ^ 2
    -- (1) Forbidden band: max_a F(a, 0, 0, ν₁) = cos ν₁ < cos ω, no real momentum
    (IsGreatest (Set.range fun a : ℝ => F a 0 0 ν₁) (Real.cos ν₁) ∧
      ∀ a : ℝ, F a 0 0 ν₁ < Real.cos ω ∧ F a 0 0 ν₁ ≠ Real.cos ω) ∧
    -- (2) cos ω = F(i κ, 0, 0, ν₁) in real terms, κ > 0 unique and determined by walk law
    (0 < κ ∧
      Real.cos ω = Real.cosh κ * Real.cos ν₁ ∧
      (Real.cos ω : ℂ) = FComplex (Complex.I * (κ : ℂ)) 0 0 (ν₁ : ℂ) ∧
      (∃! κ' : ℝ, 0 < κ' ∧ Real.cos ω = Real.cosh κ' * Real.cos ν₁)) ∧
    -- (3) Decaying & evanescent functions solve DR.Rule, DR.Rule forces κ, and exp(-κ L) step factor
    ((∀ φ : ℝ, Rule (decayWave ω κ ν₁ φ)) ∧
      (∀ A B φ : ℝ, Rule (evanescentWave A B ω κ ν₁ φ)) ∧
      (∀ κ' : ℝ, 0 < κ' → Rule (decayWave ω κ' ν₁ 0) → κ' = κ) ∧
      (∀ φ : ℝ, ∀ t : ℤ, ∀ u v : Fin 4 → ℤ,
        xStep u = xStep v + (L : ℤ) → Tt u = Tt v →
        decayWave ω κ ν₁ φ t u = Real.exp (-κ * (L : ℝ)) * decayWave ω κ ν₁ φ t v)) ∧
    -- (4) Finite slab of width L: matched walk recurrence, DR.Rule regions, exact ratio & exp(-κ L)
    ((∀ j : ℤ,
        (j ≤ 0 ∨ (L : ℤ) + 1 ≤ j →
          slabPsi a₀ κ L (j + 1) + slabPsi a₀ κ L (j - 1) =
            ((2 * Real.cos a₀ : ℝ) : ℂ) * slabPsi a₀ κ L j) ∧
        (1 ≤ j ∧ j ≤ (L : ℤ) →
          slabPsi a₀ κ L (j + 1) + slabPsi a₀ κ L (j - 1) =
            ((2 * Real.cosh κ : ℝ) : ℂ) * slabPsi a₀ κ L j)) ∧
      (∀ t : ℤ, ∀ v : Fin 4 → ℤ, xStep v ≤ 0 ∨ (L : ℤ) + 1 ≤ xStep v →
        liftWave ω ν₀ (slabPsi a₀ κ L) (t + 1) v + liftWave ω ν₀ (slabPsi a₀ κ L) (t - 1) v =
          2 * nbMean (liftWave ω ν₀ (slabPsi a₀ κ L) t) v) ∧
      (∀ t : ℤ, ∀ v : Fin 4 → ℤ, 1 ≤ xStep v ∧ xStep v ≤ (L : ℤ) →
        liftWave ω ν₁ (slabPsi a₀ κ L) (t + 1) v + liftWave ω ν₁ (slabPsi a₀ κ L) (t - 1) v =
          2 * nbMean (liftWave ω ν₁ (slabPsi a₀ κ L) t) v) ∧
      ‖tSlabAmp a₀ κ L‖ ^ 2 + ‖rSlab a₀ κ L‖ ^ 2 = 1 ∧
      ‖tSlabAmp a₀ κ L‖ ^ 2 = tunnellingT L κ a₀ ∧
      0 < tunnellingT L κ a₀ ∧ tunnellingT L κ a₀ < 1 ∧
      tunnellingT (L + 1) κ a₀ < tunnellingT L κ a₀ ∧
      (4 / (4 + C)) * Real.exp (-2 * κ * (L : ℝ)) ≤ ‖tSlabAmp a₀ κ L‖ ^ 2 ∧
      ‖tSlabAmp a₀ κ L‖ ^ 2 ≤
        (4 / (C * (1 - Real.exp (-2 * κ)) ^ 2)) * Real.exp (-2 * κ * (L : ℝ)) ∧
      (2 / Real.sqrt (4 + C)) * Real.exp (-κ * (L : ℝ)) ≤ ‖tSlabAmp a₀ κ L‖ ∧
      ‖tSlabAmp a₀ κ L‖ ≤
        (2 / (Real.sqrt C * (1 - Real.exp (-2 * κ)))) * Real.exp (-κ * (L : ℝ)) ∧
      Tendsto (fun N : ℕ => ‖tSlabAmp a₀ κ (N + 1)‖ / Real.exp (-κ * ((N + 1 : ℕ) : ℝ)))
        atTop (𝓝 (2 * Real.sinh κ * |Real.sin a₀| / (Real.cosh κ - Real.cos a₀)))) := by
  intro κ C
  have hks := kappaWalk_spec ν₁ ω hν₁ hforb
  have hκpos : 0 < κ := hks.1
  have hκrel : Real.cos ω = Real.cosh κ * Real.cos ν₁ := hks.2.1
  have hreg := slab_rule_regions ν₀ ν₁ a₀ ω hω_inc ha₀ hν₁ hforb L hL
  have hrat := slab_tunnelling_ratio a₀ κ hκpos ha₀ L hL
  have hbnd := slab_tunnelling_bounds a₀ κ hκpos ha₀ L hL
  refine ⟨⟨F_line_max ν₁ hν₁, fun a =>
      ⟨(below_band_iff ν₁ ω hν₁).2 hforb a, no_real_momentum_below_band ν₁ ω hν₁ hforb a⟩⟩,
    ⟨hκpos, hκrel, hks.2.2, kappaWalk_unique ν₁ ω hν₁ hforb⟩,
    ⟨fun φ => decayWave_obeys_rule ω κ ν₁ φ hκrel,
      fun A B φ => evanescentWave_obeys_rule A B ω κ ν₁ φ hκrel,
      fun κ' hκ' hr => decayWave_rule_determines_kappa ν₁ ω κ' hν₁ hforb hκ' hr,
      fun φ t u v hx hT => decayWave_step_ratio ω κ ν₁ φ t u v L hx hT⟩,
    ⟨fun j => slabPsi_recurrence a₀ κ hκpos ha₀ L hL j,
      hreg.1, hreg.2, hrat.2.1, hrat.2.2.1, hrat.2.2.2.1, hrat.2.2.2.2.1, hrat.2.2.2.2.2,
      hbnd.2.1, hbnd.2.2.1, hbnd.2.2.2.1, hbnd.2.2.2.2,
      slab_tunnelling_limit a₀ κ hκpos ha₀⟩⟩

end Reached.TunnellingOnTheWalk

#print axioms Reached.TunnellingOnTheWalk.tunnelling_on_the_walk
