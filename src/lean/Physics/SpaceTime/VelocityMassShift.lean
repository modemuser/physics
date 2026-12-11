import Mathlib
import Physics.PutIns
import Physics.SpaceTime.LeadingLorentzViolationOnTheWalk

/-!
# Velocity mass shift on the four-link walk carries `ν²` on every term

**Records:** CRY-913
**Shows:**
- **Exact quartic factorization (`delta4_velocity_factor`, `delta4_div_two_nu_sq`):** For any `n` with `n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1`, with `qDir n := n 0 ^ 2 * n 1 ^ 2 + n 1 ^ 2 * n 2 ^ 2 + n 2 ^ 2 * n 0 ^ 2` and `shiftPoly β γ n := -(β * γ) ^ 2 / 6 + (β * γ) ^ 3 * (n 0 * n 1 * n 2) - (β * γ) ^ 4 * qDir n / 6`:
- `Delta4 (ν * (β * γ) * n 0) (ν * (β * γ) * n 1) (ν * (β * γ) * n 2) ν = 2 * ν ^ 4 * shiftPoly β γ n`
- For `ν ≠ 0`: `Delta4 ... / (2 * ν ^ 2) = ν ^ 2 * shiftPoly β γ n`: second-order in speed (`β²`), every term carrying `ν²`, with the cubic handed term `(β * γ)^3 * n₀ n₁ n₂` vanishing on axes and coordinate planes (`n₀ * n₁ * n₂ = 0`).
- **Inferred mass dispersion rate & chained `O(ν⁴)` shift bound (`velocity_mass_shift_rate`, `inferred_mass_shift_identity`, `inferred_mass_shift_bound`, `inferred_mass_threshold`):** From `lorentz_violation_rate`: with `s = β * γ` (`γ = 1 / √(1 - β²)` for `|β| < 1`, so `1 + s² = γ²`) and `K = 1 + 2 * |s|` bounding all.
- `|ω ^ 2 - (ν ^ 2 * γ ^ 2 + 2 * ν ^ 4 * shiftPoly β γ n)| ≤ (55 / 576) * K ^ 6 * ν ^ 6`.
**Does not show:**
- Four-link dispersion relation `cos ω = F a b c ν` (`WalkOnLinksLaw`) evaluated at velocity parameter `s = β * γ` along unit spatial direction `n : Fin 3 → ℝ` (`n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1`), `(a, b, c) = (ν * s * n 0, ν * s * n 1, ν * s * n 2)` (with `s = β / √(1 - β²)` for `|β| < 1`).
- Fixed-`δ = 2/9` Koide sensitivity estimates (`320×`, `6e-12`, real-unit benchmarks in `CRY-783`) or comparison between inferred `mInf = √(ω² - |p|²)` and `ω / γ`.
**Rests on:** WalkDispersion3D
-/

namespace Physics.SpaceTime.VelocityMassShift

open Real Physics.PutIns
open Physics.SpaceTime.WalkOnLinksLaw
open Physics.SpaceTime.LeadingLorentzViolationOnTheWalk

/-- Cubic anisotropy direction polynomial `q(n) = n₀²n₁² + n₁²n₂² + n₂²n₀²`. -/
def qDir (n : Fin 3 → ℝ) : ℝ :=
  n 0 ^ 2 * n 1 ^ 2 + n 1 ^ 2 * n 2 ^ 2 + n 2 ^ 2 * n 0 ^ 2

/-- Dimensionless `CRY-783` velocity-shift profile `-β²γ²/6 + β³γ³ n₀n₁n₂ - β⁴γ⁴ q(n)/6`. -/
noncomputable def shiftPoly (β γ : ℝ) (n : Fin 3 → ℝ) : ℝ :=
  -(β * γ) ^ 2 / 6 + (β * γ) ^ 3 * (n 0 * n 1 * n 2) - (β * γ) ^ 4 * qDir n / 6

/-- Exact `ν⁴` factorization of `Delta4` along `(a, b, c) = (ν β γ) • n` (`‖n‖ = 1`). -/
theorem delta4_velocity_factor (β γ ν : ℝ) (n : Fin 3 → ℝ)
    (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    Delta4 (ν * (β * γ) * n 0) (ν * (β * γ) * n 1) (ν * (β * γ) * n 2) ν =
      2 * ν ^ 4 * shiftPoly β γ n := by
  unfold Delta4 shiftPoly qDir
  calc 2 * (ν * (β * γ) * n 0) * (ν * (β * γ) * n 1) * (ν * (β * γ) * n 2) * ν -
        ((ν * (β * γ) * n 0) ^ 2 * (ν * (β * γ) * n 1) ^ 2 +
         (ν * (β * γ) * n 1) ^ 2 * (ν * (β * γ) * n 2) ^ 2 +
         (ν * (β * γ) * n 2) ^ 2 * (ν * (β * γ) * n 0) ^ 2 +
         ν ^ 2 * ((ν * (β * γ) * n 0) ^ 2 + (ν * (β * γ) * n 1) ^ 2 + (ν * (β * γ) * n 2) ^ 2)) / 3
      = 2 * ν ^ 4 * ((β * γ) ^ 3 * (n 0 * n 1 * n 2) -
          (β * γ) ^ 4 * (n 0 ^ 2 * n 1 ^ 2 + n 1 ^ 2 * n 2 ^ 2 + n 2 ^ 2 * n 0 ^ 2) / 6 -
          (β * γ) ^ 2 * (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) / 6) := by ring
    _ = 2 * ν ^ 4 * (-(β * γ) ^ 2 / 6 + (β * γ) ^ 3 * (n 0 * n 1 * n 2) -
          (β * γ) ^ 4 * (n 0 ^ 2 * n 1 ^ 2 + n 1 ^ 2 * n 2 ^ 2 + n 2 ^ 2 * n 0 ^ 2) / 6) := by
        rw [hn]; ring

/-- Divided by `2 ν²`, the leading fractional mass shift is `ν² * shiftPoly β γ n` (every term carries `ν²`),
and the handed cubic term vanishes on any coordinate axis or plane (`n 0 * n 1 * n 2 = 0`). -/
theorem delta4_div_two_nu_sq {ν : ℝ} (hν : ν ≠ 0) (β γ : ℝ) (n : Fin 3 → ℝ)
    (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    Delta4 (ν * (β * γ) * n 0) (ν * (β * γ) * n 1) (ν * (β * γ) * n 2) ν / (2 * ν ^ 2) =
      ν ^ 2 * shiftPoly β γ n ∧
    (n 0 * n 1 * n 2 = 0 →
      Delta4 (ν * (β * γ) * n 0) (ν * (β * γ) * n 1) (ν * (β * γ) * n 2) ν / (2 * ν ^ 2) =
        ν ^ 2 * (-(β * γ) ^ 2 / 6 - (β * γ) ^ 4 * qDir n / 6)) := by
  rw [delta4_velocity_factor β γ ν n hn]
  refine ⟨?_, ?_⟩
  · field_simp [hν]
  · intro h0
    have hd : 2 * ν ^ 4 * shiftPoly β γ n / (2 * ν ^ 2) = ν ^ 2 * shiftPoly β γ n := by
      field_simp [hν]
    rw [hd]
    unfold shiftPoly
    rw [h0]
    ring

private lemma abs_sum_three_le_two {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    |n 0| + |n 1| + |n 2| ≤ 2 := by
  have hs : (|n 0| + |n 1| + |n 2|) ^ 2 ≤ 3 * (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) := by
    have h1 : (|n 0| - |n 1|) ^ 2 ≥ 0 := sq_nonneg _
    have h2 : (|n 1| - |n 2|) ^ 2 ≥ 0 := sq_nonneg _
    have h3 : (|n 2| - |n 0|) ^ 2 ≥ 0 := sq_nonneg _
    linarith [h1, h2, h3, sq_abs (n 0), sq_abs (n 1), sq_abs (n 2),
      show (|n 0| + |n 1| + |n 2|) ^ 2 = 3 * (|n 0| ^ 2 + |n 1| ^ 2 + |n 2| ^ 2) -
        ((|n 0| - |n 1|) ^ 2 + (|n 1| - |n 2|) ^ 2 + (|n 2| - |n 0|) ^ 2) by ring]
  rw [hn, mul_one] at hs
  by_contra h
  push Not at h
  nlinarith [abs_nonneg (n 0), abs_nonneg (n 1), abs_nonneg (n 2)]

/-- Dispersion expansion on the relativistic shell `(a, b, c) = (ν β γ) • n` (`γ = 1 / √(1 - β²)`):
`|ω^2 - (ν^2 γ^2 + 2 ν^4 shiftPoly β γ n)| ≤ (55 / 576) * (1 + 2 |β γ|)^6 * ν^6`. -/
theorem velocity_mass_shift_rate {β ν ω : ℝ} (hβ : |β| < 1) (hν0 : 0 ≤ ν)
    (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1)
    (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hK : ν * (1 + 2 * |β / √(1 - β ^ 2)|) ≤ 1)
    (hcos : WalkDispersion3D (F (ν * (β / √(1 - β ^ 2)) * n 0)
      (ν * (β / √(1 - β ^ 2)) * n 1) (ν * (β / √(1 - β ^ 2)) * n 2) ν) ω) :
    let γ := 1 / √(1 - β ^ 2)
    let s := β * γ
    |ω ^ 2 - (ν ^ 2 * γ ^ 2 + 2 * ν ^ 4 * shiftPoly β γ n)| ≤
      (55 / 576 : ℝ) * (1 + 2 * |s|) ^ 6 * ν ^ 6 := by
  intro γ s
  have h1β : 0 < 1 - β ^ 2 := by
    have hlt := abs_lt.mp hβ
    nlinarith
  have hs_eq : s = β / √(1 - β ^ 2) := by simp [s, γ, div_eq_mul_inv]
  have hγ_sq : 1 + s ^ 2 = γ ^ 2 := by
    have hsq : √(1 - β ^ 2) ^ 2 = 1 - β ^ 2 := sq_sqrt h1β.le
    simp only [s, γ]
    field_simp [(sqrt_pos.mpr h1β).ne']
    rw [hsq]; ring
  set ε := ν * (1 + 2 * |s|)
  have hε0 : 0 ≤ ε := mul_nonneg hν0 (by positivity)
  have hε1 : ε ≤ 1 := by simpa [ε, hs_eq] using hK
  have hn_sum := abs_sum_three_le_two hn
  have hpi : ∀ u1 u2 u3 : ℝ, |u1| = 1 → |u2| = 1 → |u3| = 1 →
      |u1 * (ν * s * n 0) + u2 * (ν * s * n 1) + u3 * (ν * s * n 2) - ν| ≤ ε := by
    intro u1 u2 u3 hu1 hu2 hu3
    have hle : |u1 * (ν * s * n 0) + u2 * (ν * s * n 1) + u3 * (ν * s * n 2) - ν| ≤
        |u1 * (ν * s * n 0)| + |u2 * (ν * s * n 1)| + |u3 * (ν * s * n 2)| + |ν| := by
      calc |u1 * (ν * s * n 0) + u2 * (ν * s * n 1) + u3 * (ν * s * n 2) - ν|
          ≤ |u1 * (ν * s * n 0) + u2 * (ν * s * n 1) + u3 * (ν * s * n 2)| + |ν| := abs_sub _ _
        _ ≤ |u1 * (ν * s * n 0) + u2 * (ν * s * n 1)| + |u3 * (ν * s * n 2)| + |ν| := by
            gcongr; exact abs_add_le _ _
        _ ≤ _ := by gcongr; exact abs_add_le _ _
    simp only [abs_mul, hu1, hu2, hu3, one_mul, abs_of_nonneg hν0] at hle
    have hsum : ν * |s| * |n 0| + ν * |s| * |n 1| + ν * |s| * |n 2| + ν ≤ ε := by
      have : ν * |s| * |n 0| + ν * |s| * |n 1| + ν * |s| * |n 2| =
          ν * |s| * (|n 0| + |n 1| + |n 2|) := by ring
      nlinarith [mul_nonneg hν0 (abs_nonneg s)]
    linarith
  have hp1 : |p1 (ν * s * n 0) (ν * s * n 1) (ν * s * n 2) ν| ≤ ε := by
    unfold p1
    have h := hpi 1 1 1 (by simp) (by simp) (by simp)
    convert h using 2; ring
  have hp2 : |p2 (ν * s * n 0) (ν * s * n 1) (ν * s * n 2) ν| ≤ ε := by
    unfold p2
    have h := hpi 1 (-1) (-1) (by simp) (by norm_num) (by norm_num)
    convert h using 2; ring
  have hp3 : |p3 (ν * s * n 0) (ν * s * n 1) (ν * s * n 2) ν| ≤ ε := by
    unfold p3
    have h := hpi (-1) 1 (-1) (by norm_num) (by simp) (by norm_num)
    convert h using 2; ring
  have hp4 : |p4 (ν * s * n 0) (ν * s * n 1) (ν * s * n 2) ν| ≤ ε := by
    unfold p4
    have h := hpi (-1) (-1) 1 (by norm_num) (by norm_num) (by simp)
    convert h using 2; ring
  have hr := lorentz_violation_rate (ν * s * n 0) (ν * s * n 1) (ν * s * n 2) ν ε ω
    hε0 hε1 hω0 hω1 (by simpa [WalkDispersion3D, hs_eq] using hcos) hp1 hp2 hp3 hp4
  have hnorm : ν ^ 2 + ((ν * s * n 0) ^ 2 + (ν * s * n 1) ^ 2 + (ν * s * n 2) ^ 2) =
      ν ^ 2 * γ ^ 2 := by
    have hp : (ν * s * n 0) ^ 2 + (ν * s * n 1) ^ 2 + (ν * s * n 2) ^ 2 =
        ν ^ 2 * s ^ 2 * (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) := by ring
    rw [hp, hn, mul_one, ← hγ_sq]
    ring
  rw [hnorm, delta4_velocity_factor β γ ν n hn] at hr
  have hpow6 : (55 / 576 : ℝ) * ε ^ 6 = (55 / 576 : ℝ) * (1 + 2 * |s|) ^ 6 * ν ^ 6 := by
    simp only [ε]; ring
  rw [show ω ^ 2 - (ν ^ 2 * γ ^ 2 + 2 * ν ^ 4 * shiftPoly β γ n) =
      ω ^ 2 - ν ^ 2 * γ ^ 2 - 2 * ν ^ 4 * shiftPoly β γ n by ring]
  linarith [hr, hpow6]

/-- Algebraic factorization identity for the fractional inferred mass shift
`(√(ω^2 - (ν * (β * γ))^2) - ν) / ν` around `ν² * shiftPoly β γ n` (exact equality; see
`inferred_mass_shift_bound` for the chained `O(ν^4)` inequality). -/
theorem inferred_mass_shift_identity {ν ω : ℝ} (hν : 0 < ν) (β γ : ℝ) (n : Fin 3 → ℝ)
    (hm : (ν * (β * γ)) ^ 2 ≤ ω ^ 2) :
    let s := β * γ
    let mInf := √(ω ^ 2 - (ν * s) ^ 2)
    (mInf - ν) / ν - ν ^ 2 * shiftPoly β γ n =
      ((ω ^ 2 - (ν ^ 2 * (1 + s ^ 2) + 2 * ν ^ 4 * shiftPoly β γ n)) -
        ν ^ 3 * shiftPoly β γ n * (mInf - ν)) / (ν * (mInf + ν)) := by
  intro s mInf
  have hm0 : 0 ≤ mInf := sqrt_nonneg _
  have hm_sq : mInf ^ 2 = ω ^ 2 - (ν * s) ^ 2 := sq_sqrt (sub_nonneg.mpr hm)
  have hden : ν * (mInf + ν) ≠ 0 := mul_ne_zero hν.ne' (by linarith)
  field_simp [hν.ne', hden]
  calc (mInf - ν - ν ^ 3 * shiftPoly β γ n) * (mInf + ν)
      = mInf ^ 2 - ν ^ 2 - ν ^ 3 * shiftPoly β γ n * (mInf + ν) := by ring
    _ = ω ^ 2 - (ν * s) ^ 2 - ν ^ 2 - ν ^ 3 * shiftPoly β γ n * (mInf + ν) := by rw [hm_sq]
    _ = ω ^ 2 - ν ^ 2 * (1 + s ^ 2 + ν ^ 2 * shiftPoly β γ n * 2) -
          ν ^ 3 * (mInf - ν) * shiftPoly β γ n := by ring

/-- Explicit small-`ν` threshold ensuring `(ν * (β * γ)) ^ 2 ≤ ω ^ 2` along the walk dispersion shell. -/
theorem inferred_mass_threshold {β ν ω : ℝ} (hβ : |β| < 1) (hν : 0 ≤ ν) (n : Fin 3 → ℝ)
    (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hs_small : ν * (1 + 2 * |β / √(1 - β ^ 2)|) ≤ 1)
    (hcos : WalkDispersion3D (F (ν * (β / √(1 - β ^ 2)) * n 0) (ν * (β / √(1 - β ^ 2)) * n 1)
      (ν * (β / √(1 - β ^ 2)) * n 2) ν) ω)
    (hsmall : (2 * |shiftPoly β (1 / √(1 - β ^ 2)) n| +
        (55 / 576 : ℝ) * (1 + 2 * |β / √(1 - β ^ 2)|) ^ 6 * ν ^ 2) * ν ^ 2 ≤ 1) :
    (ν * (β * (1 / √(1 - β ^ 2)))) ^ 2 ≤ ω ^ 2 := by
  set γ := 1 / √(1 - β ^ 2)
  set s := β * γ
  have hβsq : β ^ 2 < 1 := by
    have ha : |β| ^ 2 < 1 := by nlinarith [abs_nonneg β]
    simpa [sq_abs] using ha
  have hden_pos : 0 < √(1 - β ^ 2) := sqrt_pos.mpr (by linarith)
  have hden_sq : √(1 - β ^ 2) ^ 2 = 1 - β ^ 2 := sq_sqrt (by linarith)
  have hγ_sq : 1 + s ^ 2 = γ ^ 2 := by
    have hs' : s = β / √(1 - β ^ 2) := by simp [s, γ, div_eq_mul_inv]
    rw [hs', div_pow, hden_sq]
    have hγ' : γ ^ 2 = 1 / (1 - β ^ 2) := by simp [γ, one_div, inv_pow, hden_sq]
    rw [hγ']
    field_simp [show 1 - β ^ 2 ≠ 0 by linarith]
    ring
  have hs_eq : β / √(1 - β ^ 2) = s := by simp [s, γ, div_eq_mul_inv]
  have hr := velocity_mass_shift_rate hβ hν n hn hω0 hω1 hs_small hcos
  dsimp only at hr
  change |ω ^ 2 - (ν ^ 2 * γ ^ 2 + 2 * ν ^ 4 * shiftPoly β γ n)| ≤
      (55 / 576 : ℝ) * (1 + 2 * |s|) ^ 6 * ν ^ 6 at hr
  rw [hs_eq] at hsmall
  have hsub := (abs_le.mp hr).1
  have habs_sp : -|shiftPoly β γ n| ≤ shiftPoly β γ n := neg_abs_le _
  have hsp2 : -2 * ν ^ 4 * |shiftPoly β γ n| ≤ 2 * ν ^ 4 * shiftPoly β γ n := by
    nlinarith [pow_nonneg hν 4]
  have hle_diff : ω ^ 2 - ν ^ 2 * (1 + s ^ 2) ≥
      -((2 * |shiftPoly β γ n| + (55 / 576 : ℝ) * (1 + 2 * |s|) ^ 6 * ν ^ 2) * ν ^ 4) := by
    rw [hγ_sq]
    linarith [hsub, hsp2, show ν ^ 6 = ν ^ 2 * ν ^ 4 by ring]
  have hnu_bound : (2 * |shiftPoly β γ n| + (55 / 576 : ℝ) * (1 + 2 * |s|) ^ 6 * ν ^ 2) * ν ^ 4 ≤
      ν ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hsmall (pow_nonneg hν 2)
    simpa [mul_assoc, show ν ^ 2 * ν ^ 2 = ν ^ 4 by ring] using h1
  nlinarith [show ν ^ 2 * (1 + s ^ 2) = ν ^ 2 + (ν * s) ^ 2 by ring]

/-- **Chained `O(ν⁴)` inferred mass shift bound (`HL-43.2`, `CRY-783`):**
For any on-shell walk state obeying `velocity_mass_shift_rate` with `(ν * s)² ≤ ω²` and `ν > 0`,
`|(√(ω² - (ν s)²) - ν) / ν - ν² * shiftPoly β γ n| ≤ C(β, n, ν) * ν⁴` explicitly. -/
theorem inferred_mass_shift_bound {β ν ω : ℝ} (hβ : |β| < 1) (hν : 0 < ν) (n : Fin 3 → ℝ)
    (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hs_small : ν * (1 + 2 * |β / √(1 - β ^ 2)|) ≤ 1)
    (hcos : WalkDispersion3D (F (ν * (β / √(1 - β ^ 2)) * n 0) (ν * (β / √(1 - β ^ 2)) * n 1)
      (ν * (β / √(1 - β ^ 2)) * n 2) ν) ω)
    (hm : (ν * (β * (1 / √(1 - β ^ 2)))) ^ 2 ≤ ω ^ 2) :
    let γ := 1 / √(1 - β ^ 2)
    let s := β * γ
    let K := 1 + 2 * |s|
    let mInf := √(ω ^ 2 - (ν * s) ^ 2)
    |(mInf - ν) / ν - ν ^ 2 * shiftPoly β γ n| ≤
      ((55 / 576 : ℝ) * K ^ 6 +
        |shiftPoly β γ n| * (2 * |shiftPoly β γ n| + (55 / 576 : ℝ) * K ^ 6 * ν ^ 2)) * ν ^ 4 := by
  intro γ s K mInf
  have hβsq : β ^ 2 < 1 := by
    have ha : |β| ^ 2 < 1 := by nlinarith [abs_nonneg β]
    simpa [sq_abs] using ha
  have hden_sq : √(1 - β ^ 2) ^ 2 = 1 - β ^ 2 := sq_sqrt (by linarith)
  have hγ_sq : 1 + s ^ 2 = γ ^ 2 := by
    have hs' : s = β / √(1 - β ^ 2) := by simp [s, γ, div_eq_mul_inv]
    rw [hs', div_pow, hden_sq]
    have hγ' : γ ^ 2 = 1 / (1 - β ^ 2) := by simp [γ, one_div, inv_pow, hden_sq]
    rw [hγ']
    field_simp [show 1 - β ^ 2 ≠ 0 by linarith]
    ring
  have hr := velocity_mass_shift_rate hβ hν.le n hn hω0 hω1 hs_small hcos
  dsimp only at hr
  change |ω ^ 2 - (ν ^ 2 * γ ^ 2 + 2 * ν ^ 4 * shiftPoly β γ n)| ≤
      (55 / 576 : ℝ) * (1 + 2 * |s|) ^ 6 * ν ^ 6 at hr
  have hr' : |ω ^ 2 - (ν ^ 2 * (1 + s ^ 2) + 2 * ν ^ 4 * shiftPoly β γ n)| ≤
      (55 / 576 : ℝ) * K ^ 6 * ν ^ 6 := by
    simpa only [← hγ_sq, K] using hr
  have hid := inferred_mass_shift_identity hν β γ n hm
  dsimp only at hid
  change (mInf - ν) / ν - ν ^ 2 * shiftPoly β γ n = _ at hid
  have hm0 : 0 ≤ mInf := sqrt_nonneg _
  have hden_ge : ν ≤ mInf + ν := le_add_of_nonneg_left hm0
  have hden_pos : 0 < mInf + ν := by linarith
  have hν2_pos : 0 < ν ^ 2 := pow_pos hν 2
  have hprod_ge : ν ^ 2 ≤ ν * (mInf + ν) := by nlinarith
  have hprod_pos : 0 < ν * (mInf + ν) := by positivity
  have hm_sq : mInf ^ 2 = ω ^ 2 - (ν * s) ^ 2 := sq_sqrt (sub_nonneg.mpr hm)
  have hdiff_ω : |ω ^ 2 - ν ^ 2 * (1 + s ^ 2)| ≤
      (2 * |shiftPoly β γ n| + (55 / 576 : ℝ) * K ^ 6 * ν ^ 2) * ν ^ 4 := by
    have hsplit : ω ^ 2 - ν ^ 2 * (1 + s ^ 2) =
        (ω ^ 2 - (ν ^ 2 * (1 + s ^ 2) + 2 * ν ^ 4 * shiftPoly β γ n)) +
          2 * ν ^ 4 * shiftPoly β γ n := by ring
    rw [hsplit]
    calc |(ω ^ 2 - (ν ^ 2 * (1 + s ^ 2) + 2 * ν ^ 4 * shiftPoly β γ n)) +
            2 * ν ^ 4 * shiftPoly β γ n|
        ≤ |ω ^ 2 - (ν ^ 2 * (1 + s ^ 2) + 2 * ν ^ 4 * shiftPoly β γ n)| +
            |2 * ν ^ 4 * shiftPoly β γ n| := abs_add_le _ _
      _ ≤ (55 / 576 : ℝ) * K ^ 6 * ν ^ 6 + 2 * ν ^ 4 * |shiftPoly β γ n| := by
            gcongr
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_nonneg (pow_nonneg hν.le 4)]
      _ = (2 * |shiftPoly β γ n| + (55 / 576 : ℝ) * K ^ 6 * ν ^ 2) * ν ^ 4 := by ring
  have hm_diff : |mInf - ν| = |ω ^ 2 - ν ^ 2 * (1 + s ^ 2)| / (mInf + ν) := by
    have heq : (mInf - ν) * (mInf + ν) = ω ^ 2 - ν ^ 2 * (1 + s ^ 2) := by
      calc (mInf - ν) * (mInf + ν) = mInf ^ 2 - ν ^ 2 := by ring
        _ = ω ^ 2 - (ν * s) ^ 2 - ν ^ 2 := by rw [hm_sq]
        _ = ω ^ 2 - ν ^ 2 * (1 + s ^ 2) := by ring
    rw [← heq, abs_mul, abs_of_pos hden_pos, mul_div_cancel_right₀ _ hden_pos.ne']
  have hden_sq_ge : ν ^ 2 ≤ (mInf + ν) ^ 2 := by nlinarith
  have hterm1 : |ω ^ 2 - (ν ^ 2 * (1 + s ^ 2) + 2 * ν ^ 4 * shiftPoly β γ n)| / (ν * (mInf + ν)) ≤
      (55 / 576 : ℝ) * K ^ 6 * ν ^ 4 := by
    calc |ω ^ 2 - (ν ^ 2 * (1 + s ^ 2) + 2 * ν ^ 4 * shiftPoly β γ n)| / (ν * (mInf + ν))
        ≤ ((55 / 576 : ℝ) * K ^ 6 * ν ^ 6) / ν ^ 2 :=
            div_le_div₀ (by positivity) hr' hν2_pos hprod_ge
      _ = (55 / 576 : ℝ) * K ^ 6 * ν ^ 4 := by
            field_simp [hν.ne']
  have hterm2 : |ν ^ 3 * shiftPoly β γ n * (mInf - ν)| / (ν * (mInf + ν)) ≤
      |shiftPoly β γ n| * (2 * |shiftPoly β γ n| + (55 / 576 : ℝ) * K ^ 6 * ν ^ 2) * ν ^ 4 := by
    have hnum_eq : |ν ^ 3 * shiftPoly β γ n * (mInf - ν)| / (ν * (mInf + ν)) =
        ν ^ 2 * |shiftPoly β γ n| * (|ω ^ 2 - ν ^ 2 * (1 + s ^ 2)| / (mInf + ν) ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos hν 3), hm_diff]
      field_simp [hν.ne', hden_pos.ne']
    have hq_le : |ω ^ 2 - ν ^ 2 * (1 + s ^ 2)| / (mInf + ν) ^ 2 ≤
        (2 * |shiftPoly β γ n| + (55 / 576 : ℝ) * K ^ 6 * ν ^ 2) * ν ^ 2 := by
      calc |ω ^ 2 - ν ^ 2 * (1 + s ^ 2)| / (mInf + ν) ^ 2
          ≤ ((2 * |shiftPoly β γ n| + (55 / 576 : ℝ) * K ^ 6 * ν ^ 2) * ν ^ 4) / ν ^ 2 :=
              div_le_div₀ (by positivity) hdiff_ω hν2_pos hden_sq_ge
        _ = (2 * |shiftPoly β γ n| + (55 / 576 : ℝ) * K ^ 6 * ν ^ 2) * ν ^ 2 := by
              field_simp [hν.ne']
    rw [hnum_eq]
    calc ν ^ 2 * |shiftPoly β γ n| * (|ω ^ 2 - ν ^ 2 * (1 + s ^ 2)| / (mInf + ν) ^ 2)
        ≤ ν ^ 2 * |shiftPoly β γ n| *
            ((2 * |shiftPoly β γ n| + (55 / 576 : ℝ) * K ^ 6 * ν ^ 2) * ν ^ 2) := by gcongr
      _ = |shiftPoly β γ n| * (2 * |shiftPoly β γ n| + (55 / 576 : ℝ) * K ^ 6 * ν ^ 2) * ν ^ 4 := by
            ring
  rw [hid, abs_div, abs_of_pos hprod_pos]
  calc |ω ^ 2 - (ν ^ 2 * (1 + s ^ 2) + 2 * ν ^ 4 * shiftPoly β γ n) -
          ν ^ 3 * shiftPoly β γ n * (mInf - ν)| / (ν * (mInf + ν))
      ≤ (|ω ^ 2 - (ν ^ 2 * (1 + s ^ 2) + 2 * ν ^ 4 * shiftPoly β γ n)| +
          |ν ^ 3 * shiftPoly β γ n * (mInf - ν)|) / (ν * (mInf + ν)) := by
            gcongr; exact abs_sub _ _
    _ = |ω ^ 2 - (ν ^ 2 * (1 + s ^ 2) + 2 * ν ^ 4 * shiftPoly β γ n)| / (ν * (mInf + ν)) +
          |ν ^ 3 * shiftPoly β γ n * (mInf - ν)| / (ν * (mInf + ν)) := by ring
    _ ≤ (55 / 576 : ℝ) * K ^ 6 * ν ^ 4 +
          |shiftPoly β γ n| * (2 * |shiftPoly β γ n| + (55 / 576 : ℝ) * K ^ 6 * ν ^ 2) * ν ^ 4 :=
            add_le_add hterm1 hterm2
    _ = ((55 / 576 : ℝ) * K ^ 6 +
          |shiftPoly β γ n| * (2 * |shiftPoly β γ n| + (55 / 576 : ℝ) * K ^ 6 * ν ^ 2)) * ν ^ 4 := by
            ring

#print axioms delta4_velocity_factor
#print axioms delta4_div_two_nu_sq
#print axioms velocity_mass_shift_rate
#print axioms inferred_mass_shift_identity
#print axioms inferred_mass_threshold
#print axioms inferred_mass_shift_bound

end Physics.SpaceTime.VelocityMassShift
