import Mathlib
import Physics.SpaceTime.WalkLawRates

/-!
# The dispersion `cos ω = (1/4) Σ cos pᵢ` from the rule in time, on the model's lattice

**Records:** CRY-089, CRY-585
**Shows:**
- On the lattice `Z^4` (places `Fin 4 → ℤ`, eight neighbours `v ± e_i`), for real plane waves `w(v) = cos(Σ Pᵢ vᵢ + φ)` (and sine):
- `mean_cos_wave`, `mean_sin_wave`: the neighbour mean `(1/8) Σ_i (w(v+e_i) + w(v-e_i))` is `((1/4) Σ cos Pᵢ) · w(v)`; `mean_cos_wave_F`: with `Pᵢ = pᵢ(a,b,c,ν)` the factor is `WalkOnLinksLaw.F a b c ν`.
- `separable_recurrence`: if `p(t, v) = T(t) w(v)` obeys the rule in time `p(t+1) + p(t-1) = 2 · mean p(t)` for all `t`, `v`, and `w` is not identically zero, then `T(t+1) + T(t-1) = 2 F_P T(t)`.
- `wave_obeys_rule`, `travelling_obeys_rule`, `sin_wave_obeys_rule`: if `cos ω = F_P` then `cos(ω t) w(v)`, `sin(ω t) w(v)` and `cos(ω t - Σ Pᵢ vᵢ)` obey the rule in time. So a wave with link momenta `P` turns by `ω` a tick exactly when `cos ω = (1/4) Σ cos Pᵢ`.
- `phase_unique`: if `cos(ω t)` solves the recurrence of item 2 for all `t`, then `cos ω = F_P` (`dispersion_iff` combines 2, 3, 4).
**Does not show:**
- The periodic box `Fin 4 → ZMod n` (plane waves there need `Pᵢ` multiples of `2π/n` and glue through `ZMod.val`; so `chain rule in time` is not applied to a plane-wave state here: the rule `Rule` is stated by hand with the same shape); The six frozen bands of the full link-amount step (the rule in time is for the place.
**Rests on:** WalkDispersion1D, WalkDispersion3D
-/

namespace Physics.SpaceTime.DispersionFromRule

open Real Finset Physics.SpaceTime.WalkOnLinksLaw

/-- Unit step on `Z^4`. -/
def e (i : Fin 4) : Fin 4 → ℤ := Pi.single i 1

/-- Mean over the eight neighbours. -/
noncomputable def nbMean (g : (Fin 4 → ℤ) → ℝ) (v : Fin 4 → ℤ) : ℝ :=
  (1 / 8 : ℝ) * ∑ i : Fin 4, (g (v + e i) + g (v - e i))

/-- The factor `(1/4) Σ cos Pᵢ`. -/
noncomputable def FP (P : Fin 4 → ℝ) : ℝ := (∑ i : Fin 4, cos (P i)) / 4

/-- Phase of a plane wave. -/
noncomputable def arg (P : Fin 4 → ℝ) (φ : ℝ) (v : Fin 4 → ℤ) : ℝ :=
  ∑ i : Fin 4, P i * (v i : ℝ) + φ

lemma arg_add (P : Fin 4 → ℝ) (φ : ℝ) (v : Fin 4 → ℤ) (j : Fin 4) :
    arg P φ (v + e j) = arg P φ v + P j := by
  unfold arg e
  simp only [Fin.sum_univ_four, Pi.add_apply, Pi.single_apply]
  fin_cases j <;> simp <;> ring

lemma arg_sub (P : Fin 4 → ℝ) (φ : ℝ) (v : Fin 4 → ℤ) (j : Fin 4) :
    arg P φ (v - e j) = arg P φ v - P j := by
  unfold arg e
  simp only [Fin.sum_univ_four, Pi.sub_apply, Pi.single_apply]
  fin_cases j <;> simp <;> ring

/-- The real plane waves. -/
noncomputable def cw (P : Fin 4 → ℝ) (φ : ℝ) (v : Fin 4 → ℤ) : ℝ := cos (arg P φ v)
noncomputable def sw (P : Fin 4 → ℝ) (φ : ℝ) (v : Fin 4 → ℤ) : ℝ := sin (arg P φ v)

/-- 1. Mean of a cosine plane wave. -/
theorem mean_cos_wave (P : Fin 4 → ℝ) (φ : ℝ) (v : Fin 4 → ℤ) :
    nbMean (cw P φ) v = FP P * cw P φ v := by
  unfold nbMean FP cw
  simp only [arg_add, arg_sub, Fin.sum_univ_four, Real.cos_add, Real.cos_sub]
  ring

/-- 1. Mean of a sine plane wave. -/
theorem mean_sin_wave (P : Fin 4 → ℝ) (φ : ℝ) (v : Fin 4 → ℤ) :
    nbMean (sw P φ) v = FP P * sw P φ v := by
  unfold nbMean FP sw
  simp only [arg_add, arg_sub, Fin.sum_univ_four, Real.sin_add, Real.sin_sub]
  ring

/-- The four link momenta of the walk. -/
def Pw (a b c ν : ℝ) : Fin 4 → ℝ := ![p1 a b c ν, p2 a b c ν, p3 a b c ν, p4 a b c ν]

lemma FP_Pw (a b c ν : ℝ) : FP (Pw a b c ν) = F a b c ν := by
  unfold FP F Pw
  simp [Fin.sum_univ_four]

theorem mean_cos_wave_F (a b c ν φ : ℝ) (v : Fin 4 → ℤ) :
    nbMean (cw (Pw a b c ν) φ) v = F a b c ν * cw (Pw a b c ν) φ v := by
  rw [mean_cos_wave, FP_Pw]

/-- The rule in time for a space-time amount `p : ℤ → place → ℝ`. -/
def Rule (p : ℤ → (Fin 4 → ℤ) → ℝ) : Prop :=
  ∀ t v, p (t + 1) v + p (t - 1) v = 2 * nbMean (p t) v

lemma nbMean_smul (T : ℝ) (g : (Fin 4 → ℤ) → ℝ) (v : Fin 4 → ℤ) :
    nbMean (fun u => T * g u) v = T * nbMean g v := by
  unfold nbMean
  simp only [← mul_add, ← Finset.mul_sum]
  ring

/-- 2. Separable solutions give the three-term recurrence. -/
theorem separable_recurrence (P : Fin 4 → ℝ) (φ : ℝ) (T : ℤ → ℝ)
    (hnz : ∃ v, cw P φ v ≠ 0)
    (hr : Rule (fun t v => T t * cw P φ v)) (t : ℤ) :
    T (t + 1) + T (t - 1) = 2 * FP P * T t := by
  obtain ⟨v, hv⟩ := hnz
  have h := hr t v
  simp only [nbMean_smul, mean_cos_wave] at h
  apply mul_right_cancel₀ hv
  linarith

/-- 3. The dispersion: `cos ω = F_P` gives solutions `cos(ω t) · w(v)`. -/
theorem wave_obeys_rule (P : Fin 4 → ℝ) (φ ω : ℝ) (h : cos ω = FP P) :
    Rule (fun t v => cos (ω * t) * cw P φ v) := by
  intro t v
  simp only [nbMean_smul, mean_cos_wave]
  have : cos (ω * ((t + 1 : ℤ) : ℝ)) + cos (ω * ((t - 1 : ℤ) : ℝ)) = 2 * cos ω * cos (ω * t) := by
    push_cast
    rw [show ω * ((t:ℝ) + 1) = ω * t + ω by ring, show ω * ((t:ℝ) - 1) = ω * t - ω by ring,
      Real.cos_add, Real.cos_sub]; ring
  rw [← h]
  linear_combination (cw P φ v) * this

theorem sin_wave_obeys_rule (P : Fin 4 → ℝ) (φ ω : ℝ) (h : cos ω = FP P) :
    Rule (fun t v => sin (ω * t) * cw P φ v) := by
  intro t v
  simp only [nbMean_smul, mean_cos_wave]
  have : sin (ω * ((t + 1 : ℤ) : ℝ)) + sin (ω * ((t - 1 : ℤ) : ℝ)) = 2 * cos ω * sin (ω * t) := by
    push_cast
    rw [show ω * ((t:ℝ) + 1) = ω * t + ω by ring, show ω * ((t:ℝ) - 1) = ω * t - ω by ring,
      Real.sin_add, Real.sin_sub]; ring
  rw [← h]
  linear_combination (cw P φ v) * this

/-- 3. The travelling wave `cos(ω t - Σ Pᵢ vᵢ)`. -/
theorem travelling_obeys_rule (P : Fin 4 → ℝ) (ω : ℝ) (h : cos ω = FP P) :
    Rule (fun t v => cos (ω * t - ∑ i : Fin 4, P i * (v i : ℝ))) := by
  have hc : FP (fun i => - P i) = FP P := by simp [FP]
  have key : ∀ (t : ℝ) v, cos (ω * t - ∑ i : Fin 4, P i * (v i : ℝ)) =
      cw (fun i => - P i) (ω * t) v := by
    intro t v
    unfold cw arg
    congr 1
    simp [sub_eq_add_neg, add_comm]
  intro t v
  simp only [key]
  rw [mean_cos_wave, hc, ← h]
  unfold cw
  have hx : ∀ s : ℝ, arg (fun i => - P i) s v = arg (fun i => - P i) 0 v + s := by
    intro s; unfold arg; ring
  push_cast
  rw [show ω * ((t:ℝ) + 1) = ω * t + ω by ring, show ω * ((t:ℝ) - 1) = ω * t - ω by ring,
    hx (ω * t + ω), hx (ω * t - ω), hx (ω * t),
    show arg (fun i => -P i) 0 v + (ω * t + ω) = (arg (fun i => -P i) 0 v + ω * t) + ω by ring,
    show arg (fun i => -P i) 0 v + (ω * t - ω) = (arg (fun i => -P i) 0 v + ω * t) - ω by ring,
    Real.cos_add, Real.cos_sub]
  ring

/-- 4. Uniqueness of the phase per tick. -/
theorem phase_unique (P : Fin 4 → ℝ) (ω : ℝ)
    (h : ∀ t : ℤ, cos (ω * ((t + 1 : ℤ) : ℝ)) + cos (ω * ((t - 1 : ℤ) : ℝ)) =
      2 * FP P * cos (ω * t)) : cos ω = FP P := by
  have := h 0
  simp [Real.cos_neg] at this
  linarith

/-- 2 to 4 together: for a separable cosine wave with `T = cos(ω t)`, the rule in time holds
iff `cos ω = F_P` (given a place where the wave does not vanish). -/
theorem dispersion_iff (P : Fin 4 → ℝ) (φ ω : ℝ) (hnz : ∃ v, cw P φ v ≠ 0) :
    Rule (fun t v => cos (ω * t) * cw P φ v) ↔ cos ω = FP P := by
  constructor
  · intro hr
    apply phase_unique
    intro t
    exact separable_recurrence P φ (fun t => cos (ω * t)) hnz hr t
  · exact wave_obeys_rule P φ ω

/-- 5. Einstein's relation, to `(2/5) ε⁴`, for a wave obeying the rule in time. -/
theorem einstein_to_rate (a b c ν ε ω φ : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hnz : ∃ v, cw (Pw a b c ν) φ v ≠ 0)
    (hr : Rule (fun t v => cos (ω * t) * cw (Pw a b c ν) φ v))
    (h1 : |p1 a b c ν| ≤ ε) (h2 : |p2 a b c ν| ≤ ε) (h3 : |p3 a b c ν| ≤ ε)
    (h4 : |p4 a b c ν| ≤ ε) :
    |ω ^ 2 - (ν ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2))| ≤ 2 / 5 * ε ^ 4 := by
  have hc := (dispersion_iff (Pw a b c ν) φ ω hnz).1 hr
  rw [FP_Pw] at hc
  exact Physics.SpaceTime.WalkLawRates.rate a b c ν ε ω hε0 hε1 hω0 hω1 hc h1 h2 h3 h4

end Physics.SpaceTime.DispersionFromRule
