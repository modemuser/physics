import Mathlib
import TopDown.Body.MassOnNet
import TopDown.Dynamics.Body.OwnValues

/-!
# The wave's law from its link amounts (box BOD-016) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-016
**Shows:**
- `hop_back`: at a place where `φ ≠ 0`, `w (op e) · w e = 1` (the hop back undoes the hop; not assumed, it follows from the net).
- `wave_link`: the rule at a place with `φ x ≠ 0` is, link by link, `z·w e·A e = g·S − u·A (op e)`, `g = 2cos θ/q`, `S = Σ A`, `u = e^{iθ}`.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Body.MassOnNetWave

open Complex TopDown.Body.MassOnNet

variable {P κ : Type*} [Fintype κ]

/-- A plane wave: `A e · z^t · φ x` on the link of direction `e` arriving at `x` at tick `t`. -/
def planeWave (A : κ → ℂ) (z : ℂ) (φ : P → ℂ) (e : κ) (x : P) (t : ℕ) : ℂ :=
  A e * z ^ t * φ x

/-- Amounts `a` obey the body's rule at the place `x` at every tick: what leaves `x` in direction
`e` arrives at `step x e` a tick later, and is `turned` of what arrived at `x`, read on the link of
direction `e`, on which what arrived came the other way, `op e`. -/
def ObeysRuleAt (q θ : ℝ) (step : P → κ → P) (op : κ → κ) (a : κ → P → ℕ → ℂ) (x : P) : Prop :=
  ∀ t e, a e (step x e) (t + 1) = turned q θ (fun f => a f x t) (op e)

omit [Fintype κ] in
/-- **The hop back undoes the hop**, at a place where the phase is not nothing. -/
theorem hop_back (step : P → κ → P) (op : κ → κ) (hback : ∀ x e, step (step x e) (op e) = x)
    (φ : P → ℂ) (w : κ → ℂ) (hφ : ∀ x e, φ (step x e) = w e * φ x) (x : P) (hx : φ x ≠ 0)
    (e : κ) : w (op e) * w e = 1 := by
  have h : φ x = w (op e) * (w e * φ x) := by
    rw [← hφ, ← hφ, hback]
  have h2 : (w (op e) * w e) * φ x = 1 * φ x := by rw [one_mul, mul_assoc, ← h]
  exact mul_right_cancel₀ hx h2

/-- **The rule on a plane wave, link by link.** -/
theorem wave_link (q θ : ℝ) (step : P → κ → P) (op : κ → κ) (A : κ → ℂ) (z : ℂ) (φ : P → ℂ)
    (w : κ → ℂ) (hφ : ∀ x e, φ (step x e) = w e * φ x) (x : P) (hx : φ x ≠ 0)
    (hr : ObeysRuleAt q θ step op (planeWave A z φ) x) (e : κ) :
    z * w e * A e =
      ((2 * Real.cos θ / q : ℝ) : ℂ) * ∑ f, A f - exp (θ * I) * A (op e) := by
  have h := hr 0 e
  simp only [planeWave, turned, hφ, pow_zero, mul_one, zero_add, pow_one] at h
  rw [← Finset.sum_mul] at h
  apply mul_right_cancel₀ hx
  linear_combination h

/-- **Each direction**: `(z² − u²)·A e = g·S·(z·w (op e) − u)`. -/
theorem wave_each (q θ : ℝ) (step : P → κ → P) (op : κ → κ) (hop : ∀ e, op (op e) = e)
    (hback : ∀ x e, step (step x e) (op e) = x)
    (A : κ → ℂ) (z : ℂ) (φ : P → ℂ) (w : κ → ℂ) (hφ : ∀ x e, φ (step x e) = w e * φ x)
    (x : P) (hx : φ x ≠ 0) (hr : ObeysRuleAt q θ step op (planeWave A z φ) x) (e : κ) :
    (z ^ 2 - exp (θ * I) ^ 2) * A e =
      ((2 * Real.cos θ / q : ℝ) : ℂ) * (∑ f, A f) * (z * w (op e) - exp (θ * I)) := by
  have h1 := wave_link q θ step op A z φ w hφ x hx hr e
  have h2 := wave_link q θ step op A z φ w hφ x hx hr (op e)
  rw [hop] at h2
  have hw := hop_back step op hback φ w hφ x hx e
  linear_combination (z * w (op e)) * h1 - exp (θ * I) * h2 - z ^ 2 * A e * hw

/-- **A wave whose sum is nothing** has, on every direction, `(z² − u²)·A e = 0`. -/
theorem wave_sum_zero (q θ : ℝ) (step : P → κ → P) (op : κ → κ) (hop : ∀ e, op (op e) = e)
    (hback : ∀ x e, step (step x e) (op e) = x)
    (A : κ → ℂ) (z : ℂ) (φ : P → ℂ) (w : κ → ℂ) (hφ : ∀ x e, φ (step x e) = w e * φ x)
    (x : P) (hx : φ x ≠ 0) (hr : ObeysRuleAt q θ step op (planeWave A z φ) x)
    (hS : ∑ f, A f = 0) (e : κ) :
    (z ^ 2 - exp (θ * I) ^ 2) * A e = 0 := by
  rw [wave_each q θ step op hop hback A z φ w hφ x hx hr e, hS]; ring

/-- **The parent's premise, derived.** With `q` the number of links, `u = e^{iθ}` and
`C = (1/q)·Σ_e w e`: if the wave's sum is not nothing, `z² − u² = (u + 1/u)·(z·C − u)`. -/
theorem wave_premise (q θ : ℝ) (hq : (Fintype.card κ : ℝ) = q)
    (step : P → κ → P) (op : κ → κ) (hop : ∀ e, op (op e) = e)
    (hback : ∀ x e, step (step x e) (op e) = x)
    (A : κ → ℂ) (z : ℂ) (φ : P → ℂ) (w : κ → ℂ) (hφ : ∀ x e, φ (step x e) = w e * φ x)
    (x : P) (hx : φ x ≠ 0) (hr : ObeysRuleAt q θ step op (planeWave A z φ) x)
    (hS : ∑ f, A f ≠ 0) :
    z ^ 2 - exp (θ * I) ^ 2 =
      (exp (θ * I) + 1 / exp (θ * I)) * (z * ((q : ℂ)⁻¹ * ∑ e, w e) - exp (θ * I)) := by
  set u := exp (θ * I) with hu
  set S := ∑ f, A f with hSdef
  set g : ℂ := ((2 * Real.cos θ / q : ℝ) : ℂ) with hg
  have he := wave_each q θ step op hop hback A z φ w hφ x hx hr
  -- sum over the directions
  have hsum : (z ^ 2 - u ^ 2) * S = g * S * (z * ∑ e, w (op e) - (q : ℂ) * u) := by
    rw [hSdef, Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun e _ => he e)]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    have : ((Fintype.card κ : ℕ) : ℂ) = (q : ℂ) := by exact_mod_cast hq
    rw [this]
  have hswap : ∑ e, w (op e) = ∑ e, w e :=
    Fintype.sum_equiv (Function.Involutive.toPerm op hop) _ _ (fun _ => rfl)
  rw [hswap] at hsum
  have hcanc : z ^ 2 - u ^ 2 = g * (z * ∑ e, w e - (q : ℂ) * u) := by
    apply mul_right_cancel₀ hS
    linear_combination hsum
  -- q is not nothing: the sum is not nothing, so there is a link
  have hne : Nonempty κ := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    exact hS (by rw [hSdef]; exact Finset.sum_of_isEmpty _)
  have hq0 : (q : ℂ) ≠ 0 := by
    rw [← hq]; exact_mod_cast Fintype.card_ne_zero
  -- 2 cos θ = u + 1/u
  have hcos : (2 * (Real.cos θ : ℂ)) = u + 1 / u := by
    rw [TopDown.Dynamics.Body.OwnValues.two_cos_exp θ, hu, one_div, ← Complex.exp_neg]
  rw [hcanc, hg, ← hcos]
  push_cast
  field_simp

/-- **The law of the wave**, the parent's `turned_law` now from the link amounts:
`z² − (u + 1/u)·C·z + 1 = 0`, that is `z + 1/z = 2·cos θ·C` when `z ≠ 0`. -/
theorem wave_law (q θ : ℝ) (hq : (Fintype.card κ : ℝ) = q)
    (step : P → κ → P) (op : κ → κ) (hop : ∀ e, op (op e) = e)
    (hback : ∀ x e, step (step x e) (op e) = x)
    (A : κ → ℂ) (z : ℂ) (φ : P → ℂ) (w : κ → ℂ) (hφ : ∀ x e, φ (step x e) = w e * φ x)
    (x : P) (hx : φ x ≠ 0) (hr : ObeysRuleAt q θ step op (planeWave A z φ) x)
    (hS : ∑ f, A f ≠ 0) :
    z ^ 2 - (exp (θ * I) + 1 / exp (θ * I)) * ((q : ℂ)⁻¹ * ∑ e, w e) * z + 1 = 0 :=
  turned_law z (exp (θ * I)) _ (Complex.exp_ne_zero _)
    (wave_premise q θ hq step op hop hback A z φ w hφ x hx hr hS)

/-- **`C` is the mean of the cosines.** If the hop factor is `e^{i k_e}` with `k` changing sign on
the opposite link, `Σ_e w e = Σ_e cos k_e`. -/
theorem mean_hop_cos (op : κ → κ) (hop : ∀ e, op (op e) = e) (k : κ → ℝ)
    (hk : ∀ e, k (op e) = -k e) :
    ∑ e, exp (k e * I) = ∑ e, (Real.cos (k e) : ℂ) := by
  have hswap : ∑ e, exp (k (op e) * I) = ∑ e, exp (k e * I) :=
    Fintype.sum_equiv (Function.Involutive.toPerm op hop) _ _ (fun _ => rfl)
  have h2 : ∑ e, 2 * (Real.cos (k e) : ℂ) =
      ∑ e, exp (k e * I) + ∑ e, exp (k (op e) * I) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [TopDown.Dynamics.Body.OwnValues.two_cos_exp, hk]; push_cast; ring_nf
  rw [hswap, ← Finset.mul_sum] at h2
  linear_combination -h2 / 2

end TopDown.Body.MassOnNetWave
