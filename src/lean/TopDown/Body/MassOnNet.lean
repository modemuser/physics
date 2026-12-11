import Mathlib
import TopDown.Dynamics.Body.MassLaw

/-!
# Scattering with a turn: the body on every line at once (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-014, BOD-016, BOD-026
**Shows:**
- Formalises top-down statements including turned_zero, turned_two_links, keeps_squares, turned_keeps_squares, turned_law.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Body.MassOnNet

open Complex

/-- Scattering with a turn. -/
noncomputable def turned {κ : Type*} [Fintype κ] (q θ : ℝ) (f : κ → ℂ) (e : κ) : ℂ :=
  ((2 * Real.cos θ / q : ℝ) : ℂ) * ∑ e, f e - exp (θ * I) * f e

/-- **Without a turn it is R1.** -/
theorem turned_zero {κ : Type*} [Fintype κ] (q : ℝ) (f : κ → ℂ) (e : κ) :
    turned q 0 f e = ((2 / q : ℝ) : ℂ) * ∑ e, f e - f e := by
  unfold turned; simp

/-- **On one line it is the turn of the walk**: on with `cos θ`, back with `−i·sin θ`. -/
theorem turned_two_links (θ : ℝ) (a b : ℂ) :
    ((2 * Real.cos θ / 2 : ℝ) : ℂ) * (a + b) - exp (θ * I) * a =
      (Real.cos θ : ℂ) * b - I * (Real.sin θ : ℂ) * a := by
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  push_cast; ring

/-- **A rule `g·(sum) − u·(own)` keeps the sum of squares** when `u` has size one and
`q·g² = 2·g·Re u`. -/
theorem keeps_squares {κ : Type*} [Fintype κ] (f : κ → ℂ) (u : ℂ) (g q : ℝ)
    (hcard : (Fintype.card κ : ℝ) = q) (hu : normSq u = 1) (hg : q * g ^ 2 = 2 * g * u.re) :
    ∑ e, normSq ((g : ℂ) * ∑ e, f e - u * f e) = ∑ e, normSq (f e) := by
  set S := ∑ e, f e with hS
  have h1 : ∀ e, normSq ((g : ℂ) * S - u * f e) =
      g ^ 2 * normSq S + normSq (f e) - 2 * g * (S * (starRingEnd ℂ) u * (starRingEnd ℂ) (f e)).re := by
    intro e
    have h : ((g : ℂ) * S * ((starRingEnd ℂ) u * (starRingEnd ℂ) (f e))).re =
        g * (S * (starRingEnd ℂ) u * (starRingEnd ℂ) (f e)).re := by
      rw [mul_assoc (g : ℂ), ← mul_assoc S, re_ofReal_mul]
    rw [normSq_sub, normSq_mul, normSq_mul, hu, normSq_ofReal, one_mul, map_mul, h]
    ring
  simp only [h1]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hcard, ← Finset.mul_sum, ← re_sum, ← Finset.mul_sum,
    ← map_sum (starRingEnd ℂ) f Finset.univ, ← hS]
  have h2 : (S * (starRingEnd ℂ) u * (starRingEnd ℂ) S).re = normSq S * u.re := by
    have : S * (starRingEnd ℂ) u * (starRingEnd ℂ) S = (normSq S : ℂ) * (starRingEnd ℂ) u := by
      rw [mul_right_comm, mul_conj]
    rw [this, re_ofReal_mul, conj_re]
  rw [h2]
  linear_combination (normSq S) * hg

/-- **Scattering with a turn keeps the sum of squares.** -/
theorem turned_keeps_squares {κ : Type*} [Fintype κ] (f : κ → ℂ) (q θ : ℝ) (hq : q ≠ 0)
    (hcard : (Fintype.card κ : ℝ) = q) :
    ∑ e, normSq (turned q θ f e) = ∑ e, normSq (f e) := by
  unfold turned
  refine keeps_squares f (exp (θ * I)) (2 * Real.cos θ / q) q hcard ?_ ?_
  · rw [normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]
  · rw [exp_ofReal_mul_I_re]; field_simp

/-- **The law of a wave.** `u = e^{iθ}`, `z` the wave's phase a tick, `C` the mean over the
lines of `cos(k·d)`. From the links' amounts (by hand): `z² − u² = (u + 1/u)·(z·C − u)`.
Then `z² − (u + 1/u)·C·z + 1 = 0`: `z + 1/z = 2·cos θ·C`. -/
theorem turned_law (z u C : ℂ) (hu : u ≠ 0) (h : z ^ 2 - u ^ 2 = (u + 1 / u) * (z * C - u)) :
    z ^ 2 - (u + 1 / u) * C * z + 1 = 0 := by
  have hinv : 1 / u * u = 1 := by field_simp
  linear_combination h - hinv

end TopDown.Body.MassOnNet
