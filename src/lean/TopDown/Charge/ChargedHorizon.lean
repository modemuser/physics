import Mathlib

/-!
# The wall of a charged body in the two tables (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** MAT-013
**Shows:**
- Formalises top-down statements including wall_where_product, wall_where, wall_radius, wall_tables, wall_potential, inside_is_mirror_charged.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Charge.ChargedHorizon

/-- **Where the wall is.** Where the ruler is not nothing, the clock is nothing exactly where the
two fields multiply to one. -/
theorem wall_where_product (up um L : ℝ) (hL : L ≠ 0) :
    (1 - up * um) / L = 0 ↔ up * um = 1 := by
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · linarith
    · exact absurd h hL
  · intro h; left; linarith

/-- **The wall sits at `r = s/2`.** With `u± = (M ± Q)/2r`, the fields multiply to one exactly
where `r² = (M² − Q²)/4`; for `r, s > 0` that is `r = s/2`. -/
theorem wall_where (M Q r s : ℝ) (hr : 0 < r) (hs : 0 < s) (hss : s ^ 2 = M ^ 2 - Q ^ 2) :
    ((M + Q) / (2 * r) * ((M - Q) / (2 * r)) = 1 ↔ r ^ 2 = (M ^ 2 - Q ^ 2) / 4) ∧
      ((M + Q) / (2 * r) * ((M - Q) / (2 * r)) = 1 ↔ r = s / 2) := by
  have hr0 : r ≠ 0 := hr.ne'
  have e : (M + Q) / (2 * r) * ((M - Q) / (2 * r)) = (M ^ 2 - Q ^ 2) / (4 * r ^ 2) := by
    field_simp; ring
  have h1 : ((M + Q) / (2 * r) * ((M - Q) / (2 * r)) = 1 ↔ r ^ 2 = (M ^ 2 - Q ^ 2) / 4) := by
    rw [e, div_eq_one_iff_eq (by positivity)]
    constructor <;> intro h <;> linarith
  refine ⟨h1, ?_⟩
  rw [h1, ← hss]
  constructor
  · intro h
    have : (r - s / 2) * (r + s / 2) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · nlinarith
  · intro h; rw [h]; ring

/-- **The wall's radius.** At `r = s/2` the radius `r·L` is `M + s`, the textbook's outer wall. -/
theorem wall_radius (M Q s : ℝ) (hs : s ≠ 0) (hss : s ^ 2 = M ^ 2 - Q ^ 2) :
    s / 2 * ((1 + (M + Q) / (2 * (s / 2))) * (1 + (M - Q) / (2 * (s / 2)))) = M + s := by
  field_simp
  nlinarith [hss]

/-- **At the wall the two tables are each other turned inside out.** If `u₊u₋ = 1`, then
`u₋ = 1/u₊`, the minus table's bits and ticks are the plus table's over `u₊` (ticks with a minus),
and the two clocks are equal and opposite, so their mean is nothing. -/
theorem wall_tables (up um : ℝ) (hw : up * um = 1) (h1 : 1 + up ≠ 0) :
    um = 1 / up ∧
      (1 + um) / 2 = ((1 + up) / 2) / up ∧ (1 - um) / 2 = -((1 - up) / 2) / up ∧
      (1 - um) / (1 + um) = -((1 - up) / (1 + up)) ∧
      ((1 - up) / (1 + up) + (1 - um) / (1 + um)) / 2 = 0 := by
  have hup : up ≠ 0 := by rintro rfl; simp at hw
  have hum : um = 1 / up := by field_simp; linarith
  have h2 : up + 1 ≠ 0 := by rwa [add_comm] at h1
  subst hum
  refine ⟨rfl, by field_simp; ring, by field_simp; ring, ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring

/-- **The potential at the wall** is `Q/(M + s)`: `(u₊ − u₋)/L` at `r = s/2`. -/
theorem wall_potential (M Q s : ℝ) (hs : s ≠ 0) (hMs : M + s ≠ 0) (hss : s ^ 2 = M ^ 2 - Q ^ 2) :
    ((M + Q) / (2 * (s / 2)) - (M - Q) / (2 * (s / 2))) /
        ((1 + (M + Q) / (2 * (s / 2))) * (1 + (M - Q) / (2 * (s / 2)))) = Q / (M + s) := by
  have hL : (1 + (M + Q) / (2 * (s / 2))) * (1 + (M - Q) / (2 * (s / 2))) = 2 * (M + s) / s := by
    field_simp; nlinarith [hss]
  rw [hL]
  field_simp
  ring

/-- **The inside is the outside in a mirror, with charge.** `r' = (s/2)²/r` sends `u₊` to `1/u₋`
and `u₋` to `1/u₊`; the radius `r·L` is kept (the inside is as large as the outside) and the
clock `N` goes to `−N`. -/
theorem inside_is_mirror_charged (M Q r s : ℝ) (hr : r ≠ 0) (hp : M + Q ≠ 0) (hm : M - Q ≠ 0)
    (hss : s ^ 2 = M ^ 2 - Q ^ 2) (h1 : 1 + (M + Q) / (2 * r) ≠ 0) (h2 : 1 + (M - Q) / (2 * r) ≠ 0) :
    let up := (M + Q) / (2 * r)
    let um := (M - Q) / (2 * r)
    let r' := (s / 2) ^ 2 / r
    (M + Q) / (2 * r') = 1 / um ∧ (M - Q) / (2 * r') = 1 / up ∧
      r' * ((1 + (M + Q) / (2 * r')) * (1 + (M - Q) / (2 * r'))) = r * ((1 + up) * (1 + um)) ∧
      (1 - (M + Q) / (2 * r') * ((M - Q) / (2 * r'))) /
          ((1 + (M + Q) / (2 * r')) * (1 + (M - Q) / (2 * r'))) =
        -((1 - up * um) / ((1 + up) * (1 + um))) := by
  intro up um r'
  have hs2 : (s / 2) ^ 2 = (M + Q) * (M - Q) / 4 := by rw [div_pow, hss]; ring
  have hr' : r' = (M + Q) * (M - Q) / (4 * r) := by
    show (s / 2) ^ 2 / r = _
    rw [hs2]; field_simp
  have hupne : up ≠ 0 := div_ne_zero hp (mul_ne_zero two_ne_zero hr)
  have humne : um ≠ 0 := div_ne_zero hm (mul_ne_zero two_ne_zero hr)
  have ep : (M + Q) / (2 * r') = 1 / um := by
    rw [hr']; show _ = 1 / ((M - Q) / (2 * r)); field_simp; ring
  have em : (M - Q) / (2 * r') = 1 / up := by
    rw [hr']; show _ = 1 / ((M + Q) / (2 * r)); field_simp; ring
  have hprod : up * um = (M + Q) * (M - Q) / (4 * r ^ 2) := by
    show (M + Q) / (2 * r) * ((M - Q) / (2 * r)) = _; field_simp; ring
  have hr'2 : r' = r * (up * um) := by rw [hr', hprod]; field_simp
  have h1' : 1 + up ≠ 0 := h1
  have h2' : 1 + um ≠ 0 := h2
  have h1'' : up + 1 ≠ 0 := by rwa [add_comm] at h1'
  have h2'' : um + 1 ≠ 0 := by rwa [add_comm] at h2'
  refine ⟨ep, em, ?_, ?_⟩
  · rw [ep, em, hr'2]; field_simp; ring
  · rw [ep, em]; field_simp; ring

/-- With no charge (`Q = 0`, `s = M`) the turn-inside-out is the one of `Membrane`:
`r' = (M/2)²/r` sends `u = M/2r` to `1/u`, and `r'(1 + 1/u)² = r(1 + u)²`. -/
theorem inside_is_mirror_neutral (M r : ℝ) (hr : r ≠ 0) (hM : M ≠ 0) :
    M / (2 * ((M / 2) ^ 2 / r)) = 1 / (M / (2 * r)) ∧
      (M / 2) ^ 2 / r * (1 + 1 / (M / (2 * r))) ^ 2 = r * (1 + M / (2 * r)) ^ 2 := by
  constructor
  · field_simp
  · field_simp; ring

/-- **The wall's area**, counted with the ruler: `4π (r·L)²` at `r = s/2` is `4π(M + s)²`. -/
theorem wall_area (M Q s : ℝ) (hs : s ≠ 0) (hss : s ^ 2 = M ^ 2 - Q ^ 2) :
    4 * Real.pi * (s / 2 * ((1 + (M + Q) / (2 * (s / 2))) * (1 + (M - Q) / (2 * (s / 2))))) ^ 2 =
      4 * Real.pi * (M + s) ^ 2 := by
  rw [wall_radius M Q s hs hss]

/-- Half the slope, in the radius `R`, of the textbook clock squared `1 − 2M/R + Q²/R²`
(`ChargedBody.rn_clock`) is `(MR − Q²)/R³`. -/
theorem half_slope_clock_sq (M Q R : ℝ) (hR : R ≠ 0) :
    HasDerivAt (fun x : ℝ => (1 - 2 * M / x + Q ^ 2 / x ^ 2) / 2) ((M * R - Q ^ 2) / R ^ 3) R := by
  have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-(R ^ 2)⁻¹) R := hasDerivAt_inv hR
  have hinv2 : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-(2 * R) / (R ^ 2) ^ 2) R := by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * R) R := by
      simpa using hasDerivAt_pow 2 R
    exact hsq.inv (pow_ne_zero 2 hR)
  have h := (((hasDerivAt_const R (1 : ℝ)).sub (hinv.const_mul (2 * M))).add
    (hinv2.const_mul (Q ^ 2))).div_const 2
  convert h using 1
  · funext x; simp only [Pi.add_apply, Pi.sub_apply]; ring
  · field_simp; ring

/-- **The pull at the charged wall.** `(MR − Q²)/R³` at `R = M + s` is `κ = s/(M + s)²`. -/
theorem wall_pull_charged (M Q s : ℝ) (hMs : M + s ≠ 0) (hss : s ^ 2 = M ^ 2 - Q ^ 2) :
    (M * (M + s) - Q ^ 2) / (M + s) ^ 3 = s / (M + s) ^ 2 := by
  have : M * (M + s) - Q ^ 2 = s * (M + s) := by nlinarith [hss]
  rw [this]
  field_simp

/-- With no charge the pull is `1/(4M)`, as in `Membrane.wall_pull`. -/
theorem wall_pull_neutral (M : ℝ) (hM : M ≠ 0) : M / (M + M) ^ 2 = 1 / (4 * M) := by
  field_simp
  ring

/-- **Smarr's sum with charge.** The pull times the area over `4π`, plus the potential at the
wall times the charge, is the mass. -/
theorem smarr_charged (M Q s : ℝ) (hMs : M + s ≠ 0) (hss : s ^ 2 = M ^ 2 - Q ^ 2) :
    s / (M + s) ^ 2 * (4 * Real.pi * (M + s) ^ 2) / (4 * Real.pi) + Q / (M + s) * Q = M := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  nlinarith [hss]

/-- **The first law at the charged wall.** If `s² = M² − Q²` is kept to first order
(`s ds = M dM − Q dQ`) and the area `4π(M + s)²` changes by `8π(M + s)(dM + ds)`, then
`dM = κ/(8π)·dA + Φ_H dQ`. -/
theorem first_law_charged (M Q s dM dQ ds dA : ℝ) (hMs : M + s ≠ 0)
    (hd : s * ds = M * dM - Q * dQ) (hA : dA = 8 * Real.pi * (M + s) * (dM + ds)) :
    dM = s / (M + s) ^ 2 / (8 * Real.pi) * dA + Q / (M + s) * dQ := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  have e : s / (M + s) ^ 2 / (8 * Real.pi) * (8 * Real.pi * (M + s) * (dM + ds)) + Q / (M + s) * dQ
      = (s * (dM + ds) + Q * dQ) / (M + s) := by
    field_simp
  rw [hA, e, eq_div_iff hMs]
  linear_combination (-1 : ℝ) * hd

/-- **No wall when charge equals mass.** With `Q = M` (so `s = 0`, `u₋ = 0`) the clock
`(1 − u₊u₋)/L` is positive at every `r > 0` for `M ≥ 0`. -/
theorem no_wall_when_balanced (M r : ℝ) (hM : 0 ≤ M) (hr : 0 < r) :
    0 < (1 - (M + M) / (2 * r) * ((M - M) / (2 * r))) /
      ((1 + (M + M) / (2 * r)) * (1 + (M - M) / (2 * r))) := by
  have hup : 0 ≤ (M + M) / (2 * r) := by positivity
  rw [sub_self, zero_div, mul_zero, sub_zero, add_zero, mul_one]
  positivity

/-- **Charge shrinks the wall.** For `|Q| ≤ M`, `s ≥ 0`, `s² = M² − Q²`: the wall's coordinate
radius `s/2` is at most `M/2`, and equal to it exactly when `Q = 0`. -/
theorem charge_shrinks_the_wall (M Q s : ℝ) (hQ : |Q| ≤ M) (hs : 0 ≤ s)
    (hss : s ^ 2 = M ^ 2 - Q ^ 2) :
    s / 2 ≤ M / 2 ∧ (s / 2 = M / 2 ↔ Q = 0) := by
  have hM : 0 ≤ M := le_trans (abs_nonneg Q) hQ
  have hle : s ≤ M := by nlinarith [sq_nonneg Q]
  refine ⟨by linarith, ?_⟩
  constructor
  · intro h
    have : s = M := by linarith
    subst this
    have : Q ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  · intro h
    subst h
    have : s ^ 2 = M ^ 2 := by rw [hss]; ring
    have : s = M := by nlinarith
    rw [this]

end TopDown.Charge.ChargedHorizon
