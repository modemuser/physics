import TopDown.Statics.Light.LightBending

/-!
# The two shares of one node: the elementary identities of paper II (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-116, STA-010, STA-011, STA-012, STA-043
**Shows:**
- Formalises top-down statements including clock_bondi, geometric_mean, log_shares, potential_rapidity, clock_first_order, run_total.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Dynamics.Field.Shares

open Real TopDown.Statics.Light.LightBending

/-- **The clock is Bondi's `k²`.** -/
theorem clock_bondi {v : ℝ} (hv : 1 + v ≠ 0) : ((1 - v) / 2) / ((1 + v) / 2) = (1 - v) / (1 + v) := by
  field_simp

/-- **The geometric mean of the shares** is `1/γ`: second order in `v`. -/
theorem geometric_mean (v : ℝ) : 2 * √(((1 - v) / 2) * ((1 + v) / 2)) = √(1 - v ^ 2) := by
  have h : ((1 - v) / 2) * ((1 + v) / 2) = (1 - v ^ 2) / 2 ^ 2 := by ring
  rw [h, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by norm_num)]
  ring

/-- The difference of the logarithms is the logarithm of the clock. -/
theorem log_shares {α ω : ℝ} (hα : 0 < α) (hω : 0 < ω) : log α - log ω = log (α / ω) :=
  (Real.log_div hα.ne' hω.ne').symm

/-- **The potential is twice a rapidity.** With `v = tanh θ`, `ln((1 − v)/(1 + v)) = −2θ`. -/
theorem potential_rapidity (θ : ℝ) : log ((1 - tanh θ) / (1 + tanh θ)) = -2 * θ := by
  have hc := Real.cosh_pos θ
  have key : (1 - tanh θ) / (1 + tanh θ) = exp (-(2 * θ)) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have h1 : 1 - sinh θ / cosh θ = exp (-θ) / cosh θ := by
      rw [← Real.cosh_sub_sinh]; field_simp
    have h2 : 1 + sinh θ / cosh θ = exp θ / cosh θ := by
      rw [← Real.cosh_add_sinh]; field_simp
    rw [h1, h2, div_div_div_cancel_right₀ hc.ne', ← Real.exp_sub]
    congr 1; ring
  rw [key, Real.log_exp]; ring

/-- The clock to first order, with the exact remainder. -/
theorem clock_first_order {U : ℝ} (h : 1 + U / 2 ≠ 0) :
    (1 - U / 2) / (1 + U / 2) = 1 - U + (U ^ 2 / 2) / (1 + U / 2) := by
  rw [div_eq_iff h, add_mul, div_mul_cancel₀ _ h]; ring

/-- **The run is a law.** The chances of `j` bits and then a tick add up to `1`. -/
theorem run_total {α ω : ℝ} (hα : 0 < α) (hω : 0 ≤ ω) (h : α + ω = 1) :
    HasSum (fun j : ℕ => ω ^ j * α) 1 := by
  have h1 : ω < 1 := by linarith
  have hs := (hasSum_geometric_of_lt_one hω h1).mul_right α
  have e : (1 - ω)⁻¹ * α = 1 := by
    rw [show 1 - ω = α by linarith]; exact inv_mul_cancel₀ hα.ne'
  rwa [e] at hs

/-- **The clock is a run.** The mean number of bits before the next tick is `ω/α`. -/
theorem run_mean {α ω : ℝ} (hα : 0 < α) (hω : 0 ≤ ω) (h : α + ω = 1) :
    HasSum (fun j : ℕ => (j : ℝ) * ω ^ j * α) (ω / α) := by
  have h1 : ‖ω‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hω]; linarith
  have hs := (hasSum_coe_mul_geometric_of_norm_lt_one h1).mul_right α
  have e : ω / (1 - ω) ^ 2 * α = ω / α := by
    rw [show 1 - ω = α by linarith]; field_simp
  rwa [e] at hs

/-- The ruler `(1 + U/2)²` is `1 + U` to first order: weight `1`. -/
theorem ruler_weight : HasDerivAt (fun U : ℝ => (1 + U / 2) ^ 2) 1 0 := by
  have h : HasDerivAt (fun U : ℝ => 1 + U / 2) (1 / 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).div_const 2).const_add 1
  have := h.fun_pow 2
  convert this using 1
  norm_num

/-- Read as a volume the ruler would be `(1 + U/2)^(2/3)`: `1 + U/3` to first order, weight `1/3`. -/
theorem volume_weight : HasDerivAt (fun U : ℝ => (1 + U / 2) ^ ((2 : ℝ) / 3)) (1 / 3) 0 := by
  have h : HasDerivAt (fun U : ℝ => 1 + U / 2) (1 / 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).div_const 2).const_add 1
  have := h.rpow_const (p := (2 : ℝ) / 3) (Or.inl (by norm_num))
  convert this using 1
  norm_num

/-- **With the volume reading light would bend by `8M/3b`**, a third short of `4M/b`. -/
theorem bending_volume_reading {k b M : ℝ} (hk : 0 < k) (hb : 0 < b) :
    deflection1 1 (1 / 3) (Erel 0) k b M = 8 * M / (3 * b) := by
  have hE := Erel_hasDerivAt 0 hk
  have hv := Erel_vGroup_pos 0 hk
  obtain ⟨hph, hg⟩ := Erel_zero_speeds hk
  rw [bending_weighted 1 (1 / 3) hk hb hv hE, hph, hg]
  field_simp; ring

end TopDown.Dynamics.Field.Shares
