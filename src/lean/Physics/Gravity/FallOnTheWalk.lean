import Mathlib
import Physics.E8.Basic
import Physics.PutIns

/-!
# The fall on the walk

**Records:** CRY-1241
**Shows:**
- `walk_fall_speed_sq`: if `cos w = cos m * cos q`, `w = m * r`, `0 < m * r`, `m * r < π`, and `v = cos m * sin q / sin w`, then `v^2 = 1 - (sin m)^2 / (sin (m * r))^2`.
- `walk_fall_limit_einstein`: for any fixed `r > 0`, as `m → 0⁺`, `1 - (sin m)^2 / (sin (m * r))^2 → 1 - 1 / r^2`.
- `walk_fall_turnback`: for `0 < m < π / 2`, at `m * r = π - m` we have `1 - (sin m)^2 / (sin (m * r))^2 = 0`.
- `walk_fall_max_speed`: for `0 < m < π / 2` and `0 < m * r < π`, `1 - (sin m)^2 / (sin (m * r))^2 ≤ (cos m)^2`, with equality when `m * r = π / 2`.
**Does not show:**
- The two rules formulated as the place-dependent step `H = {N, W} / 2` keeping the far frequency `E = N * w` constant (`w = m * (N_0 / N) = m * r` for fall from rest at `N_0`).
- The walk's mass shell `cos w = cos m * cos q` and group speed `v = cos m * sin q / sin w`.
- The 3D body-diagonal dispersion, wave-packet propagation, or derivation of `H = {N, W} / 2` from the lattice.
**Rests on:** WalkDispersion1D, WalkGroupSpeed1D
-/

namespace Physics.Gravity.FallOnTheWalk

open Filter Topology Physics.PutIns

theorem walk_fall_speed_sq {m q r v : ℝ}
    (hpos : 0 < m * r) (hlt : m * r < Real.pi)
    (hshell : WalkDispersion1D m q (m * r))
    (hv : WalkGroupSpeed1D m q (m * r) v) :
    v ^ 2 = 1 - (Real.sin m) ^ 2 / (Real.sin (m * r)) ^ 2 := by
  have hsin_pos : 0 < Real.sin (m * r) := Real.sin_pos_of_pos_of_lt_pi hpos hlt
  have hsin_ne : Real.sin (m * r) ≠ 0 := hsin_pos.ne'
  have h1 : (Real.cos m) ^ 2 * (Real.sin q) ^ 2 = (Real.sin (m * r)) ^ 2 - (Real.sin m) ^ 2 := by
    have hsq1 : (Real.sin q) ^ 2 = 1 - (Real.cos q) ^ 2 := Real.sin_sq q
    have hsq2 : (Real.cos (m * r)) ^ 2 = (Real.cos m) ^ 2 * (Real.cos q) ^ 2 := by
      rw [hshell]; ring
    have hsq3 : (Real.sin (m * r)) ^ 2 = 1 - (Real.cos (m * r)) ^ 2 := Real.sin_sq (m * r)
    have hsq4 : (Real.sin m) ^ 2 = 1 - (Real.cos m) ^ 2 := Real.sin_sq m
    nlinarith
  rw [hv, div_pow, mul_pow, h1]
  field_simp

theorem walk_fall_limit_einstein {r : ℝ} (hr : 0 < r) :
    Tendsto (fun m : ℝ => 1 - (Real.sin m) ^ 2 / (Real.sin (m * r)) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 - 1 / r ^ 2)) := by
  have hsin1 : Tendsto (fun m : ℝ => Real.sin m / m) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := (Real.hasDerivAt_sin 0).tendsto_slope_zero_right
    simpa [Real.sin_zero, Real.cos_zero, div_eq_inv_mul] using h
  have hmul : Tendsto (fun m : ℝ => m * r) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun m : ℝ => m * r) (𝓝 (0 : ℝ)) (𝓝 (0 * r)) :=
        tendsto_id.mul_const r
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with m hm
      exact mul_pos hm hr
  have hsin2 : Tendsto (fun m : ℝ => Real.sin (m * r) / (m * r)) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    hsin1.comp hmul
  have hratio : Tendsto (fun m : ℝ => (Real.sin m / m) / (Real.sin (m * r) / (m * r)) * (1 / r))
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 1) * (1 / r))) :=
    ((hsin1.div hsin2 (by norm_num)).mul_const (1 / r))
  have heq : ∀ᶠ m in 𝓝[>] (0 : ℝ),
      1 - (Real.sin m) ^ 2 / (Real.sin (m * r)) ^ 2 =
        1 - ((Real.sin m / m) / (Real.sin (m * r) / (m * r)) * (1 / r)) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with m hm
    have hm0 : m ≠ 0 := hm.ne'
    have hr0 : r ≠ 0 := hr.ne'
    congr 1
    field_simp
  rw [tendsto_congr' heq]
  have hsq : Tendsto (fun m : ℝ =>
      1 - ((Real.sin m / m) / (Real.sin (m * r) / (m * r)) * (1 / r)) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 - ((1 / 1) * (1 / r)) ^ 2)) :=
    tendsto_const_nhds.sub (hratio.pow 2)
  convert hsq using 2
  ring

theorem walk_fall_turnback {m r : ℝ} (hm0 : 0 < m) (hm_pi : m < Real.pi / 2)
    (hturn : m * r = Real.pi - m) :
    1 - (Real.sin m) ^ 2 / (Real.sin (m * r)) ^ 2 = 0 := by
  have hsin_ne : Real.sin m ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hm0 (by linarith)).ne'
  rw [hturn, Real.sin_pi_sub, div_self (pow_ne_zero 2 hsin_ne), sub_self]

theorem walk_fall_max_speed {m r : ℝ} (_hm0 : 0 < m) (_hm_pi : m < Real.pi / 2)
    (hpos : 0 < m * r) (hlt : m * r < Real.pi) :
    1 - (Real.sin m) ^ 2 / (Real.sin (m * r)) ^ 2 ≤ (Real.cos m) ^ 2 := by
  have hsin_mr : 0 < Real.sin (m * r) := Real.sin_pos_of_pos_of_lt_pi hpos hlt
  have hle1 : (Real.sin (m * r)) ^ 2 ≤ 1 := by
    have h1 := Real.sin_le_one (m * r)
    have h0 : 0 ≤ Real.sin (m * r) := hsin_mr.le
    nlinarith
  have hsin_sq_pos : 0 < (Real.sin (m * r)) ^ 2 := sq_pos_of_pos hsin_mr
  have hdiv : (Real.sin m) ^ 2 ≤ (Real.sin m) ^ 2 / (Real.sin (m * r)) ^ 2 := by
    rw [le_div_iff₀ hsin_sq_pos]
    exact mul_le_of_le_one_right (sq_nonneg _) hle1
  have hcos : 1 - (Real.sin m) ^ 2 = (Real.cos m) ^ 2 := by linarith [Real.sin_sq_add_cos_sq m]
  linarith

theorem walk_fall_max_achieved {m r : ℝ} (hmid : m * r = Real.pi / 2) :
    1 - (Real.sin m) ^ 2 / (Real.sin (m * r)) ^ 2 = (Real.cos m) ^ 2 := by
  rw [hmid, Real.sin_pi_div_two]
  have hcos : 1 - (Real.sin m) ^ 2 = (Real.cos m) ^ 2 := by linarith [Real.sin_sq_add_cos_sq m]
  linarith [show (Real.sin m) ^ 2 / (1 : ℝ) ^ 2 = (Real.sin m) ^ 2 by ring]

end Physics.Gravity.FallOnTheWalk

#print axioms Physics.Gravity.FallOnTheWalk.walk_fall_speed_sq
#print axioms Physics.Gravity.FallOnTheWalk.walk_fall_limit_einstein
#print axioms Physics.Gravity.FallOnTheWalk.walk_fall_turnback
#print axioms Physics.Gravity.FallOnTheWalk.walk_fall_max_speed
#print axioms Physics.Gravity.FallOnTheWalk.walk_fall_max_achieved
