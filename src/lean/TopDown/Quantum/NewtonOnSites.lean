import TopDown.Quantum.NewtonWeakField

/-!
# The potential is Newton's, at the lattice's sites and over the paper's denominator (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-013, QUA-079
**Shows:**
- Formalises top-down statements including restSin_sq, rest_sine_weak, rest_sine_close, restSin_nonneg, sin_two_far, potential_is_newton_far.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Quantum.NewtonOnSites

open Real TopDown.Quantum.NewtonWeakField

/-- The rest phase's sine in the field `U`: `(N/L)·sin(m L)`. Its square is `restSq m U`. -/
noncomputable def restSin (m U : ℝ) : ℝ :=
  (1 - U / 2) / (1 + U / 2) ^ 3 * sin (m * (1 + U / 2) ^ 2)

theorem restSin_sq (m U : ℝ) : restSin m U ^ 2 = restSq m U := rfl

/-- **The rest phase's sine in a weak field**, to first order with an explicit remainder. -/
theorem rest_sine_weak (m U : ℝ) (hm : |m| ≤ 1) (hU : |U| ≤ 1 / 2) :
    |restSin m U - sin m - (2 * m * cos m - 4 * sin m) * (U / 2)| ≤ 71 * |m| * (U / 2) ^ 2 := by
  set u := U / 2 with hu'
  have hu : |u| ≤ 1 / 4 := by
    rw [hu', abs_div, abs_two]; linarith
  set M := |m| with hM
  have M0 : 0 ≤ M := abs_nonneg m
  have sM : |sin m| ≤ M := abs_sin_le_abs
  have y1M : |2 * m * cos m| ≤ 2 * M := by
    rw [abs_mul, abs_mul, abs_two]
    have := abs_cos_le_one m
    nlinarith
  have hP := prod_bound _ _ 1 (-4) (sin m) (2 * m * cos m) u 29 (5 * M) (1 / 4) (by norm_num)
    (by positivity) (clock_factor u hu) (ruler_factor m u hm hu) hu
  have cP : (|(1 : ℝ)| * (5 * M) + |sin m| * 29 + |(-4 : ℝ)| * |2 * m * cos m|
      + |(-4 : ℝ)| * (1 / 4) * (5 * M) + |2 * m * cos m| * (1 / 4) * 29
      + 29 * (5 * M) * (1 / 4) ^ 2) ≤ 71 * M := by
    have a1 : |(1 : ℝ)| = 1 := abs_one
    have a4 : |(-4 : ℝ)| = 4 := by norm_num
    rw [a1, a4]
    linarith
  have e : restSin m U - sin m - (2 * m * cos m - 4 * sin m) * u
      = (1 - u) / (1 + u) ^ 3 * sin (m * (1 + u) ^ 2) - 1 * sin m
        - (1 * (2 * m * cos m) + -4 * sin m) * u := by rw [restSin, hu']; ring
  rw [e]
  exact hP.trans (mul_le_mul_of_nonneg_right cP (sq_nonneg u))

/-- The sine moves by at most `12 |m| |U|`. -/
theorem rest_sine_close (m U : ℝ) (hm : |m| ≤ 1) (hU : |U| ≤ 1 / 2) :
    |restSin m U - sin m| ≤ 12 * |m| * |U| := by
  have h := rest_sine_weak m U hm hU
  have M0 : 0 ≤ |m| := abs_nonneg m
  have p1M : |2 * m * cos m - 4 * sin m| ≤ 6 * |m| := by
    calc |2 * m * cos m - 4 * sin m| ≤ |2 * m * cos m| + |4 * sin m| := abs_sub _ _
      _ ≤ 2 * |m| + 4 * |m| := by
          have c1 := abs_cos_le_one m
          have s1 : |sin m| ≤ |m| := abs_sin_le_abs
          rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          nlinarith
      _ = 6 * |m| := by ring
  have t1 : |(2 * m * cos m - 4 * sin m) * (U / 2)| ≤ 6 * |m| * (|U| / 2) := by
    rw [abs_mul, abs_div, abs_two]
    exact mul_le_mul_of_nonneg_right p1M (by positivity)
  have U0 : 0 ≤ |U| := abs_nonneg U
  have t2 : 71 * |m| * (U / 2) ^ 2 ≤ 71 * |m| * (|U| / 8) := by
    have : (U / 2) ^ 2 ≤ |U| / 8 := by
      rw [div_pow, ← sq_abs U]; nlinarith
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have e : restSin m U - sin m
      = (restSin m U - sin m - (2 * m * cos m - 4 * sin m) * (U / 2))
        + (2 * m * cos m - 4 * sin m) * (U / 2) := by ring
  rw [e]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ 71 * |m| * (|U| / 8) + 6 * |m| * (|U| / 2) := add_le_add (h.trans t2) t1
    _ ≤ 12 * |m| * |U| := by nlinarith [mul_nonneg M0 U0]

/-- For `0 < m ≤ 1` and `|U| ≤ 1/2` the rest phase's sine is not negative. -/
theorem restSin_nonneg (m U : ℝ) (h0 : 0 < m) (h1 : m ≤ 1) (hU : |U| ≤ 1 / 2) :
    0 ≤ restSin m U := by
  obtain ⟨a, b⟩ := abs_le.1 hU
  have p : 0 < 1 + U / 2 := by linarith
  have q : 0 ≤ 1 - U / 2 := by linarith
  have s : 0 ≤ sin (m * (1 + U / 2) ^ 2) := by
    apply sin_nonneg_of_nonneg_of_le_pi (by positivity)
    have : (1 + U / 2) ^ 2 ≤ 25 / 16 := by nlinarith
    have : m * (1 + U / 2) ^ 2 ≤ 1 * (25 / 16) := mul_le_mul h1 this (by positivity) (by norm_num)
    linarith [pi_gt_three]
  exact mul_nonneg (div_nonneg q (by positivity)) s

/-- **The paper's denominator against `sin 2m`.** If `E_∞` is in the first quarter turn and
`sin² E_∞ = restSq m U_∞`, then `|sin 2E_∞ − sin 2m| ≤ 120 m |U_∞|`. -/
theorem sin_two_far (m Uinf E : ℝ) (h0 : 0 < m) (h1 : m ≤ 1) (hUi : |Uinf| ≤ 1 / 2)
    (hE0 : 0 ≤ E) (hE1 : E ≤ π / 2) (hE : sin E ^ 2 = restSq m Uinf) :
    |sin (2 * E) - sin (2 * m)| ≤ 120 * m * |Uinf| := by
  have habs : |m| ≤ 1 := by rw [abs_of_pos h0]; exact h1
  have sE0 : 0 ≤ sin E := sin_nonneg_of_nonneg_of_le_pi hE0 (by linarith [pi_pos])
  have cE0 : 0 ≤ cos E := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hE1⟩
  have p0 := restSin_nonneg m Uinf h0 h1 hUi
  set p := restSin m Uinf with hp
  have hsp : sin E = p := by
    have : sin E ^ 2 = p ^ 2 := by rw [hE, hp, restSin_sq]
    exact (pow_left_inj₀ sE0 p0 (by norm_num)).1 this
  have close : |p - sin m| ≤ 12 * m * |Uinf| := by
    have := rest_sine_close m Uinf habs hUi
    rwa [abs_of_pos h0] at this
  have hpi : m < π / 2 := by linarith [pi_gt_three]
  have cm0 : 0 < cos m := cos_pos_of_mem_Ioo ⟨by linarith, hpi⟩
  have cmh : 1 / 2 ≤ cos m := by
    have := one_sub_sq_div_two_le_cos (x := m)
    nlinarith
  have sm0 : 0 ≤ sin m := sin_nonneg_of_nonneg_of_le_pi h0.le (by linarith [pi_gt_three])
  have smm : sin m ≤ m := sin_le h0.le
  have sp1 : p ≤ 1 := by rw [← hsp]; exact sin_le_one E
  -- the cosines
  have hc : (cos E - cos m) * (cos E + cos m) = (sin m - p) * (sin m + p) := by
    have a := sin_sq_add_cos_sq E
    have b := sin_sq_add_cos_sq m
    rw [hsp] at a
    nlinarith
  have hcc : |cos E - cos m| ≤ 4 * |p - sin m| := by
    have pos : 1 / 2 ≤ cos E + cos m := by linarith
    have : |cos E - cos m| * (cos E + cos m) = |p - sin m| * (sin m + p) := by
      rw [← abs_of_nonneg (show 0 ≤ cos E + cos m by linarith), ← abs_mul, hc, abs_mul,
        abs_sub_comm (sin m) p, abs_of_nonneg (show 0 ≤ sin m + p by linarith)]
    have q0 : 0 ≤ |p - sin m| := abs_nonneg _
    have q1 : 0 ≤ |cos E - cos m| := abs_nonneg _
    have hsm1 : sin m + p ≤ 2 := by linarith
    nlinarith
  have e : sin (2 * E) - sin (2 * m) = 2 * ((p - sin m) * cos E + sin m * (cos E - cos m)) := by
    rw [sin_two_mul, sin_two_mul, hsp]; ring
  rw [e, abs_mul, abs_two]
  have cE1 : cos E ≤ 1 := cos_le_one E
  have t1 : |(p - sin m) * cos E| ≤ |p - sin m| := by
    rw [abs_mul, abs_of_nonneg cE0]; nlinarith [abs_nonneg (p - sin m)]
  have t2 : |sin m * (cos E - cos m)| ≤ m * (4 * |p - sin m|) := by
    rw [abs_mul, abs_of_nonneg sm0]
    exact mul_le_mul smm hcc (abs_nonneg _) h0.le
  have t := abs_add_le ((p - sin m) * cos E) (sin m * (cos E - cos m))
  have q0 : 0 ≤ |p - sin m| := abs_nonneg _
  have : |p - sin m| + m * (4 * |p - sin m|) ≤ 5 * |p - sin m| := by nlinarith
  nlinarith

/-- **The potential is Newton's, over the paper's denominator.** For `0 < m ≤ 1`, `|U| ≤ 1/2`,
a far field `|U_∞| ≤ 1/360` and `E_∞` in the first quarter turn with
`sin² E_∞ = restSq m U_∞`, the potential energy `(restSq m U − sin² E_∞)/sin 2E_∞` is
`−m (U − U_∞)` up to `532 m (U² + U_∞²) + (10/3) m³ |U − U_∞| + 360 m |U_∞| |U − U_∞|`. -/
theorem potential_is_newton_far (m U Uinf E : ℝ) (h0 : 0 < m) (h1 : m ≤ 1) (hU : |U| ≤ 1 / 2)
    (hUi : |Uinf| ≤ 1 / 360) (hE0 : 0 ≤ E) (hE1 : E ≤ π / 2)
    (hE : sin E ^ 2 = restSq m Uinf) :
    |(restSq m U - sin E ^ 2) / sin (2 * E) + m * (U - Uinf)|
      ≤ 532 * m * (U ^ 2 + Uinf ^ 2) + 10 / 3 * m ^ 3 * |U - Uinf|
        + 360 * m * |Uinf| * |U - Uinf| := by
  have hUi' : |Uinf| ≤ 1 / 2 := by linarith
  have A := potential_is_newton m U Uinf h0 h1 hU hUi'
  have S := sin_two_far m Uinf E h0 h1 hUi' hE0 hE1 hE
  rw [hE]
  -- `sin 2m ≥ 2m/3` and `sin 2E ≥ m/3`
  have s2 : 2 * m / 3 ≤ sin (2 * m) := by
    have := sin_ge_sub_cube (x := 2 * m) (by linarith)
    have m3 : m ^ 3 ≤ m := by nlinarith [mul_nonneg h0.le h0.le]
    nlinarith
  have s2p : 0 < sin (2 * m) := by linarith
  have u0 : 0 ≤ |Uinf| := abs_nonneg _
  have sE : m / 3 ≤ sin (2 * E) := by
    have := (abs_le.1 S).1
    have : 120 * m * |Uinf| ≤ m / 3 := by nlinarith
    linarith
  have sEp : 0 < sin (2 * E) := by linarith
  set D := restSq m U - restSq m Uinf with hD
  set Δ := U - Uinf with hΔ
  set B0 := 266 * m * (U ^ 2 + Uinf ^ 2) + 5 / 3 * m ^ 3 * |Δ| with hB0
  have B00 : 0 ≤ B0 := by positivity
  -- `|D| / sin 2m ≤ m |Δ| + B0`
  have hDm : |D / sin (2 * m)| ≤ m * |Δ| + B0 := by
    have e : D / sin (2 * m) = (D / sin (2 * m) + m * Δ) - m * Δ := by ring
    rw [e]
    calc _ ≤ |D / sin (2 * m) + m * Δ| + |m * Δ| := abs_sub _ _
      _ ≤ B0 + m * |Δ| := by
          rw [abs_mul, abs_of_pos h0]; exact add_le_add A le_rfl
      _ = _ := by ring
  have e : D / sin (2 * E) + m * Δ
      = (D / sin (2 * m) + m * Δ)
        + D / sin (2 * m) * ((sin (2 * m) - sin (2 * E)) / sin (2 * E)) := by
    field_simp; ring
  rw [e]
  have hr : |(sin (2 * m) - sin (2 * E)) / sin (2 * E)| ≤ 360 * |Uinf| := by
    rw [abs_div, abs_of_pos sEp, div_le_iff₀ sEp, abs_sub_comm]
    calc _ ≤ 120 * m * |Uinf| := S
      _ = 360 * |Uinf| * (m / 3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left sE (by positivity)
  have hr1 : 360 * |Uinf| ≤ 1 := by linarith
  have T2 : |D / sin (2 * m) * ((sin (2 * m) - sin (2 * E)) / sin (2 * E))|
      ≤ (m * |Δ| + B0) * (360 * |Uinf|) := by
    rw [abs_mul]; exact mul_le_mul hDm hr (abs_nonneg _) (by positivity)
  have T3 : (m * |Δ| + B0) * (360 * |Uinf|) ≤ 360 * m * |Uinf| * |Δ| + B0 := by
    have : B0 * (360 * |Uinf|) ≤ B0 := by nlinarith
    nlinarith
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ B0 + (360 * m * |Uinf| * |Δ| + B0) := add_le_add A (T2.trans T3)
    _ = _ := by rw [hB0]; ring

/-! ## The join with the lattice's own potential -/

/-- **The site's coefficient under the paper's reading.** If `μ = m·L` (the mass times the
ruler) and `cos θ = N/L` (the clock over the ruler), with `N = (1 − U/2)/(1 + U/2)` and
`L = (1 + U/2)²`, then the lattice's coefficient `cos θ·sin μ` is `restSin m U`, and its square
is exactly `restSq m U`. -/
theorem site_coeff_sq (m U μ θ : ℝ) (hμ : μ = m * (1 + U / 2) ^ 2)
    (hθ : cos θ = (1 - U / 2) / (1 + U / 2) / (1 + U / 2) ^ 2) :
    cos θ * sin μ = restSin m U ∧ (cos θ * sin μ) ^ 2 = restSq m U := by
  have h : cos θ * sin μ = restSin m U := by
    rw [hθ, hμ, restSin, div_div, ← pow_succ']
  exact ⟨h, by rw [h, restSin_sq]⟩

/-- **The lattice's potential is Newton's.** On the lattice with angles `μ n = m·L(U n)` and
`cos θ n = N(U n)/L(U n)` at every site (the paper's reading, a hypothesis here), and `E_∞` in
the first quarter turn with `sin² E_∞ = restSq m U_∞`: the lattice's potential is the number
`4((cos θ n·sin μ n)² − sin² E_∞)` at each site (`potential_at_sites`), and at every site with
`|U n| ≤ 1/2` that number over `4 sin 2E_∞` is `−m (U n − U_∞)` up to
`532 m (U n² + U_∞²) + (10/3) m³ |U n − U_∞| + 360 m |U_∞| |U n − U_∞|`. -/
theorem lattice_potential_is_newton (m Uinf E : ℝ) (U μ θ : TopDown.Statics.Green.GreenFunction.Z3 → ℝ)
    (hμ : ∀ n, μ n = m * (1 + U n / 2) ^ 2)
    (hθ : ∀ n, cos (θ n) = (1 - U n / 2) / (1 + U n / 2) / (1 + U n / 2) ^ 2)
    (h0 : 0 < m) (h1 : m ≤ 1) (hUi : |Uinf| ≤ 1 / 360) (hE0 : 0 ≤ E) (hE1 : E ≤ π / 2)
    (hE : sin E ^ 2 = restSq m Uinf) :
    (let G := DiracInFieldOnSites.lat μ θ
     G.cm * G.cm + G.cm * G.cm + G.cm * G.cm + G.cm * G.cm
        - (4 * sin E ^ 2) • (1 : Module.End ℝ ExtraTermSizesOnSites.L)
      = DiracInFieldOnSites.site
          (fun n => 4 * ((cos (θ n) * sin (μ n)) ^ 2 - sin E ^ 2))) ∧
    ∀ n, |U n| ≤ 1 / 2 →
      |4 * ((cos (θ n) * sin (μ n)) ^ 2 - sin E ^ 2) / (4 * sin (2 * E)) + m * (U n - Uinf)|
        ≤ 532 * m * (U n ^ 2 + Uinf ^ 2) + 10 / 3 * m ^ 3 * |U n - Uinf|
          + 360 * m * |Uinf| * |U n - Uinf| := by
  refine ⟨ExtraTermSizesOnSites.potential_at_sites μ θ (sin E), fun n hn => ?_⟩
  rw [(site_coeff_sq m (U n) (μ n) (θ n) (hμ n) (hθ n)).2]
  have e : 4 * (restSq m (U n) - sin E ^ 2) / (4 * sin (2 * E))
      = (restSq m (U n) - sin E ^ 2) / sin (2 * E) := by
    rw [mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]
  rw [e]
  exact potential_is_newton_far m (U n) Uinf E h0 h1 hn hUi hE0 hE1 hE

/-! ## The other reading does not give Newton -/

/-- **With `μ = m·N` instead.** The coefficient is then `(N/L)·sin(m N)`; its square has, at no
field, the slope `2 sin m·(−2 sin m − m cos m)` in `U`, which is `−sin 2m·(2 tan m + m)`: a
weight about `3m`, not Newton's `m`. So the join needs `μ = m·L`. -/
theorem clock_reading_slope (m : ℝ) :
    HasDerivAt (fun U : ℝ => ((1 - U / 2) / (1 + U / 2) ^ 3 * sin (m * ((1 - U / 2) / (1 + U / 2)))) ^ 2)
      (2 * sin m * (-2 * sin m - m * cos m)) 0 := by
  have hid : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) 0 := (hasDerivAt_id 0).div_const 2
  have hp : HasDerivAt (fun u : ℝ => 1 + u / 2) (1 / 2) 0 := hid.const_add 1
  have hq : HasDerivAt (fun u : ℝ => 1 - u / 2) (-(1 / 2)) 0 := hid.const_sub 1
  have hg := hq.div (hp.pow 3) (by norm_num)
  have hN := hq.div hp (by norm_num)
  have hin := hN.const_mul m
  have hsin := (hasDerivAt_sin (m * ((1 - (0 : ℝ) / 2) / (1 + (0 : ℝ) / 2)))).comp 0 hin
  have hf := (hg.mul hsin).pow 2
  convert hf using 1
  · funext U
    simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply, Function.comp_apply]
  · norm_num
    left
    ring

theorem clock_reading_weight (m : ℝ) (hc : cos m ≠ 0) :
    2 * sin m * (-2 * sin m - m * cos m) = -(sin (2 * m) * (2 * tan m + m)) := by
  rw [sin_two_mul, tan_eq_sin_div_cos]
  field_simp
  ring

end TopDown.Quantum.NewtonOnSites
