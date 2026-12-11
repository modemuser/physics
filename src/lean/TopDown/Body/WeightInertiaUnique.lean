import TopDown.Body.MassAngleKnot
import TopDown.Body.MovingParts

/-!
# Weight against inertia: which rule `θ = f(m, N)` lets every body fall alike (D14, QUA-080) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-136
**Shows:**
- `ratio_eq`, `ratio_hasDeriv`: `shift / v = −a tan m·cot k − g/(2 cos² m)·tan k`, and its derivative in `k`.
- `force_in_speed`: **the fall at every wavelength**: `F = (1 − v²)·(a·cot m − (g/2)·v²/(cos² m − v²))`.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Body.WeightInertiaUnique

open Real TopDown.Horizon.WallSendsBack

/-- The first-order change of the law's right side, `sin²(m − aU) cos² k + (1 − gU) sin² k`. -/
theorem law_slope (m a g k : ℝ) :
    HasDerivAt (fun U : ℝ => sin (m - a * U) ^ 2 * cos k ^ 2 + (1 - g * U) * sin k ^ 2)
      (-(a * sin (2 * m) * cos k ^ 2 + g * sin k ^ 2)) 0 := by
  have h1 : HasDerivAt (fun U : ℝ => m - a * U) (-a) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_mul a).const_sub m
  have h2 := ((hasDerivAt_sin (m - a * 0)).comp 0 h1).pow 2
  have h3 : HasDerivAt (fun U : ℝ => (1 - g * U) * sin k ^ 2) (-g * sin k ^ 2) 0 := by
    have := (((hasDerivAt_id (0:ℝ)).const_mul g).const_sub 1).mul_const (sin k ^ 2)
    simpa using this
  have h4 := (h2.mul_const (cos k ^ 2)).add h3
  convert h4 using 1
  · funext U; simp [Function.comp]
  · simp only [Function.comp_apply, mul_zero, sub_zero, sin_two_mul]
    norm_num <;> ring

/-- The phase's shift per unit of field (by hand: the law's change over `2 sin E cos E`). -/
noncomputable def shift (m a g k : ℝ) : ℝ :=
  -(a * sin (2 * m) * cos k ^ 2 + g * sin k ^ 2) / (2 * sin (energy m k) * cos (energy m k))

/-- `shift / v` in closed form. -/
noncomputable def ratio (m a g k : ℝ) : ℝ :=
  -(a * tan m) * (cos k / sin k) - g / (2 * cos m ^ 2) * (sin k / cos k)

section
variable {m k : ℝ}

lemma cos_m_pos (hm0 : 0 < m) (hm1 : m < π / 2) : 0 < cos m :=
  cos_pos_of_mem_Ioo ⟨by linarith, hm1⟩

lemma sin_k_pos (hk0 : 0 < k) (hk1 : k < π / 2) : 0 < sin k :=
  sin_pos_of_pos_of_lt_pi hk0 (by linarith [pi_pos])

theorem ratio_eq (a g : ℝ) (hm0 : 0 < m) (hm1 : m < π / 2) (hk0 : 0 < k) (hk1 : k < π / 2) :
    shift m a g k / speed m k = ratio m a g k := by
  have cm := cos_m_pos hm0 hm1
  have ck := cos_m_pos hk0 hk1
  have sk := sin_k_pos hk0 hk1
  have sE := sin_energy_pos m k hm0 hm1
  have cE := cos_energy m k hm0 hm1
  unfold shift ratio
  rw [MovingParts.speed_eq, cE, sin_two_mul, tan_eq_sin_div_cos]
  field_simp
  ring

theorem ratio_hasDeriv (a g : ℝ) (hm0 : 0 < m) (hm1 : m < π / 2) (hk0 : 0 < k)
    (hk1 : k < π / 2) :
    HasDerivAt (fun q => shift m a g q / speed m q)
      (a * tan m / sin k ^ 2 - g / (2 * cos m ^ 2 * cos k ^ 2)) k := by
  have ck := cos_m_pos hk0 hk1
  have sk := sin_k_pos hk0 hk1
  have cm := cos_m_pos hm0 hm1
  have hcot : HasDerivAt (fun q => cos q / sin q) (-1 / sin k ^ 2) k := by
    have := (hasDerivAt_cos k).div (hasDerivAt_sin k) sk.ne'
    convert this using 1
    field_simp
    have := sin_sq_add_cos_sq k
    nlinarith
  have htan : HasDerivAt (fun q => sin q / cos q) (1 / cos k ^ 2) k := by
    have := (hasDerivAt_sin k).div (hasDerivAt_cos k) ck.ne'
    convert this using 1
    field_simp
    have := sin_sq_add_cos_sq k
    nlinarith
  have hr : HasDerivAt (ratio m a g) (a * tan m / sin k ^ 2 - g / (2 * cos m ^ 2 * cos k ^ 2)) k := by
    have := (hcot.const_mul (-(a * tan m))).sub (htan.const_mul (g / (2 * cos m ^ 2)))
    refine this.congr_deriv ?_
    ring
  have hev : (fun q => shift m a g q / speed m q) =ᶠ[nhds k] ratio m a g := by
    have hU : Set.Ioo 0 (π / 2) ∈ nhds k := Ioo_mem_nhds hk0 hk1
    filter_upwards [hU] with q hq
    exact ratio_eq a g hm0 hm1 hq.1 hq.2
  exact hr.congr_of_eventuallyEq hev

end

/-- The fall `F = v² · d/dk (shift / v)` (the quotient rule's form of `v·shift_k − v_k·shift`). -/
noncomputable def force (m a g k : ℝ) : ℝ :=
  speed m k ^ 2 * (a * tan m / sin k ^ 2 - g / (2 * cos m ^ 2 * cos k ^ 2))

/-- The fall as a function of the speed `v` alone. -/
noncomputable def fallAt (m a g v : ℝ) : ℝ :=
  (1 - v ^ 2) * (a / tan m - g / 2 * v ^ 2 / (cos m ^ 2 - v ^ 2))

/-- **The fall at every wavelength.** `F = (1 − v²)(a cot m − (g/2) v²/(cos² m − v²))`. -/
theorem force_in_speed (a g : ℝ) {m k : ℝ} (hm0 : 0 < m) (hm1 : m < π / 2) (hk0 : 0 < k)
    (hk1 : k < π / 2) : force m a g k = fallAt m a g (speed m k) := by
  have cm := cos_m_pos hm0 hm1
  have ck := cos_m_pos hk0 hk1
  have sk := sin_k_pos hk0 hk1
  have sm : 0 < sin m := sin_m_pos m hm0 hm1
  have sE := sin_energy_pos m k hm0 hm1
  have cE := cos_energy m k hm0 hm1
  have pE := sin_sq_add_cos_sq (energy m k)
  have pk := sin_sq_add_cos_sq k
  have pm := sin_sq_add_cos_sq m
  -- `cos² m − v² = cos² m cos² k · sin² m / sin² E`, nonzero
  have hd : cos m ^ 2 - speed m k ^ 2
      = (cos m * cos k) ^ 2 * sin m ^ 2 / sin (energy m k) ^ 2 := by
    rw [MovingParts.speed_eq]
    field_simp
    rw [cE] at pE
    nlinarith [pE, pk]
  have hd0 : cos m ^ 2 - speed m k ^ 2 ≠ 0 := by rw [hd]; positivity
  unfold force fallAt
  rw [MovingParts.speed_eq] at hd0 ⊢
  rw [MovingParts.speed_eq] at hd
  rw [hd, tan_eq_sin_div_cos]
  field_simp
  rw [cE] at pE
  have e1 : sin (energy m k) ^ 2 = 1 - (cos m * cos k) ^ 2 := by linarith
  rw [e1]
  have e2 : sin m ^ 2 = 1 - cos m ^ 2 := by linarith
  have e3 : sin k ^ 2 = 1 - cos k ^ 2 := by linarith
  rw [e2, e3]
  ring

/-- At rest the fall is `a cot m`. -/
theorem rest_fall (m a g : ℝ) : fallAt m a g 0 = a / tan m := by
  unfold fallAt; simp

/-- **The slope is forced.** The fall at rest is one number `C` for a body of angle `m` exactly
when the rule's slope is `a = C tan m`. -/
theorem equal_fall_at_rest_iff (m a g C : ℝ) (hm0 : 0 < m) (hm1 : m < π / 2) :
    fallAt m a g 0 = C ↔ a = C * tan m := by
  have ht : 0 < tan m := tan_pos_of_pos_of_lt_pi_div_two hm0 hm1
  rw [rest_fall]
  constructor
  · intro h; rw [← h]; field_simp
  · intro h; rw [h]; field_simp

/-- **The clock rule falls short.** `θ = m N` (`a = m`) falls at `m cot m < 1` at rest. -/
theorem clock_rule_falls_short (m g : ℝ) (hm0 : 0 < m) (hm1 : m < π / 2) :
    fallAt m m g 0 < 1 := by
  have ht : 0 < tan m := tan_pos_of_pos_of_lt_pi_div_two hm0 hm1
  rw [rest_fall, div_lt_one ht]
  exact lt_tan hm0 hm1

/-- **The rest sine meets the forced slope.** `sin θ = N sin m` has `dθ/dN = tan m` at `N = 1`. -/
theorem rest_sine_slope (m : ℝ) (hm0 : 0 < m) (hm1 : m < π / 2) :
    HasDerivAt (fun N : ℝ => arcsin (N * sin m)) (tan m) 1 := by
  have cm := cos_m_pos hm0 hm1
  have sm : 0 < sin m := sin_m_pos m hm0 hm1
  have s1 : sin m < 1 := by have := sin_sq_add_cos_sq m; nlinarith
  have hin : HasDerivAt (fun N : ℝ => N * sin m) (sin m) 1 := by
    simpa using (hasDerivAt_id (1:ℝ)).mul_const (sin m)
  have ha := (hasDerivAt_arcsin (x := 1 * sin m) (by linarith) (by rw [one_mul]; exact s1.ne)).comp 1 hin
  refine ha.congr_deriv ?_
  have e : sqrt (1 - (1 * sin m) ^ 2) = cos m := by
    rw [one_mul, ← cos_sq']; exact sqrt_sq cm.le
  rw [e, tan_eq_sin_div_cos]
  field_simp

/-- The rule `tan θ = N·T` has slope `T/(1 + T²)` at `N = 1`. -/
theorem tan_rule_slope (T : ℝ) :
    HasDerivAt (fun N : ℝ => arctan (N * T)) (T / (1 + T ^ 2)) 1 := by
  have hin : HasDerivAt (fun N : ℝ => N * T) T 1 := by
    simpa using (hasDerivAt_id (1:ℝ)).mul_const T
  have := (hasDerivAt_arctan (1 * T)).comp 1 hin
  refine this.congr_deriv ?_
  rw [one_mul]; field_simp

/-- ... which is below the forced `T` (the own mass) whenever `T > 0`. -/
theorem tan_rule_short (T : ℝ) (hT : 0 < T) : T / (1 + T ^ 2) < T := by
  rw [div_lt_iff₀ (by positivity)]; nlinarith [pow_pos hT 3]

/-- **With light's speed unchanged by the field, every body falls alike at every wavelength.** -/
theorem light_free_fall (m v : ℝ) (hm0 : 0 < m) (hm1 : m < π / 2) :
    fallAt m (tan m) 0 v = 1 - v ^ 2 := by
  have ht : 0 < tan m := tan_pos_of_pos_of_lt_pi_div_two hm0 hm1
  unfold fallAt; field_simp; ring

/-- **The size of the miss.** With the forced slope `a = tan m`, the fall is the light body's
`(1 − v²) − (g/2) v²` minus `(g/2) v² sin² m/(cos² m − v²)`. -/
theorem miss_eq (m g v : ℝ) (hm0 : 0 < m) (hm1 : m < π / 2) (hv : v ^ 2 < cos m ^ 2) :
    fallAt m (tan m) g v = (1 - v ^ 2) - g / 2 * v ^ 2 - g / 2 * v ^ 2 * sin m ^ 2 / (cos m ^ 2 - v ^ 2) := by
  have ht : 0 < tan m := tan_pos_of_pos_of_lt_pi_div_two hm0 hm1
  have hd : cos m ^ 2 - v ^ 2 ≠ 0 := by linarith
  have pm := sin_sq_add_cos_sq m
  unfold fallAt
  field_simp
  have e : sin m ^ 2 = 1 - cos m ^ 2 := by linarith
  rw [e]; ring

/-- **No rule makes every body fall alike at every wavelength while light's speed changes.** If a
choice of slopes `a(m)` makes the fall at each speed `v` the same number `Φ v` for every mass
(`0 < m < π/2`, `v² < cos² m`), then `g = 0`. (Two masses suffice: `π/6` and `π/3` at `v = 1/4`.) -/
theorem no_rule_every_wavelength (a : ℝ → ℝ) (g : ℝ) (Φ : ℝ → ℝ)
    (h : ∀ m v, 0 < m → m < π / 2 → v ^ 2 < cos m ^ 2 → fallAt m (a m) g v = Φ v) : g = 0 := by
  have p := pi_pos
  have c6 : cos (π / 6) ^ 2 = 3 / 4 := by
    rw [cos_pi_div_six, div_pow, sq_sqrt (by norm_num)]; norm_num
  have c3 : cos (π / 3) ^ 2 = 1 / 4 := by rw [cos_pi_div_three]; norm_num
  have h60 := h (π / 6) 0 (by positivity) (by linarith) (by rw [c6]; norm_num)
  have h30 := h (π / 3) 0 (by positivity) (by linarith) (by rw [c3]; norm_num)
  have h6 := h (π / 6) (1 / 4) (by positivity) (by linarith) (by rw [c6]; norm_num)
  have h3 := h (π / 3) (1 / 4) (by positivity) (by linarith) (by rw [c3]; norm_num)
  rw [rest_fall] at h60 h30
  unfold fallAt at h6 h3
  rw [c6] at h6
  rw [c3] at h3
  set A := a (π / 6) / tan (π / 6)
  set B := a (π / 3) / tan (π / 3)
  have hAB : A = B := by rw [h60, h30]
  rw [← hAB] at h3
  have := h6.trans h3.symm
  ring_nf at this
  linarith

end TopDown.Body.WeightInertiaUnique
