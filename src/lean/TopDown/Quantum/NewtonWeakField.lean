import TopDown.Quantum.ExtraTermSizesOnSites

/-!
# The potential is Newton's: the two analysis steps (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-013
**Shows:**
- Formalises top-down statements including restSq_slope, restSq_zero, prod_bound, abs_sin_sub_self, abs_cos_sub_one, clock_factor.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Quantum.NewtonWeakField

open Real

/-- The square of the rest phase's sine in the field `U`: `((N/L)·sin(m L))²` with
`N = (1 − U/2)/(1 + U/2)` and `L = (1 + U/2)²`. The function of `rest_sq_slope`. -/
noncomputable def restSq (m U : ℝ) : ℝ :=
  ((1 - U / 2) / (1 + U / 2) ^ 3 * sin (m * (1 + U / 2) ^ 2)) ^ 2

theorem restSq_slope (m : ℝ) :
    HasDerivAt (restSq m) (2 * sin m * (m * cos m - 2 * sin m)) 0 :=
  SchrodingerRemainder.rest_sq_slope m

theorem restSq_zero (m : ℝ) : restSq m 0 = sin m ^ 2 := by
  simp [restSq]

/-! ## Remainders of products -/

/-- **A product of two first-order expansions.** If `X` and `Y` are within `A u²` and `B u²` of
their first-order values and `|u| ≤ δ`, then `X Y` is within an explicit multiple of `u²` of its
first-order value. -/
theorem prod_bound (X Y x0 x1 y0 y1 u A B δ : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : |X - x0 - x1 * u| ≤ A * u ^ 2) (hb : |Y - y0 - y1 * u| ≤ B * u ^ 2) (hu : |u| ≤ δ) :
    |X * Y - x0 * y0 - (x0 * y1 + x1 * y0) * u|
      ≤ (|x0| * B + |y0| * A + |x1| * |y1| + |x1| * δ * B + |y1| * δ * A + A * B * δ ^ 2)
        * u ^ 2 := by
  set a := X - x0 - x1 * u with ha'
  set b := Y - y0 - y1 * u with hb'
  have e : X * Y - x0 * y0 - (x0 * y1 + x1 * y0) * u
      = x0 * b + y0 * a + x1 * y1 * u ^ 2 + x1 * u * b + y1 * u * a + a * b := by
    rw [ha', hb']; ring
  have hu2 : u ^ 2 ≤ δ ^ 2 := by
    rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) hu 2
  have u0 : 0 ≤ u ^ 2 := sq_nonneg u
  have t1 : |x0 * b| ≤ |x0| * B * u ^ 2 := by
    rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  have t2 : |y0 * a| ≤ |y0| * A * u ^ 2 := by
    rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
  have t3 : |x1 * y1 * u ^ 2| = |x1| * |y1| * u ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg u0]
  have t4 : |x1 * u * b| ≤ |x1| * δ * B * u ^ 2 := by
    rw [abs_mul, abs_mul]
    have := mul_le_mul hu hb (abs_nonneg _) ((abs_nonneg u).trans hu)
    calc |x1| * |u| * |b| = |x1| * (|u| * |b|) := by ring
      _ ≤ |x1| * (δ * (B * u ^ 2)) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = _ := by ring
  have t5 : |y1 * u * a| ≤ |y1| * δ * A * u ^ 2 := by
    rw [abs_mul, abs_mul]
    have := mul_le_mul hu ha (abs_nonneg _) ((abs_nonneg u).trans hu)
    calc |y1| * |u| * |a| = |y1| * (|u| * |a|) := by ring
      _ ≤ |y1| * (δ * (A * u ^ 2)) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = _ := by ring
  have t6 : |a * b| ≤ A * B * δ ^ 2 * u ^ 2 := by
    rw [abs_mul]
    have := mul_le_mul ha hb (abs_nonneg _) (by positivity)
    calc |a| * |b| ≤ A * u ^ 2 * (B * u ^ 2) := this
      _ = A * B * u ^ 2 * u ^ 2 := by ring
      _ ≤ A * B * δ ^ 2 * u ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu2 (mul_nonneg hA hB)) u0
  rw [e]
  have s := abs_add_le (x0 * b + y0 * a + x1 * y1 * u ^ 2 + x1 * u * b + y1 * u * a) (a * b)
  have s1 := abs_add_le (x0 * b + y0 * a + x1 * y1 * u ^ 2 + x1 * u * b) (y1 * u * a)
  have s2 := abs_add_le (x0 * b + y0 * a + x1 * y1 * u ^ 2) (x1 * u * b)
  have s3 := abs_add_le (x0 * b + y0 * a) (x1 * y1 * u ^ 2)
  have s4 := abs_add_le (x0 * b) (y0 * a)
  nlinarith

/-! ## The two factors -/

/-- `|sin x − x| ≤ |x|³/6` for every `x`. -/
theorem abs_sin_sub_self (x : ℝ) : |sin x - x| ≤ |x| ^ 3 / 6 := by
  have key : ∀ y : ℝ, 0 ≤ y → |sin y - y| ≤ y ^ 3 / 6 := fun y hy => by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [sin_le hy])]
    linarith [sin_ge_sub_cube hy]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact key x hx
  · have := key (-x) (by linarith)
    rw [sin_neg, show -sin x - -x = -(sin x - x) by ring, abs_neg] at this
    rw [abs_of_nonpos hx]; exact this

/-- `|cos x − 1| ≤ x²/2` for every `x`. -/
theorem abs_cos_sub_one (x : ℝ) : |cos x - 1| ≤ x ^ 2 / 2 := by
  rw [abs_sub_comm, abs_of_nonneg (by linarith [cos_le_one x])]
  linarith [one_sub_sq_div_two_le_cos (x := x)]

/-- **The clock over the cube of the ruler's root.** For `|u| ≤ 1/4`,
`(1 − u)/(1 + u)³` is within `29 u²` of `1 − 4u`. -/
theorem clock_factor (u : ℝ) (hu : |u| ≤ 1 / 4) :
    |(1 - u) / (1 + u) ^ 3 - 1 - (-4) * u| ≤ 29 * u ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hu
  have hp : (27 : ℝ) / 64 ≤ (1 + u) ^ 3 := by nlinarith [sq_nonneg (1 + u)]
  have hp0 : 0 < (1 + u) ^ 3 := by linarith
  have e : (1 - u) / (1 + u) ^ 3 - 1 - (-4) * u
      = (9 + 11 * u + 4 * u ^ 2) * u ^ 2 / (1 + u) ^ 3 := by
    rw [eq_div_iff hp0.ne', sub_mul, sub_mul, div_mul_cancel₀ _ hp0.ne']; ring
  have q0 : 0 ≤ 9 + 11 * u + 4 * u ^ 2 := by nlinarith
  have q1 : 9 + 11 * u + 4 * u ^ 2 ≤ 12 := by nlinarith
  rw [e, abs_of_nonneg (div_nonneg (mul_nonneg q0 (sq_nonneg u)) hp0.le), div_le_iff₀ hp0]
  have : (9 + 11 * u + 4 * u ^ 2) ≤ 29 * (1 + u) ^ 3 := by linarith
  nlinarith [sq_nonneg u]

/-- **The sine of the mass angle over the ruler.** For `|m| ≤ 1` and `|u| ≤ 1/4`,
`sin(m (1 + u)²)` is within `5 |m| u²` of `sin m + 2 m cos m · u`. -/
theorem ruler_factor (m u : ℝ) (hm : |m| ≤ 1) (hu : |u| ≤ 1 / 4) :
    |sin (m * (1 + u) ^ 2) - sin m - 2 * m * cos m * u| ≤ 5 * |m| * u ^ 2 := by
  set h := m * (2 * u + u ^ 2) with hh
  have e1 : m * (1 + u) ^ 2 = m + h := by rw [hh]; ring
  have e : sin (m * (1 + u) ^ 2) - sin m - 2 * m * cos m * u
      = sin m * (cos h - 1) + cos m * (sin h - h) + cos m * m * u ^ 2 := by
    rw [e1, sin_add, hh]; ring
  rw [e]
  set M := |m| with hM
  set w := |u| with hw
  have M0 : 0 ≤ M := abs_nonneg m
  have w0 : 0 ≤ w := abs_nonneg u
  have hu2 : u ^ 2 = w ^ 2 := (sq_abs u).symm
  have hab : |h| ≤ 9 / 4 * M * w := by
    rw [hh, abs_mul, ← hM]
    have : |2 * u + u ^ 2| ≤ 9 / 4 * w := by
      calc |2 * u + u ^ 2| ≤ |2 * u| + |u ^ 2| := abs_add_le _ _
        _ = 2 * w + w ^ 2 := by rw [abs_mul, abs_pow, abs_two]
        _ ≤ 9 / 4 * w := by nlinarith
    calc M * |2 * u + u ^ 2| ≤ M * (9 / 4 * w) := mul_le_mul_of_nonneg_left this M0
      _ = _ := by ring
  have hh0 : 0 ≤ |h| := abs_nonneg h
  have hh2 : h ^ 2 ≤ 81 / 16 * M ^ 2 * w ^ 2 := by
    rw [← sq_abs h]; nlinarith
  have hh3 : |h| ^ 3 ≤ (9 / 4 * M * w) ^ 3 := pow_le_pow_left₀ hh0 hab 3
  have sM : |sin m| ≤ M := abs_sin_le_abs
  have c1 : |cos m| ≤ 1 := abs_cos_le_one m
  have T1 : |sin m * (cos h - 1)| ≤ M * (h ^ 2 / 2) := by
    rw [abs_mul]; exact mul_le_mul sM (abs_cos_sub_one h) (abs_nonneg _) M0
  have T2 : |cos m * (sin h - h)| ≤ 1 * (|h| ^ 3 / 6) := by
    rw [abs_mul]; exact mul_le_mul c1 (abs_sin_sub_self h) (abs_nonneg _) zero_le_one
  have T3 : |cos m * m * u ^ 2| ≤ 1 * M * w ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg u), hu2]
    gcongr
  have s1 := abs_add_le (sin m * (cos h - 1) + cos m * (sin h - h)) (cos m * m * u ^ 2)
  have s2 := abs_add_le (sin m * (cos h - 1)) (cos m * (sin h - h))
  have M1 : M ≤ 1 := hm
  have w1 : w ≤ 1 / 4 := hu
  -- the three pieces in `M w²`
  have P1 : M * (h ^ 2 / 2) ≤ 81 / 32 * M * w ^ 2 := by
    have : M * h ^ 2 ≤ M * (81 / 16 * M ^ 2 * w ^ 2) := mul_le_mul_of_nonneg_left hh2 M0
    have : M * (81 / 16 * M ^ 2 * w ^ 2) ≤ 81 / 16 * M * w ^ 2 := by
      have : M ^ 2 ≤ 1 := by nlinarith
      have hw2 : 0 ≤ w ^ 2 := sq_nonneg w
      nlinarith [mul_nonneg M0 hw2]
    linarith
  have P2 : (9 / 4 * M * w) ^ 3 / 6 ≤ 1 / 2 * M * w ^ 2 := by
    have : M ^ 3 ≤ M := by nlinarith [mul_nonneg M0 M0]
    have : w ^ 3 ≤ 1 / 4 * w ^ 2 := by nlinarith [sq_nonneg w]
    have e3 : (9 / 4 * M * w) ^ 3 / 6 = 729 / 384 * M ^ 3 * w ^ 3 := by ring
    rw [e3]
    have hw3 : 0 ≤ w ^ 3 := pow_nonneg w0 3
    calc 729 / 384 * M ^ 3 * w ^ 3 ≤ 729 / 384 * M * w ^ 3 := by gcongr
      _ ≤ 729 / 384 * M * (1 / 4 * w ^ 2) := by gcongr
      _ ≤ 1 / 2 * M * w ^ 2 := by nlinarith [mul_nonneg M0 (sq_nonneg w)]
  have Mw : 0 ≤ M * w ^ 2 := mul_nonneg M0 (sq_nonneg w)
  have e5 : 5 * |m| * u ^ 2 = 5 * (M * w ^ 2) := by rw [hu2, hM]; ring
  rw [e5]
  linarith

/-! ## The mean value step -/

/-- **The rest phase in a weak field.** For a mass angle `|m| ≤ 1` and a field `|U| ≤ 1/2`,
`sin² E_r` in the field is its value at no field plus the slope of `rest_sq_slope` times `U`, up
to at most `177 m² U²`. -/
theorem rest_sq_weak (m U : ℝ) (hm : |m| ≤ 1) (hU : |U| ≤ 1 / 2) :
    |restSq m U - sin m ^ 2 - 2 * sin m * (m * cos m - 2 * sin m) * U| ≤ 177 * m ^ 2 * U ^ 2 := by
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
  -- the product of the two factors
  have hP := prod_bound _ _ 1 (-4) (sin m) (2 * m * cos m) u 29 (5 * M) (1 / 4) (by norm_num)
    (by positivity) (clock_factor u hu) (ruler_factor m u hm hu) hu
  have cP : (|(1 : ℝ)| * (5 * M) + |sin m| * 29 + |(-4 : ℝ)| * |2 * m * cos m|
      + |(-4 : ℝ)| * (1 / 4) * (5 * M) + |2 * m * cos m| * (1 / 4) * 29
      + 29 * (5 * M) * (1 / 4) ^ 2) ≤ 71 * M := by
    have a1 : |(1 : ℝ)| = 1 := abs_one
    have a4 : |(-4 : ℝ)| = 4 := by norm_num
    rw [a1, a4]
    linarith
  set P := (1 - u) / (1 + u) ^ 3 * sin (m * (1 + u) ^ 2) with hPd
  set p1 := 2 * m * cos m - 4 * sin m with hp1
  have hP' : |P - sin m - p1 * u| ≤ 71 * M * u ^ 2 := by
    have e : P - sin m - p1 * u
        = (1 - u) / (1 + u) ^ 3 * sin (m * (1 + u) ^ 2) - 1 * sin m
          - (1 * (2 * m * cos m) + -4 * sin m) * u := by rw [hPd, hp1]; ring
    rw [e]
    exact hP.trans (mul_le_mul_of_nonneg_right cP (sq_nonneg u))
  have p1M : |p1| ≤ 6 * M := by
    rw [hp1]
    calc |2 * m * cos m - 4 * sin m| ≤ |2 * m * cos m| + |4 * sin m| := abs_sub _ _
      _ ≤ 2 * M + 4 * M := by
          rw [abs_mul (4 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
      _ = 6 * M := by ring
  -- its square
  have hS := prod_bound P P (sin m) p1 (sin m) p1 u (71 * M) (71 * M) (1 / 4) (by positivity)
    (by positivity) hP' hP' hu
  have cS : (|sin m| * (71 * M) + |sin m| * (71 * M) + |p1| * |p1| + |p1| * (1 / 4) * (71 * M)
      + |p1| * (1 / 4) * (71 * M) + 71 * M * (71 * M) * (1 / 4) ^ 2) ≤ 707 * M ^ 2 := by
    have a1 : |sin m| * (71 * M) ≤ M * (71 * M) := mul_le_mul_of_nonneg_right sM (by positivity)
    have a2 : |p1| * |p1| ≤ 6 * M * (6 * M) := mul_le_mul p1M p1M (abs_nonneg _) (by positivity)
    have a3 : |p1| * (1 / 4) * (71 * M) ≤ 6 * M * (1 / 4) * (71 * M) := by gcongr
    nlinarith
  have hrs : restSq m U = P * P := by
    rw [restSq, hPd, hu', sq]
  have e2 : restSq m U - sin m ^ 2 - 2 * sin m * (m * cos m - 2 * sin m) * U
      = P * P - sin m * sin m - (sin m * p1 + p1 * sin m) * u := by
    rw [hrs, hp1, hu']; ring
  rw [e2]
  have hM2 : M ^ 2 = m ^ 2 := sq_abs m
  have u2 : u ^ 2 = U ^ 2 / 4 := by rw [hu']; ring
  calc _ ≤ _ := hS
    _ ≤ 707 * M ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_right cS (sq_nonneg u)
    _ = 707 / 4 * m ^ 2 * U ^ 2 := by rw [hM2, u2]; ring
    _ ≤ 177 * m ^ 2 * U ^ 2 := by nlinarith [mul_nonneg (sq_nonneg m) (sq_nonneg U)]

/-- **Between a site and far away.** For a site's field `U` and the far field `U_∞`, both at most
`1/2`, the difference `sin² E_r(U) − sin² E_r(U_∞)` is the slope times `U − U_∞` up to at most
`177 m² (U² + U_∞²)`. -/
theorem rest_sq_two_fields (m U Uinf : ℝ) (hm : |m| ≤ 1) (hU : |U| ≤ 1 / 2)
    (hUi : |Uinf| ≤ 1 / 2) :
    |restSq m U - restSq m Uinf - 2 * sin m * (m * cos m - 2 * sin m) * (U - Uinf)|
      ≤ 177 * m ^ 2 * (U ^ 2 + Uinf ^ 2) := by
  have a := rest_sq_weak m U hm hU
  have b := rest_sq_weak m Uinf hm hUi
  have e : restSq m U - restSq m Uinf - 2 * sin m * (m * cos m - 2 * sin m) * (U - Uinf)
      = (restSq m U - sin m ^ 2 - 2 * sin m * (m * cos m - 2 * sin m) * U)
        - (restSq m Uinf - sin m ^ 2 - 2 * sin m * (m * cos m - 2 * sin m) * Uinf) := by ring
  rw [e]
  calc _ ≤ _ := abs_sub _ _
    _ ≤ 177 * m ^ 2 * U ^ 2 + 177 * m ^ 2 * Uinf ^ 2 := add_le_add a b
    _ = _ := by ring

/-! ## The weight `2 tan m − m` -/

/-- **The expansion of the weight.** For `0 ≤ m ≤ 1`,
`m + (2/3) m³ ≤ 2 tan m − m ≤ m + (2/3) m³ + m⁵`. (The true next term is `(4/15) m⁵`; the
bound `m⁵` is not sharp.) -/
theorem newton_weight_expansion (m : ℝ) (h0 : 0 ≤ m) (h1 : m ≤ 1) :
    m + 2 / 3 * m ^ 3 ≤ 2 * tan m - m ∧ 2 * tan m - m ≤ m + 2 / 3 * m ^ 3 + m ^ 5 := by
  have hpi : m < π / 2 := by linarith [pi_gt_three]
  have hcos : 0 < cos m := cos_pos_of_mem_Ioo ⟨by linarith, hpi⟩
  have habs : |m| ≤ 1 := by rw [abs_of_nonneg h0]; exact h1
  have cb := cos_bound habs
  have sb := sin_bound habs
  rw [abs_of_nonneg h0] at cb sb
  obtain ⟨cb1, cb2⟩ := abs_le.1 cb
  obtain ⟨sb1, sb2⟩ := abs_le.1 sb
  have c_lo : 1 - m ^ 2 / 2 ≤ cos m := one_sub_sq_div_two_le_cos
  have s_lo : m - m ^ 3 / 6 ≤ sin m := sin_ge_sub_cube h0
  have m2 : m ^ 2 ≤ 1 := by nlinarith
  rw [tan_eq_sin_div_cos]
  constructor
  · -- `tan m ≥ m + m³/3`
    have : (m + m ^ 3 / 3) * cos m ≤ sin m := by
      have hc : cos m ≤ 1 - m ^ 2 / 2 + m ^ 4 * (5 / 96) := by linarith
      have hq : 0 ≤ m + m ^ 3 / 3 := by positivity
      have := mul_le_mul_of_nonneg_left hc hq
      have hp : 0 ≤ m ^ 5 := pow_nonneg h0 5
      have : (m + m ^ 3 / 3) * (1 - m ^ 2 / 2 + m ^ 4 * (5 / 96)) ≤ m - m ^ 3 / 6 := by
        have e : (m + m ^ 3 / 3) * (1 - m ^ 2 / 2 + m ^ 4 * (5 / 96))
            = m - m ^ 3 / 6 - m ^ 5 * (11 / 96 - 5 / 288 * m ^ 2) := by ring
        rw [e]
        have : 0 ≤ m ^ 5 * (11 / 96 - 5 / 288 * m ^ 2) := mul_nonneg hp (by nlinarith)
        linarith
      linarith
    have : m + m ^ 3 / 3 ≤ sin m / cos m := by rw [le_div_iff₀ hcos]; exact this
    linarith
  · -- `tan m ≤ m + m³/3 + m⁵/2`
    have : sin m ≤ (m + m ^ 3 / 3 + m ^ 5 / 2) * cos m := by
      have hs : sin m ≤ m - m ^ 3 / 6 + m ^ 5 / 100 := by linarith
      have hq : 0 ≤ m + m ^ 3 / 3 + m ^ 5 / 2 := by positivity
      have := mul_le_mul_of_nonneg_left c_lo hq
      have hp : 0 ≤ m ^ 5 := pow_nonneg h0 5
      have : m - m ^ 3 / 6 + m ^ 5 / 100 ≤ (m + m ^ 3 / 3 + m ^ 5 / 2) * (1 - m ^ 2 / 2) := by
        have e : (m + m ^ 3 / 3 + m ^ 5 / 2) * (1 - m ^ 2 / 2)
            = m - m ^ 3 / 6 + m ^ 5 / 100 + m ^ 5 * (1 / 3 - 1 / 100 - m ^ 2 / 4) := by ring
        rw [e]
        have : 0 ≤ m ^ 5 * (1 / 3 - 1 / 100 - m ^ 2 / 4) := mul_nonneg hp (by nlinarith)
        linarith
      linarith
    have : sin m / cos m ≤ m + m ^ 3 / 3 + m ^ 5 / 2 := by rw [div_le_iff₀ hcos]; exact this
    linarith

/-! ## Together: Newton's potential -/

/-- **The potential is Newton's.** For a mass angle `0 < m ≤ 1` and fields `U` at the site and
`U_∞` far away, both at most `1/2`, the potential energy of Schrödinger's equation, the potential
at the site `4 (sin² E_r(U) − sin² E_∞)` over `4 sin 2E_∞` with `E_∞ = E_r(U_∞)` read at the
mass angle `m`, is Newton's `−m (U − U_∞)` up to
`266 m (U² + U_∞²) + (5/3) m³ |U − U_∞|`. -/
theorem potential_is_newton (m U Uinf : ℝ) (h0 : 0 < m) (h1 : m ≤ 1) (hU : |U| ≤ 1 / 2)
    (hUi : |Uinf| ≤ 1 / 2) :
    |(restSq m U - restSq m Uinf) / sin (2 * m) + m * (U - Uinf)|
      ≤ 266 * m * (U ^ 2 + Uinf ^ 2) + 5 / 3 * m ^ 3 * |U - Uinf| := by
  have hpi : m < π / 2 := by linarith [pi_gt_three]
  have hcos : 0 < cos m := cos_pos_of_mem_Ioo ⟨by linarith, hpi⟩
  have habs : |m| ≤ 1 := by rw [abs_of_pos h0]; exact h1
  -- `sin 2m ≥ 2m/3`
  have s2 : 2 * m / 3 ≤ sin (2 * m) := by
    have := sin_ge_sub_cube (x := 2 * m) (by linarith)
    have m3 : m ^ 3 ≤ m := by nlinarith [mul_nonneg h0.le h0.le]
    nlinarith
  have s2p : 0 < sin (2 * m) := by linarith
  have A := rest_sq_two_fields m U Uinf habs hU hUi
  rw [SchrodingerRemainder.newton_weight m hcos.ne'] at A
  obtain ⟨w1, w2⟩ := newton_weight_expansion m h0.le h1
  set D := restSq m U - restSq m Uinf with hD
  set Δ := U - Uinf with hΔ
  set W := 2 * tan m - m with hW
  have e : D / sin (2 * m) + m * Δ
      = (D - sin (2 * m) * (m - 2 * tan m) * Δ) / sin (2 * m) + (m - W) * Δ := by
    rw [hW]; field_simp; ring
  rw [e]
  have q2 : 0 ≤ U ^ 2 + Uinf ^ 2 := by positivity
  have B1 : |(D - sin (2 * m) * (m - 2 * tan m) * Δ) / sin (2 * m)|
      ≤ 266 * m * (U ^ 2 + Uinf ^ 2) := by
    rw [abs_div, abs_of_pos s2p, div_le_iff₀ s2p]
    calc _ ≤ 177 * m ^ 2 * (U ^ 2 + Uinf ^ 2) := A
      _ ≤ 266 * m * (U ^ 2 + Uinf ^ 2) * (2 * m / 3) := by nlinarith [mul_nonneg (sq_nonneg m) q2]
      _ ≤ _ := mul_le_mul_of_nonneg_left s2 (by positivity)
  have B2 : |(m - W) * Δ| ≤ 5 / 3 * m ^ 3 * |Δ| := by
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have m3 : 0 ≤ m ^ 3 := by positivity
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have : m ^ 5 ≤ m ^ 3 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
    linarith
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add B1 B2

end TopDown.Quantum.NewtonWeakField
