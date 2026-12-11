import TopDown.Statics.Rule.Schwarzschild

/-!
# STA-042: light bending at second order in M/b (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-042
**Shows:**
- `nsq_eq`, `nsq_expand`, `nsq_remainder_bound`: the rule's index squared is exactly `1 + 4U + (15/2)U² + U³·Q(U)` with `0 < Q ≤ 20` for `0 ≤ U ≤ 1/2`.
- `sweep_quad`: for the index with the `U³` term dropped (the quadratic model), the integral is evaluated exactly, by an antiderivative (an arcsine), including the improper end at the turning point: `sweep = (2/√k)(π/2 + arcsin(2ε/√S))`, `k = 1 − (15/2)ε²`, `S = 1 − (7/2)ε²`.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Second order is proven in TopDown/Statics/Rule/BendingSecondOrder and TopDown/Statics/Rule/BendingTruncation for the rule's own index n^2 = (L/N)^2, with no hypothesis beyond the turning point: for 0 < M/b <= 1/10 the bend is 4M/b + (15.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Rule.BendingSecondOrder

open Real MeasureTheory TopDown.Statics.Rule.Defs TopDown.Statics.Rule.Schwarzschild

noncomputable section

/-! ## The optical index of the rule, squared -/

/-- Optical index squared, `(L/N)²`, of the rule at `U = M/r`. -/
def nsq (U : ℝ) : ℝ := (Lr U / Nr U) ^ 2

/-- The quadratic part of the index squared: `1 + 4U + (15/2)U²`. -/
def nq (U : ℝ) : ℝ := 1 + 4 * U + 15 / 2 * U ^ 2

lemma nsq_eq {U : ℝ} (hT : Tr U ≠ 0) (hH : Hr U ≠ 0) :
    nsq U = Hr U ^ 6 / Tr U ^ 2 := by
  unfold nsq Nr Lr
  field_simp

/-- The remainder of the index squared after the quadratic part, exactly. -/
def Qrem (U : ℝ) : ℝ := (9 - 15 / 16 * U + 3 / 16 * U ^ 2 + 1 / 64 * U ^ 3) / Tr U ^ 2

/-- `n² = 1 + 4U + (15/2)U² + U³ Q(U)`, an exact identity. -/
lemma nsq_expand {U : ℝ} (h0 : 0 ≤ U) (hU : U < 2) : nsq U = nq U + U ^ 3 * Qrem U := by
  have hT : Tr U ≠ 0 := by unfold Tr; intro h; linarith
  have hH : Hr U ≠ 0 := by unfold Hr; intro h; linarith
  rw [nsq_eq hT hH]
  unfold Qrem nq
  field_simp
  unfold Hr Tr
  ring

/-- For `0 ≤ U ≤ 1/2` the remainder factor is between 0 and 20. -/
lemma nsq_remainder_bound {U : ℝ} (h0 : 0 ≤ U) (h1 : U ≤ 1 / 2) :
    0 < Qrem U ∧ Qrem U ≤ 20 := by
  have hT : 3 / 4 ≤ Tr U := by unfold Tr; linarith
  have hT2 : 9 / 16 ≤ Tr U ^ 2 := by nlinarith
  have hTp : 0 < Tr U ^ 2 := by linarith
  have hn : 0 < 9 - 15 / 16 * U + 3 / 16 * U ^ 2 + 1 / 64 * U ^ 3 := by
    have : 0 ≤ U ^ 2 := sq_nonneg U
    have : 0 ≤ U ^ 3 := pow_nonneg h0 3
    nlinarith
  refine ⟨div_pos hn hTp, ?_⟩
  unfold Qrem
  rw [div_le_iff₀ hTp]
  have : U ^ 2 ≤ 1 / 4 := by nlinarith
  have : U ^ 3 ≤ 1 / 8 := by nlinarith [sq_nonneg U]
  have : 0 ≤ U ^ 2 := sq_nonneg U
  have : 0 ≤ U ^ 3 := pow_nonneg h0 3
  nlinarith

/-! ## The sweep integral -/

/-- The angle swept by the ray: `2 ∫₀^{x₀} dx / √(n²(εx) − x²)`; `n2` is the index squared
as a function of `U`, `ε = M/b`, `x = b/r`, `x₀` the turning point. -/
def sweep (n2 : ℝ → ℝ) (ε x0 : ℝ) : ℝ :=
  2 * ∫ x in (0 : ℝ)..x0, 1 / √(n2 (ε * x) - x ^ 2)

/-- The bend: the sweep minus the straight-line angle π. -/
def bend (n2 : ℝ → ℝ) (ε x0 : ℝ) : ℝ := sweep n2 ε x0 - π

/-- Quadratic-model constants. -/
def kk (ε : ℝ) : ℝ := 1 - 15 / 2 * ε ^ 2
def SS (ε : ℝ) : ℝ := 1 - 7 / 2 * ε ^ 2

/-- The quadratic model's turning point. -/
def x0q (ε : ℝ) : ℝ := (2 * ε + √(SS ε)) / kk ε

/-- The closed form of the quadratic model's sweep. -/
def closed (ε : ℝ) : ℝ :=
  2 * (1 / √(kk ε)) * (π / 2 + arcsin (2 * ε * (1 / √(SS ε))))

section quad

variable {ε : ℝ}

lemma kk_pos (h0 : 0 < ε) (h1 : ε ≤ 1 / 10) : 0 < kk ε := by
  unfold kk; nlinarith

lemma SS_eq (ε : ℝ) : SS ε = kk ε + 4 * ε ^ 2 := by unfold SS kk; ring

lemma SS_gt (h0 : 0 < ε) (h1 : ε ≤ 1 / 10) : 4 * ε ^ 2 < SS ε := by
  rw [SS_eq]; have := kk_pos h0 h1; linarith

lemma nq_sub (ε x : ℝ) : nq (ε * x) - x ^ 2 = 1 + 4 * ε * x - kk ε * x ^ 2 := by
  unfold nq kk; ring

/-- The antiderivative. -/
def Gq (ε x : ℝ) : ℝ := (1 / √(kk ε)) * arcsin ((kk ε * x - 2 * ε) / √(SS ε))

lemma two_eps_lt_sqrt (h0 : 0 < ε) (h1 : ε ≤ 1 / 10) : 2 * ε < √(SS ε) := by
  have := SS_gt h0 h1
  rw [show 2 * ε = √((2 * ε) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
  exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)

lemma x0q_pos (h0 : 0 < ε) (h1 : ε ≤ 1 / 10) : 0 < x0q ε := by
  unfold x0q
  have := kk_pos h0 h1
  have : 0 < √(SS ε) := Real.sqrt_pos.2 (by have := SS_gt h0 h1; nlinarith)
  positivity

lemma kx0q (h0 : 0 < ε) (h1 : ε ≤ 1 / 10) : kk ε * x0q ε - 2 * ε = √(SS ε) := by
  unfold x0q
  have := (kk_pos h0 h1).ne'
  field_simp
  ring

lemma Gq_deriv (h0 : 0 < ε) (h1 : ε ≤ 1 / 10) {x : ℝ} (hx0 : 0 < x) (hx1 : x < x0q ε) :
    HasDerivAt (Gq ε) (1 / √(nq (ε * x) - x ^ 2)) x := by
  have hk := kk_pos h0 h1
  have hS : 0 < SS ε := by have := SS_gt h0 h1; nlinarith
  have hsk : 0 < √(kk ε) := Real.sqrt_pos.2 hk
  have hsS : 0 < √(SS ε) := Real.sqrt_pos.2 hS
  have hsq : √(SS ε) ^ 2 = SS ε := Real.sq_sqrt hS.le
  have hkq : √(kk ε) ^ 2 = kk ε := Real.sq_sqrt hk.le
  have hlo : -√(SS ε) < kk ε * x - 2 * ε := by
    have := two_eps_lt_sqrt h0 h1
    nlinarith [mul_pos hk hx0]
  have hhi : kk ε * x - 2 * ε < √(SS ε) := by
    have := kx0q h0 h1
    nlinarith [mul_lt_mul_of_pos_left hx1 hk]
  set w := (kk ε * x - 2 * ε) / √(SS ε) with hw
  have hw1 : w < 1 := by rw [hw, div_lt_one hsS]; exact hhi
  have hw2 : -1 < w := by rw [hw, lt_div_iff₀ hsS]; linarith
  have hd1 : HasDerivAt (fun y => (kk ε * y - 2 * ε) / √(SS ε)) (kk ε / √(SS ε)) x := by
    have := (((hasDerivAt_id x).const_mul (kk ε)).sub_const (2 * ε)).div_const (√(SS ε))
    simpa using this
  have hd2 := (Real.hasDerivAt_arcsin hw2.ne' hw1.ne).comp x hd1
  have hd3 := hd2.const_mul (1 / √(kk ε))
  have hg : 0 < 1 + 4 * ε * x - kk ε * x ^ 2 := by
    have : kk ε * (1 + 4 * ε * x - kk ε * x ^ 2) = SS ε - (kk ε * x - 2 * ε) ^ 2 := by
      rw [SS_eq]; ring
    have h2 : (kk ε * x - 2 * ε) ^ 2 < SS ε := by
      rw [← hsq]; nlinarith
    have : 0 < kk ε * (1 + 4 * ε * x - kk ε * x ^ 2) := by linarith
    exact (pos_iff_pos_of_mul_pos this).1 hk
  set g := 1 + 4 * ε * x - kk ε * x ^ 2 with hgdef
  have hsg : 0 < √g := Real.sqrt_pos.2 hg
  have hsgq : √g ^ 2 = g := Real.sq_sqrt hg.le
  have h1w : 1 - w ^ 2 = (√(kk ε) * √g / √(SS ε)) ^ 2 := by
    rw [hw, div_pow, hsq, div_pow, mul_pow, hkq, hsgq, hsq]
    have : kk ε * g = SS ε - (kk ε * x - 2 * ε) ^ 2 := by
      rw [hgdef, SS_eq]; ring
    field_simp
    linarith
  have hsqrt : √(1 - w ^ 2) = √(kk ε) * √g / √(SS ε) := by
    rw [h1w]; exact Real.sqrt_sq (by positivity)
  have hd4 : HasDerivAt (Gq ε) (1 / √(kk ε) * (1 / √(1 - w ^ 2) * (kk ε / √(SS ε)))) x := hd3
  refine hd4.congr_deriv ?_
  rw [nq_sub, ← hgdef, hsqrt]
  field_simp
  exact hkq.symm

lemma Gq_cont : ContinuousOn (Gq ε) (Set.Icc 0 (x0q ε)) := by
  unfold Gq
  apply Continuous.continuousOn
  have := Real.continuous_arcsin
  fun_prop

lemma Gq_at_top (h0 : 0 < ε) (h1 : ε ≤ 1 / 10) : Gq ε (x0q ε) = (1 / √(kk ε)) * (π / 2) := by
  unfold Gq
  rw [kx0q h0 h1]
  have : 0 < √(SS ε) := Real.sqrt_pos.2 (by have := SS_gt h0 h1; nlinarith)
  rw [div_self this.ne', Real.arcsin_one]

lemma Gq_at_zero : Gq ε 0 = -((1 / √(kk ε)) * arcsin (2 * ε * (1 / √(SS ε)))) := by
  unfold Gq
  rw [show (kk ε * 0 - 2 * ε) / √(SS ε) = -(2 * ε * (1 / √(SS ε))) by ring,
    Real.arcsin_neg]
  ring

/-- **The quadratic model's integral, exactly**, including the improper end at the
turning point. -/
theorem sweep_quad (h0 : 0 < ε) (h1 : ε ≤ 1 / 10) : sweep nq ε (x0q ε) = closed ε := by
  have hx := x0q_pos h0 h1
  have hd : ∀ x ∈ Set.Ioo 0 (x0q ε), HasDerivAt (Gq ε) (1 / √(nq (ε * x) - x ^ 2)) x :=
    fun x hx => Gq_deriv h0 h1 hx.1 hx.2
  have hpos : ∀ x ∈ Set.Ioo 0 (x0q ε), 0 ≤ 1 / √(nq (ε * x) - x ^ 2) :=
    fun x _ => by positivity
  have hint : IntervalIntegrable (fun x => 1 / √(nq (ε * x) - x ^ 2)) volume 0 (x0q ε) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le]
    exact intervalIntegral.integrableOn_deriv_of_nonneg (Gq_cont) hd hpos
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le (Gq_cont) hd hint
  unfold sweep closed
  rw [this, Gq_at_top h0 h1, Gq_at_zero]
  ring

end quad

/-! ## Expansion of the closed form -/

/-- `1/√(1−c)` lies between `1 + c/2` and `1 + c/2 + c²` for `0 ≤ c ≤ 1/10`. -/
lemma inv_sqrt_bounds {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1 / 10) :
    1 + c / 2 ≤ 1 / √(1 - c) ∧ 1 / √(1 - c) ≤ 1 + c / 2 + c ^ 2 := by
  have hp : 0 < 1 - c := by linarith
  have hr : 0 < √(1 - c) := Real.sqrt_pos.2 hp
  have hr2 : √(1 - c) * √(1 - c) = 1 - c := Real.mul_self_sqrt hp.le
  constructor
  · rw [le_div_iff₀ hr]
    by_contra h
    rw [not_le] at h
    have h' : 1 < (1 + c / 2) * √(1 - c) := h
    have := mul_self_lt_mul_self (by norm_num) h'
    have e : ((1 + c / 2) * √(1 - c)) * ((1 + c / 2) * √(1 - c)) = (1 + c / 2) ^ 2 * (1 - c) := by
      rw [show ((1 + c / 2) * √(1 - c)) * ((1 + c / 2) * √(1 - c))
        = (1 + c / 2) ^ 2 * (√(1 - c) * √(1 - c)) by ring, hr2]
    nlinarith [pow_nonneg h0 3, sq_nonneg c]
  · rw [div_le_iff₀ hr]
    by_contra h
    rw [not_le] at h
    have hB : 0 < 1 + c / 2 + c ^ 2 := by positivity
    have h' : (1 + c / 2 + c ^ 2) * √(1 - c) < 1 := h
    have := mul_self_lt_mul_self (by positivity) h'
    have e : ((1 + c / 2 + c ^ 2) * √(1 - c)) * ((1 + c / 2 + c ^ 2) * √(1 - c))
        = (1 + c / 2 + c ^ 2) ^ 2 * (1 - c) := by
      rw [show ((1 + c / 2 + c ^ 2) * √(1 - c)) * ((1 + c / 2 + c ^ 2) * √(1 - c))
        = (1 + c / 2 + c ^ 2) ^ 2 * (√(1 - c) * √(1 - c)) by ring, hr2]
    have h5 : 0 ≤ c ^ 2 * (5 / 4 - 5 / 4 * c - c ^ 3) := by
      apply mul_nonneg (sq_nonneg c)
      have : c ^ 3 ≤ 1 / 1000 := by nlinarith [sq_nonneg c, pow_nonneg h0 3]
      nlinarith
    nlinarith

/-- For `0 ≤ s ≤ 1`: `s ≤ arcsin s ≤ s + s³`. -/
lemma arcsin_bounds {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    s ≤ arcsin s ∧ arcsin s ≤ s + s ^ 3 := by
  set a := arcsin s with ha
  have hsin : sin a = s := Real.sin_arcsin (by linarith) h1
  have ha0 : 0 ≤ a := Real.arcsin_nonneg.2 h0
  have haπ : a ≤ π / 2 := Real.arcsin_le_pi_div_two s
  have hπ := Real.pi_lt_d2
  have ha16 : a < 1.6 := by linarith
  refine ⟨by rw [← hsin]; exact Real.sin_le ha0, ?_⟩
  rcases ha0.eq_or_lt with h | h
  · rw [← h]; have : 0 ≤ s ^ 3 := pow_nonneg h0 3
    linarith
  · have hlt := Real.sin_gt_sub_cube h
    rw [hsin] at hlt
    have h2 : a ^ 2 < 2.56 := by nlinarith
    have h3 : 0.57 * a < s := by nlinarith [mul_pos h h]
    have h4 : a ≤ 1.76 * s := by linarith
    have h5 : a ^ 3 ≤ 5.5 * s ^ 3 := by
      have := pow_le_pow_left₀ ha0 h4 3
      nlinarith
    nlinarith [pow_nonneg h0 3]

/-- The pure-real part of the expansion, with no square roots in the context. -/
lemma alg_second_order {ε A B s a : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 10)
    (hA1 : 1 + (15 / 2 * ε ^ 2) / 2 ≤ A)
    (hA2 : A ≤ 1 + (15 / 2 * ε ^ 2) / 2 + (15 / 2 * ε ^ 2) ^ 2)
    (hB1 : 1 + (7 / 2 * ε ^ 2) / 2 ≤ B)
    (hB2 : B ≤ 1 + (7 / 2 * ε ^ 2) / 2 + (7 / 2 * ε ^ 2) ^ 2)
    (hs : s = 2 * ε * B) (ha1 : s ≤ a) (ha2 : a ≤ s + s ^ 3) :
    |A * (π + 2 * a) - (π + 4 * ε + 15 * π / 4 * ε ^ 2)| ≤ 200 * ε ^ 3 := by
  have hπ : π < 63 / 20 := by have := Real.pi_lt_d2; norm_num at this ⊢; linarith
  have hπ0 := Real.pi_pos
  have hε2 : ε ^ 2 ≤ 1 / 100 := by nlinarith
  have h3 : 0 < ε ^ 3 := pow_pos h0 3
  have hε4 : ε ^ 4 ≤ ε ^ 3 / 10 := by
    have : ε ^ 4 = ε ^ 3 * ε := by ring
    rw [this]; nlinarith
  have hε3 : ε ^ 3 ≤ ε / 100 := by
    have : ε ^ 3 = ε * ε ^ 2 := by ring
    rw [this]; nlinarith
  have q1 : (15 / 2 * ε ^ 2) ^ 2 = 225 / 4 * ε ^ 4 := by ring
  have q2 : (7 / 2 * ε ^ 2) ^ 2 = 49 / 4 * ε ^ 4 := by ring
  have h24 : ε ^ 4 ≤ ε ^ 2 / 100 := by
    have : ε ^ 4 = ε ^ 2 * ε ^ 2 := by ring
    rw [this]; nlinarith [sq_nonneg ε]
  have heA : A - 1 - 15 / 4 * ε ^ 2 ≤ 57 * ε ^ 4 := by linarith
  have heA0 : 0 ≤ A - 1 - 15 / 4 * ε ^ 2 := by linarith
  have hA' : A - 1 ≤ 10 * ε ^ 2 := by linarith
  have hA0 : 0 ≤ A - 1 := by nlinarith [sq_nonneg ε]
  have hB0 : 0 ≤ B - 1 := by nlinarith [sq_nonneg ε]
  have hB' : B - 1 ≤ 2 * ε ^ 2 := by linarith
  have hs0 : 0 ≤ s := by rw [hs]; nlinarith
  have hse : s - 2 * ε = 2 * ε * (B - 1) := by rw [hs]; ring
  have hes0 : 0 ≤ s - 2 * ε := by rw [hse]; positivity
  have hes : s - 2 * ε ≤ 4 * ε ^ 3 := by
    rw [hse]
    have := mul_le_mul_of_nonneg_left hB' (by positivity : (0:ℝ) ≤ 2 * ε)
    have e : 2 * ε * (2 * ε ^ 2) = 4 * ε ^ 3 := by ring
    linarith
  have hsle : s ≤ 21 / 10 * ε := by linarith
  have hs3 : s ^ 3 ≤ 93 / 10 * ε ^ 3 := by
    have := pow_le_pow_left₀ hs0 hsle 3
    have e : (21 / 10 * ε) ^ 3 = 9261 / 1000 * ε ^ 3 := by ring
    linarith
  have haub : a ≤ 12 / 5 * ε := by linarith
  have hexp : A * (π + 2 * a) - (π + 4 * ε + 15 * π / 4 * ε ^ 2)
      = π * (A - 1 - 15 / 4 * ε ^ 2) + 2 * (s - 2 * ε) + 2 * (a - s) + 2 * (A - 1) * a := by
    rw [hs]; ring
  rw [hexp]
  have t1 : π * (A - 1 - 15 / 4 * ε ^ 2) ≤ 18 * ε ^ 3 := by
    have := mul_le_mul hπ.le heA heA0 (by norm_num)
    linarith
  have t2 : 2 * (A - 1) * a ≤ 50 * ε ^ 3 := by
    have := mul_le_mul hA' haub (by linarith) (by positivity)
    have e : 2 * (A - 1) * a = 2 * ((A - 1) * a) := by ring
    rw [e]
    have e2 : 10 * ε ^ 2 * (12 / 5 * ε) = 24 * ε ^ 3 := by ring
    linarith
  have n1 : 0 ≤ π * (A - 1 - 15 / 4 * ε ^ 2) := by positivity
  have ha0 : 0 ≤ a := by linarith
  have n2 : 0 ≤ 2 * (A - 1) * a := by positivity
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- **The quadratic model's bend is `4ε + (15π/4)ε²` up to `200 ε³`**, for `0 < ε ≤ 1/10`. -/
theorem closed_second_order {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 10) :
    |closed ε - (π + 4 * ε + 15 * π / 4 * ε ^ 2)| ≤ 200 * ε ^ 3 := by
  have hc0 : 0 ≤ 15 / 2 * ε ^ 2 := by positivity
  have hc1 : 15 / 2 * ε ^ 2 ≤ 1 / 10 := by nlinarith
  have hd0 : 0 ≤ 7 / 2 * ε ^ 2 := by positivity
  have hd1 : 7 / 2 * ε ^ 2 ≤ 1 / 10 := by nlinarith
  obtain ⟨hA1, hA2⟩ := inv_sqrt_bounds hc0 hc1
  obtain ⟨hB1, hB2⟩ := inv_sqrt_bounds hd0 hd1
  have ekk : kk ε = 1 - 15 / 2 * ε ^ 2 := rfl
  have eSS : SS ε = 1 - 7 / 2 * ε ^ 2 := rfl
  rw [← ekk] at hA1 hA2
  rw [← eSS] at hB1 hB2
  have hB0 : 0 ≤ 1 / √(SS ε) := by positivity
  have hs0 : 0 ≤ 2 * ε * (1 / √(SS ε)) := by positivity
  have hsle : 2 * ε * (1 / √(SS ε)) ≤ 1 := by
    have : 1 / √(SS ε) ≤ 1 + (7 / 2 * ε ^ 2) / 2 + (7 / 2 * ε ^ 2) ^ 2 := hB2
    have hε2 : ε ^ 2 ≤ 1 / 100 := by nlinarith
    have : (7 / 2 * ε ^ 2) ^ 2 ≤ 1 / 100 := by nlinarith [sq_nonneg ε]
    nlinarith
  obtain ⟨ha1, ha2⟩ := arcsin_bounds hs0 hsle
  have key := alg_second_order h0 h1 hA1 hA2 hB1 hB2 rfl ha1 ha2
  have e : closed ε = 1 / √(kk ε) * (π + 2 * arcsin (2 * ε * (1 / √(SS ε)))) := by
    unfold closed; ring
  rw [e]
  exact key

/-! ## The bend of the rule's own index at second order -/

/-- The turning point of the exact rule: positive, the ray inside it has `x² < n²(εx)`. -/
def IsTurning (ε x0 : ℝ) : Prop :=
  0 < x0 ∧ nsq (ε * x0) = x0 ^ 2 ∧ ∀ x, 0 ≤ x → x < x0 → x ^ 2 < nsq (ε * x)

/-- **The named residual (not proved).** Dropping the cubic term `U³ Q(U)` of the index
squared changes the sweep by at most `K ε³`, for small `ε`. The point is a square-root
end point that moves with `ε`; it needs a uniform estimate near the turning point. -/
def TruncationBound : Prop :=
  ∃ K : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 10 → ∀ x0 : ℝ, IsTurning ε x0 →
    |sweep nsq ε x0 - sweep nq ε (x0q ε)| ≤ K * ε ^ 3

/-- **Second order for the rule's own index, given the residual.** -/
theorem bend_second_order_of_truncation (hT : TruncationBound) :
    ∃ K : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 10 → ∀ x0 : ℝ, IsTurning ε x0 →
      |bend nsq ε x0 - (4 * ε + 15 * π / 4 * ε ^ 2)| ≤ K * ε ^ 3 := by
  obtain ⟨K, hK⟩ := hT
  refine ⟨K + 200, fun ε h0 h1 x0 hx => ?_⟩
  have h1' := hK ε h0 h1 x0 hx
  have h2 := closed_second_order h0 h1
  rw [← sweep_quad h0 h1] at h2
  unfold bend
  have h3 : 0 < ε ^ 3 := pow_pos h0 3
  rw [abs_le] at h1' h2 ⊢
  constructor <;> nlinarith [h1'.1, h1'.2, h2.1, h2.2]

end

end TopDown.Statics.Rule.BendingSecondOrder
