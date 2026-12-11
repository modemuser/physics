import TopDown.Statics.Rule.BendingSecondOrder

/-!
# STA-042: the truncation estimate, and the bend at second order for the exact index (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-042
**Shows:**
- `truncation_explicit` and `truncationBound`: for `0 < ε ≤ 1/10` and any turning point `x0` of the exact index (`IsTurning`), the sweep of the exact index and the sweep of the quadratic model differ by at most `12000 ε³`.
- `bend_second_order_exact`: so for the exact index the bend is `4ε + (15π/4)ε²` up to `12200 ε³`, for `0 < ε ≤ 1/10`. No hypothesis other than the turning point.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Second order is proven in TopDown/Statics/Rule/BendingSecondOrder and TopDown/Statics/Rule/BendingTruncation for the rule's own index n^2 = (L/N)^2, with no hypothesis beyond the turning point: for 0 < M/b <= 1/10 the bend is 4M/b + (15.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Rule.BendingTruncation

open Real MeasureTheory TopDown.Statics.Rule.Defs TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Rule.BendingSecondOrder

noncomputable section

lemma hasDerivAt_neg2sqrt {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun s : ℝ => -2 * √(1 - s)) (1 / √(1 - t)) t := by
  have h1 : 0 < 1 - t := by linarith
  have hd : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have h2 := (Real.hasDerivAt_sqrt h1.ne').comp t hd
  have h3 := h2.const_mul (-2)
  refine h3.congr_deriv ?_
  have : 0 < √(1 - t) := Real.sqrt_pos.2 h1
  field_simp

lemma invsqrt_integral :
    IntervalIntegrable (fun t : ℝ => 1 / √(1 - t)) volume 0 1 ∧
    ∫ t in (0 : ℝ)..1, 1 / √(1 - t) = 2 := by
  have hcont : ContinuousOn (fun s : ℝ => -2 * √(1 - s)) (Set.Icc 0 1) := by
    apply Continuous.continuousOn; fun_prop
  have hd : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => -2 * √(1 - s)) (1 / √(1 - x)) x :=
    fun x hx => hasDerivAt_neg2sqrt hx.2
  have hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ 1 / √(1 - x) := fun x _ => by positivity
  have hint : IntervalIntegrable (fun t : ℝ => 1 / √(1 - t)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.integrableOn_deriv_of_nonneg hcont hd hpos
  refine ⟨hint, ?_⟩
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hd hint
  rw [this]
  simp

lemma pt_upper {F m t : ℝ} (hm : 0 < m) (ht : t < 1) (hF : m ^ 2 * (1 - t) ≤ F) :
    1 / √F ≤ (1 / m) * (1 / √(1 - t)) := by
  have h1 : 0 < 1 - t := by linarith
  have hs : 0 < √(1 - t) := Real.sqrt_pos.2 h1
  have hs2 : √(1 - t) ^ 2 = 1 - t := Real.sq_sqrt h1.le
  have hms : 0 < m * √(1 - t) := mul_pos hm hs
  have hle : m * √(1 - t) ≤ √F := by
    rw [Real.le_sqrt' hms, mul_pow, hs2]; exact hF
  have := one_div_le_one_div_of_le hms hle
  calc 1 / √F ≤ 1 / (m * √(1 - t)) := this
    _ = (1 / m) * (1 / √(1 - t)) := by rw [one_div_mul_one_div]

lemma int_of_lower {F : ℝ → ℝ} {m : ℝ} (hm : 0 < m) (hmeas : Measurable F) (hF1 : F 1 = 0)
    (hlow : ∀ t ∈ Set.Icc (0 : ℝ) 1, m ^ 2 * (1 - t) ≤ F t) :
    IntervalIntegrable (fun t => 1 / √(F t)) volume 0 1 ∧
    0 ≤ ∫ t in (0 : ℝ)..1, 1 / √(F t) ∧ ∫ t in (0 : ℝ)..1, 1 / √(F t) ≤ 2 / m := by
  obtain ⟨hI, hV⟩ := invsqrt_integral
  have hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 / √(F t) ≤ (1 / m) * (1 / √(1 - t)) := by
    intro t ht
    rcases ht.2.eq_or_lt with h | h
    · rw [h, hF1]; simp
    · exact pt_upper hm h (hlow t ht)
  have hg : IntervalIntegrable (fun t : ℝ => (1 / m) * (1 / √(1 - t))) volume 0 1 :=
    hI.const_mul _
  have hmeas' : Measurable (fun t => 1 / √(F t)) :=
    measurable_const.div (Real.continuous_sqrt.measurable.comp hmeas)
  have hint : IntervalIntegrable (fun t => 1 / √(F t)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hg' := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hg
    refine Integrable.mono' hg' hmeas'.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hb t ⟨ht.1.le, ht.2⟩
  refine ⟨hint, intervalIntegral.integral_nonneg zero_le_one (fun t _ => by positivity), ?_⟩
  have := intervalIntegral.integral_mono_on zero_le_one hint hg hb
  rw [intervalIntegral.integral_const_mul, hV] at this
  calc _ ≤ _ := this
    _ = 2 / m := by ring

lemma int_diff {F G : ℝ → ℝ} {m C : ℝ} (hm : 0 < m) (hC : 0 ≤ C)
    (hFm : Measurable F) (hGm : Measurable G) (hF1 : F 1 = 0) (hG1 : G 1 = 0)
    (hFl : ∀ t ∈ Set.Icc (0 : ℝ) 1, m ^ 2 * (1 - t) ≤ F t)
    (hGl : ∀ t ∈ Set.Icc (0 : ℝ) 1, m ^ 2 * (1 - t) ≤ G t)
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, |F t - G t| ≤ C * (1 - t)) :
    |(∫ t in (0 : ℝ)..1, 1 / √(F t)) - ∫ t in (0 : ℝ)..1, 1 / √(G t)| ≤ C / m ^ 3 := by
  obtain ⟨hI, hV⟩ := invsqrt_integral
  obtain ⟨hFi, -, -⟩ := int_of_lower hm hFm hF1 hFl
  obtain ⟨hGi, -, -⟩ := int_of_lower hm hGm hG1 hGl
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |1 / √(F t) - 1 / √(G t)| ≤ (C / (2 * m ^ 3)) * (1 / √(1 - t)) := by
    intro t ht
    rcases ht.2.eq_or_lt with h | h
    · rw [h, hF1, hG1]; simp
    · have h1 : 0 < 1 - t := by linarith
      have hs : 0 < √(1 - t) := Real.sqrt_pos.2 h1
      have hs2 : √(1 - t) ^ 2 = 1 - t := Real.sq_sqrt h1.le
      have hms : 0 < m * √(1 - t) := mul_pos hm hs
      have hFp : 0 < F t := lt_of_lt_of_le (by positivity) (hFl t ht)
      have hGp : 0 < G t := lt_of_lt_of_le (by positivity) (hGl t ht)
      have hu : m * √(1 - t) ≤ √(F t) := by
        rw [Real.le_sqrt' hms, mul_pow, hs2]; exact hFl t ht
      have hv : m * √(1 - t) ≤ √(G t) := by
        rw [Real.le_sqrt' hms, mul_pow, hs2]; exact hGl t ht
      set u := √(F t) with hudef
      set v := √(G t) with hvdef
      set s := √(1 - t) with hsdef
      have hu0 : 0 < u := lt_of_lt_of_le hms hu
      have hv0 : 0 < v := lt_of_lt_of_le hms hv
      have hu2 : u ^ 2 = F t := Real.sq_sqrt hFp.le
      have hv2 : v ^ 2 = G t := Real.sq_sqrt hGp.le
      have hd := hD t ht
      have hdd : |v - u| * (u + v) ≤ C * s ^ 2 := by
        have : |v - u| * (u + v) = |G t - F t| := by
          rw [← hu2, ← hv2, ← abs_of_pos (add_pos hu0 hv0), ← abs_mul]
          congr 1; ring
        rw [this, abs_sub_comm, hs2]; exact hd
      have e : 1 / u - 1 / v = (v - u) / (u * v) := by field_simp
      rw [e, abs_div, abs_of_pos (mul_pos hu0 hv0)]
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hu0 hv0) (by positivity)]
      have h2 : |v - u| * (2 * m * s) ≤ C * s ^ 2 := by
        have : |v - u| * (2 * m * s) ≤ |v - u| * (u + v) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        linarith
      have h3 : m ^ 2 * s ^ 2 ≤ u * v := by nlinarith
      have h4 : |v - u| * (2 * m ^ 3 * s) ≤ C * (m ^ 2 * s ^ 2) := by
        have := mul_le_mul_of_nonneg_left h2 (sq_nonneg m)
        nlinarith
      have h5 : C * (m ^ 2 * s ^ 2) ≤ C * (u * v) := mul_le_mul_of_nonneg_left h3 hC
      nlinarith
  have hg : IntervalIntegrable (fun t : ℝ => (C / (2 * m ^ 3)) * (1 / √(1 - t))) volume 0 1 :=
    hI.const_mul _
  have hdiff := hFi.sub hGi
  have hgi : ∫ t in (0 : ℝ)..1, (C / (2 * m ^ 3)) * (1 / √(1 - t)) = C / m ^ 3 := by
    rw [intervalIntegral.integral_const_mul, hV]; field_simp
  have hup := intervalIntegral.integral_mono_on zero_le_one hdiff hg
    (fun t ht => (abs_le.1 (hpt t ht)).2)
  have hgn : IntervalIntegrable
      (fun t : ℝ => -((C / (2 * m ^ 3)) * (1 / √(1 - t)))) volume 0 1 := hg.neg
  have hlo := intervalIntegral.integral_mono_on zero_le_one hgn hdiff
    (fun t ht => by have := (abs_le.1 (hpt t ht)).1; simpa using this)
  rw [intervalIntegral.integral_sub hFi hGi] at hup hlo
  rw [intervalIntegral.integral_neg, hgi] at hlo
  rw [hgi] at hup
  rw [abs_le]
  exact ⟨by linarith, hup⟩

/-! ## The cubic remainder of the index squared is slowly varying -/

/-- The cubic remainder `n² − (quadratic part)` as a plain rational function. -/
def psi (W : ℝ) : ℝ := (1 + W / 2) ^ 6 / (1 - W / 2) ^ 2 - (1 + 4 * W + 15 / 2 * W ^ 2)

/-- Numerator of the derivative of `psi`: `psi' = Npsi / (1 − W/2)³`. -/
def Npsi (W : ℝ) : ℝ :=
  27 * W ^ 2 - 33 / 4 * W ^ 3 + 15 / 8 * W ^ 4 - 3 / 16 * W ^ 5 - 1 / 32 * W ^ 6

lemma psi_eq {U : ℝ} (h0 : 0 ≤ U) (hU : U < 2) : nsq U - nq U = psi U := by
  have hT : Tr U ≠ 0 := by unfold Tr; intro h; linarith
  have hH : Hr U ≠ 0 := by unfold Hr; intro h; linarith
  rw [nsq_eq hT hH]
  unfold psi nq Hr Tr
  ring

lemma psi_hasDeriv {W : ℝ} (hT : 1 - W / 2 ≠ 0) :
    HasDerivAt psi (Npsi W / (1 - W / 2) ^ 3) W := by
  have hH : HasDerivAt (fun w : ℝ => 1 + w / 2) (1 / 2) W := by
    simpa using ((hasDerivAt_id W).div_const 2).const_add 1
  have hTd : HasDerivAt (fun w : ℝ => 1 - w / 2) (-(1 / 2)) W := by
    simpa using ((hasDerivAt_id W).div_const 2).const_sub 1
  have h6 : HasDerivAt (fun w : ℝ => (1 + w / 2) ^ 6) (6 * (1 + W / 2) ^ 5 * (1 / 2)) W := by
    have h := (hasDerivAt_pow 6 (1 + W / 2)).comp W hH
    exact h.congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun w : ℝ => (1 - w / 2) ^ 2) (2 * (1 - W / 2) * (-(1 / 2))) W := by
    have h := (hasDerivAt_pow 2 (1 - W / 2)).comp W hTd
    exact h.congr_deriv (by norm_num)
  have hq := h6.div h2 (pow_ne_zero 2 hT)
  have e1 : HasDerivAt (fun w : ℝ => 4 * w) 4 W := by
    simpa using (hasDerivAt_id W).const_mul 4
  have e2 : HasDerivAt (fun w : ℝ => w ^ 2) (2 * W) W := by
    simpa using hasDerivAt_pow 2 W
  have hp : HasDerivAt (fun w : ℝ => 1 + 4 * w + 15 / 2 * w ^ 2) (4 + 15 * W) W :=
    ((e1.const_add 1).add (e2.const_mul (15 / 2))).congr_deriv (by ring)
  have h7 := hq.sub hp
  show HasDerivAt (fun w : ℝ => (1 + w / 2) ^ 6 / (1 - w / 2) ^ 2
    - (1 + 4 * w + 15 / 2 * w ^ 2)) _ W
  refine h7.congr_deriv ?_
  have hT3 : (1 - W / 2) ^ 3 ≠ 0 := pow_ne_zero 3 hT
  have hT2 : (2 - W) ≠ 0 := by intro h; apply hT; linarith
  rw [eq_div_iff hT3]
  unfold Npsi
  field_simp
  ring

lemma Npsi_bounds {W : ℝ} (h0 : 0 ≤ W) (h1 : W ≤ 1 / 5) :
    0 ≤ Npsi W / (1 - W / 2) ^ 3 ∧ Npsi W / (1 - W / 2) ^ 3 ≤ 50 * W ^ 2 := by
  have hT : 9 / 10 ≤ 1 - W / 2 := by linarith
  have hT3 : 729 / 1000 ≤ (1 - W / 2) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hT 3
    norm_num at this ⊢; linarith
  have hTp : 0 < (1 - W / 2) ^ 3 := by linarith
  have w2 : 0 ≤ W ^ 2 := sq_nonneg W
  have w3 : 0 ≤ W ^ 3 := pow_nonneg h0 3
  have w4 : W ^ 4 ≤ W ^ 3 / 5 := by
    have : W ^ 4 = W ^ 3 * W := by ring
    rw [this]; nlinarith
  have w4' : 0 ≤ W ^ 4 := pow_nonneg h0 4
  have w5 : 0 ≤ W ^ 5 := pow_nonneg h0 5
  have w6 : 0 ≤ W ^ 6 := pow_nonneg h0 6
  have w3' : W ^ 3 ≤ W ^ 2 / 5 := by
    have : W ^ 3 = W ^ 2 * W := by ring
    rw [this]; nlinarith
  have w5' : W ^ 5 ≤ W ^ 4 / 5 := by
    have : W ^ 5 = W ^ 4 * W := by ring
    rw [this]; nlinarith
  have w6' : W ^ 6 ≤ W ^ 5 / 5 := by
    have : W ^ 6 = W ^ 5 * W := by ring
    rw [this]; nlinarith
  constructor
  · apply div_nonneg _ hTp.le
    unfold Npsi
    nlinarith
  · rw [div_le_iff₀ hTp]
    unfold Npsi
    nlinarith

/-- **The cubic remainder is monotone and nearly flat**: for `0 ≤ V ≤ U ≤ 1/5`,
`0 ≤ psi U − psi V ≤ 50 U² (U − V)`. -/
lemma psi_lip {V U : ℝ} (hV : 0 ≤ V) (hVU : V ≤ U) (hU : U ≤ 1 / 5) :
    0 ≤ psi U - psi V ∧ psi U - psi V ≤ 50 * U ^ 2 * (U - V) := by
  have hD : ∀ W ∈ Set.Icc V U, HasDerivAt psi (Npsi W / (1 - W / 2) ^ 3) W := by
    intro W hW
    apply psi_hasDeriv
    have := hW.2; intro h; linarith
  have hcont : ContinuousOn psi (Set.Icc V U) := fun W hW => (hD W hW).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ psi (interior (Set.Icc V U)) := by
    rw [interior_Icc]
    exact fun W hW => (hD W ⟨hW.1.le, hW.2.le⟩).differentiableAt.differentiableWithinAt
  have hder : ∀ W ∈ interior (Set.Icc V U), deriv psi W = Npsi W / (1 - W / 2) ^ 3 := by
    intro W hW
    rw [interior_Icc] at hW
    exact (hD W ⟨hW.1.le, hW.2.le⟩).deriv
  have hmem : V ∈ Set.Icc V U := ⟨le_rfl, hVU⟩
  have hmem' : U ∈ Set.Icc V U := ⟨hVU, le_rfl⟩
  constructor
  · have := (monotoneOn_of_deriv_nonneg (convex_Icc V U) hcont hdiff (fun W hW => by
      rw [hder W hW]
      rw [interior_Icc] at hW
      exact (Npsi_bounds (W := W) (by linarith [hW.1]) (by linarith [hW.2])).1)) hmem hmem' hVU
    linarith
  · exact (Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc V U) hcont hdiff
      (C := 50 * U ^ 2) (fun W hW => by
        rw [hder W hW]
        rw [interior_Icc] at hW
        have := (Npsi_bounds (W := W) (by linarith [hW.1]) (by linarith [hW.2])).2
        have hW2 : W ^ 2 ≤ U ^ 2 := by nlinarith [hW.1, hW.2]
        linarith) V hmem U hmem' hVU).trans (le_of_eq (by ring))

/-! ## The turning points -/

lemma phi_bounds {U : ℝ} (h0 : 0 ≤ U) (h1 : U ≤ 1 / 2) :
    0 ≤ nsq U - nq U ∧ nsq U - nq U ≤ 20 * U ^ 3 := by
  have e : nsq U - nq U = U ^ 3 * Qrem U := by rw [nsq_expand h0 (by linarith)]; ring
  obtain ⟨h2, h3⟩ := nsq_remainder_bound h0 h1
  have : 0 ≤ U ^ 3 := pow_nonneg h0 3
  rw [e]
  constructor <;> nlinarith

/-- The exact rule's turning point lies in `[1, 3/2]`, and `ε x0 ≤ 3/20`. -/
lemma turning_bounds {ε a : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 10) (ha : IsTurning ε a) :
    1 ≤ a ∧ a ≤ 3 / 2 := by
  obtain ⟨hpos, heq, hlt⟩ := ha
  have hUa : ε * a ≤ 1 / 2 := by
    by_contra hcon
    replace hcon := not_le.1 hcon
    have hx1 : 1 / (2 * ε) < a := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    have hh := hlt (1 / (2 * ε)) (by positivity) hx1
    have e : ε * (1 / (2 * ε)) = 1 / 2 := by field_simp
    rw [e] at hh
    have hn : nsq (1 / 2) = (5 / 4) ^ 6 / (3 / 4) ^ 2 := by
      rw [nsq_eq (by unfold Tr; norm_num) (by unfold Hr; norm_num)]
      unfold Hr Tr; norm_num
    rw [hn] at hh
    have h5 : 5 ≤ 1 / (2 * ε) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h25 : (25 : ℝ) ≤ (1 / (2 * ε)) ^ 2 := by nlinarith
    have : ((5 : ℝ) / 4) ^ 6 / (3 / 4) ^ 2 < 25 := by norm_num
    linarith
  have hU0 : 0 ≤ ε * a := by positivity
  obtain ⟨p0, p1⟩ := phi_bounds hU0 hUa
  rw [heq] at p0 p1
  unfold nq at p0 p1
  set U := ε * a with hUdef
  have hUa' : U ≤ a / 10 := by rw [hUdef]; nlinarith
  have hU2 : U ^ 2 ≤ a ^ 2 / 100 := by nlinarith
  have hU3 : U ^ 3 ≤ U ^ 2 / 2 := by nlinarith [sq_nonneg U]
  have hU4 : 0 ≤ U ^ 2 := sq_nonneg U
  constructor
  · nlinarith
  · nlinarith

lemma x0q_facts {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 10) :
    1 ≤ x0q ε ∧ x0q ε ≤ 3 / 2 ∧ 1 + 4 * ε * x0q ε = kk ε * x0q ε ^ 2 := by
  have hk := kk_pos h0 h1
  have hk1 : 37 / 40 ≤ kk ε := by unfold kk; nlinarith
  have hk2 : kk ε ≤ 1 := by unfold kk; nlinarith
  have hS : 0 < SS ε := by have := SS_gt h0 h1; nlinarith
  have hSle : SS ε ≤ 1 := by unfold SS; nlinarith
  have hkx := kx0q h0 h1
  have hsq : √(SS ε) ^ 2 = SS ε := Real.sq_sqrt hS.le
  have hs1 : √(SS ε) ≤ 1 := by
    rw [Real.sqrt_le_one]; exact hSle
  have hb0 := x0q_pos h0 h1
  have hge : kk ε - 2 * ε ≤ √(SS ε) := by
    have hp : 0 < kk ε - 2 * ε := by linarith
    have : kk ε - 2 * ε ≤ √(SS ε) := by
      rw [show kk ε - 2 * ε = √((kk ε - 2 * ε) ^ 2) from (Real.sqrt_sq hp.le).symm]
      apply Real.sqrt_le_sqrt
      have e2 : ε ^ 2 ≤ ε / 10 := by nlinarith
      have e3 : ε ^ 3 ≤ ε ^ 2 / 10 := by nlinarith [sq_nonneg ε]
      have e4 : ε ^ 4 ≤ ε ^ 2 / 100 := by nlinarith [sq_nonneg ε]
      unfold SS kk; nlinarith [sq_nonneg ε]
    exact this
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    replace h := not_le.1 h
    nlinarith
  · nlinarith
  · have h2 : (kk ε * x0q ε - 2 * ε) ^ 2 = SS ε := by rw [hkx, hsq]
    have h3 : kk ε * (1 + 4 * ε * x0q ε - kk ε * x0q ε ^ 2) = 0 := by
      have := SS_eq ε
      nlinarith
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h hk.ne'
    · linarith

/-! ## Rescaling to `[0, 1]` -/

lemma sweep_rescale (n2 : ℝ → ℝ) (ε a : ℝ) (ha : 0 < a) :
    sweep n2 ε a = 2 * a * ∫ t in (0 : ℝ)..1, 1 / √(n2 (ε * (a * t)) - (a * t) ^ 2) := by
  unfold sweep
  have := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun x => 1 / √(n2 (ε * x) - x ^ 2)) ha.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at this
  rw [this]
  field_simp

lemma nq_ident (ε x t : ℝ) :
    nq (ε * (x * t)) - (x * t) ^ 2
      = (nq (ε * x) - x ^ 2) + (1 - t) * (kk ε * x ^ 2 * (1 + t) - 4 * ε * x) := by
  unfold nq kk; ring

lemma nsq_meas (ε a : ℝ) : Measurable (fun t : ℝ => nsq (ε * (a * t)) - (a * t) ^ 2) := by
  unfold nsq Lr Nr Tr Hr
  fun_prop

lemma nq_meas (ε a : ℝ) : Measurable (fun t : ℝ => nq (ε * (a * t)) - (a * t) ^ 2) := by
  unfold nq
  fun_prop

/-! ## The estimate -/

lemma ab_close {ε a b : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 10) (ha1 : 1 ≤ a) (ha2 : a ≤ 3 / 2)
    (hb1 : 1 ≤ b) (heq : nsq (ε * a) = a ^ 2) (hbeq : 1 + 4 * ε * b = kk ε * b ^ 2) :
    0 ≤ a - b ∧ a - b ≤ 50 * ε ^ 3 := by
  have hk1 : 37 / 40 ≤ kk ε := by unfold kk; nlinarith
  have hε3 : 0 < ε ^ 3 := pow_pos h0 3
  have hεa : ε * a ≤ 3 / 20 := by nlinarith
  have hεa0 : 0 ≤ ε * a := by positivity
  obtain ⟨p0, p1⟩ := phi_bounds hεa0 (by linarith)
  rw [heq] at p0 p1
  have ha3 : a ^ 3 ≤ 27 / 8 := by
    have := pow_le_pow_left₀ (by linarith) ha2 3
    norm_num at this ⊢; linarith
  have hδ : a ^ 2 - nq (ε * a) ≤ 135 / 2 * ε ^ 3 := by
    have e : (ε * a) ^ 3 = ε ^ 3 * a ^ 3 := by ring
    nlinarith
  have hid : (a - b) * (kk ε * (a + b) - 4 * ε) = a ^ 2 - nq (ε * a) := by
    unfold nq; unfold kk at hbeq ⊢; linear_combination hbeq
  have hP : 29 / 20 ≤ kk ε * (a + b) - 4 * ε := by nlinarith
  have hd0 : 0 ≤ a - b := by
    by_contra h
    replace h := not_le.1 h
    nlinarith
  refine ⟨hd0, ?_⟩
  by_contra h
  replace h := not_le.1 h
  nlinarith

/-- Pure arithmetic: the rescaled integrand is bounded below by `(1−t)/4`. -/
lemma low_aux {ε k x t E : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 10) (hk : 37 / 40 ≤ k)
    (hx1 : 1 ≤ x) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hE : E ≤ 169 * ε ^ 3 * (1 - t)) :
    (1 / 2) ^ 2 * (1 - t) ≤ (1 - t) * (k * x ^ 2 * (1 + t) - 4 * ε * x) - E := by
  have h2 : 0 ≤ 1 - t := by linarith
  have e3 : ε ^ 3 ≤ 1 / 1000 := by nlinarith [sq_nonneg ε, pow_pos h0 3]
  have hc : 1 / 4 ≤ k * x ^ 2 * (1 + t) - 4 * ε * x - 169 * ε ^ 3 := by
    have h3 : k * x ^ 2 ≤ k * x ^ 2 * (1 + t) := by
      have : 0 ≤ k * x ^ 2 * t := by positivity
      nlinarith
    have h4 : 37 / 40 * x ^ 2 ≤ k * x ^ 2 := by nlinarith [sq_nonneg x]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hc h2]

/-- Pure arithmetic: the difference of the two rescaled integrands. -/
lemma diff_aux {ε k a b t E : ℝ} (h0 : 0 < ε) (hk2 : k ≤ 1) (hk0 : 0 ≤ k)
    (ha1 : 1 ≤ a) (ha2 : a ≤ 3 / 2) (hb1 : 1 ≤ b) (hb2 : b ≤ 3 / 2)
    (hd0 : 0 ≤ a - b) (hd1 : a - b ≤ 50 * ε ^ 3) (hε : ε ≤ 1 / 10)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hE0 : 0 ≤ E) (hE1 : E ≤ 169 * ε ^ 3 * (1 - t)) :
    |(1 - t) * ((a - b) * (k * (1 + t) * (a + b) - 4 * ε)) - E| ≤ 470 * ε ^ 3 * (1 - t) := by
  have h2 : 0 ≤ 1 - t := by linarith
  have hε3 : 0 < ε ^ 3 := pow_pos h0 3
  have hY0 : -1 ≤ k * (1 + t) * (a + b) - 4 * ε := by
    have : 0 ≤ k * (1 + t) * (a + b) := by positivity
    linarith
  have hY1 : k * (1 + t) * (a + b) - 4 * ε ≤ 6 := by
    have : k * (1 + t) ≤ 1 * 2 := mul_le_mul hk2 (by linarith) (by linarith) (by norm_num)
    nlinarith
  have hX1 : (a - b) * (k * (1 + t) * (a + b) - 4 * ε) ≤ 300 * ε ^ 3 := by nlinarith
  have hX0 : -(50 * ε ^ 3) ≤ (a - b) * (k * (1 + t) * (a + b) - 4 * ε) := by nlinarith
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hX1 h2, mul_le_mul_of_nonneg_left hX0 h2]

/-- The exact side's rescaled integrand, as `(1−t)·(…)` minus a small nonnegative term. -/
lemma F_rep {ε a : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 10) (ha1 : 1 ≤ a) (ha2 : a ≤ 3 / 2)
    (heq : nsq (ε * a) = a ^ 2) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ E : ℝ, 0 ≤ E ∧ E ≤ 169 * ε ^ 3 * (1 - t) ∧
      nsq (ε * (a * t)) - (a * t) ^ 2
        = (1 - t) * (kk ε * a ^ 2 * (1 + t) - 4 * ε * a) - E := by
  have hεa : ε * a ≤ 3 / 20 := by nlinarith
  have hεa0 : 0 ≤ ε * a := by positivity
  have hpsiA : psi (ε * a) = a ^ 2 - nq (ε * a) := by
    rw [← psi_eq hεa0 (by linarith), heq]
  have hV0 : 0 ≤ ε * (a * t) := by positivity
  have hV1 : ε * (a * t) ≤ ε * a := by
    have : a * t ≤ a * 1 := mul_le_mul_of_nonneg_left ht1 (by linarith)
    nlinarith
  obtain ⟨q0, q1⟩ := psi_lip hV0 hV1 (by linarith)
  refine ⟨psi (ε * a) - psi (ε * (a * t)), q0, ?_, ?_⟩
  · have e : 50 * (ε * a) ^ 2 * (ε * a - ε * (a * t)) = 50 * ε ^ 3 * a ^ 3 * (1 - t) := by ring
    have h2 : 0 ≤ 1 - t := by linarith
    have ha3 : a ^ 3 ≤ 27 / 8 := by
      have := pow_le_pow_left₀ (by linarith) ha2 3
      norm_num at this ⊢; linarith
    have h3 : 50 * ε ^ 3 * a ^ 3 * (1 - t) ≤ 169 * ε ^ 3 * (1 - t) := by
      have : 50 * ε ^ 3 * a ^ 3 ≤ 169 * ε ^ 3 := by nlinarith [pow_pos h0 3]
      exact mul_le_mul_of_nonneg_right this h2
    linarith
  · have e1 := psi_eq hV0 (by linarith)
    have e2 := nq_ident ε a t
    rw [hpsiA]
    linarith

lemma G_rep {ε b : ℝ} (hbeq : 1 + 4 * ε * b = kk ε * b ^ 2) (t : ℝ) :
    nq (ε * (b * t)) - (b * t) ^ 2 = (1 - t) * (kk ε * b ^ 2 * (1 + t) - 4 * ε * b) := by
  have e := nq_ident ε b t
  have e0 : nq (ε * b) - b ^ 2 = 0 := by
    unfold nq; unfold kk at hbeq; linear_combination hbeq
  rw [e, e0]; ring

/-- **The truncation estimate, explicitly.** For `0 < ε ≤ 1/10`, dropping the cubic term of
the rule's index squared changes the sweep by at most `12000 ε³`. -/
theorem truncation_explicit {ε x0 : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 10)
    (hx : IsTurning ε x0) :
    |sweep nsq ε x0 - sweep nq ε (x0q ε)| ≤ 12000 * ε ^ 3 := by
  obtain ⟨ha1, ha2⟩ := turning_bounds h0 h1 hx
  obtain ⟨hpos, heq, -⟩ := hx
  obtain ⟨hb1, hb2, hbeq⟩ := x0q_facts h0 h1
  generalize x0 = a at *
  generalize x0q ε = b at *
  have hk1 : 37 / 40 ≤ kk ε := by unfold kk; nlinarith
  have hk2 : kk ε ≤ 1 := by unfold kk; nlinarith
  obtain ⟨hd0, hd1⟩ := ab_close h0 h1 ha1 ha2 hb1 heq hbeq
  have hb0 : 0 < b := by linarith
  have hFlow : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 / 2) ^ 2 * (1 - t) ≤ nsq (ε * (a * t)) - (a * t) ^ 2 := by
    intro t ht
    obtain ⟨E, -, hE1, hFe⟩ := F_rep h0 h1 ha1 ha2 heq ht.1 ht.2
    rw [hFe]
    exact low_aux h0 h1 hk1 ha1 ht.1 ht.2 hE1
  have hGlow : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 / 2) ^ 2 * (1 - t) ≤ nq (ε * (b * t)) - (b * t) ^ 2 := by
    intro t ht
    rw [G_rep hbeq t]
    have := low_aux (E := 0) h0 h1 hk1 hb1 ht.1 ht.2
      (mul_nonneg (by positivity) (by linarith [ht.2]))
    simpa using this
  have hD : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(nsq (ε * (a * t)) - (a * t) ^ 2) - (nq (ε * (b * t)) - (b * t) ^ 2)|
        ≤ 470 * ε ^ 3 * (1 - t) := by
    intro t ht
    obtain ⟨E, hE0, hE1, hFe⟩ := F_rep h0 h1 ha1 ha2 heq ht.1 ht.2
    rw [hFe, G_rep hbeq t]
    have := diff_aux h0 hk2 (by linarith) ha1 ha2 hb1 hb2 hd0 hd1 h1 ht.1 ht.2 hE0 hE1
    convert this using 2
    ring
  have hF1 : nsq (ε * (a * 1)) - (a * 1) ^ 2 = 0 := by rw [mul_one]; linarith
  have hG1 : nq (ε * (b * 1)) - (b * 1) ^ 2 = 0 := by
    rw [G_rep hbeq 1]; ring
  have hm : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨hFi, hJ0, hJ1⟩ := int_of_lower (F := fun t => nsq (ε * (a * t)) - (a * t) ^ 2)
    hm (nsq_meas ε a) hF1 hFlow
  have hdiff := int_diff (F := fun t => nsq (ε * (a * t)) - (a * t) ^ 2)
    (G := fun t => nq (ε * (b * t)) - (b * t) ^ 2) (m := 1 / 2) (C := 470 * ε ^ 3)
    hm (by positivity) (nsq_meas ε a) (nq_meas ε b) hF1 hG1 hFlow hGlow hD
  have hC : 470 * ε ^ 3 / (1 / 2) ^ 3 = 3760 * ε ^ 3 := by ring
  rw [hC] at hdiff
  rw [sweep_rescale nsq ε a hpos, sweep_rescale nq ε b hb0]
  set J := ∫ t in (0 : ℝ)..1, 1 / √(nsq (ε * (a * t)) - (a * t) ^ 2) with hJ
  set K := ∫ t in (0 : ℝ)..1, 1 / √(nq (ε * (b * t)) - (b * t) ^ 2) with hK
  have hJ1' : J ≤ 4 := by
    have : 2 / (1 / 2 : ℝ) = 4 := by norm_num
    linarith
  have e : 2 * a * J - 2 * b * K = 2 * ((a - b) * J + b * (J - K)) := by ring
  rw [e]
  have h1' : (a - b) * J ≤ 200 * ε ^ 3 := by
    nlinarith [mul_le_mul hd1 hJ1' hJ0 (by positivity : (0 : ℝ) ≤ 50 * ε ^ 3)]
  have h1'' : 0 ≤ (a - b) * J := mul_nonneg hd0 hJ0
  have h2' : |b * (J - K)| ≤ 3 / 2 * (3760 * ε ^ 3) := by
    rw [abs_mul, abs_of_pos hb0]
    exact mul_le_mul hb2 hdiff (abs_nonneg _) (by norm_num)
  rw [abs_le] at h2' ⊢
  constructor <;> nlinarith [h2'.1, h2'.2]

/-- **`TruncationBound` is true**, with `K = 12000`, on the whole range `0 < ε ≤ 1/10`. -/
theorem truncationBound : TruncationBound :=
  ⟨12000, fun _ h0 h1 _ hx => truncation_explicit h0 h1 hx⟩

/-- **Second order for the rule's own index, unconditionally** (apart from the by-hand step
from the null geodesic to the sweep integral): for `0 < ε ≤ 1/10` and the turning point `x0`
of the exact index, the bend is `4ε + (15π/4)ε²` up to `12200 ε³`. -/
theorem bend_second_order_exact {ε x0 : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 10)
    (hx : IsTurning ε x0) :
    |bend nsq ε x0 - (4 * ε + 15 * π / 4 * ε ^ 2)| ≤ 12200 * ε ^ 3 := by
  have h1' := truncation_explicit h0 h1 hx
  have h2 := closed_second_order h0 h1
  rw [← sweep_quad h0 h1] at h2
  unfold bend
  have h3 : 0 < ε ^ 3 := pow_pos h0 3
  rw [abs_le] at h1' h2 ⊢
  constructor <;> nlinarith [h1'.1, h1'.2, h2.1, h2.2]

/-! ## The turning point exists and is unique -/

/-- The turning point is unique. -/
theorem turning_unique {ε a a' : ℝ} (ha : IsTurning ε a) (ha' : IsTurning ε a') : a = a' := by
  obtain ⟨p, e, l⟩ := ha
  obtain ⟨p', e', l'⟩ := ha'
  rcases lt_trichotomy a a' with h | h | h
  · have := l' a p.le h; linarith
  · exact h
  · have := l a' p'.le h; linarith

/-- The exact index as a plain rational function of `x`, for the existence proof. -/
def gx (ε x : ℝ) : ℝ := (1 + ε * x / 2) ^ 6 / (1 - ε * x / 2) ^ 2 - x ^ 2

lemma gx_eq {ε x : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 10) (hx0 : 0 ≤ x) (hx1 : x ≤ 3 / 2) :
    nsq (ε * x) - x ^ 2 = gx ε x := by
  have hT : Tr (ε * x) ≠ 0 := by unfold Tr; intro h; nlinarith
  have hH : Hr (ε * x) ≠ 0 := by unfold Hr; intro h; nlinarith [mul_nonneg h0.le hx0]
  rw [nsq_eq hT hH]
  unfold gx Hr Tr
  ring

/-- **The exact index has a turning point, for every `0 < ε ≤ 1/10`.** -/
theorem exists_turning {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 10) : ∃ x0, IsTurning ε x0 := by
  have hcont : ContinuousOn (gx ε) (Set.Icc 0 (3 / 2)) := by
    unfold gx
    apply ContinuousOn.sub
    · apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro x hx
      apply pow_ne_zero
      have := hx.2
      intro h; nlinarith
    · fun_prop
  have hclosed : IsClosed (Set.Icc (0 : ℝ) (3 / 2) ∩ gx ε ⁻¹' Set.Iic 0) :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hcompact : IsCompact (Set.Icc (0 : ℝ) (3 / 2) ∩ gx ε ⁻¹' Set.Iic 0) :=
    isCompact_Icc.of_isClosed_subset hclosed Set.inter_subset_left
  have hne : (Set.Icc (0 : ℝ) (3 / 2) ∩ gx ε ⁻¹' Set.Iic 0).Nonempty := by
    refine ⟨3 / 2, ⟨by norm_num, le_rfl⟩, ?_⟩
    show gx ε (3 / 2) ≤ 0
    rw [← gx_eq h0 h1 (by norm_num) le_rfl]
    obtain ⟨p0, p1⟩ := phi_bounds (U := ε * (3 / 2)) (by positivity) (by linarith)
    unfold nq at p1
    have e3 : ε ^ 3 ≤ 1 / 1000 := by nlinarith [sq_nonneg ε, pow_pos h0 3]
    have e2 : ε ^ 2 ≤ 1 / 100 := by nlinarith
    have : (ε * (3 / 2)) ^ 3 = 27 / 8 * ε ^ 3 := by ring
    have : (ε * (3 / 2)) ^ 2 = 9 / 4 * ε ^ 2 := by ring
    nlinarith
  obtain ⟨x0, hleast⟩ := hcompact.exists_isLeast hne
  obtain ⟨⟨hx0a, hx0b⟩, hg0⟩ := hleast.1
  have hg0' : gx ε x0 ≤ 0 := hg0
  have g_zero : gx ε 0 = 1 := by unfold gx; norm_num
  have hx0pos : 0 < x0 := by
    rcases hx0a.eq_or_lt with h | h
    · rw [← h, g_zero] at hg0'; norm_num at hg0'
    · exact h
  have hivt := intermediate_value_Icc' hx0a (hcont.mono (Set.Icc_subset_Icc le_rfl hx0b))
  obtain ⟨c, hc, hgc⟩ := hivt ⟨hg0', by rw [g_zero]; norm_num⟩
  have hcS : c ∈ Set.Icc (0 : ℝ) (3 / 2) ∩ gx ε ⁻¹' Set.Iic 0 :=
    ⟨⟨hc.1, hc.2.trans hx0b⟩, by show gx ε c ≤ 0; rw [hgc]⟩
  have hcx : x0 ≤ c := hleast.2 hcS
  have hceq : c = x0 := le_antisymm hc.2 hcx
  rw [hceq] at hgc
  refine ⟨x0, hx0pos, ?_, ?_⟩
  · have := gx_eq h0 h1 hx0a hx0b
    rw [hgc] at this; linarith
  · intro x hx hxlt
    by_contra hcon
    replace hcon := not_lt.1 hcon
    have hxS : x ∈ Set.Icc (0 : ℝ) (3 / 2) ∩ gx ε ⁻¹' Set.Iic 0 := by
      refine ⟨⟨hx, by linarith⟩, ?_⟩
      show gx ε x ≤ 0
      rw [← gx_eq h0 h1 hx (by linarith)]
      linarith
    have := hleast.2 hxS
    linarith

end

end TopDown.Statics.Rule.BendingTruncation
