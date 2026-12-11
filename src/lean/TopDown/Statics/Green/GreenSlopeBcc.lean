import TopDown.Statics.Green.GreenSlopeLazy
import TopDown.Statics.Green.GreenFar

/-!
# F′ on BCC (theorem 4) and second order with no hypothesis (theorem 5) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-029, STA-034
**Shows:**
- Formalises top-down statements including Clazy_pos, even_cubic, mem_steps_iff, neg_mem_steps, step_sq, step_abs.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Green.GreenSlopeBcc

open TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Green.GreenFunction TopDown.Statics.Bodies.NewtonPotential TopDown.Statics.Green.LazyWalk TopDown.Statics.Green.LazyWalkCarry TopDown.Statics.Green.GreenTail
open TopDown.Statics.Green.GreenSlopeLazy TopDown.Statics.Green.GreenFar
open Finset

noncomputable section

lemma Clazy_pos : 0 < Clazy := by unfold Clazy; have := Real.pi_pos; positivity

/-! ### Even sites -/

/-- **Even sites.** `|G x − (2/π)/|x|| ≤ 8·Clazy/|x|³` for all-even `x` with `|x| ≥ 2`. -/
theorem even_cubic {x : Z3} (hx : AllEven x) (hr : 2 ≤ eucl x) :
    |G x - cBCC / eucl x| ≤ 8 * Clazy / eucl x ^ 3 := by
  have e1 : eucl x = 2 * eucl (half x) := by
    have := eucl_dbl (half x); rw [dbl_half hx] at this; exact this
  have e2 : G x = Gz (half x) := by
    have := Gz_eq_G (half x); rw [dbl_half hx] at this; exact this.symm
  have hy : 1 ≤ eucl (half x) := by linarith
  have hy0 : 0 < eucl (half x) := by linarith
  have h := F_prime_lazy hy
  rw [e1, e2]
  have ec : cBCC / (2 * eucl (half x)) = (1 / Real.pi) / eucl (half x) := by
    unfold cBCC; field_simp
  rw [ec]
  calc _ ≤ Clazy / eucl (half x) ^ 3 := h
    _ = 8 * Clazy / (2 * eucl (half x)) ^ 3 := by field_simp; ring

/-! ### The 8 steps -/

lemma mem_steps_iff {e : Z3} : e ∈ steps ↔ ∀ i, e i = 1 ∨ e i = -1 := by
  simp [steps, Fintype.mem_piFinset]

lemma neg_mem_steps {e : Z3} (he : e ∈ steps) : -e ∈ steps := by
  rw [mem_steps_iff] at he ⊢
  intro i; rcases he i with h | h <;> simp [h]

lemma step_sq {e : Z3} (he : e ∈ steps) (i : Fin 3) : ((e i : ℝ)) ^ 2 = 1 := by
  rcases mem_steps_iff.mp he i with h | h <;> simp [h]

lemma step_abs {e : Z3} (he : e ∈ steps) (i : Fin 3) : |((e i : ℝ))| = 1 := by
  rcases mem_steps_iff.mp he i with h | h <;> simp [h]

/-- `x·e`. -/
def dot (x e : Z3) : ℝ := ∑ i, (x i : ℝ) * (e i : ℝ)

/-- **The steps cancel to first order:** `Σₑ x·e = 0` (pair `e` with `−e`). -/
lemma sum_dot (x : Z3) : ∑ e ∈ steps, dot x e = 0 := by
  have h : ∑ e ∈ steps, dot x (-e) = ∑ e ∈ steps, dot x e :=
    Finset.sum_equiv (Equiv.neg Z3)
      (fun e => ⟨fun h => neg_mem_steps h, fun h => by simpa using neg_mem_steps h⟩)
      (fun e _ => rfl)
  have hneg : ∀ e, dot x (-e) = -dot x e := by
    intro e; unfold dot; rw [← sum_neg_distrib]; refine sum_congr rfl (fun i _ => ?_)
    simp
  simp only [hneg, sum_neg_distrib] at h
  linarith

lemma eucl_add_sq {e : Z3} (he : e ∈ steps) (x : Z3) :
    eucl (x + e) ^ 2 = eucl x ^ 2 + (2 * dot x e + 3) := by
  rw [eucl_sq, eucl_sq]
  unfold dot
  rw [Fin.sum_univ_three]
  have h0 := step_sq he 0; have h1 := step_sq he 1; have h2 := step_sq he 2
  simp only [Pi.add_apply, Int.cast_add]
  nlinarith [h0, h1, h2]

lemma abs_dot_le {e : Z3} (he : e ∈ steps) (x : Z3) : |dot x e| ≤ 3 * eucl x := by
  unfold dot
  rw [Fin.sum_univ_three]
  have hi : ∀ i, |(x i : ℝ) * (e i : ℝ)| ≤ eucl x := fun i => by
    rw [abs_mul, step_abs he i, mul_one]; exact abs_le_eucl x i
  calc _ ≤ |(x 0 : ℝ) * (e 0 : ℝ) + (x 1 : ℝ) * (e 1 : ℝ)| + |(x 2 : ℝ) * (e 2 : ℝ)| := abs_add_le _ _
    _ ≤ |(x 0 : ℝ) * (e 0 : ℝ)| + |(x 1 : ℝ) * (e 1 : ℝ)| + |(x 2 : ℝ) * (e 2 : ℝ)| := by
        gcongr; exact abs_add_le _ _
    _ ≤ 3 * eucl x := by linarith [hi 0, hi 1, hi 2]

/-! ### `1/|x|` to second order, by algebra -/

/-- `1/b − 1/a + h/(2a³) ∈ [0, 5h²/(2a⁵)]` when `b² = a² + h` and `b ≥ a/2`. -/
lemma inv_second {a b h : ℝ} (ha : 0 < a) (hb : a / 2 ≤ b) (hbh : b ^ 2 = a ^ 2 + h) :
    0 ≤ 1 / b - 1 / a + h / (2 * a ^ 3) ∧ 1 / b - 1 / a + h / (2 * a ^ 3) ≤ 5 * h ^ 2 / (2 * a ^ 5) := by
  have hb0 : 0 < b := by linarith
  have hh : h = b ^ 2 - a ^ 2 := by linarith
  have e : 1 / b - 1 / a + h / (2 * a ^ 3) = (b - a) ^ 2 * (b + 2 * a) / (2 * a ^ 3 * b) := by
    rw [hh]; field_simp; ring
  rw [e]
  constructor
  · positivity
  · rw [hh, div_le_div_iff₀ (by positivity) (by positivity)]
    have k : (b + 2 * a) * a ^ 2 ≤ 5 * b * (b + a) ^ 2 := by nlinarith [sq_nonneg b, mul_pos ha hb0]
    have hs : (b ^ 2 - a ^ 2) ^ 2 = (b - a) ^ 2 * (b + a) ^ 2 := by ring
    rw [hs]
    have hq : 0 ≤ (b - a) ^ 2 * (2 * a ^ 3) := by positivity
    calc (b - a) ^ 2 * (b + 2 * a) * (2 * a ^ 5) = (b - a) ^ 2 * (2 * a ^ 3) * ((b + 2 * a) * a ^ 2) := by ring
      _ ≤ (b - a) ^ 2 * (2 * a ^ 3) * (5 * b * (b + a) ^ 2) := mul_le_mul_of_nonneg_left k hq
      _ = 5 * ((b - a) ^ 2 * (b + a) ^ 2) * (2 * a ^ 3 * b) := by ring

/-! ### Odd sites -/

/-- **Odd sites.** `|G x − (2/π)/|x|| ≤ (64·Clazy + 405/π)/|x|³` for all-odd `x` with `|x| ≥ 8`. -/
theorem odd_cubic {x : Z3} (hx : AllOdd x) (hr : 8 ≤ eucl x) :
    |G x - cBCC / eucl x| ≤ (64 * Clazy + 405 / Real.pi) / eucl x ^ 3 := by
  set a := eucl x with hadef
  have ha : 0 < a := by linarith
  have ha3 : 0 < a ^ 3 := by positivity
  have hx0 : x ≠ 0 := fun h => by have := hx 0; rw [h] at this; simp at this
  have hG : G x = (∑ e ∈ steps, G (x + e)) / 8 := by
    rw [G_eq x]; simp only [hx0, ite_false, zero_add]; rfl
  have hC := Clazy_pos
  have hπ := Real.pi_pos
  -- each neighbour: far enough, and even
  have hb : ∀ e ∈ steps, a / 2 ≤ eucl (x + e) := by
    intro e he
    have h1 := eucl_add_sq he x
    have h2 := abs_dot_le he x
    rw [← hadef] at h1 h2
    have h3 := (abs_le.mp h2).1
    have hb0 := eucl_nonneg (x + e)
    nlinarith
  have hE : ∀ e ∈ steps, |G (x + e) - cBCC / eucl (x + e)| ≤ 64 * Clazy / a ^ 3 := by
    intro e he
    have hbe := hb e he
    have hb0 : 0 < eucl (x + e) := by linarith
    have h := even_cubic (even_of_odd_add hx he) (by linarith)
    refine h.trans ?_
    rw [div_le_div_iff₀ (by positivity) ha3]
    have : (a / 2) ^ 3 ≤ eucl (x + e) ^ 3 := pow_le_pow_left₀ (by positivity) hbe 3
    nlinarith
  -- the second-order remainder of `1/|x+e|`
  set Q : Z3 → ℝ := fun e => 1 / eucl (x + e) - 1 / a + (2 * dot x e + 3) / (2 * a ^ 3) with hQ
  have hQb : ∀ e ∈ steps, 0 ≤ Q e ∧ Q e ≤ 405 / (2 * a ^ 3) := by
    intro e he
    have h1 := eucl_add_sq he x
    rw [← hadef] at h1
    obtain ⟨l, u⟩ := inv_second ha (hb e he) h1
    refine ⟨l, u.trans ?_⟩
    have h2 := abs_dot_le he x
    rw [← hadef] at h2
    have hh : (2 * dot x e + 3) ^ 2 ≤ 81 * a ^ 2 := by
      have := abs_le.mp h2
      nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ 2 * a ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hh this]
  have hsumQ : ∑ e ∈ steps, Q e = ∑ e ∈ steps, 1 / eucl (x + e) - 8 / a + 12 / a ^ 3 := by
    simp only [hQ]
    rw [sum_add_distrib, sum_sub_distrib, sum_const, card_steps, ← sum_div, sum_add_distrib,
      ← mul_sum, sum_dot, sum_const, card_steps]
    simp only [nsmul_eq_mul]; push_cast; field_simp; ring
  have hQ0 : 0 ≤ ∑ e ∈ steps, Q e := sum_nonneg (fun e he => (hQb e he).1)
  have hQ1 : ∑ e ∈ steps, Q e ≤ 1620 / a ^ 3 := by
    calc ∑ e ∈ steps, Q e ≤ ∑ _e ∈ steps, 405 / (2 * a ^ 3) := sum_le_sum (fun e he => (hQb e he).2)
      _ = 1620 / a ^ 3 := by rw [sum_const, card_steps]; simp only [nsmul_eq_mul]; push_cast; field_simp; ring
  -- assemble
  set S := ∑ e ∈ steps, (G (x + e) - cBCC / eucl (x + e)) with hS
  have hSb : |S| ≤ 8 * (64 * Clazy / a ^ 3) := by
    calc |S| ≤ ∑ e ∈ steps, |G (x + e) - cBCC / eucl (x + e)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e ∈ steps, 64 * Clazy / a ^ 3 := sum_le_sum hE
      _ = 8 * (64 * Clazy / a ^ 3) := by rw [sum_const, card_steps]; simp
  have hsplit : G x - cBCC / a = S / 8 + cBCC / 8 * (∑ e ∈ steps, Q e) - cBCC * 12 / (8 * a ^ 3) := by
    rw [hG, hS, sum_sub_distrib, hsumQ]
    have : ∑ e ∈ steps, cBCC / eucl (x + e) = cBCC * ∑ e ∈ steps, 1 / eucl (x + e) := by
      rw [mul_sum]; refine sum_congr rfl (fun e _ => ?_); ring
    rw [this]; field_simp; ring
  rw [hsplit]
  have hc : cBCC = 2 / Real.pi := rfl
  have hcp : 0 < cBCC := by rw [hc]; positivity
  have hT : |cBCC / 8 * (∑ e ∈ steps, Q e) - cBCC * 12 / (8 * a ^ 3)| ≤ 405 / Real.pi / a ^ 3 := by
    have e405 : 405 / Real.pi / a ^ 3 = cBCC / 8 * (1620 / a ^ 3) := by rw [hc]; field_simp; ring
    rw [e405, abs_le]
    constructor
    · have : cBCC * 12 / (8 * a ^ 3) ≤ cBCC / 8 * (1620 / a ^ 3) := by
        rw [div_le_iff₀ (by positivity)]; field_simp; nlinarith
      nlinarith [mul_nonneg hcp.le hQ0]
    · have : 0 ≤ cBCC * 12 / (8 * a ^ 3) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hQ1 (by positivity : (0 : ℝ) ≤ cBCC / 8)]
  calc |S / 8 + cBCC / 8 * (∑ e ∈ steps, Q e) - cBCC * 12 / (8 * a ^ 3)|
      = |S / 8 + (cBCC / 8 * (∑ e ∈ steps, Q e) - cBCC * 12 / (8 * a ^ 3))| := by ring_nf
    _ ≤ |S / 8| + |cBCC / 8 * (∑ e ∈ steps, Q e) - cBCC * 12 / (8 * a ^ 3)| := abs_add_le _ _
    _ ≤ 64 * Clazy / a ^ 3 + 405 / Real.pi / a ^ 3 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        have : |S| / 8 ≤ 64 * Clazy / a ^ 3 := by rw [div_le_iff₀ (by norm_num)]; linarith
        linarith
    _ = (64 * Clazy + 405 / Real.pi) / a ^ 3 := by ring

/-! ### Theorem 4 and theorem 5 -/

variable {k : Z3 → ℝ} {lam : ℝ} {τ η : Z3 → ℝ}


/-- **Theorem 4: F′ on BCC, proved.** `|G x − (2/π)/|x|| ≤ (64·Clazy + 405/π)/|x|³` at every BCC site with
`|x| ≥ 8`. Run 933's named hypothesis F′ (Lawler–Limic 4.3.1) is now a theorem. -/
theorem F_prime_proved : BCCGreenAsymptotics3 cBCC := by
  refine ⟨64 * Clazy + 405 / Real.pi, 8, fun x hx hR => ?_⟩
  have hC := Clazy_pos
  have hπ := Real.pi_pos
  have hr0 : 0 < eucl x := by linarith
  rcases BCC_even_or_odd hx with he | ho
  · refine (even_cubic he (by linarith)).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : 0 ≤ 405 / Real.pi := by positivity
    linarith
  · exact odd_cubic ho hR

/-- **Theorem 5: run 933's second-order end theorem with no hypothesis.** Far from a point of
matter, the clock and ruler read off the counts are `1 − M/r + (M/r)²/2` and `1 + M/r + (M/r)²/4` up to
`O(r⁻³)`: isotropic Schwarzschild through second order (PPN `β = γ = 1`). No `hF3`. -/
theorem schwarzschild_second_order' (hs : BCCSteady k lam τ η) (hlam : 0 < lam)
    (hk : ∀ x, x ≠ 0 → k x = 0) (hk0 : 0 ≤ k 0) (hτ : ∀ x, 0 ≤ τ x)
    {n₀ : ℝ} (hn₀ : 0 < n₀) :
    let M := cBCC * source k lam τ
    ∃ K R, ∀ x, BCC x → R ≤ eucl x →
      |clockAt τ η x - (1 - M / eucl x + (M / eucl x) ^ 2 / 2)| ≤ K / eucl x ^ 3 ∧
      |rulerAt n₀ τ η x - (1 + M / eucl x + (M / eucl x) ^ 2 / 4)| ≤ K / eucl x ^ 3 :=
  schwarzschild_second_order hs hlam hk hk0 hτ hn₀ F_prime_proved

end

end TopDown.Statics.Green.GreenSlopeBcc
