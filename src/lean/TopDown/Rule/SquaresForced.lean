import TopDown.Rule.Bottom

/-!
# Squares are forced by the event, not put in (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-008, BOT-009, BOT-020, QUA-022
**Shows:**
- Formalises top-down statements including event_forced_by_undoing, squares_follow, only_the_square_is_kept, only_the_square_among_sums, same_turn_nothing_happens, opposite_turn_is_the_rule.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Rule.SquaresForced

open TopDown.Rule.FourLinks

/-- **The event is forced without squares**: adds, takes as much of one as of the other, done
twice gives back what went in. -/
theorem event_forced_by_undoing (a b c d : ℝ) (alike1 : a = b ∨ a = -b) (alike2 : c = d ∨ c = -d)
    (undo : ∀ x y : ℝ, a * (a * x + b * y) + b * (c * x + d * y) = x ∧
      c * (a * x + b * y) + d * (c * x + d * y) = y) :
    a ^ 2 = 1 / 2 ∧ b = c ∧ d = -a := by
  have h10 := undo 1 0
  have h01 := undo 0 1
  simp only [mul_one, mul_zero, add_zero, zero_add] at h10 h01
  obtain ⟨e1, e2⟩ := h10
  obtain ⟨e3, e4⟩ := h01
  -- e1 : a*a + b*c = 1, e2 : c*a + d*c = 0, e3 : a*b + b*d = 0, e4 : c*b + d*d = 1
  have hb : b ≠ 0 := by
    intro hb0
    have ha0 : a = 0 := by rcases alike1 with h | h <;> rw [h, hb0] <;> simp
    rw [ha0, hb0] at e1; norm_num at e1
  have had : a + d = 0 := by
    have : b * (a + d) = 0 := by nlinarith
    exact (mul_eq_zero.mp this).resolve_left hb
  have hd : d = -a := by linarith
  have hbb : b ^ 2 = a ^ 2 := by rcases alike1 with h | h <;> rw [h] <;> ring
  have hcc : c ^ 2 = a ^ 2 := by rcases alike2 with h | h <;> rw [h, hd] <;> ring
  have hbc : (b * c) ^ 2 = (a ^ 2) ^ 2 := by rw [mul_pow, hbb, hcc]; ring
  have hbc1 : b * c = 1 - a ^ 2 := by nlinarith
  have ha : a ^ 2 = 1 / 2 := by
    rw [hbc1] at hbc; nlinarith
  refine ⟨ha, ?_, hd⟩
  have hprod : b * c = 1 / 2 := by rw [hbc1, ha]; norm_num
  have : (b - c) ^ 2 = 0 := by nlinarith
  nlinarith [pow_eq_zero_iff (two_ne_zero) |>.mp this]

/-- **The squares follow** (Pythagoras for the sum and the difference). -/
theorem squares_follow (a b : ℝ) (ha : a ^ 2 = 1 / 2) (hb : b ^ 2 = 1 / 2) (x y : ℝ) :
    (a * x + b * y) ^ 2 + (b * x + -a * y) ^ 2 = x ^ 2 + y ^ 2 := by
  have : (a * x + b * y) ^ 2 + (b * x + -a * y) ^ 2 = (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) := by ring
  rw [this, ha, hb]; ring

/-- **Of the powers, only the square is kept.** -/
theorem only_the_square_is_kept (r : ℝ) (hr : r ^ 2 = 1 / 2) (n : ℕ) (hn : n ≠ 0)
    (kept : ∀ x y : ℝ, (r * x + r * y) ^ n + (r * x - r * y) ^ n = x ^ n + y ^ n) : n = 2 := by
  have h := kept 1 0
  simp only [mul_one, mul_zero, add_zero, sub_zero, one_pow, zero_pow hn] at h
  have hrn : r ^ n = r ^ 2 := by rw [hr]; linarith
  have habs : |r| ^ n = |r| ^ 2 := by rw [← abs_pow, ← abs_pow, hrn]
  have hpos : 0 < |r| := by
    apply abs_pos.mpr
    intro h0; rw [h0] at hr; norm_num at hr
  have hne : |r| ≠ 1 := by
    intro h1
    have : r ^ 2 = 1 := by rw [← sq_abs, h1]; norm_num
    rw [hr] at this; norm_num at this
  exact pow_right_injective₀ hpos hne habs

/-- **Of all sums of powers, only the square (and a fixed number) is kept.** If `f(x) + f(y)`,
`f` a sum of powers of the amount, is kept by the event, then `f` has no power but the
second, beside a fixed number. -/
theorem only_the_square_among_sums (r : ℝ) (hr : r ^ 2 = 1 / 2) (f : Polynomial ℝ)
    (kept : ∀ x y : ℝ, f.eval (r * x + r * y) + f.eval (r * x - r * y) = f.eval x + f.eval y)
    (n : ℕ) (hn0 : n ≠ 0) (hn2 : n ≠ 2) : f.coeff n = 0 := by
  have h : (Polynomial.C 2 : Polynomial ℝ) * f.comp (Polynomial.C r * Polynomial.X) =
      f + Polynomial.C (f.eval 0) := by
    apply Polynomial.funext
    intro x
    have hx := kept x 0
    simp only [mul_zero, add_zero, sub_zero] at hx
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X,
      Polynomial.eval_add]
    linarith
  have hc := congrArg (fun p : Polynomial ℝ => p.coeff n) h
  simp only [Polynomial.coeff_C_mul, Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_add,
    Polynomial.coeff_C_of_ne_zero hn0, add_zero] at hc
  have hrn : r ^ n ≠ 1 / 2 := by
    intro hrn
    apply hn2
    have hpow : r ^ n = r ^ 2 := by rw [hr, hrn]
    have habs : |r| ^ n = |r| ^ 2 := by rw [← abs_pow, ← abs_pow, hpow]
    have hpos : 0 < |r| := by
      apply abs_pos.mpr
      intro h0; rw [h0] at hr; norm_num at hr
    have hne : |r| ≠ 1 := by
      intro h1
      have : r ^ 2 = 1 := by rw [← sq_abs, h1]; norm_num
      rw [hr] at this; norm_num at this
    exact pow_right_injective₀ hpos hne habs
  have : f.coeff n * (2 * r ^ n - 1) = 0 := by linarith
  rcases mul_eq_zero.mp this with h0 | h0
  · exact h0
  · exfalso; apply hrn; linarith

/-- **The same turn on every wire: nothing happens.** Every amount goes back along its own
link. -/
theorem same_turn_nothing_happens (b : ℝ) (x : Four ℝ) :
    tick b b x = (4 * b * x.1, 4 * b * x.2.1, 4 * b * x.2.2.1, 4 * b * x.2.2.2) := by
  rw [tick_is_rule]
  simp

/-- **Opposite turns on the sum and on the differences: the rule**, times `b`. -/
theorem opposite_turn_is_the_rule (b : ℝ) (x : Four ℝ) :
    tick (-b) b x = (-b * (2 * total x - 4 * x.1), -b * (2 * total x - 4 * x.2.1),
      -b * (2 * total x - 4 * x.2.2.1), -b * (2 * total x - 4 * x.2.2.2)) := by
  rw [tick_is_rule]
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

end TopDown.Rule.SquaresForced
