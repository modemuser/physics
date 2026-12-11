import TopDown.Statics.Green.LazyWalkCoins

/-!
# One axis to second order (theorem 1) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** none
**Shows:**
- Formalises top-down statements including log_one_sub_second, log_one_add_second, log_factor_second, log_ratio_second, log_c_bound, p_second.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Green.GreenSecondOrder

open TopDown.Statics.Green.GreenFunction TopDown.Statics.Green.LazyWalk TopDown.Statics.Green.LazyWalkCoins Finset

noncomputable section

/-! ### Two logs to second order -/

lemma log_one_sub_second {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    |Real.log (1 - x) + x + x ^ 2 / 2| ≤ 2 * x ^ 3 := by
  have hx : |x| < 1 := by rw [abs_of_nonneg h0]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hx 2
  have e : (∑ i ∈ range 2, x ^ (i + 1) / ((i : ℝ) + 1)) = x + x ^ 2 / 2 := by
    norm_num [sum_range_succ]
  rw [e, abs_of_nonneg h0] at h
  have hd : x ^ 3 / (1 - x) ≤ 2 * x ^ 3 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [pow_nonneg h0 3]
  calc |Real.log (1 - x) + x + x ^ 2 / 2| = |x + x ^ 2 / 2 + Real.log (1 - x)| := by ring_nf
    _ ≤ 2 * x ^ 3 := h.trans (by rw [show 2 + 1 = 3 by rfl]; exact hd)

lemma log_one_add_second {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) :
    |Real.log (1 + y) - y + y ^ 2 / 2| ≤ 2 * y ^ 3 := by
  have hx : |-y| < 1 := by rw [abs_neg, abs_of_nonneg h0]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hx 2
  have e : (∑ i ∈ range 2, (-y) ^ (i + 1) / ((i : ℝ) + 1)) = -y + y ^ 2 / 2 := by
    norm_num [sum_range_succ]
  rw [e, abs_neg, abs_of_nonneg h0, sub_neg_eq_add] at h
  have hd : y ^ 3 / (1 - y) ≤ 2 * y ^ 3 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [pow_nonneg h0 3]
  calc |Real.log (1 + y) - y + y ^ 2 / 2| = |-y + y ^ 2 / 2 + Real.log (1 + y)| := by ring_nf
    _ ≤ 2 * y ^ 3 := h.trans (by rw [show 2 + 1 = 3 by rfl]; exact hd)

/-! ### One factor, then the product -/

/-- One factor `(n−m)/(n+m+1)` to second order (needs `2(m+1) ≤ n`). -/
lemma log_factor_second {n m : ℕ} (hn : 0 < n) (hm : 2 * (m + 1) ≤ n) :
    |Real.log (((n : ℝ) - m) / (n + m + 1)) - (-(2 * (m : ℝ) + 1) / n + (2 * (m : ℝ) + 1) / (2 * n ^ 2))|
      ≤ 4 * ((m : ℝ) + 1) ^ 3 / n ^ 3 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : 2 * ((m : ℝ) + 1) ≤ n := by exact_mod_cast hm
  set a : ℝ := m / n with ha
  set b : ℝ := (m + 1) / n with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hb1 : b ≤ 1 / 2 := by rw [hb, div_le_iff₀ hn']; linarith
  have hab : a ≤ b := by rw [ha, hb]; gcongr; linarith
  have ha1 : a ≤ 1 / 2 := hab.trans hb1
  have hA : 0 < 1 - a := by linarith
  have hB : 0 < 1 + b := by linarith
  have hsplit : ((n : ℝ) - m) / (n + m + 1) = (1 - a) / (1 + b) := by
    rw [ha, hb]; field_simp; ring
  rw [hsplit, Real.log_div hA.ne' hB.ne']
  have e1 := log_one_sub_second ha0 ha1
  have e2 := log_one_add_second hb0 hb1
  have hmain : -(2 * (m : ℝ) + 1) / n + (2 * (m : ℝ) + 1) / (2 * n ^ 2) = -(a + b) - a ^ 2 / 2 + b ^ 2 / 2 := by
    rw [ha, hb]; field_simp; ring
  rw [hmain]
  have ha3 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ ha0 hab 3
  have hb3 : 4 * ((m : ℝ) + 1) ^ 3 / n ^ 3 = 4 * b ^ 3 := by rw [hb, div_pow]; ring
  rw [hb3]
  have key : Real.log (1 - a) - Real.log (1 + b) - (-(a + b) - a ^ 2 / 2 + b ^ 2 / 2) =
      (Real.log (1 - a) + a + a ^ 2 / 2) - (Real.log (1 + b) - b + b ^ 2 / 2) := by ring
  rw [key]
  calc |(Real.log (1 - a) + a + a ^ 2 / 2) - (Real.log (1 + b) - b + b ^ 2 / 2)|
      ≤ |Real.log (1 - a) + a + a ^ 2 / 2| + |Real.log (1 + b) - b + b ^ 2 / 2| := abs_sub _ _
    _ ≤ 2 * a ^ 3 + 2 * b ^ 3 := add_le_add e1 e2
    _ ≤ 4 * b ^ 3 := by linarith

/-- **The ratio to second order**: `|log(C(2n,n+k)/C(2n,n)) + k²/n − k²/(2n²)| ≤ 4k⁴/n³`
for `2k ≤ n`. -/
theorem log_ratio_second {n : ℕ} (hn : 0 < n) :
    ∀ k : ℕ, 2 * k ≤ n →
      |Real.log (b n k / b n 0) - (-(k : ℝ) ^ 2 / n + (k : ℝ) ^ 2 / (2 * n ^ 2))| ≤ 4 * (k : ℝ) ^ 4 / n ^ 3 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  intro k
  induction k with
  | zero =>
    intro _
    have hb0 := b_pos (n := n) (k := 0) (Nat.zero_le n)
    simp [div_self hb0.ne']
  | succ m ih =>
    intro hm
    have hmn : m < n := by omega
    have hb0 := b_pos (n := n) (k := 0) (Nat.zero_le n)
    have hbm := b_pos (n := n) (k := m) hmn.le
    have hm' : (m : ℝ) < n := by exact_mod_cast hmn
    have hfac : 0 < ((n : ℝ) - m) / (n + m + 1) := div_pos (by linarith) (by positivity)
    have hstep : b n (m + 1) / b n 0 = (b n m / b n 0) * (((n : ℝ) - m) / (n + m + 1)) := by
      rw [b_succ hmn]; ring
    rw [hstep, Real.log_mul (div_pos hbm hb0).ne' hfac.ne']
    have h1 := ih (by omega)
    have h2 := log_factor_second hn hm
    have hmain : -((m + 1 : ℕ) : ℝ) ^ 2 / n + ((m + 1 : ℕ) : ℝ) ^ 2 / (2 * n ^ 2) =
        (-(m : ℝ) ^ 2 / n + (m : ℝ) ^ 2 / (2 * n ^ 2)) +
          (-(2 * (m : ℝ) + 1) / n + (2 * (m : ℝ) + 1) / (2 * n ^ 2)) := by
      push_cast; field_simp; ring
    rw [hmain]
    have hsum : 4 * (m : ℝ) ^ 4 / n ^ 3 + 4 * ((m : ℝ) + 1) ^ 3 / n ^ 3 ≤ 4 * ((m + 1 : ℕ) : ℝ) ^ 4 / n ^ 3 := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      push_cast
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith [pow_nonneg hm0 3, pow_nonneg hm0 2, mul_nonneg hm0 (pow_nonneg hm0 2)]
    calc |Real.log (b n m / b n 0) + Real.log (((n : ℝ) - m) / (n + m + 1)) -
          ((-(m : ℝ) ^ 2 / n + (m : ℝ) ^ 2 / (2 * n ^ 2)) +
            (-(2 * (m : ℝ) + 1) / n + (2 * (m : ℝ) + 1) / (2 * n ^ 2)))|
        = |(Real.log (b n m / b n 0) - (-(m : ℝ) ^ 2 / n + (m : ℝ) ^ 2 / (2 * n ^ 2))) +
            (Real.log (((n : ℝ) - m) / (n + m + 1)) -
              (-(2 * (m : ℝ) + 1) / n + (2 * (m : ℝ) + 1) / (2 * n ^ 2)))| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ 4 * (m : ℝ) ^ 4 / n ^ 3 + 4 * ((m : ℝ) + 1) ^ 3 / n ^ 3 := add_le_add h1 h2
      _ ≤ _ := hsum

/-! ### Theorem 1: one axis -/

/-- The central term on logs: `|log(c n) + ½·log(πn)| ≤ 1/(6n)`. -/
lemma log_c_bound {n : ℕ} (hn : 0 < n) :
    |Real.log (c n) + Real.log (Real.pi * n) / 2| ≤ 1 / (6 * n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hl, hu⟩ := c_bounds hn.ne'
  have hpn : 0 < Real.pi * n := by positivity
  have hs : 0 < √(Real.pi * n) := Real.sqrt_pos.mpr hpn
  have hcs : 0 < c n * √(Real.pi * n) := mul_pos (c_pos n) hs
  have hlog : Real.log (c n * √(Real.pi * n)) = Real.log (c n) + Real.log (Real.pi * n) / 2 := by
    rw [Real.log_mul (c_pos n).ne' hs.ne', Real.log_sqrt hpn.le]
  rw [← hlog, abs_le]
  constructor
  · have := Real.log_le_log (Real.exp_pos _) hl; rw [Real.log_exp] at this; linarith
  · have := Real.log_le_log hcs hu; rw [Real.log_exp] at this
    have h24 : 1 / (24 * (n : ℝ)) ≤ 1 / (6 * n) := by gcongr; linarith
    linarith

/-- **Theorem 1 (one axis, second order).** For `n ≥ 1` and `2|k| ≤ n`,
`log p n k = −½·log(πn) − k²/n + k²/(2n²) + R` with `|R| ≤ 1/(6n) + 4k⁴/n³`. -/
theorem p_second {n : ℕ} {k : ℤ} (hn : 0 < n) (hk : 2 * |k| ≤ n) :
    |Real.log (p n k) - (-(Real.log (Real.pi * n)) / 2 - (k : ℝ) ^ 2 / n + (k : ℝ) ^ 2 / (2 * n ^ 2))|
      ≤ 1 / (6 * n) + 4 * (k : ℝ) ^ 4 / n ^ 3 := by
  have hk' : |k| ≤ n := by have := abs_nonneg k; omega
  have hkn : 2 * k.natAbs ≤ n := by
    have h := hk; rw [Int.abs_eq_natAbs] at h; omega
  have hb0 := b_pos (n := n) (k := 0) (Nat.zero_le n)
  have hbk := b_pos (n := n) (k := k.natAbs) (by omega)
  rw [p_eq hk', Real.log_mul (c_pos n).ne' (div_pos hbk hb0).ne']
  have h1 := log_c_bound hn
  have h2 := log_ratio_second hn k.natAbs hkn
  have hsq : ((k.natAbs : ℕ) : ℝ) ^ 2 = (k : ℝ) ^ 2 := sq_natAbs k
  have h4 : ((k.natAbs : ℕ) : ℝ) ^ 4 = (k : ℝ) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, hsq]
  rw [hsq, h4] at h2
  calc |Real.log (c n) + Real.log (b n k.natAbs / b n 0) -
        (-(Real.log (Real.pi * n)) / 2 - (k : ℝ) ^ 2 / n + (k : ℝ) ^ 2 / (2 * n ^ 2))|
      = |(Real.log (c n) + Real.log (Real.pi * n) / 2) +
          (Real.log (b n k.natAbs / b n 0) - (-(k : ℝ) ^ 2 / n + (k : ℝ) ^ 2 / (2 * n ^ 2)))| := by
        ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add h1 h2

/-- Theorem 1 in the brief's product form: `p n k = (πn)^{−1/2}·exp(−k²/n)·exp(k²/(2n²) + R)`. -/
theorem p_second_exp {n : ℕ} {k : ℤ} (hn : 0 < n) (hk : 2 * |k| ≤ n) :
    ∃ R, |R| ≤ 1 / (6 * n) + 4 * (k : ℝ) ^ 4 / n ^ 3 ∧
      p n k = (√(Real.pi * n))⁻¹ * Real.exp (-(k : ℝ) ^ 2 / n) * Real.exp ((k : ℝ) ^ 2 / (2 * n ^ 2) + R) := by
  have hk' : |k| ≤ n := by have := abs_nonneg k; omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpn : 0 < Real.pi * n := by positivity
  have hp : 0 < p n k := by
    have hkn : k.natAbs ≤ n := natAbs_le hk'
    rw [p_eq hk']; exact mul_pos (c_pos n) (div_pos (b_pos hkn) (b_pos (Nat.zero_le n)))
  refine ⟨Real.log (p n k) - (-(Real.log (Real.pi * n)) / 2 - (k : ℝ) ^ 2 / n + (k : ℝ) ^ 2 / (2 * n ^ 2)),
    p_second hn hk, ?_⟩
  have hs : (√(Real.pi * n))⁻¹ = Real.exp (-(Real.log (Real.pi * n)) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpn.le, Real.rpow_def_of_pos hpn]; congr 1; ring
  rw [hs, ← Real.exp_add, ← Real.exp_add]
  conv_lhs => rw [← Real.exp_log hp]
  congr 1; ring

end

end TopDown.Statics.Green.GreenSecondOrder
