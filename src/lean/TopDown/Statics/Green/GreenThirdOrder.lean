import TopDown.Statics.Green.GreenConstants

/-!
# Run 968 step 3, part 1 — one axis to third order (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** none
**Shows:**
- Formalises top-down statements including stirling_step, stirling_ge, log_c_second, log1m4, log1p4, log_factor3.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Green.GreenThirdOrder

open TopDown.Statics.Green.GreenFunction TopDown.Statics.Green.LazyWalk TopDown.Statics.Green.LazyWalkCoins TopDown.Statics.Green.GreenTail TopDown.Statics.Green.GreenSecondOrder TopDown.Statics.Green.GreenConstants
open Finset Filter Topology

noncomputable section

/-! ### Stirling's central term to `O(1/n²)` -/

open Stirling in
lemma stirling_step (m : ℕ) :
    1 / (3 * (2 * ((m : ℝ) + 1) + 1) ^ 2) ≤ Real.log (stirlingSeq (m + 1)) - Real.log (stirlingSeq (m + 2)) := by
  have h := log_stirlingSeq_sdiff_hasSum m
  have h0 := le_hasSum h 0 (fun j _ => by positivity)
  refine le_trans (le_of_eq ?_) h0
  push_cast; field_simp; ring

open Stirling in
/-- **Robbins' lower bound**: `stirlingSeq n ≥ √π·e^{1/(12n+6)}` for `n ≥ 1`. -/
theorem stirling_ge {n : ℕ} (hn : n ≠ 0) :
    √Real.pi * Real.exp (1 / (12 * n + 6)) ≤ stirlingSeq n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set f : ℕ → ℝ := fun m => Real.log (stirlingSeq (m + 1)) - 1 / (12 * ((m : ℝ) + 1) + 6) with hf
  have hanti : Antitone f := by
    refine antitone_nat_of_succ_le (fun m => ?_)
    have h := stirling_step m
    simp only [hf]; push_cast
    have e : 1 / (12 * ((m : ℝ) + 1) + 6) - 1 / (12 * ((m : ℝ) + 1 + 1) + 6) =
        1 / (3 * (2 * (m : ℝ) + 3) * (2 * (m : ℝ) + 5)) := by field_simp; ring
    have hle : 1 / (3 * (2 * (m : ℝ) + 3) * (2 * (m : ℝ) + 5)) ≤ 1 / (3 * (2 * ((m : ℝ) + 1) + 1) ^ 2) := by
      apply one_div_le_one_div_of_le (by positivity); nlinarith
    rw [show m + 1 + 1 = m + 2 by ring]
    linarith
  have hlim : Tendsto f atTop (𝓝 (Real.log √Real.pi - 0)) := by
    refine Tendsto.sub ?_ ?_
    · exact ((Real.continuousAt_log (by positivity)).tendsto).comp
        (tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1))
    · have : Tendsto (fun m : ℕ => 12 * ((m : ℝ) + 1) + 6) atTop atTop := by
        refine tendsto_atTop_add_const_right _ 6 (Tendsto.const_mul_atTop (by norm_num) ?_)
        exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
      exact this.inv_tendsto_atTop.congr (fun m => by simp only [Pi.inv_apply, one_div])
  have hle := hanti.le_of_tendsto hlim m
  simp only [hf, sub_zero] at hle
  have hpos := stirlingSeq'_pos m
  rw [← Real.log_le_log_iff (by positivity) hpos, Real.log_mul (by positivity) (by positivity),
    Real.log_exp]
  push_cast; linarith

open Stirling in
/-- **Central term to second order**: `|log c(n) + ½·log(πn) + 1/(8n)| ≤ 1/(12n²)`. -/
theorem log_c_second {n : ℕ} (hn : 0 < n) :
    |Real.log (c n) + Real.log (Real.pi * n) / 2 + 1 / (8 * n)| ≤ 1 / (12 * n ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2n : 2 * n ≠ 0 := by omega
  have hπ := Real.pi_pos
  have hs1 := stirling_le hn.ne'
  have hs2 := stirling_le h2n
  have hl1 := stirling_ge hn.ne'
  have hl2 := stirling_ge h2n
  have p1 : 0 < stirlingSeq n := lt_of_lt_of_le (by positivity) hl1
  have p2 : 0 < stirlingSeq (2 * n) := lt_of_lt_of_le (by positivity) hl2
  have hsp : 0 < √Real.pi := Real.sqrt_pos.mpr hπ
  -- logs of the Stirling bounds
  have L1u : Real.log (stirlingSeq n) ≤ Real.log √Real.pi + 1 / (12 * n) := by
    have := Real.log_le_log p1 hs1; rwa [Real.log_mul hsp.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  have L2u : Real.log (stirlingSeq (2 * n)) ≤ Real.log √Real.pi + 1 / (24 * n) := by
    have := Real.log_le_log p2 hs2
    rw [Real.log_mul hsp.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    push_cast at this; rw [show (12 : ℝ) * (2 * n) = 24 * n by ring] at this; exact this
  have L1l : Real.log √Real.pi + 1 / (12 * n + 6) ≤ Real.log (stirlingSeq n) := by
    have := Real.log_le_log (by positivity) hl1; rwa [Real.log_mul hsp.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  have L2l : Real.log √Real.pi + 1 / (24 * n + 6) ≤ Real.log (stirlingSeq (2 * n)) := by
    have := Real.log_le_log (by positivity) hl2
    rw [Real.log_mul hsp.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    push_cast at this; rw [show (12 : ℝ) * (2 * n) + 6 = 24 * n + 6 by ring] at this; exact this
  -- `log c + ½log(πn) = log √π + log s(2n) − 2 log s(n)`
  have hc : c n * √(Real.pi * n) = √Real.pi * (stirlingSeq (2 * n) / stirlingSeq n ^ 2) := by
    rw [← c_mul_sqrt hn.ne', Real.sqrt_mul hπ.le]; ring
  have hlog : Real.log (c n) + Real.log (Real.pi * n) / 2 =
      Real.log √Real.pi + Real.log (stirlingSeq (2 * n)) - 2 * Real.log (stirlingSeq n) := by
    have hcs : 0 < √(Real.pi * n) := Real.sqrt_pos.mpr (by positivity)
    have e1 : Real.log (c n * √(Real.pi * n)) = Real.log (c n) + Real.log (Real.pi * n) / 2 := by
      rw [Real.log_mul (c_pos n).ne' hcs.ne', Real.log_sqrt (by positivity)]
    rw [← e1, hc, Real.log_mul hsp.ne' (by positivity), Real.log_div p2.ne' (by positivity),
      Real.log_pow]; push_cast; ring
  rw [hlog, abs_le]
  have q1 : 1 / (24 * (n : ℝ)) - 2 * (1 / (12 * n + 6)) + 1 / (8 * n) ≤ 1 / (12 * n ^ 2) := by
    have e : 1 / (24 * (n : ℝ)) - 2 * (1 / (12 * n + 6)) + 1 / (8 * n) = 1 / (2 * n * (6 * n + 3)) := by
      field_simp; ring
    rw [e]; apply one_div_le_one_div_of_le (by positivity); nlinarith
  have q2 : -(1 / (12 * (n : ℝ) ^ 2)) ≤ 1 / (24 * n + 6) - 2 * (1 / (12 * n)) + 1 / (8 * n) := by
    have e : 1 / (24 * (n : ℝ) + 6) - 2 * (1 / (12 * n)) + 1 / (8 * n) = -(1 / (4 * n * (24 * n + 6))) := by
      field_simp; ring
    rw [e, neg_le_neg_iff]; apply one_div_le_one_div_of_le (by positivity); nlinarith
  constructor <;> linarith

/-! ### The log series to third order -/

lemma log1m4 {x β : ℝ} (h0 : 0 ≤ x) (hx : x ≤ β) (hβ : β < 1) :
    |Real.log (1 - x) + x + x ^ 2 / 2 + x ^ 3 / 3| ≤ x ^ 4 / (1 - β) := by
  have hx1 : |x| < 1 := by rw [abs_of_nonneg h0]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hx1 3
  have e : (∑ i ∈ range 3, x ^ (i + 1) / ((i : ℝ) + 1)) = x + x ^ 2 / 2 + x ^ 3 / 3 := by
    norm_num [sum_range_succ]
  rw [e, abs_of_nonneg h0] at h
  have hd : x ^ 4 / (1 - x) ≤ x ^ 4 / (1 - β) :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  calc |Real.log (1 - x) + x + x ^ 2 / 2 + x ^ 3 / 3| = |x + x ^ 2 / 2 + x ^ 3 / 3 + Real.log (1 - x)| := by
        ring_nf
    _ ≤ x ^ 4 / (1 - β) := h.trans (by rw [show 3 + 1 = 4 by rfl]; exact hd)

lemma log1p4 {y β : ℝ} (h0 : 0 ≤ y) (hy : y ≤ β) (hβ : β < 1) :
    |Real.log (1 + y) - y + y ^ 2 / 2 - y ^ 3 / 3| ≤ y ^ 4 / (1 - β) := by
  have hx1 : |-y| < 1 := by rw [abs_neg, abs_of_nonneg h0]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hx1 3
  have e : (∑ i ∈ range 3, (-y) ^ (i + 1) / ((i : ℝ) + 1)) = -y + y ^ 2 / 2 - y ^ 3 / 3 := by
    norm_num [sum_range_succ]; ring
  rw [e, abs_neg, abs_of_nonneg h0, sub_neg_eq_add] at h
  have hd : y ^ 4 / (1 - y) ≤ y ^ 4 / (1 - β) :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  calc |Real.log (1 + y) - y + y ^ 2 / 2 - y ^ 3 / 3| = |-y + y ^ 2 / 2 - y ^ 3 / 3 + Real.log (1 + y)| := by
        ring_nf
    _ ≤ y ^ 4 / (1 - β) := h.trans (by rw [show 3 + 1 = 4 by rfl]; exact hd)

lemma log_factor3 {n m : ℕ} {β : ℝ} (hn : 0 < n) (hβ : β < 1) (hm : (m : ℝ) + 1 ≤ β * n) :
    |Real.log (((n : ℝ) - m) / (n + m + 1)) - (-(2 * (m : ℝ) + 1) / n + (2 * (m : ℝ) + 1) / (2 * n ^ 2) -
        ((m : ℝ) ^ 3 + ((m : ℝ) + 1) ^ 3) / (3 * n ^ 3))|
      ≤ ((m : ℝ) ^ 4 + ((m : ℝ) + 1) ^ 4) / (n ^ 4 * (1 - β)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set a : ℝ := m / n with ha
  set b : ℝ := (m + 1) / n with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hbβ : b ≤ β := by rw [hb, div_le_iff₀ hn']; linarith
  have hab : a ≤ b := by rw [ha, hb]; gcongr; linarith
  have haβ : a ≤ β := hab.trans hbβ
  have hA : 0 < 1 - a := by linarith
  have hB : 0 < 1 + b := by linarith
  have hsplit : ((n : ℝ) - m) / (n + m + 1) = (1 - a) / (1 + b) := by
    rw [ha, hb]; field_simp; ring
  rw [hsplit, Real.log_div hA.ne' hB.ne']
  have e1 := log1m4 ha0 haβ hβ
  have e2 := log1p4 hb0 hbβ hβ
  have hmain : -(2 * (m : ℝ) + 1) / n + (2 * (m : ℝ) + 1) / (2 * n ^ 2) -
      ((m : ℝ) ^ 3 + ((m : ℝ) + 1) ^ 3) / (3 * n ^ 3) = -(a + b) - a ^ 2 / 2 + b ^ 2 / 2 - a ^ 3 / 3 - b ^ 3 / 3 := by
    rw [ha, hb]; field_simp; ring
  rw [hmain]
  have hrhs : ((m : ℝ) ^ 4 + ((m : ℝ) + 1) ^ 4) / (n ^ 4 * (1 - β)) = a ^ 4 / (1 - β) + b ^ 4 / (1 - β) := by
    rw [ha, hb]; field_simp
  rw [hrhs]
  have key : Real.log (1 - a) - Real.log (1 + b) - (-(a + b) - a ^ 2 / 2 + b ^ 2 / 2 - a ^ 3 / 3 - b ^ 3 / 3) =
      (Real.log (1 - a) + a + a ^ 2 / 2 + a ^ 3 / 3) - (Real.log (1 + b) - b + b ^ 2 / 2 - b ^ 3 / 3) := by ring
  rw [key]
  exact (abs_sub _ _).trans (add_le_add e1 e2)

/-- **The ratio to third order.** For `k ≤ βn`, `β < 1`:
`|log(C(2n,n+k)/C(2n,n)) − (−k²/n + k²/(2n²) − (k⁴+k²)/(6n³))| ≤ 2k⁵/(n⁴(1−β))`. -/
theorem log_ratio3 {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : β < 1) :
    ∀ k : ℕ, (k : ℝ) ≤ β * n →
      |Real.log (b n k / b n 0) - (-(k : ℝ) ^ 2 / n + (k : ℝ) ^ 2 / (2 * n ^ 2) -
          ((k : ℝ) ^ 4 + (k : ℝ) ^ 2) / (6 * n ^ 3))| ≤ 2 * (k : ℝ) ^ 5 / (n ^ 4 * (1 - β)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hβ1 : 0 < 1 - β := by linarith
  intro k
  induction k with
  | zero =>
    intro _
    have hb0 := b_pos (n := n) (k := 0) (Nat.zero_le n)
    simp [div_self hb0.ne']
  | succ m ih =>
    intro hm
    push_cast at hm
    have hmn' : (m : ℝ) + 1 ≤ n := by
      have : β * n ≤ n := by nlinarith
      linarith
    have hmn : m < n := by exact_mod_cast (by linarith : (m : ℝ) < n)
    have hb0 := b_pos (n := n) (k := 0) (Nat.zero_le n)
    have hbm := b_pos (n := n) (k := m) hmn.le
    have hm' : (m : ℝ) < n := by exact_mod_cast hmn
    have hfac : 0 < ((n : ℝ) - m) / (n + m + 1) := div_pos (by linarith) (by positivity)
    have hstep : b n (m + 1) / b n 0 = (b n m / b n 0) * (((n : ℝ) - m) / (n + m + 1)) := by
      rw [b_succ hmn]; ring
    rw [hstep, Real.log_mul (div_pos hbm hb0).ne' hfac.ne']
    have h1 := ih (by linarith)
    have h2 := log_factor3 hn hβ hm
    have hmain : -((m + 1 : ℕ) : ℝ) ^ 2 / n + ((m + 1 : ℕ) : ℝ) ^ 2 / (2 * n ^ 2) -
        (((m + 1 : ℕ) : ℝ) ^ 4 + ((m + 1 : ℕ) : ℝ) ^ 2) / (6 * n ^ 3) =
        (-(m : ℝ) ^ 2 / n + (m : ℝ) ^ 2 / (2 * n ^ 2) - ((m : ℝ) ^ 4 + (m : ℝ) ^ 2) / (6 * n ^ 3)) +
          (-(2 * (m : ℝ) + 1) / n + (2 * (m : ℝ) + 1) / (2 * n ^ 2) -
            ((m : ℝ) ^ 3 + ((m : ℝ) + 1) ^ 3) / (3 * n ^ 3)) := by
      push_cast; field_simp; ring
    have hsum : 2 * (m : ℝ) ^ 5 / (n ^ 4 * (1 - β)) + ((m : ℝ) ^ 4 + ((m : ℝ) + 1) ^ 4) / (n ^ 4 * (1 - β)) ≤
        2 * ((m + 1 : ℕ) : ℝ) ^ 5 / (n ^ 4 * (1 - β)) := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      push_cast
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith [pow_nonneg hm0 2, pow_nonneg hm0 3, pow_nonneg hm0 4]
    rw [hmain]
    calc |Real.log (b n m / b n 0) + Real.log (((n : ℝ) - m) / (n + m + 1)) -
          ((-(m : ℝ) ^ 2 / n + (m : ℝ) ^ 2 / (2 * n ^ 2) - ((m : ℝ) ^ 4 + (m : ℝ) ^ 2) / (6 * n ^ 3)) +
            (-(2 * (m : ℝ) + 1) / n + (2 * (m : ℝ) + 1) / (2 * n ^ 2) -
              ((m : ℝ) ^ 3 + ((m : ℝ) + 1) ^ 3) / (3 * n ^ 3)))|
        = |(Real.log (b n m / b n 0) - (-(m : ℝ) ^ 2 / n + (m : ℝ) ^ 2 / (2 * n ^ 2) -
              ((m : ℝ) ^ 4 + (m : ℝ) ^ 2) / (6 * n ^ 3))) +
            (Real.log (((n : ℝ) - m) / (n + m + 1)) - (-(2 * (m : ℝ) + 1) / n + (2 * (m : ℝ) + 1) / (2 * n ^ 2) -
              ((m : ℝ) ^ 3 + ((m : ℝ) + 1) ^ 3) / (3 * n ^ 3)))| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add h1 h2
      _ ≤ _ := hsum

/-- **One axis to third order.** For `n ≥ 1`, `|k| ≤ βn`, `β < 1`:
`|log p n k − (−½log(πn) − k²/n + k²/(2n²) − 1/(8n) − (k⁴+k²)/(6n³))| ≤ 1/(12n²) + 2|k|⁵/(n⁴(1−β))`. -/
theorem p_third {n : ℕ} {k : ℤ} {β : ℝ} (hn : 0 < n) (hβ : β < 1) (hk : |(k : ℝ)| ≤ β * n) :
    |Real.log (p n k) - (-(Real.log (Real.pi * n)) / 2 - (k : ℝ) ^ 2 / n + (k : ℝ) ^ 2 / (2 * n ^ 2) -
        1 / (8 * n) - ((k : ℝ) ^ 4 + (k : ℝ) ^ 2) / (6 * n ^ 3))|
      ≤ 1 / (12 * n ^ 2) + 2 * |(k : ℝ)| ^ 5 / (n ^ 4 * (1 - β)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hkn : |(k : ℝ)| ≤ n := hk.trans (by nlinarith [abs_nonneg (k : ℝ)])
  have hk' : |k| ≤ n := int_abs_le hkn
  have hb0 := b_pos (n := n) (k := 0) (Nat.zero_le n)
  have hbk := b_pos (n := n) (k := k.natAbs) (natAbs_le hk')
  rw [p_eq hk', Real.log_mul (c_pos n).ne' (div_pos hbk hb0).ne']
  have h1 := log_c_second hn
  have hnat : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have h2 := log_ratio3 hn hβ k.natAbs (by rw [hnat]; exact hk)
  have hsq : ((k.natAbs : ℕ) : ℝ) ^ 2 = (k : ℝ) ^ 2 := sq_natAbs k
  have h4 : ((k.natAbs : ℕ) : ℝ) ^ 4 = (k : ℝ) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, hsq]
  rw [hsq, h4, hnat] at h2
  calc |Real.log (c n) + Real.log (b n k.natAbs / b n 0) -
        (-(Real.log (Real.pi * n)) / 2 - (k : ℝ) ^ 2 / n + (k : ℝ) ^ 2 / (2 * n ^ 2) - 1 / (8 * n) -
          ((k : ℝ) ^ 4 + (k : ℝ) ^ 2) / (6 * n ^ 3))|
      = |(Real.log (c n) + Real.log (Real.pi * n) / 2 + 1 / (8 * n)) +
          (Real.log (b n k.natAbs / b n 0) - (-(k : ℝ) ^ 2 / n + (k : ℝ) ^ 2 / (2 * n ^ 2) -
            ((k : ℝ) ^ 4 + (k : ℝ) ^ 2) / (6 * n ^ 3)))| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add h1 h2

end

end TopDown.Statics.Green.GreenThirdOrder
