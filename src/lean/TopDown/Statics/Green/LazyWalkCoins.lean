import TopDown.Statics.Green.LazyWalk

/-!
# The lazy walk by coin flips (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-027
**Shows:**
- Formalises top-down statements including p_nonneg, q_dbl, PL_eq_prod, Gz_eq_tsum, summable_prod, b_pos.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Green.LazyWalkCoins

open TopDown.Statics.Green.GreenFunction TopDown.Statics.Green.LazyWalk Finset Filter Topology
open scoped Nat

noncomputable section

/-! ### Step 1: one axis is a binomial law -/

/-- **One lazy axis after `n` steps**: `p n k = C(2n, n+k)/4ⁿ` (zero for `|k| > n`). -/
def p (n : ℕ) (k : ℤ) : ℝ := if |k| ≤ n then ((2 * n).choose (n + k).toNat : ℝ) / 4 ^ n else 0

lemma p_nonneg (n : ℕ) (k : ℤ) : 0 ≤ p n k := by
  unfold p; split_ifs <;> positivity

/-- Run 933's fair-walk law at time `2n` and point `2k` is `C(2n, n+k)/4ⁿ`. -/
theorem q_dbl (n : ℕ) (k : ℤ) : q (2 * n) (2 * k) = p n k := by
  unfold q p
  have h4 : (2 : ℝ) ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
  by_cases hk : |k| ≤ n
  · rw [ite_eq_left hk, sum_eq_single (n + k).toNat]
    · have hj : ((2 * (n + k).toNat : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ) = 2 * k := by
        have := abs_le.mp hk; push_cast; rw [Int.toNat_of_nonneg (by omega)]; ring
      push_cast at hj ⊢
      rw [ite_eq_left hj, h4]
    · intro j _ hj
      rw [ite_eq_right_iff]; intro h; exfalso; apply hj; push_cast at h; omega
    · intro hj; exfalso; apply hj; rw [mem_range]
      have := abs_le.mp hk; omega
  · rw [ite_eq_right hk]
    refine sum_eq_zero (fun j hj => ?_)
    rw [ite_eq_right_iff]; intro h; exfalso; apply hk
    have := mem_range.mp hj; rw [abs_le]; push_cast at h; omega

/-- **Step 1.** Lazy948's kernel is the product of three binomial laws. -/
theorem PL_eq_prod (n : ℕ) (x : Z3) : PL n x = ∏ i, p n (x i) := by
  rw [PL_eq]; unfold Pn dbl; exact prod_congr rfl (fun i _ => q_dbl n (x i))

/-! ### Step 2: the Green's function as a sum over coin-flip times -/

/-- **Step 2.** `Gz x = Σₙ p n x₀ · p n x₁ · p n x₂`. -/
theorem Gz_eq_tsum (x : Z3) : Gz x = ∑' n, p n (x 0) * p n (x 1) * p n (x 2) := by
  unfold Gz
  refine tsum_congr (fun n => ?_)
  rw [PL_eq_prod, Fin.prod_univ_three]

lemma summable_prod (x : Z3) : Summable (fun n => p n (x 0) * p n (x 1) * p n (x 2)) := by
  refine (PL_summable x).congr (fun n => ?_)
  rw [PL_eq_prod, Fin.prod_univ_three]

/-! ### Step 3a: the ratio `C(2n, n+k)/C(2n, n)` between two Gaussians -/

/-- `b n k = C(2n, n+k)` as a real. -/
def b (n k : ℕ) : ℝ := ((2 * n).choose (n + k) : ℝ)

lemma b_pos {n k : ℕ} (hk : k ≤ n) : 0 < b n k := by
  unfold b; exact_mod_cast Nat.choose_pos (by omega)

/-- One more head: `C(2n, n+k+1)·(n+k+1) = C(2n, n+k)·(n−k)`. -/
lemma b_succ {n k : ℕ} (hk : k < n) : b n (k + 1) = b n k * ((n - k : ℝ) / (n + k + 1)) := by
  have h := Nat.choose_succ_right_eq (2 * n) (n + k)
  rw [show 2 * n - (n + k) = n - k by omega] at h
  have h' : ((2 * n).choose (n + k + 1) : ℝ) * ((n + k + 1 : ℕ) : ℝ) =
      ((2 * n).choose (n + k) : ℝ) * ((n - k : ℕ) : ℝ) := by exact_mod_cast h
  unfold b
  rw [show n + (k + 1) = n + k + 1 by ring]
  push_cast [Nat.cast_sub hk.le] at h' ⊢
  field_simp
  linarith

lemma sum_odd (k : ℕ) : ∑ j ∈ range k, (2 * (j : ℝ) + 1) = (k : ℝ) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

/-- **Upper ratio bound** `C(2n, n+k) ≤ C(2n, n)·exp(−k²/(n+k))`. -/
theorem b_upper {n k : ℕ} (hk : k ≤ n) : b n k ≤ b n 0 * Real.exp (-(k : ℝ) ^ 2 / (n + k)) := by
  -- first with the exact exponent `S k = Σ_{j<k} (2j+1)/(n+j+1)`
  have hS : ∀ m ≤ n, b n m ≤ b n 0 * Real.exp (-∑ j ∈ range m, (2 * (j : ℝ) + 1) / (n + j + 1)) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [b_succ (by omega), sum_range_succ, neg_add, Real.exp_add, ← mul_assoc]
      have h1 : (n - m : ℝ) / (n + m + 1) ≤ Real.exp (-((2 * m + 1) / (n + m + 1))) := by
        have := Real.add_one_le_exp (-((2 * (m : ℝ) + 1) / (n + m + 1)))
        have e : (n - m : ℝ) / (n + m + 1) = -((2 * (m : ℝ) + 1) / (n + m + 1)) + 1 := by
          field_simp; ring
        linarith
      have h0 : 0 ≤ (n - m : ℝ) / (n + m + 1) := by
        have : (m : ℝ) ≤ n := by exact_mod_cast (by omega : m ≤ n)
        apply div_nonneg <;> linarith
      exact mul_le_mul (ih (by omega)) h1 h0 (by have := b_pos (n := n) (k := 0) (by omega); positivity)
  refine (hS k hk).trans (mul_le_mul_of_nonneg_left ?_ (b_pos (by omega)).le)
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  apply Real.exp_le_exp.mpr
  rw [neg_div, neg_le_neg_iff, ← sum_odd, sum_div]
  refine sum_le_sum (fun j hj => ?_)
  have hj := mem_range.mp hj
  have hpos : (0 : ℝ) < n + k := by positivity
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
  linarith

/-- **Lower ratio bound** `C(2n, n+k) ≥ C(2n, n)·exp(−k²/(n+1−k))`. -/
theorem b_lower {n k : ℕ} (hk : k ≤ n) :
    b n 0 * Real.exp (-(k : ℝ) ^ 2 / (n + 1 - k)) ≤ b n k := by
  have hT : ∀ m ≤ n, b n 0 * Real.exp (-∑ j ∈ range m, (2 * (j : ℝ) + 1) / (n - j)) ≤ b n m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hmn : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
      rw [b_succ (by omega), sum_range_succ, neg_add, Real.exp_add, ← mul_assoc]
      have h1 : Real.exp (-((2 * m + 1) / (n - m))) ≤ (n - m : ℝ) / (n + m + 1) := by
        have hx := Real.add_one_le_exp ((2 * (m : ℝ) + 1) / (n - m))
        have hpos : (0 : ℝ) < n - m := by linarith
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
        refine le_trans (le_of_eq ?_) hx
        field_simp; ring
      exact mul_le_mul (ih (by omega)) h1 (Real.exp_pos _).le (b_pos (by omega)).le
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (b_pos (by omega)).le) (hT k hk)
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  apply Real.exp_le_exp.mpr
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
  rw [neg_div, neg_le_neg_iff, ← sum_odd, sum_div]
  refine sum_le_sum (fun j hj => ?_)
  have hj := mem_range.mp hj
  have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
  apply div_le_div_of_nonneg_left (by positivity) (by linarith)
  linarith

/-! ### Step 3b: the central term from Stirling -/

open Stirling in
/-- From Robbins' stepwise bound: `stirlingSeq n ≤ √π · exp(1/(12n))`. -/
theorem stirling_le {n : ℕ} (hn : n ≠ 0) :
    stirlingSeq n ≤ √Real.pi * Real.exp (1 / (12 * n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set f : ℕ → ℝ := fun m => Real.log (stirlingSeq (m + 1)) - 1 / (12 * ((m : ℝ) + 1)) with hf
  have hmono : Monotone f := by
    refine monotone_nat_of_le_succ (fun m => ?_)
    have h := log_stirlingSeq_sdiff_le (m + 1)
    simp only [hf]; push_cast at h ⊢
    have e : 1 / (12 * ((m : ℝ) + 1)) - 1 / (12 * ((m : ℝ) + 1 + 1)) =
        1 / (12 * ((m : ℝ) + 1) * ((m : ℝ) + 1 + 1)) := by field_simp; ring
    linarith
  have hlim : Tendsto f atTop (𝓝 (Real.log √Real.pi - 0)) := by
    refine Tendsto.sub ?_ ?_
    · exact ((Real.continuousAt_log (by positivity)).tendsto).comp
        (tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1))
    · have : Tendsto (fun m : ℕ => 12 * ((m : ℝ) + 1)) atTop atTop := by
        refine Tendsto.const_mul_atTop (by norm_num) ?_
        exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
      exact this.inv_tendsto_atTop.congr (fun m => by simp only [Pi.inv_apply, one_div])
  have hle := hmono.ge_of_tendsto hlim m
  simp only [hf, sub_zero] at hle
  have hpos := stirlingSeq'_pos m
  rw [← Real.log_le_log_iff hpos (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp]
  push_cast; linarith

/-- The central term `c n = C(2n, n)/4ⁿ`. -/
def c (n : ℕ) : ℝ := (n.centralBinom : ℝ) / 4 ^ n

open Stirling in
/-- `c n · √n = stirlingSeq (2n) / stirlingSeq n ²`. -/
lemma c_mul_sqrt {n : ℕ} (hn : n ≠ 0) :
    c n * √(n : ℝ) = stirlingSeq (2 * n) / stirlingSeq n ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hcb : (n.centralBinom : ℝ) = (2 * n)! / (n ! * n !) := by
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.cast_choose ℝ (by omega)]
    rw [show 2 * n - n = n by omega]
  unfold c stirlingSeq
  rw [hcb]
  have hs : √(2 * ((2 * n : ℕ) : ℝ)) = 2 * √(n : ℝ) := by
    push_cast
    rw [show (2 : ℝ) * (2 * n) = 2 ^ 2 * n by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have hs2 : √(2 * (n : ℝ)) ^ 2 = 2 * n := Real.sq_sqrt (by positivity)
  have hp : (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n) = 4 ^ n * ((n : ℝ) / Real.exp 1) ^ n *
      ((n : ℝ) / Real.exp 1) ^ n := by
    push_cast
    rw [show 2 * n = n + n by ring, pow_add, div_pow, div_pow, mul_pow,
      show (4 : ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
    ring
  rw [hs, hp]
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn'
  have hsq2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
  have hf1 : (0 : ℝ) < (n ! : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hf2 : (0 : ℝ) < ((2 * n)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have he : (0 : ℝ) < (n : ℝ) / Real.exp 1 := by positivity
  rw [div_pow ((n ! : ℕ) : ℝ), mul_pow, hs2]
  have hE : 0 < ((n : ℝ) / Real.exp 1) ^ n := by positivity
  generalize ((n : ℝ) / Real.exp 1) ^ n = E at hE ⊢
  generalize ht : √(n : ℝ) = t at hsq hsq2 ⊢
  rw [← hsq2]
  field_simp

open Stirling in
/-- **Central term with explicit error**: `e^{−1/(6n)} ≤ c n · √(πn) ≤ e^{1/(24n)}` for `n ≥ 1`. -/
theorem c_bounds {n : ℕ} (hn : n ≠ 0) :
    Real.exp (-(1 / (6 * n))) ≤ c n * √(Real.pi * n) ∧ c n * √(Real.pi * n) ≤ Real.exp (1 / (24 * n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h2n : 2 * n ≠ 0 := by omega
  have hrw : c n * √(Real.pi * n) = √Real.pi * (stirlingSeq (2 * n) / stirlingSeq n ^ 2) := by
    rw [← c_mul_sqrt hn, Real.sqrt_mul Real.pi_pos.le]; ring
  rw [hrw]
  have hπ : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hpi : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have l1 := sqrt_pi_le_stirlingSeq hn
  have l2 := sqrt_pi_le_stirlingSeq h2n
  have u1 := stirling_le hn
  have u2 := stirling_le h2n
  have hsn : 0 < stirlingSeq n := lt_of_lt_of_le hpi l1
  push_cast at u2
  constructor
  · rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    have hsq : stirlingSeq n ^ 2 ≤ Real.pi * Real.exp (1 / (6 * n)) := by
      calc stirlingSeq n ^ 2 ≤ (√Real.pi * Real.exp (1 / (12 * n))) ^ 2 := by gcongr
        _ = Real.pi * Real.exp (1 / (6 * n)) := by
          rw [mul_pow, hπ, ← Real.exp_nat_mul]; congr 2; field_simp; norm_num
    calc Real.exp (-(1 / (6 * n))) * stirlingSeq n ^ 2
        ≤ Real.exp (-(1 / (6 * n))) * (Real.pi * Real.exp (1 / (6 * n))) := by gcongr
      _ = √Real.pi * √Real.pi := by
        rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, ← sq, hπ]
      _ ≤ √Real.pi * stirlingSeq (2 * n) := by gcongr
  · rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    calc √Real.pi * stirlingSeq (2 * n) ≤ √Real.pi * (√Real.pi * Real.exp (1 / (12 * (2 * n)))) := by
          gcongr
      _ = Real.exp (1 / (24 * n)) * Real.pi := by
          rw [← mul_assoc, ← sq, hπ, show (12 : ℝ) * (2 * n) = 24 * n by ring]; ring
      _ ≤ Real.exp (1 / (24 * n)) * stirlingSeq n ^ 2 := by
          gcongr; rw [← hπ]; gcongr

/-! ### Step 3c: one axis, assembled -/

lemma c_eq_b (n : ℕ) : c n = b n 0 / 4 ^ n := by
  unfold c b; rw [Nat.centralBinom_eq_two_mul_choose, add_zero]

lemma c_pos (n : ℕ) : 0 < c n := by unfold c; have := Nat.centralBinom_pos n; positivity

/-- `p n k = c n · C(2n, n+|k|)/C(2n, n)` (the law is symmetric in `k`). -/
lemma p_eq {n : ℕ} {k : ℤ} (hk : |k| ≤ n) : p n k = c n * (b n k.natAbs / b n 0) := by
  have hb0 := b_pos (n := n) (k := 0) (Nat.zero_le n)
  have hkn : k.natAbs ≤ n := by have h := hk; rw [Int.abs_eq_natAbs] at h; exact_mod_cast h
  rw [c_eq_b]; unfold p; rw [ite_eq_left hk]
  have hc : (2 * n).choose (n + k).toNat = (2 * n).choose (n + k.natAbs) := by
    rcases le_or_gt 0 k with h | h
    · congr 1; omega
    · rw [← Nat.choose_symm (by omega)]; congr 1; omega
  unfold b at hb0 ⊢; rw [hc]; field_simp

lemma natAbs_le {n : ℕ} {k : ℤ} (hk : |k| ≤ n) : k.natAbs ≤ n := by
  rw [Int.abs_eq_natAbs] at hk; exact_mod_cast hk

lemma sq_natAbs (k : ℤ) : ((k.natAbs : ℕ) : ℝ) ^ 2 = (k : ℝ) ^ 2 := by
  rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]

/-- **One axis, upper bound**: `p n k ≤ c n · exp(−k²/(n+|k|))`. -/
theorem p_upper {n : ℕ} {k : ℤ} (hk : |k| ≤ n) :
    p n k ≤ c n * Real.exp (-(k : ℝ) ^ 2 / (n + |(k : ℝ)|)) := by
  have hb0 := b_pos (n := n) (k := 0) (Nat.zero_le n)
  rw [p_eq hk]
  refine mul_le_mul_of_nonneg_left ?_ (c_pos n).le
  rw [div_le_iff₀ hb0, mul_comm]
  have := b_upper (natAbs_le hk)
  rwa [sq_natAbs, Nat.cast_natAbs, Int.cast_abs] at this

/-- **One axis, lower bound**: `c n · exp(−k²/(n+1−|k|)) ≤ p n k`. -/
theorem p_lower {n : ℕ} {k : ℤ} (hk : |k| ≤ n) :
    c n * Real.exp (-(k : ℝ) ^ 2 / (n + 1 - |(k : ℝ)|)) ≤ p n k := by
  have hb0 := b_pos (n := n) (k := 0) (Nat.zero_le n)
  rw [p_eq hk]
  refine mul_le_mul_of_nonneg_left ?_ (c_pos n).le
  rw [le_div_iff₀ hb0, mul_comm]
  have := b_lower (natAbs_le hk)
  rwa [sq_natAbs, Nat.cast_natAbs, Int.cast_abs] at this

lemma p_eq_zero {n : ℕ} {k : ℤ} (hk : ¬ |k| ≤ n) : p n k = 0 := by unfold p; rw [ite_eq_right hk]

end

end TopDown.Statics.Green.LazyWalkCoins
