import TopDown.Statics.Green.GreenThirdOrder
import TopDown.Statics.Green.GreenSums

/-!
# Run 968 step 3, part 3 — one time step against the corrected Gaussian (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** none
**Shows:**
- Formalises top-down statements including φ_shift, m_eq, f_eq, sq3, sq_two, u_small.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Green.GreenLeadingStep

open TopDown.Statics.Green.GreenFunction TopDown.Statics.Green.LazyWalk TopDown.Statics.Green.LazyWalkCoins TopDown.Statics.Green.GreenTail TopDown.Statics.Green.GreenSecondOrder TopDown.Statics.Green.GreenSlopeLazy
open TopDown.Statics.Green.GreenThirdOrder TopDown.Statics.Green.GreenTrapezoid TopDown.Statics.Green.GreenSums
open Finset

noncomputable section

/-- `S₄ = Σxᵢ⁴`. -/
def S4 (x : Z3) : ℝ := (x 0 : ℝ) ^ 4 + (x 1 : ℝ) ^ 4 + (x 2 : ℝ) ^ 4

/-- The corrected Gaussian, as a function of the (real) time `s`. -/
def m (r S : ℝ) (s : ℝ) : ℝ :=
  Real.pi ^ (-(3 / 2 : ℝ)) * (φ (-(3 / 2)) (r ^ 2) s - 3 / 8 * φ (-(5 / 2)) (r ^ 2) s +
    r ^ 2 / 2 * φ (-(7 / 2)) (r ^ 2) s - S / 6 * φ (-(9 / 2)) (r ^ 2) s)

/-- The error weight. -/
def W (r n : ℝ) : ℝ :=
  35 / 32 / n ^ 2 + r ^ 2 / 6 / n ^ 3 + (3 / 2 * r ^ 4 + 3 / 8 + 20 / 9 * r ^ 5) / n ^ 4 +
    (r ^ 8 + r ^ 4) / 6 / n ^ 6 + 800 / 27 * r ^ 10 / n ^ 8

lemma φ_shift (p c : ℝ) {n : ℝ} (hn : 0 < n) (j : ℕ) : φ p c n / n ^ j = φ (p - j) c n := by
  unfold φ
  rw [Real.rpow_sub hn, Real.rpow_natCast]; ring

/-- `m(n) = π^{−3/2}φ_{−3/2}(n)·(1 + P(n))`. -/
lemma m_eq (r S : ℝ) {n : ℝ} (hn : 0 < n) :
    m r S n = Real.pi ^ (-(3 / 2 : ℝ)) * φ (-(3 / 2)) (r ^ 2) n *
      (1 + (r ^ 2 / (2 * n ^ 2) - 3 / (8 * n) - S / (6 * n ^ 3))) := by
  have h1 := φ_shift (-(3 / 2)) (r ^ 2) hn 1
  have h2 := φ_shift (-(3 / 2)) (r ^ 2) hn 2
  have h3 := φ_shift (-(3 / 2)) (r ^ 2) hn 3
  norm_num at h1 h2 h3
  unfold m
  rw [← h1, ← h2, ← h3]
  field_simp; ring

/-- `(πn)^{−3/2}e^{−c/n} = π^{−3/2}φ_{−3/2}(n)`, on logs. -/
lemma f_eq (c : ℝ) {n : ℝ} (hn : 0 < n) :
    Real.exp (-(3 / 2) * Real.log (Real.pi * n) - c / n) = Real.pi ^ (-(3 / 2 : ℝ)) * φ (-(3 / 2)) c n := by
  unfold φ
  rw [Real.exp_sub, Real.rpow_def_of_pos Real.pi_pos, Real.rpow_def_of_pos hn,
    Real.log_mul Real.pi_pos.ne' hn.ne', neg_div, Real.exp_neg]
  rw [show -(3 / 2) * (Real.log Real.pi + Real.log n) = Real.log Real.pi * (-(3 / 2)) + Real.log n * (-(3 / 2)) by
    ring, Real.exp_add]
  field_simp

lemma sq3 (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

lemma sq_two {u v U V : ℝ} (hu : |u| ≤ U) (hv : |v| ≤ V) : (u + v) ^ 2 ≤ 2 * U ^ 2 + 2 * V ^ 2 := by
  have h1 : u ^ 2 ≤ U ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
  have h2 : v ^ 2 ≤ V ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hv 2
  nlinarith [sq_nonneg (u - v)]

/-- The exponent is small once `n ≥ 10r` and `n³ ≥ r⁴`. -/
lemma u_small {r n : ℝ} (hr : 1 ≤ r) (hn : 10 * r ≤ n) (hn3 : r ^ 4 ≤ n ^ 3) :
    r ^ 2 / (2 * n ^ 2) + 3 / (8 * n) + r ^ 4 / (6 * n ^ 3) +
      (1 / (4 * n ^ 2) + r ^ 2 / (6 * n ^ 3) + 20 / 9 * r ^ 5 / n ^ 4) ≤ 1 := by
  have hr0 : 0 < r := by linarith
  have hn1 : (10 : ℝ) ≤ n := by linarith
  have hn0 : 0 < n := by linarith
  have b1 : r ^ 2 / (2 * n ^ 2) ≤ 1 / 200 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have b2 : 3 / (8 * n) ≤ 3 / 80 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have b3 : r ^ 4 / (6 * n ^ 3) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have c1 : 1 / (4 * n ^ 2) ≤ 1 / 400 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have c2 : r ^ 2 / (6 * n ^ 3) ≤ 1 / 6000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : r ^ 2 ≤ n ^ 2 / 100 := by nlinarith
    have h2 : 1000 ≤ n ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hn1 3]
    nlinarith
  have c3 : 20 / 9 * r ^ 5 / n ^ 4 ≤ 2 / 9 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : r ^ 5 ≤ n ^ 3 * (n / 10) := by
      calc r ^ 5 = r ^ 4 * r := by ring
        _ ≤ n ^ 3 * (n / 10) := mul_le_mul hn3 (by linarith) hr0.le (by positivity)
    nlinarith
  linarith

/-- The weight identity: `2P̄² + 2Ē² + Ē ≤ W`. -/
lemma W_bound {r n : ℝ} (hn : 0 < n) :
    2 * (r ^ 2 / (2 * n ^ 2) + 3 / (8 * n) + r ^ 4 / (6 * n ^ 3)) ^ 2 +
      2 * (1 / (4 * n ^ 2) + r ^ 2 / (6 * n ^ 3) + 20 / 9 * r ^ 5 / n ^ 4) ^ 2 +
      (1 / (4 * n ^ 2) + r ^ 2 / (6 * n ^ 3) + 20 / 9 * r ^ 5 / n ^ 4) ≤ W r n := by
  have s1 := sq3 (r ^ 2 / (2 * n ^ 2)) (3 / (8 * n)) (r ^ 4 / (6 * n ^ 3))
  have s2 := sq3 (1 / (4 * n ^ 2)) (r ^ 2 / (6 * n ^ 3)) (20 / 9 * r ^ 5 / n ^ 4)
  have e : 6 * ((r ^ 2 / (2 * n ^ 2)) ^ 2 + (3 / (8 * n)) ^ 2 + (r ^ 4 / (6 * n ^ 3)) ^ 2) +
      6 * ((1 / (4 * n ^ 2)) ^ 2 + (r ^ 2 / (6 * n ^ 3)) ^ 2 + (20 / 9 * r ^ 5 / n ^ 4) ^ 2) +
      (1 / (4 * n ^ 2) + r ^ 2 / (6 * n ^ 3) + 20 / 9 * r ^ 5 / n ^ 4) = W r n := by
    unfold W; field_simp; ring
  linarith

/-- **One time step.** For `x ∈ ℤ³` with `r = |x| ≥ 1` and `n ≥ 1` with `r ≤ n/10`:
`|aₙ − m(n)| ≤ π^{−3/2}φ_{−3/2}(n)·W(n)`. -/
theorem a_close {x : Z3} (hr : 1 ≤ eucl x) {n : ℕ} (hn : 0 < n) (hβ : eucl x ≤ 1 / 10 * n)
    (hn3 : eucl x ^ 4 ≤ (n : ℝ) ^ 3) :
    |ax x n - m (eucl x) (S4 x) n| ≤ Real.pi ^ (-(3 / 2 : ℝ)) * φ (-(3 / 2)) (eucl x ^ 2) n * W (eucl x) n := by
  set r := eucl x with hrdef
  have hr0 : 0 < r := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hax : ∀ i, |((x i : ℤ) : ℝ)| ≤ 1 / 10 * n := fun i => by
    have h1 := abs_le_eucl x i; rw [← hrdef] at h1; linarith
  have hβ1 : (1 / 10 : ℝ) < 1 := by norm_num
  have hax1 : ∀ i, |x i| ≤ (n : ℤ) := fun i => int_abs_le ((hax i).trans (by nlinarith))
  have hp := fun i => GreenSlopeLazy.p_pos (hax1 i)
  have h0 := p_third hn hβ1 (hax 0)
  have h1 := p_third hn hβ1 (hax 1)
  have h2 := p_third hn hβ1 (hax 2)
  -- logs
  set L0 := -(3 / 2) * Real.log (Real.pi * n) - r ^ 2 / n with hL0
  set Pv := r ^ 2 / (2 * n ^ 2) - 3 / (8 * n) - S4 x / (6 * n ^ 3) with hPv
  set la := Real.log (p n (x 0)) + Real.log (p n (x 1)) + Real.log (p n (x 2)) with hla
  set E := la - L0 - Pv with hE
  have hax_eq : ax x n = Real.exp la := by
    unfold ax; rw [hla, Real.exp_add, Real.exp_add, Real.exp_log (hp 0), Real.exp_log (hp 1), Real.exp_log (hp 2)]
  have hS2 : (x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 + (x 2 : ℝ) ^ 2 = r ^ 2 := (eucl_sq x).symm
  have hS4 : S4 x ≤ r ^ 4 := by
    have := sum_four_le (x 0 : ℝ) (x 1) (x 2); rw [hS2] at this; unfold S4; nlinarith
  have hS40 : 0 ≤ S4 x := by unfold S4; positivity
  have h5 : ∀ i, |((x i : ℤ) : ℝ)| ^ 5 ≤ r ^ 3 * (x i : ℝ) ^ 2 := fun i => by
    have h := abs_le_eucl x i; rw [← hrdef] at h
    have e : |((x i : ℤ) : ℝ)| ^ 5 = |((x i : ℤ) : ℝ)| ^ 3 * (x i : ℝ) ^ 2 := by rw [← sq_abs (x i : ℝ)]; ring
    rw [e]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h 3) (sq_nonneg _)
  have hS5 : |((x 0 : ℤ) : ℝ)| ^ 5 + |((x 1 : ℤ) : ℝ)| ^ 5 + |((x 2 : ℤ) : ℝ)| ^ 5 ≤ r ^ 5 := by
    have := h5 0; have := h5 1; have := h5 2
    nlinarith [hS2]
  -- the error `E`
  set Eb := 1 / (4 * n ^ 2) + r ^ 2 / (6 * n ^ 3) + 20 / 9 * r ^ 5 / n ^ 4 with hEb
  have hEbound : |E| ≤ Eb := by
    have hlog : Real.log (Real.pi * n) = Real.log (Real.pi * n) := rfl
    rw [abs_le] at h0 h1 h2 ⊢
    have q1 : ((x 0 : ℤ) : ℝ) ^ 2 / n + ((x 1 : ℤ) : ℝ) ^ 2 / n + ((x 2 : ℤ) : ℝ) ^ 2 / n = r ^ 2 / n := by
      rw [← hS2]; ring
    have q2 : ((x 0 : ℤ) : ℝ) ^ 2 / (2 * n ^ 2) + ((x 1 : ℤ) : ℝ) ^ 2 / (2 * n ^ 2) +
        ((x 2 : ℤ) : ℝ) ^ 2 / (2 * n ^ 2) = r ^ 2 / (2 * n ^ 2) := by rw [← hS2]; ring
    have q3 : (((x 0 : ℤ) : ℝ) ^ 4 + ((x 0 : ℤ) : ℝ) ^ 2) / (6 * n ^ 3) +
        (((x 1 : ℤ) : ℝ) ^ 4 + ((x 1 : ℤ) : ℝ) ^ 2) / (6 * n ^ 3) +
        (((x 2 : ℤ) : ℝ) ^ 4 + ((x 2 : ℤ) : ℝ) ^ 2) / (6 * n ^ 3) = S4 x / (6 * n ^ 3) + r ^ 2 / (6 * n ^ 3) := by
      unfold S4; rw [← hS2]; ring
    have q4 : 2 * |((x 0 : ℤ) : ℝ)| ^ 5 / (n ^ 4 * (1 - 1 / 10)) + 2 * |((x 1 : ℤ) : ℝ)| ^ 5 / (n ^ 4 * (1 - 1 / 10)) +
        2 * |((x 2 : ℤ) : ℝ)| ^ 5 / (n ^ 4 * (1 - 1 / 10)) ≤ 20 / 9 * r ^ 5 / n ^ 4 := by
      have e : 2 * |((x 0 : ℤ) : ℝ)| ^ 5 / (n ^ 4 * (1 - 1 / 10)) + 2 * |((x 1 : ℤ) : ℝ)| ^ 5 / (n ^ 4 * (1 - 1 / 10)) +
          2 * |((x 2 : ℤ) : ℝ)| ^ 5 / (n ^ 4 * (1 - 1 / 10)) =
          20 / 9 * (|((x 0 : ℤ) : ℝ)| ^ 5 + |((x 1 : ℤ) : ℝ)| ^ 5 + |((x 2 : ℤ) : ℝ)| ^ 5) / n ^ 4 := by
        field_simp; ring
      rw [e]; gcongr
    have q8 : 1 / (12 * (n : ℝ) ^ 2) + 1 / (12 * n ^ 2) + 1 / (12 * n ^ 2) = 1 / (4 * n ^ 2) := by ring
    have q9 : 1 / (8 * (n : ℝ)) + 1 / (8 * n) + 1 / (8 * n) = 3 / (8 * n) := by ring
    have hlogn : -(Real.log (Real.pi * n)) / 2 + -(Real.log (Real.pi * n)) / 2 + -(Real.log (Real.pi * n)) / 2 =
        -(3 / 2) * Real.log (Real.pi * n) := by ring
    have hr2n : 0 ≤ r ^ 2 / (6 * n ^ 3) := by positivity
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
  -- `aₙ = f·e^{P+E}`, `m = f·(1+P)`
  set f := Real.pi ^ (-(3 / 2 : ℝ)) * φ (-(3 / 2)) (r ^ 2) n with hf
  have hf0 : 0 ≤ f := by have := φ_pos (-(3 / 2)) (r ^ 2) hn'; positivity
  have hfL : Real.exp L0 = f := by rw [hL0, f_eq _ hn']
  have hlaP : la = L0 + (Pv + E) := by rw [hE]; ring
  have hax' : ax x n = f * Real.exp (Pv + E) := by rw [hax_eq, hlaP, Real.exp_add, hfL]
  have hm' : m r (S4 x) n = f * (1 + Pv) := m_eq r (S4 x) hn'
  -- `|u| ≤ 1`
  have hn10 : 10 * r ≤ n := by linarith
  have hPb : |Pv| ≤ r ^ 2 / (2 * n ^ 2) + 3 / (8 * n) + r ^ 4 / (6 * n ^ 3) := by
    have a1 : 0 ≤ r ^ 2 / (2 * n ^ 2) := by positivity
    have a2 : 0 ≤ 3 / (8 * (n : ℝ)) := by positivity
    have a3 : 0 ≤ S4 x / (6 * n ^ 3) := by positivity
    have a4 : S4 x / (6 * n ^ 3) ≤ r ^ 4 / (6 * n ^ 3) := by gcongr
    rw [abs_le]; constructor <;> linarith
  have hu1 : |Pv + E| ≤ 1 := by
    have h := u_small hr (by linarith) hn3
    have := abs_add_le Pv E
    rw [hEb] at hEbound
    linarith
  -- the step
  have hkey : |Real.exp (Pv + E) - 1 - Pv| ≤ (Pv + E) ^ 2 + Eb := by
    have h := Real.abs_exp_sub_one_sub_id_le hu1
    calc |Real.exp (Pv + E) - 1 - Pv| = |(Real.exp (Pv + E) - 1 - (Pv + E)) + E| := by ring_nf
      _ ≤ |Real.exp (Pv + E) - 1 - (Pv + E)| + |E| := abs_add_le _ _
      _ ≤ (Pv + E) ^ 2 + Eb := add_le_add h hEbound
  have hsq := sq_two hPb hEbound
  have hW := W_bound (r := r) hn'
  rw [← hEb] at hW
  rw [hax', hm', show f * Real.exp (Pv + E) - f * (1 + Pv) = f * (Real.exp (Pv + E) - 1 - Pv) by ring,
    abs_mul, abs_of_nonneg hf0]
  exact mul_le_mul_of_nonneg_left (hkey.trans (by linarith)) hf0

end

end TopDown.Statics.Green.GreenLeadingStep
