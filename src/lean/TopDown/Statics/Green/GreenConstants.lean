import TopDown.Statics.Green.GreenEarlyWindow

/-!
# Run 968 step 2 — explicit constants through the window (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-029
**Shows:**
- Formalises top-down statements including log1m3, log1p3, log_factor_sharp, log_ratio_sharp, p_sharp, log_gap2.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Green.GreenConstants

open TopDown.Statics.Green.GreenFunction TopDown.Statics.Green.LazyWalk TopDown.Statics.Green.LazyWalkCoins TopDown.Statics.Green.GreenTail TopDown.Statics.Green.GreenRateEnd TopDown.Statics.Green.GreenRate TopDown.Statics.Green.GreenSecondOrder
open TopDown.Statics.Green.GreenSlopeLazy TopDown.Statics.Green.GreenAssembly TopDown.Statics.Green.GreenEarlyWindow
open Finset Filter Topology MeasureTheory Set

noncomputable section

/-! ### Theorem 1′: the quartic error, sharp -/

lemma log1m3 {x β : ℝ} (h0 : 0 ≤ x) (hx : x ≤ β) (hβ : β < 1) :
    |Real.log (1 - x) + x + x ^ 2 / 2| ≤ x ^ 3 / (1 - β) := by
  have hx1 : |x| < 1 := by rw [abs_of_nonneg h0]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hx1 2
  have e : (∑ i ∈ range 2, x ^ (i + 1) / ((i : ℝ) + 1)) = x + x ^ 2 / 2 := by
    norm_num [sum_range_succ]
  rw [e, abs_of_nonneg h0] at h
  have hd : x ^ 3 / (1 - x) ≤ x ^ 3 / (1 - β) :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  calc |Real.log (1 - x) + x + x ^ 2 / 2| = |x + x ^ 2 / 2 + Real.log (1 - x)| := by ring_nf
    _ ≤ x ^ 3 / (1 - β) := h.trans (by rw [show 2 + 1 = 3 by rfl]; exact hd)

lemma log1p3 {y β : ℝ} (h0 : 0 ≤ y) (hy : y ≤ β) (hβ : β < 1) :
    |Real.log (1 + y) - y + y ^ 2 / 2| ≤ y ^ 3 / (1 - β) := by
  have hx1 : |-y| < 1 := by rw [abs_neg, abs_of_nonneg h0]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hx1 2
  have e : (∑ i ∈ range 2, (-y) ^ (i + 1) / ((i : ℝ) + 1)) = -y + y ^ 2 / 2 := by
    norm_num [sum_range_succ]
  rw [e, abs_neg, abs_of_nonneg h0, sub_neg_eq_add] at h
  have hd : y ^ 3 / (1 - y) ≤ y ^ 3 / (1 - β) :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  calc |Real.log (1 + y) - y + y ^ 2 / 2| = |-y + y ^ 2 / 2 + Real.log (1 + y)| := by ring_nf
    _ ≤ y ^ 3 / (1 - β) := h.trans (by rw [show 2 + 1 = 3 by rfl]; exact hd)

lemma log_factor_sharp {n m : ℕ} {β : ℝ} (hn : 0 < n) (hβ : β < 1) (hm : (m : ℝ) + 1 ≤ β * n) :
    |Real.log (((n : ℝ) - m) / (n + m + 1)) - (-(2 * (m : ℝ) + 1) / n + (2 * (m : ℝ) + 1) / (2 * n ^ 2))|
      ≤ ((m : ℝ) ^ 3 + ((m : ℝ) + 1) ^ 3) / (n ^ 3 * (1 - β)) := by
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
  have e1 := log1m3 ha0 haβ hβ
  have e2 := log1p3 hb0 hbβ hβ
  have hmain : -(2 * (m : ℝ) + 1) / n + (2 * (m : ℝ) + 1) / (2 * n ^ 2) = -(a + b) - a ^ 2 / 2 + b ^ 2 / 2 := by
    rw [ha, hb]; field_simp; ring
  rw [hmain]
  have hrhs : ((m : ℝ) ^ 3 + ((m : ℝ) + 1) ^ 3) / (n ^ 3 * (1 - β)) = a ^ 3 / (1 - β) + b ^ 3 / (1 - β) := by
    rw [ha, hb]; field_simp
  rw [hrhs]
  have key : Real.log (1 - a) - Real.log (1 + b) - (-(a + b) - a ^ 2 / 2 + b ^ 2 / 2) =
      (Real.log (1 - a) + a + a ^ 2 / 2) - (Real.log (1 + b) - b + b ^ 2 / 2) := by ring
  rw [key]
  exact (abs_sub _ _).trans (add_le_add e1 e2)

/-- **Theorem 1′ (ratio).** For `k ≤ βn`, `β < 1`:
`|log(C(2n,n+k)/C(2n,n)) + k²/n − k²/(2n²)| ≤ (k⁴ + k²)/(2n³(1−β))`. -/
theorem log_ratio_sharp {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : β < 1) :
    ∀ k : ℕ, (k : ℝ) ≤ β * n →
      |Real.log (b n k / b n 0) - (-(k : ℝ) ^ 2 / n + (k : ℝ) ^ 2 / (2 * n ^ 2))| ≤
        ((k : ℝ) ^ 4 + (k : ℝ) ^ 2) / (2 * n ^ 3 * (1 - β)) := by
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
    have h2 := log_factor_sharp hn hβ hm
    have hmain : -((m + 1 : ℕ) : ℝ) ^ 2 / n + ((m + 1 : ℕ) : ℝ) ^ 2 / (2 * n ^ 2) =
        (-(m : ℝ) ^ 2 / n + (m : ℝ) ^ 2 / (2 * n ^ 2)) +
          (-(2 * (m : ℝ) + 1) / n + (2 * (m : ℝ) + 1) / (2 * n ^ 2)) := by
      push_cast; field_simp; ring
    have hsum : ((m : ℝ) ^ 4 + (m : ℝ) ^ 2) / (2 * n ^ 3 * (1 - β)) +
        ((m : ℝ) ^ 3 + ((m : ℝ) + 1) ^ 3) / (n ^ 3 * (1 - β)) =
          (((m + 1 : ℕ) : ℝ) ^ 4 + ((m + 1 : ℕ) : ℝ) ^ 2) / (2 * n ^ 3 * (1 - β)) := by
      push_cast; field_simp; ring
    rw [hmain, ← hsum]
    calc |Real.log (b n m / b n 0) + Real.log (((n : ℝ) - m) / (n + m + 1)) -
          ((-(m : ℝ) ^ 2 / n + (m : ℝ) ^ 2 / (2 * n ^ 2)) +
            (-(2 * (m : ℝ) + 1) / n + (2 * (m : ℝ) + 1) / (2 * n ^ 2)))|
        = |(Real.log (b n m / b n 0) - (-(m : ℝ) ^ 2 / n + (m : ℝ) ^ 2 / (2 * n ^ 2))) +
            (Real.log (((n : ℝ) - m) / (n + m + 1)) -
              (-(2 * (m : ℝ) + 1) / n + (2 * (m : ℝ) + 1) / (2 * n ^ 2)))| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add h1 h2

/-- **Theorem 1′ (one axis).** For `n ≥ 1`, `|k| ≤ βn`, `0 ≤ β < 1`:
`|log p n k − (−½log(πn) − k²/n + k²/(2n²))| ≤ 1/(6n) + (k⁴ + k²)/(2n³(1−β))`. -/
theorem p_sharp {n : ℕ} {k : ℤ} {β : ℝ} (hn : 0 < n) (hβ : β < 1) (hk : |(k : ℝ)| ≤ β * n) :
    |Real.log (p n k) - (-(Real.log (Real.pi * n)) / 2 - (k : ℝ) ^ 2 / n + (k : ℝ) ^ 2 / (2 * n ^ 2))|
      ≤ 1 / (6 * n) + ((k : ℝ) ^ 4 + (k : ℝ) ^ 2) / (2 * n ^ 3 * (1 - β)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hkn : |(k : ℝ)| ≤ n := hk.trans (by nlinarith [abs_nonneg (k : ℝ)])
  have hk' : |k| ≤ n := int_abs_le hkn
  have hb0 := b_pos (n := n) (k := 0) (Nat.zero_le n)
  have hbk := b_pos (n := n) (k := k.natAbs) (natAbs_le hk')
  rw [p_eq hk', Real.log_mul (c_pos n).ne' (div_pos hbk hb0).ne']
  have h1 := log_c_bound hn
  have hnat : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have h2 := log_ratio_sharp hn hβ k.natAbs (by rw [hnat]; exact hk)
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

/-! ### The log gap with the sharp quartic term -/

/-- Once `r ≤ βN` (`N = ⌊r²t⌋`, `0 ≤ β < 1`): `F_x(t) = flim(t)·e^Δ` with
`|Δ| ≤ 2/N + 1/(Nt) + r²/(2N²) + (r⁴ + r²)/(2N³(1−β))`. -/
theorem log_gap2 {x : Z3} (hr : 1 ≤ eucl x) {t β : ℝ} (ht0 : 0 < t) (hβ : β < 1)
    (hNr : eucl x ≤ β * (⌊eucl x ^ 2 * t⌋₊ : ℝ)) :
    ∃ Δ, Fx x t = flim t * Real.exp Δ ∧
      |Δ| ≤ 2 / (⌊eucl x ^ 2 * t⌋₊ : ℝ) + 1 / ((⌊eucl x ^ 2 * t⌋₊ : ℝ) * t) +
        eucl x ^ 2 / (2 * (⌊eucl x ^ 2 * t⌋₊ : ℝ) ^ 2) +
          (eucl x ^ 4 + eucl x ^ 2) / (2 * (⌊eucl x ^ 2 * t⌋₊ : ℝ) ^ 3 * (1 - β)) := by
  set r := eucl x with hrdef
  have hr0 : 0 < r := by linarith
  set N := ⌊r ^ 2 * t⌋₊ with hNdef
  have hNle : (N : ℝ) ≤ r ^ 2 * t := Nat.floor_le (by positivity)
  have hNgt : r ^ 2 * t < N + 1 := Nat.lt_floor_add_one _
  have hN0 : (0 : ℝ) < N := by
    rcases (Nat.cast_nonneg N : (0 : ℝ) ≤ N).lt_or_eq with h | h
    · exact h
    · rw [← h] at hNr; linarith
  have hNpos : 0 < N := by exact_mod_cast hN0
  have hβ1 : 0 < 1 - β := by linarith
  have hax : ∀ i, |((x i : ℤ) : ℝ)| ≤ β * N := fun i => by
    have h1 := abs_le_eucl x i; rw [← hrdef] at h1; linarith
  have hax1 : ∀ i, |x i| ≤ (N : ℤ) := fun i => int_abs_le ((hax i).trans (by nlinarith))
  have hp := fun i => GreenSlopeLazy.p_pos (hax1 i)
  have h0 := p_sharp hNpos hβ (hax 0)
  have h1 := p_sharp hNpos hβ (hax 1)
  have h2 := p_sharp hNpos hβ (hax 2)
  have hFx : Fx x t = r ^ 3 * (p N (x 0) * p N (x 1) * p N (x 2)) := rfl
  set A := 3 * Real.log r + Real.log (p N (x 0)) + Real.log (p N (x 1)) + Real.log (p N (x 2)) with hA
  have hFA : Fx x t = Real.exp A := by
    rw [hFx, hA, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (hp 0), Real.exp_log (hp 1),
      Real.exp_log (hp 2), show 3 * Real.log r = Real.log (r ^ 3) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
    ring
  set B := Real.log (flim t) with hB
  have hfB : flim t = Real.exp B := (Real.exp_log (flim_pos ht0)).symm
  have hBv := log_flim ht0
  rw [← hB] at hBv
  have hS2 : (x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 + (x 2 : ℝ) ^ 2 = r ^ 2 := (eucl_sq x).symm
  have hS4 : (x 0 : ℝ) ^ 4 + (x 1 : ℝ) ^ 4 + (x 2 : ℝ) ^ 4 ≤ r ^ 4 := by
    have := sum_four_le (x 0 : ℝ) (x 1) (x 2); rw [hS2] at this; nlinarith
  have hq1 : (x 0 : ℝ) ^ 2 / N + (x 1 : ℝ) ^ 2 / N + (x 2 : ℝ) ^ 2 / N = r ^ 2 / N := by
    rw [← hS2]; ring
  have hq2 : (x 0 : ℝ) ^ 2 / (2 * N ^ 2) + (x 1 : ℝ) ^ 2 / (2 * N ^ 2) + (x 2 : ℝ) ^ 2 / (2 * N ^ 2) =
      r ^ 2 / (2 * N ^ 2) := by rw [← hS2]; ring
  have hq4 : ((x 0 : ℝ) ^ 4 + (x 0 : ℝ) ^ 2) / (2 * N ^ 3 * (1 - β)) +
      ((x 1 : ℝ) ^ 4 + (x 1 : ℝ) ^ 2) / (2 * N ^ 3 * (1 - β)) +
      ((x 2 : ℝ) ^ 4 + (x 2 : ℝ) ^ 2) / (2 * N ^ 3 * (1 - β)) ≤ (r ^ 4 + r ^ 2) / (2 * N ^ 3 * (1 - β)) := by
    rw [← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity); linarith
  have hlogpn : Real.log (Real.pi * N) = Real.log Real.pi + Real.log N :=
    Real.log_mul Real.pi_pos.ne' hN0.ne'
  rw [hlogpn] at h0 h1 h2
  have hlogX : Real.log (r ^ 2 * t) = 2 * Real.log r + Real.log t := by
    rw [Real.log_mul (by positivity) ht0.ne', Real.log_pow]; norm_num
  have hL := log_floor_err hN0 hNle hNgt
  rw [hlogX] at hL
  have hm1 : t⁻¹ ≤ r ^ 2 / N := by rw [le_div_iff₀ hN0, inv_mul_le_iff₀ ht0]; linarith
  have hm2 : r ^ 2 / N - t⁻¹ ≤ 1 / (N * t) := by
    have e : r ^ 2 / N - t⁻¹ = (r ^ 2 * t - N) / (N * t) := by field_simp
    rw [e]; apply div_le_div_of_nonneg_right _ (by positivity); linarith
  have hsix : 1 / (6 * (N : ℝ)) = (1 / 6) * (1 / N) := by ring
  rw [hsix] at h0 h1 h2
  refine ⟨A - B, ?_, ?_⟩
  · rw [hFA, hfB, ← Real.exp_add]; congr 1; ring
  rw [abs_le] at h0 h1 h2 hL ⊢
  have hA' : A - B = 3 * Real.log r + Real.log (p N (x 0)) + Real.log (p N (x 1)) +
      Real.log (p N (x 2)) - (-(3 / 2) * Real.log Real.pi - (3 / 2) * Real.log t - t⁻¹) := by
    rw [hA, hBv]
  have hr2 : 0 ≤ r ^ 2 / (2 * N ^ 2) := by positivity
  have e2N : (2 : ℝ) / N = 2 * (1 / N) := by ring
  rw [e2N]
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, hL.1, hL.2]

/-! ### The weight integral -/

/-- `∫₀^∞ flim(t)·(a/t + b/t² + c/t³) dt = (a/2 + 3b/4 + 15c/8)/π`, and the weight is integrable. -/
def wabc (a b c t : ℝ) : ℝ := flim t * (a / t + b / t ^ 2 + c / t ^ 3)

lemma wabc_eq (a b c : ℝ) {t : ℝ} (ht : 0 < t) : wabc a b c t = Real.pi ^ (-(3 / 2 : ℝ)) *
    (a * (t ^ (-(3 / 2 + 1 : ℝ)) * Real.exp (-t⁻¹)) + b * (t ^ (-(5 / 2 + 1 : ℝ)) * Real.exp (-t⁻¹)) +
      c * (t ^ (-(7 / 2 + 1 : ℝ)) * Real.exp (-t⁻¹))) := by
  have h1 : t ^ (-(3 / 2 + 1 : ℝ)) = t ^ (-(3 / 2 : ℝ)) * t⁻¹ := by
    rw [show -(3 / 2 + 1 : ℝ) = -(3 / 2) + (-1) by ring, Real.rpow_add ht, Real.rpow_neg_one]
  have h2 : t ^ (-(5 / 2 + 1 : ℝ)) = t ^ (-(3 / 2 : ℝ)) * t⁻¹ * t⁻¹ := by
    rw [show -(5 / 2 + 1 : ℝ) = -(3 / 2) + (-1) + (-1) by ring, Real.rpow_add ht, Real.rpow_add ht,
      Real.rpow_neg_one]
  have h3 : t ^ (-(7 / 2 + 1 : ℝ)) = t ^ (-(3 / 2 : ℝ)) * t⁻¹ * t⁻¹ * t⁻¹ := by
    rw [show -(7 / 2 + 1 : ℝ) = -(3 / 2) + (-1) + (-1) + (-1) by ring, Real.rpow_add ht, Real.rpow_add ht,
      Real.rpow_add ht, Real.rpow_neg_one]
  unfold wabc flim; rw [h1, h2, h3]; field_simp

lemma wabc_integrable (a b c : ℝ) : IntegrableOn (wabc a b c) (Ioi 0) := by
  have h : IntegrableOn (fun t : ℝ => Real.pi ^ (-(3 / 2 : ℝ)) *
      (a * (t ^ (-(3 / 2 + 1 : ℝ)) * Real.exp (-t⁻¹)) + b * (t ^ (-(5 / 2 + 1 : ℝ)) * Real.exp (-t⁻¹)) +
        c * (t ^ (-(7 / 2 + 1 : ℝ)) * Real.exp (-t⁻¹)))) (Ioi 0) :=
    ((((integrable_inv_pow (s := 3 / 2) (by norm_num)).const_mul a).add
      ((integrable_inv_pow (s := 5 / 2) (by norm_num)).const_mul b)).add
        ((integrable_inv_pow (s := 7 / 2) (by norm_num)).const_mul c)).const_mul _
  exact h.congr_fun (fun t ht => (wabc_eq a b c ht).symm) measurableSet_Ioi

theorem integral_wabc (a b c : ℝ) :
    ∫ t in Ioi (0 : ℝ), wabc a b c t = (a / 2 + 3 * b / 4 + 15 * c / 8) / Real.pi := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => wabc_eq a b c ht), integral_const_mul,
    integral_add (f := fun t : ℝ => a * (t ^ (-(3 / 2 + 1 : ℝ)) * Real.exp (-t⁻¹)) +
        b * (t ^ (-(5 / 2 + 1 : ℝ)) * Real.exp (-t⁻¹)))
      (g := fun t : ℝ => c * (t ^ (-(7 / 2 + 1 : ℝ)) * Real.exp (-t⁻¹)))
      (((integrable_inv_pow (by norm_num)).const_mul a).add
        ((integrable_inv_pow (by norm_num)).const_mul b))
      ((integrable_inv_pow (by norm_num)).const_mul c),
    integral_add ((integrable_inv_pow (by norm_num)).const_mul a)
      ((integrable_inv_pow (by norm_num)).const_mul b),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_inv_pow (by norm_num),
    integral_inv_pow (by norm_num), integral_inv_pow (by norm_num), Gamma_three_halves,
    Gamma_five_halves, Gamma_seven_halves]
  have hπ := Real.pi_pos
  have e : Real.pi ^ (-(3 / 2 : ℝ)) * √Real.pi = Real.pi⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hπ, ← Real.rpow_neg_one]; norm_num
  calc Real.pi ^ (-(3 / 2 : ℝ)) * (a * (√Real.pi / 2) + b * (3 * √Real.pi / 4) + c * (15 * √Real.pi / 8))
      = (a / 2 + 3 * b / 4 + 15 * c / 8) * (Real.pi ^ (-(3 / 2 : ℝ)) * √Real.pi) := by ring
    _ = (a / 2 + 3 * b / 4 + 15 * c / 8) / Real.pi := by rw [e]; ring

/-! ### Step 2 -/

/-- The window constants: `ρ = 1.0001`, `β = 1/17`, `q = ρ³(1 + 1/729²)/(2(1−β))`. -/
def ρ : ℝ := 10001 / 10000
def β : ℝ := 1 / 17
def q : ℝ := ρ ^ 3 * (1 + 1 / 531441) / (2 * (1 - β))
/-- The largest log gap in the window (`s ≥ 9`, `t ≥ 2/s²`). -/
def δ₀ : ℝ := ρ / 6561 + (ρ + ρ ^ 2 / 2) / 324 + q / 8

/-- `e^{18}`'s cousin: `e^{20} > 2.7182818283²⁰`. -/
lemma exp20 : (2.7182818283 : ℝ) ^ 20 < Real.exp 20 := by
  have h := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num : (20 : ℕ) ≠ 0)
  rwa [← Real.exp_nat_mul, mul_one] at h

/-- The early window's price at `s ≥ 9`: `s⁷e^{−s²/4} ≤ 1/100`. -/
lemma small_s9 {s : ℝ} (hs : 9 ≤ s) : s ^ 7 * Real.exp (-(1 / 4 * s ^ 2)) ≤ 1 / 100 := by
  refine (poly_exp (s0 := 9) (by norm_num) hs (by norm_num) (by norm_num)).trans ?_
  have h := exp20
  have h20 : Real.exp (-(1 / 4 * (9 : ℝ) ^ 2)) ≤ Real.exp (-20) := Real.exp_le_exp.mpr (by norm_num)
  have : (9 : ℝ) ^ 7 * Real.exp (-20) ≤ 1 / 100 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have : (9 : ℝ) ^ 7 ≤ 1 / 100 * (2.7182818283 : ℝ) ^ 20 := by norm_num
    linarith
  calc (9 : ℝ) ^ 7 * Real.exp (-(1 / 4 * 9 ^ 2)) ≤ 9 ^ 7 * Real.exp (-20) := by gcongr
    _ ≤ 1 / 100 := this

/-- The weight coefficients `a = 2ρ`, `b = ρ + ρ²/2`, `c = q`. -/
def a₂ : ℝ := 2 * ρ
def b₂ : ℝ := ρ + ρ ^ 2 / 2
/-- `E = 1/(1 − δ₀) ≥ e^{δ₀}`. -/
def E₂ : ℝ := 1 / (1 - δ₀)

lemma ρ_val : ρ = 10001 / 10000 := rfl
lemma δ₀_le : δ₀ ≤ 72 / 1000 := by unfold δ₀ q ρ β; norm_num
lemma δ₀_nonneg : 0 ≤ δ₀ := by unfold δ₀ q ρ β; norm_num
lemma a₂_nonneg : 0 ≤ a₂ := by unfold a₂ ρ; norm_num
lemma b₂_nonneg : 0 ≤ b₂ := by unfold b₂ ρ; norm_num
lemma q_nonneg : 0 ≤ q := by unfold q ρ β; norm_num
lemma E₂_nonneg : 0 ≤ E₂ := by unfold E₂; have := δ₀_le; apply div_nonneg (by norm_num); linarith

lemma exp_δ₀_le : Real.exp δ₀ ≤ E₂ := by
  have hd := δ₀_le
  unfold E₂
  rw [le_div_iff₀ (by linarith)]
  have h := Real.add_one_le_exp (-δ₀)
  have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos δ₀).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
  linarith

/-- The window: `N ≥ r²t/ρ` once `r²t ≥ 13122` (with `N > r²t − 1`). -/
lemma window_N {X N : ℝ} (hX : 13122 ≤ X) (hNgt : X < N + 1) : X ≤ ρ * N := by
  rw [ρ_val]; linarith

/-- The window: `s³ ≤ βN` once `2s⁴ ≤ ρN` and `s ≥ 9`. -/
lemma window_β {s N : ℝ} (hs : 9 ≤ s) (h : 2 * s ^ 4 ≤ ρ * N) : s ^ 3 ≤ β * N := by
  rw [ρ_val] at h
  unfold β
  have hs3 : 0 ≤ s ^ 3 := by positivity
  have : 17 * (10001 / 10000) * s ^ 3 ≤ 2 * s ^ 4 := by
    have : 17 * (10001 / 10000 : ℝ) ≤ 2 * s := by linarith
    calc 17 * (10001 / 10000) * s ^ 3 ≤ 2 * s * s ^ 3 := by gcongr
      _ = 2 * s ^ 4 := by ring
  nlinarith

/-- The gap in terms of `t`: `X₂ ≤ (a/t + b/t² + c/t³)/r²`. -/
lemma gap_in_t {r t N : ℝ} (hr : 729 ≤ r) (ht : 0 < t) (hN0 : 0 < N) (hNρ : r ^ 2 * t ≤ ρ * N) :
    2 / N + 1 / (N * t) + r ^ 2 / (2 * N ^ 2) + (r ^ 4 + r ^ 2) / (2 * N ^ 3 * (1 - β)) ≤
      (a₂ / t + b₂ / t ^ 2 + q / t ^ 3) / r ^ 2 := by
  have hr0 : 0 < r := by linarith
  have hβ1 : 0 < 1 - β := by unfold β; norm_num
  have hρ0 : 0 < ρ := by rw [ρ_val]; norm_num
  have hrt : 0 < r ^ 2 * t := by positivity
  have i1 : 1 / N ≤ ρ / (r ^ 2 * t) := by rw [div_le_div_iff₀ hN0 hrt]; linarith
  have j1 : 2 / N ≤ a₂ / t / r ^ 2 := by
    rw [show 2 / N = 2 * (1 / N) by ring, show a₂ / t / r ^ 2 = 2 * (ρ / (r ^ 2 * t)) by
      unfold a₂; field_simp]
    linarith
  have j2 : 1 / (N * t) ≤ ρ / t ^ 2 / r ^ 2 := by
    rw [show 1 / (N * t) = 1 / N / t by ring, show ρ / t ^ 2 / r ^ 2 = ρ / (r ^ 2 * t) / t by
      field_simp]
    exact div_le_div_of_nonneg_right i1 ht.le
  have i2 : (1 / N) ^ 2 ≤ (ρ / (r ^ 2 * t)) ^ 2 := pow_le_pow_left₀ (by positivity) i1 2
  have j3 : r ^ 2 / (2 * N ^ 2) ≤ ρ ^ 2 / 2 / t ^ 2 / r ^ 2 := by
    rw [show r ^ 2 / (2 * N ^ 2) = r ^ 2 / 2 * (1 / N) ^ 2 by ring,
      show ρ ^ 2 / 2 / t ^ 2 / r ^ 2 = r ^ 2 / 2 * (ρ / (r ^ 2 * t)) ^ 2 by field_simp]
    exact mul_le_mul_of_nonneg_left i2 (by positivity)
  have i3 : (1 / N) ^ 3 ≤ (ρ / (r ^ 2 * t)) ^ 3 := pow_le_pow_left₀ (by positivity) i1 3
  have hr4 : r ^ 4 + r ^ 2 ≤ r ^ 4 * (1 + 1 / 531441) := by
    have h1 : 531441 ≤ r ^ 2 := by nlinarith
    have h2 : 531441 * r ^ 2 ≤ r ^ 4 := by nlinarith
    linarith
  have j4 : (r ^ 4 + r ^ 2) / (2 * N ^ 3 * (1 - β)) ≤ q / t ^ 3 / r ^ 2 := by
    calc (r ^ 4 + r ^ 2) / (2 * N ^ 3 * (1 - β)) = (r ^ 4 + r ^ 2) / (2 * (1 - β)) * (1 / N) ^ 3 := by
          field_simp
      _ ≤ r ^ 4 * (1 + 1 / 531441) / (2 * (1 - β)) * (ρ / (r ^ 2 * t)) ^ 3 := by gcongr
      _ = q / t ^ 3 / r ^ 2 := by unfold q; field_simp
  have e : (a₂ / t + b₂ / t ^ 2 + q / t ^ 3) / r ^ 2 =
      a₂ / t / r ^ 2 + ρ / t ^ 2 / r ^ 2 + ρ ^ 2 / 2 / t ^ 2 / r ^ 2 + q / t ^ 3 / r ^ 2 := by
    unfold b₂; ring
  rw [e]; linarith

/-- The largest gap in the window `t ≥ 2/s²`, `s ≥ 9`, `r = s³`: at most `δ₀`. -/
lemma gap_max {s t : ℝ} (hs : 9 ≤ s) (ht : 2 / s ^ 2 ≤ t) :
    (a₂ / t + b₂ / t ^ 2 + q / t ^ 3) / (s ^ 3) ^ 2 ≤ δ₀ := by
  have hsp : 0 < s := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have ha := a₂_nonneg; have hb := b₂_nonneg; have hc := q_nonneg
  have e : (a₂ / t + b₂ / t ^ 2 + q / t ^ 3) / (s ^ 3) ^ 2 =
      a₂ / (t * s ^ 6) + b₂ / (t ^ 2 * s ^ 6) + q / (t ^ 3 * s ^ 6) := by ring
  have k1 : a₂ / (t * s ^ 6) ≤ a₂ / (2 / s ^ 2 * s ^ 6) := by gcongr
  have k2 : b₂ / (t ^ 2 * s ^ 6) ≤ b₂ / ((2 / s ^ 2) ^ 2 * s ^ 6) := by gcongr
  have k3 : q / (t ^ 3 * s ^ 6) ≤ q / ((2 / s ^ 2) ^ 3 * s ^ 6) := by gcongr
  have l1 : a₂ / (2 / s ^ 2 * s ^ 6) = ρ / s ^ 4 := by unfold a₂; field_simp
  have l2 : b₂ / ((2 / s ^ 2) ^ 2 * s ^ 6) = b₂ / (4 * s ^ 2) := by field_simp; ring
  have l3 : q / ((2 / s ^ 2) ^ 3 * s ^ 6) = q / 8 := by field_simp; norm_num
  have m1 : ρ / s ^ 4 ≤ ρ / 6561 := by
    have : (6561 : ℝ) ≤ s ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hs 4]
    gcongr; rw [ρ_val]; norm_num
  have m2 : b₂ / (4 * s ^ 2) ≤ b₂ / 324 := by gcongr; nlinarith
  have hδ : δ₀ = ρ / 6561 + b₂ / 324 + q / 8 := rfl
  rw [e, hδ]; linarith

/-- The number: `E·(a/2 + 3b/4 + 15c/8)/π + 1/100 ≤ 11/10`. -/
lemma step2_num : E₂ * ((a₂ / 2 + 3 * b₂ / 4 + 15 * q / 8) / Real.pi) + 1 / 100 ≤ 11 / 10 := by
  have hπ : 3.14 < Real.pi := Real.pi_gt_d2
  have hEI : E₂ * (a₂ / 2 + 3 * b₂ / 4 + 15 * q / 8) ≤ 3.38 := by
    unfold E₂ δ₀ a₂ b₂ q ρ β; norm_num
  have hI : 0 ≤ E₂ * (a₂ / 2 + 3 * b₂ / 4 + 15 * q / 8) :=
    mul_nonneg E₂_nonneg (by have := a₂_nonneg; have := b₂_nonneg; have := q_nonneg; positivity)
  have : E₂ * ((a₂ / 2 + 3 * b₂ / 4 + 15 * q / 8) / Real.pi) ≤ 3.38 / 3.14 := by
    rw [← mul_div_assoc]
    calc E₂ * (a₂ / 2 + 3 * b₂ / 4 + 15 * q / 8) / Real.pi ≤ 3.38 / Real.pi := by gcongr
      _ ≤ 3.38 / 3.14 := by gcongr
  norm_num at this ⊢; linarith

/-- The early window at `s ≥ 9`, `T = 2/s²`: `T·hdom(T) ≤ (1/100)/s⁶`. -/
lemma small2 {s : ℝ} (hs : 9 ≤ s) : 2 / s ^ 2 * hdom (2 / s ^ 2) ≤ 1 / 100 / (s ^ 3) ^ 2 := by
  have hsp : 0 < s := by linarith
  have hT0 : 0 < 2 / s ^ 2 := by positivity
  rw [T_hdom hT0]
  have hsq : √(2 / s ^ 2) = √2 / s := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hsp.le]
  have hex : -(1 / 2) * (2 / s ^ 2)⁻¹ = -(1 / 4 * s ^ 2) := by field_simp; ring
  have h2 : (1 : ℝ) ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
  rw [hsq, hex, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have := small_s9 hs
  have he := Real.exp_pos (-(1 / 4 * s ^ 2))
  calc Real.exp (-(1 / 4 * s ^ 2)) * s * (s ^ 3) ^ 2 = s ^ 7 * Real.exp (-(1 / 4 * s ^ 2)) := by ring
    _ ≤ 1 / 100 := this
    _ ≤ 1 / 100 * √2 := by nlinarith

/-- One time in the window: `|F_x(t) − flim(t)| ≤ E·wabc(t)/r²`. -/
lemma close2 {x : Z3} {s t : ℝ} (hs : 9 ≤ s) (hs3 : s ^ 3 = eucl x) (ht : 2 / s ^ 2 < t) :
    |Fx x t - flim t| ≤ E₂ * wabc a₂ b₂ q t / eucl x ^ 2 := by
  set r := eucl x with hrdef
  have hsp : 0 < s := by linarith
  have hr : 729 ≤ r := by rw [← hs3]; nlinarith [pow_le_pow_left₀ (by norm_num) hs 3]
  have hr1 : 1 ≤ r := by linarith
  have ht0 : 0 < t := lt_trans (by positivity) ht
  have hr2 : r ^ 2 = s ^ 6 := by rw [← hs3]; ring
  have hX : 2 * s ^ 4 < r ^ 2 * t := by
    rw [hr2]; rw [div_lt_iff₀ (by positivity)] at ht; nlinarith [pow_pos hsp 4]
  have hs4 : (13122 : ℝ) ≤ 2 * s ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hs 4]
  set N := ⌊r ^ 2 * t⌋₊ with hNdef
  have hNgt : r ^ 2 * t < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hNρ := window_N (by linarith) hNgt
  have hρ0 : 0 < ρ := by rw [ρ_val]; norm_num
  have hN0 : (0 : ℝ) < N := by
    have : 0 < ρ * (N : ℝ) := by linarith
    exact pos_of_mul_pos_right this hρ0.le
  have hrβ : r ≤ β * (N : ℝ) := by
    have := window_β hs (N := N) (by linarith)
    rwa [hs3] at this
  obtain ⟨Δ, hF, hΔ⟩ := log_gap2 hr1 ht0 (by unfold β; norm_num) hrβ
  have hX2 := gap_in_t hr ht0 hN0 hNρ
  have hmax := gap_max hs ht.le
  rw [hs3] at hmax
  have hΔδ : |Δ| ≤ δ₀ := hΔ.trans (hX2.trans hmax)
  have hf0 := flim_pos ht0
  calc |Fx x t - flim t| = flim t * |Real.exp Δ - 1| := by
        rw [hF, show flim t * Real.exp Δ - flim t = flim t * (Real.exp Δ - 1) by ring, abs_mul,
          abs_of_pos hf0]
    _ ≤ flim t * (|Δ| * Real.exp |Δ|) := by gcongr; exact abs_exp_sub_one_le_mul Δ
    _ ≤ flim t * ((a₂ / t + b₂ / t ^ 2 + q / t ^ 3) / r ^ 2 * E₂) := by
        apply mul_le_mul_of_nonneg_left _ hf0.le
        exact mul_le_mul (hΔ.trans hX2) ((Real.exp_le_exp.mpr hΔδ).trans exp_δ₀_le) (by positivity)
          ((abs_nonneg _).trans (hΔ.trans hX2))
    _ = E₂ * wabc a₂ b₂ q t / r ^ 2 := by unfold wabc; field_simp

/-- **Step 2.** For `|x| ≥ 729`: `| |x|·Gz x − 1/π | ≤ (11/10)/|x|²`. -/
theorem step2 {x : Z3} (hr : 729 ≤ eucl x) :
    |eucl x * Gz x - 1 / Real.pi| ≤ (11 / 10) / eucl x ^ 2 := by
  set r := eucl x with hrdef
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  set s := r ^ (1 / 3 : ℝ) with hsdef
  have hs0 : 0 ≤ s := Real.rpow_nonneg hr0.le _
  have hs3 : s ^ 3 = r := cbrt_cube hr0.le
  have hs9 : 9 ≤ s := by
    by_contra h; push Not at h
    have : s ^ 3 < 9 ^ 3 := pow_lt_pow_left₀ h hs0 (by norm_num)
    linarith
  have hsp : 0 < s := by linarith
  have hT0 : 0 < 2 / s ^ 2 := by positivity
  have hT3 : 2 / s ^ 2 ≤ 1 / 3 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have hg : IntegrableOn (fun t => E₂ * wabc a₂ b₂ q t / r ^ 2) (Ioi 0) :=
    ((wabc_integrable a₂ b₂ q).const_mul E₂).div_const _
  have hg0 : ∀ t, 0 < t → 0 ≤ E₂ * wabc a₂ b₂ q t / r ^ 2 := fun t ht => by
    have := a₂_nonneg; have := b₂_nonneg; have := q_nonneg; have := E₂_nonneg
    unfold wabc flim; positivity
  have h := assemble hr1 hT0 hT3 hg hg0 (fun t ht => close2 hs9 hs3 ht)
  rw [integral_div, integral_const_mul, integral_wabc] at h
  have hsmall := small2 hs9
  rw [hs3] at hsmall
  have hn := step2_num
  calc |r * Gz x - 1 / Real.pi|
      ≤ 2 / s ^ 2 * hdom (2 / s ^ 2) + E₂ * ((a₂ / 2 + 3 * b₂ / 4 + 15 * q / 8) / Real.pi) / r ^ 2 := h
    _ ≤ 1 / 100 / r ^ 2 + E₂ * ((a₂ / 2 + 3 * b₂ / 4 + 15 * q / 8) / Real.pi) / r ^ 2 := by linarith
    _ = (E₂ * ((a₂ / 2 + 3 * b₂ / 4 + 15 * q / 8) / Real.pi) + 1 / 100) / r ^ 2 := by ring
    _ ≤ (11 / 10) / r ^ 2 := by gcongr

/-- **Step 2, as F′.** For `|x| ≥ 729`: `|Gz x − (1/π)/|x|| ≤ (11/10)/|x|³`. -/
theorem F_prime_lazy_sharp {x : Z3} (hr : 729 ≤ eucl x) :
    |Gz x - (1 / Real.pi) / eucl x| ≤ (11 / 10) / eucl x ^ 3 := by
  have hr0 : 0 < eucl x := by linarith
  have h := step2 hr
  have e : Gz x - (1 / Real.pi) / eucl x = (eucl x * Gz x - 1 / Real.pi) / eucl x := by field_simp
  rw [e, abs_div, abs_of_pos hr0, div_le_iff₀ hr0]
  calc |eucl x * Gz x - 1 / Real.pi| ≤ (11 / 10) / eucl x ^ 2 := h
    _ = (11 / 10) / eucl x ^ 3 * eucl x := by field_simp

end

end TopDown.Statics.Green.GreenConstants
