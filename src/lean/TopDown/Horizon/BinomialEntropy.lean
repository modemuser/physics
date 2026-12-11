import Mathlib

/-!
# The count of ways is bracketed by the entropy of the shares (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-008
**Shows:**
- Formalises top-down statements including s_sum, s_step, s_le_up, s_le_down, s_le_max, s_k.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.BinomialEntropy

open Real Finset

/-- The number of ways, weighted by `k^j (n−k)^(n−j)`. Plain whole numbers. -/
def s (n k j : ℕ) : ℕ := n.choose j * k ^ j * (n - k) ^ (n - j)

theorem s_sum (n k : ℕ) (hk : k ≤ n) : ∑ j ∈ range (n + 1), s n k j = n ^ n := by
  have h := (add_pow k (n - k) n)
  have h2 : (k + (n - k)) = n := by omega
  rw [h2] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold s; simp only [Nat.cast_id]; ring

/-- One step: `s (j+1) (j+1) (n−k) = s j (n−j) k`. -/
theorem s_step (n k j : ℕ) (hj : j < n) :
    s n k (j + 1) * ((j + 1) * (n - k)) = s n k j * ((n - j) * k) := by
  unfold s
  have h1 := Nat.choose_succ_right_eq n j
  have h2 : (n - k) ^ (n - j) = (n - k) ^ (n - (j + 1)) * (n - k) := by
    rw [← pow_succ]; congr 1; omega
  rw [h2]
  have : n.choose (j + 1) * (j + 1) = n.choose j * (n - j) := h1
  calc n.choose (j + 1) * k ^ (j + 1) * (n - k) ^ (n - (j + 1)) * ((j + 1) * (n - k))
      = (n.choose (j + 1) * (j + 1)) * k ^ (j + 1) * (n - k) ^ (n - (j + 1)) * (n - k) := by ring
    _ = (n.choose j * (n - j)) * k ^ (j + 1) * (n - k) ^ (n - (j + 1)) * (n - k) := by rw [this]
    _ = _ := by ring

theorem s_le_up (n k : ℕ) (_hk : 0 < k) (hkn : k < n) :
    ∀ d, d ≤ k → s n k (k - d) ≤ s n k k := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hd
    refine le_trans ?_ (ih (by omega))
    have hj : k - (d + 1) < n := by omega
    have e := s_step n k (k - (d + 1)) hj
    have hj1 : k - (d + 1) + 1 = k - d := by omega
    rw [hj1] at e
    have hpos : 0 < (k - d) * (n - k) := Nat.mul_pos (by omega) (by omega)
    have hle : (k - d) * (n - k) ≤ (n - (k - (d + 1))) * k := by
      -- n(k-j-1)+k > 0 with j = k-d-1
      have : (n - (k - (d + 1))) * k = (n - (k - d) + 1) * k := by
        congr 1; omega
      rw [this]
      obtain ⟨a, ha⟩ : ∃ a, k - d = a := ⟨_, rfl⟩
      obtain ⟨m, hm⟩ : ∃ m, n - k = m := ⟨_, rfl⟩
      obtain ⟨c, hc⟩ : ∃ c, k = a + c := ⟨k - a, by omega⟩
      have e2 : n - a + 1 = c + m + 1 := by omega
      rw [ha, hm, e2, hc]
      nlinarith
    have : s n k (k - (d + 1)) * ((k - d) * (n - k)) ≤ s n k (k - d) * ((k - d) * (n - k)) := by
      calc _ ≤ s n k (k - (d + 1)) * ((n - (k - (d + 1))) * k) := Nat.mul_le_mul_left _ hle
        _ = _ := e.symm
    exact Nat.le_of_mul_le_mul_right this hpos

theorem s_le_down (n k : ℕ) (hk : 0 < k) (hkn : k < n) :
    ∀ d, k + d ≤ n → s n k (k + d) ≤ s n k k := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hd
    refine le_trans ?_ (ih (by omega))
    have hj : k + d < n := by omega
    have e := s_step n k (k + d) hj
    have hpos : 0 < (k + d + 1) * (n - k) := Nat.mul_pos (by omega) (by omega)
    have hle : (n - (k + d)) * k ≤ (k + d + 1) * (n - k) := by
      obtain ⟨m, hm⟩ : ∃ m, n - k = m := ⟨_, rfl⟩
      have hn : n = k + m := by omega
      have : n - (k + d) = m - d := by omega
      rw [this]
      have hmd : d ≤ m := by omega
      obtain ⟨c, hc⟩ : ∃ c, m = d + c := ⟨m - d, by omega⟩
      subst hc
      have : d + c - d = c := by omega
      rw [this]
      have hk1 : 1 ≤ k := hk
      nlinarith
    have : s n k (k + d + 1) * ((k + d + 1) * (n - k)) ≤ s n k (k + d) * ((k + d + 1) * (n - k)) := by
      rw [e]
      exact Nat.mul_le_mul_left _ hle
    have h2 := Nat.le_of_mul_le_mul_right this hpos
    simpa [Nat.add_assoc] using h2

theorem s_le_max (n k : ℕ) (hk : 0 < k) (hkn : k < n) (j : ℕ) (hj : j ≤ n) :
    s n k j ≤ s n k k := by
  rcases le_total j k with h | h
  · have := s_le_up n k hk hkn (k - j) (by omega)
    have e : k - (k - j) = j := by omega
    rwa [e] at this
  · have := s_le_down n k hk hkn (j - k) (by omega)
    have e : k + (j - k) = j := by omega
    rwa [e] at this

theorem s_k (n k : ℕ) : s n k k = n.choose k * (k ^ k * (n - k) ^ (n - k)) := by
  unfold s; ring

/-- Whole-number form of both sides. -/
theorem nat_bracket (n k : ℕ) (hk : 0 < k) (hkn : k < n) :
    n.choose k * (k ^ k * (n - k) ^ (n - k)) ≤ n ^ n ∧
      n ^ n ≤ (n + 1) * (n.choose k * (k ^ k * (n - k) ^ (n - k))) := by
  rw [← s_k]
  have hs := s_sum n k hkn.le
  constructor
  · rw [← hs]
    exact Finset.single_le_sum (f := s n k) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  · rw [← hs]
    calc ∑ j ∈ range (n + 1), s n k j ≤ ∑ j ∈ range (n + 1), s n k k :=
          Finset.sum_le_sum fun j hj => s_le_max n k hk hkn j (by simp at hj; omega)
      _ = (n + 1) * s n k k := by simp

/-- `exp (n H(k/n)) = n^n / (k^k (n−k)^(n−k))`. -/
theorem exp_entropy (n k : ℕ) (hk : 0 < k) (hkn : k < n) :
    exp (n * binEntropy ((k : ℝ) / n)) =
      (n : ℝ) ^ n / ((k : ℝ) ^ k * ((n : ℝ) - k) ^ (n - k)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hm : (0 : ℝ) < (n : ℝ) - k := by
    have : (k : ℝ) < n := by exact_mod_cast hkn
    linarith
  have hkm : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by
    rw [Nat.cast_sub hkn.le]
  have hq : 1 - (k : ℝ) / n = ((n : ℝ) - k) / n := by field_simp
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog, hq]
  have hR : 0 < (n : ℝ) ^ n / ((k : ℝ) ^ k * ((n : ℝ) - k) ^ (n - k)) := by positivity
  rw [← Real.exp_log hR]
  congr 1
  have hkp : (0 : ℝ) < (k : ℝ) ^ k := by positivity
  have hmp : (0 : ℝ) < ((n : ℝ) - k) ^ (n - k) := by positivity
  rw [Real.log_div (pow_pos hn n).ne' (mul_pos hkp hmp).ne', Real.log_mul hkp.ne' hmp.ne',
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_div hm.ne' hn.ne']
  rw [hkm]
  rw [Real.log_div hk'.ne' hn.ne']
  field_simp
  ring

theorem choose_le_exp_entropy (n k : ℕ) (hk : 0 < k) (hkn : k < n) :
    (n.choose k : ℝ) ≤ exp (n * binEntropy ((k : ℝ) / n)) := by
  rw [exp_entropy n k hk hkn]
  have hm : (0 : ℝ) < (k : ℝ) ^ k * ((n : ℝ) - k) ^ (n - k) := by
    have : (k : ℝ) < n := by exact_mod_cast hkn
    have : (0 : ℝ) < k := by exact_mod_cast hk
    have : (0 : ℝ) < (n : ℝ) - k := by linarith
    positivity
  rw [le_div_iff₀ hm]
  have h := (nat_bracket n k hk hkn).1
  have h' : (n.choose k : ℝ) * ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k)) ≤ (n : ℝ) ^ n := by
    exact_mod_cast h
  rwa [Nat.cast_sub hkn.le] at h'

theorem exp_entropy_le_choose (n k : ℕ) (hk : 0 < k) (hkn : k < n) :
    exp (n * binEntropy ((k : ℝ) / n)) ≤ (n + 1) * (n.choose k : ℝ) := by
  rw [exp_entropy n k hk hkn]
  have hm : (0 : ℝ) < (k : ℝ) ^ k * ((n : ℝ) - k) ^ (n - k) := by
    have : (k : ℝ) < n := by exact_mod_cast hkn
    have : (0 : ℝ) < k := by exact_mod_cast hk
    have : (0 : ℝ) < (n : ℝ) - k := by linarith
    positivity
  rw [div_le_iff₀ hm]
  have h := (nat_bracket n k hk hkn).2
  have h' : (n : ℝ) ^ n ≤ ((n : ℝ) + 1) * ((n.choose k : ℝ) * ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k))) := by
    exact_mod_cast h
  rw [Nat.cast_sub hkn.le] at h'
  linarith [h']

/-- The two-sided bound, with the shares `ω = k/n`. -/
theorem choose_bracket (n k : ℕ) (hk : 0 < k) (hkn : k < n) :
    exp (n * binEntropy ((k : ℝ) / n)) / (n + 1) ≤ (n.choose k : ℝ) ∧
      (n.choose k : ℝ) ≤ exp (n * binEntropy ((k : ℝ) / n)) := by
  refine ⟨?_, choose_le_exp_entropy n k hk hkn⟩
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hn]
  linarith [exp_entropy_le_choose n k hk hkn]

end TopDown.Horizon.BinomialEntropy
