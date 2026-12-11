import TopDown.Chi.ChiAlgebra
import TopDown.Horizon.OnesAndZeros

/-!
# Gathering in place of chance, at two places reading one pair (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-088
**Shows:**
- `bellSum_le`: for marks `±1`, `|bellSum| ≤ 2` (16 cases).
- `bell_average`: the class of rules. A's mark is any function of its own setting and of a history `h`; B's likewise, with the same `h`.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

noncomputable section

namespace TopDown.Quantum.GatherAndBell

open Finset TopDown.Horizon.OnesAndZeros

/-- A mark: `+1` for a one, `−1` for a zero. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- Bell's sum for one pair, the order and signs of `ChiAlgebra.bell_value`. -/
def bellSum (A₀ A₁ B₀ B₁ : ℝ) : ℝ := A₀ * B₀ - A₀ * B₁ + A₁ * B₀ + A₁ * B₁

/-- The correlation of two mark streams over the pairs `0, …, N − 1`. -/
def corr (A B : ℕ → Bool) (N : ℕ) : ℝ := (∑ n ∈ range N, sgn (A n) * sgn (B n)) / N

/-! ## 1, 2. Bell's bound for marks that each depend on their own setting -/

theorem bellSum_le (x₀ x₁ y₀ y₁ : Bool) :
    |bellSum (sgn x₀) (sgn x₁) (sgn y₀) (sgn y₁)| ≤ 2 := by
  cases x₀ <;> cases x₁ <;> cases y₀ <;> cases y₁ <;> norm_num [bellSum, sgn]

/-- **Bell's bound, averaged over histories.** A's mark is a function `A` of its own setting and
the history `h`, B's a function `B` of its own setting and `h`; the history is weighted by any
`w ≥ 0` adding to one, the four settings equally. Then the averaged Bell sum is at most 2. -/
theorem bell_average {H : Type*} (s : Finset H) (w : H → ℝ) (hw : ∀ h ∈ s, 0 ≤ w h)
    (hsum : ∑ h ∈ s, w h = 1) (A B : Bool → H → Bool) :
    |∑ h ∈ s, w h * bellSum (sgn (A false h)) (sgn (A true h)) (sgn (B false h)) (sgn (B true h))|
      ≤ 2 := by
  calc _ ≤ ∑ h ∈ s, |w h * bellSum (sgn (A false h)) (sgn (A true h)) (sgn (B false h))
            (sgn (B true h))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ h ∈ s, w h * 2 := by
        apply sum_le_sum
        intro h hh
        rw [abs_mul, abs_of_nonneg (hw h hh)]
        exact mul_le_mul_of_nonneg_left (bellSum_le _ _ _ _) (hw h hh)
    _ = 2 := by rw [← sum_mul, hsum, one_mul]

/-- **Bell's bound for four runs.** In each run of `N` pairs the settings are fixed; A's marks
are any stream `A x` depending on its own setting `x` (and on the pair's number and anything
fixed at sending), B's any stream `B y`. Then Bell's sum of the run correlations is at most 2. -/
theorem bell_run (A B : Bool → ℕ → Bool) (N : ℕ) (hN : 0 < N) :
    |corr (A false) (B false) N - corr (A false) (B true) N + corr (A true) (B false) N
      + corr (A true) (B true) N| ≤ 2 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have key := bell_average (range N) (fun _ => 1 / (N : ℝ)) (fun _ _ => by positivity)
    (by rw [sum_const, card_range, nsmul_eq_mul]; field_simp) A B
  convert key using 2
  simp only [corr, bellSum, ← mul_sum, div_eq_mul_inv, one_mul]
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib]
  ring

/-- **Way (i): each place gathers on its own.** Each place's marks are the carry stream of a feed
that depends only on its own setting and the pair's number, with its own counter's start. Bell's
sum is at most 2. -/
theorem each_place_gathers (feedA feedB : Bool → ℕ → ℝ) (cA cB : ℝ) (N : ℕ) (hN : 0 < N) :
    |corr (carry (feedA false) cA) (carry (feedB false) cB) N
      - corr (carry (feedA false) cA) (carry (feedB true) cB) N
      + corr (carry (feedA true) cA) (carry (feedB false) cB) N
      + corr (carry (feedA true) cA) (carry (feedB true) cB) N| ≤ 2 :=
  bell_run (fun x => carry (feedA x) cA) (fun y => carry (feedB y) cB) N hN

/-! ## 4. The grid summed over the other side: a flat curve -/

/-- Each side alone sees the grid summed over the other side: `1/2`, whatever the settings. -/
theorem grid_side_share (a b : ℝ) :
    Real.cos (b - a) ^ 2 / 2 + Real.sin (b - a) ^ 2 / 2 = 1 / 2 := by
  have := Real.cos_sq_add_sin_sq (b - a)
  linarith

/-- **A place fed the grid's side share makes the same marks for both settings**, so Bell's sum
is twice one correlation, the same for all four settings. -/
theorem side_feed_flat (a₀ a₁ b₀ b₁ cA cB : ℝ) (N : ℕ) :
    let feed : ℝ → ℕ → ℝ := fun s _ => Real.cos (s - 0) ^ 2 / 2 + Real.sin (s - 0) ^ 2 / 2
    corr (carry (feed a₀) cA) (carry (feed b₀) cB) N - corr (carry (feed a₀) cA) (carry (feed b₁) cB) N
      + corr (carry (feed a₁) cA) (carry (feed b₀) cB) N
      + corr (carry (feed a₁) cA) (carry (feed b₁) cB) N
      = 2 * corr (carry (fun _ => 1 / 2) cA) (carry (fun _ => 1 / 2) cB) N := by
  intro feed
  have hf : ∀ s, feed s = fun _ => 1 / 2 := fun s => funext fun _ => grid_side_share 0 s
  simp only [hf]
  ring

/-! ## 5. Way (ii): one counter for the pair -/

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> norm_num [sgn]

/-- The marks' sum is twice the ones less the pairs. -/
theorem sum_sgn (s : ℕ → Bool) (N : ℕ) :
    ∑ n ∈ range N, sgn (s n) = 2 * (ones s N : ℝ) - N := by
  induction N with
  | zero => simp [ones]
  | succ N ih =>
    rw [sum_range_succ, ih, ones_succ]
    cases h : s N <;> simp [sgn] <;> ring

/-- A's mark in way (ii): its own counter, fed `1/2`. -/
def markA : ℕ → Bool := carry (fun _ => 1 / 2) 0

/-- The pair's counter, fed `cos²(b − a)`: a one says "same", a zero "different". -/
def same (a b : ℝ) : ℕ → Bool := carry (fun _ => Real.cos (b - a) ^ 2) 0

/-- B's mark in way (ii): A's when "same", its opposite when "different". -/
def markB (a b : ℝ) (n : ℕ) : Bool := if same a b n then markA n else !markA n

/-- The correlation of the two marks is the mean of the pair counter's marks. -/
theorem pair_corr_eq (a b : ℝ) (N : ℕ) :
    corr markA (markB a b) N = (∑ n ∈ range N, sgn (same a b n)) / N := by
  unfold corr
  congr 1
  apply sum_congr rfl
  intro n _
  unfold markB
  cases same a b n <;> cases markA n <;> norm_num [sgn]

/-- **Way (ii) gives the grid's correlation within `2/N`**:
`cos 2(b − a) − 2/N < corr ≤ cos 2(b − a)` for every `N ≥ 1`. -/
theorem pair_corr_close (a b : ℝ) (N : ℕ) (hN : 0 < N) :
    Real.cos (2 * (b - a)) - 2 / N < corr markA (markB a b) N ∧
      corr markA (markB a b) N ≤ Real.cos (2 * (b - a)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set c := Real.cos (b - a) ^ 2 with hc
  have hc0 : ∀ _ : ℕ, 0 ≤ c := fun _ => sq_nonneg _
  have hc1 : ∀ _ : ℕ, c ≤ 1 := fun _ => Real.cos_sq_le_one _
  obtain ⟨h1, h2⟩ := carry_within_one (fun _ => c) hc0 hc1 N
  rw [total_const] at h1 h2
  have hcos : Real.cos (2 * (b - a)) = 2 * c - 1 := by rw [Real.cos_two_mul]
  rw [pair_corr_eq, hcos]
  unfold same
  rw [sum_sgn, ← hc]
  constructor
  · rw [lt_div_iff₀ hN']
    have : (2 * c - 1 - 2 / N) * N = 2 * (N * c) - N - 2 := by field_simp
    rw [this]; linarith
  · rw [div_le_iff₀ hN']
    linarith

/-- Bell's sum for way (ii) at Bell's settings `a = 0, π/4`, `b = π/8, 3π/8`. -/
def pairBell (N : ℕ) : ℝ :=
  corr markA (markB 0 (Real.pi / 8)) N - corr markA (markB 0 (3 * Real.pi / 8)) N
    + corr markA (markB (Real.pi / 4) (Real.pi / 8)) N
    + corr markA (markB (Real.pi / 4) (3 * Real.pi / 8)) N

/-- **Way (ii) at Bell's settings**: `2√2 − 6/N < S_N ≤ 2√2 + 2/N`. -/
theorem pair_bell_close (N : ℕ) (hN : 0 < N) :
    2 * Real.sqrt 2 - 6 / N < pairBell N ∧ pairBell N ≤ 2 * Real.sqrt 2 + 2 / N := by
  have hv := TopDown.Chi.ChiAlgebra.bell_value
  obtain ⟨l1, u1⟩ := pair_corr_close 0 (Real.pi / 8) N hN
  obtain ⟨l2, u2⟩ := pair_corr_close 0 (3 * Real.pi / 8) N hN
  obtain ⟨l3, u3⟩ := pair_corr_close (Real.pi / 4) (Real.pi / 8) N hN
  obtain ⟨l4, u4⟩ := pair_corr_close (Real.pi / 4) (3 * Real.pi / 8) N hN
  unfold pairBell
  have e : (6 : ℝ) / N = 2 / N + 2 / N + 2 / N := by ring
  constructor <;> linarith

/-- **Above Bell's bound from eight pairs.** -/
theorem pair_bell_above_two (N : ℕ) (hN : 8 ≤ N) : 2 < pairBell N := by
  have hN0 : 0 < N := by omega
  have hN' : (8 : ℝ) ≤ N := by exact_mod_cast hN
  have h := (pair_bell_close N hN0).1
  have hs : (1.375 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h6 : 6 / (N : ℝ) ≤ 6 / 8 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN'
  linarith

/-- **The pair's counter cannot be split into the two places.** For `N ≥ 8` there are no streams,
A's depending on its own setting alone and B's on its own alone, whose four run correlations are
way (ii)'s at Bell's settings. -/
theorem pair_not_each_place (N : ℕ) (hN : 8 ≤ N) :
    ¬ ∃ A B : Bool → ℕ → Bool,
      corr (A false) (B false) N = corr markA (markB 0 (Real.pi / 8)) N ∧
      corr (A false) (B true) N = corr markA (markB 0 (3 * Real.pi / 8)) N ∧
      corr (A true) (B false) N = corr markA (markB (Real.pi / 4) (Real.pi / 8)) N ∧
      corr (A true) (B true) N = corr markA (markB (Real.pi / 4) (3 * Real.pi / 8)) N := by
  rintro ⟨A, B, h1, h2, h3, h4⟩
  have hb := bell_run A B N (by omega)
  rw [h1, h2, h3, h4] at hb
  have := pair_bell_above_two N hN
  unfold pairBell at this
  have := le_abs_self (corr markA (markB 0 (Real.pi / 8)) N - corr markA (markB 0 (3 * Real.pi / 8)) N
    + corr markA (markB (Real.pi / 4) (Real.pi / 8)) N
    + corr markA (markB (Real.pi / 4) (3 * Real.pi / 8)) N)
  linarith

end TopDown.Quantum.GatherAndBell
