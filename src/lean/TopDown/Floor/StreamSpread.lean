import Mathlib
import TopDown.Floor.NoGrowthNoReals

/-!
# The spread of a stream of ones and zeros (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-135, BOT-136
**Shows:**
- L1 `shares_add`, `omegaS_mem`, `window_ones`: the shares add to one; each lies in `[0,1]`; for a stream of period `p` every window of `p` ticks holds the same count of ones, so the shares are the stream's and not the first window's.
- L2 `spread`, `spread_sq_mean`, `spread_frac`: the mean over one period of `(x − ω)²` is `α·ω` exactly; equally the mean of `x²` less the square of the mean; and `α·ω = k(p − k)/p²` with `k` the ones in a period.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.StreamSpread

open Finset TopDown.Floor.NoGrowthNoReals

/-! ## Words -/

/-- The value of a stream at tick `i` as a number: one for a one (a bit), nothing for a zero (a tick). -/
def val (b : ℕ → Bool) (i : ℕ) : ℝ := if b i then 1 else 0

/-- The share of ones (bits) over the first `p` ticks. -/
noncomputable def omegaS (b : ℕ → Bool) (p : ℕ) : ℝ := (ones b p : ℝ) / p

/-- The share of zeros (ticks) over the first `p` ticks. -/
noncomputable def alphaS (b : ℕ → Bool) (p : ℕ) : ℝ := ((p : ℝ) - ones b p) / p

/-- One when the stream differs at ticks `i` and `j`, nothing when it agrees. -/
def differ (b : ℕ → Bool) (i j : ℕ) : ℝ := if b i = b j then 0 else 1

lemma val_sq (b : ℕ → Bool) (i : ℕ) : val b i ^ 2 = val b i := by
  unfold val; split_ifs <;> norm_num

lemma ones_cast (b : ℕ → Bool) (n : ℕ) : (ones b n : ℝ) = ∑ i ∈ range n, val b i := by
  unfold ones; rw [Nat.cast_sum]
  refine sum_congr rfl (fun i _ => ?_)
  unfold val; split_ifs <;> simp

lemma ones_zero (b : ℕ → Bool) : ones b 0 = 0 := by simp [ones]

lemma differ_eq (b : ℕ → Bool) (i j : ℕ) :
    differ b i j = val b i + val b j - 2 * (val b i * val b j) := by
  unfold differ val
  cases hi : b i <;> cases hj : b j <;> norm_num

/-! ## L1: the shares add to one -/

/-- **L1.** The two shares of a stream over `p ≥ 1` ticks add to one. -/
theorem shares_add (b : ℕ → Bool) {p : ℕ} (hp : 0 < p) : alphaS b p + omegaS b p = 1 := by
  have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold alphaS omegaS; field_simp; ring

/-- Each share lies between nothing and one. -/
theorem omegaS_mem (b : ℕ → Bool) {p : ℕ} (hp : 0 < p) : 0 ≤ omegaS b p ∧ omegaS b p ≤ 1 := by
  have hP : (0 : ℝ) < p := by exact_mod_cast hp
  have hk : (ones b p : ℝ) ≤ p := by exact_mod_cast ones_le b p
  unfold omegaS
  exact ⟨by positivity, (div_le_one hP).mpr hk⟩

/-- For a stream of period `p` from tick 0, every window of `p` ticks holds the ones of the first. -/
theorem window_ones (b : ℕ → Bool) {p : ℕ} (h : RepeatsFrom b 0 p) (n : ℕ) :
    ones b (n + p) = ones b n + ones b p := by
  have := ones_window b h n (Nat.zero_le n)
  simpa [perOnes, ones_zero] using this

/-- The same, as a sum of values: any window of `p` ticks sums to the ones of one period. -/
lemma window_val (b : ℕ → Bool) {p : ℕ} (h : RepeatsFrom b 0 p) (n : ℕ) :
    ∑ d ∈ range p, val b (n + d) = ∑ i ∈ range p, val b i := by
  have e1 : ∑ i ∈ range (n + p), val b i = ∑ i ∈ range n, val b i + ∑ d ∈ range p, val b (n + d) :=
    sum_range_add _ _ _
  have e2 : (ones b (n + p) : ℝ) = ones b n + ones b p := by exact_mod_cast window_ones b h n
  rw [ones_cast b (n + p), ones_cast b n, ones_cast b p] at e2
  linarith

/-! ## L2: the spread is the product of the shares -/

/-- The spread as a fraction: `α·ω = k(p − k)/p²`. -/
theorem spread_frac (b : ℕ → Bool) {p : ℕ} (hp : 0 < p) :
    alphaS b p * omegaS b p = ((ones b p : ℝ) * (p - ones b p)) / (p : ℝ) ^ 2 := by
  have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold alphaS omegaS; field_simp

/-- **L2, mean of squares less square of mean.** For ones and zeros `x² = x`, so the mean of `x²`
less the square of the mean is `α·ω`. -/
theorem spread_sq_mean (b : ℕ → Bool) {p : ℕ} (hp : 0 < p) :
    (∑ i ∈ range p, val b i ^ 2) / p - omegaS b p ^ 2 = alphaS b p * omegaS b p := by
  have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [val_sq]
  rw [← ones_cast]
  unfold alphaS omegaS; field_simp

/-- **L2, the spread.** The mean over one period of `(x − ω)²` is `α·ω` exactly. -/
theorem spread (b : ℕ → Bool) {p : ℕ} (hp : 0 < p) :
    (∑ i ∈ range p, (val b i - omegaS b p) ^ 2) / p = alphaS b p * omegaS b p := by
  have hP : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  set c := omegaS b p with hc
  have h : ∀ i, (val b i - c) ^ 2 = val b i - (2 * c) * val b i + c ^ 2 := by
    intro i; unfold val; split_ifs <;> ring
  rw [sum_congr rfl (fun i _ => h i), sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
    card_range, nsmul_eq_mul, ← ones_cast]
  rw [hc]; unfold alphaS omegaS; field_simp; ring

/-- The value coded the field's way: a zero (tick) as `−1`, a one (bit) as `+1`. -/
def pm (b : ℕ → Bool) (i : ℕ) : ℝ := 2 * val b i - 1

/-- **Coded `±1`, the mean is the field** `u = ω − α`. -/
theorem pm_mean (b : ℕ → Bool) {p : ℕ} (hp : 0 < p) :
    (∑ i ∈ range p, pm b i) / p = omegaS b p - alphaS b p := by
  have hP : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold pm
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, ← ones_cast]
  unfold alphaS omegaS; field_simp; ring

/-- **Coded `±1`, the spread is `4α·ω = 1 − u²`.** -/
theorem pm_spread (b : ℕ → Bool) {p : ℕ} (hp : 0 < p) :
    (∑ i ∈ range p, (pm b i - (omegaS b p - alphaS b p)) ^ 2) / p
      = 4 * (alphaS b p * omegaS b p) ∧
    4 * (alphaS b p * omegaS b p) = 1 - (omegaS b p - alphaS b p) ^ 2 := by
  have hs := shares_add b hp
  have h : ∀ i, (pm b i - (omegaS b p - alphaS b p)) ^ 2 = 4 * (val b i - omegaS b p) ^ 2 := by
    intro i; unfold pm
    have : alphaS b p = 1 - omegaS b p := by linarith
    rw [this]; ring
  refine ⟨?_, ?_⟩
  · rw [sum_congr rfl (fun i _ => h i), ← mul_sum, mul_div_assoc, spread b hp]
  · have : alphaS b p = 1 - omegaS b p := by linarith
    rw [this]; ring

/-! ## L3: distinctions -/

/-- **L3, over all pairs of a period.** The share of ordered pairs of ticks in one period at which
the stream differs is `2α·ω` exactly. A count over pairs, not a statement about neighbours. -/
theorem pairs_differ (b : ℕ → Bool) {p : ℕ} (hp : 0 < p) :
    (∑ i ∈ range p, ∑ j ∈ range p, differ b i j) / (p : ℝ) ^ 2
      = 2 * (alphaS b p * omegaS b p) := by
  have hP : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  set K := ∑ i ∈ range p, val b i with hK
  have inner : ∀ i, ∑ j ∈ range p, differ b i j = p * val b i + K - 2 * val b i * K := by
    intro i
    simp only [differ_eq]
    rw [sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum,
      ← mul_sum]
    ring
  rw [sum_congr rfl (fun i _ => inner i), sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const,
    card_range, nsmul_eq_mul, ← sum_mul, ← mul_sum, ← hK]
  have hk : K = ones b p := by rw [hK, ones_cast]
  rw [spread_frac b hp, hk]
  field_simp; ring

/-- **L3, averaged over every lag: the same double sum as `pairs_differ`, re-indexed by the period.** For a stream of period `p`, the share of ticks `n` in a
period with `x n ≠ x (n + d)`, averaged over all lags `d = 0, …, p − 1`, is `2α·ω` exactly. -/
theorem lags_differ (b : ℕ → Bool) {p : ℕ} (h : RepeatsFrom b 0 p) :
    (∑ d ∈ range p, ∑ n ∈ range p, differ b n (n + d)) / (p : ℝ) ^ 2
      = 2 * (alphaS b p * omegaS b p) := by
  have hp := h.1
  have hP : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  set K := ∑ i ∈ range p, val b i with hK
  have shift : ∀ d, ∑ n ∈ range p, val b (n + d) = K := by
    intro d; rw [hK, ← window_val b h d]
    exact sum_congr rfl (fun n _ => by rw [Nat.add_comm])
  have cross : ∑ d ∈ range p, ∑ n ∈ range p, val b n * val b (n + d) = K * K := by
    rw [sum_comm]
    have : ∀ n, ∑ d ∈ range p, val b n * val b (n + d) = val b n * K := by
      intro n; rw [← mul_sum, window_val b h n]
    rw [sum_congr rfl (fun n _ => this n), ← sum_mul]
  have inner : ∀ d, ∑ n ∈ range p, differ b n (n + d)
      = K + K - 2 * ∑ n ∈ range p, val b n * val b (n + d) := by
    intro d
    simp only [differ_eq]
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, shift d]
  rw [sum_congr rfl (fun d _ => inner d), sum_sub_distrib, ← mul_sum, cross, sum_const,
    card_range, nsmul_eq_mul]
  have hk : K = ones b p := by rw [hK, ones_cast]
  rw [spread_frac b hp, hk]
  field_simp; ring

/-- The ring of three: a one on one tick in three (ticks `0, 3, 6, …`). -/
def ring3 (n : ℕ) : Bool := n % 3 == 0

/-- Its opposite: a one on two ticks in three. -/
def ring3op (n : ℕ) : Bool := !(n % 3 == 0)

theorem ring3_repeats : RepeatsFrom ring3 0 3 :=
  ⟨by norm_num, fun n _ => by simp [ring3, Nat.add_mod_right]⟩

theorem ring3op_repeats : RepeatsFrom ring3op 0 3 :=
  ⟨by norm_num, fun n _ => by simp [ring3op, Nat.add_mod_right]⟩

lemma ring3_ones : ones ring3 3 = 1 := by decide

lemma ring3op_ones : ones ring3op 3 = 2 := by decide

/-- **Neighbours are not pairs.** In the ring of three, two of the three neighbouring pairs in a
period differ: `2/3`, not `2α·ω = 4/9`. So L3 is not a statement about neighbours in time. -/
theorem ring3_neighbours :
    (∑ n ∈ range 3, differ ring3 n (n + 1)) / 3 = 2 / 3 ∧
      2 * (alphaS ring3 3 * omegaS ring3 3) = 4 / 9 := by
  refine ⟨?_, ?_⟩
  · simp [sum_range_succ, differ, ring3]; norm_num
  · unfold alphaS omegaS; rw [ring3_ones]; norm_num

/-! ## L4: bounds -/

theorem spread_nonneg {α ω : ℝ} (hs : α + ω = 1) (h0 : 0 ≤ ω) (h1 : ω ≤ 1) : 0 ≤ α * ω := by
  have : α = 1 - ω := by linarith
  rw [this]; nlinarith

theorem spread_le_quarter {α ω : ℝ} (hs : α + ω = 1) : α * ω ≤ 1 / 4 := by
  have : α = 1 - ω := by linarith
  rw [this]; nlinarith [sq_nonneg (ω - 1 / 2)]

theorem spread_eq_quarter_iff {α ω : ℝ} (hs : α + ω = 1) : α * ω = 1 / 4 ↔ ω = 1 / 2 := by
  have : α = 1 - ω := by linarith
  rw [this]
  constructor
  · intro h
    have : (ω - 1 / 2) ^ 2 = 0 := by nlinarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  · intro h; rw [h]; norm_num

theorem spread_eq_zero_iff {α ω : ℝ} (hs : α + ω = 1) : α * ω = 0 ↔ ω = 0 ∨ ω = 1 := by
  have : α = 1 - ω := by linarith
  rw [this, mul_eq_zero]
  constructor
  · rintro (h | h)
    · right; linarith
    · left; exact h
  · rintro (h | h)
    · right; exact h
    · left; linarith

/-- The zeros among the first `n` ticks. -/
def zeros (b : ℕ → Bool) (n : ℕ) : ℕ := ∑ i ∈ range n, if b i then 0 else 1

lemma ones_add_zeros (b : ℕ → Bool) (n : ℕ) : ones b n + zeros b n = n := by
  induction n with
  | zero => simp [ones, zeros]
  | succ n ih =>
    rw [ones_succ]
    simp only [zeros, sum_range_succ] at ih ⊢
    split <;> omega

lemma ones_eq_zero_iff (b : ℕ → Bool) (p : ℕ) : ones b p = 0 ↔ ∀ i < p, b i = false := by
  unfold ones
  rw [sum_eq_zero_iff]
  simp

lemma ones_eq_p_iff (b : ℕ → Bool) (p : ℕ) : ones b p = p ↔ ∀ i < p, b i = true := by
  have h := ones_add_zeros b p
  have hz : zeros b p = 0 ↔ ∀ i < p, b i = true := by
    unfold zeros; rw [sum_eq_zero_iff]; simp
  constructor
  · intro e; exact hz.mp (by omega)
  · intro e; have := hz.mpr e; omega

/-- **L4, nothing.** A stream's spread over a period is nothing exactly when the stream is all zeros
or all ones over that period: no distinctions. -/
theorem stream_spread_zero_iff (b : ℕ → Bool) {p : ℕ} (hp : 0 < p) :
    alphaS b p * omegaS b p = 0 ↔ (∀ i < p, b i = false) ∨ (∀ i < p, b i = true) := by
  have hP : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [spread_eq_zero_iff (shares_add b hp), ← ones_eq_zero_iff, ← ones_eq_p_iff]
  unfold omegaS
  rw [div_eq_zero_iff, div_eq_one_iff_eq hP]
  constructor
  · rintro (h | h)
    · rcases h with h | h
      · left; exact_mod_cast h
      · exact absurd h hP
    · right; exact_mod_cast h
  · rintro (h | h)
    · left; left; exact_mod_cast h
    · right; exact_mod_cast h

/-- **L4, a quarter.** The spread is a quarter exactly when twice the ones make the period. -/
theorem stream_spread_quarter_iff (b : ℕ → Bool) {p : ℕ} (hp : 0 < p) :
    alphaS b p * omegaS b p = 1 / 4 ↔ 2 * ones b p = p := by
  have hP : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [spread_eq_quarter_iff (shares_add b hp)]
  unfold omegaS
  rw [div_eq_iff hP]
  constructor
  · intro h; have : (2 * ones b p : ℝ) = p := by linarith
    exact_mod_cast this
  · intro h; have : (2 * ones b p : ℝ) = p := by exact_mod_cast h
    linarith

/-! ## L5: the ring of three and 2/9 -/

theorem ring3_spread :
    omegaS ring3 3 = 1 / 3 ∧ alphaS ring3 3 = 2 / 3 ∧ alphaS ring3 3 * omegaS ring3 3 = 2 / 9 := by
  unfold alphaS omegaS; rw [ring3_ones]; norm_num

theorem ring3_opposite_spread :
    omegaS ring3op 3 = 2 / 3 ∧ alphaS ring3op 3 = 1 / 3 ∧
      alphaS ring3op 3 * omegaS ring3op 3 = 2 / 9 := by
  unfold alphaS omegaS; rw [ring3op_ones]; norm_num

/-- **L5, the arithmetic.** For any period `p ≥ 1` and `k ≤ p` ones a period,
`k(p − k)/p² = 2/9` exactly when `3k = p` or `3k = 2p`. -/
theorem two_ninths_iff (k p : ℕ) (hp : 0 < p) :
    ((k : ℝ) * (p - k)) / (p : ℝ) ^ 2 = 2 / 9 ↔ 3 * k = p ∨ 3 * k = 2 * p := by
  have hP : (p : ℝ) ^ 2 ≠ 0 := by positivity
  rw [div_eq_iff hP]
  constructor
  · intro h
    have e : ((3 * k : ℝ) - p) * ((3 * k : ℝ) - 2 * p) = 0 := by linear_combination (-9) * h
    rcases mul_eq_zero.mp e with e | e
    · left; have : (3 * k : ℝ) = p := by linarith
      exact_mod_cast this
    · right; have : (3 * k : ℝ) = 2 * p := by linarith
      exact_mod_cast this
  · rintro (e | e)
    · have : (3 * k : ℝ) = p := by exact_mod_cast e
      have hk : (k : ℝ) = p / 3 := by linarith
      rw [hk]; ring
    · have : (3 * k : ℝ) = 2 * p := by exact_mod_cast e
      have hk : (k : ℝ) = 2 * p / 3 := by linarith
      rw [hk]; ring

/-- Either way three divides the period. -/
theorem two_ninths_three_dvd {k p : ℕ} (h : 3 * k = p ∨ 3 * k = 2 * p) : 3 ∣ p := by
  rcases h with h | h <;> omega

/-- **L5 for a stream.** A stream's spread over a period `p` is `2/9` exactly when the ones are a third
or two thirds of the period. -/
theorem stream_two_ninths_iff (b : ℕ → Bool) {p : ℕ} (hp : 0 < p) :
    alphaS b p * omegaS b p = 2 / 9 ↔ 3 * ones b p = p ∨ 3 * ones b p = 2 * p := by
  rw [spread_frac b hp]; exact two_ninths_iff _ _ hp

/-! ## L6: the root leaves the fractions -/

/-- The standard deviation of the ring of three is `√2/3`. -/
theorem ring3_sd : √(alphaS ring3 3 * omegaS ring3 3) = √2 / 3 := by
  rw [ring3_spread.2.2, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 9)]
  congr 1
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **L6.** The ring of three's spread `2/9` is a fraction; its standard deviation is not. -/
theorem ring3_sd_irrational : Irrational (√(alphaS ring3 3 * omegaS ring3 3)) := by
  rw [ring3_sd]
  exact (irrational_sqrt_two.div_natCast (m := 3) (by norm_num))

/-- **L6 in general.** The standard deviation of a stream of period `p` is `√(k(p − k))/p`, and it
is irrational exactly when `k(p − k)` is not a square. -/
theorem sd_irrational_iff (b : ℕ → Bool) {p : ℕ} (hp : 0 < p) :
    Irrational (√(alphaS b p * omegaS b p)) ↔ ¬ IsSquare (ones b p * (p - ones b p)) := by
  have hP : (0 : ℝ) < p := by exact_mod_cast hp
  have hk := ones_le b p
  have e : alphaS b p * omegaS b p = ((ones b p * (p - ones b p) : ℕ) : ℝ) / (p : ℝ) ^ 2 := by
    rw [spread_frac b hp]; push_cast [Nat.cast_sub hk]; ring
  rw [e, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hP.le]
  constructor
  · intro h; rw [← irrational_sqrt_natCast_iff]
    rintro ⟨r, hr⟩
    apply h
    exact ⟨r / p, by rw [Rat.cast_div, hr, Rat.cast_natCast]⟩
  · intro h
    exact (irrational_sqrt_natCast_iff.mpr h).div_natCast hp.ne'

/-! ## L7: a NOR of two streams with coprime periods hands on the product of the tick shares -/

/-- A NOR met tick by tick: a one out exactly when both inputs are zeros (both ticks). -/
def nor (a c : ℕ → Bool) (n : ℕ) : Bool := !(a n || c n)

lemma repeats_mod (b : ℕ → Bool) {p : ℕ} (h : RepeatsFrom b 0 p) (n : ℕ) : b n = b (n % p) := by
  have step : ∀ j m, b (m + p * j) = b m := by
    intro j; induction j with
    | zero => intro m; simp
    | succ j ih =>
      intro m
      rw [show m + p * (j + 1) = (m + p * j) + p by ring, h.2 _ (Nat.zero_le _), ih]
  conv_lhs => rw [← Nat.mod_add_div n p]
  exact step _ _

/-- Chinese remainder, as a count: over `n < pq` with `p, q` coprime, `(n mod p, n mod q)` runs
once through every pair. -/
lemma crt_sum {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) (f g : ℕ → ℝ) :
    ∑ n ∈ range (p * q), f (n % p) * g (n % q) = (∑ i ∈ range p, f i) * (∑ j ∈ range q, g j) := by
  rw [sum_mul_sum, ← sum_product']
  refine sum_nbij (fun n => (n % p, n % q)) ?_ ?_ ?_ ?_
  · intro n _
    simp only [mem_product, mem_range]
    exact ⟨Nat.mod_lt _ hp, Nat.mod_lt _ hq⟩
  · intro x hx y hy hxy
    simp only [coe_range, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    have hm : x ≡ y [MOD p * q] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hxy.1, hxy.2⟩
    unfold Nat.ModEq at hm
    rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hm
  · rintro ⟨i, j⟩ hij
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hij
    let k := Nat.chineseRemainder hcop i j
    refine ⟨k.1, ?_, ?_⟩
    · simp only [coe_range, Set.mem_Iio]
      exact Nat.chineseRemainder_lt_mul hcop i j hp.ne' hq.ne'
    · have h1 := k.2.1
      have h2 := k.2.2
      unfold Nat.ModEq at h1 h2
      simp only [Prod.mk.injEq]
      rw [h1, h2, Nat.mod_eq_of_lt hij.1, Nat.mod_eq_of_lt hij.2]
      exact ⟨rfl, rfl⟩
  · intro n _; rfl

/-- **L7.** Two streams of coprime periods `p` and `q`, met in a NOR tick by tick, hand on ones over
the period `pq` at exactly the product of their two tick shares. -/
theorem nor_share (a c : ℕ → Bool) {p q : ℕ} (ha : RepeatsFrom a 0 p) (hc : RepeatsFrom c 0 q)
    (hcop : Nat.Coprime p q) :
    omegaS (nor a c) (p * q) = alphaS a p * alphaS c q := by
  have hp := ha.1
  have hq := hc.1
  have hP : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hQ : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  let z : (ℕ → Bool) → ℕ → ℝ := fun b i => if b i then 0 else 1
  have hz : ∀ b n, (∑ i ∈ range n, z b i) = (n : ℝ) - ones b n := by
    intro b n
    have h1 := ones_add_zeros b n
    have h2 : ((zeros b n : ℕ) : ℝ) = ∑ i ∈ range n, z b i := by
      unfold zeros; rw [Nat.cast_sum]
      refine sum_congr rfl (fun i _ => ?_)
      simp only [z]; split_ifs <;> simp
    have h3 : ((ones b n : ℕ) : ℝ) + zeros b n = n := by exact_mod_cast h1
    linarith
  have hv : ∀ n, val (nor a c) n = z a (n % p) * z c (n % q) := by
    intro n
    simp only [val, nor, z]
    rw [← repeats_mod a ha n, ← repeats_mod c hc n]
    by_cases h1 : a n = true <;> by_cases h2 : c n = true <;> simp [h1, h2]
  unfold omegaS alphaS
  rw [ones_cast, sum_congr rfl (fun n _ => hv n), crt_sum hp hq hcop, hz, hz]
  push_cast
  field_simp

/-! ## The entropy's second slope is minus one over the spread -/

/-- At a stream's share of ones `ω` (Mathlib states it at every share; at nothing and one both sides are
nothing only by Lean's conventions), the second slope of the
entropy of a draw is `−1/(α·ω)`: minus one over the spread. Mathlib's `deriv2_binEntropy`. -/
theorem entropy_curvature (b : ℕ → Bool) {p : ℕ} (hp : 0 < p) :
    deriv^[2] Real.binEntropy (omegaS b p) = -1 / (alphaS b p * omegaS b p) := by
  rw [Real.deriv2_binEntropy]
  have : alphaS b p = 1 - omegaS b p := by linarith [shares_add b hp]
  rw [this, mul_comm]

end TopDown.Floor.StreamSpread
